import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x63d98b705145eb051c150052c86805b0168643984821e887721ac1020414106218c86263d58b602e40ba17a80bb03000bd19f868a19e409619cc672186004301085fd04f984562cc0b002cc0b602d02cf0c0005f01802d102280890b2c2ca610c00a003023d08e023700d422f6104008 else 0x2cd0b321db0b31668996b2f982b219902b30ad82e40bfc2fe0bdc2f62b202f50bf42fc0bec2f4664196a64998f82d1021017b4214085c2482d40272091cb452d04b4009b42452af826c63841d1074cab82adcab6663d96964958f762e018a062c6630630197064087506d41b165a1924) else (if page < 3 then 0x162458b164c59016345b731f0cdf31d8c753360c746390d331590a152fe8a0027fc57127f0d312848a112fd8bf427f8ce123b055215245482d4854d153093824dc546154054f251c5472d3454b24d49446388c7a0cf433e1e903c51e80b461dbc3c02d0cb422fb84461e1c7862fa4445 else 0x3ecceac689d9ff665596e64a58bd391c1540568157407817639a81793ea0175398ce62639cfaa041c10a042cfa43e8cfa2674999465b58fc62f0e46031c0cb03298e601bceb83ad4eb43a900a33a8c0a23a74e9c613401539b0e683970e560140e5539519d167159a4664d96c649d8fb)) else (if page < 6 then (if page < 5 then 0x3d844df44b44de44a84dd44a4f4845fc4ea13a517b3d551224485a2a6808e930af83230c883110c7431c0c3c31b0c843100c7c31a67259a864ad12b449821c088421d08782200a1d12743798e807541d807690d84359a3e68a1a0067219a7665996f64a98be3a4419d06781a60688eb6 else 0x47205bb42ed21416f91c147011c3470920948211bf63ad24048f4568422d18a41f107b48f9088421d187461907a4209a3566158ea61492113f80536156101f155c55b44d855a155455e484855d4070556406d1331565132404101844bd8e947651c40d6435a13ec4fa471c4f93d884a2) else (if page < 7 then 0x25e8998267d03325f131026750314ad897b266902d6a29a5763b46db1f988393df07e54b8083620c92b320d12c06a11a0665d466665d05ef69e1a6f6959a3767c19bb661d91b63b1854699da606935a4268ada04675d9cb66a999965cd92c64098c116790b316805a916a05a516890c3 else 0x4528b8a2e9d1492e24b9a44fd3a32e991482e891454e25a85693da4668219cc66b599c64b8a8e2a28a874b852d84b6930c4b598d9615d33941549c4290ca5f4270a42296109428f8a57424ca3f297909b290533729710994b14a5642492c429650954be9a8b63b8fe423f48f525f897d))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x32accac33091fc4c04cbf47edaa76a1da6a6991a50691da3168299da67399ae667997964bd90863151b531a8c683184c663188c9547492e632351ca32512e532213c04b9cc934b9139f6a918594ef915e4684c304670c4b4680c2f30fd194312919e311daa16a358584e851052c68ba8 else 0x550954106a415c033007337ece0d37c0e184a68df44dc8e064a24df7382528c384d2944db4e1c4a78df9382d28e38552964dbce194a6d3734f95aa96a25a3368319d066c19a065ed931346d2313488d203470d3e6ac5aa869959af65e99303320cc9340521e485921d33fda8f63c5404) else (if page < 11 then 0x53206f31c346f51bd86fe1be085958c560257f961b586161757ed5fa57e466b19a94b852dd4b652d54b4585560017cc5f4582160157f55fc15ac36f0dc03740dfc37914bc524563452914a1544550d4d055f956f0b0c3350ccd56d0cb156955a15585521545088822308942ae0aad546 else 0x5af559958dd59658d16a75aecbd52f84bdb2f58bd92f60c55317d57d55f16245ac16a92c84b2a2c98b232c90b252eb1551555d5505aa954e5a64ab12c24b082c1951727609d927789dc29b552058794ff2420917243490c26e49af54289b3542550b5811508580d64c217c8e5591d646)) else (if page < 14 then (if page < 13 then 0x5be0d283498d255728d5f59cd6c035895ce356d6765724d5e5b055cb59c96e059d16bf5bacccf33415b23428d1334215b4343166056bcd0f5abd5b1597165f5ab96de59796ad31c4c7031b4c9f328cc9b5654ca9327959b58e55943271598328163656496ab565d6355669638564cca7 else 0x5445728411d5105c9172353ccf9f3f6cfda5d917603c2cefb3bf0efd3c0ceff5d417205c757395c657185ce8e973b5d4c13b714bf3b554be3b694bd52f17335c84e4a392ce4c3a397273a3171f5c6d71a5760d81362cd863614d833608e29387ce23389d5dc38b0e285774e2a577d6ce) else (if page < 15 then 0x5ed9754569559e5d5d5a45f11756478d5a15ecd7535ec97c95f157c245d116945b916a45b11aa56091a95621581561557f46a17b75ed111c4455111444914d557155b453955f556572b5e917a85e810d244057a95e897a141bd05f418106542955285d0977b3ff4fec3fb4ff43fc5512 else (if page < 16 then 0x49e527749d52745fb923748d1253495d5d249695d45e2125c5f1d5d6495978b49655d35f21787496d7dd5e257c6480122a56e122d56e977748c15bc56dd77a48b15b95ee977648bd7795ee57755f6d7785ee11ea46e11de47691e256811dd47a15a6567d758476d5a3477d59d5d555a2 else 0x4d793644d893604e097995e6979c60398234cb53484d3167b4d1d34b59e93515a017914d3534f606181e4c0d3044c8932659956675df56644cad66a5e0180159a577f60592d34b492ce4bad2ee4bc163e4bb52ef58f52f2590d75e58ed6405d6d63f5d6963c59096415d715d949f1273))))) else (if page < 25 then (if page < 21 then (if page < 19 then (if page < 18 then 0x5bc583c4fed3fc504140b503d6e35b957e15b9d7e35b313e24f813df4f713de4f753ed4fc53f44fdd6d85f558145f5d8374eed3ba4ee13b74f1d3cb4f3d6c64f293ce5b156cb5f397cc60bd39c4e6d3964e5d3a84ead3af5ad16b64eb96b34ed16b95f016b85efd82e4e196814d9d365 else 0x19b55f817e158a0e5956554f02286addac66b21aca6b4dad55185460517546451954695c1146651a97055c217065c257f751c170b5fe582851a146c5c1d70a5fe170c5c357fb60a983a512944551114435be56fd5fbd7f05fc982450a14265095424508942350b96ec50cd6f05fa5820) else (if page < 20 then 0x513183d50a983b500d8394ef58324e798274da58224ccd81c4c2980d4b557f549f97ed48e97e448197cf46f97c145d97b1448179f435178141c57703ffd75f3e84f0e3a69716393d703363d6f734ad6e933596cd31cd6ba2f916a62cb96902acd66c27b5657246d645218562e1c45614 else 0xe483570d5434f0d3034b0d2039150f541b4f613594995165443906b3fdcf0735e8b20244070654d01fa0e2d43c50693d74991164443505e3fa4f0635e0b1f27489051c154f904ac38a4a2cfba3ee4df837c4ded36c4b832be0ad7228c8a2220887c122047f0f543c909e583f518d83e)) else (if page < 23 then (if page < 22 then 0x27189c127009eb26f89bc26e8904240890123f08fb23e88f723cc91923c48ef23b48eb1bac6ea1ba06e61b8c6e11b806df1b786dd1c3c6d91b546d31b446d0510141d4f6535a49e9172446106d3fe0f0957c4e443620be02ca09e124507090db036b0da43680d983640d8c35f0d7835d else 0x3f8cfe23f84fdf3bc8ef13bbceee3ba4ee63b94ee23b85447509d36649ed173446d06e3ff0f0a35d8d7535d0d7235c0d6b35a8d68359cd653634bcd2f30bcb2f20bc62f10bc02efcbbe2ef4bbb2c78b1d2c70b1b2c64b182c5cb122c44b102cb0b0e2c309ce27349cc272c9c927209c7) else (if page < 24 then 0x6f61b216c80a946c4dbce6f348606c2db0a19b1b066c145f76ef5afb16adbb86ed9bb56ecdbb26ec1ae66b9dbae06a9ae36b9015d6b7c0cd505d3d64f553564d513524989261498125f4589161458115f457510a4425108441d104440d05a4165058415d05441490503fa0fe73f98fe5 else 0x70cdc326ba9ae96ba01dc70bdc2e70b5ae16b81ae20431add6b79c2a01c9adc00593bc7099c23707dc1a7059c1248e5c0e6dd5c0a46f5c0570110d36d95bfe42e1b596fe8fa06d41bf56d3dbf43a65b4c6d2dbef6fb8e4e6cfdbea6cf8d2a6f95b3a6f91be33355b326f79bdd31c9bd9))) else (if page < 29 then (if page < 27 then (if page < 26 then 0x685e80168006013c04000cc02c0061387722db9272252f46e29b894af9b8672092b071fdb7871f11ec71e5c7871d5c7471c5c7071b5c6c71a5b523c35b466d10e2f7185c5f6cd5c5a32c5c567155c517141c4c712dc477119c427105c3e6c005cc6be5af715b1af570ddc3514f1c34 else 0x3ce10093c690733ca10002b3ca9d1d6875824ac7281cf891c16d839d0e6c54215c01ab154416147f458715880ff157054e14f50ce170c0ad16e00fb039c0dc05980ce06c00cf072c1ba06b81ac021018105c8164058803003f00e503600d600ac026007807d0248081012c03e00a8025) else (if page < 28 then 0x538d4dc5351516543d507532952d549951e540552554714a9529d4a5543950353f54fa53d54f4536d4d352e94a8529947352ed4b352a94a3522d0fb4e3cb0043e48d8235cfcf4bf08d63f392f84bd4ece4b192c24afc63b3a092b74ad12b24e512cb4af05c94b0d2b94ad52b13f090c2 else 0x5da97ab5f697985d497515dd17735d357855e0d74e5dc57115c4170f5c39652593d6e1594569f5b7d6dd5a2163358c965a596562f59c166f58c165857c15ef57b95ed578958f56395ab571d5c556315cf547557355c95b5541954d55314ea57555cd56ed5a954d5530530d689578d5db)) else (if page < 31 then (if page < 30 then 0x30519f552531330f89d520e06f02458bf502dc70a2fb47082f715662520b2b4b7d30e13380071c2cbde1c1d2ae3460b291de97b05a8d7af60c176f595576e606581758ad749601d610584d731584973058457ff5ff55eb57dd71557d981a57d55f4600176c5eb57695f7976b5eb17dc else 0x59115f30b6499405455f24d84d8445bc38907289072df0b5135f890602e00af02b94c7036818f1bc86f7278cee8031134149c526e2c9c394564038d3cd531d419d06225c14164c481c856f4f0556449d32708a814cd8f001668f3b2e940c22ccc9d66e7db936e99b826da95674b7083a) else (if page < 32 then 0x9cc6334501951514d871b602c90620d8c03553da0814341080c342154d10b498c5540c0c0ec530833a0ce41fd04f03801c10bd70e04e172c2cd771b9c36d2f40ef304e01350e080634d5c194068470203a4185017942008081a40d143440d1c2c80e1c9e6475479f48309111c30277 else (if page < 33 then 0x3844bd308240290660a7c4a601300ce0184061c33731a520f0d4006501980db16605c8083054449ac1340dd41a303b458e04c40e31b58a7903c006d347529935900ee319012d080401c081054a3be4f0408000e8163c6fb00a01fe277433c157c0ea03aca86273c9bd07fc5ec4dc4208 else 0x723c064008c9d1276c01d04dc13b009013604e401f064813a3bc059c050001b0d840713c08f010d9d343444c3563628365050854304cc14d081c13241710634b6c5f000800ef36680220085421016c5960d0c04e))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0x40940b050f907c06b894705b89550ac80af38781e258047cb1f753d60010005064d060040cc5902b40ae565cfd119b0c51174c200314d404587c63406457fa2bd072d3515573348c630049c0cd09f40bd34a43e000754b1401888659a06324d98cb84174e2134284710780cc414fc437 else 0x4d5561e5bfc28130b80e839e42b45fec0e61fc8d3d03d01db3b715b61adc0b218e970a56f035760740e7101121b10081d403cc27856e87eb084816f07615b75bf16130ad43721cc15b83bb8275603c1f519780ab04ac22e62106571960adb422c6860810201076860808901863b894e5) else (if page < 3 then 0x18c46390a092b4034042206acd1c08615c0068560841c4e930a14b2d04b42860aa5201033c12e40102a8585c2833bc8d1e57443f517c429f36f16150fa0c7d61c81373edc17c1f3ca50322810d02c4a532dd03fd05fc18c0298160223817d50c12c3583cb1f606587003652b64f24d07 else 0x5fe58154c88d7402b0c564c5982310c06113ce0f373dfcfc34c3171d5ff01b0368c208060516d01a021753d113355d9101032d81c08c46544c8465302d063334154eb0dbc0bb06a41ac509998c06747bc4d34d0b2b294a645d81a7547492010cd17133c83561f100631cc540618bc9f9)) else (if page < 6 then (if page < 5 then 0x4ddcae00e1894825acdb734ad5eb02f80a91944001387d61433cd70f4c2c6c85c39525581d2b758087a806140ba2af0e8758487ae58fc7c92b683fb0791499062829856f542a311c7e81f5c29705c8edb41d863804a8c4b07e47c550900d107c40c705c0c500388e1c0f7934f343d816 else 0x45d1eb77addeb703a40b97adcedd7adc0bf7adc92139e8b107adc0c07add4170a5161050ed7057add1737adc0e010003ea311162154b9eb7190c00331b52bc162d42731016f90430ad67add523037d1ef30fd4d7507d5961fb8c37062d06950dd0bf09dd5b15c1c1e330e0d9b3ba0924) else (if page < 7 then 0x38deb756f8d241171eb77addeb706781960a48bac28503fa2bf8a017addeb77addeb71ef5eb77adc10b7add2aa0fbce250368d9c56d15bf09d81801a406555c0980e580011a1989eb703c9eb77adc18e36740a803283e4029d70c7add70b7adc0b37addeb77addeb7340c0c97adc1be else 0x7adc0f57adc1147adc65218d5eb77addeb77adc63607656d41964c5731b0cdc41c819403740aa7addeb7028ce6b04a16cc0295eb703a96cf7addeb737f410a7addeb703311e97adc7ca621deb74acd0874978afd54ad52c5fd8656414d5c20a5905a2eac1731ed8cb91a296f14aa5eb7))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x48dcd2a7addeb77addeb77addeb77adc7b57addeb71975eb77adc1eb7adc1777addeb73b59eb77addeb70fe08cf7addeb77add2a607f028056c8c581ec00c81e91eb7030507b1ecc0eb7addeb7030deb703155b37addeb77addeb77adcf057adcac92c100530a91eb77adc1a6105deb7 else 0x7addeb77addeb77addeb72835eb77addeb74199eb77addeb77addeb77addeb77addeb77adc18958a9eb77addeb77addeb77addeb77addeb77adcba97addeb758a5eb736c1eb77add58f54b52ae7addeb77add61d7addeb77addeb77adc3f17addeb75bd5eb70a79eb77addeb736c5eb7) else (if page < 11 then 0x7addeb77addeb77addeb77addeb77addeb77addeb75825eb77addeb75b3949207e03e65be83d57addeb73b69eb70795eb70a4deb77addeb77addeb77add6167addeb77addeb705f9eb77adc79f17e5eb77addeb77addeb77addeb71071eb77addeb77add60b7addeb77addeb77addeb7 else 0x7addeb77addeb77addeb77addeb77adc1647addeb77addeb77addeb77adc79d7addeb77addeb77addeb77addeb77adc7af7addeb77adc7bf7adced858611fd7addeb77addeb7058deb77adc3d75829eb77addeb77addeb77adc06c7add06d7adc95045956227add6ca7adca130844b0a)) else (if page < 14 then (if page < 13 then 0x3ba8bae01b9eb77addeb77addeb77addeb707fdeb77addeb77addeb77addeb77addeb77adcb0b7addeb707f9eb77addeb77addeb77addeb77addeb77addeb75865eb77addeb72e89eb77adc17a7addeb747f9eb77addeb77addeb717dd3ce7addeb745adeb77addeb7060deb77addeb7 else 0x7addeb707c02af7adc284065deb739b8ae40a9deb77addeb77addeb77addeb753f9eb77add4597add44006a1eb739bce707adce6d7addeb77addeb77addeb71925eb77addeb77adce717addeb77addeb77addeb77adc11f7addeb77addeb77adc05e7addeb747a1eb77addeb77addeb7) else (if page < 15 then 0x7addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77adc3d927e16032badeb77add6050609eb77addeb77addeb77addeb77addeb77addeb7 else (if page < 16 then 0x62c1eb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb72b65eb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77add1f27addeb77addeb72c9deb77addeb77add1f0 else 0x41cdeb77addeb77addeb77addeb77adcae17addeb77addeb77adc10e7addeb77addeb72b71eb77adc1f77addeb77addeb77add0637addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb72811eb77addeb77addeb77addeb77addeb7))))) else (if page < 26 then (if page < 21 then (if page < 19 then (if page < 18 then 0x7adc29d7addeb77addeb77addeb77add1727addeb77addeb77addeb77addeb77addeb750e0d3b2b05eb77addeb77addeb77addeb77addeb74781eb77addeb77addeb77addeb77adc6417addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb71915eb77addeb7 else 0x7addeb77addeb77addeb77addeb77add6fb0481eb77addeb72ae9eb77addeb77addeb77addeb77addeb73451eb77addeb77addeb77adc20e7addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77adc29c7addeb77addeb77addeb77addeb77addeb77addeb77addeb7) else (if page < 20 then 0x7addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77adc1fb7adc9e27addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb7 else 0x7addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77adc1fa17cdeb77addeb77addeb77adc9f77addeb77addeb77addeb77addeb77addeb77adcc4d7addeb77adc68c7addeb77addeb77addeb77addeb77addeb7)) else (if page < 23 then (if page < 22 then 0x7addeb77addeb77addeb77add52a7addeb77add41e54c1eb77add2ee7addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb7 else 0x7addeb77addeb77addeb77addeb77addeb77addeb77addeb71f982877addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb72b31eb707b9eb77addeb7) else (if page < 24 then 0x7addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb7 else (if page < 25 then 0x7addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb7 else 0x7addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb7)))) else (if page < 30 then (if page < 28 then (if page < 27 then 0x7addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb7 else 0x7addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb717d9eb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb73a29eb77addeb77addeb77addeb77addeb7) else (if page < 29 then 0x7addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb74159eb77addeb77addeb7 else 0x7addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb70dc5eb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77adc1a07addeb77addeb77addeb77addeb77addeb77addeb7)) else (if page < 32 then (if page < 31 then 0x7addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77adc6697addeb77adca027addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb7 else 0x7addeb77addeb77addeb77addeb77addeb77addeb77adc1f67addeb71f9deb77addeb77addeb77addeb705b1eb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77adcba47addeb77addeb77addeb77addeb77addeb77addeb71a49eb77addeb77addeb77addeb77addeb7) else (if page < 33 then 0x7addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77adc64b7adc68f7addeb77addeb77addeb7 else (if page < 34 then 0x7adc1ef2b442797addeb77adced0019c3e57adcad07adc6655c056c956b9eb72b61eb77addeb77addeb7091deb75c241f44c4deb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77addeb77adc1177addeb7 else 0x1eb70dc161a0e5c2093a497007addeb77adca057addeb7479d1f559e5eb72b1cb7747b424847892f046290797adc1ec2de541a))))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 17 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x4b42332d088cb015803c01800b40540240064b015806c01e00c005a02a0124b015806c01800b40540240064b015806c01e00c005a02a0064b015806c01e00c005a0240066d01e80b4057e80b405600db4056025006cac2372b081d782ac05e02bde06b01780af681ac05a02b9501a807402e01600ac04400a9502a80d403a01600ac04400a9502a80d403a01700ac04400ad602f01680afb01780b40572908cca42232803400e006002901300900112805400e006002901300900112805401a007003001480980492805401a006002901300900112805401a007003001480980112805401a0070030014809001152069014809ff01b80bc04f9c06e029013ee029013801f380bc052027dc05e029013fa03501680975014809400b680a404a005d405a029012c7013805c01e008003a01400646c20719088c600b0038010006402c01400446013005801c006402c01400446013005801c008003201600446013005801c00800320140044c8084032017ee05701b805e2c09601b0078030017009001a2c09602b0078030017009001ab80dc032017ae01900b801f700c805c00f5c03e01900bee01f00c805e2a1038a02500a801c00c00540240048a02500a803400e00540240049502a806402b2a03500c8056a80d4032015d4032015002ea01d00c80561a10386023009802c00e0034014004,0xf970f810f6b0f070ea30e3f0ddb0d770d490d1c0cef0cd90cc30c940c660c380bd40b700b0c0ade0ab10a9b0a850a2109bd095908f50891082d07fe07d107a307760748071b06ee06c106940667060305ed05d70573050f04ab0447041803ea0386032202f402c60299026b023e022801c401600131010200d400a7007a00640000) else (0x2e407203701af901c80dc06bc80dc06a0298203901b80d66e12f9b84a6080fc0720379b02d807c03801b80c804c0169b02d80ec03e01c00dc0640269b02d80ec03801b80c804c0169b02d80ec03e01c00dc04c016ee037013805edc07e03700bf701f80dc02f6e037019805fb80dc066017ee03f01b80cff01b80cc02f6e03901b805fb80e406e017fc07203700bf2037019805e6a12d9a84a66a11d9a8467c81d40720359a02d007803801a80c80480149a02d00e803c01c00d40640249a02d00e803801a80c80480149a02d00e803c01c00d4048014ea0350128056d40ea03d01af501e80d402be80d404a015b503a80e406b6a03d01c80d7a80f4072035ea03501980575019809402bd407a035019fa0350198056661179902c80e403a01a00cc0440129902c80e403a01b00cc044012b301b80d4067cc06e035019f603701a80ce5e12d9784a65e11d9784665e1119701b807c03001780a804c00e9702b807c03001780a804c00e9702b80dc03e01800bc0540269702b80dc03001780a804c00e9702b80dc03e01800bc05400e9702b80dc03e01800bc04c00ede03f01780aff01780ac01f780ac04e00f9684a65a11d,0xd8e0d5f0d310d040cd60cc00caa0c7c0c180bb40b500aec0abe0a8f0a610a320a0409d609a9097a094c091f08f208dc08c608b0089a086c080807a4074006dc06ae067f0651062405f505c60598056a053d050f04e204cc0468040403d503a7037a0364034e03380322030c02a8024401e0017c011800b400860059002c00160000)) else (if page < 3 then (0x50010004101f00f007003001050018004101f00f007003001050018008002080f807803001050018008002080f807003001050018008002080f0070030010608204082021c104081040738208102080f70408203d01cc0810407a039c102080fc07b0407e03d01ccfc22f820bf02080fe7c0be03f00fc074036017007afc0fe03f017df81fc07e037bf01f80dc05ffc07e037017fe037017807ff01d80dc05f7e07f02080fefc08203f017ff02080fc05f7e04101f80dff810407e0378203f01b80bf0417a04101ecf017807c02000f40740340165e81f407a01dbd01e80b403bf407a02d00ede81f407a035bd01e80d403bf407a03500ede80f406a02dfa03d01a80b7d01a80b403b7a04101e8077e810407a01dfa04101e80b6080f405a01dfa04101e80d6080f406a01df4076035016c101e80ec05b3908bc081e40820399c02e008003901b00d00500189c02e00f003901b00d0050018b903c80e4053e407202900cf902080e40537207901c80d7c80e406a029e406a02900cdc8104072035f204101c80d6e40f203901bf901c80dc0337203901b80a7c80e406e029f204101c80de080e406e019,0xd4b0ce70c830c1f0bbb0b570b280af90aca0a9b0a6c0a3d0a0f09f909ca09660937090808d908ab087e0851082207f307c507960768073a070b06a706780649061b05ec05bd058f05600532050504d604a8047a044c041e03f003c30395037f035002ec02880259022b01fd01ce01a001730144011600e700b9008a005c002e0000) else (0x37817c09e04bbe04f025811e9a149a685069a12da684a69a11da68446980cc03601700a004d0250112980cc02e014009a04a0220032980cc03601700a004d0250032980cc03601700a004d0220033340da05d026dd026811401bb40ba04d022dd026812c01bb40ba04d025cd025811401bb409a04b022dd026812c08b4b08bed03581340974a035016809c04c02581080154a06501a80b404c02581080154a06501a80b404e02581080159604f026812f5813c09a04bb604f026812e92137a484b692129a4846692111a403200d0058028012408c044a403200b00500248118088008a403200d0058028012408c008a403200d00580280124088008a3845e8c0c60330158090047021001b1c0ce04f023e3815c09e047ce057027811f1c0ae049023d7024811c00f9c0ae049023cf024811c00f9c09e049023d7027812408f45081d1018806402a013008a04200262819409a045ca0550268117140aa049022e281340920459a049022801728134092045aa04d024811682137a084d68212fa084b682129a0847682119,0xc4e0c200bf20bdc0bc60bb00b9a0b840b6e0b0a0aa60a4209de09af09810953092508f708c9089b086d0857082907c5076106fd06ce06a00672065c06460630061a060405a0053c04d80474045e03fa03cb039c036e033f031102e302b502870259024301df01b001820153012400f600c8009a0084006e00580042002c00160000))) else (if page < 6 then (if page < 5 then (0x790308164093b205902a8067640f205902af902c8154033b206102c8157081640aa019f206102c8157081640aa049d903c81640afe40b205700ce102c815c033e40c205902be102c815c093e40b205702ae102c815c0ab570a4d5c2835606b01d80bc05802b814808d5606b01d80bc05802b811802dae05f02b805fb817c0ae017be057023805f5c0ae05300bf702b814c02f5c0a604700bdf02b814c02fae05902b805ec815c08e017be05902b805ec815c0a6017aa84d6aa12faa8477c81d40b2055c205d02c8156a80d402e01600aa0520220052a80d403a01700b00550290052a80d403a01600aa0520220052a80d403a01700aa0520220052a80d403a01700b00550220053540aa04500af502e81640abd40ba055029d4c22f5203901680ac05402981080255206901c80b405402981080255206901c80b40560298108025a605702a814ed815c0aa053a785369e149a785069e135a784be9e12da784a69e11da784469c0ce03701780a004f025011a9c0ce02f014009e04a023003a9c0ce037014009e04a023003a9c0ce03701780a004f025003a9c0ce03701780a004f023003b7817c09e047,0xd4b0d1d0cee0cbf0c910c620c340c060bd80ba90b7b0b4d0b1f0af10ac30a950a7f0a690a0509a109720944091608e708b9088b085d082e080007d207a4078e077807620734070606a2063e05da0576051204e304b504870471040d03a90345031602e802d202bc02a60290027a0264024e0238022201be015a00f60092002e0000) else (0xe104081840b30206102c8086040c2059028f082040c205d810308174043c206102e8166040c205d02cf081840be05981030817c0b3c206102f8176040c205f02ee102f81740b35f08bf0837c0c205f8103f81840bf5e06f01f80be05a02b013803dbe07f02f813f7c0fe05f02bef817c0ae04ffe05f02b813f7c0fe06102fef81840be04ffe06102f813f7c0c205f02bff030817c0af840be057027e102f816c09f5d0a5d742575d08bd742070207d0308176b80dc03e01800ba05a02a0132b80dc03e01740b40540260073740ba04d00eee81f40ba04dfa05d0268077740ba05500eee81f40ba055fa05d02a8076e815409a01ddd030817403bba07d0308177e81840ba01ddd030817409b840ba04d00efd030817409bba06102e8157081740aa01dfa06102e8157081740aa04dc205d02d8137081740b6055ac845fe41b207902cc081e40c2059ac03600c005902b0150090018ac03600f005902b0150090018d903c8164033b206102c8067640f206102cf90308164033b206102c812708164092019,0xc200bf10bc20b930b640b350b060ad70aa80a790a4a0a1b09ed09d709a80979091508e608b70888085a082b07fc07ce079f07710743071506ff06e906d306bd068e062a05c605970568053a050b04dc04ae04800451042203f403c503970369033a030c02de02b002820254023e020f01e0017c011800e900ba008b005d002e0000)) else (if page < 7 then (0xda06502680b7e81b40ca02ded03881b405bda0710368137881b409a02ded03e81c40dbf40e206d016fd03881b409bf40e206d032ed035813405bc40da06b016f103681ac09b690b1da42a76908bda01d007003481980c80480147481a4092029e903c81a4053d20790348127c81a4092029e903c81c40d3e40e2069014f90348194053e40e2069032f9034819c053e40e2069033d9c2c3670a0d9c2536607301d80dc068033811804d65094d901c807403601a00ca04401258c2bb630acd8c2a7630a5d8c27b63099d8c2576308dd8c22f63081d842af610aad8429f610a6d84293610a0d8426f6109ad8425f61096d842536108ed8423361088d8010006102f01700b00500105801c008003081780b80580285801c006102f01700b00500105801c008003081780b80580105801c008003081780b80500105801c008003081780b00500105801c008003081700b00500107082040c2051,0xabc0a8e0a600a310a0209d409a509770949091b08ed08bf0891087b0865084f07eb07bc078d075e0730070106d306a506770649061b060505ef05d90575055f04fb04e504cf04b904a3048d04770461044b0435041f040903f303dd03c703b1039b0385036f03590343032d0317030102eb0287022301bf015b00f70093002f0000) else (0x7a81f40ea055fa07502a80d7d40f207501afa81e40ea055f207502a80d7c81d40ca035f20750328157d40fa07903afd03c81d406bf40f207502af903a81cc06be40ea07302af903b81d40e7710b0dc429f710a6dc42837109adc425f71096dc423b7007802000e206e03601400617007802000e206e03401400617007802000e206c0340140061e208103881a7c40e206d034f881c40de069f103881bc0dbc40de06d034dbc22b6f081f883bc0e206fb703b80fc07003781a80cc04eb703b80fc06f035019809c02eef037813c05fde07f03780bfbc0fe06f027ff037813c05fde06f03380bfbc0de067027ef033813c05ffc0de067017ff037819c09fbc0d604f017f781c40de02fef03881bc09fc40de04f017f781fc0e206ffe07103780bff81c40de04fef03881bc0cfc40de067017f1037819c09ffc0e206f033f103781ac05fc40de06b027ff03881bc0d76d0b1db422f6c07601f00e006d03501900996c07601f00e006d03501900596c07601f00da06a0320130059da06d02680b7e81b409a02d,0xc230bf40bc60b970b680b3a0b0c0ade0aaf0a810a530a2509f709c909b3099d09870971095b0945092f091908b5085107ed07be078f07600731070306ed06d706a8064405e005b105820553052504f604c70499046b043d040f03e003b103830354032602f802c9029b026d023f021101e301b5019f0189012500c1005d002e0000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0xbd01f80f807b03901a80b403abd03e80f807b03901a80b403afb03f81ec077f607f03d816fec0fe07b035ff03d81cc077f607d03d816ef2171bc8586f2157bc8556f214fbc8536f2149bc8506f2137bc84d6f212fbc84b6f2129bc8476f2119bc8446f00f804001e40ec0740340162f00f804001e40ec07403400e2f00f804001e40ec07402c00e2f00f803c81d80e806802c00e2f00f804001e40ec06802c00e2f00f804001e40e806802c00e3e40f207501cfc81e40ea059f903c81d40d3e40ea06901cf903a81a40b30207903a80e6040f2075034f903b8164073f208103c81de040f2077034f903b81d4073e40ee075034c081e40ee075bb85beee1038103f81e40ef7607b01f80f007703901980adee07f03b815ff81dc0ae037fe077039815fdc0f207701bfb81e40ee057f207702b80dfc81dc0ce037f2077033815ff81e40ee037fe07903b815fc81dc0e6037ba85b6ea163ba840e040fa07903add01e807c03c01d40e406402a5d01e807c03c01d40e406401a7a81f40ea035,0xbec0b880b240af50ac60a970a690a3a0a240a0e09f809e209cc09b609a0098a0974095e09480932091c090608f008da0876081207ae074a06e606820653062405f505c70599056a053b050d04de04af048104530424040e03f803c903650336030802da02ab027c024e022001f201c4019601680152013c012600f70093002f0000) else (0x35413a09904ada8274132095ce057027811e08a043003b3015809c046822810800cc8054026011208604200231814c096047022010e0068082040c20418082040e20418103881840830104081e40830104081e40c30207903081060208103c81c6040f2071020c081e40e20618103e81840830207d0388106040fa071030c081f40f20418103e81e40c30207d03c81c60208103f81060208103f8186040fe061020c081fc0e20418103f81c40c30207f03c8106040fe079030c081fc0f20718103f81f40830207f03e8186040fe07d038c081fc0fa079bf85c6fe161bf8526fe141bf84d6fe12fbf84b6fe129bf8476fc08003f81e80ec06e02f00fafc0fe04001fc0f4076037017afc0fe04001fc0f407602f00fafc0fe04001fc0ec06e02f00fafc0fe03f81e80ec06e02f00fbf81bc0be03fbe85e6fa171be8556fa12fbe84a6fa11dbe03f00fa07a03a01b00b803cbe03f010007d03a01b00b803cfd03e81d407bfa07d03a8177e81d40da05d8103e81d40bbf40f607501edec2c77b08bc081fc0fa07b,0xc2a0bfb0bcc0b760b200aca0a740a440a1409e509b509850956092608f708c80899086a083b080c07dd07ae077e074e071f06f006c1069206630634060505d605a705780562054c05360520050a04f404de04c804b2044e03ea0386032202be0290027a0264024e02380222020c01a80144011500e600b80089005b0045002f0000)) else (if page < 11 then (0x7402e01600a90530290111700b005482981480880147402e01600a90530290051d00b005482981480880147402e01520a60520220051d00b805802a414c0880147402e01600a90520220051d20b905480a7a41720b1054f482e41520a5b905882a414bd20b9054829fa41620a9053dc82c41520a7e9054829c14b720a90538296c41520a7052f302d815c0a8053828804dcc0b6057029c1440860137382bc14e087b7057829c10fce0a9053821edc1520a7043d782a414e087b705782a414f720b50548297901680a80528288108024e405a02b014a0a204200939416a0ad052f282d41520a5e505682a414b6a0ad05482977817c0a004f825811c01eb8050026412c09404400636014009904b0250110018d805c026412c0940440063601700a004c8258110018d805c028013209404400636417209900cdc8264112019d905c8284133b209904a8066e413209500cec8284132095b9050826412bb209904b8227dc1ae0b704bec835c132097d605b027812e092043005b5c16e09700bdb827c12e017d705b826412f32097043805f5c13e09904bdb827c132097f506a82d412bb20d504c8256e416a09904ada02701300950490210029a809c04c025412408400a6a02d01380950490210029aa0b504a80575413209500aea82d4132095,0xef30e9d0e470df10d9b0d450cef0c990c6a0c3b0c0c0bdd0bae0b7f0b500b210af20ac30a6d0a1709e809b9098a095b092c08fd08ce0878082207f307c407950766071006ba0664060e05b805620533050404d504a604770448041903ea03bb038c0336030702d802a9027a024b021c01ed01be018f013900e3008d005e002f0000) else (0xf906082e416f820b905b8267041720b7054dc82dc16a099b905b82d4153820b905b82d70417e0b905bdf02e016e0b2053025806dec0be05c02dc1640a601b7b02f81700b7059025806dec0b805b82c814c09601b7b02f81700b7053025806dec0be05b82c814c09601b7b82dc12e037f705f82dc06fee0bf05b825fdc1720b704bdc82dc1660a7fd07a82f416b820bd05c82d6f01700b50590290128034f405e02e016a0b205200d3d01780b805a82c8128034f405c02d41640a404a00d3d01780b50590290128034f405e02e016a0a404a00d2d414a09501afa82d414a095f505e82d412b7a0b50528257d417a0b905ada82cc14a095f507982d4167e40ba05b02cc1440920197982dc166033bb05b82cc067760b505980cfb817c0b005782a814c08ebe05802bc1540a604700bbb81600af055029811c02eee05f02c015e0aa04700bbb817c0b0057829811c02eef057823c05f7e0af053823fbc15e0ab053f602f01600ad0550290119780b005682a814808c0167602f01600ad0550290059d80bc05802b415408c0167602f01600ad0520230059da0bd05680b6f415a08d016f682b414a08dbd056829405b7a0ad0528236f415a0ab046f682b41560a5ad055829411b7a0ad0558296fc1760af055f502e815c0ab0510228055d60ad05580afac15e0ad055dd82bc15a0ab,0xf680f390f0a0edb0eac0e7d0e4e0e1f0dc90d730d1d0cc70c710c1b0bec0bbd0b8e0b5f0b300b010ad20a7c0a2609d0097a092408ce089f08700841081207e307b40785072f070006d106a2064c05f605a0054a04f404c504960467041103bb0365030f02b9028a025b022c01fd01ce019f01700141011200e3008d005e002f0000))) else (if page < 14 then (if page < 13 then (0x2020ff06082fff81800bf05d02d813c03efe06002fc16c0ae04f00fbf817e0ba05b02b813c03eff05f82bc13ffe0bf05b80fffc17e0b7057ff82fc1760b7ff06082fc07ffe0c105f827f0417e0af01fff830417e0afc105f82bc13f820bf05b80fffc1820bf05be082fc16e09fc105f82dc15ffe0c105f82ef0417e0bb057e082fc1760b78083f41820bdc005e82e81680ac04e00f3f017a0ba05a02b013803cfd05e82d413b7a0b505680f7f41820bd01ee082f413a03dfd06082f413b820bd05680f7f41820bd056e082f415a09dc105e82d407bfa0c105e82d70417a0b504ee082f416a0adfd05e82ec15bfa0bd05d82d7f41820bd05de082f41760adc105e82ec16bf00c005c82d81680a801c7c03001720b605a0260071f00b905b02d015009801c7c82e4132039f905c82a4073720a904c80e7e41720a904cfc8304172039c105c8264073f20c105c8267e41820b9054e082e4152099b905a8264073f20b905a8266e416a0a901cfc82e416a0a9b905a82a4133f20c105c82d7041720b504ce082e416a0a9f905c82dc133f20b905b82a6e416e0a904ce082e416e039,0xcfa0cca0c740c1e0bc80b990b6a0b3b0b0c0add0aae0a7f0a500a2109f209c3099409650936090708d808a8085207fc07cd079e076f0740071106e206b306840655062605f705c80599056a053b050c04dd0487043103db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x1ba0cd0628237b41ba0cd062e6832c18a04dcd065831411bda0cd06583177419a0cb062f5036819c0cc0658308115d40da067032c18408a02575833419604bdb066832c097d60db066832f6c19e0cd065f403601a00c90630310091b00d006483181880880247403401920c60620220091d00d806483181880880247403601a00c90630220091d00d806803241880880247483641a20c9e906c832418bd20d10648317a41b20c9063f4832418e0c5d9064831c18bd20e7064831f981ac0ce063830810c046d7063821c08fce0d7063821f5c19e0c7023eb833c18e087c9063821c08fce0c9063821f5c1920c7023eb832418e087cf064831c10fae0cf064831fa41ca0c9062f203301900c50610210089c80d406403141840840227203501980c50610210089aa0cd0628117941aa0cd062ea832418a045e506a832418bca0cd06483175419a0c9062c001820be05e02e01600a0c105f02f01700b00500102000c105f02f01700b00204001820be05e02e014004080030417c0bc05802800810006082f81700b00500102000c105e02e01600a00204041820b9020e082e4142041c105c82c4083820bd05c81070417a0b9050c041820bf020e082fc172041c105f82e4143820bf05e81070417e0bd050e082fc17a0b9,0xead0e7e0e4f0e200df10dc20d930d3d0ce70cb80c890c5a0c2b0bd50b7f0b290ad30a7d0a2709f809c9099a096b093c090d08de08880859082a07fb07cc079d076e073f071006e106b20683062d05d705810552052304f404c504960467041003ba0363030c02b5025e020701d701a80179014a011b00eb00bc008d005e002f0000)) else (if page < 15 then (0x1f20e106c8357841b20d5064fc83641ae099d906b8324133f20d906b8327841b20d704cfc83841b20d7e106c835c193b20d706a8167641ae0d504cfc83641ae0d5d906b8354193c20d906b8357fc1ee0df06bfc83dc1b20d7e106f83641afec0de06c035c1a40c602b6f03601ae0d206302580adec0de06c035c1a409602b7b03601ae0d206302580adec0de06c035c18c09602b7b835c12e057f706b831c12fbe0d704b815fdc1be0d704bef835c18e097f706b834c12fae0d3063825f641ae09702bfc83d41b20d5e106e83641abe80dc06c03541a40c402a7a03701b00d506902500a9e80dc06a834818809402a7a03701b00d506202500a9aa0c504a8157d41aa0c504aee835418a095d506982540abea0d50698257541a60c504afa83541a60c5f506c83541a7be0db06b834f641ae0d5069f903681ac0d306102480a5e60d7069814fcc1b60d7069f9835c1aa0d3db06b83541a7dc0de068033c1940c60276f034019e0ca063023809ddc0d0067832818c08e0277703781a00cf063023809d9e0c7047813f7c19e0c7047f7837c19e0c7fd076837419bd80dc06803341940c40266e034019a0ca0620230099d80d0066832818808c0267603701a00cd0650230099d80dc068033418808c02676833418a08d,0xea50e760e470e180de90dba0d8b0d5c0d2d0cfe0ccf0ca00c710c420c130be40bb50b5f0b090ab30a5d0a0709d809a9097a094b091c08ed08be088f0860083107db0785072f06d906aa067b064c061d05ee05bf059005610532050304ad047e044f042003f1039b034502ef0299026a023b020c01dd0187013100db0085002f0000) else (if page < 16 then (0x8003841bc0dc06c02800c10007083781b80d00500182000e106f03601a00a00304001c20dc06c03401400608083fc1c20dffe070037c1b40d604f017bf81be0da06b033813c05eff06f827c0bffe0df067817ffc1be0cf04fff837c1ae05fff06f835c13ffe0df06b833ffc1be0db02fff837c1b60d7ff070837c13fc20df067817ffc1c20df067f0837c1ae05fe106f835c13ffe0e106f835f841be0d7067f0837c1b605fff070837c1b7c20df06d833f841be0db06bfe03741b40d406602700b9fa0dd0668177f41ba0cd04efe83741aa05dfd06e835413bfa0dd06a8337f41c20dd02efe83841ba09de106e833413bfa0e106e8337841ba0d502ef083741aa09dfd07083741abc20dd06a8337f41ba0db02efe83741b60cdfd06e836c1abba0db06a8337f41c20dd06df083741b60cde106e836c1abf40de06e036c1a40ca02d7c03641ac0d406402600b1f20d904c81676419209902cfc8364192059f906c8324133c20d904c8167e41c20d902cfc83841b2099e106c8324133f20e106c8327641aa09902cfc83641aa099d906a83240b3b20d50648267e41b20d5064f083641aa099,0xd240ccd0c760c1f0bc80b980b420aec0abd0a8e0a5f0a300a0109d209a309740945091608e708b80889085a082b07fc07cd079e076f071906ea06bb068c065d062e05ff05d005a105720543051404e504b604870458042903fa03cb039c036d031702c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x7883b81d80e806802c00e10007883b81d80d005801c2000f107703a01a00b00384001e20ec07403401600708083c41d2071f107683a41a3e20ef0748347c41de0ed068f883bc1da0e98083fc1e20effe07783a81cc0ce05701bbfc1de0af037ff83bc19e06fff077833c15fe20ef05781bfc41de0cf037f883bc19e0afff07883bc0dffe0f107782bffc1e20ef067f883bc1ce06ff107783ac0dffe0f107783ae020fd07883b7c01da0ea072033015806cfc07683a81c80cc05601b3f41da0ad036fe83b419a06dfd076833415bfa0ed07282b7f41da0e5066f883b419a0adfd07883b40dbfa0f107682b7f41e20ed066fe83c41da0e5fd07683ac15bfa0ed0758337f41e20ed075fc03c01d20e607203200d1f00f007483981c80a80347c03a41cc0e406402a00d1d20c905481a7e41d20a9034fc83a4192069f90748324153e20e905481a7c41d20c9034f883a41920a9f907883a40d3f20f107482a7e41e20e9064f483941920a9f90748394153f20e90728327c41d20e5054f883a41ca0c9e90738324153f20e907382a7c41d20e7054f883a41ce0c98003841bc0dc06c03401410007083781b80d80680183841bc0dc06c0340140060,0xdc30d6d0d160cbf0c680c380c090bda0bab0b7c0b4c0af60ac70a980a690a3a0a0b09dc09ad097e094f092008f108c20892083c07e607b707880759072a06fb06cc069d066e063f061005e105b20583052d04d704810452042303f403c5039603670338030902da02ab027c024d021e01ef01c0019101620133010400ad00560000)))))) else (if page < 25 then (if page < 21 then (if page < 19 then (if page < 18 then (0x3f41f60ed05ec041fe0fd07dfe03ec1e40ea06d02e80f5fc0fb07903a81b40ba03d7f83ec1b607bfd07d82ec0f7fa0fb06d81eff41f60eb05dfe83ec1e60bbfd07d83cc1b7fe0fd07d82effc1fa0fb06dc001f20f607a03a01b00b88003e41ec0f407403600f10007c83d81e80e805c01e2000f907b03d01b00b803c7c83d81e80e806c02e00f10007c83d81d00d805c01e2000f907a03a01b00b803c7c83a4172079f907483640f30107c83640f30107c83a40f30107c83a4173f20f70748366020f907b83a7e41ee0f506cc041fe0f907bff03e01ee0f207303580edfc0f807b83c81cc0b603b7f03e01ee0e606b02d80edfc0f707903981ac0b603b7b835c16e077ff07b82dc0effe0f706b81dffc1ee0d705bfc83dc16e077f907b835c0eff20f706b82dffc1f20f705bff83e41ee0d7f907b83cc1affe0f907b83cff01f00f507903901a8074fc07c03d41e40e405a01d3e01ea0f20720350168074fc07a83c81c80d405a01d3d41aa0b503afe83d416a075fd07a83540ebfa0f506a82d7f41ea0e505afc83d41aa075f907a835416bfa0f907a81d7f41f20f505afe83e41ea0d5fd07a83cc16bfa0f50798357f41f60f5079fd03d81e80f306902c80e50007883b81d80e806802c2000f107703b01d00d00384001e20ee07603a0160070,0xf020ed30ea30e4d0df70dc80d990d6a0d3b0d0c0cdd0cae0c7f0c280bd10b7a0b230acd0a760a1f09f009c1099109610931090208d208a30873081d07c70771071b06ec06bd068e065f0630060105d205a305740545051604c0046a041403be038f03600331030202d302a402750246021701e801b9018a015b010500ae00570000) else (0xd3809b4a0a4d2809332098cc80632e096ca82532a0148003fc1fc0fc07d83e81f00f707b03d01e00ef07703b01d60ea074839c1cc0e5072038c1c40e006f83781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41cc0e5072038c1c40e006f83781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e6072038c1c40e006f83781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c40e006f83781b80db06d03641ae0d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1bc0dc06d83681b20d606a83501a60d2066032c1948003fc1fc0fd07e03ec1f40f807b83d81e80f007783b81d80eb07503a41ce0e607283901c60e2070037c1bc0dc06d83681b20d706b03501a60d2066032c1948083f81f80f807803801010107f03f01f00f00600202020fe07c03c01c00c00404041c20c1040c041e20c1040c041e20e1040c041e20e1060c041f20c1040c041f20e1040c041f20e1060c041f20f1060c041fa0e1060c041fa0f1060c041fa0f1070c041fa0f9040c041fa0f9060c041fa0f9070c041fa0f9078c041fe0c1040c041fe0e1040c041fe0e1060c041fe0f1060c041fe0f1070c041fe0f9060c041fe0fd060c041fe0fd070c041fe0fd078c041fe0fd07cc001fe0fa07b03b81bc07e8003fc1f40f606f02f80fd0007f83e81dc0de05f01fa000ff07b03b81bc0be03f7f83bc1be0bfff07b83bc17ffe0f7077837ffc1f60ef06fff83ec1ee0dfff07d83dc1df0007e83e81e80ec06e01f2000fd07d03d01d80bc03e4001fa0fa07a037017807c8003f41f40ec06e02f00f9fa0fa07a03b01b80bc03e4001fa0f4076037017807cfd07682f40fbfa0ed06e82f7f41ea0dd03efe83d41da0bd8083f41da0dd8083f41ea0ed,0x17d017ba17a4178e17781762174c173617201528133011380f400d480b500af90aa20a4b0a1b09eb09bb098b095b092b08fb08cb089b086b083b080b07db07ab077b074b071b06eb06bb068b065b062b05fb05cb059b054404ed0496043f041003e103b203830354032502ce0277022001c90173011c00ed00be008f006000300000)) else (if page < 20 then (0xff81fbfa0fcfe81f3f60fafd81ebf20f8fb81dbea0f4fa81d3e20f0f881c3de0eef781bbda0ecf681b3d20e8f481a3c20e0f08183be0deef817bba0dcee8173b20d8ec8163ae0d6eb815baa0d4ea8153a60d2e9814b9e0cee7813b9a0cce68133960cae5812b92048e3811b8a0c4e28113820c0e081037e0bedf80fb7a0bcde80f3720b8dc80e36e0b6db80db6a0b4da80d3660b2d980cb5e0aed780bb5a0acd680b3560aad580ab520a8d480a34e0a6,0x580056a0554053e0528051204fc04e604d004ba04a4048e04780462044c04360420040a03f403de03c803b2039c03860370035a0344032e0318030202ec02d602c002aa0294027e02680252023c0226021001fa01e401ce01b801a2018c01760160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000) else (0x18609800c600260080018b604c00d80316809801a0062b813002e00c560260058018a804c00a00314609800c7f024c0fdf809303e7c024c0f1e009303870024c0c1ac09302b6a024c0a99c09302766024c0999009302460024c0816809301a56024c0595009301451824e8c0273009300c7f022c0fdf808b03e7c022c0f1c008b0306b022c0ada808b02a67022c09d9808b02664022c0918008b0205a022c0695c08b01756022c0595008b01451822e8c0173008b00c7d83c41c207b0388187bc1a60cb037814c097c20d306581840a604bfd07083040fa061020f883841820710308107a41c20c10348184083c20cb0608184096041df06982d40be05301af8838416607103080cfb41820b30368104067e20c105581c408202bef06082ac0de041015f782cc15606f01980af041660ab02080cc057fa0c104c81f4082019e106082640c204100cf082a413206101480670415209902080a4033820b704a810406e015804201008203fe0fe,0xb5d0b3b0b0c0add0aae0a7f0a500a2109ff09dd09bb0999097709550933091108ef08cd08ab0889086708450823080e07f907d707b507930771074f072d070b06e906c706a506830661063f061d05fb05e605d105af0566051d04d4048b044203f903b00367031e02d5028c024301fa01b10168011f00d6008d0044002d00160000))) else (if page < 23 then (if page < 22 then (0x19c0ae02700bb3015c04c0176402b809002ec305700bb0015c0400175b02b806c02eb405700d005dfc0ac03f00b3e01580780167802b00e002ce00560180059ac0ac02b00b3501580540166602b009802cc80560120059860ac0166002b008002cb605600d8059680ac01a00b2b815802e0167f02a00fc028fc05401f0051f00a803c00a3c01500700147002a00c0028d60540158051a80a802a00a33815004e0146602a0098028c80540120051860a80146002a0080028b605400d8051680a801a00a2b815002e0145602a0058028fe05181fbf014607cf805181e3c0146070e0051818358146056d405181533814604ecc051813320146048c3051d1810f00146040b605180dad0146034ae05180bab014602ca805180a3f813007e00c7e02600f8018f804c01e0031e009803800638013006000c6b02600ac018d404c01500319c09802700633013004c00c640260090018,0xa950a660a370a0809e609b709880959092a08fb08cc089d086e083f081007e107bf079007610732070306d406a506760647061805e905ba058b055c052d050b04dc04ad047e044f042003fe03dc03ba0398037603540332031002ee02cc02b702a20280025e023c021a01f801d601a701780149011a00eb00bc008d005e002f0000) else (0x1c00cc0300133581980560266a03300a804cce0660138099fc0c803f0123f019007c0247c03200f0048f006401c0091c00c80300123581900560246a03200a8048ce0640138091980c80260123f818607efc06181f3c0186070e0061818358186056d406181533818604ecc061813320186048fe06001f8081f80c003e0103e01800780207803000e0040e00600180081ac0c002b01035018005402067030009c040cc0600130081900c002401030c180040fe05b01f806df80b603e00dbe016c07801b7802d80e0036e005b018006dac0b602b00db5016c05401b6702d809c036cc05b013006d900b602400db0016c04001b7f02d00fc034fc05a01f0069f00b403c00d3c016807001a7002d00c0034d605a0158069a80b402a00d33816804e01a6602d0098034c805a0120069860b401a6002d0080034b605a00d8069fc0ae03f00bbf015c07c0177c02b80f002ef005701c005dc00ae03000bb5815c0560176a02b80a802e,0xb310b020ad30aa40a750a460a1709e809b9098a095b092c08fd08ce08ac088a086808460824080207e007be079c076d073e070f06e006b106820653062405f505c605a405750546051704e804b9048a045b042c03fd03ce039f03700341031202e302b402850256022701f801c901a701780149011a00eb00bc008d005e002f0000)) else (if page < 24 then (0x38e1bdef8367118ef4365118c600b00186cc351115ecc353d906a31502a8055a90cf444fa80cec44f13029804d9e0c9c44b9d0c9444b120290049930c4f2418788862005000831217fe1c2fbbf85d77d0b9eea16bdcc2d3b5858220fb4841f690afe0e047003ac01558836be106c1808c006554209820110008fe07e01f80f9fc0f803f01e3f01f007c03c7f03c00fc070fc07801f00e1f00f003c01c3f81c007e0307e03800f8060f807001e00c1e00e00380183f81ac07e02b7e03580f8056f806b01e00ade00d6038015b801ac06002b7f03500fc054fc06a01f00a9f00d403c0153c01a807002a7003500c0054d606a01580a9fc0ce03f013bf019c07c0277c03380f004ef006701c009dc00ce030013b5819c0560276a03380a804efe06601f8099f80cc03e0133e01980780267803300e004c,0x9aa0993096f094b0927090308ec08d508b1088d08690845082107fd07d907c2079e077a0763074c0735071e070706f006cc06b5069e067a0656063f061b060405e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x2c915fec815f6c015ac4275f8ad2213af8567109c2409200956a2abd682aad662a9d562a0882eaa14fc417548417050228015500a56207a7c207a7c52b81810c006a542058101080049d81ec0769ac4c39844af95c49b93448790c4738e445f9781bc05e8bc44b89443512cc4a21bcb00d802c436211c34210ca40d20294222068946101036500680142060fdc4970307f3250328095fc0f8c48ffc0f97f61f0891ff61f1c8c0c60237c83cf122fc43cd122fc43cff8079b220310089e70ee447fe70eefcc1db88fe3e05f00fbba1d3f703a311ef703a5ed87471e02f0079d30e44473d20e47a21c7c700b801c72037d,0x77e0766074e0729070406df06bb06a3068b0673064e0629061105ed05c805b005980574055c0538051404fc04e404cc04b4049c0484046004480423040b03e703cf03b70393036e03560332030d02f502d102ad02960272025b0237021301ef01d801c1019d01790162013e011a010300df00c800b1008d00690052003b00170000)))) else (if page < 29 then (if page < 27 then (if page < 26 then (0x54012005a3011c2801604042011004801400600243002c600598016c00bc00b3903c80e5d58e87d08e5a26be8472f9a81d406ae5c719133f2c38b899e66073019b8c1c0c4cbc58e073203900c9c08ddfbb8db225bddc6db9681b405adb46c7db06c5d8c6b3d886b1d6469fd6069dd3c68bd38689d14677d10673124c900c8024676330890f391974487210308085980c9b970c93930c6e23bc906358e817403ac6c623c68621c4460fc4060dc1c5fbc185f9bf45e7bf05e5bcc5d3bc85d1ba45bfba05bb111c440a20115be2d4887edd169443f0f027803d6a0b2621db50595b4859187013801cb28581,0x74f0730071b070606af069b06880676066506550631061905f405dc05b80593056e054a0525050d04e904d104ac04940470045804400428041003f803e003c803b003980373034f032a030502e102c902b1028c0274025002380220020801f001d801c001a80190017801600148012300ff00da00b50091006c0054003c00180000) else (0x1840a2049c2051026d102681270814409f4409e049a204f026fb01d80cf88104063c406202982031014c101880b7101680a7101780a7101780b708104043840420198202100ce101080770808403ff00b803ee80f403bd00a80376c0b73e01f9d00ec680b403a00f007002400ab601dec03bf00ee88146840431002800c004000e006002288086880271004c20098401ba0098401fe0098f007cf017803e7807c01f7807c01f7803c00f1a00d9a02d006cd00e8036d00e8036d0068016240132405200992019004d2019004c90048016900480172009002d2009003c700b801ee00f003c501280162805400b1401200594012005,0x79d077c075b073a071906f806d706b60695067406530632061205f205d205b10590056f054e052d050e04ed04ce04b904a4048f04380424041103ff03ea03d5037e036a035603430330031d030c02f902e802d302b2029102710251023c021b01fa01da01ba01a50184016301430122010200e300c300a200830062004100200000)) else (if page < 28 then (0x34411362089a1044e88236c411b4208d8d044e8823ec411f4208f8f046e782bc11f9e09f047e7823c10f5e08f043cf823c10f9a0ad046d6827411b9608bab045c7822e34117920a9044e482641138e0a7043e3823c10f4e08f043e1028812408a04302130c10f4608793043c5821e8c10bec0e6053f6077039f503980cfa81cc0a7ec0d602bde06b015ef035812fd81bc0d7b40d602bda06b025fb03681af781b40d7bc0ce047ee06f033f7034819f781a40cf9408a025ea065022f50368197a81a40cbb40d2065f3039f3819f940cb6203901a80cc064021008b5819f981975819738196e816c097c40c2051,0x762074d07380723070e06f906e406cf06ba06a50690067b06590637061505f305d105af058d05780563054e0539051704f504d304b1048f04460431041c040703f203dd03bc039b037a03590338031702f602d502b40293027202510230020f01ee01cd01ac018b016a01490128011300fe00e90092007e006a0056004200210000) else (0x1ba0db065ee836c1a7be0dd06df883841a3e20d1064f08344193e20d1066f0834419ba20cd064f8834419fc20d1067e8833c193a20cf066e9830f2c1878e0c3c5061fd82ec157760b3055fd82fc1777e0bb055df82ec167f60bd05ddf82f4177e20c1058f882c4153820b1054f882c415b820b1056d882b4153e20b1057e082c415f620af054d882bc15b660a3ab051d3828e94147c20c1050f08284133820a104ce0828413bc20a104fe0828413f4209f04cef82fc13fbe09f047ef827c12f7e09f04bee82f413bba09d046ee827412b7a09d04aed02e813c09c049022b6c13f7609fdb04ecf8276cc1272a093d0058028011c08c0446882c744143620a1,0x7f107cf07ad078b076907470725070306e106bf069d067b065906370622060d05f805e305c1059f057d055b0539051704f504d304b1048f046d044b0429040703e503c303a1038c03770362034d032b030902e702c502a30281025f023d021b01f901d701b501930171014f010600f100dc00c700b2009d0088003f002a00150000))) else (if page < 31 then (if page < 30 then (0x9403e41e20e901c00c00520260045f02e014607903b815f501680a304e02570417a0b505181c40db6205181e40ee06a03200def81600a304700ba000f1076034016007903480a6e01600a304400a3f41e20c1058028c059e20b0051810407e0378c028c13006102480e00400160047c83a01820b005180a3041700a303c80e406f820b80518264051fc0f806b02e014609e04c00db5814609e04c025fe41700b5051810407a02dfd07c82f01700b50590290069700a905181e40e2069a304481f40e206db0038014608003e81600aa05000cd8c084022009002800c004f907882e0146028f906b82e014609901b5c02c014609901458814607f03e81ec0cc064bf03f810007f03c81b80c205701f7e03e01e40e405e02e016a0a301a5e01f008003e81e40d005801a80a7ec1e60d3f707982cfdc1e60d3fb07b83cfec1d60cbef07582afbc1d60cbfb07783afec1da0ebe9073829fa41ce0c7f7074839f9418a0a5f50728297d41ca0c5ed0728297b41ca0c5e90728297d41d20e5ed0748397c81d40e60720308145e60a3f3061f5828fcc1d7ce0a3e5051f58397ec1b60cbfb06d834f6c1a60cbfb06f836f7c1b60cbdf06d834fec1ba0db,0xdc40d530d0a0cce0c850c2e0bf20b8e0b520b090ac00a4f0a0609bd0981091e08e2088c082907e007a4073306dc06a00657061b05c4055304e304720450042e040c03ea03c803a6038403620340031e02fc02da02b80296027402520230020e01ec01ca0181016c01570142012d0118010300ee00cc00aa00880066004400220000) else (0x1f40be05e02ec1640aace066032c1474609700c805e980d5064831414607d03080b6980cc03e81700a004d02200b4019a80cc062828ff41e20ee07403401600708003fc1820bc05d82c0140040ff07b036c1b00d706a82580adb00d706082dc1400990440063401600a0046022001fd80b005182300597c07e03c41600a304602000e805c02680d6c014608c03e80f406b0006082f01760b00578280081780b0051823005910028013c09a03001780b404000888014009a030016808001c00888014009e0300178080018008f106482e01600a90518223c41920a300c80265c0ae03f813c07c030017809801de20c90518220051e20c9054829814808801478833c1600af05180bbe41e20e106c035c1a00c904c825c0c00489402a00d003801b80c005e0290047883bc14607f037ff83c41c20d806b8340140060fd07883841b00d506802800c1f20d50518264069b00d705b82a414009900c7c83c41600a905182676016e0a9050026412c018ce064031c14604f024f883b414606dff077035c1a00cf064823809dfe0ee06b834019e0c6047013a980cc05181b00b805002500b6000ff07e83b81d80de06e02ec0fc07cec06a83401920b0051823c0e206dee058028c09e00fff07883841b00d706a83401740a3050027ba01b00d7068033c1920880247403041600a90530290133dc0a304680bbb8146071036813405d7007802000fe071034013c061520a303f81c40dfb00d506803341920c60440123f81c008003f81d80dc06102f01700b003e0106f836c146051024c001f20f606b82e014607d03c01d406b2803400e006e03501800bc05a0290045c02c014603901b80d7b81600a304700bbab89cf9789ae6b89de2f897e11894ffc1c20df051826012f0007883b81d00b005181e40e0069f9074828c0d2029,0x14b5146c143d140e13aa1339130a12b4125011ed118a11411105107a10310fcd0f910f200ebc0e580e020dc60d550d190cc30c7a0bf00b7f0b430ae00a7d0a4109eb09a2094c090308d40871080e07aa072c06bc068005f60593053d050e04c50461042503c2032b02ef027101f301aa016e0156013e0126010e00f600ad003c0000)) else (if page < 32 then (0x3241700b5054829814009904b010006a009002d041f008003c81d80d005801c5f81fc0c804001e40dc06102b812007d4e064831c15008703701840a00280076c832415009902e80a003bfa0f106082f01700a00205c02d41500a004081e40c20400144c025c10e03700c005e9c0fd06e03401920c7050026010e06e028006001dfa0e106082f01700b00207803241700b505482600dc06802080f807002d00e80600130007e83e41d00d805c02d40f1d00e1066832416809c04c82581240880420120030014c805c02d41520a604c82581100690240100050018b805a0270132096044021008003400c0053201700b5054829813209604401e00900400140062020c806081740aa04800eea028812408604201538014409204302100c1d80e0068031011805d02a813003b3209704200dc02fe008003881b80d004101f00f0070009ff07e83ec1cc0e4043fc03241700b504c825811008003c81d80d006102e01600a004001c00800316009c038017006102e01540a004101c80d80680280100062fc15407f035010007f03b01b80b805802b815408803e00b8053c01c00d404001e40e005001e008003a0140066a83241700b504c8258110018f907882e01520a604400a3fc1700b7059029812c036d806a82e016a09904b0220031e00e004081e4083720a904c80d8069800920430210081920b8054828c1100780144c0218108018b6043021006d9008604201235013807402e01600aa04401e008003a0140064e02000b804101f00f0070030010007402800ce106482e013209604400632416e0b50548298132096044021c06a02800c001bc014409204302100e14e06b033815006e030814008c02800753819c06e030815c0a004f023003bc41920b80548298110028b803c016c07903701a0082036004d381b80d5064831c14009804381b80a004600c003a9c0fd06e03541920a6050826012c08804381b80a004600c003800dfa0f407603ac1b80db05e01f2d015009c04b024811008402000d805001800a5c419c06e02f014009e04600764831c1700a9053026412c08804381e00ac02800c6182200f00480140063e41920b8054829813209604400a00312e08401b006002fb00d506082d41400990440063fc1e20c105180ba820a304001e40b33606b02d81600a304b81d807c038014c001c20d806a834014006002ed8028c13a095016788324146028d5051825406a015,0x1b821aeb1a871a09198b193518df186f18261781172b166d1609155814b4142a1386132f12e6129d122d11f11174112b10390f7a0eae0e170db40d5e0d080ca50c690c2d0bf10b9b0b6c0b3d0b0e0a7709e0098a08e6089d081f07ae075806e7064205690506046f040b0367031e02a10265020201c60189010b00a7006b003c0000) else (if page < 33 then (0x1f00f007002040f0041be05c02dc16a0a6052825812a036c105a02a413809904b022010801800a6482d01520a6051026412c08e04001b80d004602080e4012005a703381920c705a021c0dc061028011806800eb803c019008003701a00a00480187e83c41d00d005802b4102079030c001f00e406a03041680ad04c02201080600240110070032012008003a01800a0032000f807203501820b405682600ba01d00c70032418e09804382000dc06102e01400400180075381920c704c021c0dc06102b814003000ec905682600c205d00e80626a0f804001e40ec07403400e3f41c20d806803040c005dbc03e01c20d9064826010007601c00d4031920bc05c02c014c09804b022010e06102f8158080018003648298130096047022010e05600c001bc00f207103701a008203e01c00d403a009fe07002000fe07603701840bc05c02800f80411703901a80cc064021008b641920b405402640f205c02200e006402801200532415a0a8030817405001dfd07083601aa0d006082800c16805c01e00e006a032012008003a01400670832413209604a02200316106701b80bc050027811801dc00c003c81840b805502080f8070009e006002000c205c02c014008203e01c00c0041920c105c02d415a0a804c825811006e028011008203e01800a004001d00c0050019c00d906482a013207603401700820380140026fc0fe05402000f206e030815c07c028fe07802000fe07603881b80d005e02800f80614e064831c18008703701840ae040004f403241800a604c825811008703c81840b2048020001a9e0fe04001fc0ec06e02f00fbf41e20ec074034016008103c8187a01a00c9060026411008703c81840b20480207c038010007903b01a00c205c02c00e00136107c02000f20760340160071920c005a02a413209604402100f206e028012008003c01c00c806002401000740300140070033c41920c005a02a413209604402100ba0480200074030014f806483001680a9053026412c076037010407c03801a00b003a0170048017f41e20ec07403841920bc05a0270132096049022010807c0240060029d00c905a026411006102e812006801de806a83341920990440123a01b00d50668324110048f1074032416809904b022010805d02400d003a01800a7c03c01c00c005a01b80d004101f00e0068009f006002000e206e034014008203e01c00c0041700b505682a414c0880144e01920b5054829813209603c00e406c009002e402a414c09904b022010806e034014009003e01c80d806002c014008003a01800a7f83b81820b0057829811c02ed506482e01580a90530288132096044021005002400c7c03801a807802e8077e01e00e006a01e40ec06802b810407c03c01c0027e01e00e003c81d80d005802080f8078038004d041e008003881b00d005001857028810c0840175882a408002ebc03e01e20e106082d015009604402100ec05d02400e005001d00c0053b41680a5051021005a024e106e03601a00a004081e40e3700b405002701320960440210030014,0x22d122882218219b20d020381fc71f571e4a1dbf1d1b1c901c3a1bd61b801af51a3719ba193018991842179e174816e5165b160515a11524148d138112ea126c11d5115710a610420fd20f3b0eb10e4d0d1a0c5c0b6a0a850a0809b2095c08ab0814077d0727068f05830520046f0426038202eb0287024b021c013600e0007d0000) else (0x6a03241700b705a82c41520a6050026412c08e044021c10007903b80f006c02800e8060012006002e482e016e0b505802a414c09904b022010e07903b80d80500180035882700f007003501700ac05482980f204101e80e403a009002ff83b816e0b0057829810e02eff07702dc1600af053023805d6a0a905302640f207602080f007201d00b802400bc00d405b02000f205001e00d804001d00a0033801a808604202000b005001e008003a0140067003601a80d0064831814c0a204b024811c08003c80f003a009002f0035016c08002c0140078036010007402800ce004001840b005502800f004001d00a0032c413806402d415209904b01e40820390130074012005a082b80fe07101f00c005e0260077002000c205c02c014007802000e8050019f00f007483981c80c803c8122c00e004001fc0c205802b81400414104e017007802000e80500193807402e009002e082c014c09804701c40de04f00c7403541920c60530258110087024001ba01aa0d00648318110048e806c83541a00c906302200910007f83d01c80c906382f01600ad053029413008703e01c40de018fd07883241820ad05481bfd01b80d806a833419209402a6082e016a0b004c02040f20710200063f41c20c105c02d4160040f906c832413006000c4b015809802080c005402400e8060019aa0a8050027010207c03c818408003d01a80a003bc20dd06a82d015003801900a004802000e80500194c06602a00d805c028011005000cc105b82d014009c04c825811008400c0052820c9054018407803001500a004802000e8050019fe0ee06d833c1920870277f83b81b60d0067831811c04efd07883241820ad03781a6000fd07883a01a00b405802941440840380093e01e20e006483001680a9053026412c08003b010007003200e802400bc20dc06c034019c0c005002000ec071030015c08c04001f0027841b00d506482a414009504402040f2048020d801e20e807003241680a604c825810007901a0074012005bc05c029c14c08e03e01c20c905a02a414c09904b02000ec04101c00d003a009002ff83f41e80ec070837017807cb803c01920b4053025810e08003f81a00680090037c038010007903b01a00c205e02c0140070020c905c02d41520a604c825811008103c8100050018e006482d014c0a204b024811c08803c8164068005,0x1aef19af18d7180b17a8174516a1160a1573149b1404137a12c8125711cd116a10f91095105b0feb0f6e0f180eb50ddc0d860d230ca60c500c070b890ae50a4109d0094608a1084b07e8079206fa0615054a04b303f402e7028401df014800a40000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2160 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<7311 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i else 0x10020001a202410240418102800000000000001040010021000260
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<7312 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<7312 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<7312 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<7312 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<7312 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<7312 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<7312 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<7312 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<7312 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<7312 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<7312 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<7312 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<7312 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<7312 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<7312 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<7312 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<7312 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<7312 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<7312 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<7312 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<7312 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<7312 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<7312 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<7312 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<7312 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<7312 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<7312 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<7312 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<7312 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<7312 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val)<7312 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val)<7312 ∧ rawSeed (1984+i.val)=rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val)<7312 ∧ rawSeed (2048+i.val)=rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 48, refAt (2112+i.val)<7312 ∧ rawSeed (2112+i.val)=rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<2160) : refAt i<7312 ∧ rawSeed i=rootMask (refAt i) := by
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

theorem seedOk (f : Nat → Bool) (h : ∀ j<7312, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2160) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7312, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2160
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x81f070381b8c0ae60ead035881c040dfe090d049782d4c10c2110381cf83dca15e3055106e78372c1b8e0dc106ab802dc1a9e0d3d069d834e41a6a0d1b034b81a840cfe110704b1844640ae6054101dc843fc22360303018d80ca407ca0231021f8440c07a603d1073482bc41c0e06e30586813e41e42111f81d0844760df20716888dc34ec1a620b0505d984444073e043f004580904046103b9869e834e4175a03b90181839a406360f54888cc15441b9e0dcb069e834ec1a72082b02b181b6c077210ff088880c0c065203e5011880f4c113e05d5072a819e41c4a1115058680e841e421117838a82bfa222b03a701cf80e8c2227071505ca444461a7a0d3b069882c1417660b0781cf83ffa07730d3d069c82eb4160e0ba505dc80c0c059e031b025d812941eaa03b901da8443e0e2a0717071281fd61d0a07f48883c19fc1aae0d3d069d834e41a620d1b073b8207c1fea0e0702b981b8c0a8a0541035881c041bae0303018d80ca408de110700458218410fe03cb087f80e7c08a2110d81f682efa220f0b010731808c210c30d3b06988022c10c203bb01dc82e521cc70b010585c0fb416150dd7857580504176106d586888346c1de20d3d069d834e41a6a0cfb0677840741f4a0575041581b640db606d5088383ef4146a0fdb034b81a840cfe030304b180c6c07ca0fab01e980f4406f6037708848199c0cb60dd707038375409f20dc9070a8398c221707ad03854375e1f560dd706f48372416b20f2105b24442615e20af9857c828dc1b911107869e834ec1a720d31068d813d41bc60de5082080c0c063603e50881819fc15ee0b4d05a2844160746008a833fc1a5c0cfe06a08881c34f41a760f5501e980f4415e210fb8586843a6073a0afe8578c34ec1a62009301cf801c415e10f55869d834c4160e0b8f07aa82ee2208310e905d64047e1a220d0f0679833bc00420123008f4295e1a360d0f030b801940a2e0fc9087683ebc217a0cff0681834441a7a0d39069a833ec19de10d1052b8035c01b210f708758392c1c5e104102a88346c21da0faf029b81de421f510f786a7843d4006610c5011f82d2c17320231031f843da21eb110305a382e640c7e10f48881c0a7c05620b4b0880c18fc176110fb806b8353c1a7a0d3b069c834d41a6210f307e5843fc21f6003308628026c16960b05004581a5c0d42039f033f82eca21ff0d3b069882d1c17320b97058081a5c0d42067f05d080e7c21fb008b025983b2a21f700d9006b80a7c05620b4b058282e8c17620697049982ecc073e008b012080f6c096603d30252810fc21f3024d011a443ce1a9e10f3001984314047e0b4b05cc808c41fea10f781f682ec221e710f305a382e641fea10f5815482e7a21e7029f015882d2c21e30ff505d8441061a360fc9087683ebc1a7a0d39069a83e940afa057507e5820ac208205c5029e814e41bda10ef836a813d221db0faf03cd814dc1c5e0b47013982d2a20830d1b07d7834f41a720d350820838bc21d70b47086582d2a20830d1b07d7834f41a720d35029b81de40daa04f506f18379421d210c5069e834ec053e02a905a382e5c16020b9f05c481a5c126602cd01d184104174104bd825e80f4a21d30d3d069d834c4160a0b8d01d183ffe01160fad81ed80f4a14af0d1b06878145c0c2e0fc900328351c19fe0d11069e834e41a6a0cfb0679833bc004210d300918047c1f5a0fff071782ca20a2f0065030b842f41a9e0d47067f8340c1a220d0f0689834f41a760d39069a834c41a360cfb067783ed4168205170725838bc0a6e053d028082dac04f60a57006b8036411aa043b086d81a5c0c7e0b7501588439e0462023f0320800ca21b704eb04ae82dba11ab0b410717814dc0a7a050105b5809ec1c960f3d02a882bec15c20d57032081a5c0d4208d5033f82ddc21b60b7500a080fb415c6023102a08090408d60573004581144073e10e3841182dc221b70b41035081a5c0cfe0b77057d83fb41fea0b6f05b880c0c073e10c9818d8022a15c30b6b05a08353c15c2063f05ba80fb41fcb02b107d943f3e047e00328570c2dac1682069707ef82b821e7b0b410717814dc0a7a050105b5809ec1c96101d07f2815f40aea0ae302a28171411ae0697035083f7c0cfe0b7705708050416ea0fed07fa82dbc16e210c3018183ac407ca04f507908382e1bca0b688570c2dac16820d4f0019808fc046203ed05ba83fb4218a0b6e852bc344c16820e4b067d83ed41a220d0f068d833cc19de002105958048c0aa6011f021bc172c0af90065830b842f41a8e0cff0681834441a1e0d3d069d834e41a6a0d31068d833ec19ee0cf50679833bc0206010d009083e44004201230197843241f5e0fc9021b8434c02d2012d06ab804cc02620a5707db82cd416620add02a8809cc1f9e0e4502a082bd40636032902b98022c01260231040f8019407d203f3086d82cda14af0e37068d8343c0c2e0fc907d7833fc1a060d3d069c833ec0aa60a3502a08391415c20a57021882d841c120e0b02eb42d861fb603030194808c41fb90ae1851a839141f5e079b079e814e41bea0e0902d183f6c1bb2027305ad8372214af0cfb071b8154c146a054102a78346c1a1e0fc907d7833fc1a060d11069e834e40ae6082b040f8438c1e7a053906fa838240b460fdb06ec80c0c1b92032901f282d6c16c20230851ac2b84146a0a5706e44438e0f2e055302a7838dc1a7a0d39067d820ac0ac6081f036d8438c0b9a05d7086a8382c08a20fdb0872c11bc060510e3869e834e41a360cfb0704814a41fb6030301f2811bc08a20b6106e4843861baa0dd7070342d861a7a0d3b067b833d416b60b61057c80fa407e610df81e984376072610db81cc8363221ab089f01fc82e7a21a70e3707d7843340aa610d28866c3ebc21a2079b029c838241fb6027307ee410de1a360d0f067d8040c1f220617085e8351c19de0cf300108048c065e10c907e483ebc02420cff0688834f41a720d35080e83e9421b610d5021b8433421a210dd06f78380421bd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xcff06818344c1a7a0d3b069c833ec0daa014707de82d841fb606970350819fc087e0303018d80f9415e2096307d58227c07a203d302ad8196c0b5205bd02b981504146a0377036d837241cbe0e6105ab839bc0dc506db86ea828fc1cde0e0682dec158c0db605d50703816f41baa0e9906e44156e1a360ef102ad844241d660b6382a0815ca15e30fbd07788207c1fea057302a0828d402820337852582d8c1b91014786ab802dc1a920cff0681834441a260d3d069d834e41a620cfb067b833d41b8e0dcb06e78154415e20b4705a582bdc0606031b019480f94011600930118836cc087e03f901f680fa407e6111905a680e6407a20d8d003880cdc028d111985a8834c415ee0d3b00458346c1cee) (ReplayFast.packedGroup 2 0xc9f0adf02ad8373c0aa20563037182bdc0d620093003880f0407a20b4c81e0c34c41a760af70045820ec0b5203c101cf822140b7b092f05a9416a61ee608790436821820ab710ef02ba4051e02860d1b06878185c1f9210ed07d7814dc0a7a079703bc83824028d014383278190402860ade80a3c34441a360ef106ab802dc1a9e))))
def a0 : List (Nat × Nat) := [(50,0x16a0a904c81e408203900e805c012005), (143,0x17009602000e406c03400f005c012005), (161,0xbd05a810007a01d), (163,0x6482d816a0b0054828013209604001e40ec04001f00f40720320130074012005), (411,0x1f80a2049021810807c), (476,0xfe07803801ac0c906302fc15c08e04001d80e005c02c00f804c009), (480,0x12e07e83c41d00d006683001600ae02000f804c009), (539,0xb805a82c01520a604a822006a028), (606,0xbf83c010007103701a00a0030), (651,0x1900b505482640f203900e805c012005), (685,0x6c83241700b0054829812c08e044021c050006), (724,0x12e07e83c41d80e806802c015c07001f00bc04c009), (734,0x2020fd07883000fc040), (807,0x2e012e07e83901b20d406803241840c005c02c01580a9052825811c0880438210100068028012008804001f00f40600280130038012006), (831,0x3fc1820bc05c02c0140040), (874,0x3e01c00d906482f01700b505802a414c0a004e025812408002e016008003e01e8098012005), (1018,0x3f81c00df06b032c13c05e), (1072,0x12e07f03c41de0ae01f00bc04c009), (1130,0x1900b805a82a4132096044021c10007903b014009004402000f8060028013008003a01800a0038018006), (1306,0xac051021810802c), (1323,0x5a82a413209604001e407803900e805c012005), (1392,0x1a80c805c02d41600a004001e40b0050024011008003c010007402800c), (1400,0x7883241780b805a82c01520a0049022010c08402000f405001d), (1404,0x15c0a2049021810802e), (1411,0x7802b810007f03881a00a003e01800bc04c00e), (1413,0x1f80ae03c81d40aa02e), (1456,0x1c00d4051024810c08404001d00b80580280110040014), (1457,0x7402e016a0b005682a4110028), (1771,0x1f80e0056018007a01d), (1797,0xc8047821c09c048), (1841,0x1f80d405701e40ea02e), (1950,0x3201700b50548298132096044021c100079028012008804001800a004001d00c0050018006), (1962,0x12e07f03c019c0ae03800f804c009), (2006,0x9783c010007103701a00a0030), (2023,0xaa82700b803c010007402800c), (2034,0x6a02700fa07402c015408803c010007402800c), (2047,0x7802b810007103701a00a003e01800bc04c00e), (2080,0x1e00e006702b810006803000f804c009), (2148,0xb082b80dc03e01800bc04c00e), (2150,0x1a80c905c0288132096044021810808003c814007802000e806002800c), (2153,0x3501920b8054829c132096044021010007902800f006c02000e806002800c), (2154,0x1ea0d405a81f00f2075), (2157,0x2020c806082040f2048), (2158,0xb101c80e206f032010805e022), (2159,0x1700b103c010007203881a00c805002100c005e022), (2160,0xd00580280116088), (2161,0x1d20c805481c00d2048), (2162,0xbc838010006102e01600a0020), (2163,0x1a80c105e82d413807402e01600aa044010007402800c), (2164,0x19c0ae03f81c40de02e), (2165,0x70035018008002c014008003c010007402800c), (2166,0x1a80c905c026412c08803c8164080018), (2167,0xe906c832414c096047022010e006), (2168,0xf107003041780b805001f00c0040), (2169,0xf107003501780b805002000f2058028011008003c010007402800c), (2170,0x3801a80bd05a817408001d), (2171,0x3801a80bd05a82000f2058028011008003c010007402800c), (2172,0x2a80d403a017c0b005702a811002e014), (2173,0x1fc0ce05701c40de02e), (2174,0xfe05702000fe07903701840ae03e01800bc04c00e), (2175,0x7003581a80bc05c02c015c0a004001e40e205402000f804c009), (2176,0x1c00c105e82d40f8060), (2177,0xfd07883b81d00d005801fc0de02f), (2178,0x12e05701c409e03e01800bc04c00e), (2179,0x7c03c41c00d606a032418c0c206082f01700b505802b81520a0047021010007903b016009004402000f807a0280130074028009), (2181,0x7e83b01b60d0066832818804c), (2182,0x1fc0fc03f01e40ea055), (2183,0x3f81dc0e006b034019e0c605f82380bc04e), (2184,0x3f81e00e005702000e206803000f804c009), (2185,0x7f03b81bc0d006302380fc04e), (2186,0x7f03781a00c604701c40de02f), (2187,0x7703781a00c6057023809c02e), (2188,0x9703d01e20d406483181840c005e02e01600ae054828011c08403e012008804001f00a004c009), (2190,0xee068033c19a0c6062823811a04e), (2191,0x34019e0cd063031411c08d03f81c40de04e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x53902b9838240b920fdb02798236a2247034b06f482ebc173a04ef0185808e4176a024d073b8207c1f4a0ba706e7844260ef206de8873c0d2c2026110903cb838240a710a4981a58353c16e60b6f028b813bc09c204f3026882dac16e20b7505bb80a7c1036089100198238c11b6023f018a822bc0f3a023901858093416d9023b86888346c0c2e0ef106898343c00ca0f95067d80354217a0d47067f8340c1a760d39069a808ec1f9210e703cd814dc0a720df507178382422120a49006b81fd41bb3012d0099804c422460dc9051a83764224b054102d14448e0a6e0e0306fa83f241f2a0de9057782eec2243101d02a08373c0ae6101b82ce81b94102e08470358429261c120d11068d8185c1de20d13068783e5419f600d50679833bc00420123080d804740b9605730412829241672111b82a9837222213034b07ca8404c1bd20fdb06e480a7c148510e7868d8343c0c2e0fc9068883bc41a260f95067f834f41a720d35067d8397c02d200b700968355c026210dd051a815040ae60825086fc292414d60dc8886ec346c1a1e0fc9068980d2c19fe0d030688834f41a760d390698833dc19ea0de905d782e7415de0bbb0181840740a82031b019480f940aa205730118808e41612082b040f8227c1b6e008b05da80e64072603ad01e843e4e08160d8c872fc0d2c21a20de905d78404c21890de983cb820941f26053706e7810c61c0606de811dc346c1a260d0f067d803540c2e006501a5842f41a8e0cff0681834441a7a0d3b069c834d419e60cef07da82dcc16de051705b5810c40476026303ce8007c0a6e05390091837d41c5e0de905b88397c01ae07f50096804cc02620ae305ba815040ae6059d04148211c109610d985b383f0e07a20e9981f0807a20feb0d4f03fa4397e1656011d02a9810da1bd30d4f07e38206c0aa6057305958150401ae0ae3009681fd60066018300bd4145e0f120fc28218c344c16de0b73067d83ed419fe0d030688834f41a760d39069a834c41a360cf7067a82dac053e10c50181805a4016e012d009880c6c065203e5057182dd404620239080e81504113e0db702a8815cc15f6081b04148022c01260b7106d980f44073203ad86cc80e1e1b1a040b020140d2e1c620faf029b81e4416e50065830b833ec1a1e00d5085e8351c19fe0d0306888344c1a7a0d3b069c834d41a620d1b003282b0c14660a55054a82b141b920faf07e482b3c1596029f013980d2c15820e2f029b83fcc0ef210c5018182b34016e0143018d80ca407ca011f0118808e401ae043f01f68093415aa0ff5056880f4c07a2038707238390415720abb00388024a070f0ad1056081a840cfe0ad7079080e7c07420ac9055d839a41bd206bb038b81c540cce07f481a5c34441a360d0f067d803541a260ac507d782b3c15960273014f842f41a8e0cff0681834f41a760d39069a833dc19ea0cf306778040c02420021055f843140606032f01c5805a4025a0131018d80c94064e032901a580f9415720231011c810fc086203e901f980e1c1c920e3d05688437c15750387868882b0c14aa0a95067d828cc1b920d3d069d833dc19ea0387056880f4c07a20da706c680e64072a039b055d82b5c0aae10d881c3c344415aa0ab9068d8343c19f600d5068982b141f5e0acf056182954152a0a3306e4834ec1a620cf7067a833bc107a038706f680eb4087604f502ab82aec21ba008a821dc344415860a55054a833ec14660dc9068982b141a7a0d31067b833d40d8606bb035e82b24159a02cd01d9c080c0763039701c883632075b0d11068982b141cee0ac3052a82a5419f60a3306e4834ec1a620d1b067b833d419de03ab027a8155c1576008b0049836cc1b1a03b301d6810ea07570d11068982b141cee0ac3052a82a5419f60a3306e4834f41a620cf7067a81b0c0d7606bd056482b34059a02030104836c41b1a03b101d5810ee10fa092f056b40e1e1a220ad5055c820f41a260ac5073b833ec1a1e00d50681834f41a6a0d1b067b833d40a6e077905668093c049a043b07038377c158e01ed00f480754070e0d8d01e4836440689043b868882b0c14aa0a95067d828cc1b920d3d0698833dc19ea0de306f282aec1592020301d780ea41b1900d587eb83e4200cb051700328185c217a0cff0681834441a1e0d3b069c834d41a620d1b067d83ebc01aa043b07268392c14af0b4d027182d2a0877043b030b8420c1f9210ed07d78295c1c060e2f05a38296c16960fbd0271813640992029f02a981544169a0b5105a9808c416520af7040f8090401ae008b042e83dca14af043b030b8420c1f9210ed07d7814f41c12064f05a382d2c1f7a04e3027581324053e055302a882d3416a60231059482bdc1cee081f01208035c011606db842e821ea0c9f0d4f00a381a5c0b8a10f502b98207c21ce044585cc8138c1735014782758139c12b60bac806ac346c1a1e061700328145c1f9210ed07d7842f41a8e0cff0681834f41a760d3906988295c016e0d57008f8035401ae00d9006d8051c1c9a0e4b071f8391420120b4d05a382d2c15be0303018d80ca407ca00930118801c4087e03d080a3c050c134a099d04f98269c13260d5704e9802dc132e0d1b06878185c1f9210ed04e7827241f5e09dd04bf833fc12e20d0104bd8340c135e09770689826d41a220d3d069d834e41a620cfb06778051c1bda0df50701838bc168e0a5b059f82d2c1f7a0303018d80ca407ca0231011c810fc088a03f901f6827d413e209fb05a88193c0db60dcf02a881b940dbe0af7035b81ac40ac6081f004982d3407a200710424826860b3a0ade836dc277c1406097504d5826841306101d07d2815f40aea04f504c682b7c13da0b4d02a2820340d8606bb035e80f4407a609b304e082d14139a0b49003880dec06ee02cd01d180e941e42022104c382794137609d704c7827a413fe0b5304e2825ac1fa609f88327c33ec1c5e0a5b07de82cfc1c060ded068d8343c1f920d0306888344c1a7a0d3b0698833bc0a5205cd02a2815040c9d) (ReplayFast.packedGroup 3 0x29260aa60517029b82bec16560b6b03ce8035c053e0303086280c6c0286008b034b819fc129e0b77011dc0e7c16e1016d868d8344c1a1e0cfb006a8185c00ca034b067f8340c1a220d3d069c834d404760e010726839140a6e053d0280844a402da0a4903cb841fa225704ef05da444a60696112903cb81e6c15de012d072f444a616e60b6f057182dac0f3a012d0865408ee1a360d130687833ec01aa0617003280d2c1a220f9506a7833fc1a060d3d069c834d41de2023b00b6829241f9210e70019808fc062a112706f48448c175e0b9d03cd8098c09de053705d382ed41c0606bd040f81b7a224f0ef1086f81e5c104a))
def a1 : List (Nat × Nat) := [(50,0x5a82640f203900e805c012005), (106,0x9904b8210030017), (163,0x1010700304102079), (182,0xb5054826408203900e805c012005), (285,0x1e00c803f81bc09002f), (421,0x7082e013209604401e0090018), (451,0x3d00f807803a81c80d40660320108068022), (469,0x2c414e07e83c41d80c705802a00e40700320184012005), (470,0x3d00f807803a81c80da06a0330108068022), (472,0xb101c80e206f032013c084022), (473,0x1620a703380e407103201780a004f023010804400e), (536,0x3a01b00c90630284110048), (541,0x2c414e06382a00e40710320184012005), (546,0x1e00e006a02040f2054), (651,0x7c83541700b504c8258110018), (807,0x1c00d406483041700b505802a414009504402040f207402c0110080028010007402800c), (877,0x8003fc1e20e806802c00e006f), (1018,0x30010005c02080f8078030010007402800c), (1232,0x7603001780b0052023008002c), (1316,0x1f20e006403041700b505802b81520a7050026412c08804382000c20500240100072030013008003a01800b805001c00c), (1323,0x1e00e006002040f2040), (1772,0x1b00c906102e016a0b00548288132096049023011008403c012008804101e80a003a018), (1780,0x3e41920b8054826412c0880438120050018), (1839,0x6a03241700a904c825811008404001e00b005002400f005002000e806002800c), (1868,0xb883300d805c028013408800c), (1993,0x5d40e406a0330190084022), (2017,0x78033010007103601a00b8050026811006000c), (2061,0x3f41d20d806a03401920c606102f01600ad0548290118088042012008802c), (2156,0xf0066032010007103601a00b8050024011006000c), (2158,0x3241700b505802a413209604382000f807802e016007c0340160098012005), (2159,0x1f00c20510218108078), (2163,0x3501920b8054828813209604402100f005d02400a003a018), (2180,0x74035c1a00c90630264110048), (2189,0x6102dc1520a70510248114084), (2192,0x7e83601a80d006483081780b805a82c015a0a9046022010e0840240110058028), (2193,0x5802a80d406482e015209904b022010e08103c01700b00500240110082028010006002e014), (2194,0x5e02d41600ad05502a411802c), (2195,0xe006483081700b505802a4132096044021810808103c0104050018), (2196,0x6c83501700ac054826412c08804202000f0050024010405002000e806002800c), (2197,0x1f00f004081e00c2041)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xebb869e834ec07a20447042482b8607f2090c846ac18fc103e094b041d815cc0b92090c8091c183c19f60d0f006a842f41a9e0cff0681834441a260d3d069d834e41a6a0d31068d833bc1f6a012305a08392c1c5e0537029e8140416d6027b046a8436c0d2e0641031f82dd4080e0fe4846ac183c16820e2f029b814f40a020b6b013d8392c1e7a0ae102a88154c02860afb059581a840cfe015d05bb8104c11a90123867d8344c1f6a0aa505aa8183c1a1e00d5067f834041a060d11069e834ec1a720d3506988346c024604e9027681394099604db05b782dc416ee0b750718839341cf2053703c081dd40f2a0b6b05b6844bc2266012d009982b8c203a0541041e815540ae605a1043e820441d760fd3074e844d6111a09148899c2dac16e20d4f001980204041e023f011c8093c049a1131043e820f4107e011c8898c216410ba020305b4444be16de0b75073c8235c14ba0a3d06a780ad4055e07fd05b381f8410760e15031bc18dc11d609108896c18fc21c706a30865c19741cb3066d070a4235e0f4e029383e881ff202470cfb068983ed40c1e006506878035419fe0d11069e834e41a6a0d1b072c8048c0f220517046b80a4c16d60721009682b8c1fbf0e4505b1439660c1e0d3d069c834d41a360537029c838bc1c62050105b782dac04e60721014f8412c025a0ae3080e815440aa60d93857d81e2e02960b2a8091c33ec1a260fb50307801941a1e00d5085e834441a7a0d3b069c834c41a360123028081e040f16076d029e82db41bda0e010701838bc142e01770096804a402660131057182dd40a820a1d844d81732142f0b6f00c480c8408c60305016680b44059e025705b482ddc0892084502ba8373c0aa20553038a82bec165608670230c052c01150123867d8344c1f6a060f00328343c01aa10bd06a3833fc1a060d11069e834ec1a720d31068d833dc19ea0cf3067782dac04f6012300968355c02520133009882b8c16ea0e45080e815040aa2055502a9815cc15f60b2b00a58211408c20b6f0181840d406360329020c8105c081e008b0049808c4003e0db3050ac0fcc20b10461842282bec1656014b0307834ec1a720e3103ba82db4083204610456c1124110f046300bc4211606ae10e28230c2bec1656014b0571815041c8a0a3d0552825340d46088705b88430c06ae0e8f042283a84089205a102ea811841cae05870508803ba110f094d0722834ec1a620e79041e8208c0b420449022e8022c01260a17050a821f202470d1305b5809ec19f60fb505aa8183c00ca0d0f006a842f41a9e0d47067f834041a060d11069e834ec1a720d3506988346c0e420775009182db41bee0e0507268392c1c7e0e4505b8805dc15f60ae300c18061c031203df0231801cc06f60033030b80f1c06ee02b501ab8022c16ce070300a581acc1656054502a9815da0e4310cb05b74048e1a260b6b013d8183c00ca0cfb0687803541a9e0cff0681834ec1a720d35068d838c40eea053d05b68048c00660183011f805fc02ee023100b280fb416ea039b831f825340d450123867d8344c1f6a10bd06a3834041a220d3b069c834d41a620d1b015880ad4055e0b670091805dc030e018901ef8118c07360b71030b80d5c0aea057302a88154c0a820afb059582b8c02960073037dc0f1c01150617868982dc41a1e0d3d069d833dc19ea0cf306778112420ea03d102238106407ce041506d383664081b1059001040e6e16ea0949041d80e6c0807057302e4817141219039b85ba820241022082302248111c082203f905bb805a61fa609168091c0abc16ce0e71015882dd4056a029f052e828f41a9e0fdf031f81a8c0ffa016500bf8061c01b20911042382124023b00730571403661c4a0e59005bc3a1c1c290065867d8343c01aa0d1106898346c0c2e006501a580364159e0ac5056983f240f2e0537029c837b41bea0e010701838bc1c4e0ac1005b8036e09de04e1056882b54017308910119402de1a220ac1056782b2c053e0d1b06898343c1f2a0a55054a833ec14660dc9056982b14217a0d4f06a38340c19e60cef005c805a4016e012d0099804c415720ad5044880e6c04c60acd000f81af4024604f5036f81b94023a0eb304098036c0d62055d0423816740b3e05c102c08160c1c2a0e9d04768364c115a0721044340e6e1a220d13056282b4c15aa0233056882b2c1a360d0f07ca82954152a0cfb051983724159e0cff0681834f41a720303019380ca407ca0231011c836dc070a06df046d81aec0d7a092d056482b3415ae02cd012880e741e350385868882b4415aa0ab905698344c158a0d1b068783e541a060d3d069d833ec19ee0cf504098209c07a203d306d383664109604030205810341b1a043b01c280e5c073606e5056481ac40df607168119c206402db0941046d402e61a220ac1056782b2c053e0d1b06898343c1f2a0a55054a833ec14660dc9056982b141a9e0d47067f8340c1a7a0d3b069c834d419e60cef03fa84314006600f30131808fc062a0021055f82b34060e0123045981af4023a075903ab802e4143a0232806cc01940c2e0cfb0687803541a260d1b00b68036414930e010725814dc1682079705a74036602da0d1b06898343c19f600d5030b8019406960d4f067f8340c1a220d3d069c834d41de200d9008f83f2421ce107f03cb81e6c0ef20baf05ce82d3c174e0e2f0243800cc02860697033f81b5609a60bbc8243c08fc062a0239012680c2a023f034b05a082dcc16de0e2f04aa814f40d2e05c5031f815cc16ea081b026e82dc201b30d11068d8185c1de2016d06898343c19f600d5003280d2c1f2a10bd06a78351c19fe0d03069e834ec1a720d350698829241f9210e7083f81e5c0f360779053582ebc173a10df05a78397c06060ba70717802dc02860329025d8047c0cfe0231011c8035c01b20bbd012681b54094e0f1b02a88121c16120bbb01cf83fd41769107f829b814e41c5e0e0905a7837a41f790a49806a8185c06960fb505a083f8416e60b6f0717815441491) (ReplayFast.packedGroup 3 0x100e107604028345c346c01aa060f069a834e41a7a0fc90778843341bd20faf06a7834ec0d16003308628060c047e045705d1805fc0462023900b280fb404a20bb10224818fc105606a302ba824cc21a608d580a682eca0d17060f068d814f41a6a0d39069e83f241de210cd06f483ebc1a760d31014f80ac4056a02af05d882e8c16fe08d505d683f940d16093305d981044225e082b02ba8434c0aa2014d05828431c02fd112f868d83ebc175a0d3d069d834e41a6a04490807811c402a2014d01e982c1421a603a1086dc378c0b590fe5868d823541cde063f069d834e40d46016500bf80f7c08c60ebb0415815d40ae60dcb06e7817241e7b0e07037181c041219))
def a2 : List (Nat × Nat) := [(50,0x2d413203900e805c012005), (91,0x3ec1be0ba04f027012408a), (92,0x7e83e41e20d806482e016a078), (108,0x1f60df05f827012408a), (109,0x3e41b00c905c02d415008103c0184082028), (142,0x12c06402b00d804801e00c004800c), (143,0x1900b805a82c015209904b02201020780240100050018), (145,0xc805a82a413207900e805c012005), (180,0x2000ff07e83d01d80e6072037010e07c), (182,0x7e83e41e80f10740360170078), (281,0x7e83e41e80f106c0324170078), (329,0x8003fc1c20dc06d8340140060), (450,0xb805381e80f007483601a80d0054023810007c03c01d40e406101a00b0012005), (461,0x7e83841820be05c02d41600a0), (513,0x2000fd07883a01b80cd05c02d41600a904a82200f8028), (518,0x9603901a80cc06402100d804401e00c005c024006), (560,0x12e05701b808203701800bc04c00e), (579,0x11d07003500c205c02c015c0aa050022008002e014), (779,0xbc05c01f00f0064025810007903401600ae03800f005c012005), (795,0x8003fc1fa0ec06e02ec16a07c), (837,0xd6064830416a0b0054828013208404001e40b0055024011008203c01c00a004c01d00c005c028009), (874,0x2020fe07c02040f0061), (893,0x25c0ae03881b40d203e01800bc04c00e), (912,0x70032010005802a814009003c010007402800c), (965,0x1900b6024010407e02f), (1058,0x1d20c805481e40d2048), (1091,0xbc830010004101f00e0060020), (1110,0x7c030010007903b01a00b004101f00e0060020), (1130,0x1fc0e0030010407e037), (1131,0x8003fc1fa0e106d8340140060), (1290,0x11703c81d40e406a0330154084022), (1291,0x14107c03801a00c805c02c015208e044021c10007902c015c0a004802080e0060028013008002e00e), (1294,0x7e83541780b805a8290128034), (1316,0x1700b1054826412c08803c0120080018), (1392,0x10007e83b01b80bc03e01e40ea055), (1737,0x1900b6057012008203f), (1836,0x7f83681820bf05d027012408a), (1885,0x2f017008003f41f00f006e033417808003e01e40e206802c0154070009), (1950,0x8003f41e80e806e034019a0c906302f01600a004702200f8048), (2031,0x3a01700b505682a4110028), (2111,0xd806482e015209904b02201080780240100050018), (2149,0x3fc1b40c105f827012408a), (2157,0x3b817c0b0057829810e02e), (2161,0x4001fe0da06082f01700b0050027012408a), (2198,0x8003fc1fa0da06082e016a0b0050027012408a), (2200,0x29c0ff07883bc19005e028012008c00e), (2202,0x8003f41f40f307602f016a07c)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd31067d833dc19ea0cf30677843dc0d42067f087982ecc175a0411012b820ac06a2034d02ba815cc21a6055102a9815040b9605c100af82c1415d6039f00458027c01ee045d0039803bc089a036b02b3c36e4219d025785d68112408e20f2101e982e34073e0de50582815440ab50223868d8343c19f600d503078048c1f920faf0032842f419fe0d01069e834ec1a720d350698833bc04460def06fb838041c0a0e4d0725838fc1c8a053703cb81e6c0ef20ad902b382e6415ce0b9b058082e5c025a017708628061c03120321023180a94055a0073018282dec06f602570381811240da203c7027a8022c029610d2856cc43441487012d0391c2a5c1469056780918183c1a360d0f067d8035404460e01029b81e6c0a7a0e45071f8392c1c9a0e0506fb837bc1f920faf0032833fc1a220d3d069c834d419de023d02b380a7c209610c5009682b6402960153056e8154c20fa057682b3c1de40f360797068d8343c19f600d507d7842f41a9e0d47067f834041a7a0d3b069c834d41a620cef057582eb4160a0ba30096805dc0306018700c480f7c08c60033003981054055e037b01e383f64011606d100a58434c09e9023d86f78159c21dd0223868d8343c19f600d503078048c1f920faf0681834441a260ef1011e804b402660131011181e6c0a6e053906fa8380c1c12072305ad8290c15ce0b9f0890837220e470ef101398099416be0fdb05d882bac174605c902a081af420350223811e8355c025a0d11068d8183c1de20d0f067d8035402460fc907d7801941a260d3d069d834e404460a6305ad8290c17320ae706e480c0c203a054106f480c840aa2055302b982c041662082b00a5840d402f20419071782e5c08070779029b4088e047a013100998355c025a0d11068d8183c1de20d0f067d8035402460fc907d7801941a960d47067f8340c1a7a0d39067b833cc19de0403051a815040ae6082b041282ba4060610350194808c4047203e901f9809440e46001f0732808a404450ae9853383f6a0807023d0098804cc02520d5700968346c1a1e0cfb006a8183c02460fc907d780194217a0d49067f8340c1a220d13069e834ec1a720d31067b833d419e60dc706f48100c0606031b018f80ca40462023901f480fcc0e46057502b9815440aa60541056e82b640296008b00498412c1b660e2f029b814f40ef205c1057481064206a00ef0888c367c219f00a90806c0cd41b190723869c834f41a360d0f067d803540c1e012307d780c0c07ca0d110778801941a960d47067b833cc19de080d040b820ac103e103501288007c0452032f01118119c176e0ba5057681de40e460541029b83a741bea0f35841b8167208cf0d3d069d833dc19ea03d301e88368c1b4e0d8c8201c346c0c1e0fc907d7834f41a760d39069a82ec415d6101d02a08372c0aa2055502a9815cc160a0b35040b820ac103e014b05d68410422220e6907e98100c1bea0e2f02ce805e41096100c8201c3ebc17620537070381de41bbe0ba305bf81064089204630233811ac02f201e90118824cc109603f9048a408f61a220d1b030783bc41a1e0cfb006a8048c1f920faf00328353c19fe0d13069e834ec1a720d3508668370c0806079b029b837b41c060e2f02e4805dc1056081f00c180f7c08c60fcb001980f4c047a0b99013482e5c0d7a10cf02a882c04073e03a701d182e841e6a0b88811ec34d41a720d3d067f8346c1a1e0cfb006a83ebc1f96079b029b8380c1bda0d130688843341bd20dc3085e80a7c047a0265022782e8c0d7a10cf086981544083a00e5082084444218f07e703ab4100e1a360d1306878344419f600d503078048c1a6a0d39069e833fc1f920ef10866837a41f5e006506a3834ec19ee0cf50679833bc080605370701838bc02ee03df0231817241056081f02248111c1f9603e701e980f441b460da706cc843061b1a032f000f81064004105c9836f8373c0ae90403868d8344c1a1e0d11067d803540c1e0123069a834e41a7a0cff07e483bc4219a0de907d780194217a0d4f069d834c419de07790201837b41c060e2f02ad805dc21a60dcf02a88060c030e018901908118c006605c905cc82e5c1602030500a58022c059a02d1016782e241742068b843381c520b930d0106888344c1a760d3506988346c19ee0cf5014f82e8c160a041900a58022c0126044902268367c1b66082b01f480fcc1b1a057301b38150406c20aeb01e3801ca08070d1b06898343c1a220cfb006a8183c02460d35069c834f419fe0fc90778843341bd20faf0032834ec0a7a068b05cc82e5c218a02a9015280ab4173e0b7b07378100c218e082b02ba815cc1b9610d306e7815440b9205c5070381b8c1602070100a58243c02fe08fd019084304174110c785cc834f41a760d39084282e84126611388842c34f41a721011820880b3c21090f3d823780c1210a30d1b069a834e41a7a0ef10866834ec1a62081f07d28252c125e085108698154402ee0ba1058080624218d040387378346c08060f3d069e834ec1a7210110897844e602ee03210231844de060a1133812b81122225f063f00b2c05940d451011869e834ec1a72017f080880c841d770257018241a2e1a1e0cfb006a8183c1a36053d06898344402460d35069c834f419fe0fc90778843341bd20faf0032842f41a9e0d470681834ec0d16017700c18062407be0463001980a7c056202b5015782e8c17620b7f073783aec225e0bad04af823f4082a082b02ba815cc1b960dcf02e4817141c0e06e303808243a082b0d0f069e834ec19ee0cf50679833bc0892044701e980f44083203e7020a80fcc1b4e040c8897c346c1a6a0d39069e83bc4219a0faf069d834c4103e0fa504978214421a6055105d982c14218f014d02d483f96073e008a875dc39bc1a36060f07d782ec40a7a0d35069c834f41f920ef10866837a408060bad075d83cf61056057502b98372c1b9e05c902e283cf21d770d1b03078100c1f920d3d069c834d408920ebb020c8171421a6057c8201c207c0805) (ReplayFast.packedGroup 2 0x10bd067f8340c1a7a0d3b0698833bc16960e2f029b81de41746035106ab8050c0d42067f05d98104404ae057502b98372c1b9e055102a082c141bae016107fa80ee4073e008b0120812cc1f99025784158207c04ad0351868d8343c0c1e0faf05a5838bc0a6e077905d1814f41a260d1106f483f2421da0d49067f834041a060d3d069d834e41a6a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xd5030783ebc1f9210ed018180f9419e60cef04158207c1fa20251000f82e94065e04668120c346c1a260d0f0688833ec01aa060f0091837a41f920223087683ebc00ca) (ReplayFast.packedGroup 0 0x257868d8343c19f6))))
def a3 : List (Nat × Nat) := [(178,0x8003041780b8058028008203f), (273,0x16a0a904c82000f204100e805c012005), (286,0xe906c83241620a904b022010e006), (288,0xb505802a413208704001e40c005500e805c012005), (299,0x1f00e906b032416a0a904c82000f207203201840b8053028010007002000f005c012005), (513,0x6b83241700a004c8258110018), (522,0x1780b803e01e009604001e40e206802c015c0aa03800f005c012005), (563,0x5c02c40f004001dc0e40710340190012005), (691,0x2c80ea06a033019008403a01a00cc044012), (740,0x3a01b00d006482e01600a9044021c090028), (837,0x7f83781a00cf06302380de04e), (913,0x56021810802c), (1064,0x8083f41e20d406803241700b0054826412c08404001e40a804101e00e005002600e8060028009), (1313,0x158086042010407a01d), (1396,0xe00510218108060), (1885,0x2c00e004001dc0c205802b8140040017), (1946,0x7e83ac1780b0056829011802c), (1950,0xbc838010006102f01600a0020), (2034,0x12e05701fc0e203e01800bc04c00e), (2054,0x4cc0e406a0330190084022), (2056,0x7c038010007f03c81a00c205802b8140070020), (2114,0x3e01c008003f81e40d006102c015c070009), (2144,0x12c07903b81c80d4066032010804401e00c005c024006), (2147,0x7f83d81b00d7067831812c056), (2151,0x2c80e406a033019008403a01a00cc044012), (2184,0x5901c80de06a034819008403a01a00cc044012), (2199,0x10007e83041700b5058028008203f), (2201,0x2f00f804001e40d005f02c015c070017), (2203,0x2f016007c038010007903401840b005702800e0040017)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xacd02e9809341cb60e1503d68243c11e608e9025482b5a0aaf0ad5068d82b141f5e0a95056182b7404a2081904a081b7c122a0885047381b041d6e0ebf074e40eae1a220d1b0687833ec01aa0d13056283f2415960faf0567809cc19fe0d03069c834f409d203030194808c407e603e9011c80c9c14660a55054a82b0c1b920cf3067782bc404a2082107b9821e4125e0ad700a8805341576002102d380cbc075604f48128c346c1f5e0acf07e482b2c04e604e9056e814e40b821035012880394159a0abf035e822fc09ea05ed02ab8054c15750af1840c82b9e12820878856ec1de4208a0251056642b661a220d35069c834f419fe0d1b0687833ec01aa0d13056283ebc159e0273027480a7c218a0131056a804cc134a012904cb804b41572030301f280c9c064a031b04e78280c13ba0a33052a82a5415860dc904cf825d4217a097f06a5835241a8e0d030698814dc0f2e077904fa82734159a0251012780884049a09f30822826cc138a09d70431827b415a2035701a682784149a0de3052b8039c029e014d00a580374133a09a904c98157c2142096d81e38279c12d70d11056a82ae4109609e504c7827fc13f6098b04e9833fc12e20d0104bd8340c135e09830687825dc1a2609b5069e834d419ee0cf50678826f4158e01ed01b483634066604850030811fc130e09f700e6c25ac12da09bf00e6826e214af0d11051982954152a0cfb0561837241bc60d0f068d833cc19de0021055f80cbc0aae043b027a429361a220ad1085e8351c1a1e0d3d069d834c419ee0cf50679833bc1576014b001080cbc1b1a039301ea829161b5a008e8431c39dc107a0821043180f2c079a10a106ef8381c1bca064e8431c3dcc10f2092f056b805441576066b84318217c0c9f020305644159e02620ad5009682ae41a360faf056783f241596029f06a7834f41a760d39069a838bc02d60537082381de4159a025108228425c15a203c7009182aec1bc610a102afc39bc07830ddf07034048e14aa0a3301cf80e8c074e0ad70564824cc2136112c8054c33ec1a1e00d5067f8340c1a220d13069e834e41a6a0d1b03078048c1f5e00a901e0839341c960fc1052b40f0601aa060f07d783bc407820ae9027480a4409b204eb02b3803541f920faf029b814f40ef20e09032783ef2078300d5030783f241f5e0dc701e08420c1b9e055f0701838bc169604e3026c82d340cd60b5082afc03540c1e0faf07e480f0421060dcf08768371c0a6e053d03bc8157c09c604d902758193c169a0b51073b819ae103e06e3081c815cc1d4e083b03584193e1a9e06970320818fc21ea0b9f05d4816de090e003282afc2d2c028e064f034b8101c220103c186e3813a409da04e5026d83f0417620e77040f83e940ae6087906e78151410760223835881b8a01530d1b0687833ec01aa060f009183f241f5e0065085e8353c1a8e0cff06808340c1a7a0d3b069c834d419ee0cf50679833bc044610ed0054837bc1c020e0507268392c1c7e0e450804814dc169a0a3b052d82d2c168e10eb056f81e5c0ef20fbd014f8050c026a0b49018180c640636031f019480f9408de0231011c80ee406a2041501fc80fa407e6025101cc80f1c072603a701d182d4c00ee0d8d05a280224065e06bb038b81c54004204f5074281fb40abe0553070a817540b6e00ee8054c088c02460065067d8343c01aa10bd005480f040acf0e2f02a7c296c1f7903c1869c834f41a360d0f030783ebc19f60d11077882ba41f9210ed067f834d421a20d570181812ec07ca031f018d8050c1a920d03067b833d419e60537029e81e5c0ef20e0907de82d8415e2067f0350802fc1f56025302e581044210a082b06cb80d340aea057302a081704146a03c102a7819ac1f6e0ecb007780e3c0acd05cb852282d741b9103c187d582be406a3039f01dc4094e149a0b6506e4402a61a360d0f0307833ec01aa012307e48088c21da0faf0032842f419fe0d0306888344c1a7a0d39069a8371c1bd200a905a382e641c5e053703bc82e5c0482067f035082e84082210850415815d41b960dcf02a88154c16020161087f82e6c220e10f28120c190421ed00a9868d8344c1a1e0d11067d803540c1e012306f48371c1b860dc107e48088c21da0faf0032842f41a9e0d47067f834041a060d3d069d834e41a6a0241014f8431406060143018c80c6c063e032901f2808c4047200bf01fc80fa407e603ed0054837b41c060e2f07138094c0aea057302e48373c0aa2055502a9815140a820779029481b8c15ee0b29056f82d240ba606b10128840d406a20b4d01dc80f1c074e03a3003b82d14011207170374803bc0b6e0e1481a8c2bdc16a203c1041d8056c16a6092f012bc3f4c12290253869c834f41a360d0f067d803540c1e0faf07e4843b4060603e50679833bc1056081f012b83f44169a0253023380cd6065e001e8054c346c1a1e060f067d8035402460fc90111843b419fe0d03012080a7c1a720d3d07d780c0c0652023101f680fcc07d203f9011c80c6c1a6a10c500a18344c1a220de906e380194217a0d47069d834c40a6e053d03bc8095c0aea057306e58373c0aa2055302e0802a416920ba90581819fc0d420ff505d5805841fca0ba48054c34441a36057302a0834d41a720d3d067f84314017e030301f280c7c0636031900a1842f41a920d0106818344c1a760cfb012880934206a0351005482d3415ee0b29056f80d34066a03b9004481176078e007681dcc34f41a760d310047801c600e203d4819ac34ec1a620cf7067a833cc011600ef01c98433a0153067f0350802a402c20b0d00af82bd202c3015d00b082cf201530d39069e80c0c0976031f018d833dc19ea0cf301dc80d3401520b0d057a8129c1d9600ef06d78433a01530d3b0698833dc19ea0cf3004580e7c07260b3d06c6803bc066a00a881a8c346c0ae6054500a1839dc0dc60e07035881bfc0e02035105a88446415ee0b2904868056c0b79035180a181a841fea1107059d805741cc50257869c834f404ad) (ReplayFast.packedGroup 2 0x273014f833fc1a720d3d027480c0c06520239011880fa407e60d350862804c421aa09f1051982954152a0ac306e480c940ace09ad069d80c8402f20ad90701837d41bda0ad5009682ae4097603270099804a41a9e0d470698833bc107a059f02ce8151c07560557021782084079603cd0850812a41ff206de8254c389c15aa0a55051981de40a52))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5a70469824b40dbe0ad7035d81706073a0ac882d3c2454121a0e5d02abc3a041c2903ab8032802a41a360d0f067d803541a220d13056283f2413920acb068183ebc159e) (ReplayFast.packedGroup 0 0x128c2b2c04e6030301f28295414660d3b01e980f4415ba084b02cf8167404a2))))
def a4 : List (Nat × Nat) := [(56,0x2e00f004001c40dc05001e80c005a02b), (84,0x5a82a413207900e805c012005), (145,0x1fa0c906082e016a0b0054028013808703881bc05e028), (176,0xfe05f82d807e02f), (230,0x10007f83f81fa0fc07d83e81f00f707b03d01e00ef07703b01d60ea07483981c80e307103801be0de06e036c1b40d906b83581aa0d406983481980cb065009a04b), (273,0x7403901a80d0066032418c0c20440210090044), (288,0x3801a80c105e82d410007902c0140088040010007402800c), (296,0xfd07a03c01c00d406803241780b805a82c015a0a804f0270132096047023011008704001f00f207103401840b8053028012008203f01c00b005002000c005c012006), (297,0x1fc0a2049021810807e), (299,0x2000ff07e83d01d80e607202f010e07c), (410,0xb182580ac01e00c005c024006), (424,0xb804b81e00ae04001fc0e203d01780b404c009), (469,0x3c41700b505802640f204100e805c012005), (476,0xb804b81e00ae04001c40dc03d01780b404c009), (480,0x34019a0b0056828011c088), (558,0x2580ac03881bc0d203001680a804800c), (596,0x2fc0f4076036419a0c905e02e016a0ab054028413809904001f00ec06e02980d0050017), (679,0x600218108040), (683,0x3ec1ba0ba04f027012408a), (687,0x3341920b0056828011c088), (691,0x14c06483041700b505802a0132096043814c08804101e80e005001d00c005c028009), (723,0x4001fa0f407602f015609e04e024811407c), (731,0x70035013806102e01600ae055028011007802000e805c02800c), (736,0x19c0a803f81c40de028), (741,0x1ac0a20490218108056), (807,0x14e06702a00dc05e028011805000e), (821,0x29c0f107782bc15005e028011805000e), (1073,0x29c14c07e83c41920b005682a014008804381a40bc05c028011808804101f80a001c00c), (1205,0x10007e03ec1f40f807b83d01e00ef07603ac1d40e907183801be0de06e036c1b40d9069832c14c06602a00fc07c03901c40da06603201700b403a01700b0012005), (1206,0x10007e03ec1f40f807a03c01de0ec07583a81d20e3070037c1bc0dc06d83681b20d306582980cc05401f80f807203881b40d206603201700b403a01700b0012005), (1314,0x12e05701b80da06b01800bc04c00e), (1318,0xb804b81e00ae0540258100072033019008203f00e805c012005), (1323,0x14e05782a012c07203881900c203600f005c012005), (1388,0xfa07503800b805802a014009903c81c80c8055029810407e03800e805c012005), (1390,0xe006c832415009903401700a604101c00a002e009), (1395,0x7e83e41e20ec0740340160070), (1400,0x7e83e41e20ec0680324160070)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x82b02ba815cc0aa20541058480d4415dd03ad869e834ec19ee0cf501e980f44072a038f01d6408ee103e094b02b982eec0a82014105774047e01aa060f07788048c06960fb505b98047c16820fe1028b838bc0aa2055305b5814dc15f60b2b014f809dc0ef60303086282db4065201430011808e40d2e067f035080934129e0b7700ae808ec1e350221868d8344c1a1e0cfb006a802a40c1e034b067f834441a7a0d39069a808841c020e4d0722814dc0a7a05010894810541f76079708958048a082b0b6f027782dc204430d1b06898343c19f600d500548183c06960d1107ca80194217a0cff0681834f41a760d39069a834c41de20123011083f2421ce0415029b8380c1c5e054702f6813bc224e0de902acc1724103e0bb482a3c183c0a720e09029b837d41de20f9506ec4105619f60d1b06898343c1a2200d50307802a41de20d31069a834e41a760d3d0681833fc217a0065011083f2421ce012301a583e541a9e079703cd81de421be0b9d05d38121c0066012d0094804c415de101d02a0815440aa60573058482ce4103e014b05da813bc21b90221806a8183c1de2012301a583ed416e6051705b580a7c0442053706fa838bc082a04ef0270813cc16e20b75040d83fa2082b05ed0096804cc02620ae305ba815040ae6059d040d820a4108e084b086c82dc204430b6b014f8183c1a9e027703bd82db4090e00330096804a402660131057182dd4203a05410448815440aa6057302ea82bec1656081b04148052c00460b71027780c0c0636031f019080f94012600ef00bc80f4414320a1102d04048e06960a6705b783f6c1bd20bae8054c019419f60d0f006a842f41a9e0d47067f8340c1a220d13069e834e41a6a0d1b005482b0c14660a55054a82b141b92012306f7838041c0a022105608182c1c9e0e47072083ebc1f920537056882ae415760acf0565843b41fee079703bc8138c159a10c50181809040282031b019280ca407ca046f056a80ee406a20231020a80f1c074603a7056b8435406ae10a10564824cc0d760717038a81a740dc606f5037b8143601b2090e8110c048c1c020d110689802a4158a0065067d8343c01aa0cff069e834e41a6a0d1b0110814340c1605f90827814ec157e0acf07fb81e6c0f0a04e90565843142096012d00a582ae40a530e3d055d4088602460e0106888344c01520ac50032833ec1a1e00d5067f8340c1a7a0d39069a8346c1f5e0fc9029b82b3c15960ff703cd813a4218a0303009680c6c065203e5055c808c404720e470724838f407d203f3056e8412c15a2034d05264048e1a2200a9051982954152a0cfb0561837241a260ac500328343c01aa0d4f067f8340c1a7a0d39069a8346c04420ac107178182c0a6e0faf07e483fdc0f2e079b03bc82b3c15960acd07f9809040606067f035080c94065204bb056b808c4210a03ed056a83fd415a2035701288410c073a01230217c39a41591025180af81994157d0123856280f1c024603a101ce8428415760ac906f181aec0e2e0e07037c81b8a04430d110054828cc14aa0a95067d82b0c1b920d130562801941a1e00d5085e833fc1a060d1b0677809440a1a06150305817e4209e0abf0567808841bda0df50701814bc1c4e042f0568814a41596054702ac809a4159a06bd027a81b7c0dca03570759815760d52082e82acc2b3c09d20ac5069e834ec1a720d3506988346c06060321019280c9c02f200e5081a80d5c204a06df085081b0c0d7606bd01e383ea20a530acf027482b141a7a0d3906988346c04e6029f082580c0c029e014d00a580394064e0ad7055d840d406ae05288217c2b3c09d20abf056282a541a7a0d3b069c834d41a36042f05658151c0ab20269056681af409ea06df04038203c0aba05ed00988160c11360ad482f6c353c0b5f10bf00bb4160e15aa0a95052a828cc15860d4f0096804cc1572083d02cf816040b060567870a83a740f5608ed048741566159e0a5505198353c218a03030096804cc02620321055c82b5402f2083d044d805340b3e0ad704978169a0a8f0acb015480a94055a0ad50563812a6113610ae8217c2b3c09d20d3d069c834d404e6029f082584314029a014b0072804b402620ad7055d840d415720ad504978216c104203ab841e82212044300a906888346c1a1e0d130562833ec01aa025102868413c159e04e90501827740bf20abf04ce8182c135a061504fa828cc14aa0a9505618372400ca099f04ba842f412fe0d4b06a4833fc1a060d3d069c834d41a62053b07fb81e6c0ef20785086280c0c139e09cd0566827241596012d0094804cc02620325019380ca40832104b055c8265c134a0ad50118808e413e6104500a780534029600dd086a80fa407e6024f01108093413520abb04c9827c4136609c504eb8218c1bc609ed05688157c06ae034d08508278412d902518688802a414660a55054a833ec15860dc9068982b1400ca0d0f006a8353c1a8e0cff0681834f41a760d39069a834c41a360cef07d783f24159e09c90565813a404e6029f04e7843140606012d0094804cc0262031b019080c94064e032901f2812ec04620239086a80fa407e609f102b3826b402f20ad906f6837d41c060e2701d582b4404a20441021780d5c069a09f504f08293414ae00e700a780534029600dd04ce82b5c132604a90294c1b7c1b9e06c3035d81af40b5a0ac90566821a41f4d04a9868882b5c13520ad10713837b415aa0ab9068d8343c19f600d5068982b141f5e0acf07e482b2c053e0a33052a82a5415860dc906a78340c1a7a0d350294817340a8e04a901e3821a4214205ad02d78211c0ab2058107e9838540f5a090e8254c34441a260ac503bc82b34049a09d7068d8343c19f600d507e482b2c044209c50127826cc139a09f30568827b41bea09f1056a82694132e0ab9050183ebc159e029f04e48277400ca099f04ba842f412fe0d4f06a5835241a7a0d3b04f380f5412d6084b02548167a04a30ad1056a82ae41a720d3d068d82b141f5e0acf027483f2404a1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x384805fc02a419f60d0f006a8344c1a36060f01108292404420d1b06898343c19f600d500548183c06960d1107ca842f41a9e0cff0681834f41a720d3507788048c023e0fc90873841fc0f2e079b03bc8437c169e0b9d05d3838bc090e003300a181a5c0cfe0bbd026980c0c0636032901f2808c4047200bf06db808ec176a096302478227c075a) (ReplayFast.packedGroup 0 0x47e159e0acb067f8340c1a7a0d39018180c9c065203e50118808e41b6e))))
def a5 : List (Nat × Nat) := [(84,0x2d413207900e805c012005), (95,0x2d415209900e805c012005), (143,0x3d01e00e907003601a80d0054023810007c03c01700b003401600a0012005), (145,0x5c02a414409904b02201080780300120050018), (296,0x1820bf05401fc07e028), (469,0x8003f41e20ee07403401600ad), (522,0x1e00e00640204090041), (535,0xd106482a009c028), (596,0xfd06e03601aa0cd06482d4128054), (646,0x3f41e80ec06f837017e0bc04e024811407c), (660,0xb105682a005c028), (684,0xf806c03401920b805802a411008703c01c0090028), (686,0xf807803a41cc0d50648314150068), (691,0x7e83d01d80ea07303901aa0c205e02e814409e04e024811407c), (727,0x60027010005c02080f0070030010007402800c), (758,0x30010005c02080f0070030010007402800c)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x39901cb822fc0dca04f503528234e0aa20afc845fc1aec0d7a0b8a843bc1e14176e0b810433c1a940dca070306e78211c202908638680833ec1a1e00d500328346c19fe0d4f0800837b41c0200a9068983444217a0443071883f04091e06f50094834ec1c5e0d3900bb8062c0192032100c481bac1a6a05ed014f8370c1c060d3d0698833bc1f960507029c80a1c0ef2055b018282e5c1b9e0551086980b3405a20b01006e82e240e2a085181d38022a0deb0d1b06898343c1a220cfb006a802a41bd20dc30032833fc1a9e100106f6838041a0210bd0221838c41f82048f037583bc41c5e0e0306fa8351c1a7a0d3b069c834d4164206f503c2817241056071702f6804b402660131056d82c940b060179019080f7c060603d108408212c1027056302ce4160e16420dc307e08346c0e520583084041ca61a1e0d3d069d834e419e60cef0181840d407ca046f007280f44088e002106cc80f9c065e00da838bc2c841a7a0d3b069c8355c055202a500bb82c94162e03df037bc185407a106f586e1833ec1a360d0f067f8353c20020e310717838041bda0d1106778141c16360539014f8412c0b06055a8247c34441a360ef1067d833bc0206010d024782c3c16260a59051c82c840aea0dc90415813d40d8606bb083c82c64073a03a501d182c9c21ae0af28375c33ec1a360d0f067f8353c20020e3107e0834441c020ef10713838bc1c060df506f6834041a260d3d069d834e41a6a0cef053382c7c1fb60bad0086804a40bda017700c580f7c018603f701fd80fbc17320bb103c281f140b92080d040b820ac07a203d3030a82dfc06ee0379057581bac171a039d01d280e8c17660b0507e981544121e057d0376c162c0b6106eb85758299c148e06bb027a8158c0aa2059d0582818e4073e03a301d38385421320bb2834ec34f41a62020905c6418560f8a06a500f38183e1092070282fcc343c19e60cef02248036c01c2054781978008208870d1b06a7840041c020ef10718838bc1c060d3b069c834d4103e0fa50221813a4091e054703c2814e40b921025036f838241cc20dc9051c828fc025205b98152817b20a8f0d1b06a7840041c020ef107d28123c1a720d3b0701838bc1c62044302a38355c02520b13052c828e416360dc908258160e0aa2055305798160602960b0e82a3c346c1a9e1001070083bc41f4a048f069c834ec1c060e2f07188110c09d2081f02b9837b41a7a0d350698843340bda01770869817241b9e055102aa840a4053e02a9015280ab40312018b019080a1c0ef206e305cf82c04172e0b7b006180c141d5a0851041d8052c07f602d1048b821e401160fd3088a4123e0206010d058782c4c14b20a39088d4110e1f4a081f07788299c163e0fdb0086804a40b92055102a981e14160a0b3505cc8052c07ee044180be80e4e031600c28054c34441a360cfb0687833fc1a9e00d50032840041c020ef10713838c41c5e0e0306fa837b41a8e0d010689834f41a760d39069a833dc19ea0cf3067782d54147a0a5d05b782d04162a04e90086804a40bda0177014f80aa4054a02ad00c580c8407be0b6b05ba82d9c0186089d01fa80fac01520b7101c98110c08820305083a80f4410920da7038181c140d5a048f000f80cbc1b1a0d9101ca80e1416ee04d384968245a091f0b75052e828f4059a02d1016782da416ee06e90433824b41e620e1481c9c344c16e20b6701ef82dbc09d20cfb07da8351c1a220d0f069e834ec1a360cf7067a833cc19de03930134810f4003e107501e880cbc10920da70381836340d5a0d9101cc8430c15f603ad82a8815d207270d1305b88118c07be018905b7813a419f60fb5085e8351c1a220d0f069e834ec1a720d31068d833dc19ea0cf306778285c003e032f006d82114069a057506c6815440aa60afb059580e4c08c100db82338112201530cfb0687803541a360d31069c834ec1a7a0d130688842f419fe0d4f0032840041bda0e010701838c41f6a0e2f05a082c54021a0b6f0274804a402ee0d3502f680a7c16d600a9029c83404031600c301f580aa416ea089d006480a9416ce02ad052e828f416aa0ef10713837d410760703038281cbc0d5a03ad006d83f1c1282055501c28245a075b0d13067d8346c1a1e0cff06a78035400ca1001071882dbc1a6a0d39069d838bc16820b150086813a4025205ed015282d9c053e0b6b06fa8380c055a02a905ba820ec0e0606ad0698834f41a2210bd06f6838041f6a01770054814e40e5e070506808062c018603f5044e80864030e0a5d051e82d541de20e2706a3833cc19de026901748007c0716048f070a80eb40aea057302aa81524070a0639048740eb616da0b6705ba820ec14ba0a3d05aa83bc410120385048b8243c10ee03ad031c82b8a091f0b6d037681ba41d0a0b6903ae81b2c041103ad808f816540c72057d070a8373c1d0a075c81c2c3a341d7a0e15047783a72023f0073003d8018c071100db823180c841a260b6f0274833ec1f6a0d11068d83bc4217a0d470687834f41a760d390698833cc19de0a17018282db4003e00ab005f815d41b9e075903ae80b5c0eca0b76805fc2974147a0b5506a78352419ea0cf3040482114089200e105958029c0b7605b9074e81bac1c2900a985b7813a4050e078903b68285c16d90065867d8343c01aa0d1106898346c00ca00a9005f82b1415a60797030a8145c0a6e034b06f6837d41c020e0307178389c159e0ac1006d8344415820acf056580a7c1a360d13068783e5414aa0a95067d828cc1b920ad305628353c19fe0d3d069d834e41a6a0d3102f6804b402520133009882b541122023305688047c11b606df049681b0c0d7606bd056b82b24159a02cf01ce8098c0477104d01824047e1a220ad5055c82b04159e0acb068d8344c1a1e0f95052a82a5419f60a3306e482b4c158a0d03069e834ec1a720813008f8098c159a06bd037281ac4108e059f02d3824b4119a0ad703ab81d640e5202d7070a80c1c0b020321055d8088602a20178808fc3444023d) (ReplayFast.packedGroup 2 0xa3906e441bd619f60d0f006a801941a360cff06a7840041bda0e0100548344c1a220d01085e8110c1c620fc1024781bac1de20e2f0701837d41a8e0d3d069d834e41a6a0cf7067a833cc19de0de9037a804a40bda0177015480a94055a018b01ef8118c018600c901fa80fac10c6078502e4820ac10ee03d101e9817e41b4e0269000f80cbc1b1a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x44307e081bac091e06f50431804a4219a05ed03c280a94055a05390704823b40d4a06e50384839841bb60dc88476c28fc16ae0dc8843bc20ac104a05f88431c2c4c14b2) (ReplayFast.packedGroup 0 0x8870d3d069d834e41a6a))))
def a6 : List (Nat × Nat) := [(50,0x16a09900e805c012005), (84,0xc805c02a413207900e805c012005), (95,0x2f013207c03c41d20e4066832c1900a905102781000790390160090038019807402e005), (109,0x5e02e016207c03c010007903901c40d006402c00e0012005), (143,0x16c09603b015807c038019009803c01800b404800c), (272,0x14006002000fe04101c00c005e020), (285,0x70033810006e03081780b0050027811804000e), (450,0x3f41f60e6072032c1840a204f027012408a), (457,0xa082d00e803c01c00d4048014), (470,0x7402e01600af054822010e028), (544,0x6002d00e804101f00f00700350180090040014), (545,0x3801a00c906002e01680b00548288132096047023011008403c8120082028013009003a01800b8050012005), (617,0x7f83f41f40f907a03b01b807c), (675,0xb1825806c01e00c005c024006), (704,0x16c0b402080fc06802f), (705,0x1f00f007003241680a9051025811c08703c81a00c205c02080fc07003400f005c012005), (732,0x6002000c204d02080f0070030010007402800c), (764,0x2f017007c03c012c08003c81c80e2068032016007003300f005c012005), (775,0x7e83701a00cd06202300da04c), (778,0x7e83541a00cd06482300da05d), (846,0xa7038019c06002f012808c009), (886,0xee05e82c015e0ad053029411c02e), (891,0x2e00fd07803541a00cd064823010007103401740a0030), (907,0x7803541a00c906002d011808003401840ba04101c00d003a009), (916,0xf8078038012c08003c81c40d006102e016007e03800f005c012005), (1033,0xec07482f01600ad054829c11802c), (1064,0x12e07782b80e203e01800bc04c00e), (1073,0xb40510218108034), (1075,0xfd06e03601aa0d006683241700a9051026412c08c044021c10804c02400a0048018), (1083,0x5e02e00f0074832415209604001e40e4071032016007003300f005c012005), (1119,0xc9063821c0ac04e), (1129,0x1980a9053821c09802e), (1142,0x1980a2049021810804c)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdad06d4836ac13160987004a827dc136e098f04b440f2e1a7a0d3901ccc09a4067302cd0182409661bbe03c90382814bc1c4e0527070a809561d12073e8033c2434121e08fd04af4018e1a620d3b0689842f419f60fb500548186416820065058a804a40c4a0d3900bb806240c060b2b0680833fc031600c9006e802fc16e20997006180fac07ea03df00c38343c01aa0d47069e834d41a360cf7067a833cc19de0ae3003d801cc00c6006705b68007c065e0d8d01a6841d407320397057d82da40aa201d38362813d200cf0d13069a834e41a760cff0054818940c320b41003282c54025205ed06778353c217a0cfb0687803541f6a017700c48086407be04b7030182cac1a02018b00648037401c200c301fb82dac07de0b7503ed80a9416ce01870571801cc109209e5003d8018c131a03bb04ee802fc16e209ed04dd81f1413aa09f3005282654134e09fb01fd827c4138e03eb01fa8118c06420a0304d1826740c4609f504d68267c1332097504bf8352c1a920d4704b8825ec1a0609af06888260c12ee09b5069e833dc19ea0cf101348185c139e0305042280d34078e0259012680b3405a202cf012a827841b1a09e704e68270c137e09d904ff826cc0672048500e9811fc136e09f704b28259c131e099100338262207770d31069d8344c217a0cfb07da802a40c320b41003282c5402520625069c805dc0312060305958340419fe018b006480374017e0b7104cb834d40bda0cef06a78343c01aa021901ef812dc01c200c301fb82dac07de0b7503ed80a9416ce07c501f580fd407f6046300c38188c1a8e0d1b067b833d419e60e31017a839c40892034d01e482b8c00f603bb00398018c20b2001e81e4c3914078103bb85ba82b8c00e6084901e383fec12620363848680d26122e0e53032a402fe1a260d35069c834ec19fe00a903128186416820065058a804a40bda0cef06a7842f419f60d0f006a83ed402ee0189010c80f7c096e0603059583404031600c9006e80384018603f705b580fbc16ea07db015282d9c0f8a03eb01fa80fec08c6034901908061c19e60a5d063a833c4147a0c670634831bc18ee0c7d0642833d4154a0c91067b82d54196a0cbb03118352c1a920d47069e8346c10760e7301e58247407760ded06fa8389c0a4e070503818322c0e7e06ad064683a2419b20c93066883854192e0c9b064f8328c194e0cad0658832dc197a0cc1066283324199a0cd5066b83374017e036305b68007c0e3e0483067683c3c19d60ce7067180f2419be038506c580d34122e047d0224824bc05d203cd825382dda079305550364813d206c70b75013480c14059a02d1016782da416ee092f042c83cc2017f0cd906a583a2419a20d13065d833dc16aa0cb5067a82a9419220cf3052e831d419e20a3d0633831a418de0c77063e832141a8e0c8b06468324c192e0c9b064f8328c194e0cad0658832dc197a0cc1066283324199a0cd5066b83374054a0b670739820ec1c9a0cfb07da842f41a1e0d3d069c834c41a360cef01e482db4003e071f005580d8c19da0f0f06758339c19c600bf0174810f4079a06cb07b98215c10aa0e9c8365c2a9416aa05690404813d41d3a06cb036281bbc04120b6881e6c3934079a087904978129416ed03cd82b48202409ea0cdf036580d12017f0e7307268344c154a0b55068881124017e0f7301b083ae41b220e9c81e4c393404d20305022480b3c108a0b770497821e207770d1305b3839cc1c9a0cfb07da842f41a8e0d010687834ec1a6a0d31068d833dc19ea0cf3067780eec132e0e0706ef82b8c00f60073003180f3407920449013482db4003e032f06c683644068a06cb027a81544134b008b057d4265e1bc60de5057d8441416d1091d872680a1c0eda0305022482db4059a02cf042282da416ee092f03ffc2164110903bb868982d9c1ce60b75041d8393419f60fb5085e8351c1a020d0f069e834ec1a720d3506988346c19e60cef01dd8381c1bbe0ae3008f80e2c003e0269018281124059a02cf042282da416ee04ab842c83dca07770de306f282bec16d2008b01da80eec16ee092f043e40f2e1c9a0b7503e2838c40f0202f501768252408920805048b8211410f2088501e5828ac123a04ab05bb41f6e0f8a0d3b069882dbc1c620781016b82dc40fb60e05071f81fe40886093105bb41f6e16e20b6f069d834c40fb60df10738839ac16ce0b6903ff81544220a0afa83ffc2da416e20d1b027a81ffc12d606cb00d782db20fff0b6f052e828f4073a03a301d282ddc15f605ad02d8824c41cae067703ff825b60fa20e1484b5c34f41a760d3101ea8250603be020683edc2dbc100207f9049882ddc0886055106f182504094a07db016e82db212830a5d051e80e7c0742039d02d6816c416d20e5707128123e0f9e0e148221c3f9415f502d7873c83d1201530065067d8343c01aa0d4f06a3833fc1a020d0306888344c1a7a0d39069a8346c19de100106f6837d41c020e030717838c41de200a9022183f8c14b60b4b07de837a4091e0b4d0271825040f0a053902e4820ac12d6096d04c9809a4169206bd0372813d40e5e055102a981d640eba0af7059481d94083a0b53016b80e7c02b6105a84c9c138c1a1e0d3d069d834e419ee0cf50679833bc0606103501f2811bc07a203d302238369c1b4603f501f58430212db0785052d83ef4055202a5015682d4410ce0b4284b5c2d2c169a04e3069e834ec1a720d1b007e8032c16520553027a81aec0d7a0b4505a480b3404d20305019380f9408de103f07908114407460b53020d8258e15ee094f8339817a212830b4b087682d1c11df029f01fb81bd6060606eb8194808c2091f0d4f006a840041c5e0a5b07de838c416960b3f07f1838041de20e03040f83e94205e0573081b817241b9e077903c281b8c16920b4707568121c07ee06b102a4800cc04620841009d80ca416a2103901814110e01520d11068d833ec1a1e0cff06a78035400ca1001070083bc41c620e2f0701837d41bda10bd06808344c0885) (ReplayFast.packedGroup 2 0x9e50033818e404b20e6704e082da407960b6d000f81db40452032f04e88089c13860095021e80ec420e9009581e58272c13ba0d1305b8827b413e609a70501827d4133e097f067f825c41a02097b0681826bc1a2209830687825dc136a0d3d069d834e41a620cf7067a80c14089202d3016a82114069a09ff04ec827841b1a039104f380f5406d6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x32101ef8118c096e00c3006480fdc07f603f501f780fac01ba00a500708271c16d609f104fd82dd4132a07c504ea81f6c054a09bb05b3802fc16e2099701dd8018c108e) (ReplayFast.packedGroup 0 0x6380c48062c0432))))
def a7 : List (Nat × Nat) := [(49,0xe006f036c1b40cb05041f00c806002e41680a904e026412c092045022010e08003c81740b4050024010807803801b80d4060026012008803c01d00c005c028012007002400c005), (51,0x3f41f00f407803b01c00dc06002f010007c), (84,0x5c02a413207900e805c012005), (233,0x6b833c14c096047022010e006), (298,0x7a03701b60d806a832c128054), (363,0x3f41e20e106c0354140060), (412,0x16007002000c205802b814009e020), (420,0x8003f41e80ec06e030017a0b405602700f803c), (433,0x4001fa0f407603701800b405602700f803c), (460,0x16007002000f206102b814009e020), (484,0x34019a0ad054828011c088), (485,0xb00380100079030815c09e009), (486,0x17e07f032010007a03b017809003e), (545,0x25c0c805701fc0e204801f00c004c00e), (583,0x70837c19e0ba04f027012408a), (597,0x7f83f41e20e8068033c160070), (885,0xb083500e805c02c0154088014), (890,0x70035010007403081700b00550280110040014), (1023,0x8003fc1e20ec074034019e0b0), (1143,0xe006a02000f206102c01540a004401a808003a014), (1184,0x29c0ce03701b40ba050027813408c00e), (1191,0x7f83d81700b7057829812c036), (1201,0x1fe0f606002e016e0a604b010006c02e), (1205,0xb805381e00ce04001c40dc05d027813408c009), (1206,0x7f83841be0ba04f027012408a), (1225,0x7c03c01c009603c81c40d006102e016007003500f005c012005), (1234,0x12e06402b80dc04801f00c004c00e)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfaa8122c34ec015206190312834e402ee04b7023180f7c043201f900c58062403060d35067f817b41a360d0f0031833ec01aa104f07048089c0c060065085e834041b820dcd06e781b0c0d7606bd00528030c019203f501f58091401ba00e102c480ccc074208bf05be80e7412d5033385c382e5412d603a501d180ccc161903a186a78352c1a920cf7067a80b74094e04a506d780e74072a039f01d08363415fe0485071f816b401b2047c82c4c2ee41eaa0b8f016f81294076a03b70199c38fc0b5a024b82d88162404930e25033e409161a7a0d31059982cdc165e0b3d00f3c0b7403a3039d0101402960c46062507df82c9c0826108a8030c27ec00c60e7503c7838c419fe006506a7833ec1a360d0f006a8413c1c120507069a834e41a7600a90312818640bda07b703fc820040fee0a0104ea805dc08c603df00c58274413b609a30113827b41406060304ce8188c13ea09ad04cf8266412ea10bd04bf8352c1a920d4704b88340412f60d0304d783444130609770689826d41a7a0cf7067a833cc19e20cef04158277c03a20fb701638030c019203f701fd80fd407d600dd005280384138e09f104d38265413e6044907c583eac04a603d101e980e74072a039f01d08369c137e0d8d04c7827a4065e0333019f8007c057e024501238092c049201e700ef80ddc06f209c304eb82734136609bd04db8262c00c209e502c8c261c12dd02c7854d8218a03a310bd0054815a417d60d0102b682f941a76056f05fc8018c1056080d073a81e3c1c620cff00328353c19f60d1b068780354209e0e090283834d41a720625030c817b40f6e07f9040081fdc02ee04b7023180f7c03160189069e830dc17be022703018188c1a8e0d030689834c419e60cef06e08371c04b200c3006480fdc07f601d10369837340d7606bd060e81d0417960e07074182f3c17a60bd705ed82f8417ce0bed033d8037401c204490461831641e160c57062a8314c18a20c4f062683124188a0c41061d824dc07a203d306d3824bc18660c2d061282fcc17f60bff0602830341d060d4f06a58352419ea0cf101228091c0e4a07f3074a838441c4a0c15060b8306c18460c0f0608830a4180e0c0b061a830040caa059905fe8157c0b220bf7037982fc41862005f00ef80b1c057d093785dc83d54171e0ba5016c812940fe603b501db821b61c4a05ac833dc2cdc165e0f21059e40746217a0beb069d834e402ee046301ef806241a6a0cff02f6834f4186e0d4b06a38343c1a260d1b0679833bc0dca04f50397837ac1bc20de306f282f14178e0bcd05e982f5c17b60be105f382fb417e60bfb05ff83014181a086d006e803841eaa0fd5033d8112407a20c1506d38305c183e01d10497c007c0593029501474074619ee0cf101228091c04960249061e81fcc184e0f070742830ac18760c3506188077c057e02c900e8421b61f460af5059b80b96073e0b3c812cc421c164d02278031802a40c060623030c8189400ca0cfb06878035419fe0d010681834441a260d3d069c8346c1cee081f0113809641aae06170172821b416220a5b059483ef4206e03030194811bc123a0785036f8373c0d7a0b49020c81134015e1092848ec2d1c11fb03f70118421b619f60d1b06898343c19fe0619040f834441a020625012c8185c05ca0d57073b83d4c1a760d39009483efc10c6086d0825805e41636032103c28423410ff0dcf036f421b61c9a014b00a68053c15e60b27042bc15440fb70de3038fc216c0b5902e58827838240a4e0d4f017282c44026a013d038f82b7a05cb104f07048353c025201330096840ac107a0ada812cc207c1cee0d1b07a9834f41a760d39069a8096405ca07db052d840bc1f7a1037086241f6e1a760d39069a8346c0bda0177014f80a94064207db040481e14204a0855852f823b210130a6307ee41f6e1cee0d1b03ed81e14204a06df035d81af416f203cb05be41f6e1cee0d1b03ed81b7c0d7606bd05c480f2c172d07db873b834f41a72028703bc80c14172e02cd016880b3c17120ba103cac1aec0f030de502dcc21640e2902e5840f8353c209e078f07048141c204a02e505a8816e4170902e586a78413c1c120507073b8207c0f1e06dd039a838c412920805017281dd4054a05ed001983ef4062a1037018741dd6103e0e7703c781b7c209e0e090283840941c620e4d07a9823b4147e0dcd06e78381c1ea204f902c981c7e107a102a8113c207c1cee0e4d068d83d4c01aa0d3b069c834d4044e0b1f05a582ba4166a0129012c817b402ee0bb100c5812dc018600c901fb80fec01ba00e105cc81e140f8a06df036e81b041b9e06bb035e81aa41ea20b8d05d181524107a06c50377824bc02d106ef85d981b2e05b206c981ce812920d8b0f73043c821b4176602d90356c0edc09490227840f839dc1a9e0d1b07188413c0f1e0e090283840940dbe06dd07a281cd40ff20801049b8089c0a4f0527030bc04c402760b108293c2c9402520b508113c3984103e0e7707268346c1ea60d4f069e834ec1a720d3506988096416a20a4b05df805dc1b92021906e68373c0d8606bb070383d4417260227027c80b7c04060597023fc0e7410fd0259840f8353c04b20b11081780eee07de03b180198033c0185025982f6805dc2046023580c5808a607de00c28113c34f41a760d39069882d44177e0b9300bb80b7c076e00bf810c8080a00c700a90301818640c4a006506a7833fc1a020d0306878344c1a7a0d3b069c834c41a360cfb05a082c54165601290031813a409ca04cb026d82dbc16e20b7705ba838c41cf200bf010bc1e041e8900bf8726838c4162a0b4107da8297401aa0b6b028380fdc0a7600c303ba81e5403160217012182db402fa023500a58053c049e024d057d844c4012b0551086d4018e1a2600a9030c82d0400ca0b1500948268c0c060b2b067d83ed414ba0a3d04ce826b40c46062504cc8343c01aa0975085e8353c1a960d47067f834041a7a0d3b069c834d41a620d1b067b833d419e60cef02f68018c02ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6190312834041a260d3b069c834d40bda017703db8060c031601f9010c80f7c08c607f9040081fdc12c20061024680adc01860b170052815a41fcd00618031839d40f1e0e31067f801941a9e0cfb068d8343c01aa104f07048141c1a6a0d39069d802a40c4a061902f681edc0ff2080103fb805dc096e046301ef8062c044e060303118352c1a8e0d010689834f419ee0cf50679833bc00c21025036f81b740e72024507db80b1c018600c901fa80fac01ba00e10199812140742001f014a80b14065e028f015f817e4069a0d8d01b480e3e071e03d481d0c12141cc202dd01d0812940e220f1f01cf837241baa0a3702c4c38fc1c0d0485855b8094a074302dd025283c7c073a0a4106e440cce1562) (ReplayFast.packedGroup 0 0x30c02a40c46))))
def a8 : List (Nat × Nat) := [(48,0x1e00e106c03541a00c905a02a414009c04c825812408804202000f206002080f003a01800b8050012005), (49,0x6402a413207900e805c012005), (74,0x3b817c0b005782a410e02e), (95,0xa083380dc05e028013c08c00e), (232,0x14e06701fc0e205e028013c08c00e), (243,0x29c0df06701fc0e2057028013c08c00e), (267,0x7e83c41c20d50680280132060), (275,0xf1054826410007900e805c012005), (276,0x13405a01f40f203c01c00d4048014), (282,0x14105a01f40f203c01c00d4048014), (292,0x3f81be0c005f82e816c03e), (293,0x7f03b81be0c005f82d81600af053023807c02e), (300,0x17007f03c01920b4053025810e08003400d0012006), (355,0x5a0218108034), (356,0x8b83600c005902b0150090018), (370,0x1fc0b603881bc06c02f), (455,0x17007802000fe07103601ac0a0030), (472,0x5a02700e805c01e00e006a024010007402800c), (477,0xb404e01f40f205c01e00e006a024010007402800c), (575,0xf107703b01d00d005801fc0de04f), (578,0xfe049021810807e), (659,0xfc06002d007a01d), (708,0x34015e0a90500238118088), (712,0x8003fc1fc0fc07d83e81f00f707b03d01e00ef07703b01d60ea074839c1cc0e5072038c1c40e006f83781b80db06d03641ae0d606a034c1a40cc065832802a), (732,0x7f83c41bc0d0067831811c04e), (779,0xc005a01f407a01d), (854,0x17e07f03bc10007f03b017809e03e), (866,0x5f81fa0f107603a01c00d005802000ec070030015c09e03e), (868,0x17e07f02000fe076038817809e03e), (869,0x17e07f02000fe076038815c09e03e), (887,0x2fc0fe07002000ec071030015c09e03e), (911,0x7f83c417c0b0057829811c02e), (954,0x1fa0f107083241680a904e026412c08804201f0098048014006002800c), (960,0x7f83c41bc0d0067831810e04e), (970,0x7f83c41bc0d0067832410e04e), (1005,0x7f83c417c0b0057829810e02e), (1028,0xd40510218108054), (1066,0xcc051021810804c), (1067,0x7f83c417c0b005782a410e02e), (1078,0x77037c1600af053027c11c02e), (1087,0x7403601a00c9053822010e048), (1150,0x15406a01e40b805802a811006a014), (1166,0x2a80d406001e40b8058022010006a014)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x65067d8343c01aa0d4f06a3833fc1a020d13069e834e41a6a0d1b0679833bc00c200db015f806cc16220a5b059483ef4169a01b5001984144218a00cf01eb8028c206e02690061839a4003e03f5021e82d14065e020680dac0a7c054a0b47081382d0a036702bf006d80184044e006300548180c0c32062500328351c19fe0d010689834f41a760d39069a8346c19f605ed00bb840a4053e02a500c580864064203df02318030c019203f501f58119c01c2065500d9806d4072f02d101c8c4094069b0aab040440b4614be0aa704764081e1a7a0d3b067b833d407a203d306d380e5c1b1901b5814381e1421a101b386898346c036606bb035e819ec07960b7d081382e5a036706230312833ec1a1e00d50689834f41a760d39068d833bc0b32043d01a680c1403660e6906f281b8c0dbe04f5029781de40f0a0565070382dec172e06f901e580b440e3101b3867d8343c01aa0d13069e834ec1a620d1b067b833d419e60cef033d80f2c003e01b50197806cc1b1a039101ea836ac040d067b85c48409c16f1065587e58409c17010599822481e6c0dbe0df10734839bc09ea0b8105bc8154407a6058f81d182bf208cf0b31081382cb2057f00db00308089c00c600a903018188c0c3206250032833ec1a1e00d5085e833fc1a020d13069e834ec1a720d3506988346c19de082b02b480afc14b60b2907de8119c09ea06bb035e82d14169204b78134812360796041908194119e169a0a5b07de803541bc60de5057b82d14074603d3081880f6c07cf00dd004540afe00c6082b00308089c015206030311818640c4a0065067d8343c01aa0d47067f834041a260d3d069d834e41a6a0d1b067b833d419e60cef02f6805dc053e02a501568062c07be0463015f83edc058e00c3006480fec07ea03eb0070811241f16079b013482024003e032f017480f4407a60da706c680e5c07660e69042a81a940dca073b035c838240b9503b385308290416b20dc88174c29a41f5502bf869d802a40c320625069c805dc08c60321010c8062c1a6a0cff02f68018c105600db00308089c0c0606230032833ec1a1e00d506a3834041a7a0d31067b833d419e60cef015f81b0c0d7606bd01b78030c019203f501f580f9c01c20449013480ba4003e08bf05d280cbc076503e7859780f2c1665036f858c80f2c163902bf86e1834ec015206190312834e402ee03df00c5801841a6a0cff02f680a940552029f02b48018c105600db01138180c0c460065067d8343c01aa0d4f06808344c1a7a0d1b0677813d41bda0df106f183794057e00c901b78037401c2100f03cd814ec0dca0507035282e0415fa0b7901d0c0e8c07a5036f86f8837ac1a7a0d3b059882cdc167606f7059640afe1be20deb014f81c5c163500db80308018c015206190032833ec1a1e00d506a7833fc1a260d3d069c834d41a36104f073a81e3c1c120507006d840940dbe02bf07de840dc168606bb035e80a94168a0b49001980b34062a030e815fc33fc00ca0d4f067d8346c1a1e0063006a8413c1c120507073a8344c0f1e00db036e81cbc0e7206df081280184044e00a903018188c0c32062506a5834041a7a0d3b069c834d41a620cf7067a833cc0bda0177081480a9405ea02ed00c58086404be0463055382e04018602bf047680fd407d60449036181aec0d7a034d05bc82df404ba02090101808941b62033b819d8363201b70d1b06878018c19f600d508278382400c200a903018188c0c3206250032833fc1a020d3b069c834d4105600db07de83edc058e05ed00bb80bd403160463019fc032401c20448806dc02a40ad2006304158205c101a0cff00328353c19f60d1b068780354209e0e09028381e3c1cea006101138180c0c4606190312834041a260d3d069d834e41a6a0cef006d82c4416520b4d019f81aec0d7a0b4505a4809a408320449022b8117c08e20033006180f441e4202a9015280ab407f60b5305a882d0c06d3093107e982124122d033f85a68353c0dca04f503528378c1bca0b43057b82d14054a03a3001980f5c07a500db867f801941a9e0cfb068d8343c00c600d50827838240a0e078f073a80184044e00a903018188c0c32062506a3834041a260d3b069c834d40bda0177015280bd4031603df023181124057e06a5037281af401b60419007080324163900db8311818940892044701f38180c19f60d0f006a833cc19de002107df82cdc065e03f5006d40afe162e0b2d0147c03840191006181138018c015206030311818640c4a0065067d8343c01aa10bd067f834041a220d13069d834e41a6a0d31068d833bc00c20a67058f82d2c166a0aaf05d683f6c0bda017700c3806240316021901ef8118c018600c901fb80fec07ea03ef01f58037417320bb103c281f14051e102505bf80afc1b9a0dcf036181aec171a096b01d280e8c160a0e3f02d8815e406660aeb019ec0ddc00e5033382c78162c00cd02bf836f842e41cd2055105c6844141609028f85d882e640f8a0cfb05578299c1fb60bad085e8352c1a8e0d3d069d834c41a360cf7067a833bc10560569043b8417407a20da70147813d40d8606bb035e82e34174603970123836340412033f00ef80afa051f0de306f28410200c302270031802a40c060623030c8189400ca0cfb068780354217a0d4f067f834041a260d3d069d834e41a6a0d31068d838c4209e0e7503c7838240a0e0061059483ef4169a028f036f81b740d8606bb035e81cd4168a0b4903fc820040832109103fb8037416a6039d081840a3e169a0b1106a7833fc1a020d0f0689834f41a760d39069a833bc10560569016282d4407de00c3006780f7408be003301e88113c088e02b101b78103c0832028f019e8119a058b0b4d073a834f41a760d31068d81ecc0ff20801049882d4c058a04f5036181aec168a0f2101ce80b7c1f3102c585a6834ec1a620de306f282bdc168a039f00ad809161e4200a581ed8022a00c30cff00328353c19f60d1b06878018c01aa104f07048141c0f1e0e7507188089c00c1) (ReplayFast.packedGroup 3 0xb1614b20d3d069d834e41a36108102c184122057f032100bc4096604e607290825406d619f602c7052c8343c01aa0cff069d834e41a360cef08278141c0f6601b501ef811c402f2014d007282c9c089e093107e982274122501b58590834f41a76025901e8824c41fa6084b0488406ce0ad2082b030c8149c0c060d4f067f8343c1a360cfb0677806cc14b60b4b059483ef41c62104f03c780b140a0d01b382b4820ac0c32052703128353c19fe0d0f069d834e41a360cfb0677804a414b20fbf058f80b1c1c62104f073a81e3c0a0e07b303fc824c404b20b2701ef8036e029a01788030c089c00c600a90301818640c4a))
def a9 : List (Nat × Nat) := [(48,0xa904c82000f203c00e805c012005), (82,0xb882b80dc03e01800bc04c00e), (109,0x14006002000fe04101c00dc060020), (217,0x3c01d20c905c82d015209904b02000c003d0130074012005), (218,0xfd07c03c01cc0e407083241800bc05a02b414c09c04c82000f8079034010407003701a005c012005), (259,0x5c02c40f004001c80e2068032013c012005), (290,0xf005702000fe07103701a009e03e01800bc04c00e), (300,0x1f00f0070030012c08003c81c40d006102e015408203800f005c012005), (327,0x2680b403b80f007003701a809002e014), (351,0xb0830010004101f00e0060020), (354,0x7c03c01c00c906002d01520a6051025811c08704001e40d006102e010407003400f005c012005), (360,0x66021810804c), (372,0xf00510218108070), (409,0x7e83e01e80f007003701800ad055829410007c), (413,0x54c0e406a0330190084022), (414,0x12c05601c409a03c01800b404800c), (415,0x5e02680f805a02000f206802c00f007003701a809002e014), (422,0x6a0218108054), (436,0x3fc1fa0f407303901c20dc066821c0f806d), (439,0x2c00e006b033816808003c8184068009), (456,0xe806c033419208804302100a8048), (459,0xe806c03241100860420150098048), (464,0x17007802000e2068028013c06002f), (473,0xce051021810804e), (499,0x25c0ae03700dc066030017809802e00e), (582,0x7c038010007903401840b005702780e006e009), (603,0x3e01c008003c81a00c205702780e006e009), (711,0x1980ae03881bc09e04c)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x105100678115c095a00a3006e803840186044901f780bc404d20ad505668007c0f660483040281f5c0f9a07d9056b8129c1c2a04a506d780eee11ea047c8176c2b141cea0abd007e82b0c152a0a33052a83724053e02a5015680bd405da0ac7035281b940d9e06c3035d81af415920acd020c80eec15a203570417811241d3e0ea10234811b40e16074101048289c04b903bb856182a5414660a5506e482b141cea02a5056381a940dca06bd056681aec159206c3015482b5405da02f5015680a7c1aae0abd0803820ec08be0469023681c2c01860209012e8289c071303fb03a0402ae157a00fd06a7802ac20a60ad5009d80eea01570abd007e8355c0f6e106503fc82b541276095701f782b5c15a200c3020980d5c20cd00a786888018415860a950519833ec14aa0dc9003282af41a260ac50687803541a9e0cff0680834ec1a720d35068d80434025200ab071883ebc209e0e7503c78029c0a0e06df036e83f9c0d8606bb039a82b1c1592038902f6805dc054a02b7010c80f7c0ff20ad504a4824c415a2096b01c5c0e7415ad0389871882af40bfa0695055f81fe4054a01b48055c01941a220061055e804a4021a0ac3054a828cc19f60a5506e48344c158a0d0f006a8353c1a8e0cff0680834ec1a720d35068d833cc19de0acf005580084157e032f01c58165c0bda017707fb84154053e02a901528061c03160219084e82ae415960ad50563801cc01860e6f0352836b4109203f501f581b940876038882cbc38bc213d00ab856782af40252010d0562834ec1a720d35068d806d41fee029f015282b2c158e0e6f035281b940d7606bd056482b340796031d0190802a6036600c88053c01941a220061055e804a4021a0ac3054a828cc19f60a5506e48344c158a0d0f006a8353c1a920d47067f834041a760d39069a8346c19ea0cf30677838c41f5e104f03c7823640a0e00a90317817b402ee018700c580f7c018600c901f780fd407d600e30010802ac065e038b0053816ec0bba0597056880d5c040e06918564819ee0d76059986f2813d20b2f0ad5054a82b0c100e080f016b8286c1d3a10550152820cc023e0ab88054c2b140f1e0e75071882af40d2205fd034a81a3c157e01b503db81fe4144200a9015480a9415aa0ac7035281b940d9e082f02c6c3a7c058b0ea10486406d602520d4f001984144030601b3806e805fa01530a230562839d414660ac3015480a94055a0ad5056382014107606a5043e824440dca070b075b81c3c1d0e0a1f03784018e157a012900868353c05ae07f9056a81edc077500618032833ec1a1e00d506a7833fc1a020d0306888344c1a7a0d3b069c834d41a3600a90312818640c0600630030806d41c9a0e77040f806cc16220a3b052d840bc1f7a02c505a58138c09b204eb043c82d44107a083f041d82b7c168601350297c01cc06df01f700f440b16103e0e770726838c4209e078f04ac83f9c0a0e06df036e837341b9e0735070383d44200604f9012cc165c10f101b386a7806d4103e0e770726813a409da04e502658136c10f2087b00d982c7c166a0bb305d8804a410b6083d041f82c1415d6014b0113c01cc030e017c80d9c38c4209e078f0704806ca036b01b5052d82d3409c604d705a582d441c62104f073a81e3c0a0e07b30801406d609ca0fc10534838c4209e078f00d9c423c0a0d00618031802a40c060623030c8189400ca0cfb0687803541a9e0cff0681834441a260d3d069d834e41a6a0d31068d833bc044e006106ab8149c0c2e01b300da82c4414b60b2907de82d34026a013d056f8391404b202c501b781e14204a0b430297815841b9e0551036f82bdc1bf20e6902ce81bdc1689052f868d81e14204a0b43069e834e41a6a0d31085c840f40d8606bb035e814bc06060b45033d82d2206df0b47013980c0c0652091c8162c391414b60fbd07188413c1cea078f028381b7c0dba103703d9837340d8606bb035e81b041b9e06a9039b8381c168a0b4902bc8165c059a090f018783f4c064e01d105a9409661c8a0a5b07de8346c16960e310827839d40f1e0507036f81ecc1b9a06c3035d81af41b9e07f9070382d240af2093102c68106416a6109100af8056c0b660af680dac06cc00ca00a9030c801840a4e0d5701138018c0c460625067d8343c01aa0d4706818344c1a7a0d3b069a8346c19de01290099804b41f7e0b21016382b6c1c8a01b502cc80964058a0b1b03c284094162e036f036f842e41bf20e6902b0815440b3a0b19057981bde109603a30379c07a40cfb03e101ea40dbe162e0d3d069a834c40d8606bb035e82c6406de0b1d033dc0c94064e02cd00f48160e078e02028162c34f41a720d31068d809cc2096030300a580534029e0327057982c9c0aa20de302d6813d410d208650361841da04b30cfb016382c8415360d0f006a8344c1a360259058d81e14058a0dcb06e7815440b0606df0579840841cd2065581d182c62058b0b21012c82c6c19f602c706898346c19de02c506e6842e20b330cfb01638344c1a7a0d39068d839d40f1e06df035d81af41b9e0b19058e809a4083202cd018780c54064a032701f2811bc211501b5867d8019400c2012901638089c164200a907df82964025a01b3030c8149c00c6062303128343c01aa0d4f067f8344c1a360b1f07188413c1cea078f028381b7c0f6606bb035e8373c0ff20b19058e824c408320b2700a680e74205901b38032802a40c32006102938355c044e006303018188c0c4a0cfb068780354217a0d03069e834ec1a6a0d1b0677815bc1056056d02b4806cc036a0b11052d82ca41f7a0b4d009a804f415be052f027a837ac0b3a084b01e88211c07c201e905a1414be1a7a0d39035d81af4168a0b49013481064059a04490233c11bc061d01b5885e833ec1a1e00d50032802a400c602270030806cc0ad2082b040b820340c32061702938355c0c46062506a78351c02520133009683efc164202c7056d806d4058a0de306f282bcc1632014b01d184082058b0cfb016382a6c0589) (ReplayFast.packedGroup 2 0x50703c7839d4014e0ac1071782af414660e4f04ab80bc4026a013d009d82ae40d360ad5041e81ecc1222043b806c8201205e30d11068980184158a0821005382b0412ae0cfb068d834c41a7a0d0f0680833fc01aa006506a7829541f360e2f0800818740f1e104f0283834d41a720e75005580bb4157a00fd05198352c1a920d470679833bc0066))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa300708030c089203ef01fa809a415aa0acd000f81ecc129a032f04028081c08db07d5056440bc619fe006506a7833ec1a220061052a8346c1a1e0d13056280354209e) (ReplayFast.packedGroup 0 0x47d8679833bc00661051006780f5c08ae))))
def a10 : List (Nat × Nat) := [(48,0x2a413207900e805c012005), (49,0x2000f107083601aa0d005a02a01400790300104050024010007402800c), (83,0x4c82000f204100e805c012005), (84,0x28013405a020008203c01c00dc06a030012008002e014), (85,0x7c03a41c20d806a83401820b4054028010007903000dc050024010007402800c), (217,0x28008002080f007003701980c0040017), (218,0x16808002e010407003701a80c004802000e805c02800c), (275,0x6002b00d804101f00f0070030016809004000c), (300,0x10007883a01a00b0056829411a070), (354,0x8003f41d80e9072837017807c), (374,0x7c03a41c20d806a83041680a804b022010808003c81840ba05002400dc05002400e806002800e), (376,0x1e20e9070826410007900e805c012005), (439,0x9683300d805c028013408800c), (452,0xdc06c03541a40c403c81d40a8035), (453,0x1fc0a803881bc09e028), (477,0x17a07e82ec0f807b03901a80b403a), (541,0x4001f60e106e03601a00bf050027012408a), (563,0xbc82000c205e02e01600a0020), (566,0x1c20df06b82a009c028), (574,0xf807803841b00d506803041680a8050027012c08003c81c40d006102e00f007003701a80a004802000f007403001700a0030012005), (663,0x6602b00d805c028013408803c01800b404800c), (705,0x29c0ce03881b40d205e028013c08c00e), (710,0x4001fa0e9072837017807c), (715,0x1820b705a02701320960440210030014), (716,0x33c18c0a604b022010e006), (810,0x19c0b403881bc06802f), (829,0x33c1920a604b022010e006), (830,0xa683c010007103701b00a0030), (840,0xc9054029812c0880438138050006), (889,0x78033010007103701b00b8050026811006000c), (891,0x3f41e00ed06602b410007102e014009e04d02200c005e00c)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc30064841d407a20db906cc821241b4e040503828102c070a0d8d048b80e540b2b092d05bb4055616ea0b67040a820a410160d4f0311840041c5e0b4107138380c1c020df5058a83ed414ba0a3d0552803e41656055302be81524108e070501c28245c121e092d0466818e40b2a0b7702f48385402aa06e9080c813ae073a0b688241c2c541682012905b983f1c1036055102a982bec1656014b007c806d402fa02a900c582dd40186089d00b640da6162a0d4f0800838bc16820129052e82dac0a0e072101b2c1e740a7101e780318346c1a260d0f068883e541a9e0cff0680834f41a760d39069a833ec19de034b0312818640c460b73053582acc21be0b4f05918413c025205ed00bb8141c054a02ad01548062c07be0b8305dd81dd401860fe7044e82ed4101a081704158120c07a2036905de4018e1a220d0f06898346c19f601e705578018c175d01e7867d8346c1a260d0f06888029c1f2a0d4f067f834f41a760d39069a834c419de0e3107d78413c1cea078f0312818640c460e09028382acc21be0b4f0591804a40bda017703db8086407be07f9040081fdc177a036505da8120c0dbe06c3035d81af4172201e705d34120e176a0d3b068d820ac0ad20f21033d82e4206cb104f070483ebc0c460d4f040f825241fce0bbb015b82e0a014f0aa505b98018e0c4601228030c019419f60d0f006a842f41a9e0cff06808340c1a220d13069e834ec1a720d3506988346c00c20ac3051982954152a0ac5055e83724014e00630567813a409c604d902758132415820f9b056882b5415ae0e2f073b8393c06ca0785037c8120c204a06df081c83734107a06cf827c8381a09070ad1073b82b54100e080f07e98120c0d9d06f9826c813a41a9e10a48367c2af401fa0ad505688353c00661051004d8033c03e600dd006180fec096e10a1041f821f410ba085b02a5c022c157504b783e0820ec122d04838568839dc15aa0a95056180a94055a0ac70352820ec0e16087d048b83ae411160e9c81b2c035400c60acf027482b041a9e0e2f08008187409c60ad10727839dc157a0a5507cd803f409b20ad5014882b2c0a0e029f01fb814ec04621057011f811ac01c200330225804d410421073055c4018e157a0a5505198353c1c620faf0827839d40f1e011502838018c09d204e3026c813ac09920ac1056882b5415ae0e4f03d98201405e307e103e8808961c2a00ab831a83dc200c70abd003182b0412ba105303fc82b540f6202ed05634018e09da04e5003182b42014f0d11003082b0c152a0a33067d829541b920065055e8344c158a0d0f006a8353c1a960d47067f834041a060d3d069c834d41a3600a7056083e6c1c5e00fd08008187401560acf01b281e140a7604b7081282b1c05da02a5056a808941bf20e050734839dc15920ad10178804d4027a0ab9024181b3c159a06bd037081aa40e5e054b03ae8167405aa084b018380c96064a10a08367c2ae415920ac7056782b0c152a0a33052a83724158a0d3d069a834c41a3603cb016680c94064e10a101e380de40406059d03618152c1d5a06e08241c344415720ad1056782af401fa0ac3054a828cc19f60a5506e48344c158a0d01069e834ec1a720d1b02418264c0dc20269035481cbc159a054b03ae8167405aa084b035bc0c1c0c5f03e501e840bc600c20d11068982b141a960cfb068d8343c19fe0d4f006a8295400ca00a707cd82af401fa0ac10717840040c3a00ab069c834f41a06036503c2814ec096e0acf081282b1c054a0225073b82b441cd20ac906a3834041a6a0cf30677800cc218a00cf01348030c003e03f5021e80cbc0b2d0225868d8344c1a220ac5081282b3c15860a950519833ec14aa0dc90681834f41a6a0d31067b833cc0dbe06dd036181aec0d7a0483039c81cbc15920acd01e58106404d202cd019280c9c0656046f01018428404ba044d06cf83654078e0db7017880892096f0d11068980184158a0d39069e8340c19fe0065055e802ac06ca078505678029c15820cfb068d8343c1a9e00d50717840040c3a0a5507cd803f415860a950519837241a8e0cf3067780d5c090604b70372837c41bf20e050734839bc1cee04f5056482b1c15a20eb301528264c105e026906c783a8c1d3e001f01978165c026a013d02eec16741571059786a7833fc1a020d39069a800cc20a203d700518081a096f0d1100308344c158a0ac3054a828cc19f60a5506e48346c1a1e0cff06a78035400ca00a707cd82af401fa0ac10717840040c3a00ab01ab8120c1a720d3d068180d940f0a053b05678165c1a8e0d01069a81adc0d4a0737039a81cbc158e02a5025b82b44105e09930757809a40eb20acc825bc2af401fa0ac7017682b5412960807025b804d4027a0ab902ddc20f4121904b7855e803f4158e02ed056a82b3c054a0d4f001984144218a01f30070809a421420acd041f81d640eba091703b2812b61d7e08c48241c2b3c0d7606bd0564812dc1599047d820c809a42065035781ab8208415a10365856782b2c04e608ee8055c01841a2200a70560833ec1a360d0f067f8353c01aa00650717840040c3a0abd052a83e6c01fa0ac3054a828cc1b920d1305628352c1a020d03069e834e41a6a0d31067b833cc209e0e7503c78141c01560fe7036f81b74158e06c3035d81af40e72072f056482b34083202ed056a8414c054a0269016680c3c064a03270195811bc21420203012e8113408920db7011280fd4078e0d9f0178c0d9406c102ed86a7804ec07de02b701d8402ae19fe006506a7833ec1a220061052a8346c1a1e0d13056280354209e050703c7839d4014e0ac10717840040c3a0ac3054a828cc1b920abd017882b4406ae00ab009a804f402760ab9056a8391c0f66094d040281a6c01b20911048983a7c0e6e082f036081b9201570061068880bc415a20357067d8346c1a620d3d06898343c1a020cff006a80194014e0ac106a7829541f360e2f080081874158a078f08278141c1a6a0d39073a802ac05da0abd007e8351c08f9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf9018a80f5c00420b2b0183841d4052a0247025082db4051a0b7703f5822cc0e66075a80aac344c16e6081504148202c16e20cfb068d834d41a720d3d0687833fc03ce062301b482c541a9e1001071782d0402520e270701837d414ba0a3d05528018c1a220f950680834ec19ee0cf5014f80a94055a02a905b382dd4111e015500bb8062c07be) (ReplayFast.packedGroup 1 0x55600c20cfb06878035400c60fb505b98188c1a9e10010717834f403ce036903c48120c0a720b1505a0804a41a8e0cf30677820a402aa05ed03fa800cc218a))))
def a11 : List (Nat × Nat) := [(48,0x13207900e805c012005), (49,0x1680a904c82581000780300074012005), (83,0x32015209904b02201080780300120050018), (85,0x8003fc1fa0c105d82c0140040), (170,0x1d20c805a02a41320880400120060028012008003a01700a0030012005), (243,0x1c20b4054826412c08003c0074012005), (274,0x8003fc1fa0da06082c014009e04e0248114040), (374,0x2d00fa07902680e006a024010007402800c), (376,0x8003fc1fa0e106f83041600a004e0248114040), (402,0x16106602a00d805c028011005000c), (427,0x1d20c905401e40d2028), (434,0x7c82e013209604a02200b2018), (436,0x1f20e006a03201700b404c8258110084040014009002000e806002800c), (574,0x16107c02000f2068030815c070037), (577,0x1e20d806a83201800b805a02a411008704001e00c204801800a004802000e805c02800c), (598,0x3f81f60f807b839816c076), (603,0x8003f41f40f4078835419a07c), (629,0x19c0c803f81c40de048), (677,0x12e05702a00dc03e01800a004c00e), (714,0x2020fd07c83200fc048), (715,0xb103c016808003881a00c805c02780f007003701a8074012005), (733,0x8003f41e80f106e02f015a07c), (750,0x7602f01600a80520230058028), (791,0xb083c010007103601a00a0030), (859,0x78038010007103601a00c205e02e0140060020), (871,0x3401980b0056028013808e045022010800c)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x84906cf80f1c07d2038d86c680e34023d06038541829cc1f4a05750546837bc1bee0e3f027a829dc0d7606d1054281c0c0746084901ea80f8c1fdd05598539820ac047a055102a9829dc14f6014b0081810641ffa017a811ec29cc103e0a8d011e81b6410560a83080e8156c14ea0deb0279c1c0c109201d6826ac0f6400e5016f854383ee415020a7307258019402de082502ba815cc0aa2055302a0829dc14f60a7500a58040c025a036900e7c0a7c039e0483873a82a2a02df0d4f052781424150e0a73026a809cc053e04f30548818fc02de10c50181804a4025a0329053a808c40a8210d502e6405be150e04d5027982a440c7e029f0139829cc1c960d4f0527814241f720a2d0540829fc1c660e7504a6844bc090606a3054481dc40d7a05c903728205c1056081f0358805bc0f7203690402804b401b20a75029cc211c122104f3814f809cc1a9e04f28241c29cc1c96063f02414135614e60a8107dc8392c00ca0d4f052781424150e0a8b0719839d4039e04d502e4820ac103e0a8d029c82a440262003301eb80f4406e2037305418155614ea055f06e5840720a730a81053982a2c1cea0e4b07dc81724103e082b040b82a1c00ca01cf0719829fc0c7e094d03fc844bc0d4607b900b781ac406d206e500968373c203a0a74826ac2a1c14e60e4b003282a2c1cea01cf06a7809ec09aa0a910279c04c407da0fb2826ac2a2c0ee20a890543809ec14e60e4b0032839d4039e0e33031f825340907112f03518120c0aea057302a98150414f60a750081804b406d104838543829cc1056081f00b780da4025a0a75080e815040aa60a7b020c8102c026210d50094817320817023102358114206d30d4f07d8405be151a0d4f0081805bc14f6003303318197c07ae0a93053b80d8e073e03d280e7c2a2c1c660a4f0516829fc14e20d4f015880abc056a0a910541818fc129a06a303fe803641222091304218048e106a00a7844683a7200cb05550031c20340ae9006186a7833fc1a020d0306888343c1a260d3d069d834e41a6a0d1b067d8035400ca006107ca8018c014e0a33052a82a54158a0ad306e481e5c02460363030e818a40c0e0ac1055f8073c09de04f302708134415a20ad5056b839dc1032088f036f81b7411ca06c10354822ac1d3a083304298220a039f0abd0560804a40f2e0d4f0567838c41cea095303fc81edc214601cf001940d8e158a0ad303cb80d2c20020acf071782b0409de04e1056882b5402ab088f01194048e0f2e0abd006a8353c159606f90827814e4159e061d03148181c053e0ac1055f804a403a900a787ca803541a9e107b005380da402aa078500918188c156610df01b1813bc09e604e105da82eec1c9a0e77040f821e40dbe0839041e8373c0a920f5081b1c1e14175e0e310827839d403ce07f9039a81ecc0dba0bbb040f8137c176901e7849e813541779012383c2841ec06d20f95080083eec0a720e0107018048c09de04f300f382094052b06dd0146c1cdc11b501e787dd8156421bd0155806a8353c014e0483083d80da4025206f90827805540c4a062303018404c167201d5801984144039f0183006e805f202ab0f95006a8353c1f7610e7029c800cc0f2e079b011f80c54224610de8053c41ec154a0b73005382d040c4604ef02798138420020b7105ba838041c06081b084a815ca00c7006100328353c19fe0d0106888343c1a260d3b069c834d41a360cfb003182b1415a60abd03cb80554039e0acf00f3818740c520607056082afc025201b500bb80a94055a105501548061c158e0ab9056a8409400e6088f04688075203cf00630688833ec1a360d35069c834ec1a260d0f0680833fc00ca006100e782b3c158a0ad300aa81e5c1f2a0a95052a828cc1b920abd006a8353c1a8e0d3d0679833bc2002053906fa8380c1c5e0ac100948079c0bda00330862803e4062a0021018380a54048e0acd014681af40e7206e480f3c2b4c158a02a5082a80aa4158e0ab9056a84094111e0233030a8209c15a201d7803980f6407a101cf856282b4c02aa0797055e803541a9e0e3101a5839d40c3a0629030382b04157e012900da805dc0f6e018700c58030c112e01cf03fc80a9420aa02a9056382ae415aa007300eac212406c501cf8562829541a9e0943046882b541fce02b70563405560f2e0abd006a8353c159606f90827814ec0a720acf0717818a40c0e029f0560806d4157d0063868d8344c1a1e0d11003083e5400ca0cfb006a8353c19fe0d01069e834ec1a720d3500318079c02aa0483083d80da40252071103c28073c0c4a062302f6805dc156610df014f80a940552018b01ef82e0c177600c30064839bc204a06a5044e836e41056081f037282ed40d7603d105c883664080a040b01034073e02aa0cfb068d834d41a720d3b069e8344c1a1e0d11067f8035400ca006100f381c440f0a048306a7841ec06d20129003183e541a960d470681833dc19e60cf10677840041f7605390701838240e2e082506f4840940dba0dc9047681cdc1bb602a5046d8237c0bda00330464803e403e6031502428008403d201ed01838075c03aa02d300e741c5e19f60d1b0687833fc1a9e00d50032840041c060df506f68344400c2015507dd834d41a720d3b069e8344c03ce07110241841ec06d20129003183e541a020cef086f81c5c0bda00330862803e4062a0b3901838154c048e0f97027a41c5e1f760f95086f81e14054a02ad015482e0c10ce0bba8388c353c20f60369024181be40e210369852d82d3c06d20fbc8388c04a40e22062503118404c0bd90711872f81e6c0a7106f987048141a09070b23016380da60c460de880aac33ec1a1e00d500328018403ce0063085e8353c19fe0d0106888344c1a7a0d3b069c834d41a620d1b07da82dcc162a06230800838041c5e0b41009480da40f12048305b8805540aea055102a982bec1656014b007c806d402fa02a900c482dd40886088f05bb80e56125a08da80aac346c1a6a0d39069d8344c1a220d01067f8019402a9) (ReplayFast.packedGroup 3 0x6078549805ec1b96055102a980f2414ee0a7b053a8052c073e010307f5405ee151a067b054283c84073a03df01f183fbc02f604f500a8816a61bc60a7682adc343c055e0a83015882a44056a0d57068982a041cea0cfb07dc8344414e60d01069e834ec1a720d3506988346c19de0771013d82a240ab2060706f6838040ab6057302a88154c0a820a77053d829d402960103020c805ec030e01890231801cc01160449042480f1c0b520a8c8303c09ec1a1e02af054180ac4152202b506ab833ec1f720d1305408344414e60d01069e834ec1a720d3506988346c19ee0cf506778180c1b96055102a980f2414ee0a7b053a8052c0206041900bd8061c031204630853801cc0116044902268016c1b32))
def a12 : List (Nat × Nat) := [(48,0x9900e805c012005), (49,0x7383241700b00548298110028), (50,0x7383241700b0054822010e028), (83,0x7e83d41d40e6072030816a0a2), (145,0xfd07a83b41cc0e4066830816a0a2), (170,0x7e83e41e20d806a8324170078), (183,0x6a03041700b504c022010808003c814009004402080c005002000e806002800c), (189,0x3f41e00dc06803241800a6050026012c08804382000fe0680280104078030010006001c006), (231,0x3981920c105c02d416009802e815403a018), (234,0x6002d013805c02080f007003701a80c004802000e805c02800c), (235,0x7802b010007103601a00a003c01800b404800c), (243,0x2020f807082040f0041), (286,0x3f41d20dc06c83401920b805a8298130096044021c10005002600f00600280120060018006), (326,0x10007c83a01b00d506282e012a078), (330,0x8003e41d00d806a83401920b804a82200f0048), (433,0x17007802000fe071034014006002f), (436,0x2000b804101f00f0070030010007402800c), (454,0x12c07602b00f807203801a80cc0640260108078030016809004400c), (458,0x7f83f41f20f40740360170078), (517,0x7c035010007903b01d00d005c02c0154088014), (577,0xd106482600c0018), (618,0xb882b00d803c01800b404800c), (633,0x1fa0f006e034019a0c40560230100071034014009803c01800b404800c), (668,0x8003f41f40dc06682f015a07c), (682,0xcd06482e016a0b0054828013008804380b0050018), (684,0xfd07c03a41b80d906803241800b805a826012c08804382000f205802b814009804101e00c00500240100060018006), (685,0xf807083641800b805a826012c08003c81740aa0410130074012005), (724,0x98047821c05c018), (769,0xfd07403701b20d006482e014c0a004c02581100870400140098030014006001c006), (771,0x1fc0fd07803701a00cd06483001700b50548280130096044021c10007903881a00a004101e00c004001d00c0038012006), (892,0x1a80b404e0254108014)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa77053a82a14025a062981bb80e8c0c0f007301b4c0f6407a9020f8545839d414e60d3b069c834c41a36082b040f82a3406d2020f0096829d4203a0dcb06e7815440aa60a77053d8052c0206017901fc80624150a008b01cf80e9c0c51036985398207c151a082b054581df41cea0d3d069d834d41a360d5703db81894203a0a7501b48181c1522071781b98075a0c4b0a8d06e58373c0aa20553053b829ec0296010307ea80fe4073e06248314c1c540fba0a9281b4c2a3414ea037700eb405ae15020a73069d834e41a6a0d1b0725805ac0ae6057502a08373c0aa20553053a829dc14f6012d00a58040c06d2043b054580a9415060e6f035281b8a08770e7503be8172202d70a73072582a041a9e0d3d069d834e41a6a0d31068d820ac103e05bf0314810ec0b0e016b0098804b414ea101d02a08372c1b9e05510388c2a4414ea0a8d031f8226c06ce0a8301ed837e40b3a037907e140f6e14ee0a8d036c80f6c07ca008b018380e8c073e03a7054281c540fde0a92836cc29d4151a0a4f051680f4c07a203a301cf80e9c10960a85038a82a4c0b42093303f68169a0b0f0a7307258353c006603d70197815f40aa20553053b829ec0296010301b4410ee14e6081f0546820ac1c960a4f05168353c1c66043b0548804c40b0d043b873a818fc11360a2503d9810ea0c530a8105398207c104a082b07258293c145a0d4f068d8355c054a02ad015482a0c15220e6f0352818fc1136043b02e18373c0aa205530372829dc14f6028703b48052c020605cd854481064201d05c3854082a0c1cde0a730725834f41a760d35068d819ec0afa023d054280cbc0dca03e5035e80f2c1511043b871981df4129a06a3021d8244a0b7f0a8105398207c151a082b07258353c15160e33073a81df420a60a910098810fc0b0f003301eb80cbc07a2057d01b980dc41b960555853a812560abe0a82821fc2a2c1c660a81073a81df420a60a91054681edc056e07f90541824ec0d4a0a93037281b0c0d760a85079080e7407c60fa080c6c3ee41fe20f9080a2c01841a1e0a87067d83ee41a260a810688829cc217a0cff069e834e41a6a0d1b00a28184c0a9a06110304817dc14fa0a7b00c682a2c04e6029f086280c0c2096012d02378052c01ca0a750224829dc1c8a082b0120c15440af1018d86878344414e605f7053d8182414fa061102a68184c1a9e0cfb067f8293c0a120a8707dc828b41a260a81053f829c41a060d3d069d834e41a6a0d31068d833bc1cea024102f6804a402660131009682a4414ea0e4501b382a0c087e057906e7815440dbe06e3053b81dc404f606b100a582a241d1e08990752805e4083205cf02d080624031a01f90231803bc1cb605870045807a408920a1301e3c0f1c1ee60a8c821fc29f41a7a0d3b069c8346c1056081f02b482a340cf60a8501fc829dc1bc604f5035e82a2404ca041902248118c08e2017901e98053c082303a502d640fe61a7a0d3b069c80fce029603e981d18407a06cf0ddf01b0c211c0b39024186878344c15020e750688829cc0bee0a7b0304829f40c22054d0309833ec1f720d3d069d834e41a620d1b067b833d419de0d57015880abc056a0177054882a0c0312021901ef8118c02de022306e58373c0aa206df053b81dc404f6014b05448022c0126041906d981134089203e901f98367c1b1a0367031480d8204470a7307a8819ec0af20a8d0542837bc1c020e3f027a829dc07460fee80b7c2a44101a081704158207c0ad20a8d033d80f44150a0849079082a4c12620fd304888170c122d014586a78018419f60cff06878293c0a120a8707dc828b41a260a81053f8344414e610bd0681834f41a760d39069a8346c19de016f053e8392c00ca01cf00a282a2c04e60241086280c0c0636032901f2808c407ee03ed01fc82a440b9a05d302a28150414ea032f02ba8373c0aa20553053b829ec087e0e29020881a7c1caa015d070a819e411d20913070181eb404450411853b824cc12960410821fc29dc14fa067f07fa8104615260351054640cbe1c96082b040f8158c151a067b01e982a1407460f2101d2829dc1526023f86f18405a028b0a810543829f414e60e4b07dc80194039e0d4f0527814241c660e75085582a4407da023f00a08051402760a75034b8150412a2057302eb81734102e05bf0454408fe150e0a9101f683ee415020a7f05398353c0066023f024a808c40922027b01328172415120817040f81af4151a06e501b9815540d61016f86a78018419f60cff06878293c0a120a8707dc8344c15020d110539842f41a8e0d03069e834ec1a720d3506988346c19e60cef00b78161408220273014f817b400660103011f80f5c00420a7b011880cbc0aa6043f01f480fcc1f4a067b05468081c15090411867d8343c1f720d1305408344414e60cff06808346c19de0a8b073a8083c056202b5020882a44104a078d04a1817240da30e0103fc4161614fe0a730538804a402660131009682a4414ea0e45080e8150400ca055102a9815cc0bae05cd053b829ec102e05bf00818052c1d3a0179041b806240b42055b82c28024a041f0a8b073a829cc1a9e0d3d069d834e41a6a0d31068d817b40fea0033008180204041e0a7b02a9840741f4a0a75085382a3400e6037301bb82a44150607b902ad815d41bde0e01071f813d414ee008907f74156e15160a8303dc839d41a7a0d3b069a8346c047a06068208c343c1a260a810545839d419f60fb90688829cc1a020d3d06988346c19de0d57015880abc056a0a9102ad8181c0b9206df0700839341c7e06bb035e81fe410020a8d053b82a14151207f7016d80e8c15260fef02088054420750607854182a2c1cea0a73069e834ec1a6a0d1b04158207c151a060706f6837d409e60dcf02a88154c14ee0a7b00a58040c1faa062981cf80e8c0c4b03a7054982a140c4707dd038a413ce14e6081f0546820ac1506101d027a829d40da604f28303c207c151a082b0545839d41a7a0d3b069c834c41a3607f9040081fdc0c0d) (ReplayFast.packedGroup 3 0x3130a8300818052c02f2018900fc8022c03d2039f0425842241525072986878344c00c20a81073a8344414e6081f0546820ac19f6018d07dc8353c1a920d47067f834f41a760d39069a8346c19e60cef0312817b40fea0033033d8040c07ae0a850010829ec07a60f2100b380e8c152601630392c19cc14ed017b854081df41cea0a73040f820ac102e080d069e834ec1a720d3506988346c1aae07b7014f80a9405520625054182a440d4a089b037281cec1b9a04f306fa837dc02f6057d0549817140e430931038cc3f4c1225020f8540829cc1a7a0d3b069a8346c15160e7503be8083c087606df0812839341c7e0e45035d82a0c151a))
def a13 : List (Nat × Nat) := [(162,0xd405a825810007900e805c012005), (181,0x6a83041700b504c025810e08003c8120088041014009804801d00c0050012006), (183,0x5c01d20e106e03341920b905a82a4130096044021c10007c02800c0030006), (189,0xe907083541800b805a826012c08704001e40c205d024010405002400e8060012006), (196,0x1fa0f407083701980c005e02b815a09804001f00f207102e014008804101b80c005e026010006001c00c), (198,0x9804b8210030017), (263,0x6a83001700b504c025810e08003c8180090041014009804801d00c0050012006), (273,0x14e07e83a01b80d0064829814809804b022010e050014006001c006), (287,0x7f83b81820b0057829810e02e), (288,0x7402c015e0a9052022010e028), (407,0x5c01d20c906082a414a09804b022010e08002800c0030006), (432,0x7e83341780b0056829011802c), (435,0x3f419a0bc05802b414802c), (436,0x9683c010007103701b00a0030), (483,0x1fa0ee074034016009803781b40d2018), (493,0x3f41e80f0070034018c0c105e02c015c0a404e026011c08003e01a00c205c02800f806002c013008003000e), (500,0xf006002000e2068028013c08203e01c00c005e020), (505,0xf006002000e2068028013c08203801b80c005e020), (508,0x3c018008003881a009e04101c00dc05e009), (520,0xbe05802bc14c08e03881bc09e02e), (541,0x3a01c20d506482e01600a9044021c090028), (543,0x780354182098044021c10006803001740a0048018007403000e), (586,0xc905802b41400980470220098018), (633,0x7e83a41b80d006482e016a0a604c025811c08c044021c10005002600f00600280120060018006), (682,0xc9058028013008e0440130058018), (685,0x25c0eb05702b415603e01800bc04c00e), (706,0x3241800b805a826012808804382000f204101e80c0050026010007403000e), (707,0x1d20c906082e0130096044021c10007902e014008203c01800a004001d00c0050018006), (735,0x1d20d506082e0130096044021c1000600280120082030014008003a01800a0038018006), (737,0x3f41d20e006e03101820b805a829813009604382000f206102601200780280120060012006), (742,0x3e01e00e006b02600f206802c010407c03c01c00dc030009), (771,0x7802b010007103701b00a003c01800b404800c), (785,0x7f83b81c20d0067831811c04e), (786,0x3c01c20d006002a414e09804382000f206802080f0030009), (788,0xf005602000e2050027813407803001780b404800c), (872,0x4001c20dc06c0340162060), (876,0x17007e83d01e00d006303041780b0052027013008e04001f00d005001800bc058018), (904,0x3c01c00d5063030416a0b0057029013809804702000f806803081700a004401f00c0058026010006001c00c), (907,0x7802b010007d03881a00a003c01800b404800c), (908,0x2000ff07e83d01cc0e406e02f010e07c), (912,0x1fe0fd07a03981c80e106e02f010e07c), (914,0x1fe0bf05b826005c018), (916,0x74838418008003c817008203c00e805c012005)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa83015282a2c0c4a067b027a82a141bc6014581d1829da02670d0f068982a041a220a73040f8209410560817053c804a4021a0cfb07dc829c419fe0d01069e834ec1a720d3506988346c19de0e4b02c3816fc20d202a502a482a0c0afa0e6f03528373c0aa205530372829dc14f6078703b481df4029605cc8098c29cc104a082b053c804340186018b01ee8117c02ee017f01978113c1c96057d0072800860aa60a7a800fc33ec1a1e006107dc8344c15020a7f0688829cc217a0cff06808340c1a760d39069a834c41a36001f0010829f41c960609009882a341cee081f04ad83e9410f2057306e58373c1d4e06e30099809140d610133841d81c0415220e07026c838cc151501318856829f200430a8105398353c09d204ed02728132c09b60a8b054682a4c15220e7507268207c10f2087b041d820f4107e085d042d82a0c14ea0a770096801cc0102009f00198022c055e014b0543829ec0bee043a800fc33ec1a1e006100c683ee41a260a810688829cc19fe0d03069e834ec1a720d3506988346c19de0145000f8184c0a9a060902fb829f414f6002100a78355c02660131009682a4414ea0e4502bc80d9c1b9e05510541829dc0296017900fc807a41096059d0111c37e4216d014f853e82a040bda0177010c8053c151602a5015680aa415060a91073781a940446016786e781b8a029f0a81073a81df40f6e1025036f82a0c1b9e02b700a6c088c1521002182fb829ec0c120a7d03088184c1a7a0d3b069c834d41a620d1b04068205c1056081f02b7815a4151a067b054280fe414ee0de3027a81b0c0d7a0a89020c800840bda01330098804b415220a75044d8053402ce07b30545809a42069014d820c829dc150a0a7d01ef80f8c08e20179022480534029e02470549816b402df086901014059e15220a8d01e883c8410960a9307e98243a004305f7053d810640ad2067b05428207c151a082b0304829f40c22061306ab805dc043203df023180f440892044f01348091c09160a8b010481edc03be016f05414007e19f60d0f003080634028a0fb9068982a041a220a73085e833fc1a020d03069e834ec1a720d3506988346c19de0021053e8392c047a001f00bd815cc0aea054102a88154c14ee0a7b00b38050c048a0e030734839dc0cfe06a1054282a341526015d01d180b4c0826008b0173c12cc0949024582ba8373c216a05c880b3c29d414e60a81021d8353c006610c5004080a1c00e6102502e482a0c1cee037705464007e19de0d1b0698834d41a720d3b069e8344c1a1e0d110681833fc00c20cfb07dc80634028a0021011e829cc14fa0e4b0540842f41a02082b040f82a34060a0167000f8050c05c20dcb02b18373c0aa20553053b829ec05ce0e030734819fc0d420a85054980574074602448173c050c151a0a8106a780b9c028205c301e880f8407ca0303014381b940d4a01e905414170e14ea037101ba82a0c0b0b0ddf02ce40b9e14ee0a8d053e82a44113602e7053a81b6406ce071101f082a0c02ba01e901bc81a8409e70df502ce40b9e151a0a81017380f8407ca0303014381b940d4a0a8301ecc0ddc03d102e7854882a3407a204f301bb81f04150502e18539829f41c960d3d069d834e41a36067b02be82a14065e03e5018380f2c20c1001f80308343c1a260a810688829cc103e0a8d04158392c19f6018d07dc8353c1a960d47067f834f41a760d39069a8346c19e60cef001984314062a03d7013480c1c065e03d305448007c0afa02e702a8829dc073e03a3054980b840fce0a8480b3c2a0414e6081f0546829f41c960d4f0719839d40efa10ab00b382a42060b0a8105398207c10560a7d0725834f41a760d39069a8346c1aae1069015280ab405520a75054182a441cde06a5031f8226c215605c306e7815440dca0a77014381da4151204f301ec80f9400e60305030a80b3c1bea0559833f82a4a09e70a91054680f4c07a2039f01bd82a4c094309330486408f614e60a7d072582a041a9e0a8b0719839d40efa043b0855820ac103e0a910546810fc02cf016701eb80f8400660141053a840741b9603c90107c2a0c02d7037100f44059e15020a73040f82a3410560e4b019780f440afa037106e783c7415050021867d8343c00c2018d00a283ee41a220a73085e833fc1a020d030689834f41a760d39069a834c41a360cef00b58083c0042016700bd808f4025a0fdf053a408f6150205ed08628040c04d20a7b05448154c031306bd085c405ee15020a73015280ab405520a830548839bc204a06a503718373c0aea0e0103014059e15020a7306a7839d40efa043b036f840941c9a0e3f072281aec15060a8d053b829d4150a02a500968058e06ee03a3001980f5c07a9002186778344c1a1e0d110680833fc217a0061067d83ee4031a01450681805ac041e0a810539834f41a760d39069a834c41a36082b04128207c151a017b00c4800840266013100968161415220a75028883914203a054106e7815440aa60367053b829ec1506010300a5805e407f201f9019082a1403d2030307348212c050e06e5039a8019a00430cef06898343c1a220d010030833ec1f72018d00a28340c19fe10bd00b58083c02f601890540829cc103e0a8d04158353c1a920d47069e834ec1a720d35068d833cc0bda07f500198040c0102031501eb8008414f6030701e98059c0aa604a1080e82a4c214e06750044c022402c501898540829cc104a0d3d069d834e41a6a0d1b06ab841a4053e02a5015680aa415060a91073781a9403120dcf037280a1c0ed205590544406261522089b054082a0c0d4a0e6f053a829cc103e0a8d0412834f41a760d35068d819ec047a0a85037281cec1b9a06bd027982a241bee03cb02be80c640b8a007301bd8019a02f7006106878344c15020d1105398207c151a0cef0680833fc217a0cfb07dc80634028a0d0300b58083c1a7a0d3b069c834d41a620d1b00bd81ca40266013100968161415220a75028881ecc1c8a101d02a0815440aa60367053b8062414f5) (ReplayFast.packedGroup 2 0x133853c804340186018b022f805dc02fe044f02fd8039414f5013180308343c1a260a810688829cc103e0a8d04158007c14f2012900868353c19fe0cfb05278142c031a0fb906a3834041a7a0d3b069c834d41a360cef009880fdc07f603ef01fa80fac150e0a910099817b402ee07c500c580f7c08c600c901e9821dc0f0e073b036b81b4c0d4a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x62d00bb8062c07be00c901038038c0a8d01f9854882a1c14f20a81053f829c40bf606950347829ec036a043f03e280a941226090d054183ad40d4a0e9d00bcc3b140e79) (ReplayFast.packedGroup 0 0x71c0fdc07f603ef01fa80fac03f2))))
def a14 : List (Nat × Nat) := [(15,0x16a07900e805c012005), (16,0x1520a704c021c06c018), (68,0x13e05f01f80de03f01d00d805601e), (113,0x1f00f007303901720b4054826012c094044021c10007903a81c40d0050027812008203c01c00d4060024010007803a01800b805002400e006002400c005), (152,0xe905c02000f204100e805c012005), (153,0xf805c82d015209804001e40e806802080f0060024010006002e014), (162,0x15c09803881bc09e018), (166,0x14e07403701a00c90530290130096044021c0f8050014006001c006), (167,0x1d00d50600290130096044021c10005002400f0070030014008003a01800a0038018006), (177,0x78027010007102e014009e04d01e00c005e02d010007402800c), (179,0x7403401920c4053822010e048), (181,0x14c06601f40e205c028013408800c), (183,0x29c0ff077833815e05e028013c08c00e), (188,0x7d83d01e60dc06a8310128054), (189,0x1d00d505c026012c08804382000c205d028012006002800e806001c006), (196,0x1d00d706a832414c096044021c090006), (263,0x2980cc04c01f40e205c028011003000c), (273,0x3a01aa0c90630234110048), (290,0x3a01aa0d006482e01600a9044021c090028), (368,0x1d20e006482f01700a604c025810e08003c81840b80400140060012006), (371,0x9783f810007f03b01b80bc03e), (492,0x14c06601c40b8050026811005a00c), (592,0x7f83f41e80ec06e030417807c), (633,0x3b01780b0056829014202c), (684,0xc105e02e01600a004c01f8080018), (706,0x3b019a0bc05802b414802c)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2a987dc82a0414e60a71069e834ec1a6a0d31068d8355c053e1069015280ab405520a75054182a441cde1025035281e1c0ed2077d037182a240d8606bb06e781064150a057901e580b340a921005018c80c9c0656046f010483aac0e1600730835809740892073d051480f1a04cb0a79054082a2c1cea0e3303be8409420a60a83017682a4204870a79054380fdc04ca029f01398090a04cb0a79054380fdc15020a8b073a80f6c04ca024381188090c08d600c58062809ee01c2044c8132c2a0404f60265021fc113c0dbd03db8545839d414f203f706ab80ac401860a91022f841940ee21063018ec1064151102f580308343c1a220a730071829f4019605fb053d8186c003e0a79008a8392c1a9e0cff067d8293c0a16018d07dc828b41a260a81053f829c41a8e0d010681834f41a760d39069a834c41a360cef04068205c1056081f02b6815a4151a03db021f80bd4063a013d009a804ec14ea0a9101b382a0c08ae0993013482a240d7a04f506f58167410960fc2822bc39d41c66077d03d982534100a069b006c8244c1222088b019ac20dc1d39031d86778343c1a020cff00308344c15020cfb07dc80634003e0d4f05278142c14f200cb008a8344414e600e3053e8186c0bf60a7b04068205c10560569068d834d41a720d030725815b407b60d31069d834f4103e043f017a819ec150a0a8d06a3833cc0066105101d880f5c08ae00a301fa817e40b2e0269019a40bd61a36067b0542829e414fe0a7106ab80a7c054a02ad015482a0c15220e6f035280bd4091a088b044e83a7401860835018e81c0c07960deb082f412360e7a073b039381e1c091a0a88817ac0bd40efa073b044e8151e018604b3822f8111a087f0a79054082a2c087e0e75071981df420a60a91009d80fbc076103db853c82a1c07ee03db014f809cc091702310241c11ac088d03db853c82a1c07ee0fb90540829fc15160e7501ed80ec4027a0135009d829d41522036704a681ac420e200e10205809ec04ca06e50227c1af4151103b186a780ec207b70a8b053c80fdc1aae02b1006182a4408be1065013d8111a01970d0f06888018414e600e3053e8392c003e0a79067d806341f720d130540842f419fe0d010681834f41a760d39069a834c41a360cef0065815cc0aea0dcb06e7815440aa60a77053d803f407b6043b012282a2c1c060e690737839dc02f60a85054182a34074602ed054880f84027a015b033f8022c1526031b01f1c0b4c060d03e186a7800cc20a2009b01f340f6e1c960a790540829fc14e20a8701fb8061c05c20a8b013981bd2065f0329018140b861cea0e33037183ab40a9203c903584061e15020a71015780a7c15060a8b0737838cc0dc6055f03538152201970d1b06888343c00c20a73068982a0419f60fb90071829f41c96006506a7833fc149e001f0285829e4031a10bd06a3834041a7a0d3b069c834c419de0817041582094103e0a8d00c380f840196013d009a804ec14ea0a9107f682a2c05c20dcb02b18373c0aa20553053b829ec01fa099303c3809cc04d2015b0197837e41c0606d702ce81a5c074f0903048081cea065f0a89053d82a2c15220a81037280f6c1116072d00fcc1d740eb2041d03b28231202b70a7d00ae8056c0d3e00cf849982a4a01970cfb06898343c1a220d01067f80184003e00e3053e829cc15020817041582094103e018701f082a341c960a7900c683ee41a9e0d47069e834ec1a720d35068d833bc006601f9006780f5c08ae00cb01fa80fac0192032f01e9817e40afa0dcb06e78154414ee03a301d380e7c150a0a93073483cdc0e2a0a8903ee809a4151503e185468346c14e60a8107dc8392c00ca0a790538834f41a760d3506988355c087e1069015280ab405520a7502a482a0c1522057d073781a941b9e05530372829ec0f0e076903be803f415121085020c82a4c0892093307e98116c08be0073006180dec07bb03fb048b4061e00c20d0f068982a041a220a73040f82a34104a082b0071829f41c96001f053c833ec031a0fb906a3833fc1a020d3d069d834e41a6a0d1b067782a1c07ee018700fc804f402760a9107f682a2c05c2027302a98264c040f00fd053d407e61a9e01f900194061e150e0a7304128205c053e048300c3407e614e60e4b053c8033c07ae00c30197803f40042057c80c3c29f415160e330543829cc1c960fb90527828b414e20d4f015880ad41522094d07f681ff40d32106f031a838940a920e1502be81f440aa205530549829dc14f6010d80ad819e201c70d4f067f833ec1a1e006105278007c0a160a7900c683ee41a260a810688829cc1a020d3d069d834e41a6a0d31068d833bc021a012900718061c03f2020702f6805dc03160219019080f7c018603f701fd80fbc150e014f02b0842e40cf606bd054282a24060a02a501e582a0c074b077d081240c161a1e0cef068d8344c15020cfb07dc819ec150a0a87085c81b0c1b9a0a9103e2829c41a020d3d069882a2c0efa1025039d82a0c0d520549018282a3412d603a301d280e7414ee05b105498162c126210b28182c2a2c0efa0e75033d82a1405ae0949041e83e7c10f203a504424081e14e60a8100c3829e4021a0fb90538817ec0c360693034a81a3c14f601b5010382a1c047a1069015280ab405520a75054182a441cde06a503718373c0af2054908028091e1d56090c811ec2a2c1cea077d07c34081e14f20129008680fdc055e02b1014f8030c15060a9105458062c08be0e6f00bf8419401ca106280c3c29e40252010d06fb838141c9a0e4b072282a340bda0177053a8061c03160073006180dcc06ee03f7054882a0c0c2a0a8680fcc29e40252010d0540829cc0aea055102a9829dc14f6014b00da805fc031600c301fb804ce150e0131821d805ec151500e380308343c003e0a790094804341a9e0cff067d8293c0a16018d07dc8344c15020d1105398351c1a020d3d069d834e41a6a0d31068d833cc19de080d040b820ac104a081f0546804c40ad2067b05428038c0265) (ReplayFast.packedGroup 3 0x65c3ee41a260a810688829cc1a020d03069e834ec1a720d3506988346c19de00e3053e8392c0196011502fd8186c14f602f5012180994055202ad0195837e41cd20e6f073b82a1415060a8d017682a4403da013d009a829d4078e056102a8816740dee0a7680f6c353c006603b10862807cc062a03d7021e807b4060e01ff01e940cae1502032b0862804d402760a75054880f1c07b70dcf085b40f1e1c960a81085c819ec1b9a106d0542842c421760a8c8195c2a040f0e0269021f40ab614e60a7d0725829e41f720a4f051682a0414fe0a7106a7839d41c66077d081281b740dbe0a830354837340d820dcf01768381c0af20a91027c8164c08ad))
def a15 : List (Nat × Nat) := [(98,0x2f013407c02d010007903a016007003701a809002e014), (101,0x16809804b025010808003c80d403a01800b8050012005), (103,0x2020fd06082600fc018), (134,0xfe05f82e816c0ae04f01fc06e02f), (152,0x7403541920b805802a4130096044021c10005d028012006002800e806001c006), (153,0x7403241700b0054826012c08804382000ba054028012006002800e806001c006), (173,0x1fa0bc05c02c013004001f80dc05e018), (195,0x7403181820b4058029413008e04402100ba055024009003a018), (252,0x7c03c81cc0d806b834818c0b604b01e40ac037), (259,0x16c09803c80e406a018), (286,0x8003541920a004c01800ba018), (291,0x8003f41d80e506e02f014a07c), (306,0x7403541820b404c02200f206002400e004802000e806002800c), (317,0x2f00f804001e40e805801c00dc066017), (368,0xe807083501920c606103041680a9052828811c0880420120088024), (386,0x2e014e07a03a01680b0053029413009604a02000f806002e8150012005), (398,0x1ac09803c81dc06e018), (407,0xaa838010006102e01600a0020), (410,0x7e83c81da0e6072030815a0a2), (466,0x3a01c20d50668324110048), (467,0x8083f41da0d806a8310128054), (472,0x2d00e805c01e00e006a024010007402800c), (493,0x7403541a00c9053822010e048), (494,0x10007e83e81d80dc03e01e40ea035), (496,0x1680ae037017007803801b80d406002f013009004001d00b805001c00c), (497,0x16007002000fe06102e014009e020), (543,0x1d00d806803241300880438158090018), (551,0x1920c704c021c0ac018), (555,0xfd07303901c20d506483081820bc05802b414409c04902280f8040), (577,0xaa83e010007903a01a00b0038), (581,0x7c035010007903a01a00b805802a8110070014), (601,0x9a83e010007903a01a00b0038), (675,0x7c02d010007903a01a00b003c01c00d4048014)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f867f834041a060d1106878344c1a7a0d3b069c834d41a360cfb06a78018414e60a81000f82a3c004600b5053e8043c14f20129004d838041c0a0e4d072282a3414ea04f102778137c15160a9103c681fe40f7207bf0541800cc06ee008100394026e1a9e0a4f0285829e414fa0a81053982a3c104a0fb90516829fc14e2009b03138181414f6014d00a082a1c0f061025054180a94056e02bb054582a441cea095304478200c0dba06df03fc823940e7e06a903608373c1c560e830760815e41c2a0e9d02a4818e411e2014f841b82442029b012906a78075202830a810539820941f720a4f0516829fc14e20d4f015780ac4053e02b5054182a4415160e6f04a381e34100606dd036f81fe40d4e06c106e7837d41c56057902a48211c0e0a0e8501c283854027b063904884026e14fa0a79009482a0414e60a8f041283ee41a9e057502a88154c14ee0a7b00a5803e402fa018300c5800cc0186009b02448225c0f060a9104a38236a021f0a81053982a3c104a0fb90308804ec151a0e4d073b80914021d013b8547813c409de04df054582a440f1a0fe88087c2a1c14e606110540820941f720a7f06a7815cc02c6009b02a081e340f320777053a82a2c1512012d02db402d615020a730547820941f720e4b030d82554016a010f03c180914087608db073b82a2c111e0a8d0090c13741521010f853c829cc1f720a8104128392c0c36057502a9829ec0aa20a7706e78372c0ae609550527828b414fe0a7106a782a1c02c6009b017081e640eee0a8b05448121c00660171009e804d402760697034f829d415220df50701838a402ba0543037181ac4108e059f072b838540cf208e9007ec1eb4122100b585478255414e6061b054082094016a00e1844a8035e0f0608da805ac29cc1c960a810547820940c36057302a0829d40a8a0fb902ba8373c00ca09550527828b414fe0a7106a782a1c0a120163004d81e340f320777054582a24090e00330320805c4026a0141034b81a7c15220e030714822440dc608e302e981ac41caa0ec3070a803f41d39002386878344c00c20a810688829cc003e0a8f0412833ec031a0fb90538833fc1a020d3d069d834e41a6a0d31068d833bc00460a7d005a829e4025200e107028391401ae0a8703c181b740dbe06a906e781524029e010f02bb4035e14e60e3f053b8381414fa0a8104128035c0c4e056502b5817b402ee02b1015a80864029900e180308343c00460a7d067d80634003e00b5053c804a41a9e0cff05278142c1a260a810688829cc151e082507dc834041a060d3d069d834e41a6a0d31068d833bc01c20783081282a0c0242062702f6805dc029e02af015280adc043203df02b082a44111e03048090c29e415020a7302ba810ec0aa60a8b053d805ec024100e1853e829e402520a810539820941f720a8700a88189c0c0a05ed00bb829ec053e02b501588062c04be0a8b05488030c01920e7503c68250c045a022b007081b7c100606c3035d81af4150a0a8900a9c0b6c04b90151853c82a0414e6082507dc815d4013605530090829ea016b0d0f053e8344c15020d11053982a3c104a0cfb07dc833fc1a020d3d069d834e41a6a0d1b0308802d41c0a0e4d071f83914151a0a77053a804b401ae0a87044a81e0c11b608df081281b7c11920a83035d81af415260377054282a24073a0151016c804c6084601158039803ce096204a4806bc3814150200d7054580a7c218a02770131810fa01af0e05053e82a040f1a06df06e78035c0bda07f500798054c02a20a7b02f4822c4152500d7870283804053e02b5015881fe4019709430548402d61a1e0d1105398184414fa0d1305408209419f60fb9067f8340c1a7a0d3b069c834d41a620d1b0677815cc0aea054102a88154c14ea0a77053d804b4029607f500988026e15020a73041283ee414fe0a8700b180a7c2151002386878344c00c20a810688829cc003e0a8f0412833ec031a0fb9085e833fc1a020d03069e834ec1a720d3506988346c1c96061b02ba815440aa60a77053d8032c14f2011500908008c048a043b0701839a41cee0a85054680e8c0136008b006b8057401ba1051009e81a8201370a8b06a78026c063600330183804f405a605588011c29e414e60fb90540820941c96061b02ba8154c14f60551053b8373c1b960573053f829c4150e02e105458058c0f320777086280c0c016a0a89009e804ec063e0329001182a440462015b00c3c02bc01dd016382ba8373c0ae605c90370839bc02670ead0358402d6218a0303005a81baa024300f900da4045619f60d0f07dc834441a360a730725815d41b9e0dcb02b98344c15020d01069e834ec1a620cef00c3804ca01970fb90540829cc151e082507258186c0aea0dcf02b980194149e0a2d053f829c41a9e054502a0829d40196013500a082a441122094504718236c0f0605090320804b40d2e069f02e98380c1c520e55076181b8c1c2a0e9d0358803f60f5a083507ce4032e14e60e4b0540820940c36057302a0829d40aea0551053b8353c01960e750734839bc1cee0a8b054282a0c151a02a500b14032e14e60a8107258186c00ca0825012281724150e078d03cc8073c218a0a8a800fc33ec1a1e006100c683ee41a260a810688829cc14e210bd067f834041a760d39069a834c41a36001f0065803f414fa04e902768139409b60121054582a3415220e7507268207c10f2083d041c804540a920a8707a881df410fd00fd853c82a0414e60d4f06a38392c03e60a8d073b8207c12b60879043d803f40486011505438091404ca05fb026c8132414f60a910549820ec10b6085d0541829dc054a03e0808ac29e4048603f7008a80ec204870135009d829d4107a0a90808ac0abc05620a83041d82a4201fb0a73008a803f400420fa480f9c293c145a04e302738135c09ca04c7054582a4415260e7507198235c2196069b031a838540fc201ed86f0814fa01c70697034c818d41cb100cb86a7833fc19f60d0f00308293c003e050b053c806340195) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x263852d83ef40aa60b28812fc29940b950253853680cda04870a6f012940536029a02970197408e61d6208308116c39340a8a022b8408815ca043f0d3d069c80fb4053a10e502284086609420ad480f9c1d640eca075c80eac252c1076090d048881c0c1d52088904524073e109201b5842580202031705bb056a403e601f20303037a80c7c064201838077805f6015e017e80bdc0ff402c7029d037a40576053a032f00adc0fb402a3029d011840536043e0141814b808e202530d3b06988022c073e012381d182e52021f07ad04898048c12210103815081f24054e0b7a805ac244c122a07ad004dc213c0103008101bd80de415c90081857680e0c1701006183d78244a006701030011c10640891) (ReplayFast.packedGroup 2 0x15dc2aac022205eb01638232c0c7a05d1015bc00340a1102b585578294c146207f903fd8387405630e7b070a4097e155a025e8157c34f41a760d3107ff40ab61532100a8154c2ac405d102a5855480eca053f0a67055783f6a052f036b018c80f9400ee027786d980f5204cb0915048981c340135))))
def a16 : List (Nat × Nat) := [(15,0xe805c012005), (17,0x17807c02000f206802c015c070037), (25,0x17807c02000f206802c015c082037), (48,0x8003f41f40f406d82f00f805d), (64,0xf0076833015806d), (77,0x1e00ed07503901980ac), (90,0x4001fa0fa07a03c01d40e406d82f015807c), (101,0x2020f907082600f8018), (107,0x8003e41e80e806a8324170078), (112,0x8003e41d00d506482e016a078), (113,0x8003fc1fa0da06082e01600a004e0248114040), (121,0x9683f810007f03b01b80bc03e), (124,0x3801a80b604001d80c205c02c01540a004402080f806e0350180098040014), (126,0x8003f41f40ec06d833417807c), (129,0xfd06e83500c205d), (135,0x8003f41f40e6072036c19a0c205e02d414407c), (138,0x1fc0ac04001fc0ec06e036017807c03c01800b404800c), (144,0x1f809804081c40c2018), (145,0x1fc0ce03f01c40de02f), (148,0x12e07f033815c07101f00bc04c009), (152,0x3f81ee0ac04001fc0dc06c02f015c07c03c01800b404800c), (153,0x3501980c50610294108044), (157,0x1d00c905c02d413008103c01c4082018), (158,0x8003f41f40ec06e02ec15a07c), (160,0x15406a01840b605802a8148088014), (166,0x70035010006102d81600ae0550280110040014), (167,0x8003f41f40eb06e02f015a07c), (168,0x15406a01f40e806102c0154088014), (169,0x15606f83580ec05802b814809e046), (173,0x15406a01f40f206102c0154088014), (174,0x70035010007d03c81840b00550280110040014), (177,0x70035010007d03a01840b00550280110040014), (189,0x70035010007d03081600aa05002200d4040014), (190,0x28008003a810407c03801a80cc060020), (193,0x28013605b02000ec07502080f807003701a80c004c020), (195,0x26c0b603b01d407c03d01c00dc06a026), (197,0x10007a03c41b80bc05682a00f8028), (218,0xfd07803b419806d), (231,0x7e83c01da06d), (234,0x1fa0f807883701a80d006683041780b404601f00e804c), (246,0x37817c0a004f825810e01e), (249,0x3fc1b00d7069031812c056), (268,0xff07a03b01b80c105e02a00f8028), (271,0x3e01c008003e81e40ec06803081600aa009), (277,0x7883941700b00548290110028), (278,0x3c41ca0b805a82a4110028), (284,0x3e01e00e9072032018e068), (289,0xfe051021810807e), (297,0xfc051021810807c), (303,0x6b0218108056), (305,0x1800a90538210080036), (306,0x2000fd07d03d01e00ea07202f015807c), (315,0x17007802000e206c035814006002b), (331,0x5841e00ac04001c40d605001800b404800c), (335,0x700218108060), (338,0x67021810804e), (340,0x780218108070), (342,0x57021810802e), (343,0x1e00ae04001c40dc06801f00bc04c009), (344,0x37c1ba0ba04f027012408a), (346,0x10006c034017a0ba051828013c060), (347,0x6a027013009504902100aa019), (349,0x7c83641a80c105e82e016e0b2053029014609804b024810c08401c80d8052019)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdc507db8256c1c9e0a530719809b4156602bb82ff80de40d3204d10242409b61c660171001580bfc06020e79017c836fc1b8a0fb704ad8393c14a60a3102748138c09b204c9034d81a64156a048502ec81934023605fb02fe817fc1dde06450324818d415360a7106b4800d41a2a026d006680d340efa07b3040280a2e0fc2096c8066c29c41536000901fb8033204db0d69074983a44154a035904168012410f2008300e1807d41e72083b0039806dc1e6601dd0553405c600560dbf06e283edc12b60e4f054a817ec1da60699027482aca00570dbf06e283edc12b60e4f071d838dc155e0e33073c800ac152a0f8302fd83b9402e20ed3053880aec1566028b02f8817bc0a460ee103cf838840227074303fe400ae155e0e790719836fc1b8a0fb704ad8393c14a60113001581fe406f60ab300b8817ec0bfa05f502f9829c415360d15013681214097e04cb055a81a6c1dde105306b480ba204db0dbf06e283edc1c9e095b0557839e40056017102fe829c40be605f502fd80dec15660e3303fc81fec1cf60113071d838e41c6e0a53051883e341e8e07e107828359c155a05e701368246c123e039d03de838540c6a0f7e81cec2a6c14e20aaf073c8256c1c6607f9072783a5c1d220dc506df82ad409b60407026b81a6c10fa02b5009f83ce40c6600cd042680024070707b101a6405c606f60ab30557838cc1b7e0dc507db8294c02e20ab5026d812fc0d320663024240dee155e0e3306df837141f6e0a5302ff805c4156a03790242813140d2e06990728819840569037986df837141f6e05ff071d838dc1162066302f7405c6155e0e3303fc81fec1cf60dbf06e283edc14a60a3103de805c4066f065903308385202e30aaf071981fec1b7e0dc507db838ec1c6e06a302f8818d41c4202b48015c393c12b60aaf073c8044c1c660dbf06e283edc1c760e370529800ac0bfe078d03c881e4c0efe0773055680524119608cf0458822dc090a01710351817c40d320ee102628133c1c420ab5016ec21e40463090903fe405c61b7e0a5306e281214154a0d190555829c4155e0e7907198256c1c9e0e97074983a4414620665032f819640cc202ad06b3805c40d2e0337055a8130409020879043d83ce41e92086b016e81ff41c3a02b3070a81e94154e084d00c7818ec0c8e0a9b000480ff40462049b024940b761b7e0a5306e281214146207cf016e8385409460643031e8192c096a0a97054d80dde0012003501b5c0ff40185033786df83714055a0a53024282a94155e0e7907198256c1c9e0e970749828c40c920e1503d381ff40f9e07d3078c80a941a5a03b500d0821ac0406087b010d80cae079e01b880b8c29c412b60e4f071d838d41b8a0dbf00b8805d40d0a04c5026782ad410f20eef079c820ec107a0aa7069180c84065305d5016340c8600120035018dc009c049f007f0039405261b7e0dc507db838ec1c6e05eb02f78387c1dc1002b87278256c155e0e790089838cc1b7e0dc507db8294c1566014902fd817f40bea05f3053882a6c05160d15001581a6c09ca04cb026d805c402ea0485055a83bbc006a024f055580c16001202f581fb80932049f0ab30557839e41b7e0dc507db83a4c1d220e3b071b81df40e860aa503fe80d641e0a082d02f38247c1ee5024d816d8009a00570ab306df837141f6e014902fe829c4051605f5054d817ec130a05f307278256c155e0e790089838cc13360a53051881a3c135602f5018282ad4097e0407026b804fc090a09eb07c68359c063607fd03a183874155600090066818cc1c2a0e8104948177c117208bd04ba8273400560aac8066c29c41a2a0a9b054b800d4018600cd00688034c004e0049069b83bcc046f0f390039400ae13e60ab5055580acc13a60e1d077d825cc15360a7100048272413b2013f04d1827bc1b7e0a5306e28121413fe09fd04e7834541352099904bc82acc13ea099f0557839e413b60a05071d826541c720989071b826041c6a097d0518838540ca607a5073f83a041cfa09bd055383dd4137209f90493827141362085b042e82164132209e704e080a941a5a0d7500158112c06b2035d0779826d413c20f3904f18166c131609688015c115408d2046b0015808dc049a024f010140c6e1f1a0d670538834541566028b073c836fc1b8a0fb70727838ec1c6e0a53051881d840fa20f0505568179c0836091f043d80d74089604590024800d4152e0319831980c560c860e148182c0bd41b7e0dc507db805240bfa0a7102f9817d40bf60ab307278256c155e0e790089838cc1d360e93071d838dc14a60a310324818d4060a0e1503fe8235c0ec2048507708109c060d02f586df837141f6e014902fe829c40be605f502fd82acc1c9e095b0557839e402260e33074d83a4c1c760e37052980bd4090a0427025f82ad4060a07fd071081d84060f08c702f340c161c9e0eef06b48345415360e7903a180ba61556000901fb80ba205eb0e130708838341a2a0a9b0557839e41c660e4f07c681f841ace07fd03a182aac001203f7017482ad4027e02b3032981f2c10820ddf077983da405db0035013740ba615360e4f077781934121202e1801a83bcc04df00c300688012202930ab307278256c155e0e790089838cc1b7e0dc507db838ec1c6e0a53051880aec0d4605f102f781a640292052302658136c02ea0aad024282ad404de08d70777818fc0c920635054d83854006a0e2102898146c0ffa0a7103a18345415560029000480fdc05b700cd006140aee15660aaf073c838cc1b7e0dc507db8256c1c9e0e9b074b83a4c1c760e370529828c40cbe0663032c81984055a048502658131c084e04bf034b82ad40c8a0649070a81e9c0ffa076103e783b8c118e02a502f5834b4076a0525027d821ac1c0e087d0692805ce107604f88089c2abc1c660dbf06e283edc14a60173030081a5c0d320e51033181984090a02b5015d82acc022604bf016380b660c7e0ab4815dc36fc1b8a0fb70300838ec1c6e0e35052981e440efe0773053883b840575) (ReplayFast.packedGroup 3 0x1e1843e8012410ba0859002a8015c042202a50013800a41a5a020501018001c000a0d4106c18342c03c202bd867c80b0c057903a386e2836fc1af20d7d055480b44073f085901cec20ec10f9037b86a8829c41ac20dbf06e283edc1c760e37002b80c5c0052030b07bd8179c11720aad016681fc40a7e0de7055440be614e20d61068a835a41b7e0a5306e2812141f6e0a31070a823a405f209290493822e410b20aad015280b341a5a030b018880c5c1a8200490180c348c1de602ff841d80b4205f30a7106b0834541b7e0dc507db838ec1c6e07e503f180c2c1dc2031702f380124123e02e981ae83c0a05770dbf06e283edc14a602ba8136c00ac1b7e))
def a17 : List (Nat × Nat) := [(21,0x1e20c105182040c0036), (102,0x8003c41a00b405802b01500a304c01e40b005501e00e0060029), (137,0x8003841bc0d906a8340140060), (164,0x1ec0d605c028c130036), (184,0x78830417c0a3050020406c028), (185,0xfd07883b415809c046822810800c), (240,0x8003fc1e20ec06e03401600a804c021810807c03801a00bc05d02c01500a004201c00d406002f014809004402000c8048014008), (280,0x10007e83b41c20de06802f4140060), (283,0x2580f107682b014603c01800b404800c), (294,0x5a02600e805801e00e006a0240100064028008), (295,0x8c82b00d803c01800b404800c), (310,0x3c41c20c105f028c102036), (311,0x5a02a00e806801e00e006a0300148090028008), (325,0x3fc1c20df05d027012408a), (349,0x2000f906082f81600a305002040c2036), (350,0xdc03e01740b4054026010804401c009002800c004), (364,0xc105e82d414607c), (365,0x8c82d00e803c01c00d4048014), (366,0x8003f41e20e807083781a00bd05802800e0060), (368,0x10007883b01a00b405802a00f207401e00e006a03001680a4028008), (372,0x10007883b81600a303c81c00d2029), (374,0x5a02a00e806801e00e006a03001680a4028008), (378,0xb404c01e40b005501e00e006a0240100064028008), (380,0x2000fd07883801a00be05d02c01500a304f027013007e03c81c00c205c02c014007003601780b4052024), (383,0x1fa0f1076821810804c), (384,0x8003f41e20d0058021810807903480b405200d), (386,0x5a02600f205802a80f00700350120080032008), (387,0x7f03e01e40e606b02f816e0b205302580ec036), (394,0x6d030417a0ba056827812408a), (396,0x3681820bd056827812408a), (397,0x158098036016007803801800b404802000c8050018008), (400,0x2b013006c02c015407803801a80c005a0290100064018008), (404,0x7a02f01700b20520218108034), (405,0x2900f106402040e2058028012408c008), (411,0x3681820bf05b827012408a), (437,0x13405a01f40aa03c01c00d4048014), (443,0x2680b403e815407803801a80b4052019), (444,0xff07c8304146036), (445,0x4a41fe0e005f028c14009f04c01840b805802800e006c008), (449,0x1c20dd0668218108054), (462,0x8003f41e20ee0680334160070), (463,0x10007f83f41e20d00678334160070), (465,0x2000ff07e83c41a00b005181c00c2051)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x95b07278294c1b8a0dbf07db800ac019a05f303328197c0cc60659033081214099a04c901718134409860ab3055a83b4c1dde000b071783b440d2e0aad0326819140c7e0649054d800d4002e0197055283464155a0ab3055a83b4c006a001700cb82a9404ce0d7f0529828c41c2a0f3f06df83714055a0d67024283a5c1d26003f00ca80b4410760879043e820741e92008504354065615660ab500cb82a9404ce0d7f0691801cc038a01f700ca4065e0f2e0af10482808ca032b0ab3076982ad4154a0197041d82424120a019507808236c0f120aab00c78069e053601e880cac2a9415660dc506df806e4036e01a100d58063c032a0aa901a681e2411b60741043783a0c1d12071a80cbc2a94156a0dc506df821e4103a0196801fc2acc156a0ed30556800d4002e0a530518838541e7e0dbf06e280ab41ace0485074b83a4c107e0af1043c821f4154a081d07a4835fc04ce086b0042800fc038a019780db8063c032a034d03c481eac111e09170088c3a2c0e810085855282acc1d220aa306e2836fc05a207ad037481c2c0e0a0df30026806dc0d6601c303c48223c009208e10088817840a6d004d83578065c1555003f855682a9404ce0d7f0529828c41c2a0d6706e2836fc1a46037f01b6801ec00b20cab001f834cc010a004d00e180c5c0425003f874b833941e1a0e91066c82ab4154a026706bf8354c1ace0aa10551832d414a20a53063a828bc14620c670749837141b7e003f00d48069c18be0cdf06318338c18d60cdd06388335c18f20cd3063f8333c19960cc70661832fc19720cb30657832a4194a0ca1064e83264192a009106a0806fc0622021380db8063c03c6034d018581e240f5601df83e78201201230d5d06ad8011e19060c8b064783222007f0aad05528099c1afe0d6706df8294c1b8a0485055082944145e0cfd00dc806fc03860261025c83504009a0d5d06ad800fc1a9a033106c68107c0946001b86de80972002f0dbf06e280ab41ace0a53024283a5c1d260d45073b839cc1cda0aa5055380a941a3202670691834b4076a01a104358080c0426021b0039806e4107e0f0104404002e1b7e0dc507db8197c055a05f3055983b4c1ace0e4f055a83bbc14a606630242819840cb206650518829c41ac20d1501ef81a5c0c9a0645031f8192415360e15001a8354c008e000b06a2839dc1cf20e73073682a94154e02a501408348c1a5a03b506a0801f4041a031100398081403be030a8005c354c15660ed3001a829c402220d1506b08359c156a0dbf06e283edc15420a510517833f4051203d7045982ab404d6002900138006c002e000b00038001400120cf901a6800c40f56088f06a680164012208cf040e81cfc00920e8b00418245c1e7200788048c2acc111e0ed30538834541ac20a3106e2836fc10f208db079c820ec0f0600790553813dc00fa0d7d06918350409f20f6a8023c2acc1da60a9b001a829c402220d1506b0836fc1b8a02ad06b382ad414a60485055082944145e0e37071a833f41036057f06ff8374c10f2087b055283ce41076090507a4835fc05020aa704718348c116e00730190801f400fe009f00698071409620d4100138128c1a4e0d2900038001419f2003102048353400b20d73023a80244018e0047020280ff61b3601b681efc393c156a0eef0559836fc1b8a0fb7032f80ab40cc2065902f9838dc1c6a0a530518837d41bf60e03071681a0c1c2a01e101f080f7c07cb081b02bf40f861c760e3506e2836fc1dba02c681efc2acc1da60a71068a83584156a0dbf06e283edc1d220aa3008880a2411660aad013580f5c004e000b000480d340f56088f04868244c10760e8b055381cfc0e7a0783035a80654154903d7801a804441a2a0d6106b38015c00920f01043c83ce410760aa706be80f5a05130ab30769800d414e20111068a835841ace0dbf06e283edc1c760e3702f5805241ef60289002b801241e0208dd043c81ddc1e72083b055282a9c1afe03d7869180be205130ab30769829c41a2a0d61001483bac05120aa501bdc206411b902f986b3809b6005e0057003f8350402370051008cc021400ed00cd86df837141f6e011b0717838a402e200cd02ff82aca019b0dbf06e283edc02360e2f0714805c40bf60a950346817d41c9e0ded077a838b41c060dfb06fa8350c04da002b04ad8294c09b204c9055a812141dde037900f082a6c006a0a71008c834541aca04e3026c82ad41b7e0a5306e281324090a03a3014883edc1c760e3700668179c1ef6002900178015c0092035d0779821ec10760859055383d7c054900cd854d800d414e20119068a835941b7e0a5306e281324090a04d9055a80a4409c60fb7045e8033406f602f907b980d7400920057022c8009c017a044a817cc2ad410760aa70691829c402320d1506b2836fc14a60dc5024280e8c1c760e3905188216410de091f048c80a941efa0f7f06968385405f20d4106a980184053607af002a80d340f420049039581cb406b206dd055240dee1de6087d00248246408b20915015dc0fec089501e1871c838d4107a05a48066c2a6c006a0a71008c834541aca04e3026c82ad41b7e0a5306e281324090a03a30148838ec1c7200cd01d9821f403c2091907bf80be202e30dbf06e283edc1c760e3702f8817bc0a460ee0808dc09b400560dbf06e283edc12b60e4f0529805c405760ab30274813640992069b034c82ad4090a05d903268046c0bf605fd0777819140c92063507c682a6c14e20d69001a834541ac2037b06a2839dc1ce60e6d055282a9c054a0359069180f561a5a03cf802480f1e00aa0d4081bdc29c41ac20d15054d800d41ad20dbf05298371409920485026c82ad4052204e3006680e8c07660ef300248078406f602f880f0c138c09b20ab506df8294c1b8a04c9024280e8c14e20d61014880bac03c103b386b483ce410760aa70691801cc00fa008306a0801241a5a035d01d8c2aa405870859043d407861b8a0dbf01a682ad40f8a0a71068a82a8414a20a2f067e83bcc03c1) (ReplayFast.packedGroup 3 0x1998553807140866042d020c8105c081e004f012f8020c013a01f5010880c5c06860779003b8022c00b6085d06c680efc0682019b00cc81b94069a06b9035f83cac066201ff017583cca06630d3d069c834c4051302090135c07640615025d8779821f4009e021b842e8084e013a008a80e2c3e0c007a00350559806a404260ef3079c807120427004f007a81164015f00ef00578112a038b003d001a82a8419fa035d01a780d4c10f6085d00458027c01ee00770077806ae00b600a306c6406a61f0600cd042e8022c013a009f0027801cc032b083f0779403361f060f73043e820841e72004f0042c020c00e5003f841d803f200570d1b068c8345c152a0ef1030c829c20017))
def a18 : List (Nat × Nat) := [(5,0xf1060828c102036), (11,0x2000fe07e83e41e20d105802b81580a303801840bc05701e00b4052024), (13,0x15606b01ec0ec07302f01600ae046), (21,0xc1058028c092009), (31,0x8003f41f40f106d833417807c), (35,0xb7c59304f027003c01c), (38,0xcd062828c092045), (66,0x9482b00d803c01800b404800c), (72,0xb7c59304f02700c2021), (87,0x2f013607c02d80f2076034016007c03d01c00dc06a026), (102,0x2000fd07883b81a00c905802b01500a303800f0070030016809804800c), (136,0x7d83d01b80db06c0354188054), (140,0x2580ac03600c005e02d013809001e00c), (141,0x25812805602a00d803801800bc05a029012003c018008), (184,0x17c0b80518278130036), (202,0x10007e83c41a00b003c81b40d2029), (203,0x3f41f20f1068032417a0b805802640f0070), (204,0xb705882000ff07e83e01e20e406803301920ba05b02c015c0ac054028c14009e04c822010c08404081f80f207003601840b0050024010807c03801b80d406002f01680a404c0240110038018009), (211,0x14c06601b00c2055028013408800c), (212,0x4001fe0fd07883401920b005702b01500a303c81c007c03c01c00c005e02d013009001c00c), (213,0x5880cc06402100dc06a03301780b4056022), (239,0x8003841b80db06c034019e0a0), (240,0x3f41e20bc05802b414608c), (265,0x9482b80dc03e01800bc04c00e), (269,0x2520ff07883bc15c03e01800bc04c00e), (302,0x2000ff07883b01a00b005702a00f207001f00e006002f014809804800e), (309,0x2c00e003081780b0050026812c08a020), (310,0x2320ac05401b00a003801800bc05a0290120080018008), (324,0x2c014e07003380c205e02c014009e04d023011404000e), (349,0x17807c03d40f20760340160070035), (353,0x8003fc1e20e8068033c160070), (380,0x11905602a00d805001c00bc05a0290120080018008), (408,0xb005381c00ce03081780b004f026811808a009), (445,0x8003e41ec0f106c0324170078), (472,0x10007f83c41d00d0058028c0e004e), (473,0x10007f83f41e20ed06802c01580a805181e40e005001e00e005e02d0148090040008), (483,0x4a40a00300100038018008), (487,0x2a00d005001c00c00520240100038018008), (490,0x5401a00a004f01c00c005e0290120080018008), (496,0x1fa0f905e02e0146034), (498,0x7c83c41700b00548298148088), (510,0x14806401d40d006502c0140092008)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10b055a80f0c1dde0609030c8348c15360a7106b083504005e007d004b806fc0622045300148009c0032001500038001419f20031019680f5c0af2082300dc806dc032201e300748112c017a00c1003d8191403c101e38559834b41c720e37020281a6c0b6a064d0322801ec0182044b007283bdc00b60092803dc348c155e0a510517801ec00e6005900f1835340596030a8202c34b4155e0a510517819bc0cd2009300458016404020d4d01fac0a64061503df800b83e341cee0aa506ff837e4013e000b0727838dc1c6a0873043883da405d60ab3008580f0c0c120579054d80f5e06b20f1481e1c2a5406ff003d01a3c0d64009502eb83108186c0c1a0ee9054d80a9e007a0107801a80142002f0e730553839e4155e0e770552837c41a8a009f00058256c1c9e0a530518837141b7e0485026480b8c09860ab3055a83bbc002e061d03108186c0c1a0a71054a82a6c05020d69001a8071c069a088f008380144007a0a99078883bd40cb60667043881a04121a026183d58096e0f860e148083c39e4155e0dbf052983714090a04c3055a813241566009f06a2839cc154e02e3000b8183415360621030e829c41cee0aa501408071c069a088f072783bbc0c360a9506b4835841a460e6d0152837c412b60055018b8350406160d2d079680a9c1dea0871034082432002f0e4f073c82abc1b7e0a5306e28121409860ab5077781324156604d10171839cc154e0e7705528380c1bfe0d45004f8002c12b60ef1034c81a5c0c7e064d032282a6c01f60035000b829c4050201c701a68223c04b6081b00834096e156608e302f18076c0ec608da80edc36fc14a60dc5024283a6c1d260aad021082302038f0d61014d800240363030b0012c0c4c004d00178727839e4155e0dbf052983714090a04c3055a83bbc1bfe0ef107018256c09a20697031f82a6c006a000b007d819240c8a064d034c8057c09920ab30171813341cda02a5073982a9c1cee0aa506a28027c1e7e010700d881e740f12077b055583bec155a018f014d810840342001700dd8197c038e0261019183e2404b6030b0012814f203630a9b055982abc11b6088f044982aac1df6027100c780a6c0a6a0d61000481bac061501a986a981e82020f0d69073982a9c1a460e79055781324156602e306df837141cda02a5073b82a941be20d45040e821cc00920f11079680154010601c3010880ed41a820073010280bf403b601b6804fc393c00560aa5073b8393c00560aa507ab829c41c5e095b0529837141b7e009f008382abc035201b10242406a6013e0e4f001582a941eae0a7107178346c0016095b0529837141b7e02eb034c8198c0cda01a9055981e5c0a6e034301a2c3f5c0a3d01a98727800ac154a0f570538838bc013e095b017581a640cd2066f034b8002c1f060f8d001e8041c155e0d1b07ac834ec1a6a0d3107738138c09b201a9055a40d0e1566081901a0c22bc11b902eb808382abc013e0e4f001582a941eae0a7107178256c09d204ef027082acc156a081903cb8065c11ba087b00ffc24840d450107804f8393c00560aa507ab829c41c5e0d1b00058256c14a60a3106e2836fc0f1e0faf029a83f5c020e048500ff81fe40ff60f47070c839ec1c4207dd0865838540a3e00d3034c81a8c140e06e5031881cd40a0d01ff804f8002c12b60dbf0727800ac154a0f5705388346c1f5e0fd7052983714020e048500ff83b9c1f060f8d001e83d641c5e0d3b069a834c409d204e3026c81a640d2e0ab50337819a40353064d0322818fc1dde01a9012ec00d4153501ff868d8393c00560aa507ab829c41f5e078f07178294c1b8a0ab3040c81b7c11ba075304588034c0a3e085903ee8387c10f607fb051181a62020f009f0727800ac154a0f570538838bc12b6010700d8c1324099a04d1026182acc0d2e0197055a4041e1b7e0e4f001582a941eae0a7100058346c013e0faf07eb838bc0f1e053504ad8294c14620dc503fc81fec1c320e7b071083854020e0ab3040c83d3411ba05e5028f4041e097e04cb055a818d40d2d009f8727800ac154a0f570538838bc1a36000b04ad8294c1b8a0dbf02fe818740c160ab3004f82abc0f1e07f903fd8041c090a04bf055a8414c0f7207bd077d83dd4209e06e507eb838840e9a051e8083c256c013e0aaf0727800ac154a0f570538838bc0f1e07fb03fc8182c1536061d055983e0c1a3607dd07a38034c0dca01b1001a8041c09ae0ab50829807160f720f7480d8c2abc12b607fb03f081fe41cf60e4f0529828c4152e0eef055a8136c0356069b07b08386c219501ab831980ad2020f0e4f001582a941eae0a71004f82abc0f1e0d1b04ad838bc0ff607dd07a38034c0dbe082103728002c1f060f8d001e81f840ff20e7b030e82acc020e0619069e834ec1a6a0d310529828c41b8a0dbf0027807d40356087d042d8248c09f6025d070383bb40dfe0e1b034d806be1c2a01ad8319813e203570f39037e82a9c1eea07b700ccc1aac03d100d38556836fc1b8a02a5074982a8c019b01af03664027e1c9e002b055283d5c14e2060b054d8187415660f8300058041c0c320cfd0528828bc1a1a0aa10688833e4065a0e2f069d834d41a620d1b04ad8294c1b8a0dbf02748138c052204d9026482ad4090a0eef07c6800d4007a0199034d819340c8a064900668216c10ba085900d4806b4069e0353021c83bcc1e720073004f8034c011e01ab0063406b61b7e0dc50152800f4153600350559829c4154a0aa10749828c419fa004f004180344068e0459003d8016c0336042d01fb80fd407d6034d06c681e14068a01ad00d88097c0dca06a5027c8381c09f60e23028a81d740e5e053a80cdc112c01bf00df00634066600160e4f001582a941f060dbf0529837141eae0a71030e82acc0992048507c6800f40c160a9b026c82ad41dde003501488138c020e061902fe833f414a20a2f068682a841a220cf901e180cb41c5e0d3d069d834d41a620d1b04ad83a440cde066903368197404ba0f39041d820f40331) (ReplayFast.packedGroup 2 0xab50340818cc098602c1016580c2c038e031301a6800a4003a0f7b012f822bc0ed6092507b780b560fd20e148165c37141b7e02d501668249403c708af012f401ee07be0dbf06e2839b4054a001707c6834b41ce60aa7073c82abc1cee0aa50701837fc1bf20df106a28027c0016095b072782a8414a20a2f071b838d419fa0ab3013f813a409b2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xe730553839e4155e0e770552837e41a8a009f00058256c1c9e0a53051880f7c00f6061d03108186c0c1a0a71054a82a6c1ac20281001e80144006a0a97077783d840c86) (ReplayFast.packedGroup 0 0x2cb816082acc0596030a803dc005c1f1a0dbf06e2839b4054a))))
def a19 : List (Nat × Nat) := [(11,0x1fc0f10688304146081), (18,0xb082600b00380100064028008), (61,0x9403c41a20c105c828c102030), (79,0xf1060828c102009), (102,0x73035819c0c706102180ae04f), (105,0x6b033818e0a3), (111,0x2680b403b81d007e03c01c00dc06a024), (131,0x12805400e006a03001680a404c008), (204,0x2980d5066032418a06c02e014009a00c), (205,0x2f013407c02d00f2074034016007e03c01c00dc06a024), (212,0x1f40de06e036c1a40ca), (213,0x2000d8068030417a0ad051828013c060), (214,0xcc06082f417609c046822810800c), (215,0x3681980c105e8278138092046822810800c), (216,0x7002600c205e02e01600a00380100064028008), (226,0x1fa0e106e835018a0a3), (227,0x7002600c205e02c01540a004d01c00d4032008), (237,0x1fc0f706b02d8146037), (241,0x1fe0f907b8218108056), (255,0x10007f83dc1de0c105e02e01600a0), (301,0x7e83741b40d505d027812408a), (302,0xb405180b4052025), (304,0x3f41ba0d505d027812408a), (339,0x2500a801c00dc06a03001780b4052008), (357,0xb004001fe0ee07002f814608103f01f40f006102c014009e020), (362,0x7f837c1b40d705d027012408a), (373,0x9403e41d00c105c82c014603701800bc05a008), (416,0x8003fc1f20e806c035c170078), (417,0x10007f83c41b00d706482e0146078), (418,0xd605b02781320970490218108037), (419,0x12805401e409203801800a404c008), (447,0x2500a803c812407003701800bc052008), (481,0x2500a805181e409203801b80c005e008), (491,0x4a00f204901c00dc06a03001780b4052008), (506,0x16007001840bc05b02c014009a020)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcfd0692834841ec2068d03198381c09f60e1303f4824a411f6047306da8057a01ff0dbf06e28097c002e009f00058256c1c9e0a510517838e419fa076f009c803fc1f1a007b014880bbc05f602f3017e8102415660aa5045783e0c103208e5001e8359c0dba06df08128223c0d5606bf035c82a9c156a02a5026e834b410f2087b079c8216c10ba0203010680844042a021d06a080bac0116008f00f78348402b2015700e48072c02bf0d4d009ac01ac00bd00ff8005803fc0ede0017004f8256c1c9e0a530518837141b7e0485009a82abc1c6607f903fd8414c0f4607b503d881f540fb20ab5070a82a9c054a04bf026282acc0c360a9500f4820740502069b00af8196c055a003d06b380ed41a5a0213077f40a06152a0aaf0719804fc03560a970105c00d41ad20d2301c0807de010a004880f4c36fc14a60dc5024282ad4098204c50557838cc002e095b072783a5c1d260e91043c821ec1e720f490426821ac03560f62809ac1dbc002e009f00058256c1c9e0a510517838e41b8a0dbf067e80a4405de02fb017980bf4081204cd026182acc154a0ab5040c83e0c1dde0af1036e81b7c10f61025001a835a41e72083d035581afc0d720f49055380a941a4601e900f8807d403ee021d06a080bac00e600770105834ac026a012700e48072c02ab0d4d00358017202730dbf06e28097c0ede001704ad8393c14a60ef100aa82a9402720d6706b483e341dde0485055a8130c0501015583b78005c12b60a5306e2836fc02aa0485003d80a440685015583b78005c12b60e4f014080a4409860ab300aa82ad205030a53051880a6a02730dbf06e28097c0ede001704ad8393c14a60a31009c812140502029b8557838cc0ff207fb082981e8c0f6a07d9055a83854098a0283834c839440d2d028186df8294c1b8a048500058393c1e260ef103b78005c013e095b051880a4405de028102668134409860ab3053882ad41c5e0f3f029b814d41eda0eef044783fd40d320fd7028a813fc006a08e1046d818d402be0679045a81d3c0e96081d070a801240f5600f50257803ac007a0f4f06a982ad41b7e0a5306e281214054a0283043e820ec11fe0f7d03d040a0e076e086f0251809c611e60916809cc002c1c9e0f130778836fc1b8a025f03b78005c013e095b0529828c41f1a003d003d80a4405f602f3017e80a0415660a710457838bc089a0f3f029a82384009604ff03988223c112e0055024b82ad409c204c3026e819fc0d32013f086581f8c0ebe026701a182164027202a48133c2ad410fa092b079c8082611ee0492809cc34b41e760d410389803261a4a0e06803dc2abc1c660f46800bc027c0016095b0727837141b7e0d4506fc837fc1cee0e790739839b4154a0aaf055380a94002e0f8d06968103c00f60291014180bf40502026701388102415660a71012f80d341de208af022683d0c1e7e003d046e83c4c00960875002a83d741ed1007b87278005c1f1a040f06f8836fc1b8a0e6d0152834b41796009f06ff82f0417860e77055283cec1ce60aa7073c82abc1c060df906a28002c12b60e37003d83bc4007a0beb01938348c178a0bc905e882f5417b20bdd05f18082404be029b006480b1c07520aab00c7804e406b2035f022682acc14e208af06b08238c1a82089100f883ddc156903a986df83714058e025f0529828c4087a0ab50270813640cfe06990559818f4219608af03b5807ee0fc601bf838e81d7a03270e0306ff829c402eb076d07c7404e6154e0d230552806dc037e01fb06a0807a402ea0381016c819fa01930d230778800f41a5a0aa5055082944145e0dc506df833f41e260035017b80154013a00d100e18350402ea0d61033f81a6414e201390337819a4011603a901d781134037201b700d28063c0326019101a6833e40eda032d029a83e3c1b1a0503005180322089b035901af82acc087f077b01a040bde1de200350789800f41c6e0e35021f40a6e1a460ef1001e838dc1c6a0dc506df80bdc053602a306a080d34156a0055021e83c4c006a043f81668014406be057e821ec38ec1c6a0dc506df80b1c0c7e089b02ea40b361e260f148104c2a9c1a460dbf06e280a94155e0aa500d080b34087a02f706a0806fc041a01bb80dd8076603b20208821ec2a941b7e0dc5015283cec03420c27055780b341de20bf90553838d40622017506b0819fc0d320a710331819b40872032303a881d1c0eaa0c4b0621814d41e120c490623830fc18720c3306178308418320c13021e82a6c1e260035060182f9418120be9060082fbc17fa0bf4821ec18fc0b8e0ab5026c8238415650439853882a9c1a460aa5029b814f40a1e0e17055583bec031e063f00dd82ad403f60f768193c002c002e0f8d06ff8393c081e007b0778800f41b7e0dc5073680a941cf20aaf0701837e41a8a009f04ad838dc1c6a0a97077783da41ec2063b032182ad410ea0a9b0270813640582057f078981a64156606630337819b408420aad0166810b4063e0323029b814f40f120efa8191c294c1b8a0dbf01a240c4606160311019180c9c1a8201bb00eec07740411031f86b08007406160313018b80c7c005a04338028803c6016200f08216c2abc14e20d61000e8109e061604238189800a208430ab3054d82ad41d360e91045783c5c11c608dd03a28228a083f0d2d002580274038603170045806e40402030a8207c37fc1bf20e37071a8359c1aca0a9507b4821d40af10409814880a0405970ab3030e829c200f7007b022c807d403860dbf06e2839b4054a0e730553839e4155e0e77055283514013e000b072782a8414a20a2f067e80b2c1a6e0d61017b829c40c3a0619030f8182c15660a95054d8136406b20ab500dc806dc1dde01a500d18064c03220cf9019680fac06db036d0202c072c03d503eb855982a8419fa0d8d077b80f7e07d6044a8165c01ec062e005506df837141cda02a5000b83e341a5a0e730553839e4155e0df906a28027c12b60e4f06a08348c1dde0f6907b082ad410e206810261813640595) (ReplayFast.packedGroup 3 0x730d2d012f8294c090a08af04728225c1dd20d67001e82ad40c3a0a71030d817fc01f60aa10528828bc19fa02eb00288012c0072015900458026401ee049900148009c003200bb0058833e4092600ef0214836ec1b42042480acc2a9c1b7e0dc50152834b414a60485055a829c404be0aa10528828bc14620cfd00ac819bc02ae01e900478025c0132049906a0800a4004e0d25069083dec003200bb07b083dbc19f2049303198190c00620e1506a681fa408e6092880f4c2a9c1b7e0dc50152829c415420a510517838e419fa013906a0800bc03e2002900f5800640396005f867c801a400bd013986df8294c1b8a0485055a82944145e0e9b074b838e41462))
def a20 : List (Nat × Nat) := [(11,0xf10688304146081), (28,0x12808003f01f20e806c03541a00ce06603041720b005702b414608804302100fc07803701b00b805802b014009e03701a80bc040008), (47,0x2a80d404201d00b0056022009002800c004), (61,0x7f83c41b00d70680304146060), (100,0x1a00b0050023811000d), (120,0x26c0b601f00e006e035013009402c015), (127,0xf106a830414608804081640ac035), (154,0x8d82a80d403a01600ac04400a), (156,0x2000fc07b035c1a00ce06082f81720b005702b414608803f013407402c015807801c00d), (170,0x2a80d405a01d00b805602200f007002400a), (175,0x2a80d405a01d00b005602200f007002400a), (186,0x6b83541820b50500264110018), (201,0x35c1aa0d106082d4146018), (221,0x29c14806703200bc05d02c014009e04d024811801c008), (223,0x7b03781b60d806b835418c056), (236,0x29c0ce02f01740a004f026811808a00e), (238,0x29c0ce02f014009e04d023011401c00d), (251,0x5602a00d806801e00e006002d0148090018008), (253,0x7f83d81b60d806b835418c056), (260,0x2f80ff07e03ec1b607d03a01b00b803c), (261,0x2b015007d034013407803801a80b4052008), (307,0x17c08003fc1f80f607883b81bc0db06802c014607e03a01c00b803c), (312,0x8003f41e80ec06e036c0f807b), (321,0x4001820bb05c02c0140040), (357,0xc105c828c0f0018), (358,0x9402e01600a303400dc06a03001780b4052008), (379,0x9402e01600a3044012406e03501800bc05a008), (392,0x70033819006102f01700b00500278134092046018008001c008), (399,0x1c00b605401840bc05c02c015c0a003e01c00dc06a0300148098032008), (401,0x35816c0a304f026412e037), (438,0x14c06601ac0b8050027813405a00c), (495,0x17807c01e40ec0730340160070035), (501,0xbc05881f00a303501a00cc06402c00e006e035), (514,0x14c06601b00d605c028013c09a00c), (519,0x1e20d1058028c06202f), (527,0x3801900ae05401a00c205c02c014009e04901f00e006002f0148098040008), (528,0x10007f83f01d00d705c02d0146078), (529,0xb082600b0038010006402c008), (531,0x7002600c205e02e01600a0038010006402c008), (534,0x38014609802f01700b005702800e006e008), (537,0x26c12805b02a007c03801b80d4060029013005802a008), (540,0x6603201820bd05c028c14009604401700b005002300b4030008), (542,0x1fa0d506082e0146034), (543,0x8003fc1f20e806b82e0132078), (550,0x10007f835c1700a304c81a4092029)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2a500d18069419f2032d01f58023e00b6008d804680116008a008e8073c2acc15420dc506df80b441076004d043e8067410ba085b06cd8112c01cb00e50045c03a4011500d186b083a5c15460a3106e2836fc01ba0d410168834941076004d043e81c1c0e06085903dc81f040f5a07c9015282aac0de2000900fe806c2014703130185402761a5e0d2d0554821640145006f86b082acc0016010b06df8294c1b8a04c9024283e3409b20ab501488138c002e009f04ad8393c1d260e91054a800f401fe0055002b8027401a200f5022c8039c02ae0e2f0298817f40c16052b029980d741536082d001a801bc03860aad000e81064005a00b38076802cc0895006f854d80e8c15660dc506df803741a8202d10692820ec1c0e087d02d5821740116008f00378066c07f603f701a6804160f8210ae807fc002c1b7e0a5306e282acc0992048507c682a54007a009f0028804e4006a01048073c002c1b7e0a5306e282acc0992048507c682a54007a0d6100858393c12b604e3026c82ad4002e03a30148813a4013e0e9307488015400ae009d00148007404be015701ae820b4038600dd0168820ec10fa00ff042e8216c0c5600e700454070e1a5e0d2d05548056610b20f3680abc1364156a0dbf052983714099204850271840e410f6083b042c82a9c054a0d2d006e404e600160dbf0529837140992048507c682a54007a04d9055a8138c09d20017004f8256c1c9e004b002880d741de600350781820ec058e085d042d82164154e063f015281a6c1a5a066f0093c0374012e008a8082c2acc09b20ab502748138c05220dbf0529837140992048507278256c002e03a30163803dc0c160a7106b0803fc10760aa7000583e34007a01050304818fc013e0aa10551832d414a20c750517828c418ce0e97074983a441c760e3906f681a1c1c52012700258014406ba034f01a9800dc1e060cdf066c8316c10ba085b042c83174054a0d2d006e800bc012e002900458023c0032001500ab8016c18be0c8b0672831941e1a0c6d0671831cc19ba0c7b066b8320419a60c8706678323c19960c9506638326419860c9d065f8328419720ca50659832a4195e0cab009bc23ac1efd012785598041414e20d61074983a441b8a0dbf002a8015c01ba00290696800741552025f042c821ec1e6e035d0416403fe00160f8d001e82acc020a060b053882ad40c7e0017004f8256c1c9e0aa10528828bc14a60a3106e2836fc19fa0879043e83bcc10ba085b042c80a941a5a057100258015400ae009d022c835040052008f0045834741a3e0019000a8039400b2066f067c8112c0d360031044f838b41c520d4d048a8354c01f708eb070a403de1b7e0dc50163818fc1c760e350529810f41fea05d70555838b41c5e05090006829c201d70a95030d83b4a01bb0d7d07ae4030e0c1a00ad844a8238201070e2f030e81a62002308190552835fc0016081b054a803ec103a0dbf06e28097c069a0017004f8256c1c9e0a53055a81384098604d9026e812141f1a08af001e8359c11c20f17077f8225400aa005700418027401a200f500e180c5c092e01b900db8004410fa085d042d82164054a0d2d00478022c0cde0699034f8350c1bea0e2f009f835041ed20a710014801b40161001186df8294c1b8a0ab502618121404be00170727821bc00220d2f079682aa4014707e7003fc1b1c0e290011854a836fc14a60dc5055a8130c090a0f8d06b381374058204e10552835fc04be001704ad8393c14620011054b801a41a860697034c804fc0c86007e8034c2a5c1b7e0a5306e282ad409860485026e80b0409c20017004f8256c1c9e0a3106a0834941eca0f610321801a40d32007f8865801ae0fc602668034c38cc0d06030b0020c1fac12490011879c82a541b7e0a5306e282ad40986048507c68359c09ba02c1026c81384154a0d7f0005803ec069a0017004f8256c1c9e0035009b8030c018e0d0507c08028c0022084102cd82a9c0d2e0d2306a18350200230a9506b3800f41b7e0a5306e281214154a0d7f012f80d3414a20e9707488213400e60079069b8347c00b60041018581fac124a06630337819a40116041f06d282aa4077e06c701e2810ac0eae0011021283dec01d50041871981f5c007307b10402400161b7e0dc5012f8256c14a60005001c8223c112a0ab502618136408420484801cc294c1b8a0dbf046d8239c099200dc8002c002c1c9e0ee9007d803fc1b7e0dc5012f8005c013e095b055082944145e0e390529833f40c3a061b05388358400720eef0447800d41ad200f7079c820f410760aa706be8348c015a048502668130c05c6087b07a48001405d60051054c8010410be02a5003583504005e007d01068009c00ee007301028001c024e01cb002ec33e400d2005c8035c2a641b7e0a5306e281214154e0d23053882a8414a20a2f074d83a5c1c720a31067e834bc1a560ef5034081a1c0cb60e07027c8353c1c1e0e1b0489823e408ee0479023d835340062006b067c80174000e0077003f8009a000b0aa70691835f414e20d61055082944145e0cfd002a8015c010601f5018b83504005200270039834241ab2000700028049c19f2003106a680a6403d6030b00e4838cc0f660aa90077c1f54100900ad872783ba41ad20035030e829c40c3605ff0005803ec013e095b07c6822bc007a02eb017c8239400aa0083007a8009c086a0d41003b801cc015a00878043803ba01ef0a5306e2836fc10f2103902668239401bb08af0242400e60c3a0a7106b08183400160e4f0774803ec01fe0dbf06e28097c002e009f04ad8294c156a04c3026c80b0409ba0485043c821ec1f1a08af079c8216c10ba0859001e8359c11ca02a5044b835e41a5a0039042082a5c006a013701758015c013a00d10014802ee011600b1806e8031a00730dbf06e280a941a5a0ee906b3800f404be0a530242822bc0c3a0a71007d83a5c1d220aa70426800e400aa0057004e835040052008b00478348c002a066f00ab804e200730dbf06e2800e40549) (ReplayFast.packedGroup 3 0xf00070163803dc0c12060d00374001e1f1a0e4f026c82ad41dde0d6500058042409c604e906b08005c013e095b0529828c41b8a0dbf0003803741a8200d10168834941c5e083b002681c0c0f8e07ad08658038c0106061900374001e1f1a0e4f07778359400160109000b8027c12b6002f002a801f4012e045301e183c5401d600c100148009c00320d65008482a8414a20a2f067e80024000e0cf900cf80cb401ce0d6506918064401da087d079c820f4017a044b020b80fac00b7005b001dc01dc007600748060c18641dc900bd8060801ce017a00728076c359415420a510517837141b7e0cfd042e8216c10b2))
def a21 : List (Nat × Nat) := [(2,0x7c83c41d00d806a830414608804081840ac035), (3,0xff07e83c41820a3043021010207903401840b0050024811c08a04001800b403200e), (8,0x1f80f907883a41b00c105c028c10206102c01580a8035), (28,0x8003841bc0d806a834019a0a0), (29,0x9602b00d803501800b405400c), (32,0x8003fc1ec0ee06b82f80fc05f), (34,0x12e05701b807e03701800bc05400e), (45,0x12c05601b00d603501800bc05a00c), (46,0x2a80d404201d00b8056022009002800c004), (52,0x17c0b004401f80f607883b81ae0c105c028c10207403081600a003501800b004000e), (53,0x17c08003fc1f80f607883b81b60d706802c014607e03a01c00b803c), (57,0x2580ac03a81b006a030016809002a00c), (63,0x7703781ae0d0067823809c047), (65,0x4001f20c105f02c0132040), (67,0x26c0b603b00e006e03201780ac04c00f), (69,0x25c0ae03b81b807c03701800bc02e00e), (70,0x9702b80dc03701800bc05400e), (71,0x12e05701b80d603701800bc05a00e), (78,0x7f83c41ae0d0051811c05e00f), (81,0x8c83800c205e02e01600a0020), (86,0x8003e41ec0d806a82e016a078), (88,0x2680b403a00fc07803801b80d4048017), (89,0x2f013607c02d80f2076034016007003701a809802c015), (93,0x9a04b81680ae03a01b807803801b80d406002f013009002e00e), (94,0x12c05601d40d803501800b402a00c), (96,0xc1054828c132028), (97,0x8003e41ec0d806a830416a078), (110,0x88018409a030016808001c008), (114,0x12e05701dc0dc03701800bc02e00e), (117,0xf90788304146028), (119,0x8003841b80d806b834019e0a0), (123,0x3f41e20c105c028c080034), (125,0x7f83f41f60da04f027012408a), (130,0x7e83d01b00d50668324128054), (147,0x5701b80c204d01f00c005e02d013008001c008), (155,0x3fc1fa0be05e02ec1640aa), (171,0x4402000f107403401600a304081e40c203001780b4040008), (172,0x7f83c41ae0d0067832411c04e), (225,0x7f83c41ae0d0064828c05e00f)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b2813cc2a5c10760f390553801d61a460074813ac2244113e04468117c36fc1b8a02c7071d838d4043b05d102ed8175a042b0519028e8084600520a708027c37141b7e041b045d8097a00970aaf015081eb406060d7d0553400d61c760e3506e2836fc009e004b001a83454058e0a7103288083609fa05d68102c37141b7e0419077e8080e0cc60fb68100c39341ba60f5880fec38dc1c6a082506e9815fa020707c50081407d61c760e3506e2836fc065101f186e2836fc18c20c63062e8317c19de0c5a80f7c1de41e8101eb8558807a61ae203d280f2c37141b7e02d1041d801340e0501b98223806e4039703ed0555406de1c760e3706e2836fc1f6e0673045e817ba02ff0dbf06e282abc038202d1018180aac053a019b01a683de40d5e0aa5068c806da022f04e906b1835b4022e017e80e4c067415620e37071a80d6406b60a950726815ea038302a300dec35f4060501b9871d838d41b8a0dbf022383b1c07e202c702e8814040a0a0a710013c3454004d019f86d3836fc14a60dc5024282a6410d20f11079283c8c077a0df100cd80b440402019e80d2c3a4c1d220e37071a82a541de2057b06e9820c203470e3b071b837141b7e041b020c806860bd60fb680cfc37c41e5e06af00de82a92033b0355076d82a5203370dc506df806460e0602d080c7c38ec1c6e0dc506df83edc117a067502f7406161b8a0dbf03ef80b7c0549018186f9837f41ec10177871d838d41b8a0dbf01f680fbc069a02c702e883d0c0a0a00270538404ae02560371015c8241c027304010248404be152a05f70778404b60702012580978124202170e3b071c804260ce20f7e8068c1dc401a20d7b0552404061b7e0dc507db82ab41d360e93071d838dc0bd60fc5007fc106c118d00f58552803b606b200e780d0806e201a3077103b382a94155603590063c063c036d00a186b383d6a013304c9004bc0b4c061d00938552837440ef20079806981b8a00b307fb038781b9a003b0e4f07c180d5410420939042c83c0a00330a9f06b1800561ada01768009c0c241a7e030c8007c2a941ba20dc506df80b3c05a6025f055481de41e51000d879c8242c092100098727838dc1c6a0f27040f8282c154a000386bf83b5a00030465022a8393c12720dfb034b837fc1be60285002b813640cc60a9d032e819b41f1a0a510529831d4145e0a31063382a841d360e91071d838dc1c6a0dc506df833f4152a0f83007583b940af6002d05528009c0052082306bf800740032001500db806e404be0c5f064583414013a0c5b067c831740006001300cf8319418da0c73063d83204190e0c8f064a83264193a0ca10652832a400020aab000480034058e00f70454817420003045306bf835041aaa0d050528837141b7e022f000080b1c0a0a000e8000c114c1afe0d41024f8393c145e005907778000403ca0f66802cc117c08b60453055082a8c196a0e9b074b83a4c1b8a0dbf006e80b44009a019d06c28361c1b120d9d01be8337c19ca0ced0787833ac19d20ce1066d8335c19a60ccf06658331c19860cbf065c832cc195e0cab002c8028400f2063b0063400be1c760e3706e2836fc1f6e0663045c817ba005b0407054a8393c1c6e0e3502bd8208c01d60dbf06e280fbc058e03ed01a680fc41c7605d102828012414e20057001381154089201c100c0800bc1de20dff06fd837cc1f060aa502ea818ec152e063d0529828c4005a041902098107404be048507c6824e41aca0699086581f8c01260d7f00db806e4013a00dd016881ea4009a07030384821bc1d1a092a8049c2abc0ece007a802bc346c1a2a0ef08024c36fc1b8a02c7071d838d40c160043828081742005b00430727836fc1b8a02c70016800ac1eae0aa48021c393c1b7e0dc50163835b41ad600eb077783a6c1d220d6d06b582a54152e0609031d83b22005b0e4f07768357c005a003d8097805fa005b0d5f0727838ec1c720e35054b818ec005a05cf02d18182c0c1206890282837ac152a0027077a8015c1e950031845084352005b0dbf06e280b1c1c760e3505298175c0baa051105558003400de002d05578034412ae0e79013e809e40ff20ab3070c801540a120097055a400b61c760dbf06e280b1c1c6a05d702ea814441556000d072783bb402020d5f074d83a4414a60275001882ad41d9203ff004c803ac15560275072783bb402020d5f06e2836fc1e7e0a0d00248012c0086003d0016800dc062602a506bc83b5a009302750776804041abe0e39071a837141b7e0185018b805fc1dae0edf06be82a5c012602d08021c00641556029d013a8393c15420a5105178294c1b8a0dbf067e8012c00920043001e803a41f1a0485001b80a941af202d3076b81bd409760d9d025383b341a0e0ed4801bc3d3c15310031828882aac001a006f072783bb402020d5f055082944145e0a530518833f41dde094b04488227c0d460ab302238115408b204630013800b402fe0ee5027e80064002a012d00928282400960049001e800dc15320cf9032d8199c00620e1506a98353201a30e3b06df83714058e0e3502eb817540a220aab0006801bc02020e4f06af8294c14620aaf04ab839e40d4600d1055a82244113e0ab302238115408b200270772814b409fa0a0903fc81fec009607a70712800f41c2a065b054c403461c760dbf06e280b1c1c6a05d702ea814441556000d00808357c1d360e9101ff8034415660447076481154141e00268068c38ec1b7e0dc50163838d40bae05d5028882aac001a0e4f0776804041abe0a53002a8025c013300270284806041f0a0edf00bf4025e01d60e4f05558003400de0aaf04ab81a8c1cf20eed00808357c1c720e350529828c41b8a0dbf0504814b409fa07f903fd80acc1cf60e2503e5838540cb602ad001e8012c030a017f076f82a5c0127084102d0401f6005e0057004c8350400a70053003bc01b40125006f8529836fc1c5a0e2f0284401561b7e0dc50163818340c7e03e08003c3e341c9e0dc506df813a409b20ab5077783594000d) (ReplayFast.packedGroup 3 0x491045380aac054602d10352839bc0dca02b983a481d0205330ee50558835bc1566019d055783604054203d1023880a64088e0ec70159c0fc4009102a186e2836fc06ea037301b883da4152e0ddf016840a6615620aaf06c083b941ade019d071782aac07da04470237811c41dae03d101ba80dcc1db20ef907b482a5c0a6a0ddd077d4052e1c9e0939034c401b61a82005180368014201d30eed00a58390c153100298027829c4053a0029007480a62053b0aad020c8052205370a95072683b3a05330e3b071b837141b7e0fb7010a83f1205230e3306df8294c1b8a0485073c828c41afe0d7706bd81ff4155202d103dd81e9410b210cb049240a06107a0e490779409f61c720e37054c838f40cee))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x273012f804fc0532027f813f80a1c050a0aa506e8814da05330dbf06e282abc15660ab100ce83b941ade0d81015080f4408e20ee701398097c0532044703b68072a04e70419013481122027f0ee50558835bc1566019d055783604156a02a101e8812741c5e0e9b0748837141b7e0521014c809fc050a0273055280d341ba20f8f054d804fc07de) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x28507db800bc0bde0aad020d809a408a20ec70151c0fb4053303f10143c012406990285877282ac41ade0ab300ce82abc1b020ab5015080f4408e20e2f06e2836fc1dce) (ReplayFast.packedGroup 0 0x4d3019d015080f4408e2))))))
def a22 : List (Nat × Nat) := [(0,0x2f20ff078830417e0b805182240fa079030810007803801800a0040019), (1,0x2c00e005182000fa06102c0154092019), (3,0x3fc1e20c105182040f206803081600a0049023811403200e), (4,0x16007883041520a304c82000fa06102c0154052019), (6,0x2f80f107682f414608003e81d00b803c), (7,0x74034014609903f81840be048), (9,0x5801c008003081780b8058), (10,0xa0030010004101e00e0052020), (12,0xa0030014608003080f0070029), (14,0x7f83c419e0c9060828c0f2069), (19,0x8c02600b00380148080032014), (20,0x8c03fc1700a304c01e40ee05801c009c040008), (22,0x7883041700a303e81e40ea05801c00dc050020), (23,0x1fe0d706082e0146036), (24,0xf505a81f00f2075), (26,0x9403f41700a805182740d003801800b4052026), (27,0xf106782c014602e), (30,0x14004001f408203e01c00c005a020), (33,0x7a03541700b50590290132034), (36,0x1e80d5060828c132034), (37,0x2c00fd07003741b60a304001600aa020), (39,0xff07b828c0f2077), (40,0x2500a801c00c005a02b014809801a008), (41,0x25c12805701a007c03801800bc05a029013003801a008), (42,0xfd07c8304146034), (43,0xb8058028c032009), (44,0x8003bc1d00e106c034019e0c906202800c0048), (54,0x12808802a00a003801800b4056029013008001c008), (55,0x1a80c1051828412a014), (58,0x9602b00d804d01e00c005a02a), (59,0x25c0ae01f00c005e02d013009401c00d), (60,0xe806b034019c0c9062028c110048), (62,0x2320ae034014007c03801800bc05a029013008001c008), (73,0x7403641a00ce062028c132048), (75,0x16004001fc0c205c02c014009e020), (76,0x16003f81e40c205c02c014009e020), (80,0x88014009e02f0148080018008), (99,0x14806401a00b00550280134092008), (104,0x2900e106c835c14607902c0134052008), (115,0x14806401a00b0057028013c092008), (116,0xf1051810407e037), (118,0x2900c803c81600ae0500278124052008), (122,0x2900c805181e40b0057028013c052008), (127,0x7f03e01ee0f207303580f2057), (128,0x3e01ac0b805182580f2036), (129,0x7e83740c205d), (132,0x3fc1f40bc05d82dc1640aa), (133,0x1fe0fa05e02ec16e0a3), (139,0x5000f206102080f8078029), (146,0x17c07e02000fa074036017008202d), (149,0x17c07a837410007d0388134082035), (150,0x17c07e02000fa07402e013408202d), (151,0x16e0b5058028c110028), (156,0x17c07e03d410007d0360170078035), (159,0x1f80f807803801ae0c105e82e01600a304c825c100038), (165,0x3fc1e20c105f02e0140040), (187,0x8c03e41e80b805181f40f207502c00e0040008), (191,0xb005302900ec070034014608c04001f40d005802800b4052020), (192,0x5e028c11202c), (194,0xe106f828c0fe05f), (199,0x1fe0b805181dc07e036), (200,0x7603701a00c4046021810804c), (205,0x3b01b80d0062028c11804c), (206,0xb805181e40e2069), (207,0x16e0a403b01b80d5058028c0fc07103781b40d006602f81600a002e), (208,0x7b02e01640a604b0218108036), (209,0x1700a304b01e40ee057), (210,0x3e01e00b8058028c0d0028), (219,0x1fe0b8057828c0ee036), (220,0x17808c03e01700a304001f40f206802c00e0052020), (222,0xb0038010006102e016009a020), (224,0xb0038010007d030816009a020), (228,0xb805181e40d2049), (229,0xd405181f40f2075), (242,0xfd07883701a00a30460130092045), (244,0xb803c010007103701a00a0041), (245,0xb803c014608003701a00a0041), (247,0x35c1920b70548280132018), (248,0xa7c0a3), (250,0xf405e02e0146034), (254,0x1f20c905c02c01520a3), (256,0xf106482e01520a3), (257,0x1fe0c105f8218108036), (258,0x3fc1820b805181e40ee057), (262,0x5e02e016a0b20520274132034), (264,0x8c028c13005801c008002c008), (266,0x11806b82dc14609702c00e0040008), (270,0x3f41700b50590290128034), (279,0xfd05c028c128034), (308,0x7f83f01f00f0070030417c0bd05c02c81600a6051826410c08404001f40f20710308140060029), (313,0x17807c02000f2068030815c070037), (314,0x17807e83d416a08003c81a00b0038), (316,0x12c07e83c41da0ac05180f006002a), (318,0x1fe0ad051827c11c02e), (319,0x5c028c14009904b01e40c2059), (320,0x8003f41e20d005681e40d2029), (322,0x7e03e01e00e006082f41700b00518264100037), (323,0x7a030414609904302100a8034), (328,0x2000f607883841bc0c105181f80a2049), (332,0x1820a304c821810807d03c81d40a8034), (333,0xf105c028c132028), (334,0x3d81ac0b805182600f2077), (336,0xb005181f40e206d), (337,0xc1051826410c08403e81e40ea034), (345,0x6a830414609903e81e40ea034), (348,0xf406e03601ae0d5063831012e054)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p23 : Prog := ReplayFast.packedGroup 1 0x4d30d6f071d838dc1b8a0dbf033f81a6412760657049a824fc155e0ab505598360404d1
def a23 : List (Nat × Nat) := [(308,0x7f83c01820be05c02c01460a004c81c4080029)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<2205 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<2205 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<2205 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<2205 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<2205 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<2205 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<2205 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<2205 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<2205 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<2205 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<2205 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<2205 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<2205 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<2205 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<2205 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<2205 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<2205 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<2205 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<2205 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<2205 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<2205 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<2205 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<2205 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<2205 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<2205 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<2205 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<2205 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<2205 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<2205 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<2205 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<2205 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<2205 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<2205 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<2205 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<2205 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<2205 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<2205 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<2205 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<2205 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<2205 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<2205 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<2205 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<2205 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<2205 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<2205 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<2205 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<2205 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<2205 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<2205 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<2205 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<2205 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<2205 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<2205 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<2205 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<2205 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<2205 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<2205 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<2205 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<2205 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<2205 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<2205 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<2205 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<2205 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<2205 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<2205 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<2205 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<2205 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<2205 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<2205 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<2205 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<2205 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<2205 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<2205 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<2205 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<2205 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<2205 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<2205 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<2205 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<2205 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<2205 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<2205 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<2205 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<2205 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<2205 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<2205 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<2205 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<2205 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<2205 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<2205 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<2205 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<2205 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<2205 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<2205 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<2205 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<2205 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<2205 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<2205 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<2205 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<2205 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<2205 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<2205 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<2205 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<2205 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<2205 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<2205 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<2205 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<2205 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<2205 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<2205 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<2205 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<2205 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<2205 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<2205 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<2205 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<2205 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<2205 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<2205 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<2205 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<2205 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<2205 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<2205 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<2205 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 55, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<2205 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<7863) : outRef i%2≠0 → outRef i/2<2205 ∧ newAt (outRef i/2)=i := by
  by_cases he0_61 : i<3904
  · by_cases he0_30 : i<1920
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
      · by_cases he15_22 : i<1408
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
        · by_cases he22_26 : i<1664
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
              · have h := routePg29 ⟨i-1856,by omega⟩
                rw [show 1856+(i-1856)=i by omega] at h
                exact h
    · by_cases he30_45 : i<2880
      · by_cases he30_37 : i<2368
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
          · by_cases he33_35 : i<2240
            · by_cases he33_34 : i<2176
              · have h := routePg33 ⟨i-2112,by omega⟩
                rw [show 2112+(i-2112)=i by omega] at h
                exact h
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
              · have h := routePg44 ⟨i-2816,by omega⟩
                rw [show 2816+(i-2816)=i by omega] at h
                exact h
      · by_cases he45_53 : i<3392
        · by_cases he45_49 : i<3136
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
          · by_cases he49_51 : i<3264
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
              · have h := routePg52 ⟨i-3328,by omega⟩
                rw [show 3328+(i-3328)=i by omega] at h
                exact h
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
              · have h := routePg60 ⟨i-3840,by omega⟩
                rw [show 3840+(i-3840)=i by omega] at h
                exact h
  · by_cases he61_92 : i<5888
    · by_cases he61_76 : i<4864
      · by_cases he61_68 : i<4352
        · by_cases he61_64 : i<4096
          · by_cases he61_62 : i<3968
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
          · by_cases he64_66 : i<4224
            · by_cases he64_65 : i<4160
              · have h := routePg64 ⟨i-4096,by omega⟩
                rw [show 4096+(i-4096)=i by omega] at h
                exact h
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
        · by_cases he68_72 : i<4608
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
              · have h := routePg71 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h
          · by_cases he72_74 : i<4736
            · by_cases he72_73 : i<4672
              · have h := routePg72 ⟨i-4608,by omega⟩
                rw [show 4608+(i-4608)=i by omega] at h
                exact h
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
      · by_cases he76_84 : i<5376
        · by_cases he76_80 : i<5120
          · by_cases he76_78 : i<4992
            · by_cases he76_77 : i<4928
              · have h := routePg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
              · have h := routePg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
            · by_cases he78_79 : i<5056
              · have h := routePg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
              · have h := routePg79 ⟨i-5056,by omega⟩
                rw [show 5056+(i-5056)=i by omega] at h
                exact h
          · by_cases he80_82 : i<5248
            · by_cases he80_81 : i<5184
              · have h := routePg80 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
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
        · by_cases he84_88 : i<5632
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
              · have h := routePg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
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
    · by_cases he92_107 : i<6848
      · by_cases he92_99 : i<6336
        · by_cases he92_95 : i<6080
          · by_cases he92_93 : i<5952
            · have h := routePg92 ⟨i-5888,by omega⟩
              rw [show 5888+(i-5888)=i by omega] at h
              exact h
            · by_cases he93_94 : i<6016
              · have h := routePg93 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
              · have h := routePg94 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
          · by_cases he95_97 : i<6208
            · by_cases he95_96 : i<6144
              · have h := routePg95 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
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
        · by_cases he99_103 : i<6592
          · by_cases he99_101 : i<6464
            · by_cases he99_100 : i<6400
              · have h := routePg99 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
              · have h := routePg100 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
            · by_cases he101_102 : i<6528
              · have h := routePg101 ⟨i-6464,by omega⟩
                rw [show 6464+(i-6464)=i by omega] at h
                exact h
              · have h := routePg102 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
          · by_cases he103_105 : i<6720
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
              · have h := routePg106 ⟨i-6784,by omega⟩
                rw [show 6784+(i-6784)=i by omega] at h
                exact h
      · by_cases he107_115 : i<7360
        · by_cases he107_111 : i<7104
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
              · have h := routePg110 ⟨i-7040,by omega⟩
                rw [show 7040+(i-7040)=i by omega] at h
                exact h
          · by_cases he111_113 : i<7232
            · by_cases he111_112 : i<7168
              · have h := routePg111 ⟨i-7104,by omega⟩
                rw [show 7104+(i-7104)=i by omega] at h
                exact h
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
              · have h := routePg122 ⟨i-7808,by omega⟩
                rw [show 7808+(i-7808)=i by omega] at h
                exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<7863 → wantedMask (newAt (0+i.val))=get4 s24 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<7863 → wantedMask (newAt (64+i.val))=get4 s24 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<7863 → wantedMask (newAt (128+i.val))=get4 s24 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<7863 → wantedMask (newAt (192+i.val))=get4 s24 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<7863 → wantedMask (newAt (256+i.val))=get4 s24 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<7863 → wantedMask (newAt (320+i.val))=get4 s24 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<7863 → wantedMask (newAt (384+i.val))=get4 s24 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<7863 → wantedMask (newAt (448+i.val))=get4 s24 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<7863 → wantedMask (newAt (512+i.val))=get4 s24 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<7863 → wantedMask (newAt (576+i.val))=get4 s24 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<7863 → wantedMask (newAt (640+i.val))=get4 s24 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<7863 → wantedMask (newAt (704+i.val))=get4 s24 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<7863 → wantedMask (newAt (768+i.val))=get4 s24 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<7863 → wantedMask (newAt (832+i.val))=get4 s24 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<7863 → wantedMask (newAt (896+i.val))=get4 s24 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<7863 → wantedMask (newAt (960+i.val))=get4 s24 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<7863 → wantedMask (newAt (1024+i.val))=get4 s24 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<7863 → wantedMask (newAt (1088+i.val))=get4 s24 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<7863 → wantedMask (newAt (1152+i.val))=get4 s24 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<7863 → wantedMask (newAt (1216+i.val))=get4 s24 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<7863 → wantedMask (newAt (1280+i.val))=get4 s24 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<7863 → wantedMask (newAt (1344+i.val))=get4 s24 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<7863 → wantedMask (newAt (1408+i.val))=get4 s24 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<7863 → wantedMask (newAt (1472+i.val))=get4 s24 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<7863 → wantedMask (newAt (1536+i.val))=get4 s24 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<7863 → wantedMask (newAt (1600+i.val))=get4 s24 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<7863 → wantedMask (newAt (1664+i.val))=get4 s24 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<7863 → wantedMask (newAt (1728+i.val))=get4 s24 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<7863 → wantedMask (newAt (1792+i.val))=get4 s24 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<7863 → wantedMask (newAt (1856+i.val))=get4 s24 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<7863 → wantedMask (newAt (1920+i.val))=get4 s24 (1920+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val)<7863 → wantedMask (newAt (1984+i.val))=get4 s24 (1984+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val)<7863 → wantedMask (newAt (2048+i.val))=get4 s24 (2048+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val)<7863 → wantedMask (newAt (2112+i.val))=get4 s24 (2112+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 29, newAt (2176+i.val)<7863 → wantedMask (newAt (2176+i.val))=get4 s24 (2176+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<2205) : newAt i<7863 → wantedMask (newAt i)=get4 s24 i := by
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
  · by_cases he17_26 : i<1664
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
          · by_cases he24_25 : i<1600
            · have h := newPg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
            · have h := newPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
    · by_cases he26_30 : i<1920
      · by_cases he26_28 : i<1792
        · by_cases he26_27 : i<1728
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R4_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
