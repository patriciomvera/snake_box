import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x1d7033b140c332177433514006a80ce4501176d104432020d10a421208410c707781db07701f707d81f507d052906f0524148852106e018005e443b05f417c10f813c10e443804e107f106c15305501d5056015705b423408cc1ad07e01ef07b81ed06a41a4068819c05d817405cc121 else 0x22a49af45e515d447110a144c519145c52e14bc5051418802141c80326b514c44e075510484212590343200033d229433e1ff89370d007ff228914b44650cb42ac218087021b0901136446110643281e01d501e107901e2078c76107ec1c307088154324752058c16205187720508771) else (if page < 3 then 0xd3434c0d1c3492d04b4046dd1614545120434822408a4ae44581150447d10c43450ae07941ca0724b1d2bb814f053814d2b80ade437918245e9173457914f44ed11d442d0cf1b046cf1b409591b4495a287c6d2256ca931ab493c1aa8a0d1aac9392a006ac24eca0a22a85de17808a8 else 0x2504bae24fcbb125009472ec8bad2ec08b222c08b62d3c8b432fc80b32a108e47051b9463d164455113f448d11043546c51b306ca1b206c71ac46bd1ac8c031aecc1f2e905e517a05e42d285e7178cb481798c1c2d1d153146850f142cb0e1434c002c311b0466108a0d3c34b0d28b44)) else (if page < 6 then (if page < 5 then 0x3b04eb80c903250c9832708b422e08bce673978e5c47f91fb47a11c5465115a44a50db2a88aa12a80c3c47e91e746f51934625177456512844550da2a40a8f2a38a8d2a14c222a10a883090cc54798c0b2844c063020cae26d11e546ed191459d15745011264360bca2554952254094f else 0x3e38ed53d28a002810a032580f8539f8f4739e8f6239f0f453dc0e7d3d18f6124d492f24ace6c39ace69226889b203cf593d58f543d4c7f41fdcf383ce4f3e3cd0f331b34ed139d8ef539dcecf39e0ef31a9469c1a64e653afc5d117485d3147051d3b9cee037b44f613dc4f813e4433) else (if page < 7 then 0x3c18f0730b0c283c00edc3b6cbcf2f2cbcc3a24e884018b912f10bb62ef8fd22f00bbb3f34bc22ef0fcf3fbcfd13c34ac62b2cac22b38ac32b20ad02b10ac92b30ac52b28acf3c0cf043be4f663bd8f8b3bdcf643e84ef83d94f8a29e0a7b29e8ee83bb8ee93bb0ed63d2ced33e24f49 else (if page < 8 then 0x208c80c1e086d41af85e914d85101128352093410735d4fbc3ef4fc03ef8fc13f0cfbf3f08fc43f14fb435acd5e357504b41e8d493ea0faa3ea506e3510d3f3504f9d419903040c90623410d0333fcd01406d0194068cd13decf7a3324f6e3db4f6c41a4cbc32d8cb33d450184114c39 else 0x16c85ab168859b155c54e15084f013a84e313d44dd13544cd13104b4128849511f4471119445510104090fcc3ed0f903d80e243770d98aaf4010b973f18ad93ee8aae35d0d623538d4634a0d21341ccd73338cc632ecc813100c343094c173024bd32ab4a9b2a24a2b25a495f25208b7)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x3590d1a3558d3c33b0ce73384c9d3260ca13228c6c3194c5e31d0c57313cc452e20b802decb732da8a7129d8a4b27dc9fc275c98224708f8222c885224487221a885f1fa47cf1f287461d287351ca871e1c246f91b7c68b1a1467f19e467119a4661193464318dc62318485f717145ca else 0x22852354d253481ff122b48a86d648893444d0c6a7487d3414d005da486533d13fd2100d6133935d93364cd53334cc12a233313264c8531c4a2cc2d4c4530b49ecbd04c012fb4bd92632a952ec4954a1e4928963490c9584b5d2d24b392251b392c74b112c24b0120907acd4f34dcd31) else (if page < 12 then 0x4abd37134252aa4dbd2a94db8d064a7936c4a7536b4da8cbd4a652984da536832992974a5936732092934d9936532012864d90c1a4a013624d84bfe49fcbd549d935e4d74b9449cc00049acb044d5535449613534d48a7e493d3514d40a084d3d34e26b123f4d3534c24d923c4d2d34a else 0x2bcc7653240c8632106d51ce4caa1cbcc85320c53514c8b3014ccc1e11244462bc8c042bc04473004aef0d5c3f70f7cc230f78c07080c2022d142002c941950624b0f061cae12b7cadd0080b4c2c40b051bfc6e41b5c3b80da835906fc1bd06a01a504fc126048cd734dd0d614dccd45)) else (if page < 15 then (if page < 14 then 0x4af12b74ac12ab4a7d2be0014c0a006d01e38e92024d613563e1d07741d90753d7cf5e41b0f5d41a8f423c7d06d418505e3bc504040f0eca3f54ecc40b8fd43f4d02a3a4d04340c502d2c54ad636e0db736ccdb23668d8e3624d873664d8d3620d8625a0d13342cd0a2cccaf52bd0cab else 0x8807691d40b9525506fe32bccac077c94b250cb49075002108741a03df41c122500232298d8a2cfc8b106d88b322485cc07485093c78f1c0d08bb44028e742ee8fbb3ad8e7b3ec424b3ad4e8d3c6cf523eb492c3c4cf8010fcbc53c246c91b2c00722701560758a9d2ebc8ac2eb12bd) else (if page < 16 then 0x486d20e49692374945241493926d48f89534d7d2ad41e520f22b4320173cdc236fc691369cdae2258ba30c842091accd633420bfa3704db5173481b0c88344362c2053ed4346355451636e8d9436d831f088cc133700ca43a40011005822b2830e8a3c74baa3a44d710ce012b085c20a else (if page < 17 then 0x36ec89322ac7ef3674a293660b8e2e3cdb9366cdbc2254cf336949a0330012a0774526365c8a736f4abd41e0b892d8000e1fcc19d36403303c3801536bc00d36d0cf2355cd5436c0d953680dad36acdac364cd91367cd9e413cbf622b801404d8da92fec5cb40552944a1d27749d1281 else 0x1375255835100406b5)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x3a6c35b08bd3b24ec8ad02ac8337113cb6a3bd412d4ec896c4ec93b20874df6066497825c0cd22f6435337b0cd837693b22364cdc105051b2b787b014703470b10dd525cc5ee08b824a0d703750d593b22f9c1db371c15b1b78df725a820c1b6cac017cc1132b54dd10894dc60000dfa else 0x4ec93b208541d318103700d2c1da4ec81e34ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec836618193b20dc835a4ec93b24ec93b24ec86100dcc2214ec81e40d3422207ac6f0079436f4ec93b208293b24ec93b24ec8cd34ec8dd2) else (if page < 3 then 0x4ec93b24ec93b24ec93b21ec451a4ec811230c93b230ccdc10d443480db13b22aa83344ec82142fad3b22fa02284ec93b237d13b200403552b353b24ec93b24ec93b208387064ec93b24ec8df94ec93b24ec820d4ec82134ec93b24ec93b21bc82264ec93b24ec8ae24ec93b24ec93b2 else 0x4ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec86054ec93b24ec93b23ec53b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b2)) else (if page < 6 then (if page < 5 then 0x4ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b2 else 0x4ec93b237c13b24ec93b2207d3b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b237a93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec85f54ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b2) else (if page < 7 then 0x4ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec8614 else (if page < 8 then 0x4ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b2 else 0x4ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b2)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x4ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b2 else 0x4ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b2) else (if page < 12 then 0x4ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b2 else 0x4ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b2)) else (if page < 15 then (if page < 14 then 0x4ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b2 else 0x4ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b2) else (if page < 16 then 0x4ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b2 else (if page < 17 then 0x4ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b24ec93b2 else 0xdf54ec93b24ec93b2)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x1a80b4052025c20410108047081040420198202100c80470810404201d8202100e80460808403a019c2041010807e0808403e0118202100f80660808403e01d8f84763e1118f027807c02000f806802c00e8f02780bc03e010007c0340168f02780bc03e010007c03400e8f02780bc03e010007c02c00e8e84463809c02e00f004001d00d00323809c02e00f003a01a00a00323809c02e00f004001d00a0032e808403a00dba01d00d8037d00e806c01b0807403600db603b00f806ed807c03600bb603b00e806ed807c03a01bec03e01d00dfc03a01b005d901c80640130806402a009b203900c805ec806402e009e4032017004d701b807c02f5c03e017003d700f806402fb807c032017f806402e0078a840f500e806402b1004800c0040011007003001110048014004001100700300111004801400600200088038019100480140060020008803801110048014006002000880300118804401a0099e01f008803ef00f804401ff008803c0173405a01d006cd016804401b3403a011006da01d0088036680b401a00b9a011006802fa011006802e1408a02500a803400e006002e480a4022009920190088026900c804401348044012007,0xdc90d9c0d6e0d400d120ce40cb60c880c5a0c2c0bfe0bd00bba0ba40b400adc0a780a1409fe099a093608d208a408760849081c07ee07c0079207640737070b06dd06b006820654062705f905cb059d05700544052e0501049d043903d50371030d02e002b202850259022b01fd01cf01a201740146011a00b60088005a002d0000) else (0x2080f407602d8203d01d80d6761379d84be7611f9d8476740ba01f00f0076032015006a740ba03d00f807803b019006a740ba03d00f807803b015006bd80ec05601bf603b019806e080e40520198203901a8066080e406a0298203901b8066080e406e0298203901b80d66a12d9a84a6680b403a00f00700350190092680b403a00f00700350120053a80d404a015ec06e035019f102080c4023c4082031014c101880a4023c4082031016c101880b40230406202d014f102080c405f0406202f008c101880bc0530406202f016cbc25b2f08fcbc2232f085cb815c03e01800bc0540260074b815c06e01f00c005e02a0074b815c06e01f00c005e0260075e02b013803e5a12996847e5a11d968446580ac01e00c005a02a0120032580ac03600f006002d0150092580ac03600c005a02a0120032580ac03600f006002d0150032580ac03600f005a02a0120032580ac03600f006002d0120033680f405a025c405a02b006f602d015802ef01680ac017d80bc05a02b948446500a803400e00600290130092500a803400e00600290130022500a803400e00600290120023380bc04e007ce02f014809ef014809c00fb80bc052027,0xda60d780d4a0d340d1e0d080cf20c8e0c2a0bc60b980b6a0b3c0b0e0ae00ab20a840a560a400a2a09c609620934090708d908ab087d084f082107f307c507970769073b0725070f06f906e3067f061b05b7058a0574055e0548053204ce046a040603a2033e02da02ac027f0252022501f801e2017e011a00b60088005a002d0000)) else (if page < 3 then (0x71028813c023840a204f008d102781240234409e04d008f1028813c09b840a204f026d3c29b4f097d3c25b4f08fd3c2234e03701780a004f025011801d4e06701b80bc050027812801dbc09e04b023d3425f4d096d3423f4d08ed342234d085d3019806c02e014009a04a0065b026812c0173c09a04b005db02781340979e0c7027811f1c0ce047003e3815c08e007c7027811c00f8e067024811f1c0ae049023d1422b4109dd0426f4109ad0425f41096d042534108fd0423b41088d0010004101f00f0070030010608104062021c102080e40438204101c80c70408203d010e0810407a031c102080f40738204101f80870408203f018e0810407e03dfe04101f807ff810407e02f8203f017807ff810407e0378203f01b807e080fc06e02ffe04101f80ee080fc07601f8203f01d80be080fc076037fa04101e80b6080f405a01d8203d01a8076080f406a02d,0xa6f0a410a1309e509b70989095b0945092f0919090308ed0889082507f707e107cb07b5079f07890773070f06e106b306850656062705f805c9059a056b0555053f0529051304fd04e704d104bb04a5048f042b03fc03cd039e036f0340031102e202b302840256022801fa01cc019e01700142011400e600b8008a005c002e0000) else (0xfe06f02780bff81bc0ce04fde06b02780bff81bc0d604fe206f02780bff81c40de02ffe071037813f881bc0ce04fe206f035813fe81b409a02de206d02680b7e81c40da02dfa0710368137881b40d602dfa07103681afc81c40d2029f2071034819ec6103b0853ec214db08506c212fb084b6c2129b0847ec211db08446c008003081780b80580280082c00e004001840bc05c02c0082c00e004001840bc05c0280082c00e004001840bc0580280082c00e004001840b80580280082f816c09e01ffe06102f807f0817c09e01ffe06102f815f0817c0b601ffe06102f816f0817c0b604ffa05d0268077e81840ba01dc205d0268077e81840ba04dfa05d02d8076e816c09a01dfa05d02d8137081740b601dfa06102e816f081740b604dad84b6b40da03d01780b805b025006bc81840b2019c20590248067c81840b2049c205902b8067c81840b2057c205902b8126a614ba98516a6103e206102880478814409a011c20510268047881840a204d,0xb740b460b180aea0abc0a8e0a600a320a0409d609a8097a094c091e08f008c2089408660850083a0824080e07f807e207cc07b607a0078a072606c2065e05fa05960568053a050c04de04b004820454042603f803ca039c036e0340031202e402b602880272020e01e001b201840156012800fa00e400ce00b8008a005c002e0000))) else (if page < 6 then (if page < 5 then (0x6b82dc13e097b704f826412f600a0048823811808800868028012208e0460220021a00b004882381180880086802c014009104602200219c09e048023c1140860076702b812008f045021801d9c0ae04f023c1140860076782bc13e08fcf057824411f5e09f048823efe17dbf85c6fe161bf853efe141bf84b6fe11fbf8446fc0fe04001fc0f407602f00fafc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fbf81ec0de05fbe85c6fa161be8536fa141be84eefa135be84b6fa11fbe8476fa111be03f010007d03d01d00d803cbe03f010007d03d01d00b803cbe03f010007d03d01b00b803cbe03f010007d03a01b00b803cfe07b02d80eff81ec0d605bfa07b02d80eff81f40f603bfe07d03d816ff81f40f606bbc8586f00f804001e40ec0740340163f81dc0ae037fe077033815ff81e40ee057fe07903b819fe81e40ea035b88586e214db88506e212fb884b6e2129b8847ee2111b803c010007103701b00d0050b803c010007103701b00d0030b803c010007103701b00a0030b803c010007103701a00a0030b803c010007103601a00a0030,0xcd30ca40c750c1f0bc90b730b1d0ac70a710a1b09ec09bd098e09780962094c09360920090a08f408de087a081607b20784076e07580742072c0716070006ea06d406be06a8064405e0057c051804ea04bc048e04600432040403ee038a035c032e030002d202a4028e02780262024c02360220020a01f40190012c00c800640000) else (0x1f20c105c82df041720b704ce082e416e0a9be05c02dc1640a604b00dbd817c0b805b82c812c036f605f02e016e0a604b00dbc816c0b40598288124032bb05b82d4167e20c10588247c41820b1054e082c4152091f106082c415b820b10568247041620ad054f883041620afc105882bc123820b105782a7041620af056f702f81600af055029805ddc0be05802bc15408e0177702f81600af053023805dde0af053823efc15e0a7047d782ac14e08fec05e02b41540a404600b3b01780b0056829011802cba05702b01560a204500abac1760af055f582ec15a0abeb05782b4157760af05682aee01600a90530290110028e805c02c01520a404400a3a41720a9053f4839c1520a7e705b82bc14fce0af054829edc15e0a9053f0028413c09c04c0240041c20c1050826704142099048f0830414209dc10508274123820a104e82670414209f048e0828413e09dde05f028013e09a04b007b7817c0a004f826811c01ede05f028013e096047007afc13e09b047ef827c136097dc050027413409404600737017809d04d025011801cdc05e028013a09404600736813c09c04d824811401ada05d0270136092045006b6c17609f04ddd827c13a09bd805c028013209604a0222e014009904b0250110018d8050026412c09404400636017009904b0250110018d805c028013209404400635816c09e04b824810c016,0xfdd0fae0f7f0f500efa0ea40e4e0df80dc90d9a0d6b0d3c0d0d0cde0caf0c800c510c220bf30b9d0b470af10ac20a930a640a0e09b809620933090408d508a6085007fa07cb079c076d073e070f06b9068a065b062c05fd05ce059f0570051a04c4046e043f041003ba0364030e02b802620233020401ae0158010200ac00560000)) else (if page < 7 then (0x6f836c19e09fe106f833c13ff80e006e83681a80cc02e7003741b40d406602700b9fa0e106e8277e41c20d904cfc83641ae099f0070034419c0cc0640143801a20ce0660320120050f006883381980c80480143c41c20d1048f8834419e091f1070834419fdc0de068033c19408e02777837c19e04fcf063823c09fde0cf063813fbc1be0cf063ef833c19604fcf065831c09fbe0cf065831f7c1a20cf027e8833c18e04fdf068833c18fd60db067832f9c1ae0cf063c001820be05e02e01600a0808304142041808304162041c105882840830106082e4083820b90508107041720b1020c041820bd020e082f4142041c105e82c4083820bd05c81070417e0a1020e082fc162041c105f82f4083820bf05b827f0417e0bb04ffe830417a09dfd06082f415b820bd0568277f41820bd05ae082f416a09dc105e82d415bfa0c105e82ef0417a0bb04ee082f41760adc105e82ec16b7c0bc05d82c815409a01d7d02f81780bb0590268075f40be05e02ec15409a01d5d82cc15609bfb05e82ec1377a0bb055826ef41760b304dfc8304172099f906082e4153820b90548267e41820b905ae082e416a0a9,0xd4b0d1c0ced0c970c410c120be30bb40b5e0b080ab20a830a540a2509cf09a009710942091308e408b508860857082807f907ca079b0744071406e406b506850656062705f705c80599056a053b050c04dd04ae047f0450042103f203c3039403650336030702d802a9025301fd01a701780149011a00eb00bc008d005e002f0000) else (if page < 8 then (0x5580aea40534e027a1010cf807e7403b3601b9900ccb805e440231e00f85002c041fc0fc07c03c01c00808083c41c20c18083e41c20c18083e41e20c18083f41c20c18083f41e20c18083f41f20c18083fc1c20c18083fc1e20c18083fc1f20c18083fc1fa0c18003fc1f40f6077037817d0007f83d81dc0de05f01fa000fd07d03d01b80bc03e4001fa0fa076037017807c8083f41ea0dd8083f41f60f5fe07e03ec1e40da05d01ebfc1f60db05dff83ec1d60bbfd07d83ac177fe0fd07d83ae000f907b03d01d00d803c7c83d81e80e806c02e00f10007c83d81d00d805c01e3e41ea0e905cc041f20f5074ff83dc1ce0d7ff07c83dc1affe0f907b839e000f107703b01d00d00384001e20ee07603a0160070f107703b01d00d005801c2000f107703b01a00b00384041e20e9068f883b41d20d1f107783a41a3fc0f0077839819c0ae0377f83bc1d60aff107783ac15ff80f007683901980ac0367e83c41da0adfd07683ac15be20ed07582b7f41e20ed075fd03b81d80eb06502a80d5f00f007483981c80c80347c03a41cc0e406402a00d1f20f107482a6020e106e8346020e106f8377f81c00df06d035813c05e,0xd870d720d5d0d480d330d1e0d090cf40cdf0cca0cb50ca00c8b0c340c040bd40ba40b740b440b140ae40ab40a840a5409fd09a6094f08f808c808980842081307e407b50786072f06d906820653062305f405c50596053f04e80492043b040b03dc03ad0357032802f902a302740245021601e70191013b00e500b6008600560000) else (0x1380850398073c013808503800727010a06500e70027010a06000e54027010a02800e4e021404601c9e04e021403c01cfe04c02140fc018fc04c02140f8018f804c02140f0018f304c0214031300850398063c013008503800626010a06500c70026010a06000c67026010a04e00c5b026010a03600c57026010a02e00c54026010a02800c4c02140460189e04c021403c0189c04c0214038018fe04281f8027e6085009f802140e001385032804f8010a060009e7021409c0139e04280780273808500e004e6010a018009e5831c18204b02381079e0cee7813b8e0c6e3811b820c0e08103fc0fffa07dfb03dfc81e7d40ebe6073f1038f781bfb40dbd606be9034f081877c0bfba05ddb02dec81675c0afa2051bf01fde80f6ec07772039b3019d880c6bc05f5a02d,0x949091a08de08af08730837080807cc07900754071806e906ba067e064f061305d7059b055f052304f404b8047c044d042b03fc03da03ab037c034d031e02ef02a60290027a0264024e02380222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000))))) else (if page < 13 then (if page < 11 then (if page < 10 then (0xfe07982140fdfc08503f01cff01e608503e7c03cc10a078fe07802140fc070fc07802140f8070f807802140f0070fe04281f80cbf808503e0197cc10a065f004281c00cbfc0e004281f80c1f80e004281f00c1f00e004281e00c1e60e004281838010a07303078038010a0700307002140ca060fe06702140fc04ef806702140f004ece04281cc09de00ce04281c009d9c085032813bf817408503f00ebcc17408501d5d02140ca03afe05b02140fc036f305b021406d6c08503280dad010a06501a7f02b810a07e0175702140ca02efe05602140fc02cfc05602140f802cf30560214059e00ac04281c00595808503280b38015808503000b3f815008503f00a3c015008503800a2a010a0650147f02140fc023f3042808fc010a070011f002140c0023ce04281380476c08501b008eb810a02e011d40214050023fe04f02140fc01efc04f02140f801ef804f02140f001e9e04281cc03de009e04281c003d3c085032807b8013c085030007b3813c085027007ae813c08501d007ad813c08501b007ab813c085017007ab013c085016007a7810a02300f7f027010a07e00e79827010a01c,0xd2c0cfd0cce0c9f0c700c340bf80bbc0b8d0b5e0b3c0b0d0ad10a950a590a2a09fb09bf09900954091808e908ad087e0842081307e407a80779074a071b06df06b006740638060905cd059e0562052604ea04bb048c046a043b040c03dd03ae037f0350031402d8029c026d0231020201c6018a014e011200d6009a006b002f0000) else (0x4580ac0165e62e888a6f3174ef217462805400a2e916f4447740b76223888144022b785a710fdbc2d4dba2d3c3c09e00f5a82c98876d41656d3164e1c04e0072ca15fc433648aff0c02600315f8ad2213848124012ad0555a002000809fc4eb9d44d79ac4c39844af95c499136cd80ec036498242c84238c7022ec5c22389765c06e01722310ce19107e0f10244a32803400a10207ebfa0f87e01e6f983b711fc7c0be01f76c3a3e8871a2398e0170038e306ee2338c8164032dd86c22318c0160030d8069ba60ce738192e4830f110c400a001061c2fbbe85cf730b4ed215fd7c20d83011800cfe07e02140fc07cfe07c02140fc078fc07c02140f8078,0x7eb07c707a2078a0772074e0729070406e006bb06a3068b06670642062a061205ee05c905b1058d05680544052c050804f004d804c004a80483045f0447042f041703f203ce03b6039e03790355033d0326030f02eb02c702b0028c02680244022001fc01d801c101aa0193016f014b0134011d010600ef00d800b40078003c0000)) else (if page < 12 then (0xed4755139f6a3abce40f20397563a089c7ab1d0faa1cfc4e3d50e833803c00e1d08e5a26be8472fe8072b135f40396f3e395cd40ea03572e38c899f961c5c4cfcb0e33ca8e2f3303980cdc60e06265e2c701132f16381cc80e40327023768987811bbf801bb6600700183771b644b7bb8db72d03680b5b68d8a257db46c7db06c59581ac056d8c6b112aca80d402a6b034d893f581a77571a6e4e067013b4e1a1c49b260330099a20ce6249920190048cbc64bcb8649c9463511de4a31be4831ac740ba01d63631088df1b188f1a18863605b00db11183f1018363405a00d30717e445f838bf7830bf31702b805d7e8bca22dbf45e7bf05e5,0x7c4079f07870763073e0726070106e906c506a006880663064b0633060f05ea05c505ad05950571054c0527050f04eb04c604ae04960472044d0435041103ec03d403bc03980373034f032a031202fa02d602b1028d02680244022c021401ef01d701bf019b0176015e01460122010a00f200ce00a9009100790055003000180000) else (0x34819c08f9404bd40cbb40cba40cb6203901a80cc06401173011eb033e5011eb032e7032fb02d806ed812c037ec0b604bba05b00dfb02e816fb815c02f5c08e017ee057023f702f815ef815c08f640ae017ee05902bd902b811ea407202d01580a8012e6013b6013e605bae013e6057da04d006dd02680376814409b3409600dda04d025d2819406a02d013009600ab2049004e902c81264811c013a4092047b2049023d1024811e8806402a0130090004ca04dca0499a049cc0475808e5011e6013d804ea0139601b005d601b005d600d005ec01a00b8e017003ce009003dc0120079f81fc07ef2477f9f01f807cefc76b9e01f0078,0x7ae078d077907650751073d06f306df06cb06b706a3068f066e064d062c060b05ea05c905a80587056605450524050304e2049804840470045c04480434041303f203d103b0038f0338031702f602d502b40293027202280214020001ec01d901c601b301a0018e017c015b013b011b00fc00db00bb009c00780060003c00240000))) else (if page < 15 then (if page < 14 then (0x77f13ef6b13cf57139f43138f2f135cff140c08044012005001800927092038e057e381fc0fa07b03901900ac0540260088024004fc07c03d41e40e406a7602c015a0aa05202339c1c6ce865fce465df3059fd83cfdc1e7ea0f3fb07582afbc1d60abfb07783afb41d60abfb07683afa41ce0a7f207503981c80a2f3075f9839fac1cfbe0db04dfd837c1b7be0dd06deb831c12fee0d7063ef835c12fee0df06bef835c18fb20d7063ef83641afe40da06b0350125e60dbf306bed835f6819c0cc0658228095cc0d6064031c10c046e5042ea82173410b92085a5042ca82163410b12085a3042c982162c10b0e085e6033f6073ee073ea073f606b025f7033811f7819c08fdc0de067,0x847082f081707ff07e707cf07b7076d073c06a4065b061205fc05e405cc05b705a2058d057805560534051204f004ce04ac0470045b04460431040f03ed03cb03a9038703650343032102ff02dd02a1028c02770262021901d001bb01a60191017c01670152013d0128011300fe00e900d400c000ac009800840063004200210000) else (0x12e057019c08e03e01800bc01d3603980f80700370134a015006802080dc06002901300924e073813ae008003881b80ca0309702b80dc03e01800bc04724071c19e067fe06f033c7013805c02080ec04001f00e8032e007903881b80d806702080c26a13301bc09e02fba0260060828410a05d02d8137300d805c0278134094041016808002200e00649a0ce042813c009d60da06702b015609d04d824411e085015003a2e09603f41d60ca042819408203c0168030017fa0f107703ac1d00c10584b00d803c01800b404800b8b01fa0eb06082c010a02cdb06702140091403a014c08502080c405be20c1050024411c085f107703a019c0c1058028010a05102701367007703a01820b004281cc0da04d016c200b0050021409e00f005ce010007703a016006d02680b7041780bb05782b410a02cdb05e028013a08500e60827012006102e016009e041018008003a01400880380191a07042000be05d82c014003900cff83c81de0e4067828a000ff07703901bc0d705f02ec1451708b03820fa05d8268074031008cd426603f81bc09fc706b833f7c19e08f8003fc1e60cf05f013e020ff06e83681a80cc060f982f81700b704b77033c1820be05782a81230007f83ac1bc0db06782fb7813c01fec0be05c02dc164096f205d02d01660a20497903bc1c80cf057828bf41dc0eb06502ec15a0aa8003f41f40f407602f22e07702f81600a604700ba000e106f03601a00a08003c41d80e806802c3f810007f03701840bc05702800f804001799838e0d7027ef835c13f6004001840bc0580280082c008003081780b805001055400500180091603ac1780b0052023005910048013c06002000880300111002800c00400110070032fc0fe04001fc0f407602780fb8e067027dc01e008003e81c40dc05002080b65a12b01fc0be04ff2627f,0x14fd1499144f13de13ba1370131912e812c7125611f211b4114e10b710790fe20f490ef30e9c0e440e150dbd0d740cea0c6b0c130bae0b580b0f0a5109df0996092508b308750852083007e6078f075306fd06a60685063c05f305aa0554050a04b20468041e03940363034102ea02930261020901a5014e00ea00c7005600180000)) else (if page < 16 then (0x16484335a04239204777904538d046f83045f88046ba184937e045ba702e00f0066032010007d03c81c40dc0500186ec357ec71396c7079ec71097e02000fa07403881b80d005c02080b73c1820ad05002140217401fa0e1060828010a01cd88085d8c673042dd004f021403dc107f83b81bc0be05a02cc15e085f405e02e016a0858b038210107f82140599c085039016809f9e0b0050021402110028010406002d00e804401d0a07b02f813c03f0007f83e81bc0be04281fb8183f810a07e0396ee36281680ada6810be40e70670216e802f01740a004f02140391602f016008501d80bc057e20e106082c010a010f00560214082031008d782b4154090042c7813c07f027810403e01a008803a000ff07d03b81bc0beb803c010007f03881b009e041008f1c1f80f2073033c10a07cfc05d02000fe07d036017007c03c01d80a8035f80f007683a810bf80dd06d027010be60ce042c802140219cc4d426612d09582fc14e04281fc0dc061027810407c00e8601700a004281e40c2059cea085e84719035019bc81c20df06a033c12555025c0ae03700f806002f01680a401c004aa804f017803c0093509984b42560a701fc0f6077028013c01d3509984b42560bf03f810007f02780f806fe40df06a033c13e092f207883bc1c80cf0514b4256030817c09ffe0f206f835019e092e083fc1f40f607703780fd10028013c09a030016808003e0118802400a0030014808002200e003cb815c03e01800bc04600e880240092047018008002200e,0x1171115911411129111110f910e110c910b110990fff0fe70fcf0fb70f9f0f220ed90e800e680e430e110da00d640d190cdd0ca10c3d0c010baa0b6b0b390b210af20a990a4109f809af0973090208b8084707f00759071d06e106bf069d05dc0584056c053a04f1046404250399030d02c4027b023d01f4019d012c00bb00640000) else (if page < 17 then (0xe383a810b1602f01740b00570214059740b404280f405b1402fc14c0850145f82d815c0a7042df82b813e08501cdf82d413e085d8e569042813b39821409dc7079039c10b8e0b6054029c10bc707982162c08003f41f40eb06e0214059d041e40f004281c3f41e20ad042f98214069fa0f305e02140e206d035c4008e0300100044018007ac04e01b00b803c01800b405402000e8068019e60bc042816c03a01bfd079837013a085f3067821406202de002170410a081020eee36283cff810a07e02779038010a06002755408802400a003001680a404001100700122807c83c418208501442811404a01d80b403400e006002fe41b00c1050026410bb00ce050025810a06a02781040780300100074030012008c001c20dc06b831c14155009e0110078013f41f20c105a8216aa0440120050018008003a0190088038009ac0ce042c001f80f907883b81ce0d006082140e1c707e02140f9f80ce04281f2000ff07e83ec19e0be042de02e814009e04e8216f01600ad0550217f01ea0f205a0216f01700b50590217c81740b605982176817409e04d8216f014009d04d0217c01d20e605402179816c0ae05382178189c41e40e70724281567c0be03f010007a03a017008202daa802f008803c00910028010406002d00e804400ffa0f207883ac1a00cf05802176381680ad74013808500e6c7132871c1e40cfdde261db625bd3a24fd1224dd8e257,0x104c10290fd10f950f570f1b0edf0eb00e7e0e590e290ded0dca0d650d260cf70cd50c7f0c280b910b480b0c0ad00aba0a8b0a660a3709fb096e092308b2086907ab0761072206e60659063705b90589055a050304ba047e0442040603ca038e0352031602da029b0286021401d50171010e00e900b7007800600048003000180000) else (0x75637789301c80cc035019ae802fc15e0850185f8214023b1caa811e04f017807c02000f807401c004fe042817c09e01f,0x183012a00eb00c9003c0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1093 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<4981 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i else 0x40000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000001000000000000000000000000440000000000000000000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4982 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4982 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4982 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4982 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4982 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4982 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4982 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4982 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4982 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4982 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4982 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4982 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4982 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4982 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4982 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<4982 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<4982 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 5, refAt (1088+i.val)<4982 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1093) : refAt i<4982 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_9 : i<576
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
        · by_cases he7_8 : i<512
          · have h := seedPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · have h := seedPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
  · by_cases he9_13 : i<832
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
    · by_cases he13_15 : i<960
      · by_cases he13_14 : i<896
        · have h := seedPg13 ⟨i-832,by omega⟩
          rw [show 832+(i-832)=i by omega] at h
          exact h
        · have h := seedPg14 ⟨i-896,by omega⟩
          rw [show 896+(i-896)=i by omega] at h
          exact h
      · by_cases he15_16 : i<1024
        · have h := seedPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
        · by_cases he16_17 : i<1088
          · have h := seedPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · have h := seedPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<4982, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1093) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4982, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1093
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f0094c214c025304370094c10d4025306950094c1a4c025304090094c0c04025302fb0094c0af40253058f0094c1654025302db0094c0ffc025302c90094c1674025301090094c034c025300f70094c1f64025302a30094c0fcc052100f78429803de086e00f7821a803de10a200f78035803de008a00f78097803de028200f2804bc2224012f06e5004bc1694012f059f004bc165c012f0591004bc1624012f07ef004bc1a9c012f0697004bc1e9c012f07c1004bc1b3c012f069b004bc1a7c012f070f004bc100c012f0581004bc1fe4012f0579004bc1fcc012f07f7004bc1fec012f0837004bc10fc012f06e9004bc10ec012f06b9004bc1afc012f004f004bc214c012f0437004bc10d4012f0699004bc04b4012f011f004bc0324012f00c7004bc032c012f07a5004bc15dc012f027b004bc09d4012f03eb004bc09a4012f07d9004bc0a4c012f0097007bc0e6401ef02db007bc1d5c01ef02c1007bc1b6c01ef02c9007bc0e8c01ef0301007bc0c1401ef02fb007bc0f4401ef059d007bc1efc01ef058f007bc165401ef0045007bc034c01ef0069007bc03dc025300610094c0194025308810094c00c408c1009784448025e0dca009782d28025e0b3e009782cb8025e0b22009782c48025e0fde009783538025e0d2e009783d38025e0f82009783678025e0d360097834f8025e0e1e009784298025e086a009780648025e086e009780658025e0526009783dd8025e0f4a0097834c8025e04f6009781348025e0b02009783fc8025e018e009782bb8025e0af2009781f48025e0eb20097834e8025e0d4a009783518025e07f6009781688025e05aa0097815a8025e012e01298406804a6052a0129820c804a60252029d815e80a760ebe037a8149c10fc052706e90149c20dc052707a70149c1f0c052705b30149c1fac052705cd0149c1a9c052704eb0149c1354052708650149c174c052707190149c17a4052705e102eb404a60d360129834c804a6111201298372804a60b4a012982cf804a60b2e012982c8804a60b12012983f7804a60d4e0129834b804a60f4e012983e0804a60d9e0129834f804a60e1e01298429804a6086a01298064804a60f4a0129813a804a60822012982c0804a60ff201298063804a60aee01298027804a6086e01298350804a60d46012981a5804a6057e012981c2804a607460370804bc1a6c012f0699004bc2224012f06e5004bc1694012f059f004bc165c012f0591004bc1624012f07ef004bc1a9c012f0697004bc1e9c012f07c1004bc1b3c012f069f004bc1c3c012f0853004bc10d4012f00c9004bc1e94012f027b004bc0fac012f00c7004bc0fa4012f0759004bc1a54012f0693004bc0fd4012f00970094c03ec025303f30149403ee081600fb8444803ee0dca00fb82d2803ee0b3e00fb82cb803ee0b2200fb82c4803ee0b0200fb83fc803ee0aee00fb8353803ee0d2e00fb83d3803ee0f8200fb8367803ee009e00fb8429803ee086e00fb834f803ee0d3200fb834a803ee0d4a00fb818b803ee062600fb8203803ee05e600fb81df803ee060200fb83ea803ee069600fb815f803ee076606ec804bc2224012f06e5004bc1694012f059f004bc1fdc012f0595004bc165c012f0591004bc1624012f0581004bc15e4012f07d9004bc1fe4012f0853004bc10d4012f00c7004bc15dc012f0437004bc04a4012f011f004bc04b4012f07f3004bc1fec012f07a7004bc2094012f059d004bc0114012f00fb004bc01a4012f00d3004bc163c012f03010413401a6111200698372801a60b4a006982cf801a60b2e006982c8801a60b12006982c0801a60af2006983ec801a60ff6006982ce801a6008a00698429801a6086e0069821a801a6024a0069808f801a6025a0069841b801a6087e00698374801a608760069835c801a60d7e00698209801a60d4a0069840c801a60b72006983e1801a601e600698078801a6012e00698217801a600d2029d82d880a760b6e029d82dd80a76101e029d811980a760f1204da8034c1a3400d308890034c1b9400d305a50034c167c00d305970034c164400d305890034c160400d305790034c1f6400d300450034c0fd400d308530034c10d400d307cb0034c1f4400d300610034c198400d3006903b7403ee111200fb8372803ee0b4a00fb82cf803ee0b2e00fb82c8803ee0b1200fb82c0803ee0af200fb83ec803ee106e00fb821f803ee0dd200fb821d803ee0d8200fb835b803ee0d3a00fb834c803ee01ee00fb807d80a7600c2029d803280a760efa029d801880a76050e029d823080a76037e07d08027c214c009f04370027c10d4009f069f0027c1a6c009f06990027c1a5c009f06a70027c0cc4009f03330027c0cd4009f08850027c1e94009f07cf0027c09ec009f07a70027c1f04009f06cf0027c2224009f06e50027c1694009f059f0027c165c009f05910027c1624009f07f50027c1604009f07ef0027c1fe4009f070f0027c013c053b00c7014ec02fc053b0879014ec0b4c0b0d004f84298013e086e004f821a8013e0666004f81988013e0d4e004f834b8013e066a004f84428013e0f9e004f83d38013e0f82004f83678013e0d36004f834f8013e1112004f83728013e0b4a004f82cf8013e0b2e004f82c88013e0b12004f83f78013e0e1e004f82008013e0b02004f83fc8013e0af2004f83fa8013e0fe6004f83fb8013e0ff6004f834c8013e0f4a004f813d8013e07d6004f82078013e10a2004f83498013e0d22004f84438013e04de004f82c38013e065e004f81968013e10e6004f843a8013e053a004f843b8013e0b2a004f82ce8013e0b1e004f843d8013e1042004f843c8013e0102004f83de8013e01a6004f803f8013e101a004f805a8013e0276004f805e8013e01f2004f80978013e014a004f8027803ca111306a70444c1a5c111307a70444c1f04111306cf0444c10841113043f0444c1ba4111303e90444c1a8c111307db0444c21bc111305c10444c1fa4111307650444c1c1c111305c70444c1bec1111) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x70f007dc214c01f70435007dc041401f70399007dc025c01f70581007dc15e401f707f3007dc1fdc01f707fb007dc20dc01f7043f007dc1ba401f7043b007dc1b0401f706b7007dc013c01f70437007dc1a7401f70699007dc1a9401f703fd007dc0e1c01f70129007dc0a2c01f7034b007dc0b0401f703dd007dc0f5c01f703a3007dc0f9401f703fb007dc0ad401f70833007dc1bb401f70595007dc1f5401f7058f007dc037c01f7029d007dc1f6401f70113007dc01ac01f702d1007dc004401f7013f007dc0fcc01f70045007dc167401f702c9007d40b460d3602d1834c80b4604ea07a4814ec214c053b0435014ec037c053b0105014ec0fd4053b0837014ec10fc053b06e9014ec10ec053b06b9014ec1b04053b004f014ec10dc053b03f7014ec0a8c053b029f014ec0fcc053b03eb014ec09a4053b07a5014ec0044053b0075014ec04fc053b0115014ec136c053b0503014ec13a4053b0471014ec06bc053b002b014ec06640e8d013f81fa804fe0f4e013f8429804fe086e013f821a804fe10a2013f8097804fe0266013f809f80a7600b6029d83be80a760352029d80d780a760fa2084a8094c0fd4025304030094c2224025306e50094c16940253059f0094c165c025305910094c1624025305810094c15e4025307f30094c1fdc025307fb0094c20dc0253043f0094c1ba40253043b0094c1ae4025306c10094c1a9c025306970094c1e9c025307c10094c1b3c025303e90094c1d640253) (ReplayFast.packedGroup 1 0x7dc222401f706e5007dc169401f7059f007dc165c01f70591007dc162401f707ef007dc1a9c01f70697007dc1e9c01f707c1007dc1b3c01f7069b007dc1a7c01f7))))
def a0 : List (Nat × Nat) := [(39,0x17e085), (52,0x4e81dc0ce05d027810a03201880b403a00e), (75,0x3381780b0057828010a031), (123,0x2e810a03e01e00ec07003201800a803e01d), (125,0x1e20e906702f01600af054828010a01d), (159,0x1c00ce04281f407c03c01c00dc060026010007403400c), (329,0x78033810a070), (360,0xd0058028010a010), (1092,0x19cc19c085)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2db821f80b6e0dd202db821d80b6e0d8202db835f80b6e009e02db834a80b6e084602db836980b6e0daa02db817980b6e05b602f782ca80bde05ee032d815a80cb60e52032d82bb80cb60816032d803f80cb60626032d804d80cb607e6032d80548016a062f0853018bc10d4062f0075018bc0044062f0889018bc1b94062f05a5018bc167c062f0597018bc1fcc062f058f018bc10fc062f06e9018bc20cc062f0301018bc0414062f0437018bc0d0c062f07f7018bc1fec062f0837018bc10ec062f06b9018bc1b04062f06bf018bc1a9c062f0697018bc1e9c062f07c1018bc1b3c062f004f018bc2144062f03e7018bc0a4c062f0433018bc0e6c062f07d7018bc07a4062f0789018bc1cac062f02d5018bc0f04062f0595018bc1674062f0109018bc037c025d0303842980c0e086e0303821a80c0e06860303844480c0e0dca030382d280c0e0b3e030382cb80c0e0b22030382c480c0e0fde0303835380c0e0d2e030383d380c0e0f820303836780c0e0d360303834f80c0e0e1e0303820080c0e0b02030382bc80c0e106e0303821f80c0e0dd20303821d80c0e0d6e0303835f80c0e0872030381f480c0e0eb20303842880c0e0d2a0303821680c0e07c2030381dc80c0e07c6030381ed80c0e05260303821580c0e05f60303841980c0e02520303816880c0e03d20303808380c0e053a0303800880c0e00ea030381fa80c0e06020303811a80c0e047a0303811f80c0e04860303842e80c0e00ae0303802d80c0e01360303804f80c0e0c320303830f80c0e0c2a030382ab80c0e0ae20303838880c0e0ae6030382aa80c0e0ad6030382ac80c0e0ac6055c8180c1e9c060303e90180c1a8c060301b10180c06bc060305ad0180c1d94109500fb804b803ee111200fb8372803ee0b4a00fb82cf803ee0b2e00fb82c8803ee0b1200fb83f7803ee0d4e00fb834b803ee0f4e00fb83e0803ee0d9e00fb834d803ee0d3e00fb8387803ee0b0200fb82bc803ee0fe600fb83fb803ee087e00fb8374803ee07d200fb83ac803ee009e00fb8429803ee086e00fb8350803ee0d3200fb8351803ee083e00fb807d80c06103e030181c580c060526030181fe80c06060e030181a580c060582030181d980c0607c6030181ea80c0607b60301815a80c060faa0301841980c060b2a030182c780c0603d20301809480c06053a0301817d80c0605a20301817980c060362030180d780c060b5a030183b28212a05f706a1017dc1a8c05f7041101b840bce10a602f3821a80bce01be02f3821f80bce0dd202f3841980bce020e02f3844480bce0dca02f382d280bce0b3e02f382cb80bce0b2202f382c480bce0b0202f382bc80bce106e02f3821d80bce0d7202f3836080bce009e02f3821b80bce10a202f381f480bce0d4602f3800880bce00ea02f3816a80bce025e02f3808a80bce022602f3826d80bce09fa02f383ec80bce053e02f383b280bce0fa202f381f580bce0b5a02f380a881d9a05ab03f5016ac100405ab0133016ac04e405ab0249016ac015c05ab009b016ac03540469029d834e80a760d36029d814a82032025306a50094c1a8c0253041901bd403ee111200fb8372803ee0b4a00fb82cf803ee0b2e00fb82c8803ee0b1200fb82c0803ee0af200fb81f4803ee0eb200fb8429803ee086e00fb834e803ee0d3600fb8352803ee0d4600fb807d804a6101a0129814a804a608320129809480a7607ba029d81f280dea025306a70094c1a5c025307a70094c1f04025306cf0094c0e64025304270094c100c025308890094c1b94025305a50094c167c025307f70094c1fec0253043f0094c1ba40253043b0094c013c025308530094c10dc025304350094c0d2c025302d30094c16540253029d0094c0b6c025302c90094c1674025306d50094c04240253012901d240b4e083e02d3842980b4e086e02d3835080b4e0d4e02d3817f80b4e05f603888094c2224025306e50094c16940253059f0094c165c025307f30094c1e9c025307c10094c013c025308530094c10dc0253034b0094c0af40253058f0094c03ec025306a70094c1a5c025306cf0094c0e64025307f70094c10fc025306e90094c10ec025305950094c0a74025102bd820f80af610a602bd821b80af60d4202bd835380af6060202bd818180e22053b02bd0435404a6111201298372804a60b4a012982cf804a60b2e012982c8804a60b12012983f7804a60d4e0129834b804a60f4e012983e0804a60d9e0129834d804a60d3e01298387804a610a60129821a804a6020201298208804a6009e0129821b804a6069601298204804a60b02012982bc804a6101a01298410804a607e60129834e804a6052a0129820c804a6012e01298200804a60806012983fa804a60ff60129841b804a6087e01298374804a608760129835c804a60d820129835b804a60d7e012981f4804a60eb201298428804a60d420129834c804a60d4601298390804a605b6012981f5804a607fe0129836d804a60592012983b1804a607a2012982ce804a60f4a012981b7804a601a6012983ef804a601e601298419804a6028201298097804a600f201298143804a608c201298238804a60eca012983d6804a603da05ac807dc1a9c01f70697007dc1e9c01f707c1007dc1b3c01f70399007dc109c01f7041f007dc025c01f70889007dc1b9401f705a5007dc167c01f70597007dc164401f70589007dc1fbc01f7069b007dc1a7c01f7070f007dc100c01f70581007dc15e401f707f5007dc1fcc01f707f7007dc1fec01f7043f007dc1ba401f7043b007dc20dc01f703e9007dc1d6401f7004f007dc214c01f70437007dc10d401f706a1007dc1a8c01f703f5007dc041401f700fb0094c0e24025303e10094c0d2c025304090094c0bfc025303030094c0ed4025305950094c21ac0253058f0094c1c84025302db0094c0ffc025306d50094c1b6c025302c90094c0e94025307230094c1674025304110094c1ea4025301090094c034c0253083f0094c03dc0253036f0094c09a40fb1) (ReplayFast.packedGroup 3 0x6a7016dc1a9405b707a7016dc1bb405b707d5016dc10fc05b706e9016dc20cc05b70301016dc222405b706e5016dc169405b7059f016dc165c05b70591016dc162405b707ef016dc1a5c05b707c1016dc1b3c05b7069b016dc1a7c05b7070f016dc1a8405b706a3016dc0fb405b70317016dc109c05b70399016dc0f5c05b702db0179c0e9c05e7041101b740b6e10a602db821a80b6e00ea02db844480b6e0dca02db82d280b6e0b3e02db82cb80b6e0b2202db82c480b6e0fde02db835380b6e0d2e02db83d380b6e0f8202db836780b6e0d3602db834f80b6e0e1e02db800880b6e0fe602db82c780b6e020a02db81fa80b6e012e02db820080b6e080602db82c080b6e0ff202db83fb80b6e106e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x57803f8015e01ca0057804d8015e025e005780548015e02360057802b80bce00560470816dc214c05b70437016dc10d405b70343016dc025c05b700fb016dc0c0c05b7) (ReplayFast.packedGroup 0 0x5784298015e086a005780358015e020a005781fa8015e08020057821b8015e10a2))))
def a1 : List (Nat × Nat) := [(43,0x14007f026010a06c02e00d406002d014807c03a00c), (125,0x3a419c0bc05802bc140085), (148,0xfc07003741b4085), (334,0xba00dc05e028010a01c), (350,0xe907302e416a085), (361,0xe907302e416e085), (362,0x14107e02000fa06c02e00f006a030016808003a00c), (365,0x4041f80e006702f01600af050021403a011), (381,0xf0070034419c085), (384,0x1c00ce04281f40ba01d), (385,0x10107c83a019c0bc058028010a030)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5781ef8015e0dda005783ea8015e0b1e0057803f8015e087e005783748015e1066005781f28015e0526005780f48015e020e005781ec8015e106e0057821d8015e0d820057834c8015e0d3a0057835b8015e0516005782bc8015e07d2005783518015e02ca005783b28015e0056005782d68015e05a2005781c28015e053a0057800b8015a02cb043f00b2c1ba402cb083300b2c1a9c02cb069700b2c1e9c02cb07c100b2c1b3c02cb042100b2c214c02cb043700b2c10d402cb085100b2c1a9402cb081900b2c16e402cb07c300b2c16c402cb04d700b2c134c02cb084d00b2c136402cb05b700b2c17ec02cb05d300b2c078402cb021b00b2c16ec02cb06fb00b2c1f8c02cb05c100b2c17dc02cb077100b2c171c02cb079d00b2c17640b9d00298444800a60dca002982d2800a60b3e002982cb800a60b22002982c4800a60b02002983fc800a601f600298429800a6086e0029821a800a6068600298179800a607fa0029804b800a606060029841b800a6087e00298374800a6087600298360800a60d320029834e800a60d6e00298145800a60fde00298353800a60d2e002983d3800a60f8200298367800a60d360029834f800a60e1e002982bc800a60fe6002981f4800a60eb200298428800a600520165814e805960832016580948059607ba016581e48059605260165817d805960faa01658168805960b1e016580808059600fe01658072805960056016582308059610960165826c8059600f20165800180596030e016580f0805960332016580448059603a201c08015c0a4c005704010015c10fc005706e90015c10e4005708530015c10dc005704350015c2144005703e90015c1a8c005707650015c05fc005705ad0015c0054005701eb0015c026c005702110015c0584005702050015c059402ad002981f4800a60d4600298015800a6005202398054808e60eca023982d6808e6034e023980d6808e609c207d08054c20dc015304130054c1e9c015306a50054c2064015305b90054c1f0c015305b10054c212c015305b70054c068c0153080f02dd400ae10a6002b821b800ae07a6002b81eb800ae05b6002b817d80b42005308890014c1b94005305a50014c167c005305970014c1644005305890014c1fbc005306a70014c1a5c005307a70014c1f04005306cf0014c1a6c0053069f0014c1c3c005308530014c10d4005301050014c1604005307f90014c03ec005304370014c0d0c005302f30014c025c005303030014c20dc0053043f0014c1ba40053043b0014c1b04005306990014c1a74005306b70014c0a2c005303e90014c1a8c005302f70014c02a40053002b0014c0f74005302930014c0bec005301eb0014c0b44005305ad0014c1d940053084d0014c11840053084b0014c03a4005301870014c00a4037b085300dec10dc037b043500dec2144037b006b00dec046c037b01bd011cc04bc047301d700e2400ae0cf2002b8429800ae086a002b8082800ae1112002b8372800ae0b4a002b82cf800ae0b2e002b83f9800ae106e002b8209800ae087e002b8374800ae0f4e002b821b800ae10a2002b840c800ae07d2002b8352800ae0d46002b8353800ae1066002b8376800ae03da002b83ea800ae0b5a002b82c7800ae0eca002b803f800ae01ca002b8252800ae09ae002b8224800ae109a002b8230800ae09b2002b8377800ae00560239810d808e60472024581228035a05ef0889017bc1b9405ef05a5017bc167c05ef0597017bc164405ef0589017bc1fbc05ef06a7017bc1a5c05ef07a7017bc1f0405ef06cf017bc1a6c05ef069f017bc1c3c05ef0853017bc10d405ef0105017bc160405ef07f9017bc03ec05ef02f3017bc20dc05ef043f017bc1ba405ef043b017bc1b0405ef0699017bc1a7405ef06b7017bc0a2c05ef0097017bc10dc05ef0851017bc0fa405ef06a3017bc005c05ef0011017bc16b405ef07a5017bc0b4405ef0765017bc09ec05ef0269017bc104405ef048f017bc213405ef0461017bc212c05ef006b017bc046c05ef00e9017bc06f405ef012f017bc075c038900a98444802a60dca00a982d2802a60b3e00a982cb802a60b2200a982c4802a60fde00a98353802a60d2e00a983d3802a60f8200a98367802a60d3600a9834f802a60e1e00a98429802a6086a00a98082802a60b0200a983fc802a601f600a9821b802a6068600a98179802a6012e00a98181802a6106e00a9821f802a60dd200a9821d802a60d8200a9834c802a60d3a00a9835b802a6051600a982bc802a60fe600a98352802a600ae00a982c7802a60faa00a98376802a607ba00a981e3802a6052600a9817d802a605a200a9803a802a6005200a9817b802a6026600a8817bc0fd405ef0889017bc1b9405ef05a5017bc1fec05ef06a7017bc1a5c05ef07a7017bc1f0405ef06cf017bc013c05ef0853017bc10d405ef076f017bc016c05ef059d017bc0fcc05ef02c90189402a607da00a98200802a610a600a9821b802a6086a00a98428802a60d2e00a9802e802a6015202f7804d80bde0c3e02f782b880bde0ae602f782b580bde0ac602f783ff80bde0ab602f7807480bde000602f7809780bde0e1a02f7808d82132005308530014c10d4005300750014c0fb4005301050014c0fd4005308890014c1b94005305a50014c167c005305970014c1644005305890014c1604005305790014c20dc0053043f0014c1ba40053043b0014c1ae4005306c10014c013c005307d90014c0a7c005302a30014c0fac005303f30014c016c0053005d0014c1f3400530029017bc05fc05ef000302304015e10a60057821a8015e020a005781fa8015e0802005784448015e0dca005782d28015e0b3e005782cb8015e0b22005782c48015e0b02005782bc8015e106e0057821f8015e0dd20057821d8015e0d72005783608015e009e0057803f8015e01360057809c8015e01520057802b80bde0fb202f7814f80bde054602f7813480bde07e602f783d280bde00ea005a8179c1a7c05e706990179c0afc0aed) (ReplayFast.packedGroup 3 0x7d08014c2224005306e50014c16940053059f0014c165c005305910014c1624005305810014c15e4005308370014c104c0053043f0014c1ba4005308530014c10dc005306a50014c2064005305b90014c1f0c005303e90014c1a8c00530029002bc0f7c00af0833002bc015c02cb041900b2c0a7402cb01b100b2c06a402cb05ad00b2c203c02cb076500b2c16ec02cb05b702d84015e1112005783728015e0b4a005782cf8015e0b2e005782c88015e0b12005783f78015e0d4e0057834b8015e0f4e005783e08015e0d9e0057834d8015e0d3e005783878015e0b02005783fc8015e01f6005784298015e086e0057821a8015e0686005781798015e0fe60057804b8015e0606005783528015e0052))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5782bc8015e087e005783748015e08760057841b8015e07d2005783518015e08320057841f8015e053a005780548015e0eca005782d68015e034e005780d68015e09c2) (ReplayFast.packedGroup 0 0x5784448015e0dca005782d28015e0b3e005782cb8015e0b22005782c48015e0b02))))
def a2 : List (Nat × Nat) := [(20,0x40419c0bc05802bc140085), (21,0x1e00ce042817009e03c01800b4048011), (43,0x2000ce05e028010a05d), (84,0x1c00ce042817409c01d), (222,0x38010a07f03081700a003c01c00c003e01d), (377,0x4500e805c02c010a028)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6e90078c10ec01e306b70078c00a401e306b90078c059401e3071f0078c104401e3083f0078c1a8c01e303e90078c1d9401e305ad0078c015c01e300fb0078c222401e306e50078c169401e3059f0078c165c01e305910078c162401e307ef0078c1a9c01e306970078c1e9c01e307c10078c1b3c01e3069b0078c1a7c01e3070f0078c100c01e307fb0078c1afc01e307590078c013c01e308530078c10dc01e304350078c214401e306930078c1a4401e301750078c109c01e303990078c0ea401e301b30078c0dac01e304230078c1b4c01e306d50078c20cc01e307a90078c0f4401e302d90078c041c01e308210078c0fac01e303f30078c09cc01e3028d0078c167401e300f100d4c1f440353015100d4c08bc0353015700d4c092c046d00f18429803c6086e00f1821a803c610a200f18346803c60d1e00f1827e803c6046e00f18087803c6048e00f080bac20dc02eb043f00bac1ba402eb043b00bac1adc02eb002900bac1ae402eb016500bac1c7c02eb041100bac20fc02eb06a700bac1a8c02eb03e900bac1d9402eb05ad00bac18a402eb05d300bac10e402eb014900bac1c1c02eb005700bac222402eb06e500bac169402eb059f00bac165c02eb059100bac162402eb07ef00bac1a5c02eb07a700bac1f0402eb06cf00bac1a6c02eb069f00bac1c3c02eb058100bac15e402eb042100bac104c02eb085300bac10dc02eb043500bac214402eb07dd00bac1a8402eb069900bac1a5402eb029300bac0db402eb01eb00bac0fb402eb027b00bac09a402eb03eb00bac1f6402eb017300bac192402eb068d00bac19cc02eb064d00bac1a2402eb07c500bac15c402eb055700bac173c02eb057300bac176402eb056b00bac1e7402eb056300bac17dc02eb055d00bac17f402eb055900bac180c02eb055500bac1bfc02eb071100bac054c02eb015700bac057402eb024b00bac205c02eb07df00bac0ddc02eb010500bac01ac02eb0043002d405ce087e01738374805ce106e0173838c805ce0f86017382d9805ce0fd6017382e6805ce0d4e01738351805ce07d2017383b2805ce0b5a01738314805ce0ba6017382eb805ce0bc2017382f4805ce0be60173821d805ce0d720173835f805ce0f4e01738027805ce0bf6017383e8805ce0bfe017380a8805ce037e01738301805ce02ae01738303805ce02e601758380805d602ce01758212805d603e6017581e78182202cb06a700b2c1a8c02cb03e900b2c1d9402cb05ad00b2c18a402cb05d300b2c10fc02cb06e900b2c1c1c02cb002900b2c03ec02cb088900b2c1b9402cb05a500b2c167c02cb059700b2c164402cb058900b2c1fbc02cb069700b2c1e9c02cb07c100b2c1b3c02cb069b00b2c1a7c02cb070f00b2c160402cb057900b2c108402cb075900b2c1f0c02cb05b300b2c1fac02cb01a900b2c0a7402cb012900b2c06cc02cb02fb00b2c0b4402cb001500b2c059402eb05cb00bac138402eb05d100bac17ec02eb05d900bac1bec02eb05f703ce4059610a60165821a805960d4e0165834b805960f4e016583e0805960d9e0165807d805960052016581f4805960eb201658444805960dca016582d2805960b3e016582cb805960b22016582c4805960b02016582bc8059603520165814e805960252016580d98059605f6016581688059600fa01658351805960eca016582d680596087e016583748059608760165821c8059602920165802b805960fde0165834d805960d3e01658387805960d2a016580ba805960fa201658339805960c9a016582b8805960aae016582b9805960ad6016582b1805960aba016582ac805960aaa0165838880596107a016580a9805920367042700d9c0e640367038f01d4405d60d46017581f4805d60eca017582d6805d602ea01b3821f806ce0dd201b3841b806ce0e3201b383e1806ce0b6601b383f5806ce0b9a01b38353806ce0c5201b382e9806ce0bae01b382f0806ce0bd201b3834b806ce0f4e01b383e0806ce0d9e01b38429806ce086e01b3821a806ce10a201b38324806ce02a201b380d9807060bf601c180e2807060df601c180ec807060bf201c180ab8070603d601c183a6807060732029280d4c1a9c035306a300d4c0fa40353076500d4c16b40353062900d4c174c0353043f00d4c1ba40353070700d4c00a40353005700d4c2224035306e500d4c16940353059f00d4c165c0353059100d4c1624035307ef00d4c1a5c035307a700d4c1f04035306cf00d4c1a6c0353069f00d4c1c3c0353058100d4c15e40353083700d4c10ec035306b900d4c1b040353042100d4c013c0353085300d4c10dc0353043500d4c2144035307c300d4c16cc035307eb00d4c1f74035305bf00d4c0fd40353010500d4c005c035301a900e0c1924038305fb00e0c1bec038305f700e0c1e74038305d900e0c173c038305d100e0c171c038305c900e0c172c038305c300e0c1e340383007700e0c05d4038301c500e0c07340383005b00e0c0fcc0383004700e0c0a8c0fb101a98351806a607d201a983b2806a60b5a01a98444806a60dca01a982d2806a60b3e01a982cb806a60b2201a982c4806a60fde01a98353806a60d2e01a983d3806a60f8201a98367806a60d3601a9834f806a60e1e01a9800b806a610a601a9821a806a6020a01a98314806a60ba601a9821f806a60dd201a9821d806a6087201a980a4806a60e0e01a98014806a600ae01a9807d806a60b0201a982bc806a6084201a9841b806a6082601a9821b806a610a201a983ee806a60d2a01a983e2806a60fa201a982e7806a60ce601a98326806a60d1201a98270806a60bb201a982b8806a60aae01a9803b806a602ea01a983ce806a60ae601a9837c806a60ad601a982b1806a60aba01a982ac806a60aaa01a983fe806a60e2201a980a9806a60e9e01a980b2806a6073201a983af806a60ea201a98419806a6046a01a981258055a02cb06a300b2c0fa402cb076500b2c16b402cb085300b2c10d402cb029300b2c0bec02cb01eb00b2c1d9c05a1) (ReplayFast.packedGroup 3 0x83300b3c0e5c02cf027b00b3c09a402cf055500b3c0fcc02cf010700b3c0fac02cf07d900b3c20b402cf02c900b3c059c02df07d100b7c19cc02df064d00b7c15c402df055700b7c15cc02df055900b7c15ac02df056302ae4059e07d2016783ac8059e0d26016783518059e0d56016782008059e1112016783728059e0b4a016782cf8059e0b2e016782c88059e0b12016782c08059e0af2016783538059e0d2e016783d38059e0f82016783678059e08420167834a8059e0c96016780df8059e0aae016782ac8059e0aba016782b18059e0ad6016782b98059e0ae2016783108059e0c3e016780518059e033a016780b78059e0336016780b3805d6085e0175821280e3201e308370078c10fc01e3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8370078c10fc01e306e90078c10ec01e306b90078c1adc01e304390078c214c01e304370078c10d401e303e90078c1a6401e306950078c1a8c01e307650078c052401e305ad0078c059401e3071f0078c104401e300f100b3c005c02cf063d00b3c190c02cf001500b3c003c02cf080d00b3c1f7c02cf07a500b3c1eec02cf071100b3c208402cf) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x59f0078c165c01e305910078c162401e307ef0078c1a9c01e306970078c1e9c01e307c10078c1b3c01e3069b0078c1a7c01e3070f0078c100401e305810078c15e401e3) (ReplayFast.packedGroup 0 0x1e300290078c015c01e300970078c222401e306e50078c169401e3))))))
def a3 : List (Nat × Nat) := [(120,0x3381780b0057828010a04f), (185,0x80033810a07203881b00b8050027807c01c00c), (217,0x4001fa0f107583a01600af)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ed0034c20c400d303250034c163c00d307fb0034c0c7c00d3059d0034c1fdc00d304350034c0cdc00d308370034c10fc00d306e90034c10ec00d306c10034c1afc00d3004f0034c1e9c00d306950034c1a5c00d307290034c1cac00d305950034c034c00d300df0034c042400d305910034c162400d305810034c15e400d3032b0034c203400d306a70034c1f0400d306cf0034c0e6400d3040d0034c214400d3069b0034c1a6400d307a50034c09ec00d302690034c0fac00d307d90034c011400d3006b0034c016c00d301330034c03d400d3006900974054e0052015383518054e028e015382d68054e1112015383728054e0b4a015382cf8054e0b2e015382c88054e0b12015382c08054e0af2015381f48054e0eb2015384298054e086e0153834e8054e0d360153834c8054e002e0153800a8054e101a015383d28054e0f76015381958054e063a0153813d8054e04d2015380948054e1046029880a3c1a9c028f069700a3c1e9c028f07c100a3c1b3c028f042100a3c10fc028f06e900a3c10e4028f043b00a3c1a94028f081900a3c16e4028f07c300a3c0fa4028f06a100a3c1d94028f05b100a3c135c028f04d300a3c2014028f05b700a3c17ec028f05d300a3c16bc028f05bb00a3c1bec028f07f100a3c1704028f05f700a3c16a4028f05c700a3c051c02a705cf00a9c1e740bb1009d842980276086e009d821a802760052009d819e80276106e009d8209802760f4e009d8352802761032009d82dc802760f86009d81f4802760d46009d8353802760c52009d82e98027601aa009d804e8054e02ae015380a68054e0b620153826b8054e0b6e015382fd8054e0b760153837d8054e10e2015384078054e0bee015382aa8054e02aa0153804a81c42029b088900a6c1b94029b05a500a6c167c029b059700a6c1644029b058900a6c1604029b057900a6c10fc029b06e900a6c10e4029b043b00a6c0fa4029b069700a6c1a54029b014900a6c0544029b015300a6c1f44029b071100a6c19cc029b064d00a6c1554029b057100a6c155c029b057300a6c1564029b056b00a6c158c0ab9009d8353802760d2e009d83d3802760f82009d8367802760732009d841b80276087e009d8374802760876009d8360802760d32009d834e802760d6e009d842980276086a009d821b802760052009d819b802760516009d8206802761112009d8372802760b4a009d82cf802760b2e009d82c8802760b12009d82c0802760af2009d821c8027610a2009d834d8027602b6009d80ec8027602c2009d804b802760ae2009d82b9802760ad6009d82b1802760ffe009d82ad8027601e2009d83d2802760f76009d813d8027604d2009d83ec8027600da009d807d802760292009d804e805360fa2014d82708053603760712807dc20dc01f70413007dc1e9c01f70853007dc10dc01f70435007dc214401f706a5007dc206401f705b9007dc1f0c01f705b1007dc212c01f705b7007dc1c4c01f705bb007dc06dc101d00f18200803c6080600f18027803c610a600f1821a803c6019200f1803c803c6013e00f18385803c607fe00f181f580b6201ab0837006ac10fc01ab06e9006ac10ec01ab06b9006ac1adc01ab07a7006ac104401ab071f006ac0b4401ab0179006ac060c1095009d834a802760c96009d82ab80276106e009d821f802760dd2009d821d802760d82009d834c802760d3a009d835b8027610a6009d821a80276086e009d801480276066e009d814580276081a009d8444802760dca009d82d2802760b3e009d82cb802760b22009d82c4802760b02009d83fc802760af2009d83fb8027607d2009d834f802760d36009d834b8027602be009d80b080276012e009d82b8802760ae6009d82b5802760ac6009d82ae802760ffe009d82ac802760ab6009d82aa802760e22009d802c80276025a009d808f802760192009d8063802760f4a009d82bb8027604f6009d8134802760582009d815a8027607d6009d83ec802760b2a009d80258027600620064804bc1004012f0621004bc187c013900958353802560d2e009583d3802560f82009583678025608420095821f802560dd20095821c80256087600958352802561032009582dc802560f86009580a480256029a009582d8802560f3a009582db802560bb2009582dd802560b9e009582e38170200b3040d002cc058400b30401002cc027c00b3009b002cc092c00b3015d002cc222400b306e5002cc169400b3059f002cc165c00b30591002cc162400b30581002cc15e400b307f3002cc1fec00b3043f002cc1ba400b30853002cc10dc00b30435002cc214400b30095002cc185400b3059d002cc0c7c00b3031d002cc0c6400b30833002cc08d400b3080d002cc0164012f00d502c7400a6111200298372800a60b4a002982cf800a60b2e002982c8800a60b12002983f7800a6106e0029821f800a60dd20029821d800a60d720029835f800a60d4e0029834b800a60f4e002983e0800a60d9e00298210800a6087200298209800a6009e00298429800a6086e0029821a800a610a200298352800a61032002982dc800a60f86002981f4800a60d420029834f800a60d3600298351800a60e1e0029804b800a601f600298014803c600ae00f18078805960b620165826b8059609a601658402805960b6e016582fd805960ba6016582dd805960df6016582e08059610e201658407805960bee016582e3805960aaa016582e7805960bb2016582ef805960f3a016582f4805960cfe016580a3805960d06016580a6805960be6016582fc805960b5201658388805960bfe016583f8805960c06016582d7805960c0e016582d6805960e02016580078059602aa016580b28059e084e016781cc8059e0752016780d98059e0ea6016783a68059e0da6016784198059e02ae016781e88059e020e016781258059e0c1201678115808da02cb085300b2c10dc02cb043500b2c214402cb06a300b2c0a4c02cb01eb00b2c081c02cb021700b2c055c02cb041100b2c061405a1) (ReplayFast.packedGroup 3 0x698206801a6111200698372801a60b4a006982cf801a60b2e006982c8801a60b12006982c0801a60af2006983f9801a60fee006983fd801a6106e0069821f801a60dd20069821d801a60d7200698360801a60d7e006983d3801a6009e00698428801a60d2e0069834a801a6013a006980f6801a610620069818f801a6065600698192801a60b3a00698406801a60b1e00698394801a60e56006982ca801a602120069806f801a600d200f58064803d600ea00f58097803d6026200f58099803d60f9a00f583b7803d607d600f5814f81f6200d308890034c1b9400d305a50034c167c00d305970034c1fcc00d300290034c214c00d304370034c1a8c00d301470034c16b400d301530034c027400d3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf5821d803d6106e00f5820c803d6107e00f5804e803d6106200f58195803d6101a00f58054803d6034e00f580d6803d609c207d0804ec1a8c013b0147004ec16b4013b07a7004ec06ac013b01a5004ec212c013b04e103e8401a602a600698429801a6086e0069821a801a600520069819e801a60d46006980a3801a60b5a0069806a801a6066e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xf5821a803d6067a00f58351803d6028e00f582d6803d6111200f58372803d60b4a00f582cf803d60b2e00f582c8803d60b1200f582c0803d60af200f5821f803d60dd2) (ReplayFast.packedGroup 0 0xf58429803d6086e))))))
def a4 : List (Nat × Nat) := [(20,0x19c0bc05802bc140085), (44,0x29a0ce05e82140d805c01800b401800b), (52,0x7883381600af05002140b802d), (74,0x742132833810a007), (75,0x25806c01e00b404600c), (78,0xe006702140fa05d), (106,0x40019c0b005002140a204d), (120,0x12c08803b81600af04281b00a003c016806402200c), (122,0xce05e828010a05d), (125,0x160070033810a05c028013804001f), (163,0x93419c085), (166,0xce042813c09a04b)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d836c801b6074a006d81b7801b607da006d813d801b607d6006d8137801b607ee006d8151801b607e602908034c214c00d304350034c222400d306e50034c169400d3059f0034c165c00d307f30034c164400d305890034c1fbc00d306a70034c1a5c00d307a70034c1f0400d306cf0034c1a6c00d3069f0034c1c3c00d304370034c15fc00d303210034c163c00d307f70034c0cdc00d308370034c10fc00d306e90034c10ec00d306c10034c1afc00d3004f0034c1a5400d3031b0034c1ca400d3072b0034c165400d300df0034c0cf400d303e90034c1d6400d3075b0034c0c9c00d307a90034c20fc00d307f50034c00a400d305870034c1fec00d3059d0034c042c00d305810034c15e400d3080d0034c20a400d306a30034c051c00d305ad0034c035400d308330034c03d400d3040d0034c214400d302930034c0bec00d301e70034c031400d302d10034c05bc00d300750097400a6111200298372800a60b4a002982cf800a60b2e002982c8800a60b12002983f7800a6087e00298374800a6087600298353800a60d2e002983d3800a60f8200298367800a6106e002981f4800a60eb200298429800a6086e0029821a800a60d3e0029834d800a60d3200298014801a6067a00698034801b60afe006d83ad801b6058a006d8193801b60f6e006d8375801b60f52006d81f6801b604ea006d81c8801b6107e02fa8034c00a400d300f50034c214c00d304370034c10d400d3033d0034c1a8c00d301470034c16b400d300d50034c20dc00d3043f0034c1ba400d3043b0034c1b0400d306990034c1a7400d306b70034c0cdc00d3028b0034c103400d306290034c222400d306e50034c169400d3059f0034c165c00d305910034c162400d305810034c15e400d307f30034c1fdc00d307fb0034c1afc00d306a70034c1a5c00d307a70034c1f0400d306cf0034c108400d304390034c013c00d308510034c0fa400d3069b0034c1a5400d300690036c0a4c00db00cb0036c07ac00db051d0036c057c00db00fb0036c0c7400db03230036c167400db058f0036c20a400db07290036c1cac00db05950036c042400db00df0036c034c00db052b0036c149400db05210036c059c00db07a50036c09ec00db02690036c0fac00db07d90036c03b400db000f0036c05bc00db012f0036c01b402e7046100b9c116402e7044300b9c11a402e7070700b9c052402e7067500b9c07740de5016f821f805be0dd2016f8419805be0526016f841b805be0876016f835c805be0d6e016f835f805be009e016f8429805be086e016f821a805be10a2016f810a805be0492016f8102805be0402016f811b805be046a016f8212805be083e016f8217805be045a016f810d805be0776016f81e88140a01db08890076c1b9401db05a50076c167c01db05970076c164401db05890076c160401db05790076c1f6401db08530076c10d401db01090076c10fc01db06e90076c20cc01db06a30076c051c01db05ad0076c07ac01db00cb0076c100401db04370076c214401db016f0076c01b401db00310076c04bc01db01350076c04e401db02490076c019401db009f0076c03b4046d016f8230805be08d2017280b3c214c02cf043700b3c10d402cf085100b3c154c02cf06f500b3c154402cf054f00b3c153402cf054b00b3c1a8c02cf014700b3c16b402cf029300b3c07ac02cf040100b3c1a9c02cf039700b3c151c02cf054900b3c151402cf054300b3c150402cf083700b3c10fc02cf06e900b3c10ec02cf06b900b3c1adc02cf03e900b3c1d6402cf06a100b3c1a6c02cf03ed00b3c005402cf036d00b3c141c02cf071f00b3c14d402cf050900b3c04a402cf050b00b3c14f402cf050d00b3c14fc02cf050f00b3c14ec02cf051100b3c14e402cf053700b3c14cc02cf053100b3c14bc02cf052d00b3c14a402cf052700b3c148c02cf051f00b3c146c02cf051900b3c145c02cf051500b3c144c02cf007900b3c01f408c500fb8351803ee028e00fb82d6803ee052600fb80f5803ee10a600fb821a803ee019600fb807a803ee086e00fb819e803ee01aa00fb8206803ee111200fb8372803ee0b4a00fb82cf803ee0b2e00fb82c8803ee0b1200fb82c0803ee0af200fb841b803ee087e00fb8374803ee087600fb835c803ee0d8200fb81f4803ee0eb200fb8027803ee101a00fb83d4803ee002e00fb841f803ee05f600fb8168803ee00ea00fb807d8059e0fb20167814f8059e0546016781f58059e07e6016783e68059e00ba005a807dc214c01f70435007dc01d401f706a3007dc051c01f705ad007dc005c01f706a5007dc206401f705b9007dc1f0c01f703e9007dc03ec02cf07cd00b3c204c02cf078700b3c006402cf05b100b3c1c4402cf05b700b3c155402cf087102dd403ee0d4600fb80a3803ee0b5a00fb80ad803ee039600fb80ab803ee029a00fa80b2c1a4c02cb069100b2c0fac04e5015f84298057e086a015f80148057e01ea015f80348057e0526015f80658057e086e015f819e8057e0d46015f80a38057e0b5a015f806a8057e066e015f82068057e1112015f83728057e0b4a015f82cf8057e0b2e015f82c88057e0b12015f82c08057e0af2015f83f98057e0fee015f83fd8057e106e015f821f8057e0dd2015f821d8057e0d82015f835f8057e0f4e015f80278057e10a2015f834d8057e0d32015f834b8057e0d2a015f818f8057e0656015f81928057e0b3a015f84068057e0b1e015f83948057e002e015f83958057e0b2a015f80848057e01be015f80a98057e0f4a015f813d8057e04d2015f83ec8057e00d6015f83b78057e0266012e80a9c1a8c02a7014700a9c16b402a7088900a9c1b9402a705a500a9c167c02a7059700a9c164402a7058900a9c160402a7057900a9c203402a7001700a9c20dc02a7043f00a9c1ba402a7043b00a9c1ae402a706c100a9c013c02a7085300a9c10dc02a7043500a9c214402a7007500a9c04bc02a7013100a9c04cc02a707cd00a9c1dbc02a703eb00a9c0a7c0fb1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x107003fc222400ff06e5003fc169400ff059f003fc165c00ff0591003fc1fd400ff0587003fc02fc00ff006d003fc162400ff0581003fc1fe400ff0579003fc1fcc00ff07f7003fc20dc00ff043f003fc1ba400ff043b003fc1b0400ff06bf003fc1a9c00ff0697003fc1e9c00ff07c1003fc1b3c00ff0421003fc0fa400ff0759003fc013c00ff0695003fc1a4c00ff080d003fc0a4400ff0017003fc0c3400ff0319003fc0c3c00ff030b003fc163c00ff072b003fc165400ff0111003fc037c00ff007f0076c0e3401db03a10076c0bcc01db00810076c04fc01db00770076c01cc08c5007f8429801fe086a007f8088801fe017e007f8200801fe084a007f81cf801fe05e6007f803f803b6010200ed804d803b6017a00b08036c10fc00db06e90036c10e400db043b0036c0fa400db07590036c214c00db04370036c10d400db06a30036c1a4c00db04410355401a6005200698351801a6028e006982d6801a6111200698372801a60b4a006982cf801a60b2e006982c8801a60b12006983f7801a6106e0069821f801a60dd20069821d801a60d7200698360801a60d4e0069834b801a60f4e006983e0801a60d9e006981f4801a60eb200698027801a610a60069821b801a6086a00698350801a60d3e0069834d801a60d320069834a801a60d2600698348801a60e1e006982bf801a60eb60069819e801a6063600698193801a601aa006983d4801a6107e00698034801b6084e006d81c8801b60dd6) (ReplayFast.packedGroup 1 0x3fc214c00ff0435003fc10dc00ff0337003fc0fcc00ff06a3003fc051c00ff05ad003fc07b400ff))))
def a5 : List (Nat × Nat) := [(20,0xce05802bc140085), (52,0xce058028010a02c), (54,0x338196085), (63,0x1e20e0068833817a0b0057027013609804281f405a00e), (125,0xfc078033817a0b0050027010a02d), (169,0xce050027010a05c02800f807803b01c00c005a011), (178,0xce04f024011e085)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7b802e801ee07d6007b8137801ee106e007b821f801ee0dd2007b821d801ee0d72007b8360801ee009e007b81fb801ee0546007b81f9801ee0d36007b834c801ee00e6007b81f6801ee04ea007b81b5801ee0d4e007b834b801ee0f4e007b83e0801ee0d9e007b802d801ee071e007b8218801ee00d2007b81f4801ee0eb2007b8429801ee086e007b8352801ee0d46007b81a5801ee00ae007b803d80296051a00a581df8029606f203ca803dc102400f706a7003dc1a5c00f707a7003dc1f0400f706cf003dc0e3c00f70853003dc10d400f70889003dc1b9400f705a5003dc167c00f70597003dc164400f707f5003dc161c00f700bf003dc100400f7006d003dc1a8c00f70147003dc16b400f70629003dc174c00f70589003dc160400f70579003dc1fbc00f707fb003dc10dc00f70851003dc0fa400f70695003dc1a4c00f7059d003dc042c00f707bd003dc03fc00f702cb003dc027400f7012f003dc01ec014b00f90052c0294014f00f30053c003c014f06230053c1a3c014f061d0053c15c4014f05fb0053c155c014f05730053c1bec014f056b0053c17dc014f05630053c0254014f055d0053c1c44014f055902aa401ee0d4e007b834b801ee0f4e007b83e0801ee0d9e007b81c7801ee1112007b8372801ee0b4a007b82cf801ee0b2e007b82c8801ee0fea007b82c3801ee00da007b82c4801ee0b02007b83fc801ee0af2007b83fb801ee0842007b8429801ee086e007b821a801ee0f06007b8059801ee016a007b82b8801ee084a007b82b9801ee0ebe007b81c6801ee0ad6007b8169801ee077a007b82b1801ee0b2a007b83ff801ee0102007b82bb801ee060a007b82ad801ee00f600a784258029e03fe04e88052c214c014b04350052c2224014b06e50052c1694014b07fb0052c1674014b00ff0052c1004014b06a70052c1a8c014b01470052c16b4014b06290052c174c014b059f0052c165c014b05910052c1624014b05810052c15e4014b07a70052c0fa4014b06970052c1a54014b06930052c02dc014b00bd0052c03e4014b00a50053c027c014f00f30053c187c014f063b0053c1a3c014f061d0053c15c4014f08450053c17ec014f05570053c15cc014f06fb0053c15ac014f05f70053c158c014f00950053c1574014f07110053c15640aa9009d8210802760276009d80a0802760166009d807780276084a009d821780e3200bb06a7002ec1a5c00bb07a7002ec1f0400bb06cf002ec016c00bb038f002ec1a8c00bb0147002ec16b400bb00d5002ec214c00bb0435002ec222400bb06e5002ec169400bb059f002ec165c00bb0591002ec1fd400bb0029002ec161c00bb0069002ec02fc00bb0589002ec160400bb0579002ec1fcc00bb0837002ec10fc00bb06e9002ec10ec00bb06b9002ec1b0400bb004f002ec10dc00bb0851002ec1a8400bb0755002ec01fc00bb07a5002ec1f6400bb0015002ec045c00bb001b002ec01bc00bb070b002ec04c400bb005d004ec0274014f034b0053c1024014f012f0053c0414014f01010053c1f7c014f058f0053c0dbc014f02bd038e402761112009d8372802760b4a009d82cf802760b2e009d82c8802760b12009d82c0802760af2009d83fd8027610a6009d821b80276086a009d807a80276063e009d8195802760b3a009d83b78203200b706a3002dc051c00b705ad002dc035400b70853002dc10d400b70889002dc1b9400b705a5002dc167c00b70597002dc164400b707f5002dc00a400b70587002dc01a400b700bf002dc100400b70589002dc160400b70579002dc1fcc00b707fb002dc20dc00b7043f002dc1ba400b7043b002dc1ae400b706c1002dc1adc00b706a7002dc1a5c00b707a7002dc1f0400b706cf002dc108400b7004f002dc10dc00b70851002dc1a7400b70699002dc20cc00b70107002dc07b400b7005b004ec0fb4013b0015004ec01cc013b007f004ec1f64013b0117004ec006c013b006f004ec1c2c013b0131004ec029c013b012f004ec027c013b0409004ec0244013b028b004ec0d2c013b059d004ec0c74013b0745004ec2034013b0461004ec110c1081007f81fb80a7a00e706930039c1a4400e703eb01384016e00d2005b83518016e028e005b82d68016e087e005b83748016e1066005b80f68016e10a6005b821a8016e020e005b806a8016e1112005b83728016e0b4a005b82cf8016e0b2e005b82c88016e0fea005b80148016e0b0e005b805f8016e0b12005b82c08016e0af2005b841b8016e0876005b835c8016e0d82005b81f48016e0eb2005b80278016e086e005b84288016e0d36005b834c8016e0d26005b83488016e0f4a005b83dd8016e04f6005b804e8016e0252005b81f58016e04de005b81fb8016e0546005b81f98016e00fe005b81a58016e053a005b82048016e07ea005b800b8016e00e6005b802d804260266010980ae80426047e010980978042602ae0109811b804260232010980a680426085e010983e48136a00e708370039c10fc00e706e90039c10ec00e706c10039c1adc00e708530039c10d400e7069d0039c1a6400e700770039c01cc021302870231403b610a600ed821a803b6020e00ed821b803b610a200ed816a804ba00ff0029003fc1a4400ff0693003fc1a6c00ff0699003fc1e9400ff027b003fc0fac00ff026f003fc20dc00ff043f003fc1ba400ff043b003fc1ae400ff06c1003fc013c00ff03f7003fc0a8c00ff03f3003fc0b4400ff0853003fc10dc00ff07bb003fc01a400ff0435003fc041c00ff0889003fc1b9400ff05a5003fc167c00ff0597003fc164400ff07f5003fc161c00ff00bf003fc162400ff0581003fc1fe400ff07f3003fc1fdc00ff07fb003fc1adc00ff06bf003fc1e9c00ff07c1003fc1a7c00ff069d003fc1a5c00ff0695003fc0cdc00ff028b003fc01fc01db031d0076c0c8c01db059d0076c163c01db07290076c042c01db00910076c1cac01db05950076c207401db00d30076c03cc01db00f90076c02d401db00810076c0b040aed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5a5002ec167c00bb0597002ec164400bb07f5002ec161c00bb07fb002ec167400bb0091002ec0b2c00bb0853002ec10d400bb010b002ec03d400bb0437002ec0cdc00bb040d002ec1a8c00bb0147002ec16b400bb0293002ec07ac00bb00bf002ec01b400bb07f3002ec1fdc00bb0837002ec10fc00bb06e9002ec10ec00bb06c1002ec1afc00bb06a7002ec1e9c00bb07c1002ec1b3c00bb0421002ec013c00bb0851002ec1a5400bb005d0035c0cac00d703230035c20cc00d703970035c163c00d707290035c1cac00d705950035c034c00d700f30035c03e400d702470035c02cc00d702370035c109400d7042f01c6401761112005d8372801760b4a005d82cf801760b2e005d82c8801760fea005d8014801760b0e005d8034801760ff6005d82ce801760122005d807a80176081a005d842980176086a005d805f801760802005d835180176028e005d82d6801760b12005d82c0801760af2005d841b80176087e005d8374801760876005d835c801760d82005d81f4801760eb2005d8027801760d2a005d834980176101a005d814880176002e005d842d8017600d6005d815181f6200b70029002dc20dc00b7043f002dc1ba400b7043b002dc1ae400b706c1002dc0fa400b70759002dc013c00b70853002dc10dc00b70695002dc1a4c00b70691002dc016c00bb005d003dc0fac00f7026f003dc0fdc00f702a3003dc0fcc00f7007b0052c0c7c014b032b0148401ee0052007b8348801ee0d26) (ReplayFast.packedGroup 0 0x2ec1a4c00bb0697002ec01a400bb0401002ec00a400bb0889002ec1b9400bb))))
def a6 : List (Nat × Nat) := [(45,0x2000f106702c0140085), (46,0xf006702f41740b0050021403400e), (57,0xce057024011e085), (63,0x1bc0be050027c12c08e), (78,0x5041d80eb06502e815c0aa01f00f007603001780a803400e), (118,0xfc04281f40d805c01f00e006a030016808003a00c)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1783508005e0d2e001782138005e05da001781748005e05c6001781778005e0aee001782bf8005e0b0e001783d28005e00e6001780f68005e00fe001784188005e0fb20017808b8005e0036001780378005e0e16001780988005e011e0017805c8005e0f06001782b88005e0ae6001782b58005e0ac6001782ae8005e0ffe001782ac8005e0ab6001782aa8005e01d2001780018005e0f32001780978005e084a001780828005e0132001783ef8005e0112001781b78005e083e03aa8004c00a4001306a30004c051c001305ad0004c214c001304370004c01a4001300170004c015c00130009002cc07b400b301eb002cc20c400b30293002cc0f7400b5005783518015e028e005782d68015e0f4e005784298015e086e005782088015e01aa005781688015e02f2005780c28015e0306005784258015e07ca02928014c1a8c005301470014c16b4005308890014c1b94005305a50014c167c005305970014c1644005305890014c1604005305790014c20dc005304130014c214c005304370014c1f74005304190014c03d4005300570014c0a74005301b10014c069c005301ad0014c20c4005307c50014c0f7c0053080902e54005e00d2001783518005e028e001782d68005e1112001783728005e0b4a001782cf8005e0b2e001782c88005e0b12001782c08005e0af2001781f48005e0eb2001784298005e086e0017821a8005e002e0029800a800a600ba00298168800a6067a0029814e800a6070a00298094800a607ba02fa8004c0294001308530004c10d4001308890004c1b94001305a50004c167c001305970004c1644001307f50004c00a4001305870004c01a4001300bf0004c10040013006d0004c1a54001300a70004c155c001306a30004c051c001305ad0004c1624001305810004c15e40013043f0004c1ba4001304390004c10ec001303e90004c1a5c001306930004c055c001301630004c0564001301610004c02d4001301490004c0284001305710004c15cc0013056b0004c158c0013055d0004c1564001305550004c1c44001300930004c016400130009004fc027c016f03f3005bc0414016f0821040640286080200a18310802860c3e00a0805ac214c016b0435005ac2224016b06e5005ac1694016b059f005ac165c016b0591005ac1fd4016b0587005ac02fc016b0401005ac1a9c016b06a3005ac051c016b05ad005ac18a4016b05d3005ac1a5c016b07a7005ac1f04016b06cf005ac1084016b043f005ac1ba4016b0439005ac10dc016b06a5005ac2064016b05b9005ac1f0c016b03e9005ac16c4016b04d7005ac16dc016b05fb005ac16ec016b06fb005ac1704016b0871005ac17dc016b05c7005ac1554016b0095005ac173c016b0711005ac1764016b0093005ac1e74016b009f005ac04740efd006d8353801b60d46006d80a3801b60b5a006d8314801b60ba6006d841b801b60826006d83d3801b60d4a006d840c801b60b72006d83e1801b607d2006d80a6801b60b62006d826b801b60b6e006d82fd801b60b76006d837d801b610e2006d8407801b60bee006d82aa801b6012a006d80aa81c4200bb006d002ec0174016b00a5005ac01a4016b0029005ac1a8c016b0147005ac16b4016b0889005ac1b94016b05a5005ac167c016b0597005ac1644016b0589005ac1604016b0579005ac1a6c016b0699005ac1a4c016b0691005ac005c016b0015005ac2034016b07a5005ac2084016b028d005ac09bc04f500a783258029e0c9a00a783e88112200f70205003dc084c0165006d802e801b600ae006d8351801b6028e006d82d6801b600d2006d802d801b60526006d80f5801b60802006d8444801b60dca006d82d2801b60b3e006d82cb801b60b22006d83fa801b60052006d82c3801b60b12006d82c0801b60af2006d83f7801b60ff6006d841b801b6087e006d8374801b60876006d835c801b60d82006d835f801b60d4e006d834b801b60f4e006d83e0801b60d9e006d81f4801b60eb2006d8027801b610a6006d821b801b6086a006d8428801b60d36006d834c801b60d2a006d8349801b60b3a006d8085801b60f7a006d807f801b60596006d803d801b607ee006d814f801b600d6006d8039801b607e6006d8148801b607da006d813a801b607ea006d817d801b60fbe006d8419801b6072e006d83d6801b600da00a782178029e0dae00a781e780f1200db006d0053c20dc014f043f0053c1ba4014f043b0053c1ae4014f06a70053c1a5c014f07a70053c1f04014f06cf0053c1084014f004f0053c0e34014f07c90053c10940739007b8034801ee10a6007b821a801ee1112007b8372801ee0b4a007b83fd801ee0b3a007b807f801ee0b3e007b82cb801ee0b22007b83fa801ee0052007b82c3801ee0216007b8027801ee086e007b802e801ee0696007b8204801ee00ae007b8351801ee028e007b82d6801ee01aa007b8052801ee017e007b834d801ee0d32007b8349801ee0d22007b8137801ee105a007b80a9801ee04f607a4802ec016c00bb00a5002ec01ec00b900a58444802960dca00a582d2802960b3e00a582cb802960b2200a583fa80296005200a582c3802960b1200a582c0802960af200a5841b80296087e00a5837480296087600a5835c802960d8200a58027802960d3600a5834c8029607d600a5803f802960fb200a5800d8029604f607a4803dc01a400f70853003dc10dc00f7031f003dc0c7401f5005d802d801760d46005d80a3801760b5a005d806a801760052005d8444801760dca005d82d2801760b3e005d82cb801760b22005d82c4801760b02005d82bc801760ff6005d841b80176087e005d8374801760876005d835c801760d82005d835b8017607d2005d83ac80176009e005d842980176086e005d8350801760d3a005d834d801760d32005d8349801760d22005d82ce8017600ba007b81f9801ee00d6007b8137801ee0fb2007b8022801ee101a007b8195801ee0532007b8094801ee0e3e007b81b6801ee07da027a8035c0fdc0545) (ReplayFast.packedGroup 3 0x4f000bc1a84002f069f000bc1a6c002f06a5000bc108c002f063f000bc005c00af0293002bc07ac00af01e7002bc15fc00af02cf002bc20c400af02e7002bc0b7400af06db002bc0b1c00af036d002bc01cc00af0867002bc1c7c00af007f002bc20b406f1001783518005e028e001782d68005e0c7e001782118005e106e0017821f8005e0dd20017821d8005e0d820017834c8005e0d3a0017835b8005e10a60017821a8005e086e001780048005e067e001781458005e068e001782028005e0d2a001780538005e0aae001784448005e0dca001782d28005e0b3e001782cb8005e0b22001782c48005e0b02001783fc8005e0af2001783f78005e0fea0017835c8005e009e001784288005e07d2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x853000bc10d4002f0437000bc0024002f0347000bc0ce4002f0029000bc1a8c002f0147000bc16b4002f0889000bc1b94002f05a5000bc167c002f0597000bc1644002f0589000bc1fbc002f0837000bc10fc002f06e9000bc10ec002f06b9000bc1b04002f06b7000bc1a9c002f0697000bc1e9c002f07c1000bc1b3c002f03e9000bc1d64002f) (ReplayFast.packedGroup 0 0x2f))))
def a7 : List (Nat × Nat) := [(4,0x6702c0140085), (11,0xce05002140da00c), (20,0x67028010a05d), (53,0x1bc0be050027c134096), (54,0x33810a04b), (61,0x7802b810007103701b00a003e01800bc05400e), (80,0x25806c01800b404600c), (83,0x33810a013), (90,0x25c12c06702b810a06c02700b401c00c)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x347003bc0d2400ef0009003bc1f3c00ef0343003bc106c00ef0851003bc1a7400ef0699003bc0df400ef028d003bc0a6c00ef04e3003bc203400ef0077004fc05f4013f0715004fc1054013f0193004fc0a2c08d5009983f3802660fb600998372802660b4a009982cf802660b2e009982c8802660b12009982c0802660af2009983fb802660dc6009983708026610a60099821b80266086a009981a180266067a009980278026602360099808780266022a009983ec80266099e009982ca80266062a0099814d81cca012b06cb004ac1a9c012b04ed004ac174c012b07dd004ac213c012b05cf004ac1764012b06f7004ac178c012b05db004ac177c012b05ef004ac1be4012b0697004ac12ac012b0571004ac1f9c012b07db004ac1b94012b05a5004ac167c012b0597004ac1644012b0589004ac1604012b0579004ac15cc012b056b004ac158c012b07ff004ac1fbc012b0869004ac1ba4012b043d004ac1ac4012b0853004ac10d4012b0437004ac0d1c012b0349004ac0024012b07cf004ac0d0c012b033d004ac2144012b06a5004ac1a8c012b03d3004ac0f5c012b03d5004ac1f4c012b0735004ac0f64012b04fb004ac17c4012b04f9004ac2154012b029d004ac138c012b01e9004ac05fc012b01f1004ac1e84012b076d004ac01d4012b01af004ac0864039100738429801ce086e0073821a801ce10a200738304801ce0e7a00738381801ce021e02548034c10dc00d304350034c020c00d307850034c048401610065842980196086e0065821a8019610a20065834a801960d4a00658359801960b8a0065802e801960c120065808c801960e06006581188095200bb004f002ec1a5c00bb06a7002ec10cc00bb03b1002ec1d0c079d005780fb8015e03f6005784328015e0bd605e4800bc214c002f0435000bc042c002f0117000bc1674002f028d03ec4005610a60015821a80056086e0015819f80056080a0015802780056016200158040800560b2a0015817a8005607de0015813f800560fb20015803780192001f00090007c1a84001f06910007c003c002b06af000ac1b2c002b0869000ac1aa4002b06e9000ac053c0879000f84068003e0e92000f814e8003e0012000f80278003e0d2e000f834a8003e0d4a000f83538003e0d66000f839d8003e069a000f835b8003e0d82000f83748003e0d9e000f821e8003e06c2000f81a98003e06b2000f81af8003e00fe000f838f8003e0f7e000f80948003e058e07248004c013c001308530004c10dc001304350004c0fa4001306a10004c1a7c0013069b0004c1a5c001306a30004c1a9c0013043f0004c1e9c001307c10004c1d64001308370004c2224001306e90004c1b3c001306e50004c10ec001305a50004c1adc001306c10004c1ae40013059f0004c165c001305910004c1624001305810004c1fbc001305790004c051c001305ad0004c0024001f03390007c0d1c001f00570007c005c001f000f000ac1e94002b0015002ec004c00bb057f002ec0a7400bb02e9002ec0b7400bb036d002ec01cc00bb071f002ec01fc00bb0129002ec1efc00bb0393002ec0b1c059d000f83518003e028e000f82d68003e0c86000f84298003e086a000f821b8003e068e000f82028003e0d2a000f80538003e0aae000f84448003e0dca000f82d28003e0b3e000f82cb8003e0b22000f82c48003e0b02000f82bc8003e0fde000f83fa8003e106e000f821f8003e0dd2000f821d8003e0d72000f835f8003e0872000f84288003e07d2000f834b8003e05de000f81738003e05c2000f81498003e0afe000f82c38003e001e005d802c80176040a005d8109801760422005d802d801760292005d8388801760aaa005d82ac801760aba005d82b1801760ad6005d82b9801760ae2005d8310801760c3e005d83ba80176023a00a2802dc1a9c00b706a3002dc051c00b705ad002dc18a400b705d3002dc1e9c00b706a5002dc206400b705b9002dc1f0c00b703e9002dc16c400b704d7002dc16dc00b705fb002dc16ec00b706fb002dc21c400b705f7002dc155400b7009503884015e10a60057821a8015e086e005780048015e068e005783518015e028e005782d68015e106e0057821f8015e0dd20057821d8015e0d720057835b8015e0f4e005782088015e0e3e005780148015e0f4a005781778015e0526005780bb8015e0302084a8014c1a8c005301470014c16b4005307a70014c05e40053018304254005e002e0029841b800a6087e00298374800a6087600298360800a60d320029834e800a60d6e00298429800a6086a0029821b800a600120029819f800a6051600298202800a60052005780368015e0d46005780a38015e0b5a005784448015e0dca005782d28015e0b3e005782cb8015e0b22005782c48015e0b02005782bc8015e0fde005783fa8015e0d72005780278015e02ae005780ad8015e02c60057810b8015e02c20057802b8016e05d2005b81718016e05de005b82bf8016e0b0e005b83d28016e00e6005b803f8016e0fb2005b800d8016e00de005b83c3802d200af0853002bc10d400af0437002bc0d1c00af0405002bc222400af06e5002bc169400af059f002bc165c00af0591002bc162400af0581002bc1fe400af0579002bc1fbc00af07f5002bc20dc00af043f002bc1ba400af043b002bc1ae400af06bf002bc214400af0697002bc0a4c00af0205002bc080400af0057002dc15fc00b700a1002dc15c400b70573002dc15ac00b70563002dc1ffc00b7055b002dc016400b70587002dc0b8400b702df002dc1e9400b70577002dc01e400b70003001040166084a005980278016603ee005980fa80166079e084c802bc107c00af0853002bc10d400af0437002bc0d1c00af033f002bc222400af06e5002bc169400af059f002bc165c00af0591002bc162400af0581002bc1fe400af07f5002bc20dc00af043f002bc1ba400af043b002bc1adc00af06bf002bc0b9400af02dd002bc15dc00af0587002bc078400af01f7002bc0edc09b1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x778374801de087a00778429801de086a0077821b801de068e007781a4801de0012007783e7801de0d2a00778228801de0aae0077834b801de0956007782b8801de0fce007783ed801de0dca007782d2801de0b3e007782cb801de0b22007782c4801de0b02007782bc801de0ae6007782b5801de0ac6007782ae801de0ab2007782aa801de107a00778371801de0dc20077819e801de009e00778205801de062a007781f9801de00ee009f83da81f6200ef040b003bc013c00ef0853003bc10dc00ef0435003bc0cf400ef06e1003bc1b8c00ef0315003bc1f9c00ef07db003bc1b9400ef05a5003bc167c00ef0597003bc164400ef0589003bc160400ef0579003bc21a400ef06e9003bc10f400ef) (ReplayFast.packedGroup 2 0x13f0869004fc1ba4013f043d004fc1ac4013f0853004fc10d4013f0437004fc0d1c013f0349004fc0024013f07cf004fc0cf4013f041b004fc2144013f069d004fc1a6c013f0695004fc1a4c013f03f3004fc208c013f0291004fc0df4013f03f5004fc0a54013f04e3004fc1064013f007d004fc05f40389007781f4801de10d2))))
def a8 : List (Nat × Nat) := [(4,0x338140085), (7,0x5d0080037818e0bc056828010a01c), (10,0x5d011b04b823c0f606b82c415c0a604281b807c02f014806802200e), (11,0x174047409d04d821407e02f), (20,0xe006702140a2011), (43,0x39583c81e00ea04281bc09e02f), (44,0x4001ec0de04281c40de02f), (45,0x67021409c00a), (46,0x8003fc1e40e706f035c19e085), (50,0x9f84b42560bf04001e40e706f036819e08503701ac09e02f), (52,0x1c1097044015c090037014006002f014804401c007), (57,0x9f84d426612d09582fc0fe04281e809e03b), (59,0x16008f04041e60df05d82140fe057), (74,0x4d610107f83cc10a05e), (76,0x2020f306f82140fe03f), (79,0x5802020f306f82e8136085)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb581a4802d6001200b583e7802d607da00b58428802d60a0a00b5827a802d6093600b581f3802d601a200b5800e802d6023600b5802f802d6108600b58011802d60076046e804cc214c01330435004cc10dc01330347004cc0d2401330009004cc1f3c01330343004cc21440133069d004cc1a64013303dd004cc0f84013304e7004cc14040133007d004cc05f401330715004cc066401330415004cc0a0c08dd00958353802560d2e00958210802560d9e009581318025604b600958004802560f9e0095842980256086e0095821a8025610a2009583ee80256012a009982f88026609be0099824a8026609ee0099840d8026600fa009980be802660e260099800e802660f6a0099808d8026600be009980fc802660b9e00998331802660e3607c4804ac0994012b0263004ac0964012b025b004ac0024012b07cf004ac0fb4012b079f004ac1b9c012b05a7004ac1684012b0599004ac164c012b058b004ac214c012b0437004ac10d4012b0851004ac1a7c012b069b004ac0344012b01ef004ac05fc012b0205004ac108c012b01e5004ac0b34012b057f004ac12d4012b04bf004ac121c012b0585004ac01f4012b0713004ac0074012b07b5004ac15e4012b0025004ac1064012b0053014e401de10a60077821a801de086e007781a3801de069200778004801de0f9e0077819e801de083600778428801de0fba00778353801de0d9600778366801de09da00778427801de10d2007782e9801de0b9e00778374801de0bb20077821e801de00ee009582f2802560ce2009582ed802560bc6009582f6802560bee0095837c802560bfa00958301802560dfe0095804c8025609fe0095804a802d604c600b58132802d6016a00b782f8802de014e00b783d8802de10be0604805ac1a5c016b04ab005ac15c4016b07e7005ac1f6c016b06e5005ac1694016b059f005ac165c016b0591005ac1624016b0581005ac15e4016b0573005ac15ac016b0563005ac1ffc016b0869005ac1ba4016b043d005ac214c016b0435005ac10dc016b0347005ac0d24016b0009005ac1f3c016b0343005ac2144016b03e1005ac0f94016b04f9005ac138c016b07a1005ac01f4016b017d038a4029e10a600a7821b8029e086a00a784288029e0be200a780f181ec2013f017d004fc06bc0e25009983538026609da009982e9802660fba00998427802660b9e009982ec802660d9600998338802660bb6009982f1802660bda0099837c802660fce009983ed802660dca009982d2802660b3e009982cb802660b22009982c4802660b02009982bc802660fde00998434802660dd20099821e802660d620099842980266086a0099821b80266068e009981a4802660012009983e780266067a00998428802660d4a009983518026607a6009981eb802660fa60099839a8026607b20099827d802660be20099814e8026609c6009980d78026603de009980bf802660e0a0099803a8026604320712804ac1a9c012b04ed004ac174c012b07dd004ac213c012b05cf004ac1764012b06cb004ac1b34012b0077004ac1794012b0671004ac176c012b05e3004ac17b4012b05f7004ac17f4012b0603004ac1bfc012b0869004ac1ba4012b043d004ac1ac4012b06af004ac106c012b0853004ac10dc012b0435004ac2144012b04ff004ac07e4012b0099004ac094c012b0255004ac08c4012b0229004ac1714012b0605004ac201c012b03db004ac170c012b04f9004ac087c0b7900778353801de09da007782e9801de0fba00778427801de0b9e007782ec801de0bbe00778365801de0d6200778357801de083600778429801de086e0077821a801de10a20077837b801de0bde007782f1801de0bee007782ed801de0bfa00778301801de0dfe0077804a801de09fe007783b8801de01320077803b8027e0b7a009f82e18027e100e009f82e28027e013e00a781298029e04aa00a7810e8029e045600a7827c8029e07b60604804fc106c013f0095004fc1f9c013f07db004fc1b94013f05a5004fc167c013f0597004fc1644013f0589004fc1604013f0579004fc1ac4013f06af004fc214c013f0435004fc10dc013f0349004fc0cf4013f0263004fc029c013f0481004fc0a74013f0821004fc0e0c013f009f005ac0a34070100a781318029e04b600a783588029e0fba00a783578029e00ee00a782de8029e0b8600a784038029e0b8a00a7820d8029e012a00a7827f8029e013200a781f48029e10d200a783748029e087a00a784298029e086a00a7821b8029e068e00a781a48029e001200a783e78029e0d2a00a782288029e0aae00a7834b8029e095600a782b88029e0fce00a783ed8029e0dca00a782d28029e0b3e00a782cb8029e0b2200a782c48029e0b0200a782bc8029e0ae600a782b58029e0ac600a782ae8029e0ab200a782aa8029e107a00a7819e8029e10a200a7803a8029e10b200a780528029e06fa00a782718029e034600a780be80712014b006103ec401de08360077804a801de09fe0077804c801de0d9600778353801de09da007782e9801de0fba00778427801de0b9e007782ec801de0dee007782f1801de0bb6007783b8801de0bbe007782f7801de0df2007783f3801de0fb600778372801de0b4a007782cf801de0b2e007782c8801de0b12007782c0801de0af200778434801de0dd20077821e801de0d4a0077840c801de0b72007782dd801de0b6a00778404801de10a60077821a801de086e007781a3801de069200778004801de0f9e0077819e801de10a200778350801de0d4600778110801de04a60077812d801de04c600778132801de00ee00a5804f80296104200a584068029600ea00a580528029e0b9600a781ef8029e07ca00a781f18029e09f600a782f88029e09f200a780688029e02fe07ec8052c21a4014b06e90052c10f4014b08530052c10d4014b04370052c0d1c014b03490052c0024014b07cf0052c0d0c014b08510052c1a74014b06990052c05f4014b07150052c1054014b01930052c0a0c08d5) (ReplayFast.packedGroup 3 0x53834c8014e0e2a005383898014e082a0053805a8014e07b60053805b8014e0506005381328014e04b20053812d8014e0012005383e78014e07da005384298014e086e0053821a8014e10a20053834f8014e0d32005382388014e08ae005382338014e08da0053800e8014e0f6a005380688014e03e6005381018014e07e6005380128014e083e005380f08014e104200538029802f6057e0476805bc214c016f0437005bc10d4016f0851005bc098c016f0715005bc0964016f025b005bc0fb4016f0199005bc140c016f04f3005bc1264016f00d1005bc0074016f011b005bc017c016f003b0011402d6082a00b58131802d6013200b5812c802d604b600b58429802d6086a00b5821b802d6068e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x53005ac1374016b05cb005ac1384016b04e9005ac137c016b04e7005ac174c016b05d1005ac17ec016b00d1005ac07cc016b0203005ac0f6c016b05d9005ac1bec016b04e5005ac17dc016b01df03ce4014e04c60053804c8014e10a60053821a8014e086e005381a38014e0692005380048014e0f9e005381a18014e067a005384288014e0d3a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4370029c10d400a7033d0029c0d1c00a703490029c098c00a700990029c025400a702650029c002400a707cf0029c214400a707c30029c16cc00a707eb0029c1a9c00a7) (ReplayFast.packedGroup 0 0x29c214c00a7))))))
def a9 : List (Nat × Nat) := [(41,0xbf84041fc0f2070027810a07c02f014009e020), (59,0x8083cc1be085), (76,0xb004041e20e004281f00bc04f), (79,0x16004001f40c205e027808003a011), (82,0x5d008f027810a05e01f008003400e), (83,0x2700b803c010a07f03e81ac09e011)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7cc804cc214c01330435004cc10dc01330347004cc0d2401330009004cc1f3c0133017d004cc0d0c01330851004cc1a7401330699004cc1c5401330713004cc105401330113004cc0264023b080f008ec194c023b0193008ec0644023b0253008ec0a0c023b046d008ec07cc023b03e102334026608320099842980266086a0099821b8026606920099819e8026610a20099834e802660d3600998330802660346009980d08026604aa0099814a802660132011d80f9811f2022708530089c10d4022704370089c0d1c022703490089c0024022707cf0089c05f4022708510089c1c4c022704190089c1c54022704150089c0d0c0227033d0089c1a94022708190089c16e4022706a10089c1a74022706990089c1a8c022707db0089c16ec022706e50089c16d4022705a50089c167c022705970089c1644022705890089c1604022705790089c0a740227009f0089c06b4022705ad0089c16bc022707f10089c16a4022701970089c0654022702830089c11b4022703db02374044610a60111821b80446086a01118428804460d4e011183ec80446092e0111824980446093a011182bc804460bf6011182e9804460b020111837d804460b12011182fb804460b22011182f6804460b2e011182cf804460b4a01118372804460fb6011182e0804461002011182e380446100e011182e7804460bb2011182ef804460bc6011182f7804460e7a011181298044604aa011183d18044603b60111838a804460e2601118329804460cc2080e8084c214c021304350084c013c021306970084c1a9c021300ff0084c1274021301190084c043c021301150084c12240213048d0084c122c021302d70084c0b64021302c90084c0ae40d9d00ff8429803fe086a00ff8027803fe0d2e00ff8353803fe023600ff8089803fe021a00ff808b803fe098600ff8265803fe09a200ff816b803fe05b200ff815c803fe059206ce8016c1e7c005b06e70016c169c005b05a10016c1664005b05930016c162c005b05830016c15ec005b03e90016c1a5c005b06950016c20f4005b001d0016c1554005b04470016c15a4005b04850016c155c005b05710016c1564005b05750016c1574005b056f02b1400360286000d8016800361032000d81f4800360c3e000d833e800360de6000d8006818aa01f703ed007dc18bc01f70781007dc072c038500f98429803e6086e00f9821a803e610a200f98352803e6103200f982dc803e60d4200f98351803e6004200f98385803e60b5200f980e5803e60fe200f9838a803e60e2600f98328803e6034600f980d6803e6101e00f982d6803e60b7600f982da816ba01eb0853007ac10d401eb0437007ac0d1c01eb0349007ac002401eb07cf007ac1a5401eb06a5007ac01dc01eb079b007ac1e4401eb00b5007ac1e2c01eb033d007ac106c01eb0819007ac16e401eb03e9007ac1a7c01eb069b007ac1a9c01eb043d007ac21bc01eb084b007ac213401eb06e9007ac1b9401eb043b007ac10e401eb087f007ac1cec01eb05a5007ac1acc01eb059f007ac1fec01eb0417007ac1b1401eb06c3007ac1b1c01eb0597007ac208401eb0591007ac162401eb07f5007ac160401eb07ef007ac15e401eb070f007ac1f6401eb029d007ac032401eb0105007ac004401eb011b007ac03cc01eb00bd007ac16d401eb05bb007ac202c01eb080f007ac21c401eb05d3007ac197401eb014b007ac155401eb009b007ac1c4401eb00ab007ac010c00c500f38008803ce10a600f3821a803ce020a00f38064803ce10fe00f3821c803ce086e00f38428803ce0d4a00f3840c803ce0b7200f38027803ce0d4200f38351803ce01e600f582dd803d60b6a00f58010803d60b5200f583f8803d60b5e00f582d6803d6035a00f58389803d6039600f580e6803d60f9a00f583b7803d6003600f582ce803d60b0e00f5816480c4a004303ed0010c18bc004306330010c070c004301cb0010403ce0d4a00f3834a803ce0e7600f38359803ce082e00f3821c803ce10a600f3821b803ce086a00f38428803ce0d4e00f38405803ce101e00f382e9803ce0ca200f3804d803ce03a601c2806ac214c01ab0435006ac10dc01ab0347006ac0d2401ab0009006ac1f3c01ab0695006ac1a9401ab0077006ac1e6c01ab0791006ac02d401ab078b006ac0cf401ab041b006ac214401ab0819006ac16e401ab06a1006ac1a7c01ab069b006ac1a8c01ab06a7006ac097401ab0263006ac014c01ab043d006ac21bc01ab084b006ac1ba401ab06e5006ac10e401ab087f006ac1cec01ab05a5006ac1acc01ab059f006ac1b0c01ab0597006ac164401ab0589006ac160401ab07ef006ac15e401ab070f006ac0a7401ab00c9006ac041401ab0011006ac026c01ab05d3006ac202c01ab05bb006ac16d401ab00bd006ac1c5401ab0713006ac18bc01ab01ad006ac16a401ab05ad006ac16bc0fe100bd8350802f60d4600bd8316802f6030600bd82d4802f60b5a00bd82d781fc201370401004dc19e40137067d004d4014e04b6005384298014e086a0053821b8014e068e005381a48014e0012005383e78014e06860053819e8014e016e005380be8014e10a60053821b8014e086a0053819e8014e0686005381a48014e068e005380048014e0f9e0053812d8014e016e005381318014e016a005384288014e1032005381f48014e0d3a0053834d8014e0d3200538029802f60e2a00bd8389802f6013e00bd820a802f6083200bd80d5802f6034200bd814a802f608fe00bd8222802f6090600bd8239802f608f600bd800e802f6023600bd802f802f607de00bd832a802f6051600bd8327802f608aa00bd80c5802f6032e062a805bc02d4016f0853005bc10d4016f07dd005bc1a74016f0699005bc172c016f04e9005bc1244016f0809005bc0074016f07b5005bc046c016f005f005bc0fcc016f03ef005bc2084016f0479005bc011c016f07c5005bc00cc016f02890231402d610a600b5821a802d600de00b5803e81242012b017f004ac05f409bd) (ReplayFast.packedGroup 3 0x465009fc1164027f0455009fc19d4027f0043009fc07740de501338429804ce086e0133821a804ce10a201338353804ce024201338406804ce08fe0133823d804ce0af2013382fd804ce0ba6013382c0804ce0df6013382c4804ce0bee013382c8804ce0b2e013382cf804ce0b4a01338372804ce0fb6013382e0804ce101e013382e3804ce0cd2013382e7804ce04aa013382ec804ce03fa013380fc81e72024308530090c10dc024304350090c011c024300450090c203c024307db0090c1b94024305a50090c167c024307fb0090c165c0243059d0090c1644024305890090c1fd4024307ef0090c04740243057f0090c20ac0243074b0090c0ffc024305870090c030c024301ff0059404760192))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x347009fc0d24027f0009009fc1f3c027f00b5009fc00b4027f017d009fc0444027f0343009fc0cf4027f0851009fc0fa4027f069d009fc1a64027f0099009fc073c027f01cb009fc0754027f07b5009fc017c027f03f3009fc186c027f03ef009fc2084027f0133009fc1914027f071b009fc00d4027f0033009fc07f4027f01f9009fc0a24027f) (ReplayFast.packedGroup 0 0x9fc214c027f0435009fc10dc027f))))
def a10 : List (Nat × Nat) := [(6,0x8a8214090025009004401a006), (16,0x38010006102f0140092047018008002200c), (22,0x9e042813c02200f), (41,0x17f08083f81e40e004f02140bc04f), (74,0x1e00e0042814409e011), (76,0xbf05802020fe07002140fe06102f013c07c020), (77,0x25806501e00c005a00c), (90,0xe004f0214042011), (91,0x8f03f81c00bc05c028013c085030017809e011), (94,0xd38085030814408e011), (106,0xbf84041be085), (121,0x8e845c1c707d03c81c00cf05e027013408503081780a002d010007c03a011), (122,0x80837c10a04e), (124,0x7002140c205e028011c06002000e804401c00c), (125,0x38010006102f0140092047018008002200e), (127,0x7f03c81dc0b0047021407e01f), (132,0x7f03c81dc0b004f023810a03f), (136,0x17e07f03c813c08503081780a004f01f008003c00e), (137,0x3630580202085030817809e020), (142,0x4400a0041016807402200e), (144,0x4b82200bc05802140fe056028013c07c01f00e806c02200e), (153,0x5f825c11007f03c81780b004e02140fe05e02b014009e03e00f806c02200e), (159,0xbf04041fc0f2070027810a07f030817809e03e)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2d001bc106c006f07dd001bc1a5c006f0695001bc1a9c006f0433001bc00dc02a7015300aec1abc02bb06b100aec1b2c02bb06cd00aec114402bb04ed00aec12ac02bb084f00aec155c02bb05d300aec15c402bb05cf00aec15cc02bb05d900aec15ac02bb014d00aec158c02bb055500aec15740ab1015380048054e01aa015383ed8054e0dca015382d28054e0b3e015382cb8054e0b22015382c48054e0b02015382bc8054e0fb2015384298054e086a0153808d8054e08660153839c8054e06aa015380ac8054e086e015380a980576067e015d819c805760836015d83e1805760b66015d83f5805760d2a015d8352805760d4e015d83cd8057609ba015d82e58057609c2015d805b805760ba6015d8404805760ba2015d82fd8057604b6015d82ec805760df6015d82ef805760bee015d82f6805760bde015d82f18050202b706e100adc1b8c062900378004800de01aa003783ed800de0dca003782d2800de0b3e003782cb800de0b22003782c4800de0b02003782bc800de0fb200378429800de086a0037808d800de08660037839c800de06aa003780ac800de00de00378016800de07da0037821b800de02a60037819f800de067200378202800de0fee0037820d800de009e0037840c800de07d20037834a800de0d4a003780b6800de02d6003783da800de016e0037802f800de004a00378011800de07e60037830d800de0f36003781f7800de0c2200378305800de10420037836f800de0dc600378214800de095600378395800de0de600378240800de0b2a003780c4800de008e0037801b8193a02b3069b00acc1a6402b3027903d24055602d6015580b68055610a60155821a805560236015581f48055607da01558037805560f6a0155802f80556004a01558011805560c220155830581c4202a7000900a9c035402a707db00a9c1b9402a705a500a9c167c02a7059700a9c164402a7058900a9c160402a7057900a9c1f6402a706a500a9c206402a705b900a9c16ec02a705b500a9c01dc02a7041b00a9c214c02a7043700a9c10d402a7085100a9c013c02a707dd00a9c1a5c02a7069500a9c1a9c02a707cf00a9c00b402a7006f00a9c03d402a7014900a9c1abc02a706b100a9c1b2c02a706cd00a9c114402a704ed00a9c12ac02a7084f00a9c1cdc02a7055700a9c174c02a7057100a9c173c02a704ff00a9c15cc02a705d900a9c046c02a7056b00a9c158c02a7055d00a9c156402a7055500a9c053c02a7014d00a9c05b402a7026100a9c1ed402a7005f00a9c094c02a7025500a9c197c02a7066900a9c16f402a705c500a9c201c0b85014d80a7805360fb2014d842980536086a014d808d80536086e014d8428805360fba014d80a68054e014a0153812d8054e04a60153812a8054e02a6015582ed805560bc60155837b805560bca01558118805560d0e015582e28055602d201558403805560cb6015582e1816f202a7022100a9c1a1402a705bd00a9c05a402a705c300a9c199402a7080702e240536029e014d842980536086a014d808d80536086e014d8428805360fba014d80a68054e00be0153812d8054e04a60153812a8054e0cd2015382e28054e100e015382e18054e0b7a0153832d8054e0442015380b48054e0bb6015383438054e0bc60153837b81792029f01fd00a7c07e4029f05db00a7c1794029f06f702f1405360fba014d81f4805360286014d82de805360b86014d8403805360b8a014d8333805360096014d80b4805360c1e071080a4c1a940293081900a4c16e4029300d500a4c16ec029305b500a4c03d40293085300a4c10d4029307db00a4c1b94029305a500a4c167c0293059700a4c16440293058900a4c16040293057900a4c1f640293006f00a4c00b40293036300a4c1ce40293041b00a4c1f0c029305b300a4c1fac029307dd00a4c0fa40293069700a4c1a54029306a700a4c1e6c0293078b00a4c112c029304dd00a4c172c029304e100a4c13a4029304a700a4c04240293055700a4c174c0293080900a4c1744029305fb00a4c15c4029305d900a4c1bec0293057300a4c177c029305f700a4c15ac029305ef00a4c17b40293056300a4c178c0293055d00a4c1cf40293055900a4c15540293014100a4c096c0293026100a4c1ed40293005f00a4c050c029307c500a4c199c0293004b00a4c05a40293060f03884050e0cba0143801a8050e02d20143830b81c420283073d00a0c1f74028305c700a0c170c028305bf00a0c17240283085300a0c10d40283006f00a0c00b40283043700a0c21440283025300a0c09540283079500a0c05b4028307b500a0c017c0283066900a0c197c0f8900f58350803d60d4600f580bd803d602f200f582d4803d60b5a00f582d781fc201ab0695006ac1a9401ab05c1006ac1f9c01ab05c7006ac1e6c01ab080902e5401de083600778429801de086e0077821a801de10a2007783e1801de0b66007783f5801de0d4a0077840c801de0b72007783ee801de0b7e00778350801de0d2a00778351801de0d4e0077819e801de0686007781a3801de069200778004801de0e72007783e7801de00ee00d583cd803560f1600d583c88035601aa00f5807a8050606c6014180168050602120141809f8050609ba014182e58050609c20141827480506016e014182e9805061012014182e8805060bf6014180b6805060b8e014182e4805060bb20141837d805060b82014182e1805060bbe014182fb805060b76014182f7805060bda014182da805060bc60141839e8050604a60141812a805060f2a014180bd8050602f2014182d4805060b5a014182d781fc2027f0853009fc10d4027f0437009fc0d1c027f0349009fc0024027f07cf009fc00b4027f00b5009fc0d0c027f033d009fc1f74027f069d009fc1a64027f017d009fc0444027f013f00a0c13f4028307c700a0c173c028305c700a0c17040283011300a0c073c0283006100a0c017c028303f300a0c0fbc0283082100a0c120c0283004700a0c1f140283003300a0c0a2408e1) (ReplayFast.packedGroup 3 0x4e300afc155c02bf05d300afc15c402bf05cf00afc0ab402bf057300afc176402bf080d00afc15ac02bf014f00afc158c02bf055d00afc156402bf055500afc053402bf016d00afc05ac02bf017100afc098402bf07b500afc017c02bf025300afc197c024100378352800de1032003782dc800de00120037839c800de06aa0037806a800de0b76003782da800de02b2003780ae800de01ea003680aec01dc02bb069500aec1a9402bb015300aec1e6c02bb078b02744054e009e0153839b813fa006f0853001bc10d4006f0009001bc0354006f07db001bc1b94006f05a5001bc167c006f0597001bc1644006f0589001bc1604006f0579001bc1f64006f0739001bc0d54006f0159001bc01bc006f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6e500a4c16940293059f00a4c165c0293059100a4c16240293058100a4c15e4029307d900a4c046c0293043300a4c10dc0293003700a4c0d140293033b00a4c0fe40293041b00a4c2144029307dd00a4c1a5c0293069500a4c1a9c0293002d00a4c052402bf06af00afc1ac402bf06cb00afc1b3402bf045100afc13b402bf04ab00afc213c02bf) (ReplayFast.packedGroup 0 0x293085300a4c10d4029300d500a4c1f6c0293))))
def a11 : List (Nat × Nat) := [(27,0x1be0a004f02140c004f), (59,0x4041be085), (106,0x6c706f833c10a060), (122,0x69c042814409e011), (159,0x5f82020fe079038013c085030817809e03e), (160,0xddc26a13305f81fc09e04281fc0bc05002780f803e011), (161,0x2aa05380dc05e02b814009e01f00d805c01c004), (164,0xdf067827810a07f030014009e011), (166,0x7192e8155029c0fe07503981b40d604f02140fe05e028013c04000e), (167,0xe320ea07301fc0de04f), (169,0x2000f306782140fc04f), (170,0x2aa053c13c08503f81780a004f018007c02200e), (172,0xd0050023810a010), (173,0x1e60be05e02ec13403a), (174,0x1be0cf04281f80c004f)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f80a48007e0e72001f81aa8007e02b2001f801b8007e0d5e001f82098007e0d76001f835e8007e06b6001f835a8007e02de001f82198007e06c6001f80848007e004e001f84298007e086a001f803e8007e005a001f81f68007e00ee001f821b8007e10a2001f83508007e0d46001f80648007e019a001f80618007e01a2001f800f8054602e6015180b880546000a015182d480546007a015182c8805460b2e015182cf805460b4a01518372805460fb6015182d58054602ce0151840780546100601518389805460b5a015180e78054603b2015180a88055e02ae017583da805d6084601758023805d6074a01758406805d6064e07b8801ec013c007b0697001ec1a9c007b0589001ec1fd4007b0581001ec1fbc007b0587001ec1c84007b07f9001ec15fc007b02d9001ec0bcc007b02c5001ec1b440d9d002782068009e10a60027821a8009e00fa002780168009e07da0027821b8009e10a2002783528009e1032002782dc8009e0d42002783518009e007a002780338009e039e002780118009e004e0175838a805d60e2601758064805d6019a01758061805d60c82017580b9805d60b5a017580b8805d6032e017582d4805d60fe2017582d7805d60b6a017582dd805d6101e017580d0805d6034601758406805d6065601758193812f2007b0853001ec10d4007b007d001ec00b4007b03ed001ec0fa4007b0697001ec1a54007b07b5001ec017c007b061b001ec155c007b003d00bac008c02eb002700bac032402eb00cd00bac030c02eb061100bac05cc02eb017100bac00c402eb002f00bac04c402eb071100bac15c402eb055500bac15cc02eb055900bac15ac02eb056302ae405ce0f3e01738373805ce0b4e017382d0805ce0b32017382c9805ce0b16017382c1805ce0d3e0173834c805ce0d2e01738353805ce0af2017382be805ce0b02017382c2805ce05e6017382bb805ce0b1a017382bf805ce05820173815d805ce0b0e017383db805ce058a06ce8098c1a7c026306990098c127c026304a10098c128c026302b50160400f610a6003d821a800f600fa003d821b800f610a2003d8027800f60262003d80e5800f60e2a003d8389800f60cc6003d8407800f60fb6003d8372800f60b4a003d82cf800f60b2e003d83fb800f60b22003d82c4800f60fea003d82c0800f60af2003d83fc800f602e2003d8018800f6007a017382ca805ce025e0173817a805ce019a01738061805ce0aee0173815a8161a02e3069700b8c156c02e3045900b8c1ffc02e3057100b8c158c02e3057302b5405be0826016f8429805be086a016f803e805be005a016f81f6805be086e016f8428805be0fba016f8350805be0d3a016f834c805be0d4e016f8202805be068a016f819c805be067e016f8145805be02c6016f8028805be0e2a016f8389805be02be016f80b5805be0b52016f8313805be0c6e016f82e9805be0046016f82ec805be00ce016f82e7805be0f6a016f833181f1200a308530028c10d400a3011b0028c00b400a303ed0028c1e7c00a306e70028c169c00a305a10028c166400a305930028c162c00a305830028c15ec00a304370028c214400a303e90028c1a5c00a306950028c073c00a301d70028c072c00a307b50028c017c00a300250028c008c00a303f30028c186c00a3060b0028c184400a308210028c155c00a307110028c155400a305590028c157400a3016d0028c00e400a3012f0028c014402df056100b7c11d402df056700b7c15c402df057502b6405b60c36016d840c805b607d2016d8234805b608b2016d822a805b60de6016d8023805b60312064e80afc177c02bf085300afc10d402bf016300afc046c02bf041300afc057c02db043700b6c0ce402db034500b6c101402db06af00b6c01f402db002d00b6c107402db043300b6c0fb402db085100b6c206402db06a100b6c1c5402db071300b6c05ac02db05a900b6c189402db00fb00b6c18dc02db019700b6c008c02db044300b6c11a402db006700b6c096402db05fb00b6c1ed402db06fb00b6c0fcc02db066300b6c17dc02db082100b6c193c02db05ed00b6c17bc02db045500b6c063402db05e300b6c010c02db073d00b6c05a402db025500b6c1a1c0c71016b820c805ae10a6016b821b805ae086a016b819c805ae068a016b8352805ae1032016b82dc805ae0d46016b83f8805ae02ce016b8372805ae0b4a016b82cf805ae0b2e016b82c8805ae0b12016b82c0805ae0af2016b814e805ae0346016b80d6805ae101e016b82d6805ae0b76016b82da816ba02cf06a300b3c1f6c02cf05ab00b3c203c02cf080300b3c067c0b59016384298058e086e0163821a8058e0672016381a28058e0826016383578058e00fa016384288058e0d3a0163834d8058e0fb20163822b8058e0af2016382c08058e0b12016382c88058e0b2e016382cf8058e0b4a016383728058e0fb6016384078058e02c2016383898058e0832016380d18058e052a047280b0c1e7c02c306e700b0c169c02c305a100b0c166402c3059300b0c162c02c3058300b0c1f6402c3057d00b0c101402c3085300b0c10d402c3007d00b0c00b402c3043300b0c0fb402c3043700b0c072c02c3026300b0c008c02c3011100b0c000c02c3011900b0c15dc02c302df02444057e10a6015f821b8057e086a015f819c8057e068a015f82028057e00fa015f80168057e07da015f84288057e0d4a015f840c8057e0b72015f83508057e0d3a015f834d8057e0d46015f80b68057e02d6015f80ed8057e004a015f80118057e0e2a015f83898057e0c6e015f820c8057e0c82015f82d48057e0b5a015f83f88057e0b5e015f82da8057e0b76015f84078057e0cc6015f80d18057e0f6a015f814a811ca02b3085300acc10dc02b3043500acc1a6c02b3069900acc1e9402b3015900afc0d1404ed0149821f80526106e01498374805260d72043a801bc214c006f0437001bc10d4006f003700a4c0d140293069b00a4c1a640293073900a4c0d540293014900afc09dc0f49) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5cf00abc17dc02af05ed00abc054402af05a900abc189c02af063700abc001402af05d300abc070c02af045b00abc117402af05d900abc098c02af02c100abc0ad402af05df00abc178c02af059500abc17bc0f250151842980546086a0151803e80546086e01518428805460d46015182d58054602ce01518401805460e26015182d68054603960786801cc214c00730435001cc052400730739001cc0d5400730159001cc01f40073002d001cc0fb400730363001cc106c00730437001cc2144007306a1001cc05cc0073003d001cc05c400730591001cc001400730597001cc16a40073059f001cc1694007306e5001cc059c00730713001cc073c007301d7001cc017c0073003900974007e0836) (ReplayFast.packedGroup 2 0xabc214c02af043500abc01f402af041d00abc10cc02af079f00abc1b9c02af05a700abc168402af043700abc214402af06a100abc1a7c02af069900abc1a9c02af059700abc166c02af059f00abc169402af06e500abc1f6c02af05c100abc1fa402af080100abc171c02af080700abc1bec02af))))
def a12 : List (Nat × Nat) := [(15,0x6f835c17a0b804f026010a07f028013c06201f), (19,0x3d81e40bd05c02c013c09804b02140fe06102f01580a004f01f007c022008), (27,0x6f833c13c08503f81800a004f), (28,0x3c81be0b8058027813008503081580a004f01f00f006002e01600a003e009), (30,0xc180f207702e016008e04280b8058028), (40,0x5841780a004f026010a07f02f01580a004f018008003e011), (152,0x2e016008501b00b8050023), (164,0x37c19c085), (168,0x339892410a06102f01580a004f01800b403e011), (171,0x18841700b004c02140fe06102f01580a004f01f00c005c02d014007c022009), (172,0x68023810a010), (175,0xe3216006b832816209e04c02140fe06102f014009e011), (176,0x16107902c413c08503f81840bc0500278078032011), (177,0x6b82c413c09804281fc0c205e028013c03c011), (179,0xce624904281840ba056), (181,0x4920b104281840ba056), (182,0x9c04c02140ac01f00d8060014006), (183,0xd806b832816209e04b02140fe06102f014009e011), (184,0x2e8026010a018), (185,0x5d107902e016009004280b8058028)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x297001dc04a40077008b001dc1f6c007706e5001dc16940077059f001dc165c007707f7001dc164400770595001dc1624007707f5001dc0bd400770581001dc1fe40077008f001dc15dc007702b5001dc161c007700c3001dc07fc0077003b00114023e07da008f80668023e000600228045c10cc011701490045c0d8c011703550045c1ce40117041b0045c214c011704370045c10d4011708510045c013c011706970045c1a9c011705c10045c1fa40117080f0045c171c011706fb0045c19a4011705cf0045c17dc011702550045c07fc011701f30045c07f4011701f90045c1e74011705d90045c174c011704c10045c13ac011704c70045c0b5c011708110045c0ae40d9d00398429800e6086a0039803e800e6005a0039821b800e610a200398353800e608ca00398234800e602e2003982e9800e60bf6003982bc800e60df6003982c0800e60bee003982c4800e60bda003982c8800e60b2e003982cf800e60b4a00398372800e60fb6003982e0800e6100200398407800e60b8e00398403800e60b9e003982ec800e60bbe003982f1800e60bde0039839e800e6004e00398389800e604c6003980ed81e8a004f002d0013c10cc004f08530013c10dc004f04350013c2144004f06630013c1984004f07b50013c096c04a9001f834e8007e0d32001f81f880a12000f08530003c10dc000f04350003c2144000f06a10003c1a74000f06990003c1f64000f01110003c15e4000f02630003c1604000f07150003c1c4c000f05890003c1644000f05970003c167c000f05a50003c1b94000f01670003c16a4000f01970003c0a1408ad000183578000602920001839c800060866000181b1800060836000181ad8000606aa000180ac80006006e0001835a800060d7a000180b7800060212000182098000610a60001821a8000600fa0001801680006086e00018428800060d4200018002800060002000783ec8001e08ae000780888001e0af2000781318001e0b020007838a8001e0e26000782c48001e032e000782c88001e0b52000782cb8001e02ce000782cf8001e0dca05a48002c1a74000b06990002c0fc4050d000183578000602920001839c800060866000181b1800060836000181ad8000606aa000180ac80006006e0001835a800060d7a000180b78000602120001820980006005a0001842980006086e0001821a8000600020005819b80016000a000780038007e039e001f80e58007e03aa001f81318007e0f6a001f81f98007e104201328003c214c000f04350003c10dc000f03370003c0524000f07390003c0d54000f01590003c01f4000f03630003c106c000f08510003c1a94000f08190003c16e4000f06a10003c1a8c000f07150003c1c4c000f04190003c001c003f05a9000fc1fc4003f0167000fc1b94003f05a5000fc167c003f0597000fc1644003f0589000fc1604003f0579000fc0a74003f01a3000fc06b4003f080f000fc16b4003f05bb000fc16d40b5d000782048001e10a60007821a8001e00fa000781f68001e086e000780278001e0c6e000780cb8001e032a0007831a8001e08ba000782368001e05ae000781838001e07f60007822d8001e019a000780118001e011e008a8002c214c000b04350002c10dc000b03370002c01f4000b002d0002c0fb4000b08510002c1a84000b04030002c030c000b01ff0002c0144000b07150002c1c4c000b00050003c16a4000f06370003c065c000f01950003c008c000f046d0003c02e4000f03070003c0bfc000f00b10003c116c000f0081022f40016083200058352800161032000582dc800160d46000583f880016000e00058372800160b4a000582cf800160b2e000582c8800160b12000582c0800160af20005814e800160346000580d680016101e000582d6800160b76000582da816ba000306af0000c0524000307390000c10cc000303630000c106c0003035b0000c0d54000301590000c00dc000306b50000c1af40003016f0000c0424000306bb0000c104c000308530000c10d40003007d0000c00b40003041d0000c01dc000304370000c21440003004f0000c1a840003069f0000c1a640003034b0000c1034000300270000c007c000300010002c00e4000b04030002c07fc000b003b0002c1604000b05890002c1644000b05970002c167c000b05a50002c1b94000b00070002c16a4000b06370002c0014017701c3005dc116c017701d5005dc0b04017703fb0058400ee0806003b8429800ee086e003b821a800ee10a2003b834f800ee0d32003b82bc800ee0ff2003b80b8800ee0aee003b8160800ee07f6003b8058800ee0176003b80ea800ee00be003b801d81c52000f08530003c10d4000f007d0003c00b4000f04330003c10dc000f08510003c1f6c000f01670003c203c000f07130003c073c000f02630003c1ed4000f0669012a4000610a60001821a8000600fa00018016800060f3e00018373800060b4e000182d0800060b32000182c9800060b16000182c1800060af60001821b8000610a2000181f4800060d420001834b800060d2a000180008001e000600078003805460ab6015182218054608b2015180b8805460b52015182ab805460ae2015182bc805460aea015182c0805460ada015182c4805460aca015182c8805460abe015182cb805460ab2015182cf805460aaa015182d2805460e2201518372805460fb6015180b380546101e01518389805460096015180e781ed2007306af001cc052400730739001cc10cc00730363001cc106c0073035b001cc0d5400730159001cc00dc007306b5001cc1af40073016f001cc042400730413001cc214c00730435001cc01f40073002d001cc10dc00730851001cc013c007306a1001cc00e402a3015700a8c164402a3058900a8c1fd402a3058100a8c161c02a3072100a8c15e402a307f900a8c05c402a3057700a8c001402a302b500a8c16a402a3015100bac1b9402eb05a500bac167c02eb07f700bac165402eb00e300bac00c402eb012f00bac04d400bd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1801680006083a000182198000607da000181ad8000606c60001820d80006086e00018428800060d4a0001840c800060b7200018027800060d420001834f800060d3a0001834d800060d320001834b800060d4600018353800060d5a000183578000608260001835a800060d7a000180b780006021200018000800c60676003181a0800c6000e0031800f800c60566003181fa800c6007200318018800ee0e2a003b8389800ee032e003b820c800ee0b52003b814b800ee0fe2003b80b3800ee07e6003b8411800ee0dca003b83da800ee0b4a003b8033800ee026a003b82cf800ee011e003b82cb800ee0b22003b83f9800ee0b12003b82c0800ee0fde003b83fc800ee0aee003b8179800ee0582003b815d800ee0d9e003b8387800ee0192003b83c3800ee0046003b82d6800ee0082003b82d7800ee025e003b82da800ee0202003b82dd800ee0b1e003b8407800ee104e003b8013800ee0622003b8178800ee03fe003b816c820720063041b0018c0524006307390018c0d54006301590018c00dc006306af0018c104c006304330018c0d8c0063035b0018c1ad4006306bd0018c05bc006301090018c00b4006308530018c10d40063007d0018c10dc006300010018c0d04006300070018c007c006300390018c1074006303ed0018c0acc006303f50018c0cec006306bb0018c1ab40063004f0018c1a740063069b0018c073c006301cb0018c098c006307b50018c017c006303f30018c00c40077) (ReplayFast.packedGroup 0 0x180a480006006e0001842980006086a0001839c8000606aa000180ac8000600fa))))
def a13 : List (Nat × Nat) := [(0,0x37c1ae09e04281fc0a004f), (2,0xd8050026412c085), (3,0x7f03c81b00b804f025810a06102f01580a004f01f008003c00e), (15,0xd805c026412c085), (19,0x27810a07f03701780ba05b02780f803e011), (28,0x1e409e04c02140fe06102f01580a004f01f007c030011), (71,0x880140082029010006402200e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x450033c16f400cf05c30033c201c00cf05c50033c068c00cf07130033c072c00cf02630033c047400cf02550033c12ec00cf022b0033c13ec00cf032901e64011607d2004580a4801160e72004581aa8011602b20045834a801160d4a00458000801160f2200458228801160aae0045834b801160956004582b8801160fce004583ed801160dca004582d2801160b3e004582cb801160b22004582c4801160b02004582bc801160ae6004582b5801160ac6004582ae801160ab2004582aa80116107a004583538011609da004582e9801160fba00458427801160b9e004582ec8011610a60045821a8011606fa004582718011600fa00458366801160d960045836e801160dc20045803b8011608360045821b8011610a20045801b801160e2a0045804f80116082a004580c98011609f60045823580116007603cc801bc053c006f0433001bc098c006f01db001bc094c006f0255001bc196c006f0221001bc05a4006f05db001bc1a1c006f05e3001bc1bdc0bc9003381f4800ce0d2a00338228800ce0aae0033834b800ce0956003382b8800ce0fce003383ed800ce0dca003382d2800ce0b3e003382cb800ce0b22003382c4800ce0b02003382bc800ce0ae6003382b5800ce0ac6003382ae800ce0ab2003382aa800ce107a00338429800ce086a0033803e800ce086e00338428800ce009e0033808f800ce021e00338267800ce02b60033818d800ce063e0033825d800ce09f6003383e6800ce0396009e8000c10cc000301490000c1ce4000303550000c0564000303630000c106c000308530000c10dc000304350000c00dc0003041d0000c00b40003007d0000c0004006703810019c105c006706b10019c1b0c006706c70019c00cc008b07d90022c15e4008b05810022c1624008b05910022c165c008b059f0022c1694008b06e50022c1f6c008b080f0022c011400cf00bb0033c072c00cf02630033c047400cf01110033c121c00cf01090033c046400cf02dd02444011610a60045821b80116086a0045834e801160d360045823980116052e0045819d80a62006701490019c00dc0067041d0019c106c006704330019c0004006703810019c1b1c006706c30019c105c006708530019c10d4006707390019c0d54006701590019c01f40067002d0019c1e7c006706e70019c169c006705a10019c1664006705930019c162c006704370019c2144006706a10019c1a8c006706a70019c046c006700b90019c1704006707e90019c203c006705c70019c1bec006705cf0019c17dc006700670019c15e4006705810019c1614006705890019c1634006705910019c165c0067059f0019c168c006705a50019c1b94006700450019c00cc0193005f0064c073c0193025b0064c1c54019306530064c063c019302530064c16a4019301fd0064c07e4019305ab0064c1e74019308030064c1764019305ad0064c18a40ba500338429800ce086a0033808d800ce08660033821b800ce10a20033834e800ce0d3600338353800ce0e36003380198032603fa00c980fc803260f3a00c982ec803260ba600c9823d8032608ca00c9815480a62008b08530022c10d4008b011b0022c01f4008b002d0022c10cc008b04370022c2144008b00bb0022c073c008b01cb0022c1ed4008b005f0022c0474008b00450064c1c6c0193057f0064c1674019301ff0064c0c6c0193074b02c3402ee10a600bb821b802ee086a00bb8428802ee0d4200bb8351802ee0e2a00bb8389802ee031e00bb80d6802ee0b5200bb82d6802ee100605aa8033c02e400cf07e90033c1bec00cf05f70033c170400cf05c70033c173c00cf01490033c00dc00cf041d0033c106c00cf04330033c000400cf03810033c105c00cf080f0033c214c00cf04350033c046c00cf06c70033c1b0c00cf07390033c0d5400cf01590033c01f400cf002d0033c0d8c00cf00770033c10dc00cf08510033c1a9c00cf00310033c02ec00cf00670064c073c0193025b0064c0474019307150064c027c019304150064c194c019301930064c094c019301710064c07cc019301fd0064c07e4019300410064c1e74019303450064c1764019305d30064c13ac019304b70064c13bc0193039501d2402ee0fd200bb837d802ee0bee00bb82e0802ee0b8e00bb82e7802ee0fca00bb8429802ee086a00bb808d802ee086600bb821b802ee10a200bb81f4802ee0d2e00bb8353802ee00be00bb8441802ee0e3600bb82aa802ee03fa00bb80fc802ee0ab200bb83ce802ee0aba00bb82ec802ee0ac600bb82e9802ee0ad600bb8337802ee0ae60570805cc214c01730435005cc046c01730149005cc00dc0173041d005cc106c01730433005cc000401730381005cc1b1c017306c3005cc1b14017306b1005cc1ce401730355005cc05640173002d005cc10dc017306a5005cc2064017305b9005cc013c017307db005cc16ec017306e5005cc16d4017305a5005cc167c017307fb005cc165c01730591005cc1624017307f5005cc1604017307ef005cc15e401730031005cc022c017301cf005cc072c017301d5005cc1ed40173011d005cc01140173057f005cc16740173031b005cc1cfc0173074b005cc0c4c01730587005cc0ffc017301ff00594022e0b12008b82c08022e0af2008b84298022e086a008b80a48022e0e72008b81aa8022e02b2008b803e8022e005a008b81f68022e06c6008b820d8022e086e008b84288022e0d42008b83518022e0e2a008b83898022e082a008b80d68022e0b5a008b82d78022e0fe2008b82d48022e032e008b831b8022e02e2008b80208022e0682008b81a28022e003e008b81f78022e00be008b80338022e023a008b80118022e019a008b8061800f2008308530020c10dc0083069d0020c1a64008306950020c1a44008300050020c0a0c008303ef0020c0bf40501003b8429800ee086e003b821a800ee0d3a003b834c800ee066e003b819d80a0a006308530018c10dc006304350018c1a740063069b0018c2034006302990018c0cec052d) (ReplayFast.packedGroup 3 0x6783998019e05fa0067817f8019e08d60067827c8019e1072006780cc8019e039601c28022c0fa4008b01490022c1ce4008b03550022c0564008b06950022c1a94008b00010022c1e44008b04510022c155c008b06970022c12ac008b05710022c1f9c008b07db0022c1b94008b05a50022c167c008b05970022c1644008b05890022c1604008b05790022c15cc008b056b0022c158c008b055d0022c1564008b05550022c20f4008b06cb0022c1b34008b06a70022c13b4008b05d30022c1f74008b084f0022c173c008b05d90022c053c008b08530022c10d4008b037d0022c138c008b007d0022c1b74008b06e10022c0dfc008b07170022c10cc008b00770022c106c008b04370022c2144008b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3383f3800ce0fb600338372800ce0b4a003382cf800ce0b2e003382c8800ce0b12003382c0800ce0af2003382b9800ce0ad6003382b1800ce0aba003382ac800ce0aaa0033841e800ce10a60033821a800ce06fa00338271800ce00fa003381f6800ce08360033821b800ce10a200338027800ce023e0033808a800ce0066006782648019e0536) (ReplayFast.packedGroup 1 0x3381f4800ce02920033839c800ce06aa003380ac800ce0d2a00338352800ce0002003383c8800ce08a2003382ab800ce0d2e00338255800ce0ae2))))
def a14 : List (Nat × Nat) := [(0,0x1be09e04281fc0a004f), (24,0x5d006e026810a01c), (25,0x37c10a07f028013c07e01d), (27,0x38c85841d40e604001fc0bc057028013c07c00e), (29,0xd805e826410a018), (32,0x3601ac0a004f026410a018), (34,0x6f837010a07f028013c07c01d), (69,0xd3860c0b003c81be0d604f02140c205002780f803e01d), (93,0x6730b002140c205e02b814004001d)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb84388002e101e000b82e98002e0aaa000b83288002e0296000b83888002e0032000b8005800be1106002f8055800be039e002f80e3800be035e002f83d7800be10ce002f808281d82000301490000c1ce4000306a50000c2064000305b90000c0d54000301590000c0004005f017d0017c03d4005f00d50017c16ec0b69000180a4800060e72000181aa8000602b2000181b18000600ee0001820d8000610a60001821b80006086a00018428800060d4a0001840c800060b72000183ee800060b7e0001834a800060002002f80a9800be02ba002f83c5800be0f22002f803e800be09fa002f824e800be0f8e002f82e7800be0b8e002f82e4800be0b82002f83ed800be0b76002f8372800be0b6a002f82d2800be0b3e002f82cb800be0b22002f8017800ce0066003582e2800d60f8a00358356800d6006a0037838a800de01160037820a800de03260037807f800de08e2003781a280102006b0001001ac1a54006b06a5001ac0524006b0077001ac054c006b078b001ac13f4006b07c7001ac173c006b07dd001ac00cc006b07c5001ac00bc006b0453001ac155c006b0697001ac12b4006b0571001ac171c006b05c1001ac1f6c006b06e5001ac1694006b059f001ac165c006b0591001ac1624006b0581001ac15e4006b0573001ac15ac006b0563001ac1574006b0559001ac1554006b0791001ac1274006b0739001ac0d54006b0159001ac00b4006b0853001ac10d4006b015d001ac01f4006b0363001ac106c006b03e9001ac073c006b01cb001ac0474006b04bf001ac00dc006b0061001ac017c006b0043001ac00d40e2100378429800de086e0037821a800de01fe0037808b800de05ba04c28019c00bc006700010019c1a54006706a50019c0524006700770019c054c0067078b0019c1e440067049d0019c1ce4006703550019c05640067002d0019c214c006704350019c05740067007d0019c0d8c0067041b0019c10dc006708510019c068c006700470019c1c4c006701cf0019c072c006700610019c0474006700ff0019c045c006704bf0019c0b740985002f8000800be0d2a002f8352800be0292002f803b800be02a6002f83c5800be09fa002f83e3800be0b9e002f82e3800be0b82002f83ed800be0dca002f82d2800be0b3e002f82cb800be0b22002f82c4800be0b02002f82bc800be0f22002f824e800be0e72002f81aa800be02b2002f8016800be10a6002f821a800be02ba002f803e800be0f36002f820d800be086e002f8241800be0066002f8017800de006e0045819580116063a004580228012e0062004b8361804a2008b06c70411400be0906002f834a800be08a6002f82ab800be0d2e002f8256800be0ae2002f827e800be0f8e002f82e7800be0b8e002f82e0800be0fb6002f8372800be0b4a002f82cf800be0b2e002f82c8800be0b12002f82c0800be0af2002f82b9800be0ad6002f82b1800be0aba002f82ac800be0aaa002f8352800be1032002f82dc800be0b76002f82da800be0fba002f82df800be0b92002f83e1800be0b66002f83f5800be0ba2002f824e800be0836002f8429800be086e002f821a800be10a2002f8350800be0d46002f8154800be08e2002f8017801160062004581f9801160d8e00458030801160b8a004580e7801160e2a0045838980116032e004583b4801160b52004582d6801160b5e07f08017c106c005f08530017c10dc005f04350017c2144005f03e90017c1064005f06c30017c1c4c005f05c50017c073c005f005f0017c0184005f002f0022c012c0e2100378429800de086e0037821a800de10a20037814e800de10420037820c800de07e600378389800de039e00608019c1a54006700010019c1a94006701490019c01dc006701530019c1e2c006704530019c155c006706970019c12b4006705710019c13f4006707c70019c173c006705c70019c1704006707db0019c1b94006705a50019c167c006705970019c1644006705890019c1604006705790019c15cc0067056b0019c158c0067055d0019c1564006705550019c1e440067049d0019c1ce4006703550019c05640067002d0019c214c006704350019c05740067007d0019c0fb4006703630019c106c006704370019c2144006703e90019c047c006700ff0019c045c006703450019c0ce4006704c30019c0a74006702dd0019c0b7c006704190019c12fc006704b30019c1c4c006701cb04244000602920001842980006086e0001821a800060d2a00018352800060002003383c8800ce006600378240800de054a0037801b80116021e0045826780116063a0045814682082006f0853001bc10dc006f0001001bc1a54006f06a5001bc0524006f0791001bc00cc006f0481001bc0a94006f03e9001bc1ce4006f0355001bc0564006f0451001bc155c006f0697001bc12ac006f0571001bc1f9c006f07db001bc1b94006f05a5001bc167c006f0597001bc1644006f0589001bc1604006f0579001bc15cc006f056b001bc158c006f055d001bc1564006f0555001bc20f4006f06cb001bc1b34006f06a7001bc13b4006f05d3001bc1f74006f084f001bc173c006f05d9001bc053c006f0435001bc0df4006f04e3001bc01f4006f0861001bc0dfc006f0717001bc10cc006f041b001bc2144006f004f001bc00dc008b08570022c00c4008b029d0022c13ec008b029b0022c0a34008b040d0022c0cdc008b03270022c133c008b07330022c12ec008b022d0022c1324008b08550022c0954008b00df0022c097c025d00378429800de086e00378152800de0d9600378366800de0d4e00378276800de0ba6003783ee800de109e003782e7800de0bb2003780a7800de09c600378219800de086a00378428800de083200378094800de0e2600378195800de04c60037801b8011610420045812a801160b7a00458146801160b860045826780116100e0045811981712006701490019c00040067037d0019c0dfc006706a50019c1a8c006703f50019c00cc008b00450033c106406f1) (ReplayFast.packedGroup 3 0xb5000cc214c00330437000cc10d400330851000cc1a84003306a3000cc1c5400330713000cc18bc003301ad000cc16a4003305ad000cc16bc0fe1000b80008002e0d2a000b83528002e0292000b821e8002e0dd2000b84348002e0f16000b84268002e10a6000b821a8002e0f22000b84378002e0dca000b82d28002e0b3e000b82cb8002e0b22000b82c48002e0b02000b82bc8002e0fb2000b808d8002e0f36000b820d8002e0e76000b81c08002e0d86000b83638002e0062000b83f78002e0fea000b83628002e082e000b84258002e0e72000b821d8002e06a2000b80ac8002e016a000b81ab8002e10fe000b84368002e0872000b803b8002e086e000b84288002e07d2000b83538002e1016))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x43b000cc0d4400330159000cc21a400330695000cc1a940033079b000cc212c00330439000cc2064003305b9000cc002c003305bb000cc16d4003300bd000cc106c0033078b000cc1e440033073b000cc0e04003306c3000cc1b1c0033086f000cc1b94003305a5000cc167c00330597000cc164400330589000cc160400330579000cc00c40033) (ReplayFast.packedGroup 0 0xcc052400330739000cc00040033043d000cc1ba40033))))
def a15 : List (Nat × Nat) := [(0,0x37c10a04f), (5,0x1b1c1be085), (12,0x5801be085)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3750038c09f400e305cb0038c01c40fb100778205801de10a60077821b801de107600778262801de0cda00778335801de008a00778372801de0b4a007782cf801de0b2e007782c8801de0b12007782c0801de0ff2007782bc801de0fde00778351801de0c52007782d6801de028e0077821a801de10a2007782bf801de10c600778194801de09d60077803b8021608060085808580216018a0085843e80216068a00858172802160fc2008582bb8021601ca008580978021600ea0085803e802160fbe04dc803bc19b400ef066b003bc011400ef06e5003bc169400ef059f003bc165c00ef0591003bc162400ef07ef003bc15fc00ef0863003bc13ac00ef0853003bc10dc00ef083b003bc131400ef0581003bc1fe400ef0579003bc1fd400ef07f7003bc1a8c00ef0629003bc16b400ef0147003bc13b400ef067d003bc19ec00ef0677003bc10d400ef0851003bc013c00ef0697003bc1a9c00ef04c1003bc1c9c00ef02dd003bc1d6c00ef06cf003bc019c00ef0577003bc039400ef00cf003bc01dc010b07210042c09ac010b026d0042c1e94010b07d90042c0434010b006f0097401de07f60077815c801de011a007782ca801de01b6007780698036200cf02b7001a401860cf60061833c8018600020061842980186086e0061821a8018610a2006180278018609de0061811d80186085e006181168018609e2006181ea81f22009708530025c10dc0097004f0025c1cc40f6d004784298011e086e0047821a8011e0202004780838011e0b1e0047841d813ba008b06a10022c1a8c008b06a70022c1f6c008b05c10022c1fa4008b05c70022c1bec008b05cf0022c17dc008b079d0022c1764008b05d30022c189c008b06290022c16a4008b05ad0022c200c0b55004382108010e0d9a004383ee8010e0d4e004383258010e0c9a004383238010e089a004382fd8010e0f8a004382e98010e0df6004382e78010e0bee004383ce81762006f0853001bc10dc006f0435001bc2144006f069f001bc1a6c006f07a5001bc1f3c006f03f9001bc0cec006f02af001bc0aac006f070f001bc05c4006f080d001bc03a4006f01050097400d610a60035821b800d60d3e0035834c800d607fa0035818380b02006706cd0019c1b24006707c30019c16cc006707eb0019c1734006708530019c10dc006703e90019c1a7c006706990019c1a5c006706950019c1a9c006705f10019c21940067044f0019c12a4006704eb0019c17a4006705570019c15c4006705d30019c177c006705d70019c1764006705dd0019c1784006705cf0019c179c006705eb0019c176c0067076b0019c171c006705f50019c1704006705ff0019c1f6c006706030019c1b94006706070019c1694006707010019c167c006707fb0019c165c006705910019c1624006705810019c1fbc006705790019c15cc0067056b0019c158c0067055d0019c1564006705550019c1e5c00670033001ac00d4006f03fb001bc0214006f0087001bc12c4006f0711001bc0c1c006f02c1001bc1014006f02e5001bc02cc006f0093025c400d610a60035821b800d6086a0035834f800d60d3600358017800d6016200358061800d6017e003583e7800d60676070e8019c1b34006700010019c214c006704370019c10d40067004f0019c1a5c006706a70019c04640067010b0019c18240067059d0019c1d0c006703d50019c0f040f65002f8000800be10a6002f821b800be086a002f8027800be080a002f81a3800be0162002f808c800be0216002f8304800be0b3a002f81e081f22004706cd0011c1a2c004705fb0011c1b24004706810011c176c004705e10011c17a4004705f30011c2194004705ff0011c07cc004706030011c182400470701030340076003a002381f68008e00de002380668008a00370853000dc10dc00370435000dc21440037011b000dc1cf404a5001383538004e0d42001382d48004e0c4e001382e98004e044e001381318004e0842001383668004e10a60013821b8004e086a001384288004e0fba0013834a8004e0d4a0013821e8004e0dd20013821d8004e08720013839d8004e0ee6001380a28004e0c5e001383188004e0d660013820b8004e0f8a001382e78004e0bb2001383ce8004e0bee0013837d8004e0bfa001382fd8004e0dfa001383468004e0d12001383458004e0026001b800c8006e109a001b808d8095a00330001000cc214c00330437000cc013c003303d503974004e044a06008005c1a2c0017068d0005c10cc04ad0001842980006086e0001821a8000610a200018352800061032000182dc800060fba000183e1800060d420001834a800060d4600018353800060836000180a4800060002000b821e8002e10de000b83748002e0dca000b84348002e10fe000b839d8002e0b4a000b83cd8002e0f16000b83c88002e0842000b81c08002e0b3e000b84268002e082e000b82cb8002e0b22000b82c48002e0b02000b82bc8002e0fb2000b808d8002e0016001382dd8004e0b6a001382db8004e0032001381318004e0026001b82d68006e0b5e001b83f88006e0b52001b83b98006e0de2001b83138006e0f8a001b82e98006e0b9e001b82ec8006e0f3a001b82fb8006e0df6001b82fd8006e0d1a001b83458095a002700190009c0734002701cb0009c0524002707390009c00040027043d0009c1ba40027043b0009c0d44002701590009c21a4002706950009c1a940027079b0009c212c002704390009c2064002705b90009c002c002705bb0009c16d4002700bd0009c106c0027078b0009c1e440027073b0009c0e04002706c30009c1b1c0027086f0009c1b94002705a50009c167c002705970009c1644002705890009c1604002705790009c00c4002703f50009c1f64002707ef0009c1fd4002706c50009c02d4002707fb0009c0d740027087f0009c214c002704370009c10d40027004f0009c06b400270013000dc1dbc0037059d000dc1cfc0037070b000dc006c005f05870017c0b24005f02d90017c0ce40625) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x435001fc031c007f04c5001fc0394007f03fd001fc1004007f04ed001fc1a54007f0697001fc102c007f0729001fc19b4007f066b001fc0114007f06e5001fc1694007f059f001fc165c007f0591001fc1624007f0581001fc15e4007f06a5001fc2064007f05b9001fc1a8c007f0629001fc16b4007f06a1001fc189c007f05a9001fc1fc4007f05af001fc16d4007f05bb001fc1704007f05c7001fc2024007f07f7001fc19f4007f067b001fc19e4007f0677001fc10dc007f0851001fc013c007f010b001fc0244007f012f001fc028c007f03f9001fc02b4007f00dd001fc0234007f0089001fc035c007f03fb001fc0204007f003f0038c165400e301710038c0bfc00e308430038c0be400e3) (ReplayFast.packedGroup 2 0x40c19b40103066b0040c0114010306e50040c16940103059f0040c165c010305910040c1624010305810040c15e4010306a30040c18a4010305ad0040c051c010308530040c10dc010304350040c0fe4010300710040c01d40103007d0040c1f7c09b900718429801c6086e007183d2801c605c207ce801fc214c007f))))
def a16 : List (Nat × Nat) := [(0,0x1be085), (5,0x2fc08003f81cc0bc03e), (9,0x12405841d60cf042817809c01f), (12,0x1fe0f9075836c19e085), (13,0x4d42660bf03f810a07f03b017809e01f), (14,0x88014009e041014807c022008), (17,0x38b83f81e00eb04281dc0de04f), (23,0x9f847412e07582c415c08503700bc04c00e), (25,0x9cc25c0f907803ac19e0ae04281c009e02f), (26,0xf905802a414c085), (27,0x1740458140075833c16008501f00c0052010), (31,0x2800f905a02140ca03c01d80bc05a029), (33,0x7582140cc013), (34,0x33982140d4066), (35,0x4680f9042819407a02d), (37,0x1dc0cf05782b4154085), (48,0x5f01f80f9042819407803b), (51,0x1f20e705802bc152085), (56,0xcf057828010a010), (59,0xa003f41f208503280f007602c), (64,0xfd05782140ca021)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x66d0057c19ac015f00450057c1b94015f05a50057c167c015f05970057c1644015f05890057c1604015f05790057c1fdc015f06a30057c18a4015f05ad0057c051c015f04ed0057c0004015f08530057c10dc015f04350057c013c015f06950057c1a94015f01190057c0454015f011b0057c1304015f05950057c1f64015f026d0057c02ac015f03450057c01fc015f02a10057c09fc015f028f0359402ae09da00ab8351802ae0c5200ab82d6802ae028e00ab834b802ae0d4e00ab8260802ae0e4e00ab8336802ae0cd600ab8022802ae0dca00ab82d2802ae0b3e00ab82cb802ae0b2200ab83fa802ae009e00ab8390802ae05b200ab815c802ae059206ce8049c214c012704370049c1e94012702a70038402060cda0081833580206008a00818372802060b4a008183fd80206007e008182ce8020601560081842980206086e0081841d80206098a008182cf802060b2e008182c8802060b12008182c0802060af20081821a8020610a2008180408024e012600af8097802be0f4a00af8073802be055e01708055c214c015704370055c0c7c0157066d0055c19ac015700450055c1b94015705a50055c167c015705970055c1644015705890055c1fbc015707f50055c10d40157008b0055c15fc015708630055c1d2c015704eb0055c03140b0d009384298024e086e0093821a8024e0102009381a28024e0682009381ed8024e010a0093803b8024e1076009382628024e0d2a009382268024e0aae0093834b8024e0cde009382b88024e0cda009383358024e008a009383728024e0b4a009382cf8024e0b2e009382c88024e0b12009382c08024e0af2009382b98024e0ad6009382b18024e0aba009382ac8024e0aaa009383fc8024e0fea009384288024e07d20093834f8024e0d32009380488024e025e009380728024e010e009382578024e108e009382c38024e0582009382758024e102a009381fd8024e03ea009380588024e042607768048c19b40123066b0048c0114012306e50048c16940123059f0048c165c012305910048c1624012305810048c1fe4012308530048c10dc012304350048c0344012300cd0048c211c09d50081842980206086e008181ed80206010a0081803b80206107600818262802060cda0081833580206008a00818372802060b4a008182cf802060b2e008182c8802060b12008182c0802060ff20081821a802060102009180488024e01a2009380668024e108e04ea8048c214c012304370048c20ec012304c50048c0f6c012300850048c01dc012300810048c1a540123044d0048c155c012306970048c19bc012305710048c19b40123066b0048c0114012306e50048c16940123059f0048c165c012305910048c1624012305810048c15e4012305730048c15ac012305630048c1574012305590048c1554012307f90048c1a94012308190048c16e4012306a30048c18a4012305ad0048c1a84012306270048c16a4012307f10048c16bc012305b50048c16ec012305c10048c171c012308090048c1fd4012308010048c1fdc012304350048c2144012303e90048c1a74012306990048c04bc012304090048c0394012300e70048c037c012300870048c211c012301710048c1654012305870048c13ac012308430048c0a24012308150048c07d4012303730048c0dd4012303ef0048c09f4012307770048c16f4012305cb0048c1f640123020d0048c06e400bd00818336802060cd600818022802060dca008182d2802060b3e008182cb802060b22008182c4802060b02008183fc802060d4600818314802060b5a008180a38020610a60081821b80206086a00818428802060f4a008183e780206080a0081817580206025e00818072815da00ef0695003bc113400ef0557003bc1a5c00ef066f003bc15c400ef066d003bc19ac00ef0045003bc1b9400ef05a5003bc167c00ef0597003bc164400ef0589003bc160400ef0579003bc15cc00ef056b003bc158c00ef055d003bc156400ef0555003bc1fe400ef07f5003bc1a8c00ef0629003bc16b400ef0147003bc19f400ef0679003bc19dc00ef0853003bc10dc00ef0435003bc214400ef03e9003bc0fe400ef012b003bc04b400ef0081003bc161c00ef00770048c1e94012307cf0048c1f84012302ef0048c0bac012304b70048c13ac012305770048c07d4012307770048c084c0123020f0048c0844012307990048c0234012300af0051401de07f200778336801de0cd600778022801de0dca007782d2801de0b3e007782cb801de0b22007782c4801de0b02007782bc801de10a60077821b801de086a0077803a801de00fa007783ef81372007f0853001fc10dc007f03db001fc0214007f083b001fc19b4007f066b001fc0114007f06e5001fc1694007f059f001fc165c007f0591001fc1624007f0581001fc1fe4007f07f5001fc19f4007f0679001fc19dc007f0435001fc2144007f0077001fc1004007f010f001fc022c007f0093001fc04bc007f0081001fc161c007f0091001fc00fc015700a30055c211c015702110055c13ac015701f501034024e0116009382008024e10a60093821b8024e07b6009380428024e1076009382628024e0cda009383358024e008a009383728024e0b4a009382cf8024e0b2e009382c88024e0b12009382c08024e0ff2009383fa8024e0cfa0093833c8024e086a009384288024e01ca009380438024e108e009382c38024e09d6009380488024e03ea009380518024e042207768045c19b40117066b0045c0114011706e50045c16940117059f0045c165c011705910045c1624011705810045c1fe4011708530045c10dc011704350045c032c011700c70045c211c09d5008783368021e0cd6008780228021e0dca008782d28021e0b3e008783fb8021e10a60087821b8021e086a0087834f8021e0d32008782048021e01ca0087806f8021e095e008782ca8021e05be0087815a80b02010b06a30042c18a4010b05ad0042c051c010b00010042c013c010b04f10042c20bc0f91) (ReplayFast.packedGroup 4 0x6782608019e10a60067821b8019e086a006781a28019e06760067801f8019e09de006783368019e0cd6006780228019e0dca006782d28019e0b3e006782cb8019e0b22006782c48019e0b02006783fc8019e0af2006783f78019e0d4a0067840c8019e0b72006783518019e0c52006782d68019e0d42006783138019e0b52006783f88019e0b5e006782da8019e0b76006782e08019e0b8e006784048019e028e006782768019e0cf60067833c8019e10a20067834f8019e0d360067834b8019e0d4e006780408019e07d6006781358019e0f4a006780488019e025e006780718019e01c2006780b88019e095e006784238019e0552006781588019e00ce00ad8275802b6101a00ad82e5802b60d9e00ad80c3802b6035e00ad8387802b6023a00ad811e808d2010304ed0040c1a8c010306290040c16b4010301470040c1a5c010306a70040c1304010307270040c19b40103066b0040c0114010306e50040c16940103059f0040c165c010305910040c1624010305810040c1fe40103067d0040c19e4010306770040c214c010304350040c013c010302d90040c0b5c010303ff0040c0b24010302c30040c0fec010306cf0040c12dc010300670040c022c010300a30040c15dc010300ad03bd400fe0cda003f8335800fe008a003f8372800fe0b4a003f83fd800fe10a6003f821b800fe07b6003f8042800fe007e008182ce80206015e0081803b80202015f))
def a17 : List (Nat × Nat) := [(31,0x2800fd07c82140ca03c), (51,0x5001f20bb05082140ca03e01e00dc05c020), (59,0x3f410a07f03280f8078021), (66,0x10007e82140fc065), (67,0xaf0428194072035), (69,0xf9042819406202d), (72,0xf90428194062011), (73,0xcf057827c10a010), (85,0x2ec16e0b004702140ca02e), (87,0xbb04281fc0ca03f)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7d9002fc01bc00bd00758219801d60e120075812b801d6087a0075832b801d6087206e8802ac1a8c00ab0629002ac16b400ab0147002ac13b400ab0001002ac214c00ab0437002ac013c00ab0697002ac1a5400ab06a5002ac1a9c00ab04f1002ac1d0c00ab03d5002ac0f3c00ab03af002ac0eb400ab06b3002ac00640d9d00118351800460c52001182d680046028e001182768004600020011842980046086e00118027800460d2e0011834a800460d4a0011835380046002200558278801560e86005581ea801560f92005583a080156078606b28008c00fc0023066d0008c19ac002300450008c1b94002305a50008c167c002305970008c1644002305890008c1604002305790008c1a8c002306290008c16b4002301470008c214c002304370008c10d400230011002ac0fe400ab0055003ac0ce400eb031d003ac1f3c00eb007504064015610a60055821b80156086a005580968015607f200558277801560cda0055833580156008a00558372801560b4a005582cf801560b2e005582c8801560b12005582c0801560af2005583fa801560d4600558314801560b5a005580a3801560cf60055833b8015610a20055803c8015600fa005583d28015600e2005583f08015605de005582c380156096e005582758015603ea005583f1801560eee0055820c8015604220055814e8015600aa009a803ec0fe400fb0853003ec10d400fb0075003ec01bc00fb080d003ec1f6400fb028d0410401e600ce007981fc801e60cda00798335801e6008a00798372801e60b4a007982cf801e60b2e007982c8801e60b12007982c0801e60af200798351801e60c52007982d6801e6028e00798429801e6086e0079821a801e6009e007981a5801e60f9e00798184801e600f201708033c0fe400cf06a50033c206400cf05b90033c1a8c00cf06290033c16b400cf06a10033c189c00cf05a90033c1fc400cf05af0033c16d400cf05bb0033c170400cf05c70033c202400cf01470033c214c00cf04370033c10d400cf03470033c0f8c00cf07cf0033c01f40b950011801f8004609de00118336800460cd600118022800460dca001182d2800460b3e001182cb800460b22001182c4800460b02001182bc800460d4a0011840c800460b7200118351800460c52001182d6800460d4200118313800460b52001183f8800460b5e001182da800460b76001182e0800460b8e0011840480046028e0011833d800460cf20011833b8004610a60011821b80046086a001184288004600ce00118008802ae067a00ab81a3802ae07c200ab81f1802ae0f9e00ab8275802ae0b9600ab8048802ae030e00ab8100802ae049e00ab811a802ae083200ab80d780a72002300670008c19b40023066b0008c0114002306e50008c16940023059f0008c165c002305910008c1624002305810008c1fe4002307f30008c1fdc002306a30008c18a4002305ad0008c051c002308530008c10dc002304350008c21440023004f0008c0044015704c10055c01c4015700910055c04bc015704090055c021c0157058f0055c0c640157034b0055c209c015702df0055c0bc4015705770055c03840b290011803380046007e00118336800460cd600118022800460dca001182d2800460b3e001182cb800460fe6001183fb8004610a60011821b80046086a001184288004601560011809780046081200118008802b601ca00ad8070802b60b1e00ad82ca802b6063200ad81788209a002300ab0008c13bc0023066d0008c19ac002300450008c1b94002305a50008c167c002305970008c1644002305890008c1604002307f90008c15e4002306a30008c18a4002305ad0008c051c0023067b0008c19e4002308530008c10dc002304350008c2144002304af0008c211c002304eb0008c07d4002307770008c093c002302110008c08d4002304190008c02b4002303390008c0c6c0023031d0008c1f3c002304b70008c203400230011004d402b60cda00ad8335802b6008a00ad8372802b60b4a00ad82cf802b60b2e00ad82c8802b60b1200ad82c0802b60af200ad8429802b6086e00ad8027802b6069600ad814e802b605ca00ad8175802b6096e00ad83d2802b60022009a8033c00fc00cf066d0033c19ac00cf00450033c1b9400cf05a50033c167c00cf05970033c164400cf05890033c160400cf07f90033c1fcc00cf07f70033c214c00cf04370033c10d400cf08510033c1a7c00cf06990033c0d0400cf03450033c019c015b04030056c02ac015b012f0056c02b40173058f005cc020401730595005cc0384017304af005cc0bcc017302c1005cc0aec103900ad8429802b6086e00ad821a802b6068a00ad81a0802b6067600ad8277802b60cda00ad8335802b6008a00ad8372802b60b4a00ad82cf802b60b2e00ad82c8802b60b1200ad82c0802b60ff200ad82bc802b60fde00ad8352802b6103200ad82dc802b60d4600ad8314802b60b5a00ad8350802b60c4e00ad82d4802b60fe200ad82d7802b60b6a00ad82dd802b60b8200ad82e3802b6101200ad8276802b60cf600ad833b802b610a200ad834f802b60d3600ad834c802b60d2e00ad8353802b601ce00ad8072802b602e200ad8257802b6108e00ad8179802b6055200ad8158802b6058200ad8275802b6057600ad8406802b60b9600ad80fa802b60d9e00ad80d7802b60fc6070e8055c19b40157066b0055c0114015706e50055c16940157059f0055c165c015705910055c1624015705810055c1fe4015708530055c10dc015704350055c0314015700c10055c211c09d50081842980206086a0081821b8020606820081819d8020605e208268033c214c00cf04370033c10d400cf03450033c0d0400cf033b0033c19b400cf066b0033c011400cf06e50033c169400cf059f0033c165c00cf07f30033c1fdc00cf06a30033c18a400cf05ad0033c051c00cf08510033c130400cf00670040c1654010300ab0040c09ac010307a50040c02440103012f0040c021c0103058f0040c0bc4104d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1ff003cc07cc00f3072d003cc130400f3005f003cc01bc00f304eb003cc0b8c00f302d7003cc0ae40d9d006f802a801be03fe006f8260801be0866006f8352801be1032006f82dc801be0d46006f8314801be0b5a006f8350801be0c4e006f82d4801be0fe2006f82d7801be0b6a006f82dd801be0b82006f82e3801be0b9e006f82ea801be0cfa006f833c801be10a6006f821b801be009e006f8011801be05c6006f816c801be07fe006f8162801be096e006f80458028a00bf066d002fc19ac00bf0045002fc1b9400bf05a5002fc167c00bf0597002fc164400bf0589002fc160400bf0579002fc1a8c00bf0629002fc16b400bf0147002fc214c00bf0435002fc09ac00bf026d002fc1e9400bf) (ReplayFast.packedGroup 2 0x3cc015400f30433003cc19b400f3066b003cc011400f306e5003cc169400f3059f003cc1fdc00f304ed003cc214c00f30437003cc10d400f30851003cc013c00f30697003cc1a9c00f30075003cc196400f3065b003cc197c00f30223003cc095400f30439003cc165400f306e9003cc10f400f3))))
def a18 : List (Nat × Nat) := [(8,0x5001f20bb042819407c03c), (42,0x7c82140fc065), (47,0x11e057823c10a06502f00f802c00e), (51,0x10107c82140ca021), (55,0x4b01f20ee075823810a077037819409e03c), (58,0x5f810007f03d01d80ae03e), (60,0x5f825811e07c83b810a07a032815c07c03c), (62,0xba00bc05d8214042011), (64,0xbb05b82d4142085)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7781788209a00c708530031c10dc00c7066d0031c19ac00c700450031c1b9400c705a50031c167c00c705970031c164400c705890031c160400c707f90031c211c00c706a30031c18a400c705ad0031c051c00c704350031c1a6c00c706990031c101400c700910031c030400c707a50031c130400c7026b0031c0da404ed006181fe80186007e0061834a80186089a006182ab801860d2e00618337801860ae200618336801860cd600618022801860dca006182d2801860b3e006182cb801860b22006182c4801860b02006182bc801860ae6006182b5801860ac6006182ae801860ab2006182aa801860fde006183fa801860d4600618314801860b5a00618350801860c4e006182d4801860fe2006182d780186100a00618276801860cfa0061833c801860cee0061842980186086e006181f4801860d3e0061834d801860d4e0061804480186011a00618306801860e22006183ae801860afe0061818d8018605d200618387801860e9600618415801860d9e006182c38018607fe006183bc801860f2e006180ff802ca009300550024c00fc009300110024c0924009301390024c04dc009306950024c1134009305570024c1a5c0093066f0024c15c40093066d0024c19ac009300450024c1b94009305a50024c167c009305970024c1644009305890024c1604009305790024c15cc0093056b0024c158c0093055d0024c1564009305550024c1fe40093067d0024c19e4009306770024c214c009304370024c10d4009303e90024c01840093083b0024c1314009300490031c211c00c708630031c0ff400c700e50031c12dc00c7008b0031c1d7400c700890031c023400c7060d03884012610a60049821b8012600aa0049801f801260022004981248012600c20049841d80126098a0049803b80126042a0049809e80126026a00498336801260cd600498022801260dca004982d2801260b3e004982cb801260b22004982c4801260b02004982bc801260d4a0049840c801260b7200498351801260c52004982d6801260d4200498313801260b52004983f8801260b5e004982da801260b76004982e080126100e0049840280126028e00498276801260cfa0049833d801260d2e004983538012609d6004980248018e0466006384078018e0b8a006380338018e03e6006380fa8018e087a006383bc8018e0982006383748018e0d9e006380438018e0872006381a78018e01b20063832e8018e01d60063803c8018e04a20063803181f6200f304eb003cc015400f30067003cc07d400f304c1003cc07cc00f3004d003cc1a8c00f30629003cc16b400f30147003cc19e400f30677003cc000400f30853003cc10dc00f30435003cc214400f3026d003cc024c00f30365003cc024400f304110100401be00c607d88033c13ac00cf06a30033c18a400cf05ad0033c051c00cf06790033c19dc00cf08530033c10dc00cf04350033c214400cf07770033c082400cf00910033c031400cf04110033c1e9400cf04c10033c09ac02b10049802a80126007e0049800880126042a004980268012604be0049809c80126026a00498219801260d4a0049840c801260b7200498351801260c52004982d6801260d4200498313801260b52004983f8801260b5e004982da801260b76004982e080126100e0049840080126028e0049842980126086e0049821a8012610a20049803c801260b7a0049839d801260dd20049821e801260e06004980f980952007f066d001fc19ac007f0045001fc1b94007f05a5001fc1fec007f0853001fc10d4007f010f001fc02bc0b390011801f8004609de0011802a800460d4a0011840c800460b7200118351800460c52001182d6800460d4200118313800460b52001183f8800460b5e001182da800460b76001182e0800460b8e0011840480046028e0011842980046086e0011821a8004610a20011800880126099a004980308012604820049813380126049a0049812180126049e0049811680126009a0049803c801260092006784078019e068e006781a48019e07c2006781f18019e00ce006f83e7801be09d6006f82e5801be030e006f80d0801be036a01c48026c19b4009b066b0026c0114009b06e50026c1694009b059f0026c165c009b05910026c1fd4009b06a30026c18a4009b05ad0026c051c009b04ed0026c214c009b04370026c10d4009b08510026c1a5c009b06a70026c1094009b078f0026c1c9c009b04eb0026c161c009b00c503bb4012609de004982668012600aa004981168012600c2004981218012604ce0049812080126086600498336801260cd600498022801260dca004982d2801260b3e004982cb801260b22004982c4801260b02004982bc801260d4a0049840c801260b7200498351801260c52004982d6801260d4200498313801260b52004983f8801260b5e004982da801260b76004982e080126100e0049840080126028e0049842980126086e0049821a8012610a20049803c80126101e004982de801260e760049837480126087a004983818012604aa004980ff801260e5a00498260801260092004d81358013604da004d83d2801360fb2004d802681ed2009306a30024c18a4009305ad0024c051c009306a50024c2064009305b90024c1a84009306270024c16a4009307f10024c16bc009305b50024c16ec009308010024c1334009300610024c0904009302670024c090c009304ef0024c01540093022d0024c01e4009305bd0024c1cec009306e90024c10f4009308530024c10dc009304350024c2144009304330024c1704009308070024c1c0c009302550024c07cc009304eb0024c07fc009304c10024c0b8c009307090024c203c009304170024c091c0093066d0024c19ac009300450024c1b94009305a50024c167c009305970024c1644009305890024c1604009305790024c13b40093004f0024c1a5c009306a70024c0b640093006f0024c0ffc009306cf0024c03bc009308350024c0fcc009300490051c198c014703670051c0dec0061) (ReplayFast.packedGroup 3 0x3e90008c1a9c002300110024c04e4009302150024c0134009300490030c167400c300610031c13ac00c700670031c07cc00c701f50031c10f400c707790031c130400c706e90031c1b3c00c702c90031c10ec00c704390031c1cec00c707310031c012c00c705bd0031c1e9400c704b70031c1ee400c7014b0031c1d740e2100618336801860cd600618022801860dca006182d2801860ff600618024801860b3a0061802a80186007e006180088018602760061809c80186026e006182cf801860b2e006182c8801860b12006182c0801860ff2006183f9801860fee0061842980186086e0061821a80186108e006180318018600c200778204801de01ca00778070801de0b1e007782ca801de0632))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5810008c15e4002305730008c15ac002305630008c1574002305590008c1554002306a50008c2064002305b90008c1a8c002306290008c16b4002306a10008c189c002305a90008c1fc4002305af0008c16d4002305bb0008c2004002307fb0008c2014002301470008c13b40023067d0008c19e4002308530008c10dc002304350008c013c0023) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3f0008c1a540023044d0008c155c002306970008c19bc002305710008c19b40023066b0008c0114002306e50008c16940023059f0008c165c002305910008c16240023) (ReplayFast.packedGroup 0 0x8c01540023))))))
def a19 : List (Nat × Nat) := [(8,0x7c82140ca03c), (31,0x4281fc0ca03f), (38,0xb803bc10a065), (55,0x5d008f027810a05e01f0080034016)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x2dd0024c0b14009304cd0024c0b34009307ab0024c03f40093083b02c7400960cda0025833580096008a00258372800960b4a002582cf800960b2e002582c8800960b12002583f7800960fe60025800880096008e002582bf80096081a002582c0800960af200258351800960c52002582d680096028e0025842980096086e0025821a800960d3e0025834d800960f4a002583f08009605560025817380096101a0025838780096059a00258081800960f560025841d8163a000708530001c10dc000704350001c2144000700110001c0494000700550001c19b40007066b0001c0114000706e50001c16940007059f0001c165c000705910001c1fd4000705870001c07d4000707770001c083c000702130001c082c000705890001c1fbc000707f30001c011c0007057f0001c049c000701230001c10340007003f0001c1a540007044d0001c155c000706970001c19bc000705710001c1604000705790001c15cc0007056b0001c158c0007055d0001c1564000705550001c1fe4000706a50001c2064000705b90001c1a8c000706290001c16b4000706a10001c189c000705a90001c1fc4000705af0001c16d4000705bb0001c1704000705c70001c20240007067d0001c19dc000703e90001c0fb4000708150001c02c4000700b30001c0ffc0007082b0001c0d14000702e50001c15dc000700890001c020c000700030012c1c44004b01710012c184c004b08430012c0094009303750024c061c0b95) (ReplayFast.packedGroup 2 0x700450001c1b94000705a50001c167c000705970001c1644000705890001c1fbc000707f30001c0044000700470001c15fc0007040d0001c214c000704370001c10d40007069f0001c1a6c000704eb0001c0094000703ed0001c000c009307b70024c1d2c0093))
def a20 : List (Nat × Nat) := [(1,0x1f20f004281a80cc065)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1093 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1093 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1093 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1093 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1093 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1093 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1093 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1093 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1093 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1093 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1093 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1093 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1093 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1093 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1093 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1093 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1093 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1093 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1093 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1093 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1093 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1093 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1093 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1093 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1093 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1093 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1093 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1093 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1093 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1093 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1093 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1093 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1093 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1093 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1093 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1093 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1093 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1093 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1093 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1093 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1093 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1093 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1093 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1093 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1093 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1093 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1093 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1093 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1093 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1093 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1093 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1093 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1093 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1093 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1093 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1093 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1093 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1093 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1093 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1093 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1093 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1093 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1093 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1093 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1093 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1093 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1093 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1093 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1093 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1093 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1093 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1093 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1093 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1093 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1093 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1093 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1093 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1093 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 50, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1093 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<5042) : outRef i%2≠0 → outRef i/2<1093 ∧ newAt (outRef i/2)=i := by
  by_cases he0_39 : i<2496
  · by_cases he0_19 : i<1216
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
      · by_cases he9_14 : i<896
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
            · by_cases he12_13 : i<832
              · have h := routePg12 ⟨i-768,by omega⟩
                rw [show 768+(i-768)=i by omega] at h
                exact h
              · have h := routePg13 ⟨i-832,by omega⟩
                rw [show 832+(i-832)=i by omega] at h
                exact h
        · by_cases he14_16 : i<1024
          · by_cases he14_15 : i<960
            · have h := routePg14 ⟨i-896,by omega⟩
              rw [show 896+(i-896)=i by omega] at h
              exact h
            · have h := routePg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
          · by_cases he16_17 : i<1088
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
    · by_cases he19_29 : i<1856
      · by_cases he19_24 : i<1536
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
            · by_cases he27_28 : i<1792
              · have h := routePg27 ⟨i-1728,by omega⟩
                rw [show 1728+(i-1728)=i by omega] at h
                exact h
              · have h := routePg28 ⟨i-1792,by omega⟩
                rw [show 1792+(i-1792)=i by omega] at h
                exact h
      · by_cases he29_34 : i<2176
        · by_cases he29_31 : i<1984
          · by_cases he29_30 : i<1920
            · have h := routePg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
            · have h := routePg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
          · by_cases he31_32 : i<2048
            · have h := routePg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · by_cases he32_33 : i<2112
              · have h := routePg32 ⟨i-2048,by omega⟩
                rw [show 2048+(i-2048)=i by omega] at h
                exact h
              · have h := routePg33 ⟨i-2112,by omega⟩
                rw [show 2112+(i-2112)=i by omega] at h
                exact h
        · by_cases he34_36 : i<2304
          · by_cases he34_35 : i<2240
            · have h := routePg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
            · have h := routePg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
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
  · by_cases he39_59 : i<3776
    · by_cases he39_49 : i<3136
      · by_cases he39_44 : i<2816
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
            · by_cases he47_48 : i<3072
              · have h := routePg47 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
              · have h := routePg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
      · by_cases he49_54 : i<3456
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
            · by_cases he52_53 : i<3392
              · have h := routePg52 ⟨i-3328,by omega⟩
                rw [show 3328+(i-3328)=i by omega] at h
                exact h
              · have h := routePg53 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
        · by_cases he54_56 : i<3584
          · by_cases he54_55 : i<3520
            · have h := routePg54 ⟨i-3456,by omega⟩
              rw [show 3456+(i-3456)=i by omega] at h
              exact h
            · have h := routePg55 ⟨i-3520,by omega⟩
              rw [show 3520+(i-3520)=i by omega] at h
              exact h
          · by_cases he56_57 : i<3648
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
    · by_cases he59_69 : i<4416
      · by_cases he59_64 : i<4096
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
            · by_cases he67_68 : i<4352
              · have h := routePg67 ⟨i-4288,by omega⟩
                rw [show 4288+(i-4288)=i by omega] at h
                exact h
              · have h := routePg68 ⟨i-4352,by omega⟩
                rw [show 4352+(i-4352)=i by omega] at h
                exact h
      · by_cases he69_74 : i<4736
        · by_cases he69_71 : i<4544
          · by_cases he69_70 : i<4480
            · have h := routePg69 ⟨i-4416,by omega⟩
              rw [show 4416+(i-4416)=i by omega] at h
              exact h
            · have h := routePg70 ⟨i-4480,by omega⟩
              rw [show 4480+(i-4480)=i by omega] at h
              exact h
          · by_cases he71_72 : i<4608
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
            · by_cases he77_78 : i<4992
              · have h := routePg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
              · have h := routePg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<5042 → wantedMask (newAt (0+i.val))=get4 s21 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<5042 → wantedMask (newAt (64+i.val))=get4 s21 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<5042 → wantedMask (newAt (128+i.val))=get4 s21 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<5042 → wantedMask (newAt (192+i.val))=get4 s21 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<5042 → wantedMask (newAt (256+i.val))=get4 s21 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<5042 → wantedMask (newAt (320+i.val))=get4 s21 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<5042 → wantedMask (newAt (384+i.val))=get4 s21 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<5042 → wantedMask (newAt (448+i.val))=get4 s21 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<5042 → wantedMask (newAt (512+i.val))=get4 s21 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<5042 → wantedMask (newAt (576+i.val))=get4 s21 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<5042 → wantedMask (newAt (640+i.val))=get4 s21 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<5042 → wantedMask (newAt (704+i.val))=get4 s21 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<5042 → wantedMask (newAt (768+i.val))=get4 s21 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<5042 → wantedMask (newAt (832+i.val))=get4 s21 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<5042 → wantedMask (newAt (896+i.val))=get4 s21 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<5042 → wantedMask (newAt (960+i.val))=get4 s21 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<5042 → wantedMask (newAt (1024+i.val))=get4 s21 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 5, newAt (1088+i.val)<5042 → wantedMask (newAt (1088+i.val))=get4 s21 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1093) : newAt i<5042 → wantedMask (newAt i)=get4 s21 i := by
  by_cases he0_9 : i<576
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
        · by_cases he7_8 : i<512
          · have h := newPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
          · have h := newPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
  · by_cases he9_13 : i<832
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
    · by_cases he13_15 : i<960
      · by_cases he13_14 : i<896
        · have h := newPg13 ⟨i-832,by omega⟩
          rw [show 832+(i-832)=i by omega] at h
          exact h
        · have h := newPg14 ⟨i-896,by omega⟩
          rw [show 896+(i-896)=i by omega] at h
          exact h
      · by_cases he15_16 : i<1024
        · have h := newPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
        · by_cases he16_17 : i<1088
          · have h := newPg16 ⟨i-1024,by omega⟩
            rw [show 1024+(i-1024)=i by omega] at h
            exact h
          · have h := newPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
