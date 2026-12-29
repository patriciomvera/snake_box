import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x30b824530acc2a06b41ab06a91e146ed1ed47811ba181c604477c55548251ea47751b7223c30e0c251dc0ad02b10800241250093e22211da46d02f20bcc52c0bf42f646cc27609c8273187023508d061a18641e5066419614781b209501640c9c18f08b822d0c88320063022b08a417b else 0x47c51e446f8cd52a28a862a08a8129aca6729cccb832e8cb532dcdfb26149c326f4c5a26f0c5931608da2490922378524248d51f0478d1bd1f5c7dc1f047c61ef8caa1f207bf32ac7c534e0ca91ba46e71b94448111cc4e1118c48311d1ef47891bc0c5431830d0c332f9cbe50cc0246) else (if page < 3 then 0x3f30edf3f1441b10604170c6cf6d3c80f643d8ced53c78f1d0818efc3be4ecc3b2d2564955253493924548d121d47d11e74704d552f14bc42f08bc14951252493523848491f347991c02eb4bac2e74d3b2e70d3a2e84d3d37f9251493122c2cf8b4b37c8b362cdcde8492d2364869210 else (if page < 4 then 0x3e28f5e3260cbf3338ccd33310f543c4f3c3ced1172fe4c002fe0bf72ff10ed43b0b8f2e54b922e44b903eccacd2b3d0af28d8a5228dca4028e8a3841d49b026b49ab3d3c9383cd50763cd107441c8f3141c490b2438f082270ee73b907a01e987a2184c6143cb8f2c3cac5e13c14542 else 0x3aa0ea73a98ea5436ce9543590d2435516a435d1953a38e8d3a2d0be4565158456ce4d3908e44390ce13383ce1142750a242710a3450113e380d090464110f443510c3698d9d3688da0367cd9e356101344d5017404913944d0d45351916534c4fe24424fe4441ccd83e3cf844410f8b))) else (if page < 7 then (if page < 6 then 0xebc3e90f3037b0de837f0dd83750dc437c0d6c40a0ff83f710843e80cfc3cb0edc3ab43a8bdb3b08ebd3abce9939ece6e3958e193828dff37ccde936b8d64354cd3e34b8ce23184bcf2eecba22a5ca75273094922c47ea1f2462a156844e0ccc24c07d41ae3aeceb93ae0eb63ad4eac else 0x1ca47201c9471f1c7471b1e487891e087741d5072217185ca16f85a516505911430e6438b4e233a80d8935d8d983224b852dfcb792dccb8e2d8cb522ae8acc288ca181314a1128049e2267c99626409ae260097125948f8169c41210383f60fe84010fb03e20f643d50f3c3c70ed03b3) else (if page < 8 then 0x269c995268c98f263899925f897d25f097425a4962255894e252c8f723d88fb23908c139a0e6538b8e293890d8b35f8d783228b862de8b742d90a1928089ef278c9a02604966254c7871e047801e1077e1e2c7721ddc76f1db875f1d6c7531d487511d407471d147341cc87311cc072e else (if page < 9 then 0x69819d064818d065528e4a3528a4a18e7c3a74e5d3970e2738cce2138c0e20387ce6a399cd9235f0d8e35ecd7a35c4d80325cc93321cc853200c8c2e10b8d2de0b892ddcb722dc4b762dbcb7c2d9cb602d58b0b2c14ab8285ca272858a152840a142834a1b28149fc27b49e6277c9d6 else 0x4428f0b43c10ef43b8ec8442d03d40e903940e0fab3e8cfa23e84f373cb4f183c54eea3b88ee03b64ed33b44ece3e94f303c98eda3b50aa53988e5b396894837f0dfa37e08ad2fd8bf52fd0de337f4de718a4d3930dc4fd139cd3c3158c4f31342050464c573140c0f11f846f11b822f)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x3da10c23e7803b2ef8f953c9518232d89aa4604ba73129183411903b4548fe842c119e467519c41e507c447511b464518f414118045f917c40dd0454111194462d188410917f45f517b3ff0ffb45a0ffa44611643f590fa43e4fd445550f83e7cfb13ec116c3ebd15a4558c203c38f0d else 0x3ef8f5c061827501140363208ca32a1cd1032bd0e43e700483e510353e6843910801af0c4c8913eb0e9f1ebce6d1ec0a4b1eac2ec3798eb01074fad3bad03640cd1363dd4cc243850cc41f90aa290c3323f04f9940c504141c10d940890a90cc4a304050a351f7402606d10a70954e4f) else (if page < 13 then 0x245128022f091626c927f49f127b009526849752573a78e8f369cda83390c9b2e60ad826d0db9339928500a003144b4c9d3664d0d2ea8d1235104591d607710a542013d9d0a544bd12e3e24ec936701d40b382cc0b440003b1026c2800d770c3004610a84423fa4bbd0bfcfc03dd0b93 else (if page < 14 then 0xaf82c0083820d3374ba52d04a8d3504e081f8031e17b033511b4008386ce1c3874e58395ce593940e5136bcdd936ccdf637dcdb237786fc20208073a1ce833af0ead4a4529036e928f3438d153394ce7343cd164a30c0d4a20c0e4a24b974a10ae82cacb964a0ca554a08a572b5d281 else 0x28bc24e097018414c404e1f6c26036dcdb82914d11327832f002445138f4e37376cd651bf828235cce4036d0ca50bdd047454516e36c0cbb365cca11cd8dd8375c458003480620087f6003046911944620ad492e24d489809e0611184060e182460a0b082c70b242c60b142bf0b282c3))) else (if page < 18 then (if page < 16 then 0x17d05ed2980a59425d00f3690fdc4030f7b43510bb42651a2468d0cf45e5010466c7d126d443f271c9b8247491c10f891e246091b36a8e903ab8dab394c44110b84433b010cb40990c543190ab2db82b21f50280290403438f825b10b0a53061c6cb3d7ceb309607d529942810a5026e else (if page < 17 then 0xc48f7e1f1c7a31e946d91b7c6e02ee91a13dfca922a58f8242106cd1b4c7e51fa506441fcf8042590952cb87bb2f347e82a4cbb542d50ac42190874334fd93de9025409ce5436a4e52403900d40a10ad4368b9a2cc4e911ef0dac40b90ae43790e945d917746651784668ada1b78b2d else 0x40c816640bc80a2a1004940fcc46311448f31482fb0948a783cf85fd09447d309ecf913804eab09dc2bb009c2eb10c42b336d50b61bc87aa10cccb926d89b70c2ce1e355030f0ba872a10d07b135587cf2f387b30bb8f8e3e34ec128c508e11307ac1eb8faa1ea42571f30bb809e8eba)) else (if page < 19 then 0x3ff4ffe0af10343aa4054392828f391c6d41ba0c990a7c28d0a74db13e90f760128f4038d42bd424c29344ece3f0a0c056014c27f44cc3fd1b706ea099c0501d8c6e60a110a41078f65317517a4408c513a90165420427d0be86fa0b3c1b61b3108006dcef03bbc3820a886d1406c6d0 else (if page < 20 then 0x184035291c05543ac26b01482911fc4e6b1b8c28a1b5827e29186e41bb47ed09a82880a942870a182960a602a41b54cb40180c5b09b4db6292028e0a5c2a30a14051335111f0a482a62940a490a8027c3b0c2994438fea01dc2700a2c259427828c08d908f31247f03888e414504d0b else 0x4a4828907d8a2c0a40c4b4060a4c29340621b3829e)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x17ce4601812a942bc3450aad0ea3ae86cc1b146cb0dc074926b06d209c83714aa4a661ba51860a748f50a6c6dd0add11f0a5023b1b7c76b1da07dc0ad90482dd030540412a90a302761df92a936c46ee0a712a9011c6da09ec00009d428a3edc2740dcc27d389028b390025c00c827c else 0x4aa52a910d52a943b82834aa40524aa52a92f0cbbd4aa43aa3308e9b4aa52a94aa52a94aa52a94aa4c5e0f64bc036b92a935c52a94aa52a94aa4288313d2a94aa52a91b7829836012a94aa52a932c07974aa52a90ad52a90a592a9394c2970ab0eb228b806132dc6e32838c571b6074b) else (if page < 3 then 0x4aa52a94aa52a94aa52a94aa52a93ce12a94aa52a94aa52a94aa52a94aa52a9283d2a94aa52a94aa49ad4aa52a94aa52a94aa52a94aa52a94aa52a909f92a90a18e3f09bd2a90a1c9f51b1c0634aa52a94aa52a9099d2a928242801ea027842900551ea52a901147b00dd8baa00d1118 else (if page < 4 then 0x4aa52a94aa52a94aa52a94aa52a901892a93ea8a464aa52a94aa52a94aa52a94aa52a94aa52a945652a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa4c604aa52a94aa52a94aa52a94aa52a93b4d2a9 else 0x4aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a9))) else (if page < 7 then (if page < 6 then 0x4aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a9 else 0x4aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a9) else (if page < 8 then 0x4aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a9 else (if page < 9 then 0x4aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a9 else 0x4aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a9)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x4aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a9 else 0x4aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a9) else (if page < 13 then 0x4aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a9 else (if page < 14 then 0x4aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a9 else 0x4aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a9))) else (if page < 18 then (if page < 16 then 0x4aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a9 else (if page < 17 then 0x4aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a9 else 0x4aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a9)) else (if page < 19 then 0x4aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a9 else (if page < 20 then 0x4aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a94aa52a9 else 0x4aa52a94aa52a94aa52a94aa52a94aa52a94aa52a9)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0xd605b026812e7813409600bd604f026812ed813c09a04bc7033811c00f8e04f023801f3813c08e007a08476821119d847e7611d9d8446740ba03d00f807803b019006a740ba03d00f807803b015006a6e11dee03901b805e5e12d97847e5e11d9784465c0ae03700f806002f015009a5c0ae03700f806002f015003a5c0ae03700f806002f013003a5a11d9602b00d803c01800b405400c9602b00d803c01800b404800c9502a80d403a01700ac04400aec05e02b005eb01d80b4057ac05e02d015e901c80a404b1f08ec7c2231e04f00f804001f00d005801d1e04f017804001f00d005801d1e04f017807c02000f806802d1e04f017807c02000f806801d1e04f017807c02000f805801d1d088c7013805c01e008003a01a00647013805c01e007403401400647013805c01e008003a0140065b01d80740376c03a01b005f601d00d802ed807c03a01bec03e01d00dd900c8054013b807c02e007f806402e007d403a01900ac40120050010004401c00c004440120050018008002200e00643811c04e017004001e00a0034f017807c01f3c03e00f003cf00f803c0177807c01e00b9e02f008803e7807c02200f9e011007801e7804401e00bf804401e00bc8044012007,0xe280dfa0dcc0d9e0d700d410d120ce40cce0cb80ca20c8c0c760c120bae0b980b6a0b540b3e0b280b120aae0a4a09e609d0096c090808a408770849081b07ed07d707c1075d06f90695063105cd05b7055304ef048b045d042f040203d403a70379034c032002f3028f022b01c70199016b013d011000e200b400860058002c0000) else (0x2e211fb88476e2111b803c010007103701b00d0050b803c010007103701b00d0030b803c010007103701b00a0030b803c010007103701a00a0030b803c010007103601a00a0030fe06f02780bf7819c09e02ffe06f03580bff81bc0d604ffe071037813f881bc0ce04fe206f035813ff81c40de06bb603b00f807003681a80c802cfa06d02680b7881b409a02dfa0710368137681ac09a02dfa06d0358137881b40d604db403a00f00690330190090028f207103480a7881a40ce029f2071034819ec214fb08506c211fb08476c2111b003800c205e02e01600a0020b0038010006102f01700a0020fe05f027807ff817c0b601fbe05b027807ff817c0b604ffe06102f807f0817c09e01ffe06102f813f0817c0b601ffe06102f816f0817c0b604ffa05d02680770817409a01dba05b02680778814409a011c20510268047881840a204da204f02680478814409e04dc205102781369e11fa784769e111a701b80bc050027812808c00ea703380dc05e028013c09400ecf037813c0979e05f027812f3c09e04b023df027812c08f9e051027803ed813409600b,0xcce0cb80ca20c8c0c280bc40b600afc0a980a6a0a3c0a0e09e009b209840956092808c408960868083a080c07de07b0074c071e06f006c206ac06960680066a065405f0058c055e0530050204d404a60478044a041c03ee03c0039203640336030802da02ac027e02500222020c01f601e0017c011800e900ba008b005d002e0000)) else (if page < 3 then (0x35c16e09f04beb827c12e087d704f826412fa00b0050024411c08c0086802c01400910470220021a00b005002441180880086702b813c08f045021801d9e0af04f823ebc13e08f045e782bc12208fcf04f824411f3e091047821f3c12208f045d7824411e08bca055026811c08c045802b24152091044e48264122089a9048822410f32091044821efe17dbf85e6fe171bf8586fe14fbf84eefe12fbf847efe11dbf8446fc0fe04001fc0f4076037017afc0fe04001fc0f407603700fafc0fe04001fc0f407602f00fafc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fafa179be85c6fa161be8506fa12dbe847efa11dbe8446f80fc04001f40f406c02e00f2f80fc04001f40e806c02e00f3f81ec0b603bfe07b035816fe81ec0b603bfa07b035816ff81f40f603bfe07d03d816ff81f40f606bbc85c6f2161bc84def00f804001e40ec07403400e3c81dc0d2039f207703a81a7f81dc0ce037fe07903b80dff81e40ee067b88586e2141b884bee212d,0xbae0b7f0b500b210acb0a750a1f09c9099a096b093c090d08de08af0880082a07fb07cc079d076e07580742072c0716070006ea06d406be06a80692062e05ca05660502049e04880472045c04460430041a040403ee038a032602f802ca029c026e0240021201e401ce01b801a2013e011000e200b4008600580042002c00160000) else (if page < 4 then (0x3841a20cf048f703781a00cf065031811ddc0de068033c19408e02777833c11e04fef06f833c09fde0d1067813f7c1a20cf027f7834419e0c7d1067832c18fd60cf065822f6c19e0cb045f5836c19e0cbd7063821c08fce0d7063811f3c18e087023e4831c10e047d7064831c08fce0cf064831f5c19e0c9063df02f01760b20550268075f40be05e02ec1640aa01d7d02f81780bb0590268075f40be05e02ec15409a01d7d02f01760b20550268075e80bc05c02d41640a404a5e02e016a0b20520250069e80bc05a82c814809401a5d82dc16a0b3be05802bc1540a604700bbb817c0b005782a814c02eee05802bc1540a604700bbb817c0b005782a811c02eee05f02c015e0a604700bbb817c0af055029811c02eef05882bc157d80bc05802b41540a40167602f01600ad0550230059d80bc05682a814808c0165682ac14a08dea05d02b01560a204500abac15e0ab045f582ec15e0abbb05782ac117d60bb05682afac15e0ad055d782b415608bbb05782b4157d00b005482981480880147402e01600a90520220051720a905382279816c0a8053828810c026b7057829c10f5e0a9053821ef814009f04d025811c01ede05f028013e09a047007b7817c09f04d025811c01eda04f0270136092045006b6817409c04d824811401adb05d826c117b609f04d822eec13e09b045ec028013209604a0220031b20b904c82275816c09804b824810c016,0x105210230fcd0f770f480f190eea0ebb0e8c0e5d0e2e0dff0dd00da10d720d430d140ce50cb60c870c310bdb0b850b2f0ad90a830a2d09d709a8095208fc08a6085007fa07a40775071f06c90673064405ee05bf059005610532050304d404a5044f03f903ca03740345031602c0026a021401be01680139010a00db008500560000) else (0x8003f41f40f407602f00f90007e83e81e80dc05e01f2000fd07d03b01b80bc03e4001fa0f4076037017807cfd076837417bfc0fb07903a81b40ba03d7f83ec1d60bbfd07d836c177fa0fb07582eff41f60eb06dff83f41f60bbff07e83ec1d70007c83d81e80e806c01e2000f907b03d01d00b803c4001f20f60740360170078ff07b835c16ffe0f7073835fe41ee0e706bff83e41ee0d78003c41dc0ec07403400e1e20ee07603a01a00b00384001e20ee07603401600708003c41dc0e806802c00e1fc0f007783a81cc0ce0377803bc1d40e606702b80ddfc0f0077839819c0ae0377f83bc19e0afff07783ac15fe20ef06782bffc1e20ef057ff83c41de0cff107783ac19ff80ed07503901980ac0367883b41d60adfd07883b41d7f20f10748327e41d20e7064f883a41ce0c98003841bc0dc06c03400c1c20de06e03601a00a00304001c20de06e03601400608003841bc0dc06802800c10007083781b00d00500182000e106e03601a00a00307f037c1b40d606702780bdfe0df067827ffc1be0d7067ff83841be09fe106f833c13ffe0e106f833f841be0d7067f003741b40d406602700b9f80e006e835019809c02e7e83841ba0dbfa06f03701b60ca04d016b841b20c904cfc83841b20c9e106c835c133c20d906b8327c01c00d10660320120050f10708344123c20d10648247c41c20d1064f8834419e091,0xfec0f950f3e0ee70e900e610e0b0ddc0dad0d7e0d4f0d200cf10c9a0c430bec0bbd0b8e0b5f0b300ad90a830a2c09d5097f092908d308a408750846081707e807b907630734070506d606a70678062105cb0574051d04c6046f041903ea03bb038c035d032e02ff02a90253022401ce019f01700141011200bc008d005e002f0000)))) else (if page < 7 then (if page < 6 then (0x3cc1580900160043801460900300042e814609001d0043f813c09003f0078021f809e04801f003c010f304f024003c010e004f02400c001e0085d027812003a00f0042b013c09001600780214609e0480078021e60980480060021f809304801f0021260900398043c012609003800439412609000870024c12006000867024009c0130085d024c12003a00857024c12002e00856024c12002c00871c18dc7023404103fe07ffd03efd81efdc0efe6073f1038f781bfb40dbd606be9034f3819f840c3be05fdd02eed816f640b3a2051cd026df80fef407b7603bb1018d780beb405b5602ba7013d080867c03f3601b9700bc880463c01f1600b89004c3801e000ff07d03d81dc0de03f4001fe0fa07b03b817c07e8003fc1f40f606f02f80fd0007f83e81dc0de05f01fa000ff07b03b81bc0be03f4001fa0fa07a03b01b807c,0xa0209c6098a094e090508bc0880083707ee07a50769072d06f106c206860657061b05df05a30567052b051504ff04e904d404bf04aa04950480046b04560441042c0417040203ed03d803c303ae03990384036f035a03450330031b030602f102dc02c702b2029d02880273025e02490234021f020a01b3015c010500ae00570000) else (0x2e815c09e01d00b803df80ac04f01f005801ef3056027805801ef005602780e002c00f7002b013c060016007ab815809e01700b003df80a304f01f003d4609e039807bc014609e038007b8014609e030007ae814609e01d007ab014609e016007bf81e009803f01c0031e60f004c01c0031e60e004c0180031e00ba04c01c0074018ae04c01cc05c018f30560260058018fe07981f8027f809303e01cff01e009303e01c3c01260730387e039412607cfc070024c0f8060f0070024c0e0060e5070024c0c19c093039813bf017409303e00ebe017409303c00eae812607301d7802e812607001d7282e812603ae005d024c0c003ace05d024c09c03af005a024c0e0034e505a024c069f80ae04981f005d5c09303980bbcc15c02e009f802b81260700177002b81260600175d02b812603a0177e02b012607c01656024c0e602cf0056024c0e002ce5056024c059c00ac04981800599c0ac0498138059740ac04980e80595009303980a2e813009301d0063f81e609003f0043f01e609003e0043f81e009003f01c0021e60f004801c0021ca0900398043cc1c00900300043801200730300043cc19c0900270043381200730270043cc17409001d0043c017409003800e80215c09003980b8021e00ae04801c005c010,0xeb20e690e200de40d9b0d520d090ccd0c9e0c620c260bea0bae0b650b290aed0aa40a680a2c09fd09ce09920963093408f808bc088d085e082207e607b7077b074c071006d406980669062d05fe05cf05930557051b04df04b004740445040903cd03910362032602ea02ae0265022901fa01be01820146010a00ce008500490000)) else (if page < 8 then (0x3f81e60ac03f00b3f815807e03980b3f01e60ac03e00b3f81e00ac03f01c0059f80f005601f00e002ce505601cc059f80e005601f00c002ce005601cc0c002cf007002b00e006001679833815804e0167982e815803a0167802e815807001d00b3cc15c0ac01700b2b815807301700b33815c0ac02700b8059fc0a803f01cc051f80a803e01cc051ca0a803980a38015007303000a2b815007301700a3f814607e039fe028c0f8073fc078028c0f8070f8078028c0f0070f005181cc0e1f80e005181f00c1c00a30398183c01c00a30380183381460730277e02e814607c01d5d028c0e603af005d028c0e003ae005d028c0c003aae05181cc05dc00ae051818005d9c0ae051813805d740ae05180e805df80ac05181f0059c00ac0518180059740ac05180e80595c0ac05180b8059f809e03e01cc03dfc0f004f01f80e001efc07802780f807000f7983c013c07000f7802780e607000f7282780e601efc07002780f806000f79838013c06000f7002780e606000f78038013c070030007bcc19c09e027007b3813c073027007bf817409e03f00e803df80ba04f01f007401ef005d02780e003a00f7002e813c06001d007b8016c09e03000d803d740b604f00e806c01efe05702780fc02e00f7e02b813c07c017007ab813c073017007bc015c09e03800b803dc00ae04f018005c01e,0xf820f460f0a0ece0e850e3c0e0d0dc40d880d3f0d030cc70c7e0c420c060bbd0b810b450b160ada0a9e0a6f0a400a0409c80999095d092e08f208c308870858081c07e007b10775073906fd06c106850649060d05d10588053f050304c70498044f041303d7038e0352031602cd0284023b01f201a90160011700ce009200490000) else (if page < 9 then (0x8e027003c700b801e3803c00f7007801e6007e2c703e046efd6069dcbc64bfe07e03e00fc07c03c7f03f01e607e03e7f03e00fc078039fe03e00f8078039ff03e01e007e03c01c3f81e60f003f01c3f81e007e03981c3f01e60f003e01c3f01e007c03981c3e01e007803981c3f81ca07e039fe03940f8073fe07983800fc060fe07001f80e6060fc07983800f8060fc07001f00e6060f307803800e0060f007001cc0e0060e507001cc0c1fc0f306701f809df80f306701f009df80ce03e01cc09de60f006701c009de00ce03981c009dca0ce039813bf81f80ba03f01f0075fc0f305d01f8075fc0ba03f01cc075f80f305d01f0075f80ba03e01cc075fc0f005d01f80e003afc07802e80f807001d7983c017407001d7802e80e607001d7282e80e603af307002e80c003ae005d01cc0c003af306702e809c03afc05b01f00e6036fc07802d80f807001b7e03c016807c03800d3f815c07e03980bbf01e60ae03e00bbf015c07c03980bbe015c07803980bbf81e00ae03f01c005de60f005701c005de00ae03981c005dca0ae03980bbcc1c00ae03000bb8015c07303000bb3815c07302700bbcc1740ae01d00bbc01740ae03800e805de00b605701c006c02e,0xe0c0deb0dca0da90d8a0d780d600d480d300d180ccf0c930c570c1b0bd20b960b5a0b1e0ae20aa60a770a480a0c09d009940958091c08e008b10875083907fd07c107850756070d06d106950659061d05d4058b054f051304e404a8046c043003f403ab0362032602ea02ae0272022901ed01b101820146010a00ce009200490000) else (0x748364193920c7044f4832418fb20c9063e8832418fcc0d6067032018e086e5064d9828eac1474e0a3a5051d9824e6c1272e09395049e582ac1175609b045d582341173608d045e3829c10f8e097043d3825c10f8e08f043e3822410f4e089043cb822410f46093a3045c9822e4c10f16087e6033f6073ee073ea073f606b015fb03781afd81b40d7bc0da06bce047013f7033811f7819c08fa40ce047ee069033f3035f3033fb02d806fd817c0b77c0b604be6013b6013e605bda05d026ed0288136e814409b4a06501a80b404e025802a6801728136a8136681276013b804ea013ac01e00b,0x72f070d06eb06c906a70685063c0627061205fd05e805d305be05a90594057f055d053b051904f704d504b30491046f044d042b040903f403df03ca03b503a0038c037803640350032f030e02ed02cc02ab028a026902480227021301ff01de01bd019c018801740160013f011e00fd00a60092007e006a00560044003200200000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0xe506782bc12408f8003e41ca0e106b82e3941c20df067824a5c0ae03901b80c803e01d80dc06002f011004801c004bf03f810007f03d01d809e03ef2070837c1a809f0497282c015e0ad048822f6203978e067027df807282f016008b01669c3398396f80fc04001f40f407102d81340797007802000fa07103701a009e04de80717075039abf028fb01780b0056828ff81f00f707903981adf40be05d82c815409af3059fd83cfdc1e7ea0f3eb06582afec1d60abfb075832fb41d60cbfb07683afbc1da0ebe5052fa8397b41cbd20e5f207503981c80a2f3051f5828fcc1d7e60e7eb073f2828fcc1cbd60e5e7072fd836c137be0db04dfd837c1b7ba0db04dee836c197be0dd06dfb835c12fee0d7063ef835c18fb20d704bfb83641afb20d7063f903681ac0d404979824f6c127e60dbd7049f9835f6c1afd40da066032c11404ae9064822764192089,0xa5c0a2009d6099a08e80884083b07f207da07b7076b074606d506640632061a05de0595054c05370522050d04f804d604b404920470044e042c0417040203ed03d8039c03870372035d03480333031e030902f402df02bd029b027902570235021301f101cf01ad018b01690147010b00f600e100cc00b700a2008d004400220000) else (0x1bc0be050027c134096de05f028013e09604744008e0300100044018007ac04e01b00b803c01800b405402000e806801955009e0110078012aa0440120050018008003a0190088038009e0093038013b4e03940e2051027e9c0b803c01980c804001f40f20710370140061bb8d8a05a02b6f02f813e000ff07d03b81bc0bef2070837c1a80cf04955402780bc01e004f206f835019e09f0497903c41de0e4067828bfc1f60f707903901a80cb051024a20050027813406002d010007c0239c0930480043381260079702b80ce04701f00c005e00e9b01cc07c03801b809b9419c093fc067024c0f99e0be050024c03db14126073cb049807b6202b812602e9e049807bf012008003e81e809e04d01e00c005a02000e804401dfc0de067fe04981fa000e1068033c1920b00500244118010f1077839019e093e706782f81600af043ff83c81de0e4067828a000ff07703901bc0d705f02ec145c706b833f7c19e08f8003fc1e60cf05f013e000ff07e83ac1bc0cf05f7f03ec1d40d705d7803b41d40e406602b2000f107703a01a00b08003c41d60d005f02c015e08e0176f027803fd817c0b805b82c812de40ba05a02cc144092f2077839019e0af0517f03f01f00f20780390147fa0ee07583281760ad0554001fa0fa07a03b01790007083781b00d00504001e20ec07403401617c09e00feb06782f81600af047022c05dbe0d704fdf02c015e0a304700bac008003081780b8050010554005001800910048013c0600200088030011e20ee07283401611002800c00400110070033c01ca070,0x120111b8116f1118108110420fb50f860f470ead0e7b0e5a0e100dc70d880d3f0cf60c860c150be60bc40b600b160af40ac50a890a640a420a1009ee093d091c08fa087c084007f707ae073d071a06f806ae0657061b05d20588051704f604ad0464041b03c5036f032502db02910270020d01eb01a2014b011900b5007900220000)) else (if page < 13 then (0xbf45d105400a2fd174efd02b015002c0145f805400a2fd174415802cbf05d1b50581b4c57fafc08a043002800c0048103e1d3064b7d0b4fb483f81f807e03e76b07c01e3811bb41c0060dde0e00306b106b03500ac054d6069b067013b2402e8075880168034bf00ac01671637683900c9b10d360d402a672324d54043001800955011400a00271819dc60274001fa0e407083781a80d006382800c1b141fc0f203f01900b4056be03f00fa0730360170079b141fc07e03981900ad0007e03c81c20da06a033018e0a004e02480b9fc0fa07b03301900ac054011004b2502e813c03a00f4001f80de06e033c14009e03e018003df808003e81e80a004d02500f005a01d0064a80d403a01700ac04400acf057828812408f8003c41dc0e8072035019e0b0f107203501a20cfe407083501a20cfe406a034419e091db067832c1900868003901c20de06e035019e0a00306402a013008904300233015809c04682280199809c048023411400ccc056027012008d0067203501980c8a2049022810d1c01e008003a01300670033c13e092047818005d00070837019e0a004f81c00c12e03f813c07c03001780a801d55009e01f00780123809c02e00f005a02000e80680237004001fc0e206802780c0023d60db05f02f01760aa04d5f810007f039813c07d1e04f017807c03b010007c03a00ef605f02e016e0a604b68833c11fe60be05e02ec13403a,0x104410120ffa0fbb0f960f640f4c0f340f1c0ed00eb80ea10e8a0e4b0e260df40dcf0d900d5e0d390d140cef0cbd0c8b0c730c410c0f0bf90be30b650b0c0ab50a6909d10962092308a5081b07c40788072406e806ac0670063405c3057a053104e8049f0470044103f703a1033d02d9029a022901c5016f012500b4006b00490000) else (if page < 14 then (0x11106601b00b805002681280191f06601b00b805002681280191d045012805401a007003001711045012805401a00700300171188120d00287c03a105f02f007c03ce806ee0b801c6ec34d05800c243111c1bc0dc02f01724383b00d9920bec140020b4811c00eb4c09800c5802aa824812001200857e2aa824802560012008a043004001400600276a39f83c81e007203874107903c00e4070ed00f207801c80e1da8e820f203976839f83c80e5d0c1e4072ed474107801c3a183c00e1c0c1d40e607201a80cc064e8471707503980d4066e8470307503900d4064e8071707501ab9f03a80d5d08e060e607201980c9d00e2e0e60335d22d3828813c02200f5d22d48288045740b4e0a201176907f03e00fc078ed20fc07c01f00f1dac1fc07eed60fc03e76a3a1f683a0f4038183900c9cf8e2fb141b40d602d015b771b141ac056d620da06a01680a9bb8d620d402a6ee06d03580b4056dd80d602b6ec362e9c3398320091a70cbfa68190048d34673c460ba01d64a311e4a05d02d8074036c900b601b64a31082e8075920c43888bf20ae0176222fde2005700bb1117e4168034c405f9,0xd290cc50c610bfd0b990b670b1c0aeb0aba0a6e0a490a1809f409cf0983095108eb089f0860082107ef07bd07980766074106e8069c0650061e05f905ad057b052f04fd04cb048c044d0428040303eb03d303a10389034a031802d902a702680243022b01f901e101bc01a4017f01670128010300d100b90087006f004a00180000) else (0xee05f02bc15a08e04580ba20050014808002200e00664805f82bc0bc05c011008003a00e00666032813408e04581b00a0030016807402200c005001f2404d816c07601f00c804c016ba01c7051024810c0670090012c007103081780b80500106c02e00b405402000e806802200ce060f207503981c8064e8470307503981c8064c400ee06782f81600aa051024805dbb00b4056be051027cf025803fc81c80d406382880e4066032015009004701100480140060025d22aa828813c02200f004a000f107703b01c80d406782c00e10007e83c81e20e406a033c1600a203874038b81a80cdbb41e40e406a034419e07203801900c174013c02200f4700b604b01e008003a00cfc07203501a20cf03e01c00c1000728340160070dda10007e03c81c80d4068033c16007c03c01c80e0064e801c707203240c8056027c780bc03e010007c02c00ee80717051eee36283681ad0007e83e81ca0dce8470307201a80cc064e8071703881bc09f0007e83c81c80e106f03401400920306f028813fb81bc0be05802bc14009f04700b803dd08e2e0a3035019ba11c5c19e0c9063824811406a0337203501980c805a02b0150044012e406a033019004401200500180097b03901a80cc0640115b40e406a03301900450f03901a80cc0640117202d01580a8022009002800c004b481c80b405602a004a9607202d01580a80129581c80b405602a004ba819807a03701b00d605c028013409402a0064b41d407a03701b00d604a0155fc1d407a03701b00d604a0155c41cc07603701a00ce0460136d03300f406c02f01700b6050026812803400cbf83680f405e02e016c09401abe83680f405e02e016c09401ab083680f405e02e016c09401a8e83680f405e02e016c09401a8f83680f405e02e016c09401a9683300d805c028013409400cb883300d805c028013409400cbe83300d805c028013409400cb083300d805c028013409400ca783300d805c028013409400c8e83300d805c028013409400cbf83300d805c028013409400c9783300d805c028013409400c,0x1798174216eb166b15ba155414ee1497142813dc1390131d12f812d712b611eb1192112110a310710ff10fbf0f680f050ec80e140dbb0d640d3f0d0d0cd00c840c450bc70ba60b290aea0a770a080999094f090508bb084c080207b8076e06d70673060f05ab051404b0044c03e80384032002bc025801f40190012c00c800640000)))) else (if page < 18 then (if page < 16 then (0x3c80e403308074033fc07e02fe2031017df82ec15f7e0bb04ff083781b00d0058818384142099e1050827f841420918003fc1fa0e505dff82fc16ffe0bf057c041fe0f98083fc1fbfe0bf05dc041fe0e1ff05f827e020ff078d0010003e01e00e0060020c405e02dc405a011b803c010007d03881b80a002de2031016f2037014f2035014e2029008f901c80a7101680a7880c405302079030c081f40f30207f03ec081f40c30207d038e202f008c201d008f10188047f01f00f00518206020b9b9050de82e6fc173720b1bd01f80f807b03901a80755806c02e014009a04a01e00c005a02a0065800fa06102e016c0a004f0106c02e016c0a004d02500ec04001d0067702ec15e0ad04700bb24155017e0af030817009e0220100074018004f107703b01c20cf05801c32402fc15e06102e013c04402000e80380192c08e04400d805c027813409402d011008003a011f106782f815e0aa05300ba20050023808002200c003c7813c05e02d813c05e02000f80773c144092048823ffc1f40f106f033c17c07eb805b02780f005e02000f807401c00cb002000c205c02d814009e020ed617e07e83ec176080037016c09e02f8e01700b603b01000740192c035813405e02d00e80323805c010007402600c,0xe8a0e690e490e280e070de50dc30d7a0d580d360d140cd70cb50c930c700c4d0c2b0c080be60bc30b6c0b4c0b2c0ac80aa70a870a670a470a260a0609e509c309a1097f095d093b091b08fb08da089e08880873085e0849083407dd075306ef0673062a0590053a04ad040803b2035b02ea02ae025801dc017800f800a1004a0000) else (if page < 17 then (0x9702b80dc06b01f00bc05a00eee06782f815e0aa048df80fe07603701840bc01fe1067827c134096047007b8419e0be04f825811c01ef405a01df407601dfa03d00ec080f6020fd07cd882b4123e80c604063e20b1048f882c415b0807c03b8404201dc404302021b105782a6c415e0adb10578246fc16e0aff105882bff01d80dff01d807e0407ff8087f018fe03dfd05e82d6f41637a0bb056fe82f415bfa0bd05dd0827c1334209f048d88286f41430207f038c081c40c302079038df82dc13f7e0af04fdf8286fc1637e0bdfe03f01dff01f80de040fe079fe03f00fc081fc0c301050c041630105ec0417f010788386020f9070c041f20f18083f41c30107e83c7c80e406be80d403be4072037,0x87c081807cf0778072206cc06ac068c066b06560633061105fe05e905c705a5058505640551053c051a04f804d604b4049204720452043d042a0417040403e203cd03ab0389036703450323030e02f902d702b502930271024f023a0225021001ef01ce01ac018b01690153013d0127011100ee00cb00a800850062004100210000) else (0x2000ff072035c19e0be05b828a3807202d015809e04d025808804001d006001a000f207883901a80cf06482c01520a2d385a7072808ba085c01e40f004001c80dc06802800c2bf0240020004da06b0350147b101a804e026eb83500b404e026f282f00ba04d00e804f540ac04d8f02780bc02f010007c03400ee8071703081700b604f02680bc0400110070033a11c0c2e00f007202000e206c032014009e030f1067828012208e04657e078033c13c09204502000e2050027813409603e018007c035b00b8050026812805e02000880380196003881840b805b028013c041b407a03081700b604a01e008003e01d0067883b81d00e1048f883b81d40e807203401980b005601b3f41f40f407603700f9b00c205c02d814009e04d010007403400cf004001c40dc06c02e014009a04a01800323c07f03901580a804f011007c03a012008803800c0048f01fc0b604f00f807402200e8003f81e40d403f81c80c804f01800b403a011fe071028013c09a03c01800b405400cdda10007e03c81a80d006782c010207f03901c00c90007e83e41d80dc05ae2006d833c1440a004d00b804401ede06b833c1760a2050027c13409200f4001fc0f205001fc09e03001680740230007281fc0e6070037813ee007f038814009e04d01800b6e007f03881b80a004d01800b65c07f03700c005e0260074001dc0d0064824c0f00730385f81fc07f03981b80bd2e03f81b806002f015003a3c07f027807c0340110074001e40e6070034019e0be04f02480e0060017007a000fe07e03c814004f01800b403a011de05d828013e09a04b007afc0fe03f81e80ec06e02f7f02000fe079037017807c03c01b80c00419201740b601fef033c15e0a004f826803d1002800b403a0110074001c20de06e033c1230007083781b00cf048f6b07f03e0103e40ee07202f815e0a9051024811c02efd07d03ac1c20db056dc01e008003f81c40d804f008e782bc14009f049807b3c17209f049807ac41275e093048807a7813808102f017004001f00e806801c00ca001fc0e203e01e00e0052020bf03f80fe076037017807b1c04e017007602000f8074019fe0fa07b03b81bc07e,0x18c6186217ca174c171a169a16681639160715cb1582156014fc146213c8137f12b1123511d11147110b108e10450fbc0f320e800e1c0d840d080c610c170ba40b270aa90a5209ee098a093308cf0885082e07d7073206b4065e0607057d054b04f504ab0461041703e50368031f02bb02720236022101f20168010400ad00490000))) else (if page < 19 then (0x2020e106f03681b00d40680330139f80dd06d035019809c8003881b80d605c027813406000c8003fc1d40e406f035c19e0be0514001fe0fd07603ac1bc0dc06781f2fc04001fc0fd07903c41c80d406782880e004f01100740090007e03c41d40e7072035019e0cc0387f03ac1c80e006b82700e406602d015809a02200e8032000ff07883b81ce0de06b8340192070ff070035c19e0a2039808403bf80e0039817409a01dee070837819e0ca051024812204efa07103701ac0a004d0180074019c5c1f80f2078027010007203881b80d406602d01580a004d01e00c004401d0067e03c01d40e406d035812408003881b80cc05a02b013c09a03000e80338183c01c807203801980c9fe0e106f027c1270007703841bc0db068033c18c0a20490246bf03841a00cf06482b41440920080012f01600ad05502901190007903c41d40e707203841bc0d40678330124070fe07e01fc0fa07a03701b00b804f026812807c03c0064001fa0fa07a03c415bac0b8050026812806002f01680740190007f83e81ec0f1070833e000e506782c00e10107f83c81c80e004e01c80e006602d015809e04d01000740197e02000fe07903c41ce0e406a033c1920a201100740097e02000fe07902b01440a0048013c06002200e80132403fc17e06102e013c05e0220100074019fe0fa07c03c81e20e606f035819ffc0e406a033c1920ad051028012407e0398043b583f010007a03a01c40dc05002680c003b7c07e01f40f4074038813403b10027813405e0200088032bf04001e40e1067824c09e02100e8012000f2070833c126091027807bb585f01f807a03a01c40b804d00edd0075836c1a80cf04e013404402100e8032000f907883b81c80d40678324161a00c9056828814009204882380219e0a204f824811fd04bf0101079028c0e406d026ff03f01f00f207803a81cc0e4e3833c193d40d6067019c0b4056026c001fa0f4076036c17807c9e04e01c80c205a02b013c09a03e011008003e01d007003000d0007883ac1a80cf05802b7b5992023810007f83b81d60de06782f813804d00f80740193c06702f014009e04a01800bc04001f00d003ae803c81b60d406782f814008e045808803da00cc06482b01440a004e024812208e04500326007802900e806402600c0045800e2061028013c09a02000f8076000f107703ac1a80cf05802b66007803800e806402600c0046802f412208b0446802c01400910458223a81cc0e406b02400b40560268088021dacdde17108083fc0e2050026812803a00cb001fc0c2050027813404001d8003901c20d706a033c1920a0ed614008003fc1d60e406b833c17c03e01b80c004001d,0x1e661df51dac1d3c1ccb1c5a1b991b1b1a6a19ec1989194018d01861175f167a162115e5155a14da149113ec133b12f11275121e11e1111510610fba0f2d0ebd0e260d990d350cde0c5e0bfa0b870afa0a890a1909dd0977091408f1089b084407790722066105ca053d04a6044303d2036e030b02cf02860209017c011800b40000) else (if page < 20 then (0x5f82bf03841a00cf06482881240710188012bf04001e00ee07083781b60d0067832818c0a204901fc0e206c028013c04000c0024001dc0eb07083781b60d0067832415e0a204900bafc04001fc0f207882c4144090027808803a004f107583841bc0d4068033c1920c7bc05c01f008003e01d00980331003f81e40f107203841a80cf06482880fe072017008803a004e4070035813805a02b013404401d0067f033819207e03981680ac04d01178038010207f039eef07f03c01c80e003f81e80ec06a033013c09a01dc4010007f03c81c80d406782f814409203f81c409a02e01100740199201fc0f0072035019e08003f81cc0c204d017008803b9202000fe077039c19e0be04001f80e6071027813405c029011008003a00cee073833c17c0af056828812402ebf83f01c008003f81cc09e04d00edf01f808003e81cc0b801dc900f2077039019e0be05801fc07e02e0115841fc0f004001fc0e407103601780b805a02b014009e04d0110048019c0cc400f207803a81c80d406782f816009203f81c809e04d017008803a00cd8a0fe07903c01d40e407001c80b4056027813403a00cc400f207383901a80cf05f02c014409203f81c409e04d017008803a00cfe07903c01d40e4070033c12407e03901680ac04f02680b804401d00670307f03e01e40f007583901c00cf05f02c012408003f81c80b4056027813405c01d006620075833c17c0b004901fc0e204f02680b803a00ce060fe07e03c81d40e404e02000fe07202d015809e04d00e80338197e02000fe07e03c81e20e406a033c15e08e03f81f40c004f02680b804401de847030e38390192064027df82bf03c81c80d4067832415e0a204901c406202e0025f807d03b81d60ca05781c40da04dfe078033c13807f03881b00ce05c027813404001d00980338183c81c80a3032620075833c17c0ad04900bbf81e40f0075039019e0af04901c80e206c03081680ac04f026808803a00ce2e64807f03c81e00ea072033c124072038018409e04d0170074019b141fc0f207803a81c807203081680ac04f0268074019c5c1fc0f207803b81d60e006782bc12407203881b00c205a02b013c09a02e01100740198882000fe07e83c81e20e406a033c14404f017008803a004bf05c01fc0f004001fc0e206e036019c0bc0508003f41e60f00720370199fe0d604e01680ac04d0110074019d0c1f80f0070033c10007a03a01840b804f02680740190107702bc14602e8083b81d60cf05b82bc12402efc07281cc0e205c028013409401d00670027010006102e014009e03b00f80740199c09e048023c114086ff07002fc13807302680b803a00ce3839c193fe0eb05d82c815e09aaa81c7064813c0093806c02e014009a04a010007403401400664808003fc1d60de06b035019e06102e013c05c02200e8032780bc05c01d808003e01d0070032000f107703a01a00af9c02d015809a02f0110074019ca0e106f025811c07300e806c0170007e83d01d80db056d7e08003940a204f026d5507f02880fc07302d015809a0228003ac1d00d004981cc0e10007883ac1d00d005801c2000ff07983841bc0d80686c507303901ac07203301900b4056,0x242f23a2229321ee215420e420821fb41f371ec71e8b1de41d091c551b601af01a7f1a28199b18b517c0170c1624153f1423137c12ae11ac1153109f102c0f6e0f2f0ed60de40d090c550b390a7809e0098909190865082807c4074706bd0674060405e10598055904cf040e039e035402f10281023701eb0178012100ca00730000) else (0x2000f207203841ac0d4066028813809203901680ac04d01100740190007f03c81c80e106f035819c09203901680ac04d017008803a00cfe07903c01c80d606702400e405c02d015809c04d011008003a00c0054001fc0f207883a01cc0e4070836c1b00d4068033812408601772035819e09c03901680ac04d0110074019d40da06582ac09e04dfe07903c01c80e106f034019e0cc05182833c15e0a305080bbb815e0aa053028405d7e0afc0e1068033c1920b005781c4062004ed664808003f81dc0e106f03401920af055024c11c08003f81b809e030017008003b9201d60af05581fc0e204f02680c003a00c,0x76e069505bc04d7040b0381033802ae02720229019c008d0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1292 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<4754 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i else 0x10004001200501000000000041004000000040000044020000000000420001000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4755 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4755 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4755 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4755 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4755 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4755 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4755 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4755 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4755 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4755 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4755 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4755 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4755 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4755 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4755 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<4755 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<4755 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<4755 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<4755 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<4755 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 12, refAt (1280+i.val)<4755 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1292) : refAt i<4755 ∧ rawSeed i=rootMask (refAt i) := by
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
    · by_cases he15_18 : i<1152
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
      · by_cases he18_19 : i<1216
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<4755, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1292) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4755, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1292
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x24183f8809060606024181c28090606be024182fb809061036024182fa80906028e060880f5c179c03d7062d00f5c0aec03d7063300f5c167c03d701fd00f5c148c03d701eb0120c189c0483061b0120c20d40483082702dd404a600ee01298164804a611d601298289804a613e2012982f3804a6132201298245804a60cbe01298238804a60d3601298237804a60d26012984d7804a6021e01298157804a60c3a01298493804a60c9201298316804a6097601298252804a6097e0129815d804a6091a01298247804a60a6a0129829d804a603d201298094809060d0a0241834480906081e0241820d809060d160241833a8090610620241807380906013202418328809060d7a02418499809060d2e02418338809060ca6024184ff809060bda02418239809060d8a0241835980906127e0241816780906042a02418136809060e7e0241844a809060466024184198090607ca0241827c8090604f60241806d809060a9209fc8094c14ec0253059f04fd4043e055e010f830e8043e124e010f83248043e0c5a010f825e8043e0976010f81648043e091e010f81638043e021e01298265804a6111a012982e0804a60b7a012984da804a60c6201298498804a611f60129845a804a606b20129815f804a6063a0129840e804a6014e012984ef804a60f920129809d8044a021f02c70087c18b4021f02c90087c0aec021f02af0087c1874021f05e70087c144c021f010f0094c255c0253053f0094c0ef4025302470094c2824025309930094c13fc0455010f81648043e0bce010f81578043e0c3a010f84938043e0c92010f83168043e091e010f829d8043e0482010f80f48043e13ee010f84da8043e13f6010f84ae8043e03fa010f83448043e082e010f820d8043e0606010f84fc8043e0526010f80538043e0f7e010f84ef8043e0f6e010f804d8043e11f6010f80968043e0efa03d8803bc27c400ef08eb003bc0abc00ef061d003bc26bc00ef048b003bc123400ef048f003bc283c00ef064b003bc0b5c00ef02d5003bc267c00ef04fd003bc13dc00ef01e1003bc01dc021f050d0087c1444021f05390087c14f4021f06ab0087c1a8c021f09250087c186c021f08f10087c11cc021f02910087c01d4021f06cf0087c1cac021f035b0087c03a4021f010f0094c0b4c025308150094c205c025308090094c203c0253090b0094c2584025309090094c1ed412c5010f84758043e00ee010f82868043e0d56010f84788043e055e010f830e8043e141e010f83258043e133e010f829c8043e124a010f82468043e0d46010f82398043e0d9e010f84d78043e0916010f82888043e05ae010f816a8043e03c2010f829e8043e0c36010f81488043e091e010f803a8043e0e56010f81ad8043e01d2010f83298043e0d2e010f83288043e0d16010f83408043e1322010f81998043e09ee010f827c8043e13e2010f815d8043e0252010f84b08043e04a2010f84188043e01a6010f808780b06057202c1811380b060fde02c1841480b0602de02c1811480b060efe02c1815b80b060cae02c183e8825ea025309910094c01dc0253048b0094c1444025308eb0094c0abc0253061d0094c283c0253064b0094c0b5c025302d50094c07840253053d0094c186c025302910094c123c0253050d0094c1aac025308f10094c01d40253072b0094c0ccc025304870094c120c0253099f0094c14e4025309250094c1234025306a30094c11cc025306cf0094c01ec025304f70094c13e4025304fd0094c13ec025309f10094c0aec025309af0094c2144025305950094c0b0c0253010f0094c0ae4025302270094c1fbc025302290094c242c025302b70094c2424025307b70094c026c1331010f82458043e00ee010f82888043e11d6010f81578043e0c3a010f85078043e0c96010f816b8043e05aa010f80f08043e0a7a010f830d8043e0522010f82478043e0a1a010f83558043e11e2010f803a8043e0e56010f82438043e0906010f84cf8043e0a72010f84928043e091a010f83518043e08e6010f83678043e00f6010f827b8043e09f2010f84f88043e0576010f81158043e0466010f814e8043e0fda010f815b8043e1212010f804d8266200ef0a0f003bc192c00ef08eb003bc0abc00ef061d003bc123400ef06d5003bc01dc021f050f0087c1aac021f06a30087c23c4021f09c90239401de141e00778325801de010a0077836c801de13e2007781d7801de00ee010f84048043e014e06b48042c23ac010b02af0042c1874010b048d0042c1abc010b074d0042c11cc010b06a90478401de075e0077840b801de11d600778157801de0c3a00778507801de0c960077816b801de09ee0077840a801de09fa0077816a801de03c2007784f8801de101e00778404801de135e00778406801de0b3a0077830d801de121600778148801de133e00778494801de058200778169801de0ed200778246801de0caa00778245801de00ee008582b7802160e9a0085839a802160db20085836e80216090600858243802160d6e0085835a802160cca0085804c8021601ce008584388021601b2008584b280216005e008584238021602920085807e80216025e008583828021601f20085809480216010a010f8087804f200ef08eb003bc0abc00ef061d003bc192c00ef099f003bc0b5400ef02d7003bc122c00ef048d003bc123c00ef08f1003bc284c00ef0981003bc1edc00ef0077016fc0b7c0e5503af847580ebe0a2603af815780ebe0c3a03af850780ebe0c9603af816b80ebe05aa03af80f080ebe09ee03af827c80ebe09f603af84cf80ebe13e203af815d80ebe0ed203af824680ebe0caa03af84d780ebe132203af850880ebe142a03af82ba80ebe0a4203af811480ebe106603af841a80ebe104e03af83f680ebe142e03af826480ebe0a7603af827780ebe09d603af83a480ebe134603af831080ebe121203af836c80ebe0dba03af82c680ebe12b203af83da80ebe0d6e03af81dc80ebe119603ae850bc27c4142f08eb050bc0abc142d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x48b0094c197c025304710094c1a6c0253046f0094c1a4c025309af0094c27c4025300770094c043c0253062d0094c0b24025302af0094c179c025305130094c04a4048302410136c0ef404db0a0905054090611d602418164809060bce02418157809060c3a02418493809060c92024183168090609760241825380906093a0241825f8090605760241824580906091a02418247809060a7e024180ee8090603d602418342809060d120241820780906083602418345809060cea024184188090601ce0241804c809060ca20241835e809060d2e02418338809060ca6024184ff809060dc6024182f68090608e602418365809060d660241849f80906042a0241839f80906113a0241814e809060fde) (ReplayFast.packedGroup 2 0x4db05c10136c0cd404db088d0136c249c04db06490136c130404db04bf0136c280c04db01c10136c0ae404db021f0136c0ab404db07f70136c22cc04db05c70136c0d1404db014f0136c21cc04db00230033409060526024180b88090602da024182e38090605ce0241840d80906002e024180a381822025308eb0094c26440253))))
def a0 : List (Nat × Nat) := [(59,0x1c80d604e01c80b4056026808803a00c), (66,0xe801c707203580ac04d), (135,0x18882000fe07883901c20d606a033c0e604d017008803a00c), (148,0x8003901ac0cf04e02480b4056026808803a00c), (245,0x8003c81ce0e4070836c1a80cf06302bc144092), (288,0x6782bc12608f04001fc0e605002780c004000c), (310,0x1dacc9010007f03b81c20d0067832415409304702000e606e01800b804001d)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9910036c1da400db048d0036c0abc00db061d0036c195400db09f10036c01dc00db02c90036c12fc00db04bb0036c12f400db006d0094c0b4c025308110094c2054025308170094c20240253080d0094c203c0253059d0094c05440253064b0094c27bc025302d70094c267c025304f90094c13dc025309290094c04a40283050f00a0c0d2c028305d100a0c0d540283097f00a0c039c0283093d00a0c0ae40283015900a2404a60c960129816b804a605aa012980f0804a609ee0129827e804a608e20129834d804a608de01298349804a60d0e0129833e804a60d7e01298339804a6101e01298409804a6102e0129840a804a6102201298169804a6093a01298164804a6091e01298289804a60c3601298485804a602520141815c805060aea01418294805060a4e014180a080656133601958371806560dca019583b0806560ce2019583db80656103601958004806560d7a01958304806560cea019580a5806560d0201958344806560c0e019580d78065603a6068c8094c20540253064b0094c0b5c025304f70094c205c025304fd0094c0b54025301e10094c186c0253090b0094c13e4025304710094c1a6c0253046f0094c1a4c025306870094c19f4025306bf0094c19cc0253080f0094c2024025308130094c2044025302d30094c1274025302bb0094c123c025302310094c0adc025305250094c0654025301af0094c182c0253016f0094c04a403bb099b00eec1b8c03bb06e500eec1d8403bb067100eec1edc03bb00bb00eec002403bb06bd00eec265403bb067500eec1a340d0101298184804a60f6e012880b7c205c02df081100b7c0a6c02df016f00c940656080e0195820780656082e019581818065601b2019584ef806560272089280a8c12f402a304bf00a8c0abc02a3061d00a8c249c02a3064900a8c0544032b05c100cac0d64032b035500cac173c032b00a700cac277c032b00e700cac02ec032b0159045340546055e0151830e80546124e015183248054602a201958316806560592019582f3806560a26019580ca807760a7e01dd80ee807a202a30151020d407a60c6601e982cf807a60b7601e980e0807a603fa01e982708186a032b092700cac1924032b02c900cac07a4032b010f00cac0544032b063300cac167c032b059100cac06fc032b01fd00cac13640c350151825e80546097e0151815780546081e0151820b8054601ce0151804c80546014e0151806c8054613be015183858054602b2015180448229a021f04a70087c1294021f02c90087c106c021f06b70087c18cc021f059f0087c1644021f06b30087c1cdc03f9006d803b801b6097a006d825f801b60592006d84f8801b60576006d8475801b6055e006d830e801b6135e006d8245801b60cbe006d84c8801b6091e006d8087801b60c96006d84f7801b605ae006d816a801b6133e006d827d801b609f2006d827b801b603c2006d80368054609ce0151828780546098e015182658054609ca015181a5805460b9a0151819a805460bb20151829f805460ca6015184c3805460d2e015184188054601ce0151804c805460ca201518345805460d020151833a805460d7a01518338805460cde0151803e805460482015181158054605720151811380546028a0151814d805461052015180ca8054602a2026d8149802320483034b0120c1fb4048307ef0120c0b9c048305c70120c00240483081b0120c02ec0483008d0120c05440c11006d8325801b605ae006d816a801b603c2006d827b801b609f2006d827d801b6133e006d8164801b60576006d8289801b61422006d8036809060a7e024182768090609de024181e380906077a024181e78090601ce0241812880906140e02418115809060a4202288036c192c00db02d70036c0b5400db01e10036c13dc00db04f90036c130400db049d0036c12fc00db02c90036c0aec00db04710036c1a6c00db046f0036c1a4c00db06870036c19f400db053b0036c1afc00db061b0036c19cc00db02410036c0ae400db05750036c14a400db05210036c08a400db029d0036c20cc00db08270036c1fb400db01410036c266c00db06e30036c1b9400db07610036c19c400db00090036c206c00db06bd0036c19d400db06810036c1a2400db01af0036c182c00db068d0036c21cc00db00230036c181c00db006d00334050609820141825e80506097e0141832e80506080e0141821f80506072e0141834b80506035e0141841880506103601418328805060c16014180a0809b60cb6026d80a7809b610e6026d80118019a048304710120c1a6c0483046f0120c1a4c048306870120c19f40483053b0120c1afc048306730120c192c048302d70120c0b54048301e10120c186c048304f70120c13e40483049d0120c0aec0483022b0120c08cc0483029d0120c20cc048308270120c1fb4048307ef0120c0adc048302150120c1494048301290120c266c048306e30120c1b94048307610120c19c4048300090120c02ec048306bd0120c2654048306750120c1a04048306890120c1a34048301af0305404a60cba01298203804a6087e012981cb804a608860129834b804a6035e01298418804a613be01298328804a60c1601298097804a61106065a8087c01dc021f04a70087c1294021f02c90087c27c4021f08eb0087c0abc021f061d0087c26bc021f048b0087c197c021f04710087c1a6c021f046f0087c1a4c021f09910087c1234021f048f0087c249c021f062d0087c1924021f010f0094c04a40483050f0120c132c0483088d0120c1734048303350120c1704048303550120c1a8c048306530120c167c048308310120c039c048300990120c11cc048306970120c1d0c048306510120c1acc0483068b0120c1a04048306750120c1af4048306710120c24e404830a050120c090404db026d0160c280405830a0d0160c14fc058301dd0160c07f4058302b90160c087c058308b30160c171c058301490160c0554058300f50160c22e4058304970160c0ca4058308830160c1e7c0cb5) (ReplayFast.packedGroup 4 0x253006d0094c15c4025306ab0094c143c025305330094c26bc0253048d0094c14c4025306450094c26440253048b0094c23ac0253065f0094c11c40253056b0094c19440253068b0094c1a14025300770094c14b40253052f0094c17b4025304730094c11d4025305650094c1b74025305430094c1514025306810094c1b64025301950094c0694025306490094c0b5c025302d50094c078c0253061b0094c0a44025304f30094c18a4025300a50094c0274025301410094c15fc0253085f0094c19d40253048f0094c0b3c025309230094c2634025308330094c20ec025306570094c24640253065b0094c04a4035f00b300d7c206c035f09f500d7c011c035f0775039a40546013a015181578054602a2020880d2c0274034b081900d2c0294034b085f00d2c02bc034b090500d2c030c034b078104ed4065601b60195806c806560cae019584c681ad202a302b100a8c192402a302d700a8c0b5402a301f100a8c07bc02a301e300a8c21f402a3061b00a8c0a8402a301a500a8c0a4402a30129032b4050610be01418345805060d020141833a805060fee01418414805060cb6014183ab8050611060141805980506018607728094c1f44025300db0094c21d4025300a50094c217c0253048b0094c17e4025307a50094c013c025304870094c0404025307270094c22e4025300e10248401de058e007784288253200db09af0036c122c00db08eb0036c197c00db))
def a1 : List (Nat × Nat) := [(54,0xe406b02700b4056026808803a00c), (59,0x100078839419e0af), (135,0x38b83f81d60e406f034019e0ca06482f81600a204901f80e602e), (148,0x10007e835819e09c03901840b4056026808803a00c), (160,0x32402fc15e09c03f81c40c205c028008803a00c), (168,0x5f807803801a20cf06402f815e0a204e02480fe07203881840b4056027013403a00c), (183,0x2020de057827c13408b), (202,0x76b2fc04001e80ec06d81c40da04d), (210,0x1fc0f003f81c80e206c03081680ac04f026808803a00c), (244,0xf207383901bc0d0067831817c0b0057828812402e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2af0021c08b4008709190021c1494008700150021c06ec008708570021c21540087061f00b140056091a00158298800560ae20015832280056103600158296800560a5e001582f68005608e60015823a800560aca0015836c800560d6a00158438800560a660015830d80056052200158324800560dba00158418800560daa0015833a800560a8200158245800560912001582478005603de001580ee8005601420015847a800560ae60015832b80056002a004383948010e0eea0043831e8010e02560043809a8010e02b2004380998010e0272004383ec8010e0286004380268010e01ee004380888010e008600d0800ac206c002b029b000ac21c4002b0649000ac0b54002b0831000ac11dc002b0487000ac1214002b0781000ac0104002b00fd000ac04bc002b003d000ac03dc002b012b000ac0054033b04ab00cec046c0e59018381478060e0306019d80ce8189203df07d100f7c1ed403df065700f7c15cc11e901dd82478077601ea01dd84b38077601fa01dd8366807760f02077480e9c0aec03a702cf00e9c085403a7092300e9c20cc0459018b80368062e0ae2018b83558062e0a1e018b82998062e05ae018b816a8062e03c6018b830d8062e0522018b82798062e0c52018b82a18062e0a8a018b82458062e11d6018b832f8062e08e2018b82b58062e0ca2018b83458062e0d02018b82968062e0a5e018b82f68062e08e6018b823a8062e0aca018b82988062e0db2018b84c88062e0d0a018b803b8062e0dba018b80ca8062e135e018b82468062e0c8a018b84188062e0afe018b80948062e11f2018b83388062e091e018b81578062e0562018b80ff8062e03e2018b847a8062e0efe018b83db8062e0f6a018b832b8062e0c3e018b843a8062e0312018b835a8062e031601d383bc8074e02c601d383958074e054201d38243817e20317087500c5c1edc0317029900c5c062c03a7060f00e9c196c03a7012f00e9c047c025501998345806660d020199832b8066610ea01998150806660356019982fc806660046065a80c4c1a2c0313068100c4c1a140313077f00c4c195c0313087500c4c19d4031302cf00c4c248c0313084100c4c20cc0313083b00c4c07040313091900c4c196c031302a100c4c008c0bf101298036804a60a5a01298297804a60ae2012982f6804a608e60129823a804a60aca01298298804a60db20129836a804a6132201298245804a611d60129832f804a608e2012982b5804a60ca201298345804a60d0a012984d7804a6091a01298322804a6091201298279804a60d3201298157804a60cc20129842f804a6014a012980948062610220189840a8062603120199832580666124a0199832e8066605ae0199836680666012e019984828066609ea0199826c8066600f6019980748066609a6019980df806660e12019981288066601aa0199840381ad20313012900c4c204c0313081700c4c20540313081100c4c01b40313057100c4c17b40313066100c4c02940313085f00c4c14b40313052f00c4c11cc0313047500c4c15940313053100c4c1b640313048b00c4c23ac0313065f00c4c11c40313056b00c4c19440313068b00c4c1a040313067500c4c26440313068500c4c1aac0313050f00c4c23e40313067100c4c26bc0313048d00c4c19140313054700c4c150c0313053300c4c123c0313057f00c4c0544031306dd00c4c02740313018900ccc19240333090500ccc0694033300c300ccc036c0333078100ccc195c0333056d00ccc1b8c033301b900ccc068c0333064d00ccc196c0333087300ccc009c00610189804e80626014a0189842f806260a1e01898475806260916018982478062605ae0189816a8062603c60189830d8062605220189848c8062601660189840d8062613ea018983b9806260e56018980628062608f60189823e81d2a02a3068b00a8c1a1402a3050f00a8c15fc02a3081300a8c205c02a3081500a8c204402a3081900a8c029402a3085f00a8c1a0402a3053300a8c123c02a3024700a8c201c02a3080b00a8c161402a301bf00a8c1ad402a3066500a8c0ac402a3020100a8c21c402a308f500a8c05440313061b00c4c13640313019900c4c065c031302d700c4c1a3c0313067900c4c19240313081f00c4c2004031307cb00c4c2414031300c703ec4054610e201518345805460d0a01518287805460afe015180e080546054201518340805460cea01518298805460ada0151848c805460efe015180d58054601ba015183ea805460bf2015180118196a0253006d0094c15c4025305ed0094c1984025300a50094c217c0253052d0094c14bc025304730094c11d4025305650094c14c4025306d90094c1b540253048b0094c23ac0253065f0094c11c40253056b0094c19440253068b0094c1a04025309af0094c1234025306450094c1aac025304890094c13cc025306990094c1514025305430094c0abc0253012900a8c249402a3065d00a8c1b3402a3009700a8c241402a3007b00a8c1c2402a300d700a8c035402a3065700a8c26340d69012984d7804a6091a01298036804a60a62012982b8804a60c8a012982f6804a60cc20129840c804a6014a01298296804a60a5e01298239804a608ea012982b2804a60db201298245804a611d60129832f804a608e2012982b5804a60ca201298345804a60d020129833a804a6132201298342804a60d5601298287804a60a8a012982a1804a60a6601298279804a6055e012982bf804a600ee0129836e804a6032a0129804e804a60282012980d2804a60c920129816b804a605aa012980f1804a60c520129830d804a602a201298094806260d6a0189810b8062610e2018980d7806261232018983ab8062610660189841a80626031201d382b68074e0bc601d380fd8074e058a01d381098074e0fa601d381668074e0272012a80d7c21c4035f009d00d7c2064035f00a500d7c217c035f048b00d7c1234035f048f00d7c02cc035f081b00d7c27d4035f077300d7c1dd4035f063d00d7c04dc0255) (ReplayFast.packedGroup 3 0x43823a8010e0aca004382988010e0db20043803b8010e0dba004380ca8010e0cea0043847c8010e0ce2004384d78010e0086004d841a801360fde004d800a81d5a0087006d0021c150c008705450021c15c4008706ab0021c04a40087050f0021c15ec008706490021c062c008701d30021c26440087048b0021c23ac0087065f0021c11c40087056b0021c19440087068b0021c1a140087057f0021c13cc008702d70021c0b54008701e30021c18a4008701fb0021c0b14008705330021c186c008702910021c1a040087052d0021c14bc008705ed0021c11cc008704750021c1594008705310021c1b64008700770021c1b74008701950021c0aec008706750021c23e4008706710021c26bc0087))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4382a18010e0a8a004382b88010e0d56004380948010e0a1e004382bd8010e0c92004380c58010e03a6004384c88010e0916004384758010e0cbe004382388010e0ad6004383288010e0d16004383428010e0afe004382798010e05ae0043816a8010e03c6004383148010e03f6004381628010e0d02004382968010e0a5e004382f68010e08e6) (ReplayFast.packedGroup 0 0x10e00da))))
def a2 : List (Nat × Nat) := [(10,0x5f82bf03f81f80f007282c015e09204702180e406e03601700b4056027013405c022010007c03a00c), (33,0x4001ac0cf05f02700e405c02d015809c04d011008003a00c), (148,0x1c00d604e01c80b4056026808803a00c), (168,0x76b32415f82020f1072836c1a80cf04e01fc0c204d017008803a00c), (193,0x1b20c805c829c112086), (196,0xc9010007e83d01e40ee076036c1a80cf05f027011c08b036017006002e011008003a00c), (204,0x64805782b015609c04581b00b8030010007c03a00c), (215,0x5d00e383f014409204301fc0fa07103601840ac04d011007c03a00c), (233,0x8003f41e80ec07083781b60d0), (247,0x5f82bf03941600af04581c4062004)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x52f000ac15c4002b05ed000ac11cc002b0475000ac1594002b0531000ac04a4002b0043000ac203c002b06dd000ac1b64002b0809000ac1ad4002b00d9000ac029c002b0813000ac205c002b0815000ac2044002b0991000ac122c002b08eb000ac197c002b0471000ac15ac002b0651000ac1a2c002b0685000ac1aac002b050f000ac15fc002b0681000ac19d4002b08f9000ac19c4002b0533000ac26bc002b048f000ac1924002b02d7000ac0b54002b01e3000ac186c002b004d000ac07bc002b0919000ac15b4002b00150068c0a8c01a302c50068c06640381004380368010e0252004382b88010e0d56004382878010e0af6004382968010e0a5e004382f68010e08e60043823a8010e0aca004382988010e0db2004384c88010e0916004384758010e0cbe004382388010e0ad6004383288010e0d16004383428010e0d020043847c8010e0ce2004384d78010e091a004383228010e0a8a004382a18010e091e0043803b8010e0dba004380218034600a200d1835a80346014e00d18036803460a5a00d18297803460ae200d182f68034608e600d1823a803460aca00d18298803460db200d1824780346135e00d182a1803460a8a00d1835580346091a00d1832280346091600d18475803460cbe00d182388034611f200d18338803460ad600d18328803460d1600d1834080346025200d18287803460af600d184c8803460d0a00d1803b803460dba00d180218034600a200d1835a8034610e200d180ca80346106200d1833a8034601a2016383fb8058e10520163832d8058e0eae016380118058e023e016384308058e006201638097804aa01a3006d0068c122c01a308eb0068c197c01a304710068c23e401a306710068c010c01a3098b0068c150c01a305450068c15c401a306ab0068c15ac01a306510068c1a2c01a306810068c14b401a3052f0068c17b401a304730068c11d401a305650068c14c401a306d90068c264401a306850068c01dc01a306dd0068c065401a3050f0068c26bc01a3048d0068c191401a305330068c034402c7061b00b1c0a3402c7016300c5c1edc0269016380948058e0916016384758058e0cbe016382388058e00da0163847c8058e0ce2016382478058e11ea016383f68058e00da016382b88058e0d56016380948058e0a1e016382bd8058e0916016384758058e0cbe016382388058e11f2016383388058e091e0163847a8058e113a016382928058e03fe016382998058e01a20163830d8058e051a016384d78058e0a62016382b58058e0ca2016383458058e0d02016384c88058e0d0a016380218058e0222016382968058e0a5e016382f68058e08e60163823a8058e0aca0163836c8058e0a86016382a28058e091a016383228058e00ee0163836e8058e00a20163835a8058e10e2016380738058e1316016380ca8058e1062016382bf8058e055e016380bb8058e02f2016381478058e099e016380ad8058e02ba016382668058e0c46016380e38058e0dce0163833c8058e0bfe016384618058e0346016383e28058e122a0163840d8058e0cb6016384688058e0e560163801382382026b00e7009ac20c4026b07b5009ac224c026b08d1009ac03f411f900d1824780346135e00d18036803460a6200d1829980346091600d18475803460cbe00d18238803460ad600d18328803460d1600d1834080346132200d1834280346008600d18088803460ae200d18355803460a1e00d182bf803460cea00d1802680342022302a70088c20d4022308570088c2154128d00d181488034600da00d18296803460a5e00d182b8803460bda00d182398034608ea00d182b2803460a6200d1836c80346091e00d184d7803460a8600d182a2803460d5600d18246803460c8a00d182458034611d600d1832f8034608e200d1847c803460ce200d182b5803460ca200d18345803460d0200d18094803460a1e00d182bd80346132200d183428034600ee00d1836e80346008600d18028803460d6a00d184388034601ce00d184c580346032a00d18418803460daa00d180f78034612f600d1807a8034611a200d183668034601f600d1809c80346020200d183b280346138600d18095803460b0600d1839280346023e00d1847a803460c6a00d182b980346009e06568028c0b3c00a302150028c263400a309230028c227400a306570028c20cc00a308f50028c1f44117d004380368010e0a86004382a28010e0ae2004383558010e0916004384758010e0cbe004382388010e0ad6004383288010e0d16004383408010e0a5a004382978010e0bda004382398010e08ea004382b28010e0a620043836c8010e1322004383428010e00ee0043836e8010e032a0043836a8010e0cea004382878010e11f2004383388010e135e004382468010e0c8a004382998010e091e004383248010e05ae0043816a8010e03c60043830d8010e008600518412801461046005183fb801461052005180f7801460ada0051832d801460eae0051802880346056e00d180538034604f206b48028c218400a300230028c21d400a302a30028c20c400a308830028c17e400a300fd0028c011c00a306cd0028c170c00a304ab007b4010e00da004382b88010e0d56004382878010e0a66004383248010e05ae0043816a8010e03c60043830d8010e0522004382798010e0c52004382a18010e0a8a004382458010e11d60043832f8010e08e2004382b58010e0ca2004383458010e0d02004382968010e0a5e004382f68010e08e60043823a8010e0aca004382988010e0db2004384c88010e0d0a0043803b8010e0dba004380ca8010e0afe004380948010e0af60043833a8010e11f2004383388010e091e004381578010e009a0043802180146056e0051824980146014e0051844e801460d6a005184918014611ea005184c68014603a6005183a280146055600518420801460f6a0051832b8014603e200518295801460382005183bc8014605420051839580146009e0051802881862009b029d0026c21841231) (ReplayFast.packedGroup 3 0x61b00aec0a3402bb00e700aec17c402bb00d900aec21c402bb055f00aec1ec402bb057f00aec15ec02bb068100aec19d402bb08f900aec19c402bb048f00aec0abc02bb013500aec23d402bb01ff00aec05dc02bb017900aec133c02bb015d00b1c133402c7062300b1c071c02c7060500b1c19e402c705fd00b1c068c02c7068f00b1c228c02c707c500b1c1d5c02c700bb04524034601ce00d182f8803460a1e00d182bf803460ad600d18328803460d1600d18340803460cea00d1847c803460ce200d18298803460a5e00d182968034609e600d1824780346055e00d180f780346123200d184bd803460bde00d1840d80346017600d183668034602aa00d18084804f2002b006d000ac14b4002b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9af00aec123402bb053100aec191402bb05ed00aec11cc02bb047500aec264402bb056b00aec194402bb068b00aec1a1402bb06d500aec010c02bb02d300aec204402bb081500aec205c02bb012900aec203c02bb052d00aec14bc02bb056500aec1b6402bb080900aec1ad402bb080d00aec199402bb06dd00aec029c02bb001500aec034402bb) (ReplayFast.packedGroup 1 0xaec01b402bb057100aec1aac02bb050f00aec14cc02bb08eb00aec122c02bb065f00aec11c402bb))))
def a3 : List (Nat × Nat) := [(10,0x35819e09c03901680ac04e026808803a00c), (33,0x4001ac0cf04e01c80b4056026808803a00c), (38,0x17401e40db06a033c17c08e045808804201d), (40,0x5f82bf04001fc0fd07a03c81d80e106f036c19e07f038813c03a004), (104,0x3a11c5cd380fe07803941b60d406782f81600af050022c10007f03e81e40e205c027813404400c), (136,0x17e02000fe07902c415e0a2027808803a004), (154,0xf003f81c80e206c02e01680ac050027813404402000e8044018006), (174,0x35819e09c03901680ac04d011008003a00c)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x35847c800d60ce20035824e800d60dc600358260800d6097e003582b5800d60ca200358345800d60d0a00358340800d60a8a003582a1800d60a6600358298800d6091e0035801a8010e056e004380528010e014e004383308010e08ae004382bd8010e1012004384c68010e0e8a0043803b8010e04f20043844e8010e07ea004382958010e04e2004382c08010e0556004384198010e0622004383e88010e1186004382148010e00a2004383db8010e1036004380118010e0c92004380338010e05ae0043816a8010e00d2004380f18010e0bf6064e801ac14bc006b052d001ac1294006b0473001ac11d4006b04a7001ac1b34006b06b3001ac143c006b08f9001ac19c4006b049d001ac1b8c006b04bd001ac12ec006b04bf001ac15ac006b0651001ac1a2c006b0685001ac1a04006b08eb001ac123c006b0043001ac0b4c006b0811001ac2054006b0817001ac204c006b012d001ac1604006b00350026c1924009b05f10026c039c009b004d0059c19340167007d0059c269c016708090059c19840167085f0059c02bc016709050059c054c1165004d8287801360afe004d833a801360a62004d8247801361232004d82b6801360252004d840d801361176004d80aa81822006b012d001ac1604006b0813001ac205c006b0815001ac2044006b02d3001ac1a2c006b0685001ac143c006b057f001ac1a04006b0675001ac14cc006b0531001ac123c006b02d7001ac0b54006b01e3001ac186c006b064f001ac0134006b0919001ac15b4006b047b001ac11f4006b029b001ac206c006b02a3001ac04a4006b00db001ac0664006b076b001ac0b14006b0143001ac052c006b0159001ac00d4016709350059c02cc02a308090330404b6101e012d80a8819820087052f0021c14b4008704a50021c11cc008704750021c129c008706cd0021c1acc0087050f0021c1274008706e30021c1a2c008706850021c1a04008705450021c150c0087048f0021c01dc008705810021c20c4008701950021c010c025b098b0096c039c025b00630096c01f4025b00890096c1934025b08b30096c04a4025b0155007a4018e01ce006384188018e055e006384688018e0e0600638423818220087068b0021c1a14008700770021c16040087050f0021c1274008706e30021c1304008704bd0021c1a04008705330021c123c008706490021c0b5c008702d50021c078c0087061b0021c193c0087047f0021c11f4008701290021c010c00c702ad0031c214c00c707f70031c20a400c707770031c10a400c703a30031c018c025b08610441404a6054e01ee8021c23ac008705310021c1a2c008706810021c19d4008706850021c143c0087057f0021c14cc008706490021c0b5c008702d50021c078c0087061b0021c0134008704f30021c18a4008705430021c15140087052f0021c14b4008704a50021c11cc008704750021c129c008706cd0021c1acc008700770021c1604008701950021c20c4008704bd0021c12ec008704bf0021c010c025306610094c15ec025301290096c1ad4025b09350096c21c4025b012d00adc056402b7012f00adc17ec02b7003100adc0c4402b7029900adc1fb402b7096900adc230c02b702c500adc206c028501298345804a60d020129833a804a6009a012980c4804a603e201d28021c23ac008705310021c1a2c008706810021c19d4008706850021c143c0087057f0021c14cc008702d70021c0b54008701e30021c186c0087004d0021c150c008705450021c01dc008705810021c0654008704bb0021c12fc0087009d0021c010c025306b50094c24d4025301af0094c04b4025303a30094c2464025305fb0094c20dc0621004382988010e0d16004383408010e0cea004383428010e0a1e004382bf8010e009a0043803b8010e0b02004382a28010e0a86004381678010e131a004384918010e0312004381fa8010e10660043841d8010e058a0043845c8010e1232004382148010e01fa0882800ac01b4002b052d000ac14bc002b0571000ac17b4002b0473000ac11d4002b0565000ac2644002b048b000ac23ac002b065f000ac11c4002b056b000ac1944002b068b000ac1a14002b0681000ac23e4002b0671000ac26bc002b048d000ac14c4002b0645000ac1aac002b0489000ac13cc002b0699000ac1514002b0543000ac14cc002b048f000ac1b54002b06d9000ac04a4002b00150021c192c008709250021c1974008702d70021c1b34008704f50021c1364008700e90021c130c008704d30021c046c008701110021c010c02b702b700adc029c02b706b500adc263402b7074500adc09e402b7065700adc09c402b7082300adc196c02b701c700adc011c0361011b84088046e102a011b84078046e04a201be8021c01ec0087068b0021c1a04008706750021c1a14008705450021c150c008705410021c14cc008705310021c14bc0087052d0021c123c008702af0021c262c008701110021c0344008707050021c010c023707f7008dc20a40237065b008dc1d5c0237086104414010e01a2004380748010e091e004380e38010e037e004381508010e04a2004380218046e0b2a011b8103823d201a300d70068c035401a306570068c1ad401a3083d04914010e0f6e004380748010e00f6004381578010e0e0a0043837f8010e0e1e004383918010e0f2e0043808d8010e0cae0043835a8010e107a0922800ac04a4002b006d000ac14b4002b052f000ac15c4002b05ed000ac11cc002b0475000ac1594002b0531000ac1b64002b06d5000ac2644002b048b000ac23ac002b065f000ac11c4002b056b000ac1944002b068b000ac1a14002b06ab000ac143c002b08f9000ac19c4002b09af000ac1234002b0645000ac14cc002b048f000ac15fc002b0043000ac0b4c002b0811000ac2054002b0817000ac2024002b080d000ac203c002b06b5000ac1994002b06dd000ac029c002b00150068c034402b7061b00adc057402b707b700adc1ff402b708f500adc1b9c02b701ff00adc056c02ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x48f000ac197c002b0471000ac26bc002b006d000ac13cc002b052d000ac14bc002b0531000ac14cc002b0543000ac1514002b0571000ac15ac002b08f9000ac1aac002b05ed000ac1914002b0651000ac19c4002b050f000ac1a2c002b0681000ac1a14002b0015001ac1274006b06e3001ac00d4009b064b0026c10f4009b02d70026c13d4009b04c30026c134c009b04d90026c1344009b04d70026c02cc009b098b0026c0444009b00690026c0144009b02b70026c029c009b004d0096c115c025b02c70096c039c025b02790096c0944025b082300df402ce102200b3840a802ce037e00b38162802ce023600b38330802ce012e00428034c10f400d3050f0034c127400d306e30034c123c00d3064b0034c0b5c00d302d50034c01d400d305890034c01f400d3052f0034c14b400d304a50034c11cc00d304750034c129c00d306cd0034c1acc00d305450034c150c00d305330034c14c400d3098b0034c044400d300510034c013400d302c70034c065400c5004d821e80136091e004d83258013605ae004d816a8013600ea004d82c48013600fa004d82c0801360ea2004d845e801360086004d833080136040e004d8188801360f6e004d82fb801360efa004d804880136009a00698046801a605420069805d801a6038e0069841480e8a00a305470028c150400a301a101ee40136087a004d8048801360df2004d8046801360572098e8021c217c008700af0021c2414008701530459400d60a1e) (ReplayFast.packedGroup 0 0x2b0991000ac23ac002b048b000ac1234002b))))
def a4 : List (Nat × Nat) := [(10,0x6b02700b4056026808803a00c), (33,0xfe03f81cc0dc061028013c09a01d), (40,0x1ca0b005302200e6028), (49,0x3c00fe07303881b00b8050027813409400c), (104,0x76b2fc04001e80ec06d81b40d604d), (141,0x4041fc0ea073038419c0af05302380dc02e), (148,0x2fc15f81ca0af04581c4062004)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8fb00a1c15940287050300a1c08f40287067900a1c169c0287065700a1c209c028707c700a1c22ac0287017704a34032e091a00cb82398032e0196014383578050e0d6e06d8800ec23ac003b02af000ec1874003b0015000ec2644003b048b000ec1a14003b068b000ec1944003b0697000ec194c003b05ed000ec0074028702b700a1c02940287066100a1c086c0287020b00a1c18b40465001d847580076002a001d8477800760a12001d828580076055e001d830e8007603b6001d8034800761322001d8245800760a0e001d83538007608e2001d834d8007608de001d8349800760d12001d8342800760d16001d8328800760d2e001d8329800760bda001d8246800760c8a001d8065800760132001d833a8007608e6001d84e0800760d7a001d833880076091e001d8096800760cc2001d810d800760416001d8481800760c5a001d844d80076053a001d83f7800760fe2001d84ff8007611ea001d83ab800760dce001d840d800760176001d80048007613ea001d82c180076007e001d83a580076003a08ce8096c23ac025b00150096c23bc025b048d0096c1424025b048b0096c1a2c025b06510096c1a5c025b06530096c1914025b00e70096c0264025b08310096c0b1c025b05ed0096c11cc025b06af0096c1b64025b05070096c1a9c025b04710096c1a6c025b046f0096c0abc025b02bb0096c217c025b09b90096c0694025b00af0096c2414025b02190096c0b0c025b00db0096c0364025b01530096c195c025b06b50096c20f4025b027b0096c0b34025b026f0096c04fc025b082103464032e0cea00cb82468032e08e600cb84e08032e0d7a00cb83388032e0d5e00cb836c8032e055e00cb830e8032e0daa00cb82478032e0dba00cb83178032e0bc200cb84a48032e0d8a00cb83b78032e0b8600cb80368032e0ebe00cb83188032e11f600cb84988032e123e00cb82a68032e0a0600cb833c8032e0cca00cb832b8032e021200cb83e38032e119600cb847a8032e0f1e00cb80bb8032e03fa00cb814e8032e0fda00cb841b8032e057200cb83308032e0eae00cb804b8032e120a00cb80a9821ea00db086504fc401a6002a00698475801a6055e0069830e801a603b600698284801a61322006983b4801a6091a00698034801b600da00cb80528032e014e00cb8065804b61382012d8504804b6120606628065c0b44019702230065c092c019707e70065c0a0c019702850065c142c019705090065c18cc019709790065c177c019705af0065c07f4019706b50065c18b4019706d90065c1abc0cc5006d8034801b611d6006d800a801b611de006d84c8801b60ed2006d8245801b60166006d8239801b60bda006d8329801b60d2e006d8328801b60d16006d8340801b2016702d10059c088c0167024b0059c1f9c016702830059c0a14016702af0059c1874016701db0059c1424016706d50059c142c0167048d0059c1abc016709c10059c1b64016706330059c177c0167004d0059c07f40167062f036e401b60cea006d8168801b60446006d8125801b60fce006d8141801b604b6006d8246801b60caa006d8157801b60c3a006d8284801b600da00b38163802ce013200b380598032e0ce200cb835e8032e09da00cb82778032e0e9200cb84e08032e141200cb80e28032e037a00cb836c8032e120600cb81538032e10b200cb842b8032e02e200cb83328032e0cc600cb833c8032e0cae00cb83ab8032e105a00cb80678032e10be00cb84898032e01b600cb8083803c2016700990059c1a2c016706750059c0b44016702230059c092c016707e70059c0a0c0167051f0059c0a14016702af0059c18740167050b0059c14240167048f0059c158c016709c70059c18cc016709790059c16dc016705510059c26fc0167065b0059c1dac0167087d0059c195c016708350059c23d4016705fd0059c1edc016707570059c220c0167003302ee401b60fce006d8246801b60caa006d8284801b600da00b38276802ce09de00b383a4802ce0f2a06dc8036c0b4400db02230036c092c00db07e70036c0a0c00db02610036c1a3c00db068b0036c147c00db02850036c123400db06550036c1ab400db02af0036c187400db01db0036c142c00db05090036c18cc00db09790036c16dc00db05df0036c154400db08a30036c07f400db076b0036c18bc00db07590036c0a9c00db08350036c1b7c00db085f0036c17f400db09010036c1d5c00db0071048e401a6002a00698111801a611d600698157801a60c3a00698245801a60a0e00698353801a608e20069834d801a608de00698349801a611de006984c8801a60d0a00698344801a60d160069833a801a60ca20069834b801a60ca6006982f6801a600d2006d815b801b6014a006d8330801b60416006d8316808ca00d305090034c123400d304730034c270400d305b90034c1abc00d306d90034c0abc00d3061d0034c1b5400d300690036c1b7400db00350036c209400db08270036c1f8400db07dd0036c1d7400db09310036c240c00db068d0036c1d5c00db06b50036c199400db06610036c1f0400db009704d2400d60a1200358157800d60c3a00358111800d60b7200358317800d612de0035829f800d60d7a00358338800d605a2003580ed800d60a1600358247800d60f1a003582a5800d60a9e003583af800d603fa00358432800d6052600358496800d611ea003583ab800d6013600348034c11cc00d302af0034c187400d300990034c013400d308270034c1f8400d307dd0034c240c00d3068d0034c1d5c00d306610034c20bc1349004d8163801360a12004d8246801361382004d82dc801360446004d81688013612f2004d8142801360b5e004d8141801360a6a004d8166801360d6a004d812d801360d8a004d84388013601b2004d83dd801360cca004d8072801360256004d80658013602720566801ac1edc006b0509001ac16e4006b0223001ac0b44006b078d001ac16dc006b054b001ac1a34006b075f001ac220c006b02a7001ac00cc0b05) (ReplayFast.packedGroup 3 0x6af00adc198c02b7021b00adc240c02b701fd00adc209c02b701c100adc154c1419014382478050e055e0143830e8050e091a0143832a8050e0286015b835b8056e13e6015b84ba8056e0cc6015b84e581ad202a3068b00a8c123c02a302af00a8c187402a3063300a8c050c02a306b700a8c19d402a306bd00a8c19c402a3011100a8c167c02a3085f00a8c025c02a3090500a8c030c02a3078100a8c1b8c02a3079d00a8c070402a3015100adc26ec02b709bf00adc164402b701ad00adc195c02b7064d00adc196c02b7087500adc009c006101518317805461292015182d3814fa0287011100a1c167c028706ad00a1c1b7c028706d900a1c18bc0287097500a1c25240287099300a1c1d7c0287))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x15182768054609de015183a480546138201518504805460dba0151848180546048e01518428805460f2a015183318054603860151842f805460526079880a1c123c0287050900a1c04440287059f00a1c142c0287063300a1c0abc0287061d00a1c076c0287048d00a1c19540287050700a1c1a2c0287015100a1c1d640287014300adc1b7402b7) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xcb830e8032e03b600cb83b48032e091a00cb832a8032e11de00cb82858032e0a1200cb84c88032e091600cb80658050e0bda014383298050e0d2e014383288050e0286) (ReplayFast.packedGroup 0 0x32e003a00cb80348032e002a00cb84758032e055e))))))
def a5 : List (Nat × Nat) := [(14,0x80039019e0ae04e01c80b4056026808803a00c), (26,0x3251884ba010007f83c41c80d706a033c17c0a204e01c00b804f026808803a00c), (38,0xed674238184001fe0e406b833c17c07102e013c09a01d), (52,0x8003fc1c80cf04e01c80b4056026808803a00c), (54,0x17e02000fe07903c41620a2027808803a004), (89,0x70308003fc1c80d706a033c15e07202e013c09a01d), (101,0xbf0100072033c13807203801700b4056026808803a00c), (150,0x31097e02000fe07202700e407103081700b4056026808803a00c)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x690037c1fac00df079f0037c1ad400df06570037c21c400df05c50037c1d940c6d00698451801a60cb60069843981f6200c307b70030c01bc00c300710030c160c00c307810030c1b8c0bed001f81578007e0576001f842f8007e0432001f800f80186059e006184388018601b20061809580186026e0061838580186011200bc800fc0aec003f068b000fc1a04003f0675000fc1514003f0543000fc1ad4003f07eb000fc09e4003f065b000fc20cc003f09a5000fc17f40ead001d82458007611d6001d800a800760a0e001d83538007608e2001d834d8007608de001d83498007611de001d84c8800760ed2001d824680076055e001d830e8007600d2001d800e8007e003e0061815b8018609260061805280186014e0061824b801860286006180968018600c201518340805460d1601518328805460d2e01518329805460bda0151833080546043601518105805460c5a02328096c1424025b09c10096c2824025b09030331401860cea006181638018611d600618157801860c3a00618284801860daa00618477801860a16006183b48018609160061824680186091e00618088801860d7a00618096801860ce20061815680186104e00618429801860fee0061841480186138e00618481801860eae00618331801860cc200618430801860d5e006182f6801860db200618329801860d6e0061834b80186106200618073801860176006183288018611ca00618347801860cb60061807f80186020a006180aa8018610e60061801180186027a006183ec8018600c2003880a1c0abc0287061d00a1c14240287048d00a1c123c0287075900a1c032c0287066300a1c1abc028709c100a1c1b64028706dd00a1c26d40d6900cb810d8032e04160232800fc0074003f0069000fc23ac003f02af000fc1874003f0015000fc1424003f0991000fc122c003f048d000fc007c019706810065c1a2c019706510065c1a5c019706530065c17b4019704730065c2704019700cb00a1c050c02a3066100a8c086c02a3020b00a8c240c02a3062d00a8c1fcc02a3082700964050e11d60143800a8050e11de014380348050e091a014382848050e09160143800f8050e0d02014383458050e0ca20143834b8050e0ca6014383228050e0196014380738050e10620143804c8050e058e014382f68050e08e6014383578050e0db20143800e8050e0a0e014383538050e08e20143834d8050e08de014382858050e1322014381578050e05760143842f8050e1372014380d28050e015e0143810c8050e12e2014384828050e05860143806d8050e01b2014380638050e02a6014380838050e0d6a014380a180546055a0151841180546027e01518166809ea0287048d00a1c23ac0287048b00a1c1a040287068b00a1c19440287069700a1c194c0287064500a1c039c0287083100a1c0264028702c700a1c17b40287047300a1c27040287059f00a1c18cc028706af00a1c1a4c0287068700a1c225c0287014300a8c0a9c02a3085700a8c23dc02a300cd033d4050e091a014384758050e0916014383408050e0d16014383288050e0d2e014383298050e0bda014382398050e1382014383198050e0b3e0143844b8050e0c8a014384188050e058e014383498050e0d0e014384e88050e0382014384628050e035a014380d38050e0d06014383468050e0cf6014384018050e0f9a014384108221a0197001d0065c0054019705090065c1234019708eb0065c122c0197001f0065c1a040197068b0065c1944019706970065c194c019705ed0065c11cc019709c10065c167c0197050b0065c18cc019706af0065c1b64019700690065c1914019702af0065c1874019701db0065c1b54019705070065c1a9c019704710065c1a6c0197046f0065c1a4c019708ef0065c2644019707690065c123c019706dd0065c18bc019708510065c26d4019709930065c1d7c019709310065c1ad4019708c70065c2734019702350065c0b0c019706650065c21c4019705a70065c1534019706c50065c0424019702ad0065c1fdc019701fd0065c170c0197068d0065c0ae40197011f0065c04f40197015900954007e003a001f80348007e0ed2001f82468007e0caa001f84758007e055e001f830e8007e002a001f84778007e0a12001f84c88007e0196001f81638007e003e014383a48050e1382014385048050e0db2014384818050e0d6e014383318050e034a014381618050e01b60143806c8050e0cae0143835a8050e10ae0143841e81582003f00cb000fc19d4003f001d000fc01a4003f08eb000fc0abc003f061d000fc0054003f08ef000fc142c003f0509000fc2644003f0769000fc122c003f048d000fc123c003f06bd000fc0444003f0671000fc007c0287012d00a1c0ab40287082700a1c20a40287090300a1c1d5c0287066300a1c19840287086100a1c1abc028705ed00a1c1b640287065300a1c1adc0287069700a1c02ec0287065100a1c1dec028709f500a1c1b8c0c21012d8284804b60b3e012d8285804b60c66012d8475804b6055e012d830e804b603b6012d8477804b60a0e012d80e0804b6025a0143810d8050e0c5a014380fe8050e0aa60a0c8096c1da4025b08eb0096c122c025b048d0096c198c025b06610096c1abc025b05ed0096c1b64025b06530096c1adc025b06970096c27a4025b065103454007e0cea001f835e8007e0ce2001f84758007e002a001f84778007e0196001f804c8007e003a001f80348007e0916001f82838007e0d4e001f82388007e0d36001f82378007e0a16001f82848007e1322001f82478007e0576001f842f8007e105e001f80968007e0286001f81568007e10a6001f83fb8007e1052001f83ab8007e134a001f80588007e13ea001f84898007e0d22001f83718007e018a001f83088007e0e96001f800f82482028702bb00a1c123c0287011100a1c167c0287063300a1c0b1c0287076900a1c12340287065500a1c23ac028709e900a1c0704028709d300a1c26dc0287055100a1c154c1389) (ReplayFast.packedGroup 4 0x28706b500a1c20c40287068b00a1c1a040287067100a1c262c0287054500a1c150c0287053300a1c14bc0287050b00a1c1424028705ad00a1c09fc028707ad00a1c20cc0287083d00a1c210c0287057d00a1c165c0287065700a1c1964028705a100a1c19940287020d00a1c145c0287051900a1c1f44028708bb00a1c2014028706e700a1c168c0287010500a1c1ff400d100718345801c60d0a00718340801c60a16007183b5801c60542007180388050e0f3e0143832b8050e10ea014383e88232200e3068b0038c1a0400e305ad0038c196c00e3027f0038c21cc00e3083d0038c195c00e307d10464401be0a8a006f82a1801be0a5e006f83a2801be04f2006f841d816b200c308eb0030c005400c308ef0030c141c00c302af0030c086400c306610030c069400c300db0030c036400c306570030c1ad400c3083d013c4007e0d16001f83428007e0a8a001f82a18007e0a16001f82838007e05a2001f81118007e0fce001f81258007e0506001f828b8007e04b6001f828f8007e04c2001f83328007e0d1e001f84168007e1002001f800f80186056e0061805280186014e00618330801860d6a006181178018610660278800fc1a2c003f0685000fc1f9c003f024b000fc17a4003f02cd000fc15fc003f0681000fc262c003f048f000fc007c00c306610030c226c00c308f50030c1edc00c307b50030c018400df))
def a6 : List (Nat × Nat) := [(14,0x4001c80cf04e01c80b4056026808803a00c), (15,0xed66ef32415f82000ff072835c1a80cf04e01c409e04d017008803a00c), (48,0x3b59bbcbf010007f03d01e00ec07002700fe07203881700b4056026808803a00c), (52,0x6480a002e816c08001c00c004001d), (55,0x4001fc0fd07283701ae07c), (56,0x19202000fe07e83d01dc0ec075035c19e0be058028811c07f03e01c40a004f02680b803a00c), (101,0x8003841b80d7068033c192060), (150,0x37684001c80d706a033c1920af05181900c002e), (161,0xed66482d304001fc0e507083781ae0d005f02e80fe07c038813c09a01d)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14380d68050e1352014384078050e12e2014384058050e10e2014381698050e11de014382458050e0d6e014383328050e0286015d82e1805760212015d8328805760d2e015d8329805760bda015d83308057610be015d804b80576120a015d80a980576028a015d809e8057610f6015d808f80576103e038a80adc091c02b709ab00adc205402b7081100adc14fc02b7023500adc278c02b7025700adc0b0c11ad014384c88050e003a014381238050e1356014383458050e0d020143833a8050e0d7a014383388050e002a014382848050e0a16014384088050e0c660143844b8050e0cf20143840a8050e0d6e014384ee8050e1016014383328050e0382014384758050e0c5e014384078050e055e0143830e8050e03b60143840b8050e05a6014382478050e137e014384b88050e1352014382c88050e0aa60143832b8050e0b86014383478050e122e014380fe8050e0f8e0143847a8050e0572014383db82292018f07690063c1234018f06550063c1ab4018f08110063c23ac018f048b0063c050c018f06dd0063c1b7c018f06af0063c1d24018f06b70063c1ad4018f04730063c18cc018f059f0063c2024018f086d0063c17b4018f08970063c198c018f06650063c194c018f085f0063c025c018f09050063c1a5c018f00c700adc194402b7068b00adc26ec02b7068100adc19e402b707c900384050e0ed2014382468050e0caa014383568050e0dae014384758050e055e0143830e8050e102a014384088050e0916014384078050e0c5e014381238050e100e014384058050e1356014383338050e0d6a0143835c8050e0c660143836c8050e112e014383578050e08e6014383318050e0bda0143842f8050e012e014384828050e0ca6014380638050e0d2e014383288050e0d16014383408050e0cf2014383e48050e00e20143829f8050e046a014384f18050e04ae014381618235a00e3068b0038c1a0400e308110038c205400e309ab0038c18cc00e301c10038c0b4c00e309bf0038c26a400e301ad0038c195c00e307c700344018600960061800e80186102e006181698018609160061847580186002a00618283801860d4e00618238801860d3600618237801860d2600618477801860a160061828480186132200618246801860d0a00618344801860d160061833a801860ca20061834b801860ca6006182f6801860c8a00618239801860d5e006184e0801860db20061836e80186101e0061840380186101600618330801860d6a006184e6801860cca0061842f80186012e0061805780186120a006184388018612e2006180a9801860186006182e18018602120061801880186028a0061843d8018605320061808f801860eae00618346801860b1e08c08025c1da40097048d0025c1954009706ad0025c0074009708170025c2054009708110025c0b4c009708eb0025c0054009708ef0025c142c009705090025c26440097048b0025c088c009707df0025c1f6c009707e30025c1b74009706df0025c1ad4009706af0025c1d24009700a70025c11cc009706630025c16e4009705ed0025c217c009700970025c194c0097094b0025c1a5c009702bd0025c19440097053f0025c1a2c009706810025c1a140097076b0025c19d4009706330025c06fc009708970025c26a4009701ad0025c0a7c0097019b0025c196c009704d50025c2694009705fd03ab400760916001d847580076002a001d8283800760d4e001d82388007611de001d8284800761322001d800e8012e0a5a004b82978012e0ae2004b82b58012e11f2004b82f68012e0ca2004b83388012e08e6004b83458012e08ea004b83428012e0aca004b803b8012e0db2004b836e8012e003e004b802580186056e006180538018600de06b48025c23ac009709910025c0054009708ef0025c0074009705710025c17b40097048b0025c141c009706a70025c11c40097056b0025c1944009708f90025c19c4009705090025c14b40097052f0025c11cc009704750025c1594009706d90025c1a2c009706850025c01dc009706dd0025c007c009705450025c150c009700610025c1ad40097004b0038c208c00e307f70038c16b40b310061800a80186003a006182a1801860a8a006182b8801860bda006182458018611d600618283801860d4e00618238801860ad600618328801860d1600618340801861322006183428018600ee00618284801860a5a006182978018608e60061823a801860aca0061836c801860dba006184778018611f20061833880186003e00618246801860c8a00618030801c6043600718418801c6131600718247801c6055e00718167801c601b2007184be801c6113a0071847a801c60f6e007183da801c611260071809a801c601f6007180038160a009700150025c0074009705430025c1514009705710025c17b40097048b0025c23ac009705070025c1a9c009704710025c15ac009706510025c1a2c009706810025c2644009706850025c01dc009705090025c14b40097052f0025c11cc009704750025c1594009706d90025c1b74009708ef0025c23e4009706710025c007c0097048d0025c1914009700610025c086c009700e70025c20c40097048f0025c14cc009701110025c142c0097057f0025c262c009705470025c1ad4009700710025c07d4009701430025c0aa40097083b0025c1664009702cd0025c0544009700db0025c1f44009708bb0025c012c02b708d100adc055402b7084900adc0224027d0151832b80546034601b88025c00740097052f0025c14b4009700150025c1424009706d50025c15c4009705ed0025c11cc009704750025c1594009709910025c122c009708eb0025c141c009706a70025c11c40097056b0025c19440097068b0025c1a14009700770025c1b740097048d0025c23bc009708f90025c19c4009706d90025c007c009706450025c20c4009700e70025c25ec009706cd0025c262c009708750025c036c009708c90025c2344009709c30025c0a840097007d0025c1c940095) (ReplayFast.packedGroup 3 0x2af00a1c1874028701db00a1c20540287081100a1c0b4c0287076900a1c122c0287048d00a1c123c0287080f00a1c18bc0287024700a1c26ac0287063300a1c0704028701bf00a1c225c0287029f00a1c056c0287053500a1c26a4028701ad00a1c154c0287019b00a1c07f40287028d00a1c0ae40287014300aec1b6402bb06af00aec11cc02bb066300aec17b402bb085f00aec025c02bb00bd00aec194c02bb00c300aec1a5c02bb078100aec00c402bb065100aec1cac02bb0027032d4050e002a014381238050e11d6014381578050e0c3a014380ed8050e0a16014384c88050e003a014384d58050e0c66014383178050e10220143840a8050e0382014382a98050e03fa014382c78050e0572))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x11f84088047e102a011f83a48047e0c66011f80e08047e059e011f81698047e0a6a011f84d48047e035a011f80d38047e0d86011f83478047e0cb6011f832b8047e021a011f808f8057601ba015d82bb8057602b2012a80a1c26440287001500a1c14240287050b00a1c23ac028708ef00a1c00740287004b00a1c0184028700c700a1c21c40287) (ReplayFast.packedGroup 0 0x11f83458047e0d02))))
def a7 : List (Nat × Nat) := [(14,0x2000cf04e01c80b4056026808803a00c), (37,0x7f839019e09c03901c00b4056026808803a00c), (48,0xe406782b813807203801700b4056026808803a00c), (56,0x6480a004041dc0eb06782bc12403801700a404001d), (99,0x10107f03c81c80cf05782480f807203801680ac04f02680b803a00c), (143,0xe8071732404041fc0ee075833c15e09203f81f40b804f02680f807802e), (161,0xf1072033c13807203801700b4056026808803a00c), (168,0x2fc03b01780bb05802bc14802c), (173,0x10107903c41d40e4068033c1980c905782480e002e)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6810038c19d400e308f90038c19c400e305330038c012c00e3001d0038c205400e308110038c123c00e302230038c1f7c00e307e30038c092c00e306610038c1ad400e3076b0038c06fc00e3085f0038c036400e3029f0038c021c00e306790038c065c00e3061b0038c1dfc00e304df0038c04a400e3016f0038c06640ead0061802580186003a0061840b8018611d60061800a8018611de00618285801860a12006184c8801860ed20061824580186091a00618157801860c3a00618030801c6056e00718052801c6014e00718063801c600e200af8329802be0d2e00af8328802be0d1600af8057803360db200cd8357803360cc600cd810d80336041600cd8316808c2018f07df0063c1f8c018f06630063c1ad4018f06d90357401860ed200618246801860caa0061847580186055e0061830e8018600960061816380186003a0061840b80186102a006184088018605a60061800a8018611de00618285801860a1200618283801861322006182458018600c200c780388031e0ca600c7834b8031e0ca200c783458031e0d0a00c7805e8031e0db200c7835b8031e015e00c784e78031e13b200c781678031e01b200c784be8031e137a00c783318031e043600c781058031e0c5a0230805ec1a04017b0675005ec1a14017b02af005ec1874017b0099005ec0b1c017b048f005ec1d24017b0741005ec18cc017b06bd005ec167c017b01c1005ec225c017b0671005ec0a84017b0679005ec271c017b097b005ec1b24017b075b005ec26fc017b0551005ec154c017b00cd005ec195c017b09c5005ec03c4017b0875005ec0404009d00af8340802be0ed200af8246802be0caa00af8163802be102a00af8408802be11d600af835b802be0d6a00af84e7802be13b200af8404802be0cc600af80d2802be01a600af8364802be125600af84ea814fa00e308eb0038c0abc00e3061d0038c012c00e302c70038c007400e308170038c005400e308ef0038c142c00e305090038c141c00e309910038c123400e305ed0038c191400e304730038c1abc00e306d90038c01c4015f097d0057c1ad4015f00d90057c0694015f06610057c086c015f020b0057c18b40461007182f6801c608e600718246801c60c8a0071840a801c6102200718169801c6101200718436801c613a209d68030c1da400c3048d0030c195400c308eb0030c0abc00c3061d0030c005400c308ef0030c012c00c300990030c0b1c00c3001d0030c205c00c308150030c204400c302d30030c142400c306d50030c122c00c305070030c1a9c00c304710030c1a6c00c3046f0030c1a4c00c306870030c142c00c309910030c123c00c307df0030c1f8c00c307e50030c02bc00c3024b0030c26ac00c306330030c06fc00c308970030c0a7c00c300710030c036400c300870030c19e400c3067f0030c1a0400c306bd0030c1a2c00c306710030c194400c306970030c194c00c305ed0030c11cc00c306af0030c1b6400c30061005ec2394017b07d1005ec1ed4017b067b005ec23d4017b062b04974021e003a008783f28021e0096008781698021e11d60087800a8021e11de008782848021e0f8a00878043802f6019a00bd8067802f60cca00bd836c802f60e8200bd84bd81d6a010f004b0043c0364010f08710043c0074010f07e30043c0054010f02230043c0b44010f08eb0043c23bc010f00990043c0b1c010f02d30043c1424010f02af0043c03c4010f01390043c1c34010f012b0043c01ec010f008b0043c021c017b02cd005ec2594017b0881005ec0af4017b02cb038e401c6135600718408801c60c660071844b801c60ed200718246801c60caa00718356801c60dae0071804c801c6058e00718169801c611d600718245801c60d6a0071835c801c60db200718357801c60e8200718239801c60cc6007182f6801c610be00718329801c60d2e00718328801c60d1600718340801c60cf2007183e2801c6019e007183e4801c612f600718079801c60d9200718082801c2015f07e30057c23ac015f02af0057c1874015f00990057c0b1c015f08170057c0b4c015f06d50057c122c015f048d0057c123c015f06850057c1a24015f068b0057c19d4015f06510057c1a5c015f06530057c17b4015f04730057c1abc015f09c10057c1b64015f06bd0057c1ad4015f06710057c0364015f00610057c2394015f07d10057c1ed4015f06570057c23d4015f062b0057c1e3c125d006183ef801860cc20061842f8018601320061816980186020e0061848380186011200bc8025c0074009707b10025c2054009702d30025c122c009708eb0025c0054009705070025c1a9c009704710025c23bc0097050b0025c1424009709910025c12340097048f0025c012c00c305410030c150c00c305470030c15c400c3056b0030c23e400c305810030c17b400c306510030c19c400c3080f0030c1f6c00c3068b0030c198400c306450030c1a0400c306850030c217c00c300a50030c025c00c300af0030c02f400c302470030c030400c300c30030c095c00c307810030c080400c306e30030c23d400c305f70030c1df400c300190030c19e400c3028f00cf4012e003a004b840b8012e11d6004b800a8012e11de004b82858012e0a12004b84c88012e0ed2004b82458012e091a004b81578012e0c3a004b80258018600c200c7815b8031e014a00c780538031e0eb200c780638047e0d0a011f83458047e0ca2011f834b8047e0ca6011f82f68047e0cc2011f810d8047e041602308030c012c00c307690030c123400c306550030c1ab400c300150030c23ac00c302af0030c187400c301db0030c007400c308150030c204400c308ef0030c142c00c305090030c141c00c309910030c122c00c30061008fc031c023f0871008fc050c023f06dd008fc1b7c023f06af008fc1d24023f06b7008fc11cc023f0633008fc167c023f05ed008fc0704023f0653008fc1a5c023f0651008fc2774023f011f00aec26ec02bb0a0d00aec1d6402bb066300aec086c03f9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4b82b28012e0db2004b82858012e1322004b82458012e11d6004b82838012e0d4e004b82388012e0ad6004b83288012e0d16004b83428012e0afe004b83408012e0cea004b847c8012e0ce2004b82a38012e0a8a004b82a18012e11de004b8025801c6013200718163801c6003a00718409801c60f620071840b801c6102a00718408801c605a600718246801c6091e00718157801c600e2008783228021e010e00af8167802be10e200af806c802be12fa00af80d2802be0dda00af8330802be043600af8406802be0cca00af8057802ee11ea00bb80ff802ee02ee00bb8118802ee051e00bb8106802ee0a3200bb8373802ee0bfa00bb83fe802ee0ffe00bb8487802ee0eae00bb8371802ee103600bb805d803360c2200cd8377803360dd200cd84ca803360dee00cd8334803360cb600cd8336803360dd600cd80a8803360dea00cd8335803360fa200cd837981bc2015f00990057c0b1c015f07b70057c1ed4015f08930057c04d4015f00fb0057c001c0b05008781638021e10260087840a8021e11d60087800a8021e11de008782838021e055e0087835a8021e10120087810c8021e0cc20087846a8021e034a008782d68021e01b601508038c005400e305090038c018400e3052d0038c14bc00e305710038c17b400e304730038c11d400e305650038c1b6400e3050b0038c264400e3048b0038c23ac00e305070038c1a9c00e304710038c15ac00e306510038c1a2c00e306850038c15fc00e3) (ReplayFast.packedGroup 1 0x12e002a004b82848012e00c2004b82968012e0a5e004b82b88012e0bda004b82398012e08ea))))
def a8 : List (Nat × Nat) := [(37,0x19e09c03901700b4056026808803a00c), (48,0x1c80cf04e01c80b4056026808803a00c), (94,0x1d00e2e62007903901a80cf05f02c0124080038817009e04d017008803a00c), (99,0x6ed08083fc1e40e403e01c80c8060)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf18246803c6015e00f18317803c610a200f18043803c6132600f1812a803c6126200f18156803c6046a00f18161803c60a7e00f18321803c60a9a00f180ac803c6026e00f180fe803c6057200f18066803c60d6600f183a1803c60cc600f1842f803c6012e00f183de8162a019b04bd0066c12fc019b06b70066c22640aed00af805781182010f062f0043c2144010f05a70043c25cc0a7d006d8167801b6097a006d825d801b6077a006d8344801b60836006d8207801b60bc2006d80368021e0f7e008783178021e11f6008782d48021e1262008784ef8021e07b20087815f8021e082a0087809d8021e0f920112801ac0abc006b0507001ac0b3c006b097d001ac1874006b04bb001ac12fc006b050b001ac1234006b0223001ac0184006b00350043c0b1c010f00990043c0364010f07bb0043c24f4010f070b0043c04dc010f01390043c0224010f008b0043c03d4010f02a70043c2174010f07b50043c162c010f00870066c092c019b012d0066c17a4019b06330066c25e4019b055100e04021e06060087844e81022006b0061001ac088c006b02d1001ac0abc006b061d001ac076c006b050b001ac1424006b00350043c092c010f05e90043c0a0c010f025b0043c147c010f004b0043c18cc010f09790043c16dc010f05df0043c1544010f01fd0043c18b4010f01c10043c0ac4010f062f0043c20d4010f045b0043c112c010f042b0043c17f4010f07c10043c26940749004b82768012e09de004b83ca80f3a006b0061001ac1a4c006b0685001ac0ef4006b0689001ac103c006b0675001a4009e002a002784758009e055e0027830e8009e03b60027800e8009e11de002782858009e0a12002782838009e1322002783b48009e0916002782468009e091e002780258009e00e2002780438009e0836002783208009e07ae002784c48009e0ca6002782cf8009e0c660027834b8009e0ca2002783458009e0d020027833a8009e02220027835e8009e0ce2002784e38009e004e00cd822980336043600cd8481803360c5a00cd84138033603fa00cd80e0802ee0aa60a0c8013c123c004f03d70013c106c004f068b0013c1a04004f01110013c18cc004f059f0013c217c004f082f0013c1e74004f08970013c0704004f03e10013c0a84004f09e50013c14fc004f05910013c26fc004f05530013c1544004f01ad0013c1934004f03fd0013c2714004f04370013c009c0177087502fc4021e11d60087800a8021e11de008784c88021e003a008783b48021e0096008780388021e0132008781578021e0c3a008780ed8021e0a16008782848021e091a008780738021e008600878043802ee025a00bb82cf802ee0c6600bb805d80336043600cd810580336120600cd8316803360fe600cd80fe80336104e00cd80f480336038200cd82a9814fa0177048d005dc23ac01770769005dc264401770015005dc0abc0177061d005dc23bc0177001d005dc012c01770071005dc0264017700e7005dc010c01770087005dc04b401770831005dc0b1c017704bd005dc129c017704a5005dc12fc0177050b005dc14240177048b005dc27ac017705ed005dc194c01770697005dc19440177068b005dc27a4017702ad005dc1fdc01770829005dc15dc01770425005dc0e7401770149005dc21841105008784188021e097a0087825f8021e08120087810d8021e0416008784818021e11360087814e8021e0fde008781818021e070a008783da8021e1036008780048021e0aee008780a38160a00e304a50038c129c00e307690038c123400e306550038c1d6c00e306b10038c23ac00e302af0038c187400e304bd0038c12ec00e304bf0038c122c00e305070038c1a9c00e304710038c1a6c00e3046f0038c1a4c00e308ef0038c142c00e305090038c123c00e300710043c1acc010f06d30043c1ce4010f062f0043c1784010f09b50043c199c010f04170043c2144010f06330043c264c010f08fb0043c24c4010f02bf0043c08d4010f03df0043c119c010f053f0043c1f24010f081d0043c169c010f01130043c0ab4010f015702bb401c611d600718157801c60c3a007180ed801c6091600718283801c60d4e00718238801c60d3600718237801c60d2600718477801c60a1600718284801c60ed200718247801c60d6a0071835b801c600e200878043802ee079e00bb8319802ee0b3e00bb8057802ee043600bb8481802ee0c5a00bb841a802ee104e00bb80fe802ee03d200bb80e0802ee0aa6053e8057c12f4015f04a70057c1294015f04bf0057c23ac015f048b0057c27ac015f09ed0057c112c015f05ed0057c279c015f06530057c1a5c0ca1008781578021e0c3a008782848021e091a008782478021e136a008782768021e09de008780968021e0f2a0087842f8021e012e0087840c8021e120a008781568021e02a606088038c0ef400e306890038c25d4081d004b81578012e0c3a004b825e8012e0976004b82858012e0a12004b82468012e05a2004b81118012e00c2004b8025801c60132007180388021e082e008781ea8021e0c66008782cf8021e12f20087847f8021e112e008782db8021e0bd2008781418021e0842008781ef8021e0866008782a88021e04b6008783e78021e109e008780de8021e08ce0087814f8021e105a008780678021e0baa0087808a8044a00e302230038c16bc00e309790038c13b400e304ef0038c0ef400e30a090038c04b400e3024b0038c240c00e3082f0038c17a400e301bd0038c09ac00e301710038c0f0c00e309a501b84012e0446004b81688012e00960071822e801c6082e007181ea801c6048a00718428801c60ebe007183c6801c60a9609788030c0abc00c3061d0030c209c00c3090304d04012e0446004b82d78012e12f2004b82768012e09de004b81de8012e0f2a03ce800ec0054003b0509000ec0074009700610025c14b40097052f0025c15c4009705ed0025c11cc009704750025c1594009706d90025c012c00e300a50038c029c00e306610038c20240d69) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6d8080801b600da00f18163803c6013200f1806c803c60f7600f1849e803c60e1600f180ac803c6026e00f1809c803c6011200f18045803c601ea00f18459803c610ba00f182c58114a00db08710036c0b3c00db08eb0036c0abc00db061d0036c076c00db048b0036c141c00db06a70036c11c400db069b0036c11bc00db06930036c23bc00db050b0036c142400db07690036c123400db048f0036c01b401e300af0078c18bc01e308510078c091c01e302550078c0b0c01e306430078c04dc01e300f10082c0f5c020b012d0082c217c020b00970482403c60c6600f08080c0aec0203062d0065403c60b3e00f18438803c6059e00f18475803c6055e00f1830e803c6094e00f18252803c60ed2) (ReplayFast.packedGroup 2 0x6b00e7001ac20c4006b00db001ac1f44006b0063001ac03d4006b0089001ac055411650027800e8009e09760027825f8009e0916002784758009e002a002782838009e0d4e002782388009e0d36002782378009e11de002784c88009e0ed2002781578009e0c3a00278013800d6059e003584be800d6006a))))
def a9 : List (Nat × Nat) := [(14,0xcf04e01c80b4056026808803a00c), (19,0x4001c80cf04e01700b4056026808803a00c), (26,0x7f03c019e07f03981c40b8050027813405a00c), (37,0x33c17c0af05181cc0e002e), (48,0x10007f83901ae0d406782fc13807302680b803a00c), (56,0x2000fe072035c19e07c03981c00b405602680b804401d), (67,0x2000fc07903c41c80d4067833017c0af05102380e002e), (87,0x1fc0f0072038019e07303801680ac04f02680b804401d), (93,0xda06582ac09e04d), (102,0x1dac2fc0fe07c01cc09e03e), (128,0x8003901c20dc06b835019e0c9)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2780528009e014e002780138012e0892004b84048115a004f08170013c2054004f08110013c23ac004f08ef0013c142c004f05090013c0abc004f061d0013c009c0097004b0033c086c00cf020b0033c18b40461004b84758012e0916004b80308012e0cc2004b82298012e0796004b82f68012e0b3e004b83198012e0ca6004b844b8012e0382004b834b8012e07b6004b83288012e0f8a004b83458012e1402004b84ea814fa006b0991001ac0054006b001d001ac007c006b0023001ac204c006b0815001ac129c006b04a5001ac1274006b048b001ac23ac006b0507001ac1a9c006b0471001ac23bc006b050b001ac123c006b004b001ac14b4006b052f001ac15c4006b056b001ac23e4006b0459001ac17b4006b0651001ac19c4006b0473001ac1a2c006b06e3001ac11d4006b0681001ac1b34006b06b3001ac019c006b06d1001ac0264006b00350038c010c00e3056d0038c112400e3064d0038c202400e3007d04d34019e05a6006784078019e100e006783308019e0d6a0067842f8019e13be0067809b801b2009709910025c00540097001d0025c007c009700230025c205c009702d30025c23ac009708ef0025c142c009705070025c0abc0097061d0025c019c009702cf0025c277c0097097d0025c0564009701390025c012c00e302c70038c026400e300d90038c1c2c00e300890038c022c00e307d30038c22cc00e300f50038c0ff400e303d70038c1ed41281004b809b8012e02b2004b84758012e055e004b830e8012e102e004b840a8012e1022004b81698012e11de004b82858012e0a12004b82838012e00e2004b8025802be0b3e00af8319802be038200af805d802be016200af80578033e043600cf81058033e0c5a02308057c23ac015f02af0057c1874015f01db0057c23bc015f00af0067c114c019f062f0067c1824019f01fd0067c206c019f058f01ce402c6102200b18025802c60ed200b18246802c60caa00b18475802c6055e00b1830e802c6102a00b18169802c6057600b1842f802c6012e00b18057802c600da00b182c5802c60c5e00b1815c802c6021e015a8038c04dc00e301590038c0b4c00e3041b0038c103c00e306090038c203c00e308490038c102400db009704824019e003a006782528019e094e006783b48019e091a0067832a8019e0eb6006783588019e11d6006781578019e0c3a006784c88019e002a0067800f8019e00460067840b8019e11de006782858019e0a12006782838019e004e00678033801b612fa006d8333801b60086006d8227801b60436006d8105801b60c5a02308033c026400cf02c70033c205400cf08110033c0b4c00cf08090033c21b400cf00610033c019c00db03cb0036c114c00db059f0036c18cc00db00350036c070400db03f10036c069c00db09e3029f4019e01320067842f8019e0086006781eb8019e00ce006d82cf801b60c6608968021c0264008700e700214019e058e0067825e8019e0976006782348019e07c2006783e28019e019e006783e48019e02260067808b8019e0232006782c58019e0bd600f28030c026400c3041b0030c102400c300e700214009e094a002782538009e0ed2002782468009e0caa002783ad8009e0d62002784758009e055e0027830e8009e05a600278013801860cce0061820b8018607aa0061822e801860b3e00618407801860c5e006184f08018602b6006183048018613520061840f81082004f08090013c201c015d0023840b8008e102a002384088008e05a60023825d8008e094e002382528008e097e002384758008e11de002383ef8008e0fb6002383f18008e0fca002384b58008e0046002782968009e0a5e002782b88009e0892002782f68009e135a002782398009e0d9a04748011c25ac004702230011c142c004702af0011c1874004700230013c21c4004f09df0013c04bc004f01370013c04e4004f00270030c026400c300d90030c1c2c00c300890030c022c00c307d30030c03d400c3085d0030c1ed400c3058b0030c0c3400c304090030c0f2c00c303f10030c18ac00c3016d04974009e0896002782078009e10be0027804b8009e0062002782c58009e0532002780588009e114203a48011c088c004704bd0011c12ec0047050b0011c1424004704170011c0f540047044f0011c1174004704670011c092c004706330011c25b4004708970011c0274004703df0011c033c004707c90011c044c004701170011c244c0047073b01d64007e003a001f800a8007e1322001f84758007e003e0023815b8008e014a002380538008e004e002380118018600de04568011c1304004704bd0011c12fc004708eb0011c23bc0047050b0011c14240047048b0011c0abc0047061d0011c01c4004701010011c1984004704530011c1024004703cb0011c17b4004708310011c194c004706970011c19440047068b0011c1a04004709e90011c19d4004702ad0011c1fdc004708290011c15dc0047065b0011c1d5c0047014f0011c21cc0047002300334009e014e002780528009e056e002781688009e044600278013801860a86006182a280186081a006182248018608ae0061813c801860fce0061812580186106600618141801860a2e022e8013c088c004f00a50013c0adc004f02af0013c1874004f00610013c0404004f096b0013c0f2c004f05af04bc4007e003a001f825d8007e094e001f82528007e093a001f825f8007e0916001f84758007e002a001f82838007e0d4e001f82388007e11de001f82858007e0a12001f84c88007e091e001f80138007e0a5a001f82978007e0a66001f82a18007e0a8a001f82a38007e0ae2001f82b58007e11f2001f82068007e0bda001f83288007e0ce2001f803b8007e08e6001f83458007e1316001f83718007e0b02001f823a8007e0d02001f83668007e0d66001f800f801b608b2006d8088801b61062006d8073801b6006a006d81fa801b600c6006d84d3801b6127e006d803e801b60252064c8031c20f400c705990031c05440b59) (ReplayFast.packedGroup 3 0x2383618008e090e002382418008e1322002382448008e0d3a002383288008e0d16002383428008e0d02002382998008e0c36002382a38008e0a8a002382a18008e0a2a0023828e8008e0a36002382468008e1316002380118009e004e002f8322800be0222002f8017800d60cc20035800f800d60cae003582b6800d600c600358419818fa003f0875000fc035c003d002f842f800be00da002f806181e02004f048f0013c0b44004f07e70013c0a0c004f02c50013c0914004f06dd0013c04a4004f00d30013c2344004f086f000f4008e056e002380528008e11da002383308008e1066022e800fc0abc003f0705001740076002a001d84c880076003a001f800f8008e00460027801a8009e056e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2384778008e055e0023800e8008e0c960023816b8008e05aa002380ef8008e0c3a002382b88008e0bda002382398008e08ea002382b78008e03ca002382978008e0a12002382858008e091e0023803a8008e03ce002383278008e0916002382838008e0d4e002382388008e11f2002383388008e0dc60023824e8008e0daa002383668008e00f6) (ReplayFast.packedGroup 0 0x2384758008e002a))))
def a10 : List (Nat × Nat) := [(14,0x6782700b4056026808803a00c), (15,0x2700d605c028013409402d00e806802800c), (17,0x8002700b4056026808803a00c), (33,0x7f01fc0e6071030813c09a01d), (48,0xfe07002b80e6071027813405c01d), (49,0x5f808003f81fa0f407603a81ae0b005782b414802c), (54,0x5800fe061027813404001d)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27d0011c0fb4004702c30011c20ec0047090d0011c196c0047030b0011c00ac0047004703b840076056a001d8479800760d16001d8340800760cea001d835e800760ce2001d8478800760e8e001d823980076055e001d830e800760c92001d816b8007605aa001d80f08007609ee001d827c8007609fa001d84cf80076124e001d8051800760932001d824680076091e001d816880076003a002383308008e004e002380178008e09ce002382638008e09d2002382888008e0bb2002383378008e0daa0023829f8008e0d8a00238011800d60d0a003583f3800d60492003584ce800d60cb60035801a800ee0466003b8142800ee04d2097c801ac2234006b02b9001ac0884006b05c7001ac2184006b0995001ac0a4c006b0003001ac176c006b07ed00bb4008e0c920023816a8008e0956002382568008e0052002380408008e058e002381578008e0c3a0023816b8008e09ee0023827c8008e124e002380518008e056a002383fc8008e00760023801a8008e12fa002381148008e0046004583f68011611a2004580508176a006b02a5001ac2234006b04c7001ac0abc006b061d001ac1924006b02d7001ac0b54006b01e1001ac13dc006b04fd001ac249c006b0269001ac00d4008b00a10022c176c008b07ed0022c05dc008b06470022c0a4c008b022100b9400ee054a003b8258800ee095a003b842d800ee1096003b8437800ee0062003b802d800ee0bae003b82408015a006b07f9001ac00a4006b0081001ac0b1c006b02af001ac1874006b0649001ac0b5c006b04f7001ac249c006b00a3001ac03cc006b08d1001ac03fc006b00fd001ac036c006b0321001ac20f4006b0035001dc191c007702b9001dc0884007705c7001dc21840077000d0474400d609d200358273800d6053a00358413800d60f0a003580ea80cf2005f02c70017c0b44005f02b50017c23cc005f06bd0017c19c4005f08f10017c1d1c005f04730017c0abc005f061d0017c1924005f02d70017c0b54005f01e10017c13dc005f04f90017c13f4005f099f0017c249c005f00a30017c126c005f048d0017c123c005f05130017c186c005f07750017c1b8c005f05570017c1564005f05390017c260c005f064f0017c1b3c005f02b90017c0884005f047d0017c11ec005f007f0017c034c005f07570017c2184005f00250017c2654005f003b0017c108c005f07110017c1bf4005f07e10017c12dc005f00a10017c0a24005f08f50017c093c005f08550017c0594005f07ed00bb4009e055e0027830e8009e0c920027816b8009e09ee0027827d8009e133e0027815a8009e11e600278013800be0a22002f8446800be0be6002f84c2814fa004f02d10013c0ad4004f08f30013c1af4004f06710013c23c4004f07470013c11cc004f02af0013c1874004f06490013c0b5c004f02d50013c0784004f04f70013c13e4004f099f0013c249c004f00a30013c126c004f048d0013c123c004f05130013c1dd4004f06e30013c155c004f05590013c1554004f05390013c1104004f09830013c193c004f06cf0013c0ae4004f02210013c11f4004f047b0013c01fc004f07570013c2184004f00250013c2654004f003b0013c108c004f00410013c0174004f07110013c1f84004f00310013c0484004f04b70013c12e4004f02890013c2114004f08690013c21d4004f04450013c0914004f00550013c254c07c5001d8345800760d02001d833a80076056a001d8478800760e8e001d823980076055e001d830e800760c92001d816b8007605aa001d80f080076133e001d84938007611e6001d8051800760932001d824680076091e001d815d800760432001d800e8009e058e002784178009e013a0027800f8009e098e002782888009e0bb2002783378009e0daa0027829f8009e0102002783628009e095a002782558009e004600278386803e2004702c30011c036c004700d90011c0c84004705d10011c20f400470269013d4007e058e001f815a8007e11e2001f83a38007e08e6001f81578007e0c3a001f83248007e05ae001f816a8007e03c2001f84cf8007e124e001f84798007e0146001f824d8007e091a001f82478007e0a26001f83ba8007e0a72001f84d88007e0d9e001f82228007e00fe001f80698007e10e2001f80908007e0e160568800ec0abc003b061d000ec1924003b02d7000ec13dc003b04fb000ec267c003b02b5000ec23cc003b001d000fc1444003f088d000fc17cc003f0985029f40076056a001d805180076055e001d815d800760432001d8345800760d02001d833a8007611e2001d83a38007608e6001d830e800760c92001d816b8007605aa001d80f08007609ee001d827e8007609f6001d84cf80076124e001d8479800760936001d824680076091e001d8289800760c36001d83ba800760a72001d8220800760d9e001d800e8007e0d0a001f81228264a003b007f000ec156c003b0559000ec217c003b068b000ec1a04003b00a3000ec0ad4003b001d000fc0b3c003f0871000fc0354003f07bd000fc0484003f08db000fc04ac003f0399000fc04bc003f0133000fc1f74003f0785000fc00c4003f0783000fc108c003f0299000fc195c003f083f00ea400760aaa001d82ac80076088a001d846a8007604fa001d84a9800760586001d841d80076121a001d81f6800760cb6001d818580076008a001d801581dc2002b08eb000ac122c002b0489000ac123c002b02af000ac0054003b0507000ec1424003b050b000ec23bc003b06a7000ec11c4003b001d000fc192c003f02d7000fc0b54003f056f000fc146c003f0515000fc0794003f0075000fc077c003f01e7000fc1874003f069d000fc193c003f052f000fc14cc003f0571000fc23e4003f0651000fc186c003f05ed000fc19c4003f068b000fc11cc003f06e3000fc1a04003f0475000fc120c003f0487000fc1274003f06d5000fc1b34003f007b000fc008c003f0815000fc204c003f08ed000fc15b4003f001f0013c0ac4004f00970013c25fc0cc1) (ReplayFast.packedGroup 3 0x2b50011c23cc004700230013c1444004f088d0013c17cc004f0985029f4008e10be002383458008e0d020023833a8008e056a002384788008e0e8e002382398008e055e0023830e8008e0c920023816b8008e05aa002380f08008e09ee0023827e8008e133e002384938008e11e6002380518008e0936002382468008e091e002382898008e0c36002383ba8008e0a72002382238008e0882002383678008e0156002380928008e10320023803f8008e0046002782228009e10e20027806a8009e02560027846d8009e025e002783858009e0e2e002781cc8009e0f0a0027804f8009e0532002782118009e11ea002783fa8009e121a06008011c1554004705590011c0b3c004709530011c0a040047))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1f82468007e091e001f815d8007e10be001f810c8007e0046001f84178007e013a001f800f8009e098e002782888009e0b82002782ec8009e0cde0027836a8009e0156002780148009e0d8a002783b98009e0b86002782578009e02a6002780618009e110a00308011c0abc0047061d0011c1924004702d70011c13dc004704fb0011c267c0047) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1f83408007e0cea001f815a8007e11e2001f83a38007e08e6001f81578007e0c3a001f83248007e05ae001f816a8007e03c2001f84cf8007e124e001f80518007e0932) (ReplayFast.packedGroup 0 0x7e0d16))))))
def a11 : List (Nat × Nat) := [(10,0x2700b4056026808803a00c), (14,0x64808003fc1c80d606a02700b604e026808803a00c), (15,0xc9057e08003f81c80d606a02700c205b027013403a00c)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6bd0038c194c00e306750038c1a5c00e306810038c19440d15005f84758017e002a005f815a8017e0a26005f80518017e055e005f815d8017e0432005f800e8017e0916005f832f8017e08e2005f834d8017e08de005f800f8017e00ce005f81618017e00aa005f804b8017e0152005f842f8017e00f2005f83508017e091a005f832a8017e11e6005f824d8017e091e005f802f801c608e600718354801c60ca60071834b801c60ca200718345801c60d020071833a801c60d7a00718338801c60dc6007180388022608d60089835a80226103200898036802260d66008980a98022601920089803f8022608be0089820c802260c5e007c803fc14e400ff0537003fc1fec00ff00ef003fc01ec00ff013f003fc04940d99007d8428801f6048e0254803dc170c00f705e5003dc1fec00f7008f003dc12bc02790071804b801c610be00718051801c610e20071806e801c60f4600718061801c60f0a00718018801c60532007180128015a00cf00970033c217c00cf05550033c156400cf00790033c028c00cf02af0033c1c2400cf07a10033c1e8c00cf006d0033c10e400cf046b0033c20ec04f9005f804b8017e0152005f842f8017e0a72005f829b8017e0aaa005f82ab8017e00f2005f81578017e0c3a005f80518017e091a005f83b68017e0d66005f83688017e0d6e005f83178017e00da005f80a98017e0e12005f81618017e00aa005f835a8017e008e005f808e8017e0d9e005f82e18017e114e005f80848017e0cca005f811c8017e04ca005f83d48165200af068b002bc196c00af0681002bc19d400af0657002bc1d5c00af083f002bc1fd40c01005582aa801560ab20055816782352003f0097000fc217c003f02b5000fc144c003f0539000fc14dc003f0555000fc1564003f0079000fc0abc003f061d000fc23cc003f00a3000fc126c003f048b000fc1234003f048f000fc007c00ab0651002ac1a5c00ab0653002ac1d1c00ab0473002ac1db400ab06b3002ac013c00ab064b002ac014c00ab02c7002ac237400ab09b1002ac1c2400ab00d9035a4014e0d660053801181b42009f048d0027c1db4009f06b30027c025c009f085f0027c01e4009f00a30027c126c009f048f0027c15bc009f099b0027c1b3c009f06e30027c19c4009f06bd0027c19d4009f06810027c011c009f02cf0027c2354009f027d0027c0b0c009f083b0027c1e840d19004780518011e055e0047835a8011e10e20047806a8011e0f7a004780908011e0e16012a8017c1f5c12a10023804b8008e00f2002381578008e0c3a002382d88008e0486002384128008e0ebe002384988008e0586002383328008e0e12002383e181e22003f085f000fc1a2c003f0681000fc19d4003f06bd000fc19c4003f06e3000fc266c003f064b000fc16c4003f07e7000fc25140d09001d847580076055e001d830e80076002a001d815a8007611e6001d8245800760cbe001d8051800760932001d824680076091e001d83248007611e2001d816b8007605aa001d849380076010a001d84cf800760e8e001d827c8007609ee001d80f0800760cba001d8239800760d2e001d8328800760d16001d8340800760cea001d835e800760ce2001d800e8007e003e002383308008e0046002f80178011e098e004782888011e0b82004782ec8011e0cde0047836a8011e0102004783628011e0b86004782588011e0956004780238013e0d0a004f80278014e12fa005381198014e04520053815c8014e0fde02268027c1704009f048d0027c0ad4009f08f10027c1d1c009f04730027c0abc009f061d0027c1924009f099f0027c1264009f05110027c1b54009f06c50027c170c009f08310027c23cc009f053f0027c2234009f04c70027c0b1c009f06610027c0b5c009f04f70027c249c009f004f0029c176c00a706210029c1ed400a700a10029c234400a702c30029c036c00a703210029c069c00a7083d00db4013e0b82004f815a8013e0fda004f84458013e0c8e004f814d8013e017202268025c0b1c009702af0025c1c3401f1004784188011e058e004783fc8011e0ff6004780228011e02060047847b8011e092a00f68022c0a94008b00530022c120400ad002f8340800be0cea002f815a800be11e2002f83a3800be08e6002f8157800be0c3a002f8324800be05ae002f816a800be03c2002f827b800be09f2002f827e800be133e002f8493800be11e6002f824d800be091a002f8247800be0a26002f830d800be0eea002f8371800be0a72002f8223800be0c9e002f8367800be005e0045823f8011608f60045803f8011601c20045806980116024a0045801a801160d0a0045801d8011601420045847a801160fda0045842a8242a00770831001dc0b1c007702af001dc1c0c007708d1001dc211c027d00358418800d60ff2003583fd800d6116e003580a6804fa004702af0011c1874004706490011c0b5c004704f70011c13ec0047099f0011c0ad4004708f30011c008c006b0511001ac2234006b05f3001ac26140a7d0023815a8008e11e2002383a38008e0cc2002383408008e0cea002382398008e055e0023830e8008e0c920023816b8008e05aa002380f08008e09ee0023827c8008e09f6002384cf8008e124e002384798008e0936002382468008e091e002382898008e0eea002383718008e0a72002382238008e0882002383278008e0d9e0023823d8008e00fe002380928008e005e00238011800d612fa00358119800d60452003583f78089a004704470011c14e4004705550011c1564004709530011c0fb4004708750011c035c00470023001ac1a14006b0851001ac264c006b0595001ac0b14006b0027001ac09dc006b0035001dc1c840077071f001dc013c00770867001dc211c027d003582ad800d60ab200358150800d6008e00358211800d60fee01d68017c0ae4005f00b90017c165c005f07ef01cc4009e059e002782aa8009e0ab2002781148009e1066027c8011c0a94004700eb0011c1fec004707830011c017c10fd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1f804b8007e0432001f800f8013e00ce004f81618013e00aa004f80278017e0c96005f802f801c611ba00718417801c601a60071806d801c601b2007180a9801c6018600718064801c607f600718235801c60d6a007183c2801c60d660071821a801c60d960071841f801c608e600718354801c60ca60071834b801c60ca200718345801c60d020071833a801c60d7a00718338801c60dc60071803f801c60832007180a0801c6034601d68027c23ac009f02b50027c144c009f05390027c14dc009f05550027c1564009f02af0027c1874009f048b0027c197c009f04710027c1a6c009f046f0027c23cc009f049b0027c123c009f099b0027c013c00e306e30038c11cc00e306710038c1aa400e3) (ReplayFast.packedGroup 2 0x7e11d6001f800a8007e056a001f82898007e0ab6001f829c8007e0ab2001f800e8007e00f2001f83508007e091a001f832a8007e0916001f832f8007e08e2001f834d8007e08de001f84798007e0146001f824d8007e091e001f81578007e0576001f842f8007e0152))))
def a12 : List (Nat × Nat) := [(14,0x2000e406b02700ac04e026808803a00c), (15,0x4001c80d604e02480c2056026808803a00c), (17,0x3b584001fe0f307883901a80cf03801840b805b027813404000c), (19,0x8003f41e60e106e03601a0060), (23,0x6b02e014009a04a01780b403a00c), (26,0xfe03f81e80e206e02f00bc04c00e), (29,0x7f01fc0f407103701b00bc05c028013409400c), (34,0x4b80dc03e01800bc04c00b), (35,0xed60fc03581840b6050026812803a00c), (37,0x10007103701b00d005c028013409400c), (41,0x1d0c2000ff07983901a80cf03801840b805b027813404000c), (42,0x7e83cc1d80dc), (43,0x19201e609a01d00b004401e), (61,0x5540bf05381fc08003f819c0bc050027812805e004), (62,0x4001e20ec068033c15e070), (63,0x3a11c5caa817e0a703f81e608003f81780b6050027812805e004)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2af004fc1874013f08f3004fc028c013f048d004fc1db4013f06b3004fc1b44013f062f004fc027c015f029d0057c2124015f085b0057c1edc015f07fd0057c2184015f00af0078c038401e300e90078c1c0c01e302c30078c029c01e3097d0078c185401e300cf0078c219405e900e983b6803a60d6600e9835b803a6016a00e98075803a60d9e00e98092803a601d2013e8075c170c01d70109009e403860aaa00e182ab803860cca00e1810780386047202668057c0c3c015f03630057c2194015f078f0057c057c02ed009f800a8027e003a009f84758027e0916009f832f8027e08e2009f834d8027e08de009f83498027e003e009f80278027e056a009f82898027e0a72009f82468027e0a6e009f83b68027e0d66009f835b8027e016a009f83688027e0c5e009f803c8027e055e009f830e8027e0d0e009f80518027e013e00af8161802be00fa00af8053802be12fa00af835a802be10e200af808e802be01aa00af83df802be01ba00af8367802be0b8600af805780386019e00e1841a8038610ca00e18431803860c2a00e1817f803860cee00e181f3803860eae00e1800581e2a019f079b0067c1654019f01f70067c13fc046500b18247802c60d0200b18342802c60cae00b183fd802c612b600b1809f802c6028e093a8057c0ad4015f06610057c102c015f06a90057c1fec015f06530057c04fc015f06970057c0524015f07190057c1944015f07850057c0a64015f0025002b4029e0aaa00a782ac8029e00aa00a782cc8029e043200a784208029e106600a783cd8029e0b2a00a780fb8029e09fe0596804fc1a4c013f004f004fc0ad4013f0513004fc14e4013f048d004fc14dc013f076d004fc1acc013f06b7004fc156c013f0555004fc1564013f0079004fc1a1c013f067d004fc23cc013f00a3004fc122c013f02af004fc1c2c013f0705004fc1c3c013f06ff004fc1e84013f0089004fc254c013f0071004fc1944013f0697004fc194c013f0747004fc1984013f009f0053c19c4014f06bd0053c19d4014f06770053c1a04014f08750053c1a34014f00310053c20ec014f02990053c0094014f01d50053c1fd40d81009f80518027e056a009f82898027e0a72009f82468027e0a6e009f83b68027e0d66009f835b8027e00f2009f81578027e0e16009f80448027e0f42009f805a8027e0c5e009f82ad8027e0ab2009f830e8027e11e6009f824d8027e091e009f83718027e013e00a783678029e024a00a780748029e0e3600a783918029e053200a780148029e004a00a781508029e0c9a00a782618029e014a00a7831d8029e107601d08052c1fbc014b021f0052c24b4014b08790052c165c014b01930052c0a5c014b02110052c20ac0301009f824d8027e0dc6009f82aa8027e0ab2009f80518027e0d6e009f803c8027e055e009f83858027e0112009f84a98027e0f42009f837f8027e0e02009f83878027e0e0e009f83828027e0e06009f805a8027e0c3a009f82478027e0b86009f80468027e013e00a5842880296048e00a58498802960cca00a5808480296110a00a584538029609460030804fc126c013f06e3004fc156c013f0559004fc01e4013f00a3004fc123c013f03e7004fc1014013f0875004fc1e5c013f083b004fc00c4013f08f5004fc0a64013f0029004fc1e3c013f07ed004fc238c013f01d1004fc13740c99008d82e180236054a008d82f2802360ff6008d803d80236011e008d84338175a011702cf0045c18bc011705550045c1564011700270045c09f4011704ff0045c2104011708330045c094c011701f70313402260d6a0089843880226023a008983df804aa00e3049b0038c1a2c00e306810038c19d400e306bd0038c19c400e306e30038c196c00e300790038c028c00e302b50038c123c00e302af0038c0b3c00e309530038c20ec00e306570038c09f400e308750038c1e5c00e302190038c00c400e308f50038c0a6400e300290038c1e3c00e307ed0038c238c00e301d10038c13740c99004f815a8013e0a26004f829c8013e0a6e004f803c8013e055e004f830e8013e11e6004f83438013e0cfa004f835f8013e0ce6004f80518013e0936004f82458013e091a004f82478013e009e00718328801c60d2e00718329801c60e8e00718239801c60cc2007183b6801c60d6600718038802260da20089804c802260112008b83258022e05ae008b816a8022e0ade008b84cd8022e09fa008b827c8022e09ee008b80f08022e0d9e008b83718022e1306008b830d8022e01c6008b80698022e0ce2008b815c8022e0442008b83838022e0d7a008b83608022e011a008b833a8022e10c2008b80128022e0026008b80048022e00be008b83448022e0dca008b833b8022e10ae008b83f68242a011300990044c0b44011305550044c1564011305570044c01e4011302af0044c1874011300a30044c0ad4011305b10044c18b40113021d0044c209c011308230044c1f9c011307e10044c260c0113028b0044c189c0113020f0044c0b140113097d0044c1994011305990044c20b4011302c30044c2344011307050044c2174011307f90044c1e1408090071829c801c6091a0071829b801c60eda00718359801c60ab2007182ab801c600f20071833e801c60d7e00718339801c601460071824d801c6091e007184a7801c6040600718325801c605ae0071816a801c60ade007184cd801c609fa0071827c801c603c200718367801c60dc6007184c1801c60c3600718338801c604420071835e801c60ec200718430801c6004a00718033801c6013600718372801c610ca007183f68242a00cf05550033c156400cf02af0033c017c00cf06770033c254c00cf06b50033c21c400cf00d50033c1c140061005f81578017e10ea005f806b8017e0e0a00308027c126c009f068b0027c1a04009f06750027c1af4009f06710027c1b8c009f099b0027c192c009f05b10027c1f9c009f07e10027c1f74009f06850027c196c009f07570027c1794009f08730027c21840f15) (ReplayFast.packedGroup 3 0xa70067c1a14019f097d0067c1794019f00af0067c033c01eb0757007ac218c01eb078b007ac21d40cad00f18338803c6053a00f183db803c60ffa00f1847a803c60dce00f18432803c60f1e00f180af805da00e302af0038c028c00e300790038c1bfc00e3070f0038c1c1400e306fd0038c126c00e3068b0038c1a0400e306750038c1af400e306710038c1b8c00e302b50038c123c00e307a10038c01c401e3097d0078c02bc01e307570078c009401e300b70078c184401e300310078c2114006d00af83f781852013f08eb004fc0054013f048b004fc197c013f0471004fc1a6c013f046f004fc1a4c013f001d004fc007c013f004f004fc0ad4013f0513004fc14e4013f0537004fc01e4013f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xcf83d08033e085a00cf841d8033e0b3200cf82d58033e054600cf84ad8033e0bee00cf82c18033e119a00cf84348033e00ae00cf814c800c200e3049b0038c1a2c00e306810038c19d400e306bd0038c19c400e306e30038c156c00e305550038c156400e300a30038c0ad400e3048f0038c0abc00e300f10038c01c4019f02c30067c01f4019f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xcf80518033e00f200cf837f8033e0e0a00cf837e8033e093600cf83458033e0d0200cf833a8033e0d7a00cf83388033e0dc600cf829c8033e0aaa00cf82ac8033e091e) (ReplayFast.packedGroup 0 0x33e055e))))))
def a13 : List (Nat × Nat) := [(39,0x18882000ff07203581a809c04901800b604f026808803a00c), (47,0x2700d605c028013409402d010007403400c), (51,0x3b597e8ba210007983c413806b02e014009a04a010007403400c), (56,0x64808003cc1e20e106a034019e0c90510270124070030016c0a004f026808803a00c), (68,0x3b585f01f807f03601700b601d), (69,0x10007e83cc1e20e407083701a80cf06481c00c004f), (70,0x5540bf053825c0fe03f819c0bc050027812805e004), (79,0xe06100072035819e09c04901c00ac050026808803a00c), (82,0x8003841ac0d0067832414409f04d024810c01e), (83,0x4001fa0f307883b01b40d4068033c1980c904e01c00b804f), (87,0x4001c20dc067827c0e0060), (88,0x31015f81fc0e1068033c1920ae051024810007f03d01b80bc04f02680b004000c), (103,0x32404001fa0f307803901c20d0067832414409c04901fc0e006c02d814009e04d011008003a00c), (112,0x1dac2000f30788384192078), (116,0x38185f81fc0ea0730390100079032016c09e03e), (117,0xbf03f810007f03c819c0bc03e), (120,0xb4c0f1068033c1920a2049008403a004)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1490074403ee060e00fb82ad803ee0ab200fb817a803ee043e00fb8496803ee0fea00fb80c9803ee03ae00fb814c803ee030e00fb8150803ee006200fb837d81932019f08650067c1fb4019f078f0067c05dc019f05010067c140c019f05970067c07dc11b10075800e801d600ce007583b3801d60e7a0075824a801d611d60075800a801d609160075832f801d608e20075834d801d608de00758349801d6003e00758027801d6056a00758289801d60ab60075829c801d60a6e007582ac801d600f200758479801d60d4200758051801d6093600758246801d6091e00758157801d6043200758330801d60cc60075822a801d60d52007583b6801d601ea00758329801d60d6600758213801d60d2e00758328801d60d1600758340801d60cea0075835e801d60ce200758371801d600e200758228801d6011200758438801d6023a0075838b801d612aa0075814c801d6005200758156801d60ff600758326801d60aba007580d58102a00e305550038c156400e302cf0038c20ec04f9006784758019e002a006782458019e0cbe006782388019e0d36006782378019e0d260067800e8019e003e006780278019e056a006782898019e0a720067829b8019e00f2006783508019e091a0067832a8019e055e0067830e8019e11e6006780518019e09360067824c8019e091e00678033801c6058e00718038801d6019e0075814e801d610b60075842e801d60f6e007583fe801d610c200758071801d611a2007584bd801d605860075806d801d601b20075807d801d60c960075816b801d605aa007582b7801d600ea010980f0804260e66010981488186a01f7061d007dc18b401f700fb0084c0fec021303170084c1e3c125d00fb82aa803ee0ab200fb82cc803ee107a00fb81ae803ee06f600fb817f803ee02be00fb8496803ee121a09168072c0c6401cb03ff0072c1e3c125d00e380738038e01ca00e38071803ee0d6e00fb835981b32019f08eb0067c0054019f00a30067c0074019f02b50067c144c019f001f0067c122c019f065f0067c11c4019f069b0067c11bc019f06930067c013c019f00670067c01c4019f06a10067c1234019f06550067c0abc019f061d0067c23cc019f049b0067c123c019f00cf007dc11cc01f706a9007dc194c01f70697007dc194401f7068b007dc1a0401f70675007dc1af401f70671007dc1b8c01f700fb0084c266c0c9500fb824d803ee0dc600fb8345803ee0d0200fb829c803ee0a6e00fb803c803ee055e00fb830e803ee014600fb8247803ee0c5a00fb84ff803ee021200fb8161803ee01a600fb806d803ee01b200fb832b803ee12b600fb82fb803ee020600fb8019803ee012200fb807d8043e0f0a010f832d8043e01ee010f82358043e0d6a010f805a8043e01ce010f84188043e0c1a010f83598043e011e010f825581b320213048f0084c1a2c021306810084c27fc0213049b0084c1b8c021302c70084c14e4021300790084c028c021302af0084c1c2c021307050084c1c34021306ff0084c1e840213065b0084c040c0213095b0084c16ac021306570084c03dc021308750084c00c4021304a30084c0414021308bb0235404160f76012a8081c17dc0b0500cf829c8033e0a6e00cf82aa8033e0ab200cf803c8033e014600cf82468033e0eda00cf83598033e0d6e00cf805a8033e01ce00cf807a8033e013e00cf81618033e01b600cf806c8033e0d6a00cf813f8033e01ee00cf841e80faa013f048d004fc1db4013f06b3004fc1adc013f0831004fc0b1c013f02af004fc1c0c013f070d004fc00ec013f09b3004fc04940d9d00718163801c600f20071815a801c6055e0071810c801c608aa007184d8801c6016a00718073801c608a20071808e801c601b2003a8033c23ac00cf00150033c122c00cf065f0033c11c400cf069b0033c11bc00cf06930033c007400cf001f0033c013c00cf02b50033c144c00cf05390033c14dc00cf00790033c0abc00cf061d0033c23cc00cf06870033c19f400cf06bf0033c19cc00cf049b0033c126400cf048d0033c123c00cf00710033c192c00cf02d70033c0b5400cf056f0033c266c00cf04fd0033c13e400cf04f70033c01d400cf01e10033c1b8c00cf061b0033c19c400cf02910033c1af400cf07330033c19d400cf06810033c1a2c00cf06510033c1a5c00cf06530033c1d1c00cf04730033c198400cf076d0033c258400cf06b30033c1adc00cf00b50033c019c013f029d004fc1edc013f06e5004fc219412150067833a8019e0d02006782ad8019e0ab2006783498019e0d0e0067833e8019e01460067815a8019e0936006781578019e01ea006780338027e0d1a009f814c8027e004a009f83b08027e0fde009f83fa8027e0452009f80ea8027e1076097c8038c23ac00e300150038c122c00e3065f0038c11c400e3069b0038c11bc00e306930038c007400e3001f0038c013c00e302b50038c144c00e300790038c1a8400e3048d0038c195400e302af0038c187400e308f30038c028c00e3009f0038c11cc00e306630038c1aa400e3062d0038c194c00e306970038c194400e3068b0038c1a0400e306750038c01c4019f04630067c02d4019f00cf0081c0b0c020700f90081c0a74020707b70081c1ff4020708610081c0c4c020703650081c0e9c0207078f0081c057c020702110081c087c020707f300bb403e6056a00f9807a803e6085a00f9807b803e612fa00f9822f803e6015e00f98438803e6023a00f983ab803e6004a00f98389800c201ef0555007bc156401ef083b02cc403d6056a00f58015803d6024e00f5838981e12019f04630067c02d4019f05370067c14e4019f05650067c1b4c019f06d10067c126c019f068b0067c1a04019f06750067c1af4019f06710067c1b8c019f00790067c028c019f048f0067c0abc019f070b0067c1c0c019f07070067c0224019f00cf007ac0a7401eb085b007ac1edc01eb07fd007ac01fc01eb0313007ac0d9401eb0411007ac1e3c01eb0855007ac057c02ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2b1007dc0ad401f70513007dc14e401f70537007dc01e401f702af007dc187401f708f3007dc19f401f706bf007dc19cc01f700a3007dc126c01f7048b007dc123401f7048f007dc020c01f700cf007dc23d401f706e5007dc0c6401f70671007dc03d401f706bd007dc19d401f70681007dc1a2c01f70651007dc1a5c01f70653007dc1d1c01f70473007dc1db401f706b3007dc038401f700fb0084c25f4021306b50084c02bc021308710084c04240d8100fb8183803ee063200fb829c803ee0a6e00fb82aa803ee0ab200fb803c803ee014600fb8246803ee091e00fb84a9803ee107600fb833b803ee10ea00fb8084803ee05ea00fb83f7803ea0213081d0084c00940213081b0084c00c40213) (ReplayFast.packedGroup 2 0xfb804d803ee056200fb8157803ee0c3a00fb815a803ee11e600fb833e803ee0d7e00fb8339803ee093600fb8247803ee01f6010983258042605ae0109816a8042613360109827e8042603c201098372804260c3601098432804260fda090a807dc026c01f70767007dc026401f7))))
def a14 : List (Nat × Nat) := [(51,0x4001c80d604e02480ac050026808803a00c), (56,0x10007e83cc1b80bb), (58,0x8003901c00d604e02480ac04d011008003a00c), (79,0x1c0c1fc0ea07303900e206e03601780b805b028013409400c), (103,0x4001e20e1068033c1920a2049024409e010), (113,0x1c5c1fc0ea07301c40de04f), (114,0x3f81e60d006783241440a004901f8058010), (122,0x7f02f01700b604a01d808003a00c), (123,0x10007e83cc1d80bb), (124,0x5d008003cc1e00ec070835019e0cc04e01fc0e006002f01700b604a011008003a00c), (125,0x17e82000fe07883901c20d606a027012406002d814409e04d011008003a00c), (129,0x554088014009e0300100044018004), (130,0xbe03f00fa07a03881b00b803c)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x48f0033c0abc00cf02bb0033c02a400cf02190033c013c00cf00670062c192c018b05d90062c0b5c018b02d50062c15bc018b00850062c1d8c018b06dd0062c00a4018b08dd0062c234c018b01150062c1c54018b00c30062c0b0c018b05d10062c0b34018b00310062c0aac04f5006784758019e002a006780518019e0d420067815a8019e11e60067800e8019e003e006780278019e055e0067815d8019e0432006780548019e00f20067824d8019e0932006782468019e091e0067803380316105e00c5846e80316018a010780608041e02a6010780618041e020e01218384804860f0a012181618048601a60121806d8048601b201218090804ce0b8201338073804ce025e01338002804ce02660135809a804de053601378012804de103601378018804de00720137801b804de10d20137823c804de001e01378079804de09520732809ac1704026b0117009ac222c026b031f009ac0d24026b032d009ac20f4026b027b009ac1fec026b02cd009f404ce0b8201338446804ce098e01338174804ce05ba01338310804ce05b20133841d804ce04f6013380db804ce059a013380d1804ce027e013383fd80b6a000b048d0002c123c000b07b50002c160c000b060d0002c0014026700070099c12a40e65012f8453804be110a012f8251800c2024308dd0090c030c024307850090c0304024300c50090c02a4024305110090c16e40243011f0090c0484025f029b0097c0094025f01190097c1e44025f00310097c0b34025f02ab0097c2114025f027b0097c00dc025f032b0097c0d24025f03370097c0a4c0f3d012182748048609ce012182e380486021201218087804860fba012184198048605d20121816e8048604d601d4808fc1394023f04e7008fc1ed4023f0583008fc0a4c023f0009008fc171c023f07dd008fc08940321006784758019e002a006780518019e0d420067815a8019e11e60067800e8019e003e006780278019e055e0067815d8019e0432006780548019e0a220067803c8019e091a0067832a8019e09320067836e8019e0d5e006782398019e0d52006780338047e0b82011f80368047e01ea011f80608047e0186011f83848047e0686011f81618047e01f2011f81728047e022e011f80128047e0232011f808a8047e0062011f81668047e06ae011f8155809ea022f05c7008bc20dc022f07f502e7403e60b8200f98446803e60a2200f98263803e6091a00f98157803e6052a00f9807d803e6127600f98310803e6064e00f98198803e6107e00f980d1806da00cf048b0033c194c00cf06970033c194400cf00f90033c126400cf05110033c1b7400cf02b50033c028c00cf02af0033c0aec00cf02190033c01e400cf08f30033c16e400cf0067008bc0b94022f010f008bc0094022f08d3008bc0b0c022f0115008bc0d5c022f0119008bc0b34022f04b5008bc09ec022f06c9008bc20cc022d011980128046601520119815a8046611b60119838a8046610de0788808bc2234022f04c7008bc25dc022f0113008bc16cc022f062300bc4045610e2011583d180456018600308089c0b3c022702690089c20f404f5010f82e38043e106e01088033c122c00cf06530033c1a5c00cf06510033c126400cf05110033c1b7400cf04e50033c139c00cf00a30033c019c021f05c70087c1f74021f02250087c0644021f02930087c05c4021f08e702e44019e0932006782888019e0dba006780548019e01460067814d8019e004a006780048019e00ce010f84738043e132a010f84448043e0b66010f81988043e0686010f83c48043e0f3e010f80608043e113e03268084c171c021307dd02e7403e6093200f98288803e60dba00f98054803e600f200f98051803e6091a00f98315803e60c0600f980f9803e603ea00f98172803e601f2010982e08042600da0109807a804260182010981a180426127601098198804260f3e01098193803ee0faa08ca807cc139401f304e7007cc019c01f305c7007cc1f740321006780548019e00f2006780518019e056a0067814d8019e004a006780048019e11a6006784738019e1112006784cb8019e0f12006783648019e096a07148027c2234009f05110027c0abc009f061d0027c0b1c009f004f0033c192c00cf02d70033c267c00cf04fb0033c13dc00cf0985029f4013e058e004f84468013e0a22004f803c8013e0932004f82468013e055e004f83ae8013e0b7a004f83178013e0ebe004f81618013e0e12004f83d18013e0f12004f83e181d3a003f001d000fc23ac003f02af000fc1874003f0015000fc0ad4003f08f3000fc122c003f065f000fc11c4003f069b000fc11bc003f0693000fc1a1c003f067d000fc1afc003f0673000fc126c003f048d000fc123c003f0513000fc14dc003f0539000fc007c009f00670027c0ac4009f00990027c026c009f004f007cc0a7401f307fd007cc218401f30075007cc03e401f706d1007dc0d9401f703a7007dc1db401f70211007dc11cc01f70597007dc1aa401f7021f007dc194c01f7064b007dc1a5c01f7099b007dc194401f706e3007dc1a2c01f70671007dc1a0401f70675035e403e601f200fb8325803ee05ae00fb816a803ee133600fb827e803ee03c200fb8372803ee0c3600fb84328242a01f300cf007cc0bac01f302f5007cc084401f3021f02cb401d6089a00758187801d606c6007581cf801d610ca007580af801d61216007580bb801d602d2061a8027c0074009f00670027c026c009f07670027c0264009f02b10027c23ac009f00150027c122c009f065f0027c11c4009f069b0027c11bc009f06930027c007c009f004f003ac0ad400eb0513003ac14e400eb0537003ac01e400eb02af003ac187400eb0687003ac23cc00eb00a3003ac126c00eb048d003ac123c00eb0075007cc03ec01f306d1007cc118c01f3076d007cc11cc01f306a9007cc194c01f30697007cc194401f3068b007cc1a0401f30675007cc1af401f30671007cc1b8c01f3099b007cc192c01f300f90084c256c0b55) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x121836e80486043a012184af804860b8e0121805b804860012012184ca804860686012183f0804860bd2012181398048604d6012183648048601aa03568083c13a4020f04e70083c01e4020f02af0083c1874020f02b50083c23cc020f00a30083c1c14020f070f0083c1bfc020f07a10083c1e5c020f093b0083c0314020f03430083c0c9c020f03310083c1f84020f083f0083c068c03b100c58288803160b7200c58446803160ebe00c5831880316126200c5811a803160a7e00c58488803160a9600c5819180316043a09428033c007c00cf05110033c005400cf001d0033c01e400cf08eb0033c0ad400cf08f30033c1a8400cf00a30033c126c00cf04990033c122c00cf04890033c123400cf) (ReplayFast.packedGroup 2 0x24305110090c0ad4024308f30090c16e40243088d0090c1d7c024306310090c24c4024300c50090c08d4024308750090c14fc024300310090c152c024300250090c250c0243022502e34041e0a220107815a8041e11e6010782dc8041e111a010780518041e0932010780838048605860121812a80486069e))))
def a15 : List (Nat × Nat) := [(2,0xb8044010007f03b81c80e206a028013c09a022010004802200c), (15,0x2000e406b0270124056026808803a00c), (39,0x1bb42000f1072035014409303081700b6050027813404000c), (51,0x8003901ac09c03081580a004d011008003a00c), (58,0x7983801a00c905102801240700300078030010), (98,0x10007f83c41c80d606a033c1920a204981c00c002c), (124,0x11008003f81e00ec06a02ec13809303901c009e04d010007402200c), (125,0x4001fc0f206a01fc0e406402780b403a011), (131,0x38b84001fe0e406b03501a00cf04981c00c005b028013c09a022010007402200c), (132,0xff067828012601e), (135,0xff067824c12201e), (137,0x4001fe0fd07603ac1b80ad), (138,0x2700fa06102e016c0a004f010007403400c), (139,0xcf05d824c12201e), (140,0x1e80c205c02d814009e04a010007c03a00c), (143,0x2200ff067824c0e2050027808002200c), (144,0x23810007f83c41c80d606a033c19209c04981c00c005c02d808003a00c), (151,0x17e08e03f813807f03b01b80bc05c02d808003a00c)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5c10085c02d4021700e70085c04dc021700db0085c034c021700a30085c03d4021708310085c1264021705110085c1b54021704e50085c139c0217048d0085c171c0217010b009dc128c02770139009dc1fbc02770879009dc173c02770293009dc0ab402770017009dc051c027d0139819f804e606460139841f804ea021705c70085c1ed4021702950085c01e4021705c10085c02d4021700e70085c04dc021700db0085c034c021700a30085c03d4021704990085c1444021706d50085c1394021704e70085c0abc0217061d0085c1234021701390085c00c4021702ab0085c04ec0217062d0085c1fbc021708790085c087c021705cf0085c165c021702930085c22a40217082b0085c083c021700170085c1a44021703470085c051c0217010b0097404ee09d2013b8273804ee0cc6013b819f804ee0646013b8365804ee0fea013b80d480762027305c7009cc1ed4027305c1009cc20c4027300e7009cc02d4027304e9009cc1394027304e7009cc01e4027302b5009cc126c02730499009cc00cc02730149009cc03f402730713009cc160c02730005009cc0b3402730293009cc04f402730879009cc0ab40273033f009cc0c8c0273083f00ea404de106201378163804de014601378157804de0e0a0137801d804de11a201378251804de10d20030807cc002c01f30499007cc144401f306d5007cc13a401f304e7007cc01e401f3048d007cc195401f302b5007cc23cc01f300a3007cc16e401f300f9009bc041c026f0025009bc02dc026f0133009bc0b0c026f00d3009bc036c026f00d9009bc04e4026f0785009bc00c4026f02ab009bc21a4026f0137009dc08740277013b00a0c1f84028301d500a0c09cc0283026b00a0c1b24028306b5036c404ee0c5a013b814d804ee111a013b8157804ee0c3a013b8245804ee091a013b832d804ee05ba013b8328804ee0fda013b844d804ee0d2e013b8280804ee0ca6013b80bb804ee0e8e013b8149804ee02da013b8239804ee065a013b848d81d0a026f048d009bc0abc026f0663009bc04dc0d950139805b804e6004a0139814d804e60a22013982dc804e6111a01398263804e6098a0139803c804e60d0e01398051804e6056a0139824d804e6093201398246804e6091e01398020804e60e26013983c8804e60272013b84ca804ee0526013b8007804ee0022013b8337804ee0e66013b8338804ee057a013b835e804ee0a7e013b833a804ee0cee013b8344804ee0fce013b80d380702027302cd009cc1444027305b9009cc0b440273048d009cc0abc027307a7009cc1cc4027302bd009cc14fc02730137009cc0874027305e9009cc1f9c027307e10196404de043201378191804de022603508099c0a6c026702c70099c0abc026706fd0099c1c14026700310099c21140267086f0099c21a4026700370099c169411a1010782e38041e0212010780878041e0fde02e0807cc01e401f300a3007cc0abc01f3011f007cc00fc01f30033007cc1bfc01f30785007cc036401f300f90083c0a6c020f00250083c02dc020f00090083c00c4020f0845001b403e60b8e00f98084803e60fba00f98112803e60fde00f982f4803e6067e00f9813580d420017088d0005c1444001704c70005c01e40017048d0005c1954001702af0005c1874001702b50005c23cc001700a30005c1264001707590005c041c001705c10005c02d4001700f50005c002c01f300f90099c0b0c026701350099c0d3c026706dd0099c0b94026703430099c24dc026707ed0099c16fc026700250099c206c026706230099c20fc0267012b0099c00c40267086f0099c200c026708710099c0cec026703570099c04cc026f02cd009bc09bc026f0719009bc04fc026f04b30364404ce107e01338274804ce09c601338273804ce03aa013380e8804ce0f56013380d980732025700250095c0a6c025703430095c13a4025704e70095c0ad4025700410095c1c4c025707910095c0b34025703310095c1fdc03a900f98051803e600f200f9805a803e601ea00f98288803e6091a00f9824c803e60eb200f98446803e6098e00f98157803e60c3a00f9837e803e60e1600f98382803e600b200f981a7803e605ca00f981a1803e6126e00f983f6803e60b7e00f9814d803e6004a00f9840d803e60c4600f983c8803e6006e00f98198803e6052600f982cf81e7a00b30511002cc123400b30499002cc1d6400b3088d002cc0abc00b3061d002cc028c00b302b5002cc1d7400b3012b002cc25f400b30089002cc21d400b306d9002cc00c400b306af002cc009400b30663002cc02bc0b8d000b80518002e00f2000b82e08002e016a000b807a8002e111a000b82888002e098e000b82468002e0caa000b824c8002e055e000b814a8002e01f6000b83108002e0266000b81618002e026a000b836e8002e0686000b81938002e01f2000b841f8002e00b2000b80db8002e0542000b80d48002e0346000b83648002e0662000b82598002e0f72000b8005822c2026b088d009ac16f40ebd01338051804ce00f20133805a804ce01ea01338274804ce09ce01338157804ce0c3a01338246804ce0e160133837f804ce127601338095804ce068601338193804ce06620133841f804ce0fee013380d1807620257088d0095c1444025704990095c16f40257075d0095c18c4025708c70095c08d40257053f0095c24440257032b0095c21c40257011d00954041e111a010782888041e055e0107830e8041e056a010784798041e0146010782dc8041e020e01338099804d605860135812a804d6069e01358172804d6043a013584af804d6126e013583f6804d611360135844e804d6016e01358280804d612fa013580bb804d60526013584ca804d60686013583f0804d604d605e88099c1444026702b50099c23cc026705b90099c01e4026702af0099c1874026700a30099c1c14026707a10099c04840267034f0099c0b94026703430099c0874026709370099c1f84026700250099c02dc026705e90099c0b340e35) (ReplayFast.packedGroup 3 0x13b814d804ee0146013b803c804ee016a013b807a804ee056a013b8479804ee0916013b8246804ee091e013b832d804ee0d1a013b8328804ee0d02013b834b804ee0cea013b8329804ee0d7a013b83a3804ee0ce2013b8239804ee0e86013b8085804ee006e013b8020804ee012a013b80a5804ee011e013b8257804ba0217000f0085c00440cdd003f8246800fe055e003f810c800fe0cc6003f819f800fe0646003f81a8800fe0d96003f841f800fe04de027a800bc1444002f04e5000bc139c002f05c7000bc04e4002f07ef000bc087c002f0937000bc22a405b9000982e080026052a000983da80026021600098012800260012001784578005e007e00168085c1ed4021702950085c01e40217))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x831007ec039c01fb00b5007ec0b1c01fb067d007ec1afc01fb0673007ec126c01fb0499007ec123401fb048f007ec010401fb0149007ec03f40283003700a0c04f40283029300a0c003c0283001100a0c042c028306e100a0c1ccc0283067100a0c1fb4028304a900a0c1af40283017700a0c03cc0283016100a0c1f140cfd013b840d804ee004a) (ReplayFast.packedGroup 0 0x1fb081b007ec0a6c01fb))))
def a16 : List (Nat × Nat) := [(4,0x37699282000fe072035019e09c04981c40c005b028013c09a022010007402200c), (5,0xdda10007203581a80cf04e024c0e006002d814009e04d011008003a00c), (11,0xe846ed080039019e09303501900c004f01d00b003c010), (31,0x74237684001d80e407003681a809c04981f00d406002e013407402c), (44,0x37685f023810007883901a80cf051027012607f03801b00c005b026808003a00c), (124,0x1bb4c4410007f83901ac0d4067827012606002d814009e04d011008003a00c), (126,0xbf411d07f03841a00c9058028811408603f81c40d405b028013c09a022010007c034010), (131,0x1fe0cf049818003c010), (133,0x15f8114086027807c01e004), (149,0x23a0f005e024c0e005e02e016c09e04a01d008003e01d), (153,0x13807103601780b8050027813409402000f807403400c), (154,0x8003c41d80e406a033c126070), (155,0x1fc09c03f81c40dc06c02f016c0a004d025008003a00c), (156,0x1d08dda0e4070027c12606a032018007402c), (157,0xe8464a07f03901ac0d405d027011408603f81b80d405b028013c09a022010007c03a00c)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f84be8007e0fd6001f81a08007e109a001f800f800fe132a003f8149800fe08f6003f80bc800fe0cde003f8311800fe0102003f841e800fe0e26003f816681662003f0341000fc01ac003f088d000fc151c003f0543000fc0abc003f049f000fc1284003f0705000fc0194003f00db000fc0a84003f0325000fc20f40371000383da8000e0b06000383c98000e0006066e800dc0074003700a3000dc02740037001b000fc0094003f00ad000fc00c4003f00c303b94007609d2001d8271800760a8e001d82a2800760556001d84018007603960338800dc174c003704e9000dc1394003704e3000dc139c00370547000dc1514003705c7000dc04240037010f000dc223c003707dd000dc089400370833000dc20e4003702e3000dc073c00370191000dc1b9c003707b5000dc0ce400370293000dc200c0037001b000ec160c003b003300164002611d60009800a80026056a00098479800260d42000980518002609320009824680026055e0009830e80026003a0009803c80026003e00098288800260daa00098004800fe053a003f8424800fe10b6003f842e800fe0f6e003f83fe800fe10c2003f842f800fe001e003f82e0800fe016a003f802c800fe0562003f804c800fe0e7a003f801f802560106009580338192a00b3048d002cc1a8400b308eb002cc0abc00b3061d002cc126400b30511002cc1b5400b3000f002cc170400b300b5002cc172c00b305c7002cc223400b304e5002cc138c00b304c7002cc01e400b302b5002cc23cc00b300a3002cc0164012b02c7004ac039c012b08d1004ac25ec012b00db004ac0364012b0083004ac019c012b0139004ac192c012b05db004ac1744012b0205004ac0b5c012b099f004ac222c012b04fd004ac13e4012b053f004ac0934012b0175004ac0614012b0623004ac0c6c012b01a902cd4020e056a008380158020e024e0083838c804fa00b3048d002cc1a8400b308eb002cc0abc00b3061d002cc126400b30511002cc1b5400b3000f002cc0ad400b308f3002cc01640107064b0041c0b5c010704f7001f401660b820059805a801660b8e0059803c8016601460059815a80166055e005980338016611220059801580166024e0059838c801660e360059809f8016605860059807780166026a03308007c171c001f01070007c004c001f064b0007c27240cc50009800f800260a22000982748002609ce0009800a80026003a0009803c800260d4200098246800260caa0009847580026055e0009830e80026056a000984798002601460009824c800260012000f81588003e092a000f804c8003e0ece000f804d8003e012e000f801f8003e0c96000f80418003e001e005982e08016601ea00598033801660536005980128016610360059801b80166008200598098801660e22005980188016600b20095816680256024a009581558025610ea0095836e802560686009580e8802560d92009580d480c9a00cf05110033c139400cf04e70033c171c00cf005d0033c24dc00cf07ef0033c087c00cf08a9016e40176067e005d808b80b82007f0511001fc23ac007f02af001fc1874007f02d7001fc0214007f099f001fc13ec007f000b029f4003e0ece000f82888003e09d2000f82738003e056a000f84798003e0106000f80838003e0b72000f814d8003e004a000f84ca8003e001e003f810e800fe002e003f8090800fe0062003f81a1800fe0556003f8438800fe0fc2003f80ea800fe04d60356800bc0a6c002f02b5000bc0104002f0713000bc00dc002f02cd000bc0ab40bd1000f82888003e056a000f84798003e0b72000f84468003e09d2000f82738003e069e000f819f8003e0c62000f80628003e046a000f843a8003e0a7e000f83c58003e133a032e8004c0054001304990004c007c001305110004c1b54001304e90004c139c0013001d0004c01e4001308eb0004c0abc0013061d0004c0ad4001308f30004c1a84001300a30004c126c0013048b0004c12240013048d0004c123c001300670004c0024001f064b0007c1764001f02d70007c0b54001f056f0007c0214001f099f0007c2724001f07630007c13ec001f04f70007c14fc001f04730007c198c001f06a90007c194c001f06970007c1944001f068b0007c1a04001f000b0007c003c002f05c1000bc02d4002f00e7000bc03d4002f0137000bc196c002f00db000bc0364002f0657000bc1744002f083f000bc06a4002f026f00e84003e0d16000f83408003e0052000f82748003e09ce000f803c8003e0146000f80088003e01b6000f806c8003e0cae000f82e88003e107a000f81348003e0026000f82e38003e016e000f80078005e132a0017832d8005e0fc201d48009c088412bd0011805180046055e00118382800460f4200118018800460cb600118155800460fc200118139807520017088d0005c144400170985036e4002600ce0009800a8002609320009800f800260a220009836a80026111a0009827480026098e000982628002609ce0009800e8002600f20009847580026055e0009830e8002609160009832f8002608e20009834d8002608de00098349800260d0e0009815a8002611e6000983508002601460009824d80026091a0009800580026058e0009807c800260b820009805a8002601ce000984188002601ea0009809b800260586000980698002601b60009806c8002600120011800b800460536001180128004610360011801f800460c5a0011809d8004601fa00118018800460556001184348004600220013801b8004e00ba0013804a8004e01fe001383888004e011e001380798004e059a001382558004e03a2001380ea8004e0e86001381508004e0fee001382398004e0c260013835481722002306870008c19f4002306bf0008c19cc0023048d0008c123c002302af0008c004c0023000f0008c00440283010b00a0c1b840283073300a0c19c4028307ed00a0c16fc028302bd00a0c1af40283062300a0c14fc0283067500a0c06a40283068900a0c1fdc03b1) (ReplayFast.packedGroup 3 0x3f8250800fe0b32003f84ca800fe107a003f8149800fe0c460178801ec2134007b02a1001ec007c007b003d001fc11f4007f066f001fc0124007f0685001fc1f9c007f024b001fc05b40381001f823d8007e0902066e800bc028c002f001d000bc004c002f05c7000bc0094002f0031000bc024c002f05d3000bc0874002f04c7000bc1314002f048f000bc007c002f02d5000bc1924002f0079000bc02dc002f010b000bc023c002f02c5000b4007e0146001f800e8007e0026001f82e38007e004a001f80188007e0066001f82e98007e043a001f84468007e129a001f82638007e098a001f82a28007e0a86001f815a8007e091e001f81578007e0006001f81718007e03fe001f83f68007e113a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1783388005e0a8a001782a18005e01460017815a8005e091e001781578005e0036001781a68005e00260017810e8005e0b8e001780128005e0062001780208005e00d60017800b800f60562003d804c800f60142003d8324800f605c6003d816a800f60fda003d844e800f612fa003d83f5800f60682003d8426800f6007a003f8032800fe059a) (ReplayFast.packedGroup 0 0x17800e8005e111a001782e98005e129a001782638005e098a))))
def a17 : List (Nat × Nat) := [(1,0x2bf0440114086038814008e02000f8044018004), (4,0x1000720358138056026808803a00c), (5,0x3a084001d60e8068024c0e4070), (7,0x1d08dda0ff0720324126064030013c03c010), (8,0x19201fe0eb059027013406c02d814009a04a010007403400c), (9,0x7f838413e093), (11,0x6202d304001fe0e506a027012605b026808003a00c), (14,0x72824c07a01d), (15,0x15f811408602380ac01e004), (46,0x38019e09303000e803c010), (51,0x80033c12606002780e803c010), (65,0x3f810007f03701780b805b02500f807601d)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x738496801ce12f2007382f4801ce0506007382d7801ce0aa2007382a7801ce0a3e007380fe801ce10ee007380c8801ce0bfa00738317801ce0ea6007380c6801ce09b600738419801ce106a0073806e801ce036e03ee8035c142400d702af0035c187400d700490035c192c00d705b90035c122c00d7048d0035c1d5c00d706750035c1a0400d7068b0035c194400d706970035c194c00d7069f0035c1d6400d7006b0039c209400e708270039c1d7c00e7090301cd401ae0a12006b8157801ae0c3a006b8024801ae0c96006b82dc801ae0446006b8168801ae03b6006b8324801ae0a16006b84bc801ae0bd2006b8141801ae0a6a006b82d7801ae0a9e006b828b801ae12fa006b80fe801ae0466006b83c7801ae115a006b849d80bca00b302af002cc187400b30049002cc192400b30079002cc192c00b300a3002cc0ad400b300590035c1f8400d700390035c132400d7053b0035c13bc00d704f10035c141400d7006b0039c0a6400e701d90039c210400e708330039c20ec00e7083f0039c240c00e703b30039c0f2400e703cd0039c037400e702430039c08fc0ebd006b8157801ae0c3a006b8024801ae0c96006b801c801ae0fc2006b8032801ae00d600738121801ce0792007383f78240a00d702af0035c187400d700490035c192c00d700390035c1f8400d702230035c076c00d706490035c142c00d705e90035c09ac00d7097d0035c040400d703c90035c0f3400d7062f0035c21c400d701fd0035c00c400d7016b0035c185c00d700330035c24ec05f9006582788019609de0065826480196009200658325801960a16006581b680196031e0065848180196106601d8802cc0abc00b3061d002cc012400b3064b002cc142400b302b5002cc126400b3048b002cc123400b3065b002cc194400b30697002cc194c00b3069f002cc1d6400b300590032c0dac00cb03bf0032c1fbc120500598284801660c3a00598024801660c960059801b801660446005980ed801660a160059802c801960fba00658496801960bd2006584bc801960a9e01fc802cc142400b3061d002cc012400b3064b002cc00dc00b30223002cc0e4400b3038f002cc25bc00b30903002cc040400b3053f002cc209c00b305af04be4012605ae004980ef80b52003702b5000dc028c003702af000dc0aec00370219000dc0b4400370509000dc16d400370223000dc192400370079000dc02a40037001b0024c00ac009307850024c1e84009301150024c005c009300c30024c0b0c009302cd0024c162c009307c30024c0104009305b90024c090c0093036f0024c0f44009307dd0024c096c050d004182f480106104a00418411801060fba004183af8010604f603a8800dc16d400370649000dc02a400370079000dc088c003702b5000dc028c003702af000dc0aec00370219000dc0b4400370499000dc1424003706d5000dc126c0037001b0020c0a64008300290020c128c008300410024c1f84009300390024c13bc009304f10024c0764009302ab0024c20cc0093083b0024c20fc00930049002cc22a400b30193002cc147c00b301f901414012606e6004981b4801260f7a06368020c088c008302d10020c142c008305090020c00dc008300410024c19c4009300250024c1f74009302830024c147c009301910024c17fc009302930024c05c40093092d0024c05ac009308350024c0f04009303b70024c0bec0093075f0024c0b0c11bd0041828480106006e004181118010605a20041828580106091e004182b1801060dc600418326801060b1200418020801260fba004984968012605060049828f80642008305630020c1424008300370020c16d4008306490020c088c008302af0020c1874008301db0020c142c0083048b0020c12340083048f0020c0e440083063b0020c18bc0083096f0020c11bc0083053f0020c1a6c008301ed0020c11c4008301fd0020c1a94008302930020c18cc008301670020c11cc0083037f0020c23d4008306c50020c1ee4008300ed0020c160c008300730020c0244011d003983f0800e6044600398284800e60b7205b6801bc16e4006f024301e0400960d2a00258343800960cfa002581b581b02003700a9000dc01e4003700a3000dc234c00370115000dc0b0c00370017000dc0b340037000d000dc16e400370243000dc0f4c003703c1000dc20ec04f50017815a8005e0e2a001783898005e0b1600178437800c2001b05e90006c208c001b07e10006c1f74001b027b01c940026002a0009815a8002611d60009824580026055e0009832f8002608e200098004800360a62000d82b8800360ad6000d847c800360a26000d83a3800360ca2000d82e98003608e6000d83458003608ea000d80068005e053a001784308005e10be00178084800fa001b001d0006c13a4001b04c70006c1314001b04e70006c19c4001b00a30006c0ad4001b048f0006c005c001b05c10006c006c001b029b0006c0094001b00b90006c206c001b00310006c0104001b00370006c00e4001b04790006c19bc001b00810006c0034009300f50024c1c4c009306850024c0d04009302cd0024c0474009307f70024c07540093083b01a94006e111a001b82e98006e129a001b80518006e091e001b81578006e007e001b804e8006e0b82001b80558006e003a001b82e98006e098e001b82628006e0a5e001b82968006e007a001b80618006e0192001b800d801260f0a00498018801260eaa0049816a80126068200498014801260c920049808b801260cde004980718012605c6004980038023a007f05c7001fc1704007f05d3001fc1394007f04e7001fc1514007f0543001fc14c4007f052f001fc0ad4007f034d001fc1fbc007f0879001fc087c007f05cf001fc180c007f022d001fc22a4007f0823001fc25f4007f0341001fc1664007f0127013a400f601560772800dc0074003705d3000dc131c003704c5000dc0304003700c3000dc1e1400370031000dc0d0400370029000dc045c0037066f000dc1e4c05c5) (ReplayFast.packedGroup 3 0x338238800ce08e606a4800dc0abc0037061d000dc01240037064b000dc088c00370649000dc01e40037050b000dc028c003702b5000dc12640037001b0019c0164006702a90019c00ac006707850019c1e84006700330035c0b0c00d7006b0039c132400e7018d0039c01cc010307dd0040c0204012302430048c07e4012303c90048c1fbc0325008183ee802060446008181688020605060081828f802060bfe0081841a802060fde008183af80f2200e700490039c192c00e702230039c0db400e7036f0039c082c00e702030039c1fcc00e7024303af401ae0586006b8157801ae0c3a006b8024801ae0c96006b8111801ae05a2006b80ed801ae0a16006b8284801ae0b72006b8035801ce0fba))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2af0019c1874006700490019c192c006702230019c0b44006706490019c01e4006704990019c1424006706d50019c142c006702b50019c16e4006700390019c0034006702cd0019c1c54006702990019c00cc00d707dd0035c24b400d702830035c147c032100338245800ce091a0033831d800ce072600338237800ce04d20033834d800ce0d96) (ReplayFast.packedGroup 0 0x67))))
def a18 : List (Nat × Nat) := [(4,0x800358138056026808803a00c), (6,0x2000ff07d03b81d80de06e01f007401e), (11,0x4e01e80c205e02e016c0a004a010007403400c), (13,0x4001fe0e406b835013807002d814009a022010007803a00c), (18,0xb4e0ba04f00e804401e), (25,0x16108003fc1d80e406e035c1a80a203e01a80bc05c02d813407401e), (27,0x7f83c81de0e406782e80e003a), (28,0x4001fe0e406b833c1760a2), (30,0xb001fc0e206102e016c0a0020), (31,0x2000fe072835019809c04981800b601e), (32,0x10007f83e81dc0ec07203781b80d406781f00e001e), (36,0x71c1ae0c9), (44,0x4001fe0e406b8350138070030016c09a03a010007803a00c), (50,0x4001c80da06b83501920be05d828c13c09c03000e803c01a)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5e103af401660756005981c18016601de013e8015c1264005706d70015c0ad4005700a30015c0abc005702bb0015c0864005700a90015c01e40057002b002cc0b0c00b30059002dc054c00b700c3002dc016c013302c5004cc1784013303ab004cc1b7c013303a9004cc0e0c01330819004cc1e1c0121005b80548016e00b6009983af802660946009981d58026607060099840c8026601de013e8047c0ad4011f00a30047c0abc011f02bb0047c0864011f00a90047c01e4011f04990047c0264011f07bd0047c1e8c011f01150047c0304011f01530047c0324011f07090047c128c011f02c30047c0354011f00dd0047c023c013b02c5004ec1784013b059f004ec0eac013b0383004ec1fec027d008f804d8023e0dba008f81d58023e06f2008f83ad8023e0d92008f80d48023e0b86008f80a28023e027e008f82578023e0ff6008f8047802760706009d81498027610ae01c0804dc18bc0137075f004dc01f401370865004dc218c013702ef004dc24ec06e90099824c802660d5a0099836b8026601520099803c802660146009980158026605860099802c802660182009980a9802660132009b81628026e0bc2009b82cf8026e0756009b836f8026e0752009b81c18026e1032009b83c380242013302c3004cc1ab4013302af004cc187401330499004cc025401330091004cc09bc0133053f004cc025c013306dd004cc0eac013306df004cc1b2401330819004cc12cc013300d7004cc1e1c01330379004cc278c0705009783178025e046a0258804ac0ea4012b062f004ac1d7c012b007d004ac2194012b0387004ac24ec05ed0091841d809ea00b70031002dc005c00b702ab002dc21d400b702cd002dc09ec00b703a9002dc0df400b7086303af40166055e0059830e801660b1600598036801660f86005981d5801660d76005982f0801660c5e0059811c80962005702af0015c1bfc005707090015c01b4005706670015c0eac0057075d0015c2194005708510015c0be40057093b01c44006e091e001b81578006e072a001b81c88006e004a001b80368006e0bc2001b83388006e0182001b83848006e0dc6001b81618006e0ebe001b81538006e10ca001b808180bc2001b02af0006c1874001b00490006c1924001b00790006c192c001b00a30006c0ad4001b02230006c003400370099000dc1d9c0037009b000dc025c00370059000dc00ac00370785000dc1c4c003702cd000dc048c0037001b002dc010400b7020b002dc240c00b7089b002dc1fbc05d900418168801060792004181b6801060fba078c800dc187400370049000dc192c00370223000dc0b4400370509000dc16e400370033000dc17a400370881000dc086400370827000dc1f740037025f000dc010400370639000dc0e6c0037023b029f40036055e000d830e800360092000d8325800360446000d83248003600f2000d8051800360036000d80068016e0122005b80158016e0f0a005b83d08016e0586005b806d8016e01b2005b802d8025601260095810580256120600958316802560fe600958419802560fde009582b080da2012704eb0049c13bc012704c90049c0ecc012703cd0049c20f4012705610049c06d40127086b03104016e0552005b81578016e0c3a005b80248016e0c96005b81118016e05a2005b83248016e0a16005b82848016e056a005b82dc8016e0066005b810c8016e00b6009383ee8024e125a009384bc8024e0bd2009381418024e0b5e009382a88024e0a3e009381f98024e0322009382fe8024e031a0093826d8024e10660093841a806da00b7005b0049c088c012700790049c0ad40127049b0049c12640127048d0049c123c012703770049c0e840127083d0049c044c0127027b0049c25e4012702cd0049c0ab4012707e70049c1fa4012707130049c0e040127038d0049c17ac012705930049c1fe40af10091800680246055e0091830e8024600920091832580246056a00918035802460102009183f08024600ca009180488024e0fde09028048c1f84012304f10048c13bc0123064b0048c088c012306490048c01e4012300a30048c0244012702c50049c092c012701f90049c0eec01270093004ac036c012b00d9004ac0ecc012b03cd004ac20fc012b026b00eb4024e0ff2009381638024e055e009383828024e0dfe009384688024e1276009384378024e05fa009380188024e106e0093814c8064a012307e10048c0b1c012302d10048c028c012302af0048c17a4012302830048c0b340123026b0048c096c012303cd0048c1ecc012308710048c03640123070b02b4401960102006582788019609de00658024801960c96006581b68019600ca009184818024605320091841980762010300490040c192c010303bf0040c0dac010307ef0481401ae055e006b830e801ae0092006b8325801ae0c92006b824c801ae0a12006b836a801ae0146006b815a801ae0916006b8246801ae0072006b832d801ae0ca2006b834b801ae0ca6006b834f801ae0066006b81c7801ae0cc6006b83ee801ae0d5e006b802681b62006705090019c1874006700490019c192c006705b90019c088c006709030019c0404006708270019c25f4006709790019c09a40bd1000d8157800360c3a000d8024800360c96000d81118003605a2000d83248003600f2000d8284800360146000d815a800360916000d8246800360576000d80548003611ba000d810c800360186000d8384800360f0a000d81618003601a6000d806d8003601b2000d80198003609de000d8278800361382000d8239800360d4a000d8238800360d36000d82378003600d6000d83ee8003600e6000d804080036001a009181438024603ae009180fc802460a3e00918419817f2010304f10040c13bc010302b50040c0b340103026b0040c1c54010303b50040c0a640103083f00ec401ce09d600738277801ce0992007381d8801ce078a0073841e801ce0ac2007380da801ce10d606208035c18ec00d703690035c0dcc00d7083f0035c09ac04f5) (ReplayFast.packedGroup 3 0x2182c58008600da0021805f8008610ce00218437800860f860021835b80086005a0021836c800860d5e00218239800860d4a00218238800860d36002182378008600560021846080086106a0021841b80086107200218010801660bc2005983ae801661262046c8010c0c54004303670010c00840b0d002b8218800ae0d1a002b821d800ae0d020974800dc02a400370079000dc028c0037049b000dc122c0037048d000dc0abc00370757000dc19d400370681000dc1a2c00370651000dc1a5c00370653000dc1a7c00370655000dc1ab40037001b0015c023c005702ad0015c2094005707f70015c00ac00b307bd002cc1e8c00b30115002cc054c00b30709002cc128c00b302c3002cc016400b7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x75f0015c025c005701fd0015c2094005708350015c14fc005701930015c07b40057029900c6400860a120021828580086055e0021830e80086009200218324800860c9600218006800860036002182c78008601520021815d8008600f2002180518008609320021824580086091a002182478008611a600218382800860dfe00218384800860532) (ReplayFast.packedGroup 0 0x57092d0015c18bc0057))))
def a19 : List (Nat × Nat) := [(6,0x10007f83901ae0d404e016c09a022010007803a00c), (13,0x2000fe07903901a80cf051027813809203801840b60500278134074022010007803a00c), (16,0x4001c80d706a028813807c03801b00c205b0280134074022010007803a00c), (21,0x4001e40f107703b01c80de06d035019e0c906302e814409f04e02480e001e), (25,0x2000ff07203841b40d706a033014409c), (32,0xff07d03801bc0cf05181c00c001e), (50,0x10007203681ae0d406482f814609e04e018007401e), (53,0x2000ff072035c1a80a204e01c40c005b02680e803c01d), (57,0xec06602e814609c03e00e805800c), (64,0x2000e406b83501920ba051818007401e), (72,0x4001fa0fa076037017607c), (73,0xec070033014609c03e018005800c), (74,0x8804001f80ee07603901a80cf04f01f00e004f026808003c00c), (75,0x2000f107703b01ce0e406a033c192070), (77,0x8804001e20ee07603901a80cf04f01c009e04d016008003c00c)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x99809f8026602fe0099840f8100200b700a9002dc01e400b700a3002dc199c00b70413002dc00b400b7093b002dc0a6400b70315002dc20dc032500298284800a60a1600298157800a60c3a00298024800a60c9200298325800a6001a0029800d800a60002002983fa800a6004200298161800a6125a002982c7800a6056a00298051800a605760029810c800a601520029803c800a6093200298246800a6000e0029800c800a60182002980a9800a60186002980148016e1032005b80188016e0532005b82518016e0322005b80c98016e02fe005b80be8016e106a005b841b8016e0c36005b802c8016e011e005b82008016e00b60099840f802660b86013e8047c06ac0381005b802c8016e0586005b82008016e0602005b840f8016e01f6005b809f8016e0966005b83978037a00b307fb002cc03bc027d0031840c800c605860031824c800c600620059800b80166005a0059815580166108a005984018016610ea0059816680166096a0059835a8016607ee0059820e8016601be0059836f801660e5e00598363801660b86005980d480166027a005980eb80166021a005980e48107a005304990014c1b6c005307f50014c0b0c0053092d0014c02a4005300790014c028c005306b70014c199c005306df0014c02440053002d0014c09bc005302990014c14fc005306c70014c064c005300d70014c20dc005303f90014c0c540053093b0014c278c08250019824c800660a120019836d800660fea00198024800660c960019828580066125a001982c7800660c92001980548006605760019803c800660146001982c58006600da0019805f800660f86001983338006608ca00198159800660122001981668006604de0019800b800660a7e0019814c80066046e0019812e800660326001983d78098a000f00490003c192c000f050b0003c24b4000f058f0003c076c000f05090003c18bc000f075f0003c025c000f01fd0003c20d4000f053f0003c17f4000f01ed0003c05f40c350001801080006058600018284800060a1600018157800060c3a00018024800060c920001832580006001a0001800d800060b1e000180ed80006056a000180008001e0bc2002a8000c0084000302c30000c0abc0003061d0000c01240003064b0000c142c000305090000c19240003000d0000c006c0003092d0000c0ad4000300a30000c0aec000302190000c02a4000300790000c126c000304990000c122c0003048d0000c123c000306dd0000c10bc000304310000c1abc0003006d0000c2064000304730000c0304000301530000c030c000306a50000c11c40003069b0000c11bc0003068d0000c1a04000306750000c1af4000306710000c1b8c0003002d0000c0a64000300290000c128c000305890000c0004000f02ad0003c20a4000f013f0003c03bc0805000182c7800060322000180c98000602f60001841b8000606c2000181828000600020007800380062005b00310016c005c005b02ab0016c0b3404f5) (ReplayFast.packedGroup 3 0x19832d800660ca20019834b800660ca60019834f800660caa0019800c800860bc2002182cf8008608620021802c8100a0033092d000cc0ad400330499000cc00ac003306dd000cc10c4003303e9000cc1b2400330059000cc100c00330857000cc20a4003301a700e040006055e0001830e80006009200018325800060a1600018284800060c920001800680006003600018496800060b1e0001815a8000601460001815d800060432000180548000600f20001824c80006091a0001801080006058600018000800660fea0019801480066058a001982f0800660b3e0019836d80066003200318060800c602a600318061800c600b60031840c800c600620099814c802660946009980c88026600b2))
def a20 : List (Nat × Nat) := [(0,0x2000e406b835014409c03e01c00c205b0280134074022010007803a00c), (3,0x8003c41dc0ec072035c1a80c905f028813e070), (12,0xbf04001fc0f207603901bc0d4067832418c0ba051027c13809204001e80e006a03201780b605402780e805801e), (22,0x11c08003f41d80dc04e01f00c205e02e016c0a004a010007403400c), (44,0xbf03f810007f03d017809e02f), (71,0x7702f81760b0057823811602e)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1292 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1292 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1292 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1292 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1292 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1292 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1292 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1292 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1292 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1292 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1292 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1292 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1292 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1292 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1292 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1292 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1292 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1292 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1292 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1292 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1292 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1292 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1292 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1292 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1292 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1292 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1292 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1292 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1292 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1292 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1292 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1292 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1292 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1292 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1292 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1292 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1292 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1292 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1292 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1292 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1292 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1292 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1292 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1292 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1292 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1292 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1292 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1292 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1292 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1292 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1292 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1292 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1292 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1292 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1292 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1292 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1292 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1292 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1292 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1292 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1292 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1292 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1292 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1292 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1292 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1292 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1292 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1292 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1292 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1292 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1292 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1292 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1292 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1292 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 41, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1292 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<4777) : outRef i%2≠0 → outRef i/2<1292 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<4777 → wantedMask (newAt (0+i.val))=get4 s21 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<4777 → wantedMask (newAt (64+i.val))=get4 s21 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<4777 → wantedMask (newAt (128+i.val))=get4 s21 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<4777 → wantedMask (newAt (192+i.val))=get4 s21 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<4777 → wantedMask (newAt (256+i.val))=get4 s21 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<4777 → wantedMask (newAt (320+i.val))=get4 s21 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<4777 → wantedMask (newAt (384+i.val))=get4 s21 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<4777 → wantedMask (newAt (448+i.val))=get4 s21 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<4777 → wantedMask (newAt (512+i.val))=get4 s21 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<4777 → wantedMask (newAt (576+i.val))=get4 s21 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<4777 → wantedMask (newAt (640+i.val))=get4 s21 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<4777 → wantedMask (newAt (704+i.val))=get4 s21 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<4777 → wantedMask (newAt (768+i.val))=get4 s21 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<4777 → wantedMask (newAt (832+i.val))=get4 s21 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<4777 → wantedMask (newAt (896+i.val))=get4 s21 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<4777 → wantedMask (newAt (960+i.val))=get4 s21 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<4777 → wantedMask (newAt (1024+i.val))=get4 s21 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<4777 → wantedMask (newAt (1088+i.val))=get4 s21 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<4777 → wantedMask (newAt (1152+i.val))=get4 s21 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<4777 → wantedMask (newAt (1216+i.val))=get4 s21 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 12, newAt (1280+i.val)<4777 → wantedMask (newAt (1280+i.val))=get4 s21 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1292) : newAt i<4777 → wantedMask (newAt i)=get4 s21 i := by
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
    · by_cases he15_18 : i<1152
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
      · by_cases he18_19 : i<1216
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
