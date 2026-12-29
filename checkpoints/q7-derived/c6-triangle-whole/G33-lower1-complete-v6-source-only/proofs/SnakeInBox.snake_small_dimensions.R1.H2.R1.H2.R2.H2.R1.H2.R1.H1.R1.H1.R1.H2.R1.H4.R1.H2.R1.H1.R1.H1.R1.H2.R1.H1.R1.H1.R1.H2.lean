import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x25b4842237d13e44a90fa1eb827709f027944a510b43e50dd08a822b08b022d216c85c216485844290f843701b806e41ba1ee87be1ee47b7156062c15586fa155c62a43dd0db11e827009bd0da089422608a057915d857415cc1b206cc1b406d4491123048b122827305a816b05b0274 else 0xa042820a0d0b142c1151450912e43f90e21c2471d263c719295471a1c6ca532b6471c2634ac81bf897329046fc25bc6fd25c4a40239462e18bc8e218c08e3279514143f484f15a856915f855d211c55a211455c21189e344b10e0120047f44fd0fb437c4611188464265c8432384841) else (if page < 3 then 0x2ae0aba2af0abd441ca4d2930a5633b8a5a2914a472910a4830dd1632ff51dd461914a44cd106439cbf02620985261097c33d50b622288ec23a8cf3214084d212c7b042d5184451d132445910343987161c507121c7c63718d4c4c440856b158c5621584c2f439448142cd0b20ce0285 else 0x373cea13738e9f3a78dcc1198e930e183870e2c38a379023008c823308d0e3638cce323810e0338081f106fc1c037acde8379cdbb36e8db92ba0ae92ba8aed2bacaee2bc51f747d91f447b91eb47811d2472918945f917545b115d4535136447110943a8ad02b4cad22b44ac42b28c63)) else (if page < 6 then (if page < 5 then 0x39d0f2f3d2c9602584966258c96223648d73914dff214ce253890f43388ce223884f3c3880f3b37e07b33c90dd83754f191e7c7a039c4e6d39b8e6f1bb46ee1bd06f118806211898624188ce3c15b457015b856f3874ed1386ce1a3864e183b28ec91548550153cdec3a9c4843aa0dd0 else 0x38a0e272cd0b2a2ca4b302ca0b2f2cb8ddd3ee4b2d2cb0b2b3ebcaf82bf4af42c00af52be8af62becb032bdcafc2bfcb012b58ef33d80eef3df4ef13d78f8f3bc8f5f3df0ee43d50f8d2ab0ab12abcaae2ab4ebe3decebd3dd0a3628f4a3a27609e027709db2654f7139d4e7239ccf5d) else (if page < 7 then 0x3d8cffb3fe4f563d68f5933c104a3298ca932a0ca731a8ef63fc4ef93bd0ff33bd4ff53fc0ef83fc8c583bacee73f98eea3b98ee94094c4930f0c3d3b14ec13b10ec3404cfc830b0e7c39ece7e39f4fee39dcfc239e8fde3938bc42fb0fba2fa4be83ed4beb2fa8be43edcbe738ace2a else (if page < 8 then 0x2b34abe2970a4927a899c264897f23b486421387c61c8070818e0585159049e0a1cfa43e94fa63eacfa73eb0fad366cd9a3664d98365cd8c362cd8a3624d783e48f943e58f9540a502c4174d7335c8d7135c0d5a3560f8140610173e1101a3de8d3234c4d083d90f613fe0f623da0ffa else 0x160057017405501500530148051014004f016804e013414f051c14204d815f04600dd02dc0ab00e003700d803d00d403400f003300ec03100c002f00b802d00b002b00e802a00a402800e4bc83f40fae2c20fa32b88da13678d9035f8d763578d563434d0433bccb13190c472ff0adf)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x37c0da031c0c603140d303100c303480c203040bf02f40bb02d40ba02e40b302c80b102c00af02b80ad02940a4028c0a2055c13904ac11903ec0e903380b802b0095025009302480910264090025c08b0224088021c0840208081025807401ec07101c006f01b806c01ac06a01e0069 else 0x4b612d721592d44b4d2d248b122b4b3d22a1e8922148812ca1c612c84b1d2114b152c4122120e48412c211a52c048112bf08d51ff0708155053415a055014c051413c04a012504b8153052c13b0454114044c11d0448111047010e04680f503d00fe03c40ef039c0ec03900e303880e0) else (if page < 12 then 0x4c9cce94c8d3224c852904a3d31c31b13194c613174c513134c4930e4c3530c49ed27a4c1d2794c18bf649bd26e4c0926d2d2d26649952642c1d2f74bd92f549812f2497d2f14978ad7496d25a4bb52594bb12584bacac749492514ba12e729492e34b892414b792404b7498a48dd2d9 else (if page < 13 then 0x4da536849253654d9136348f13604d7d35e25b12394d6d35a4d648de48c93564d5535420f92274d492264d452251c8934f487534e4d3534c1be121b48693494d2134718a52144d113434d08555482d20a4cf83a8481d33b0e391fe05dcda04cdd3364cd12a74cc4d0a4cb532c4ca129b else 0x4aad3a44e8cd364a7d3a04e7ccf14a692994e70cd74a5d3994a5939832c92944e592934e5539432bd2874e492864e4539031292814e392804e3538c30b527e49f538a49f13892ff92764e1d2754e193852f1d27349c92712dc126a49a52682cd53744dcd372495536f4db936d2ac936a))) else (if page < 16 then (if page < 15 then 0x3c20e883a18e853a10e263828e083814dc136fcdbc387ce153750dcb370899b350886233d8cf21f08b262c94b2433e8721337c582313449d1268b2330c0b203154c390e9cc5230d8c3107b417504c012004241080280046007001a057409f011401b005cd9d4ea8d8f4ea4d754abcd38 else 0x3efcf2a3ef904b3c5d04040f903c3c14f0d4170f0c413d04c3c2d03f40f503b3b68edc40a0edb3ac8fbd3ad10163ef0eb33eece9b403500a4020e833a38e8b40ace8a40650153a2500c4025007392ce4a3924fe23f80e482d24dfd37f0dfb37e8b0536a100b3fa0fe33f30fc73f04f0a) else (if page < 17 then 0x5a00182c8903a0065044059895c34d4d8d34acd2a3e14d2e1c3834534b0ace11ece142b9c83a3545046261d04123508d347e498e33848e620fc9e240e4af941212bd4af12b84ac12a04af92a84a44da24044f0f3b1d1fb4de53784ddcf73419d0663d1cf4a3f74f49416d0593ca4fc0 else (if page < 18 then 0x2600850350c66042c12304dc061000005c020c05f04100ee02f80d103ac160257811e2ad00a1368c162019807a012c16903f40f6059c1220370152030010f05646f201f495b0328ef7059410a04e8965256412d259c151052807e046c0d7036008d1c4c08e04400f01bc07150a18da9 else 0x4eac021008801f035401e00940200098023009c01d045c11f01a004c04a80673698da7012009e0408049012809d04d467404e0086011cefd02000f903dcca53d70f6c369408c018010601dc09c0358af23fd00cf02f011601901640414e16032413e3288492)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x379939901f86e703580714e64f07366d3992558ffb4e6409c4e649590df409900f40df257d39900ed3994e653993bd539937e0ef6389939901f53990df93994e653994e653994e653994e653994e6401d4e649523680f00012404b3ab801e00a4000007c02a2bf00213db80240088001 else 0x4e653994e6401c4e6405d4e6539901793994e6539903553994e653994e653994e653994e653994e653994e653994e6539902053994e653994e653994e653994e653994e6539902593994e653994e653994e653994e653994e653994e653990578d9c4e653990e1809802f53994e65399) else (if page < 3 then 0x4e653994e6539902a139904053994e653994e653994e653994e640d418693994e653994e653994e653994e653994e653994e65399057d3994e640be4e653994e642a102553994e653994e653994e653994e653994e653994e640943e5c0973ce13994e653994e653994e64d970401399 else 0x4e653994e653994e653994e653994e640ad4e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e65399)) else (if page < 6 then (if page < 5 then 0x4e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e65399 else 0x4e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e6409f4e653994e653994e653994e653994e653994e653994e653994e653994e653994e65399) else (if page < 7 then 0x4e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e640fd4e65399035d3994e653994e653994e65399 else (if page < 8 then 0x4e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e65399 else 0x4e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e65399)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x4e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e65399 else 0x4e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e65399) else (if page < 12 then 0x4e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e65399 else (if page < 13 then 0x4e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e65399 else 0x4e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e65399))) else (if page < 16 then (if page < 15 then 0x4e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e65399 else 0x4e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e65399) else (if page < 17 then 0x4e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e65399 else (if page < 18 then 0x4e653994e65399026d3994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e65399 else 0x13994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e653994e65399)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0xe204101880be080c405e0298203101780b65e12d9784a65e11d9702b80dc03e01800bc054026bc056027007ef01880bc01f880bc05600f9684a65a11f9684765a1199602b007803001680a804800c9602b00d803001680a804800c9602b00d803c01680a804800c9602b00d803c01800b404800cda03d01680af580ec05e02bd602f01680afb01780b40572908fca423b2908cca015003801800a404c0240044a015006801800a404c0240044a015006801c00c00520240046901c80a404f9c06e02f013e701b80a404fb80bc052027c204101080670810404201d8202100e80670810404201f8202100f80660808403e01d8f84763e1198f02780bc03e010007c034016fc03e017007fc036017007c742331c04e00f004001d00d00500191c04e017004001d00d00500191c04e017007802000e80500196c07601f00ddb01d80740376c03e01d00df601f00e806e3009801c008003201600a00223009802c008003201600a00223009802c00e003201600a00223009802c00e004001900a0022b80dc03e017ae03700c805eb807c032017dc03e01900bfe02f00f803e1c08e017007802000f005001a1c08e027007802000f005001a1c08e02700b802000f005001a780bc03e00f,0xe400e120de40db60da00d8a0d740d100ce30cb50c880c720c5c0c460c300bcc0b680b040aa00a720a440a1609e909d309bd09a7094308df087b084d081f07f107c407960768073a070c06de06b0069a0684062005f305c705b1054d04e904850457042903fb03ce036a030602a2023e021001e201b40187015a00f60092002e0000) else (0x67813c08e00fcf027812c01f9e051027803e9610fa3843e8212fa084b682129a0847682119a0020008203e01e00e0060020c104081040438208102080c704082031010e08204082039c102080e40438204101e80870408203d01ce0820408203fc102080fc0438204101f80c70408203f01eff02080fc03ffc08203f017ff02080fc06f0407e03700fc101f80dc05f0407e03b00fc101f80ec05f0407e03b01bfd02080f405b0407a02d00ec101e80d403b0407a035016c101e80ec03b0407a03b016c101e80ec06b3b096cec23b3a05d01e807c03c01d80c80553a05d01e807c03c01d80c80353a05d01e807c03c01d80a8035ec07603300df902080e4033e4082039014c101c80a403304072035014c101c80dc03304072037014c101c80dc06b37094cdc2333605b01d807c03801b80c802d3605b01d807c03801b809802d35096cd423b3508ccd016803c01c00d406402400a4d016807401c00d406402400a4d016807401e00e006a02400a7603701a80cf88104062029e204101880b6080c405a029,0xc230bf40bc50b960b800b6a0b540b3e0b280b120afc0a980a690a3a0a0b09dc09ad097e094f092008f108c2089308650837080907db07ad077f0751072306f506c70699066b063d060f05e105cb05b5055104ed0489045b042d03ff03d103a3037503470319030302ed02890225020f01f901e3017f011b00b7008a005c002e0000)) else (if page < 3 then (0x3d81ac0b603bfe07b02d80eff81ec0d603bfe07d03d80eef211dbc03e010007903b01d00b0038bc03e010007903b01a00b0038f206902c80e6040f2075034f903b81a4073fc0ee05701bff03b819c06fe40ee05701bff03c81dc06ffc0f207702bdd42677407a01f00f007503901900a9710b0dc428371096dc42537108edc42337007802000e206e03601a00a17007802000e206e03601a00617007802000e206e03601400617007802000e206e0340140061c40de06b017ff03881bc0d76d087db01d807c03681a80c804c0167d03881b405bc40da06b016fd03881b40d76a07501e80dc06c0358128055e40e2069014f1034819c0536607301d80dc068033811804d63087d8428361096d842536108fd8423b6108cd801c008003081780b80580105801c008003081780b80500105801c008003081780b00500106102e8164043f40c205d00ee102e816c03bf40c205d02dd6c23b5a06d01e80bc05c02d8128035e40c205900cf902c815c033840b205700cf903081640af5708cd581ac07602f01600ae04600b54c21f51087d401a006002881380980480086781bc09e00f,0xd020cd40ca60c780c4a0c340bd00b6c0b3e0b0f0ae10ab30a850a570a2909fb09e50981096b0955093f0929091308fd0899083507d1076d073f071106fb06970669063b060d05a9057b054d04e904d304bd04a70491047b0465044f03eb0387032302f502c70299026b025501f101c3019501670139012300bf00a90093002f0000) else (0x2dc13e097043eb82dc132097d704c825c10fae09f04c825edc13e09904bcf826412e087d404e026012a0920420052d413a09904ad8028012208e0460220021a00a004882381180880086802c01400910470230021a00b0050024411c08800868824411a089ac04e024011a08a042003330158090046822810800ccc056027011a08a04200333015809c048023410800ccd056824411b9a09d0488236b413a091046e6824411a08bad04882341173a091046822f2815409a047023011600ac805402401120860420023201500980448218108008c90548244113920990488226a4132091044e48244112087a9048822410f32091044821e040e2061020c081e40c20418103e81840830207d0388106040fe061020c081fc0e20418103f81f40837f0bedfc2f37f0b8dfc2d77f0b3dfc2c37f0addfc2af7f0a0dfc2777f09bdfc26b7f097dfc25b7f094dfc23f7f08edfc2337e04001fc0f4076037017807d7e07f02000fe07a037017807d7e07f02000fe076037017807d7e07f01fc0f4076037017807d7c07e02000fa07a03a0170079f40da05d01ec081f40ea05d,0xcda0cab0c7c0c4d0c1e0bef0bc00b6a0b3b0ae50a8f0a3909e309b4095e090808b2085c082d07fe07cf07a00771074206ec06960640061105e205b305840555052604f704c80499046a043b040c03dd03c703b1039b0385036f03590343032d0317030102eb02d502bf02a90293027d0267025101ed0189012500c1005d002f0000))) else (if page < 6 then (if page < 5 then (0x6082c415e091c105882bc153820b105782b6f81600af055029811c02eee05802bc1540a604700bbb817c0b005782a811c02eee05f02c015e0a604700bbb817c0af055029811c02eec05e02c015a0aa04600b3b01780b0056829011802ced05682ac11bd40ba05702b01560a20457502e81580ab0510228055d60bb055822fac15e0ab045f582ec15e0abbb05782ac117d60ad055822eec15a0ab045f582bc15a0abaf05682ac117760af05682afa41520a7044f302d81500a7051021804dce0b7057829edc15e0a7043d782a414e087b705782a414fc80ac05402941440840127202d01500a50510210049c20c1050824704142099048e0828413a091c1050827c1237c0a004f826812c08e00f6f028013e09a04b023803dbc0be050027c13408e00f6f02f814009f04b023803d780a004e826812808c00e6e028013a09a04a0230039b80bc050027413409400e6e02f014009d04d0230039b80bc050027412808c00e6e827413608dda04f0270136092045006b6817409e04e026c12401ada05d0270136092045006b6817409e04d824811401adb05d826c117b60bb04f826f6c13e09b045dd827c13608bdb04e826c1177609d04d822f6c13e09d04ddd827c13a09bd805c028013209604a0063601700a004c8258110018d805c028013209404400626412e095044df82dc13e097d605b026012e092043005b5c16e09f04beb827c12e087,0x102b0ffc0fcd0f9e0f480ef20e9c0e460df00d9a0d440d150cbf0c690c3a0c0b0bdc0bad0b7e0b4f0b200af10ac20a930a3d0a0e09df09b00981092b08d508a608770848081907c3076d071706c1066b061505bf0569051304e4048e043803e2038c035d032e02ff02d002a102720243021401be0168011200e300b4005e002f0000) else (0x1b60cd065822f3c19a0cb045f403601a00c90630220091ce0c7043811f5c18e087023f3835c18e047cf063821c08fce0cf063811f5c19e0c7023eb833c18e087e706b833c18fce0c9063811f5c1920c7023e7832418e047d7067832418f0106082840830106082c4083820b10508106020c105c8107041720a1020e082e4162041c105e8284083820bd0588106020c105f81070417e0a1020e082fc162041c105f82e4083820bf05e8107f817e0ba05b02b813c03eff06082fc13ffe0c105f82bf0417e0af04fff830417e0b7c105f82dc13f820bf05b82bffc1820bf05de082fc17609fc105f82ec15f820bf05d82dff41820bd04efe830417a0adfd06082f41777c0bc05d82c815409a01d7d02f81780bb05902a8075f40be05e02ec16409a01d7d02f81780bb0550268075f40bc05d82c815409a01d7c8304172099f906082e416f820b905b8267041720b705adf02e016e0b2053025806dec0be05c02dc1640a601b7b02f81700b7059025806d780b805a82c814809401a7a02f01700b50590290069e80bc05c02d416409401a7a02f01700b50520250069e40ba05b02cc1440920195d82dc16a0b3f106082c4123820b10548247041620ad048f883041620af,0xe0d0dde0daf0d590d2a0cfb0ccc0c9d0c6e0c3f0c100be10bb20b830b540b250af50ac50a960a660a370a0809d909aa097a094b091c08ed08be08680839080a07db07ac077d074e071f06f006c1069206630634060505af0559050304ad0457042803f903ca039b034502ef0299024301ed0197014100eb00bc008d005e002f0000)) else (if page < 7 then (0x3c41de0cf057ff83c41de0cff107783ac19fda0eb06682b7f41da0eb056f883b41d60adfa07703b01d60ca05501abe41e20e9073f083781b80d806802800c10007083781b80d00500182000e106f03601a00a00304001c20dc06c0340140060fe070037c1b40d604f017bfc1be0cf04fff837c1ae0cfff06f836c13fbe0db067827ffc1be0db067f0837c19e09fff070837c19fc20df06b833f841be0db04ff0837c1b60cffc06e83681a80cc04e0173f41c20dd04ef0837419a09dfd070837419bfa0dd06d8277741b60cd04ef083741b609dfd07083741b7f40de06e036c19409a02d7003641ac0d406402600b1f00d906b035019009802c7c83841b2099e106c8324133f20d906b8267841b20d704cfc83841b20d7e106c835c193ec0de06c035c18c09602b78834419a091e10688334123e20d10678247841a20cf048f883841a20cfd10678324123c20d106783274419e0cd048f0834419e0cdee06f034019e0ca063023bb81bc0d0067832811c04eef06f833c09fde0df067831fbc19e0cb027ef833c19604fdf067832c18fde0d1067813f7c1a20cf027e8833c18e04fdf068833c18fa20cf065813fac19e0cb045ed833c19608b,0xdbe0d8f0d600d310d020cd30ca40c4e0c1f0bc90b720b1b0ac40a6e0a3f0a1009e109b209830954092508f608c708980842081307e407b507860757072806f906a3064d05f705c80599056a053b050c04dd04870458042903fa03cb039c036d033e030f02e0028a0234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 8 then (0x17a03dbb01ddc80e6dc06f6a035b3019d880c6bc05f5a02dab015d480a69c04f420219f00fce80766c037320199700bc7803e020f10708306020f90708306020fd0708306020fd07c8306020ff0708306020ff07c8306020ff07e8306000ff07d03d81dc0de03f4001fe0fa07b03b817c07e8003fc1f40f606f02f80fd0007f83e81dc0de05f01fa000ff07b03b81bc0be03f4001fa0fa07a03b017807c8003f41f40f406e02f00f90007e83e81d80dc05e01f2000fd07a03b01b80bc03e7f03ec1e40ea06d02e80f5f60eb06d82effc1f60db05dff83ec1d60bbfd07d83ac177fa0fb075836ffc1fa0fb06dff83f41f60eb8003e41ec0f407402e00f10007c83d81e80d805c01e2000f907b03a01b00b803c4001f20f40740360170078fe07c03dc1e40e605b01dbf81ee0f2073035816c076ff07b835c16ffe0f7073835fe41ee0e706bff83e41ee0b7ff07c83dc1affa0f907a82d6000f107703b01a00b00384001e20ee0740340160070fe07803bc1d40e605701bbfc1de0cf057f7839c19e0afff077839c19fde0eb06782bffc1de0eb057ff83bc1d60cf,0xccd0cb80ca30c8e0c790c640c4f0c3a0c250c100bfb0be60bd10bbc0ba70b920b7d0b680b530b3e0b0e0ade0aae0a7e0a4e0a1e09ee0997094008e90892083b07e4078d073606df0689065a062b05fc05cd059e056f054004e90492043b03e4038e0338030902da02ab027c024d021e01c70170011a00eb00bc008d005e002f0000) else (0x1fc09803f006000bf809803e006000bca09800c00178013006000c00173813004e00c0016e813003a00c0016d813003600c0016b813002e00c0016b013002c00c0016a013002800c00168c130018002cf026003c018002ce0260038018002fe024c0f8005f804981e000b26073002f8024c0e0005e504980173812604e002da024c068005ac04980b000b500930140017f812007e0080017f012007c0080017e01200780080017cc120010002c801cc020005f004801c0020005e5048004000bc0090030004000baa09000800173812004e0080016e812003a0080016d81200360080016d01200340080016b812002e0080016b012002c0080016a012002800800168c120010002cf024003c010002ce0240038010002cc0240030010002c98240020005e7813b960cae3831b8e046e0830382040808207fc0fffa07dfb03dfc81e7dc0efea075ef037f681b7a40d3c2061dd02eec8167440a37e03f,0xadd0aa10a650a3609fa09be09820946090a08ce08920863082707eb07bc078d076b073c071a06eb06bc068d065e062205e605aa057b054c051004e104a50476043a03fe03c20386034a030e02d202a30267022b01ef01c001aa0194017e01680152013c0126011100fc00e700d200bd00a80093007e00690054003f002a00150000))))) else (if page < 14 then (if page < 11 then (if page < 10 then (0x354168034002e702d009c034002ff02b80fc02e002fe02b80f802e002fc02b80f002e002f982b805c005ae03980b800be00ae03800b800bca0ae01700178015c06001700173815c04e0170016e815c03a0170016d815c0360170017cc15802c002d601cc058005e505600b000baa0ac01600173815804e0160016e815803a0160016d81580360160016b815802e0160017cc150028002f282a0050005d505400a000b9c0a802700a000b740a801d00a000b6c0a801b00a000b5c0a801700a000bfc0a303f0017c0146070002f0028c0c0005ce051813800b740a301d0016d8146036002d7028c05c005ac05180b000b500a30140017f813c07e00f0017f013c07c00f0017e013c07800f0016780e601e002f802780e001e002f2827803c005e004f018003c005d504f007800b9c09e027007800b7409e01d007800b6c09e01b007800b6809e01a007800b5c09e017007800b5809e016007800b5009e014007800b4609e00f0017f813807e00e00179413801c002f002700c001c002e7027009c01c002dd027007401c002db027006c01c002d7027005c01c002d6027005801c002d4027005001c002d182700380059e04e0078038005,0xdae0d7f0d430d070ccb0c8f0c600c310bf50bc60b8a0b4e0b120ad60aa70a780a490a1a09de09a20966092a08fb08cc089d0861082507e907ad077e074f072006f106c2069306640635060605ca058e0552052304e704b8047c044d041103d50399035d032102e502a9027a023e020f01d30197015b011f00e300a7006b003c0000) else (0x6c434fd8069b1502a8055a80cf74e19de98339cf064e225ce864a225ce864f9c0c8c44b120290049930c44443920c3c443910c3e2005000831017ee1c2fbbf05ce217bf05d37d0b9e1604b005ae81698856e610adcc2d3850128014b4857f5f0836be155c1808c006554209820110008fc07981f000bf00f303c0017f81ca07e002fe03940f8005f807281e000bca073002f803940e0005fe07001f80c0005e0039818000bca0e00300017f01aa07c002fc03540f0005f006a81c000bfc0ce03f013800bf80ce03e013800bf00ce03c013800be60ce0270017380e604e002f803380e004e002f2833809c005e0067018009c005d5067013800bfc0ba03f00e800bf80ba03e00e800bca0ba01d00178017406001d00173817404e01d0017f816c07e01b00179416c036002f002d80c0036002e702d809c036002dd02d8074036002f282d0068005,0xa370a200a0909e509ce09b709a0097c09580941091d08f908d508b1089a0876085f08480824080d07f607d207ae07970780075c0745072e071706f306dc06b80689065a062b05fc05cd05ab057c0540051104e204b304840455041903dd03a103720343030702d8029c026d023101f501c6018a014e011200e300a7006b002f0000)) else (if page < 12 then (0x126090b3403a00d12188e72108e32088df1c88ba25f8e045b12fc6e22dcbc0de02f45e225c5c224c5a223c4a21bc4821ac46219c36211c34210c3220fc22206894610102c4a308081b07881225183c40b9401a00508183f7125c0a1fa892e050fde040fcc497250328095fb0f8448ffa0f7c48ff90f7448f23031808df00f37de1e5fb83c9f3076e23ff30773e50ed447fe50edfc81d988fe3e05f00fbb81d188f7b61d088f7b61d1f6839f11ef683a1ec873a23dec873f1e02f0079d10e34473d00e2c473d00e379e1c5c700b801c718379e286efbc0d8c463bc0d97761b088c7761b1c600b00186c834f115ec8351,0x7790761073d0725070d06f506d006ab0693066f0657063f0627060f05f705df05c705af05970572054d0535051004f804d404af048a0472044d0429040503e103bd03990382036b03540330031902f502de02ba02960272024e0237021301fc01d801c1019d01790155013e0127010300ec00d500b1009a0076005f003b00170000) else (if page < 13 then (0xc6461fc6061dc4060b11ae20306e1e305e1c304e0c2fb88bf0617e70517df0417d62e05700bafc178c45b7e0bcb7d8bc77d0bc31602b0059790b9e229bc85d1bc45cfbc05cd8a0150028ba05bb111dd02dedce2dc888ee716eee616dc4471102880456f0b536e8b4a21fb745a7b705a5b6c5a387813c01eb5059310eda62c88876d3164ed21646d1163e1c04e0072c915f4433648aff640afb638af70c02600315f8ad2213af8567109d7a2b3c240920095682a98846b3154e1004800429f081e06043001a8008002027f13ae75135e6b130e6112b44df30895f3703b80dd2b89372b093326890f260906269,0x76007480730070b06f306db06c3069e0686066e06560632060d05f505dd05c505a1057c0564054c0534051004eb04d304ae04960471044d0435041003f803e003c803a4037f035a0342032a031202ee02c902b102990281025d0238021301fb01d701b2019a0176015e013a011600fe00e600ce00a90091006d0055003d00250000) else (0xeac741138f563a1f543a0ce00f003874239689afa11cbfa01cb66a07501ab971c644cfcb0e2e267e587199981cc066e30703132f18382f1638089978b1c0e640720193821bbc4c3c10de3c08dda261e046efe006ed9801c0060de06db12def036eeee36c896f771b6f761b665a06d016b6e1b1c4afb70d93b68d8a257db46c7db06c59581ac056d906b312aec63588957631acf621abc4abb10d632a03500a9ac8d3a24fd6469fd6069b127eb034eeae34dc9c0ce02769e34489374e1a1c49ba68d0a24d93019804cd10673124e8633889274219bc493240320091970c93968c8f960c8b920c6623bc90635c8c633c886318e817403ac68621,0x7c807a3078b0773074f072a071206fa06d606b1068c06740650062b061305ee05d605b2058d057505500538052004fc04d704bf049a0482046a04460421040903e403cc03b40390036b0346032e030902f102cd02a80290026b0253023b021701f201cd01a80184015f013a011500f100d900c100a90084006c0054003c00180000)))) else (if page < 16 then (if page < 15 then (0x2ac147660939b049cb824e54127960ab045e582341175608d045cd82341178e089043d3822410f2e089043d1822e4c1174608793043c5821f980cfd81cf781ac057ec0de06bde06d035e7023809fb819c08fbc0ce047d2067023f581aec407203501980c8022e6067ba05b00dfb02e816fb815c02f5c08e017ee057023f702c815ec815c08fb605bd702bd480e405a02b0150025cc0b7cc0af6c0af4a06501a809c04c025802a8c06602b013809004700365002d5002cd002c9002ca005a8017400b200585002c600598016c00bc00b3f03f80fde48eff3e03f00f9df8ed73c03e00f1da8eaa2739c81e4072,0x75e07490734071f070a06f506d306b1068f066d064b0629060705f205dd05c805b3059e058a057605550534051304f204d104b0048f047a0430041c03fb03da03b903980377035603350320030b02c102ad02990285022e01d701c301af019b01870174016201510140012b0118010600f500e500c100a90085006d004900240000) else (0x3bc1ce0c7e9073829fa41ce0c7f7074839f9414bea0e5ed072f48397c81d40e6072028bac147e60ebe7051f9839fac1cfca0a3f3072f583979c1cbb60cb04def836c137f60df06dee836c137ae0c704bfb835c18fbe0d704bfb837c1afbe0d7063ec835c12fb20d7063ea8257d41abba0d5d906af903681ac0d404979824f6c127e60dbd7049f9835f6c1afaa093f306aed83575c1abda0cd046ee833411ba20cd046f6834419bba0d1066e6832c11bd40da066032c11404ae9064822764192089d106482272418e089e606b032018e0860237203501980c80427283579419baa0cde5064ea832734193660a3,0x7620740071e06fc06da06c506b0069b0686064a06350620060b05f605e105cc05b705a2058d056b05490527050504e304c1049f047d045b04390417040203ed03d803c303870372035d03480333031e030902f402df02ca02b502930271024f022d020b01e901a0017e015c013a011800cf0093007e00690054003f002a00150000)) else (if page < 17 then (0xd34671002c6019c09802c013804001600400173815c08fc141c91807282600b002000b002000bacc1cba701ca005ee072833c17c0b705802bc12408a0177803940e13e04001fe0e5070836c0f9e00e505f82800e1e00e505002680e10007c83941c20d705c7803941c00a00384fc2780b003941c00d703081780b805002080833c17c0b005782a8140091047021c09e010f007283801bc0d605001c2fc0f007282000fe07602f013c07de00e507003781ac07001f007c02dca0b005782b412208b9581fc0fc07c03c81e00ea07302fc09e0418a01ca0b805802200512d09580e7c641e40ea07374238b85c01e00ea07302000fa07903881b80a0030b9c0e5bf00e505e02c011602ce505e02c015a08b016728381830b9e0e505f82f01700b003881040632b071c19e067b803c010007d03881b80a0041016c500e506082dc1600af0144680e506082ec16e034fe07e03e01e40f007503981c9e80c105f82d41640a4020f4038b83a81cde4c4ffdfc4fbdac4f3d5c4e7cbc4d73fc5032bc4df17c4bf440920450218109b60ce22550e3835abf028fe817c0bb05902a8135ce0e367232ee7032de6e32cf982cfec1e7ee0f3eb06582afec1d60abfb075832fbc1d60abfb07783afec1da0ebe7063829fdc1ce0c7,0xe980e730e020de10dc90d650d4d0d280cab0c890c310bf50bb90b6f0b330a9a0a1009ba094908d90890080407b90795076306bc06a40658060f05f90579054804d7047f043403d1037b034903310319030102e902d102b902a10289024d020e01f601ad0197017f0167014f013a0125011000ee00cc00aa00880066004400220000) else (if page < 18 then (0x1b40d604f007800bb40d6050027c12c08e043010407e02f00f0016dc895c15c02e002ce00ee075837c1b40d606803341820af04f01c00bdbc0da06b02f814408e037815809c005d5e0da06b01680ac005ef07303681ac0cf05782880e00058e03cc1b40d605f02bc13808b0208080034005f207503981b40d60510017681ac09800c0016c40f2073030417e066017007800b1c02080ec04001d00d00175c1960c7027011c00b6e44ae25505b00d800bb40d606082fc06c02e002ed035815c02e002ed035816c036002cae0ea073036c144005eb06782f81600af047022c05d2b833809c0059f82fc0fe03b01b80bc05b01f00ee500ce05401a009c03001300168813e09d04d8218109b40d605180175c14009f04b023809c01e00e0017681ac09c00e0016d815c05a017006402e005d38673002ed035817403a002ed035813e09b04300e800b5f0a7e005f206d035812405a02b0016f017009303e01e00680058003cc1b80bc03e00176815c09202700b800bc00da030013800bfc0da06b01f800bc20cf06082f813e096047007b8010006102f016c0a003c010007400bce0cf05f02c015e08e04380baf81600a304700b800bbe0d704ff903a81cc0e406d035800bc80d406602b013800bdc0e506802c00e0005ee073830417c0af054823805ddc0eb06082f815e0a9051024811c0840177003681ac060002f3831c17c0b0057823805d00072837017807c002c001ca0d805c01e000bc008003081780b805001e008003a005da06b033809c0059a00f007003501900166407201d00d8066005da04f013803c005b002000c205e02c0140041d409e027007800bd40e0030013800bd40ba02700e800bc20cf060827c134096047007ac008003081780b805001070009e00faa4084,0x143913fd136613271281120411b8114810b0105a101e0fad0f560f0d0ec10e6b0e2f0df30da80d450d140ca20c3e0bf50bc60b560b1a0ac40a9f0a630a0d09e80992093c08f208a9086d083107ce075106ee06a50683062d05e5059c053904af0473041d03d30389030c02d00286023c020001a9016d013100f50092003b00180000) else (0x3c81dc0e6072037c1b40d606a03401940c805f82c01440a0049824411c08403901780b6056027011c08203e017809003e014008003000bb40cf05f828012405e02b013803e00f002ef036819e0bf05001780ac04e00f803c00bfc0da06b033c1600a0049024411607603701a00c205e02d810405e01f0078016e00da06b034419e09204882000dc06802080bc00bb40cf02f015809c02e00f803c00bb40d606a033c1900c1057828012408600780177c1b40d6068033c1900c105f82bc14008603b01b80bc05b025010403e00f002ed03581a80cf06402c0140092043003c00bcc0da06b035419e0c105f021805c00f002ed03581a80cf06402c0140092045803c00b100780165706d82bc14408e0270017960da0270017781b60c705f028013e08e00f007000bbc0da06382f814009f0470078038018002ef836819e09f0300017781b40be050027c13208e00f007000b0007203841ae0d406782801320848003901c20de06e035019e0a004246016c0ae04c010405c02000b0016380db04f826c10c04101000175785f81fc0da06b02000dc05e02e816407c0058c02d8146098020808002c0058c039416c098020808002c0058e03681ac09f04d8218082020002f803681ac0920380017b81bc0be05802bc1440a004f823810802e00f77833c15e0a20380016e0101070830413c06e02800c003c0058c033c18209e04c023808202e010007802c0058003841bc0d806802836819c0bf047017809c02000f0016f81780a304d00e800bb609f04d82180740058003841bc0db06803341400608003f81de0e607283401600ae8003c41d80e806802c36c19e0cb0640218109b60cf04f013803c0058e01840b602000e806800bcb8db26af13283981b40d602d011c00bb40d606a82f014009a00e0016380da06b027c13608602080ec04000596039415e0ab0458104076030002ce00ee07603a01820af04081fc083cb06d833edc895438e0f206782b805c0059a010407603701a80b400bd60db06782bc11c08b02700175c15e08e02d813803e01b002ff83c81cc0da06b035017c0bb05780176c9abc1e40e606d03581a805a0238017e817c0bb05902bc13408be606d03581aa0cf05f02c011c086017001781899c1e40da06b03500e40058003901c20de06e035019e0a00420183f810007f03701840bc05702800f8040017,0x1aca1915188b18011702165d15ed1556145713cd134312b9129a124212121195110b10c210450fd40f630ef20e8e0df40d900d2c0cbb0c720bdb0b920b140a7c0a3209c20979093008cc0868081e07d5078c073506b5065205d4056304f104ce0468041103ae034b02ce024e01f8016e0108008a0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1210 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<5035 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6MidBank) i else 0x440508451050080010005000a401000040000484040824000801080111020
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<5036 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<5036 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<5036 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<5036 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<5036 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<5036 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<5036 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<5036 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<5036 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<5036 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<5036 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<5036 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<5036 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<5036 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<5036 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<5036 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<5036 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<5036 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 58, refAt (1152+i.val)<5036 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1210) : refAt i<5036 ∧ rawSeed i=rootMask (refAt i) := by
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
  · by_cases he9_14 : i<896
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
        · by_cases he12_13 : i<832
          · have h := seedPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
    · by_cases he14_16 : i<1024
      · by_cases he14_15 : i<960
        · have h := seedPg14 ⟨i-896,by omega⟩
          rw [show 896+(i-896)=i by omega] at h
          exact h
        · have h := seedPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
      · by_cases he16_17 : i<1088
        · have h := seedPg16 ⟨i-1024,by omega⟩
          rw [show 1024+(i-1024)=i by omega] at h
          exact h
        · by_cases he17_18 : i<1152
          · have h := seedPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · have h := seedPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<5036, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1210) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<5036, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1210
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3c901bac0e5c06eb052b01bac06f406eb011301bac02a402e50315845b80c56036e01888187c0ca4061f096b0187c06fc127d00e7803d8039e01ce030f803f80c3e0cc2030f84b580c3e127e030f81ba80c3e06f603908155c110c0557044d03de4014e12d2005380048014e08520053840e8014e0846005382128014e05de0053838a8014e11a2005383258014e0e1e005381798014e0c2e0053830c8014e1186005383168014e0c6e005383218014e0ca20053832d8014e0cca005383378014e0cee0053833f8014e0d0e005383478014e10320053843f8014e0d4a0053847a8014e0e62005381788014e05ca005384ac8014e108e005382108014e083e005384ae8014e07b60053838b8014e12de0053802980aae0ef602ab83be80aae0f5e02ab83dd80aae08ba02ab821580aae11de02ab83c780aae063e02ab83a580aae115202ab83a880aae0e9e02ab818780aae03d602ab81f980aae05a602ab814180aae050a02ab822b80aae08aa02ab803b80aae07da02ab802a80aae055608c68187c1df4061f077b0187c1c7c061f071d0187c1c6c061f01dd0187c076c061f04570187c2334061f007b0187c00d4061f001d0187c0304061f00270187c019c061f01910187c018c061f03ed0187c0154061f08c70187c207c061f04170187c0ecc061f0187045b4014e12de005384b48014e0012005382148014e103a005382118014e084a005381778014e0e2a005384688014e0c96005383878014e05e60053830b8014e0c32005384618014e0c5a0053831b8014e0c86005383288014e0cb6005383328014e0cde0053833b8014e0cfe005383438014e0d1e0053840c8014e10fe005383528014e11ea005383988014e05ca005384ac8014e108e005382108014e083e005384ae8014e00a6030f84b180c3e0f7a030f81f980c3e05a6030f816b80c3e1022030f840980c3e102a030f822680c3e050e030f814180c3e050a030f849f80c3e09ca030f826a80c3e03da030f815480c3e061e031583a780c56029208a88187c0fc4061f04290187c2074061f04230187c1c7c061f071b0187c01dc061f00730187c22a4061f00790187c04fc00c102a981f480aa6008202a9814b8237a00ef03f1003bc1c7c00ef0719003bc1d4c00ef074d003bc012c00ef00770039407b607da01ed802a807b6055208c68029c10a400a7081d0029c109400a7038d0029c0c5400a7030f0029c0c1c00a704230029c0bbc00a708d10029c0bcc00a707170029c209400a709690029c002400a703f10029c1c5400a7064b0029c1c3c00a706170029c186400a708c30029c18b400a706370029c190c00a706510029c196c00a706650029c19bc00a706770029c19fc00a706870029c1a3c00a708190029c21fc00a706a50029c23d400a707310029c0bc400a702e50029c0f9400a709590029c211c00a704210029c107c00a7095d0029c0f6c00a7071f0029c1c6400a707110029c1e3400a707ad0029c1efc00a707c50029c110c00a707ef0029c1d2c00a708a90029c1d4400a707530029c1d3400a7074f0029c23dc00a701eb0029c07b400a703f30029c0b5c00a702830029c0a1400a704df0029c134400a701cd0029c012c00a703df0029c014c12db007704b6c083c12db007304b6c0f7412db03ed04b6c015412db01d104b6c231c12db03e104b6c085412db002f04b6c00d4119908f783a5823de0e3e08f7838e823de0e3608f780e9823de03aa08f783b8823de119a08f7826f823de006a08f7800e823de018208f7803d823de004e08f78033823de032208f78031823de00ba08f7802a823de081a08f78463823de06e608f7820b823de076608f780c3822da071b042901c6c2074071b042301c6c1094071b02ef01c6c2344071b02f301c6c1c5c071b082501c6c25bc071b096901c6c0fc4071b02f101c6c0b94071b095901c6c211c071b042101c6c107c071b095d01c6c0f6c071b08f701c6c25b4071b096301c6c1ef4071b02df01c6c1f84071b07eb01c6c2044071b081301c6c1134071b078f01c6c0c7c071b028701c6c0bf4071b031901c6c0e3412eb041b01e3425b607b6096d8214825b6103a096d8211825b6084a096d8177825b612de096d8468825b611ee096d8179825b60e2e096d8412825b612d2096d8004825b60e2a096d8325825b60e1e096d830b825b60c32096d8461825b60c5a096d831b825b60c86096d8328825b60cb6096d8332825b60cde096d833b825b60cfe096d8343825b60d1e096d840c825b610fe096d8352825b611ea096d8398825b605e2096d84ac825b6108e096d8210825b6083e096d84ae825b60e3e096d838c825b60f1a096d83d6825b60f7e096d83e0825b60886096d83f7825b60e96096d8454825b60ea2096d83a9825b60e9a096d84b8825b60072096d84b9825b6116e096d84b6825d6036e097581f9825d6050a097580c4825d609a2097580ca8012a12e7040904b9c10a412e7081d04b9c108c12e7042504b9c0bbc12e708d104b9c0bcc12e7071704b9c209412e707ad04b9c0bc412e7078d04b9c1fbc12e7030304b9c1f0c12e707c104b9c256412e7084704b9c108412e7041f04b9c0e0412e7031904b9c100c12e7032904b9c24fc12e7007f04b9c06fc12e7014b04b9c057412e7012304b9c046c12e7011904b9c233412e7052d04b9c0f3412e702b104b9c0eac077d0971845c825c6064e036e84b7c25a412df000904b7c10a412df081d04b7c108c12df042504b7c0bbc12df071504b7c234412df064b04b7c1c3c12df02f304b7c185c12df061904b7c230c12df062d04b7c18dc12df064304b7c194412df065b04b7c199412df066f04b7c19dc12df067f04b7c1a1c12df068f04b7c206412df087f04b7c1a9412df08f504b7c1cc412df02f104b7c0b9412df095904b7c211c12df042104b7c107c12df095d04b7c0f6c12df071f04b7c1c7412df071b04b7c1c5c12df02cd04b7c25bc12e3030704b8c0c3c12e3031504b8c25c412e707af04b9c1eec12e7045d04b9c25cc0855) (ReplayFast.packedGroup 4 0x758179801d60c2e0075830c801d6118600758316801d60c6e00758321801d60ca20075832d801d60cca00758337801d60cee0075833f801d60d0e00758347801d610320075843f801d60d4a0075847a801d607ca007584ae801d607b600758155801d6047e00758120801d6048600758466801d611da0075845c801d6003a00758491801d600660075803a8089602aa022580bb808960322022580178089607ba022580058089611be0225811280dd60f7a0375840880dd6102a02948112c10a4044b081d0112c108c044b04250112c0bbc044b07150112c2344044b064b0112c1c3c044b02f30112c185c044b06190112c230c044b062d0112c18dc044b06430112c1944044b065b0112c1994044b066f0112c19dc044b067f0112c1a1c044b068f0112c2064044b087f0112c1a94044b08f50112c2334044b001d0112c1c5c044b08250112c0fc4044b07310112c1aec044b07210112c0b94044b06930112c0bc4044b03e50112c2564044b08470112c1084044b041f0112c1c8c044b07110112c1e24044b078d0112c1eb4044b069b0112c21e4044b07ef0112c1b6c044b074b0112c0c0c044b06cf0112c22a4044b06c50112c1d44044b07530112c1d34044b074f0112c1ad4044b06ab0112c1a84044b06990112c206c044b06910112c1a24044b06810112c19e4044b06710112c19a4044b00e70112c01cc044b03ed0112c0c54044b041b0112c0e04044b08f70112c0744044b022501bac0ecc06eb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x75816e801d605b200758167801d605c2007581f3801d612d200758004801d608520075840e801d6084600758212801d605de0075838a801d611a200758325801d60e1e) (ReplayFast.packedGroup 0 0x1d612b200758423801d608420075820f801d600a6))))
def a0 : List (Nat × Nat) := [(41,0xda06782800bc056027007c01e005), (58,0xda06782480bc056027007c01e005), (59,0x15006e033811c07c03001780a8052005), (115,0x22c0b804001d60da06b033c1820b004902440dc06802080c405e005), (246,0x1f40da06b02f81780b201780b4056005), (340,0x1ec0da06b02f81700b201780a404e005), (341,0x1b40d60490240020005), (391,0x17006d03581a20cf04902440dc068030810405e005), (394,0x5f81fc0da06b01d80dc06102f010407c005), (1147,0x1dc0eb06d03581aa0ca048823411607603701780b604101f00bc03e005), (1208,0x1bc0dc06d036019e0a0048818009c005), (1209,0xff06f03681aa0cf049024411c06e03401840bc05b02700bc040005)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b80df8016e00ee005b80288016e02ae005b801c8016e07da005b802a8016e029e005b80e88016e0a1a005b802d8050e07c20143810a8050e004e048e807cc146c01f30879007cc1b6c01f30725007cc145c01f306af007cc1a8c01f30715007cc130401f3064b007cc1c5c01f30881007cc187401f30713007cc116c01f30621007cc189401f3062d007cc18dc01f30643007cc194401f3065b007cc199401f3066f007cc19dc01f3067f007cc1a1c01f3068f007cc206401f3087f007cc1aa401f306b7007cc1afc01f306d1007cc1b1c01f30429007cc207401f30423007cc225c01f30735007cc147c01f30521007cc109401f302f5007cc1fbc01f3074b007cc22a401f3074f007cc1d3401f30751007cc0b9c01f3078f007cc256401f30847007cc108401f3041f007cc100c01f3032b007cc0cb401f3079f007cc1e8401f308b9007cc147401f30039007cc01fc01f301bf007cc052c01f3015d007cc06b401f30123007cc046c01f30743007cc046401f3048f007cc063401f30525007cc149c01f303cd007cc0ac401f303ab01de401d600a60075828d801d610f20075836d801d60e4a0075828b801d60d5e00758351801d60e2a00758260801d60c960075838b801d611020075830e801d60e260075822d801d60c4200758312801d60c5a0075831b801d60c8600758328801d60cb600758332801d60cde0075833b801d60cfe00758343801d60d1e0075840c801d610fe00758354801d60d6e0075835f801d60da200758363801d608520075840e801d608460075844b801d60e6a0075828f801d60a4200758212801d605ea007583f7801d60e9600758454801d60e9e007583a6801d60ea2007584ae801d608820075817b801d6104a00758173801d60f1e007580eb801d611ce007584ac801d6108e00758210801d6083e007581ed801d60e4e00758391801d60e2200758387801d600060075845d801d601f2007580a2801d6121e0075813f801d604c600758395801d603d600758201801d6065600758196801d60f420075845c801d60a3a0075801c801d6037e0075803a8050e04ea014381c18050e0a4e014380698050e0312014380d38050e035a014380918050e0296014380a88050e0232014380418050a00eb0959003ac211c00eb041f003ac147400eb01bf003ac146c00eb0879003ac1b6c00eb0725003ac145c00eb06af003ac1a8c00eb0715003ac130400eb064b003ac1c5c00eb0881003ac187400eb0713003ac116c00eb0621003ac189400eb062d003ac18dc00eb0643003ac194400eb065b003ac199400eb066f003ac19dc00eb067f003ac1a1c00eb068f003ac206400eb087f003ac1aa400eb06b7003ac1afc00eb06d1003ac1b1c00eb0429003ac207400eb0423003ac225c00eb0735003ac147c00eb0521003ac109400eb02f5003ac1fbc00eb074b003ac22a400eb074f003ac1d3400eb0751003ac108400eb0727003ac1c8c00eb0401003ac0b0c00eb02b5003ac149c00eb050d003ac062400eb017d003ac069400eb01ad003ac045400eb014b003ac054400eb0119003ac020c0285005381f28014e12b2005384238014e08420053820f8014e08520053840e8014e084a005382118014e12ba005383938014e0e4a005383908014e0e3a0053838c8014e0e2e0053838a8014e0e1e005381798014e05de005381728014e05e20053830b8014e11a2005383498014e0c32005383258014e1186005383168014e0c6e005383218014e0ca20053832d8014e0cca005383378014e0cee0053833f8014e0d0e005383478014e10320053843f8014e0d2e005383528014e00a600758396801d60e5e0075839f801d610f60075839c801d602e600758357801d6104600758485801d60f76007583f0801d60fd600758409801d6102a00758226801d6104a0075836f801d6124200758416801d60de20075803a805de047e01778120805de07ce01778167805de05aa01778466805de11da0177800b805de005201778018805de02ee0225827a808960012022580178089607c20225800d80896054e08c680bbc233402ef081500bbc204c02ef08f100bbc0f8402ef001b00bbc2424118d007584ae801d6089a0075840a801d6102600758408801d60f7600758214801d6103a00758211801d6084a00758172801d605de00758179801d612b200758423801d608420075820f801d60e3e0075838d801d600ea017784b3805de12c601778004805de07e601778166805de05a60177816b805de050e01778141805de050a0177849f805de09ca0177826a805de03da01778154805de02920177809f805de00e60177803c8018202e7072700b9c1c8c02e7078900b9c1e3402e707ad00b9c1a6c02e706df00b9c1c0402e7069f00b9c20bc02e706a700b9c1bf402e706b100b9c1bd402e70921035e401d608520075840e801d6084600758212801d605de00758468801d605e200758172801d605e6007584ac801d6108e00758210801d612ba007581ed801d60e4e0075838a801d60e2200758387801d6000600758470801d60266007584b3801d60e92007583c6801d60f5a007583a581fba00a707150029c10a400a7081d0029c108c00a704250029c0bbc00a708d10029c192c00a7070f0029c0bcc00a706170029c186400a708c30029c18b400a706370029c190c00a706510029c196c00a706650029c19bc00a706770029c19fc00a706870029c1a3c00a708190029c21fc00a706a50029c0bc400a703e50029c256400a708470029c108400a7041f0029c257400a708f50029c1cc400a709690029c002400a70053003ac0f9c00eb02cf003ac0b6400eb007500b9c1de402e7077d00b9c1eec02e7042b00b9c23bc02e7023f00b9c090402e7024300b9c1d2c02e708cd00b9c23b402e708b900b9c22a402e7001d00b9c248c02e7075100b9c1d3402e7074f00b9c00cc02e7017700b9c064402e7031500b9c00bc02e7000b00b9c237c02e7029500b9c0e5c02e7046300b9c06f402e7011300b9c02a402e5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x53820f8014e08520053840e8014e084a005382118014e12ba0053838b8014e11020053830e8014e0e4a0053838a8014e0e26005380298016e0d46005b828d8016e0982005b82208016e08b6005b82908016e0a2e005b828f8016e112e005b843c8016e0c96005b83108016e0d5e005b839a8016e0f96005b83e88016e05ea005b836d8016e0c4a005b83f78016e0c5a005b83a58016e0c6e005b84548016e0c86005b83a88016e0e9e005b83288016e0cb6005b83328016e0cde005b833b8016e0cfe005b83438016e0d1e005b840c8016e10fe005b83548016e0d6e005b835f8016e0da2005b83638016e00b600f981f3803e605c200f98167803e6047e00f98121803e6091e00f9845c803e6003a00f98491803e6032200f9803a803e6083600f981e3803e6100e03c2803ac149c00eb00d3003ac06dc0311005b82148016e103a005b82118016e00a6005b844b8016e0e6a005b828f8016e0982005b82908016e0a36005b82128016e05ea005b83f78016e0e96005b84548016e0e9e005b83a68016e0ea6005b84ae8016e0882005b822d8016e0e2e005b817b8016e104a005b828b8016e05ce005b83c78016e03ae005b84738016e0f8e005b83e58016e12b2005b84238016e0842005b820f8016e07b6005b838e8016e0e36005b83888016e00ea005b80048016e01f2005b80f58016e07e6005b816f8016e050e005b81418016e050a005b849a8016e0a3a005b826e8016e099e005b846a8016e1172) (ReplayFast.packedGroup 0 0x14e12b2005384238014e0842))))
def a1 : List (Nat × Nat) := [(41,0x1b405e027007c01e005), (58,0x5f81fc0ce03b01b80c205e027010403e005), (185,0xd5e68707303681ac0d5039016808e005)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10381738040e046a0103811c8040e119e010384128040e0f1e010381668040e1266010383b78040e007a010380f58040e065605188025c014c009708910025c2564009708470025c1084009704290025c2074009704250025c108c0097095d0025c0bbc0097005b0025c08f40097095d0025c10a40097081d0025c108c009704250025c0bbc0097005b0025c1c54009708d10025c192c0097070f0025c0bcc009706170025c1864009708c30025c18b4009706370025c190c009706510025c196c009706650025c19bc009706770025c19fc009706870025c1a3c009708190025c21fc009706a50025c0bc4009702e50025c0f6c009707110025c014c009700050025c04cc009708910025c2564009708470025c10840097041f0025c1c9c009707250025c1c5c009700f90025c0fc40097004b0081c1de40207077b0081c1ebc020707bb0081c1174020704610081c23f4020702390081c08ec020706af0081c23bc0207078f0081c0c1c020703650081c0b34020702b70081c208c0207074b0081c07ac020708b70081c231c0207090b0081c1d24020701dd0081c05f4020707510081c1d4c0207074f0081c115c020701870081c01ec020700550081c066400e5004b84ac8012e108e004b82108012e00a6004b84488012e0852004b840e8012e084a004b82118012e05e6004b81778012e05ca004b81788012e01f2004b81f88012e12ba004b802d8012e0e2a004b84688012e0c96004b83878012e0c2e004b830c8012e1186004b83168012e0c6e004b83218012e0ca2004b832d8012e0cca004b83378012e0cee004b833f8012e0d0e004b83478012e1032004b843f8012e0d4a004b83908012e0d26004b834b8012e07b6004b83888012e000a004b80998012e083e004b83938012e0e3e004b838d8012e00960103847a8040e0e5e0103843d8040e02e6010383a48040e12c6010383de8040e07e6010381668040e05a60103816b8040e050e010381418040e050a010384088040e10260103840a8040e09ca0103826a8040e018e0103849f8040e03da0103809f8040e0552010380a48040e00e60103803c80182009709590025c211c009704210025c014c009708910025c10a40097081d0025c1094009704230025c0bcc009702ef0025c0b94009702f10025c03e40097095d0025c016c009708d10025c0f6c009707110025c1c3c009700050025c0414009700f70025c107c009707230025c1c840097071f0025c1c64009707170025c1cb4009707290025c1d44009707530025c1d340097074f0025c050c009700c70025c0514009703f30025c0a1c009702850025c24fc009701770025c012c020700510081c055c020701950081c0634020702370081c234c020709410081c2334020700e90081c00f40207096b0081c040c0295018d81b280636062a095280bbc134402ef04d503de4051607b6014584ac80516108e0145820f8051600a6014584488051608520145840e80516084a014582118051605e601458177805160842014581728051605e20145807c805160e42014584ae805160e220145838780516000a0145807b805160e5a01458394805160ea2014583a9805160e9a014583a7805160286014580638051611a20145838b80516104a014580bb80512018f00d10063c031c031b08b700c6c2314031b0365011b405de12ba01778214805de103a01778211805de084a01778177805de00b601778448805de12b201778423805de083e017781ed805de02a2017780f5805de064e01778183805de11720177801f805de007a095480a8c074c02a3076f00a8c233402a3023700a8c00f412a50145821480516103a01458212805160846014581798051605de014581728051612c6014583e0805160f7e014583908051607b6014584ae805160e22014583878051600a6014580028051601ee01458396805160e52014583a7805160e9a014584ac80516108e01458210805161122014581788051601f20145802d80516028a015181b28054612e6097080a2c10a4028b081d00a2c1094028b042300a2c0bcc028b02ef00a2c0b94028b096300a2c2564028b084700a2c107c028b042100a2c014c028b089100a2c0bc4028b00f900a2c1c84028b03db00a2c2574028b071100a2c1c3c028b000500a2c03dc028b072d00a2c1ca4028b075100a2c1d4c028b074d00a2c1d3c028b014300a2c2344028b071700a2c2094028b005b00a2c1c74028b071b00a2c051402a301eb00a8c074c02a301d500a8c1dbc02a308cd00a8c137c02a3023700a8c030402a3095300a8c0c5402a3011b00a8c064400450145821480516103a01458211805160e9e014583a6805160ea2014582128051605de014584ac80516108e0145820f80516064e0145845c80516061e014580d680c520287072d00a1c1aec0287073100a1c23440287071700a1c2094028703f100a1c25740287005b00a1c1c840287069300a1c1c540287064b00a1c1c3c0287061700a1c1864028708c300a1c18b40287063700a1c190c0287065100a1c196c0287066500a1c19bc0287067700a1c19fc0287068700a1c1a3c0287081900a1c1a5c028703db00a1c1c9c0287072300a1c1004028702c900a1c0b34028702d100a1c0b14028702b700a1c258c028708b700a1c231c0287078900a1c1e34028707ad00a1c05f40287069b00a1c21e4028706df00a1c1fbc0287070100a1c061c0287069f00a1c1b6c0287019900a1c06b4028706a700a1c1b3c028706b100a1c1b14028706c100a1c1ad4028706cb00a1c1aac028706d700a1c1a84028706e700a1c1a64028706eb00a1c206c028706f300a1c1a44028706fb00a1c1a240287070300a1c1a040287070700a1c19e40287083300a1c19c40287066900a1c039c0287007300a1c0fb40287005500a1c1984028701d500a1c09bc0287037700a1c07ac0287070900a1c06cc12d500f984ae803e600b600f981ed803e611c200f98160803e604fe00f984b0803e612c600f983bc803e60ef6023a802dc10ac0555) (ReplayFast.packedGroup 3 0x8810029c1c9c00a707150029c10cc00a7061b0029c111c00a7044b0029c192c00a7061f0029c21e400a706df0029c1c0400a706270029c1b6c00a7082f0029c18bc00a706cf0029c1bf400a706390029c1bd400a706450029c195400a7065d0029c199c00a706710029c19e400a706810029c1a2400a706910029c206c00a708c90029c1a9c00a706b70029c1afc00a706c50029c1b2c00a708430029c1b5c00a706e90029c1bbc0dcd004b82148012e103a004b82128012e0846004b84ae8012e07b6004b838b8012e12b2004b84238012e083e004b82108012e00a6004b84488012e00960103828d8040e0982010382208040e08b60103828b8040e112e0103811e8040e115a010383e98040e05ee))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2f30082c0b94020b09270082c1eac020b071d0082c1c6c020b088b0082c0d4c020b03270082c0db4020b03190082c24b4020b04070082c0d14020b037f0082c1e3c020b086b0082c124c020b053d0082c02ec020b00230082c06d4020b019100c44040e0e4a010383898040e0e8e0103843d81cca00a704230029c109400a702f10029c1c5c00a7) (ReplayFast.packedGroup 1 0x20b09170082c211c020b04210082c0ad4020b08890082c0b0c020b041f0082c0b44020b04010082c1c5c020b04290082c2074020b04250082c108c020b))))
def a2 : List (Nat × Nat) := [(37,0xda02f013801e005), (41,0x12a884c38e0f20678240020005), (45,0xda06b0240020005), (99,0xda06b033c17c0a004f823810c04101f80bc03c005), (124,0xe606d035819e0c8060828013e086017007801e005), (129,0x152033816808e005), (130,0x3a81b60cf05f82bc14009104701d80dc06002f0138040005), (168,0x1b40d606782f814009f048823811a08b020808403c005), (187,0x1b40d60540248050005)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x639010ac1914042b064f010ac196c042b0665010ac19bc042b0677010ac19fc042b0687010ac1a3c042b0819010ac208c042b06c9010ac1b54042b06e3010ac20dc042b06ed010ac1bec042b06f7010ac1c0c042b06f1010ac1c1c042b0057010ac1c2c042b0063010ac20d4042b0067010ac065c042b0027010ac0f84042b001b010ac2224042b02b9010ac0a8c042b070d010ac105c030d014383db8050e10a2014383928050e0f56014383578050e0e4e0143846e8050e0fc6014384108050e0dbe014383178050e0dce0143831c8050e0dae014383228050e0d96014383278050e0d820143832d8050e0d66014383328050e0d4a014383378050e10fe0143833b8050e10320143833f8050e0d1e06868082c1ee4020b07ab0082c1f7c020b07ed0082c1e3c020b01d704124017e122e005f84238017e083e005f82108017e059a005f81648017e0e42005f82148017e103a005f82118017e084a005f81728017e0d26005f81788017e05e6005f83928017e0f56005f83578017e0f72005f83db8017e0f62005f83918017e0e2e005f818f8017e0d36005f83c78017e0fbe005f83f18017e10ea005f829b8017e10e6005f84128017e11ba005f83558017e0e02005f83538017e1086005f835d8017e0d42005f84178017e0d6e005f83748017e0e72005f834c8017e0dfa005f835f8017e1036005f83658017e0d22005f836b8017e0d12005f83708017e0d02005f83768017e0cf2005f837b8017e0ce2005f83788017e028e084a8001c2574000704290001c20740007004b0001c1edc000707250001c1eac000706af0001c1c4c000707b90001c1884000700530001c245c000708470001c10840007041f0001c1c5c000704250001c108c000702f30001c0b94000709270001c0bc4000708810001c1874000706250001c18b4000706370001c190c000707b10001c1cdc000703db0001c1c9c000707210001c1c7c0007071b0001c1c54000707110001c1c3c00070003002fc245400bf00f7002fc041c00bf0133002fc09fc00bf0103002fc1ca400bf072f002fc1ce400bf0749002fc1d2c00bf0143002fc041400bf08af002fc209400bf07ef002fc216400bf04e1002fc085400bf040f002fc1d6400bf0755002fc09d400bf0199002fc097c00bf0771002fc222c00bf0889002fc07ac00bf00b9002fc100c00bf0329002fc0c1c00bf005f0112c217c044b012f0112c06fc02410215821480856103a021582118085600960215839b8085607b6021584ae808560e1e021583888085600060215808380856020602158393808560e2a02158099808560e420215807b808560e5202158397808560e92021583a5808560f6e021582128085605e202158392808560f5602158357808560e26021583dc808560c420215802980856122e021584238085608420215838b8085611020215830e808560c4a02158316808560c6e0215832180856122a0215813f80856020a02158457808560fde0215817980856104a0215842c8085609c2021580a1808560e720215839e80856083e02158172808560f620215838f808560e36021580a38085603d6021580c6808560ee2021580608085604ea021581c58085612760215829e80856027e0215804180856036a0215802e80856032e0215806980622028f074b00a3c10a4028f081d00a3c1094028f040300a3c0ca4028f032700a3c0c1c028f085f00a3c222c028f01bf00a3c04fc028f008300a3c0484028f015d00a6404160096010580a18041608520105840e8041608460105839b8041607b6010584ae804160e1e010583888041600060105808380416020601058393804160e2a01058099804160e420105807b804160e5201058397804160e92010583a5804160e7e010583db804160e4a010583d5804160d5e01058389804160f72010583108041600a60105848b80416108e01058210804160e2e01058440804160c3a01058312804160c5a0105831b804160c860105848a8041604fe0105820f80416084a010581798041605ca010584938041605e2010583d88041608020105816180416056a0105844480416020a014782078051e0eb2014783ab8051e0332014780a38085603d6021580c68085600360215805d8085611d202158059802b2028f071700a3c0c7c028f032900a3c0c1c028f078f00a3c216c028f0147029e4066606a60199819380c620287042900a1c20740287042300a1c1cdc028703db00a1c25740287070f00a1c1c440287000300a1c041c0287010300a1c1c9c0287071500a1c04cc0287072100a1c03dc0287072900a1c1cbc0287074900a1c1d2c028707b700a1c1c94028707ab00a1c1abc0287071300a1c1ee40287062100a1c014c0287091700a1c211c0287042100a1c1c5c0287088100a1c18740287062500a1c18b40287063700a1c190c0287091500a1c09fc0287041f00a1c1094028702f100a1c0b94028702f300a1c00e40287003500a1c222c0287018d00a1c0c9c03d50105821480416103a0105838b8041611020105830e804160e2601058025804160f7201058310804160c4a01058316804160c6e01058321804160e4a010583d5804160d5e010583db80416122a0105848b80416108e0105821080416056a01058211804160e6e010581ed8041612ba01058387804160e220105800180416020e01058081804160e4e0105838a804160266010583908041601ee01058394804160e5e010583a4804160e960105844480416058601058200804160e720105839e804160e7e010580298041604fe010581f280416083e010582128041605e2010581728041605e6010583d880416020a014380a18066603d6019980c680666003601998474806660066002e80c6c1eac031b071700c6c0514031b07e300c6c120c031b01db03c7405160f72014583db805160e2e01458412805160fde014580e98124a0287040900a1c1c5c0287040300a1c0c7c0287032900a1c0c1c0287078f00a1c216c0287053d00a1c06fc0287018900a1c069c0241) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5f80258017e0f6e005f83928017e0f56005f83578017e0e26005f83dc8017e0c42005f80298017e122e005f84238017e0842005f820f8017e0e42005f82118017e084a005f81728017e0d26005f81788017e05e6005f83d88017e07b6005f83918017e0e3e005f838e8017e0e36005f838c8017e0e2e005f81668017e05a2005f802f8085603d6021580f480856020a0215842880856031a021583728085607c60215836d808560d9e021580a1808560d8602158421808560d760215835c808560dd202158397808560e7e0215839e808560e7202158355808560e0202158417808560dfa0215810a808960f16022583f1808960fe2022583f980896109a02258439808960d360225841280896125202258353808960d42022583b78089603aa02258434808960d6e0225834c8089609c20225803f808960d7e0225840d80896018202258365808960d220225836b808960d1202258370808960d0202258376808960cf20225837b808960ce202258378808960cce0225802b808960cbe022580318089600ca022580338089600f20225843b80896004e0225803980896038e0225800d808960cae022584448089600820225815981422042b082f010ac1bf4042b03e3010ac0b24042b0725010ac1abc042b0429010ac2074042b0727010ac1c7c042b071d010ac1c6c042b0717010ac1b7c042b078f010ac1fbc042b01dd010ac1dfc042b0781010ac2084042b04b9010ac18bc042b007b010ac0304042b) (ReplayFast.packedGroup 0 0x5f80018017e0012005f81f88017e12ba005f82148017e103a))))
def a3 : List (Nat × Nat) := [(1,0x6782800bc04e017007c01e005), (47,0x19e0bf05001b80bc04e010007c01e005), (130,0x3ac1b60c8048823410c084), (161,0x25707503981b6005), (162,0xea073036c1440910468218038005), (163,0x3941ac0d1067828012206e03581780b004e02080b4040005), (198,0xea073036c1900910468218038005), (204,0x7703841b60cf065024411c04e)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x698464801a60cca0069840d801a60cde00698348801a60cee00698344801a60cfe00698340801a60d0e0069833c801a60d1e00698338801a6103200698333801a610460069832e801a60d9200698329801a60daa00698324801a60dc60069831e801a60dda0069837b801a60de20069802b801a6027e00698030801a600d2021580178085607c202158498808560036021580c6808560c66021581a3808b20303071700c0c22040303061d00c0c1c4c030307b900c0c18840303062500c0c18b40303063700c0c190c0303072500c0c1eac030306af00c0c1edc0303072700c0c1c54030307df00c0c1fb40303010500c0c1b7c0303078f00c0c192c0303082500c0c19440303065b00c0c19940303066f00c0c19dc0303067f00c0c05840303072f00c0c1c040303082f00c0c1bf4030306f500c0c1bbc030306e700c0c1b5c030306cb00c0c1afc030306b700c0c1a9c030308c900c0c206c0303069100c0c1a240303068b00c0c1a040303067900c0c19c40303066700c0c19a40303065d00c0c19840303065500c0c19140303063b00c0c057c0303016f00c0c1a0c030303b700c0c087c030302650152405be0182016f838f805be0e36016f800d805be00aa016f8474805be00ce006280b0c1c5c02c3088100b0c187402c3071300b0c1ee402c3062100b0c189402c3062d00b0c18dc02c3064300b0c1c5402c307ed00b0c192c02c3065100b0c196c02c3066500b0c19bc02c3067700b0c19fc02c307df00b0c21e402c306db00b0c1b3c02c3074b00b0c1c9402c307ab00b0c1abc02c307b100b0c1aec02c308a900b0c1b1402c3075b00b0c1d7402c304e300b0c1adc02c306a700b0c232402c3081b00b0c1a4402c3068900b0c1a2c02c3068100b0c19e402c3067100b0c199c02c3065d00b0c195402c3064500b0c18ec02c3015f00b0c030402c3016100b7c1a0c02df03b700b7c087c02df02650152405860e3e0161838d8058607fa0161802a8058601620161805a8018a02bf063300afc0d1c02bf02170116401de122e00778423801de084200778142801de0506007781f9801de0e2e00778212801de084600778179801de05ca00778493801de05e200778440801de0c3a00778389801de0f7200778310801de0c4a00778316801de0c6e00778321801de0e4a007783d5801de0d5e0077838a801de0e2200778421801de0286007783ef801de0fda00778082801de10f200778325801de104a0077836d801de0ca200778367801de0cb600778362801de0cca0077835b801de0cde00778353801de0cee00778464801de0cfe0077840d801de0d2200778344801de0d1600778340801de0cf200778338801de0cce00778334801de0cbe00778330801de0cae0077803b8057e07da015f802a8057e03a2015f810f81a0a0113004b0044c2574011304290044c2074011307b70044c1c94011307ab0044c1abc011307130044c1ee4011306210044c014c011300030044c051c0113005f0044c0024011303f10044c245c011308470044c10840113041f0044c1c84011304230044c1094011302e50044c1a4c011302f10044c0bcc011307b10044c0f6c011307270044c1c8c0113071f0044c1c740113071b0044c1c64011307170044c07ac011301e90044c04140113018d0044c2144011301430044c0f8c011306e50044c210c011306bb0044c1b6c011306e90044c1cbc0113073f0044c1ce4011306cf0044c1c04011306c30044c20bc011306b90044c1bf4011306ab0044c08540113078b0044c1f8c011307f50044c2134011308730044c1a6c011308250044c196c011306a70044c1a84011301d50044c1994011306b70044c1a64011304e10044c19bc011306bf0044c206c0113007b0044c0304011306cb0044c1a44011306d70044c1a24011306e10044c1a04011306ed0044c19e40113067b0044c1bdc011306710044c1bc4011306670044c015c0113065f0044c018c011300650044c019c0113006b0044c01e4011300930044c03cc011308770044c008c011300270044c01cc011301c70044c006c011306570044c2224011300410044c14240113083d0044c0fdc011300a30044c2254011300eb0044c01240113008900afc224c02bf016f00afc060402bf016100af408560f6e021583d88085602860215835d808560e5e0215838080856105e0215837e8085608520215840e8085608460215839e8085607c602158392808560f5602158357808560e4e0215838f808560e3a0215838d808560e2e0215836f808560f1e021583f78085603ba021583bf808560f0202158410808560972021583178085600f602158060808560c7202158322808560c9e0215832d808560cca02158337808560cee0215833f808560d0e0215834780856103202158411808560d920215836a808560dc60215841b808560dda0215837d808560dee02158381808560de2021583838085600ae021583858085600c60215841a8085600ce021580cb80856004e021581f08085600360215844480856103e0215820b80856076a021580c381c32028f091700a3c211c028f042100a3c107c028f072100a3c10a4028f081d00a3c108c028f042500a3c0b94028f069300a3c0bc4028f02f300a3c1c94028f07ab00a3c1abc028f07b900a3c1edc028f07b100a3c1c8c028f071700a3c100c028f031f00a3c0ca4028f032700a3c1a6c028f078f00a3c2194028f052f00a3c1f7c028f07e300a3c2134028f087500a3c14dc028f087300a3c01fc028f01bf00a3c050c028f082500a3c196c028f06ab00a3c1c04028f06a700a3c210c028f06bb00a3c1a84028f082f00a3c1adc028f06e900a3c1ce4028f069900a3c1bf4028f06bf00a3c0484028f081b00a3c1b2c028f015d00a3c1a44028f06d700a3c0534028f068900a3c1b84028f068100a3c20dc028f06ed00a3c19e4028f06fb00a3c1bdc028f067100a3c1c0c028f06f100a3c19a4028f070700a3c051c042b013d010ac20cc042b0661010ac1c24042b0283010ac0abc1091) (ReplayFast.packedGroup 4 0x4783908011e0846004782128011e05ca004783498011e05e2004781798011e0f62004781ed8011e0e460047838f8011e0e360047802f8011e0112004781f98011e05be004781698011e050e004781418011e050a0047803b8011e0dd2004780c08011e10a2004780a18011e0dca0047835d8011e0db6004783978011e0d9e004783808011e0d86004784178011e0d720047837e8011e0d56004780348011e0f16004784268011e10e6004784378011e09c2004782698011e0d360047832d8011e0d4e004783508011e0cca0047835b8011e0d32004783378011e0d7e0047840d8011e0d96004783488011e0dae004783448011e0dc2004783408011e106e004783768011e0cf60047837d8011e0dee004783818011e0de2004783838011e00ae0047809f8011e0e16004784198011e00c20047841a8011e00f2004780798011e02b2004780398011e0082004782848011e0372004780a78011e008e021580758085601720215805e80856107a088880dcc06fc037301b500dcc06e4042b088b010ac21b40e19006983db801a60f62006980a1801a60d7600698397801a60e0200698417801a60dfa00698211801a60e7e00698428801a607ca00698392801a60f5600698357801a60e4e0069838f801a60e360069838b801a60dbe006983c7801a60fde00698373801a6104200698262801a609720069836b801a60c5e00698365801a60c720069835f801a60c8a0069835b801a60c9e00698353801a60cb6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4784ae8011e08520047840e8011e0096004783db8011e0e4a004783d58011e0d5e004783898011e0f72004783108011e00a60047848b8011e108e004782108011e083e) (ReplayFast.packedGroup 0 0x11e0006004780048011e07e2))))
def a4 : List (Nat × Nat) := [(35,0xcf05001b80bc04e010007c01e005), (52,0x2670e383c01d40e6072036c1900be05e02b0140091043017807c030017808003e005), (59,0x71c1b60cf058824411c06e03380f805e005), (163,0x36c1a20cf05002440dc05e02700bc040005), (175,0x10e036c19a0bc050023011601c), (176,0xeb06d833417c0bc056028011808b033015809c04101f00c005e005), (183,0x15804101d80c005e02d010007c03a005), (192,0x99c1d60db06402f81780ac050024410c066027010407c030017808003e005)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x630030c222c00c300670030c00f41291004781ed8011e12ba004783888011e0e1e004780018011e000a004780998011e0e4e0047838a8011e08520047840e8011e0846004780258011e0e6e004780838011e0206004783908011e01ee004783948011e0e5e004783a48011e124a004781af8011e0f6e004783928011e0f56004783578011e0e26004783dc8011e0c42004780298011e122e004784238011e08420047838b8011e084a004781798011e05ca004784938011e05e2004780238018600c200698207801a602920069818c801a6063e00698194801a610de078e8030c0f6c00c3004b0030c10a400c3081d0030c109400c304230030c0bcc00c302f10030c245c00c308470030c108400c300030030c249400c3095d0030c1c4400c3070f0030c001400c301330030c0d7c00c307370030c041c00c301030030c011c00c307270030c1c5400c307210030c03dc00c307290030c1cbc00c307490030c1d2c00c3073d0030c107c00c307b90030c1c5c00c300610034c03a400d300d90034c037c00d300690037c1f8c00df07f50037c1fdc00df08250037c086c00df02390037c08dc00df02070037c0b1400df02b70037c142400df053d0037c222400df01890037c05ec00df00590037c067c00df00b10037c0fd400df00870037c20e40a01006984ae801a608520069840e801a60f6e00698392801a60f5600698357801a60e26006983dc801a60c4200698029801a6122e00698423801a608420069820f801a6084600698212801a605e200698172801a605e6006981ed801a60e2e006983c7801a60fde0069818f801a603d6006980c6801a60f4a0069801e801a6007600698445801a608d6006981b6801a606de0069819d801a607a2006981ec801a607aa083a8030c0f6c00c3004b0030c10a400c3081d0030c109400c304230030c0bcc00c302f10030c245c00c308470030c108400c300030030c249400c3095d0030c1c4400c3070f0030c001400c301330030c0d7c00c307370030c041c00c301030030c011c00c303f10030c1c9c00c307150030c1c8400c300f70030c1ca400c3072f0030c1d2400c3073d0030c1edc00c307250030c1eac00c306af0030c1c4c00c307b90030c188400c300530030c107c00c307170030c0b9400c309270030c051c00c301eb0030c0c6400c300610034c1f8c00d308250034c086c00d302370034c0b4400d302c50495401860e96006180c6801860f6e006183d5801860e6e0061838f801860e360061838b801860f1e006183f7801860f4a006180ee8018609720061803d8018600ae006180608018600c60061803380186032e006184a480186046e006181a08018608020061816280186082e006180c38131a008f07b90023c1edc008f07170023c23ac008f08af0023c08dc008f021b04124000e12ba000382148000e103a000380258000e0f6e000383928000e0f56000383578000e0e26000383dc8000e0c42000380298000e122e000384238000e08420003820f8000e0e2e000382128000e0846000381798000e05ca000384938000e05e2000383d88000e07b6000380018011e00120047802380186081e00618037801860e9e006180cc801860dd200618030801a6059a00698169801a6050e00698141801a60112006980a1801a611160069835d801a6007200698397801a600d2014f83808053e10e6014f84378053e105e014f83538053e0292014f837e8053e0d6e014f83788053e0d7e014f837b8053e0d96014f83768053e0dc206d68044c06040113003500444018608520061840e801860846006182128018605e2006183a7801860dd20061803780186081e006184ae801860f6e00618392801860f5600618357801860e26006183dc801860c42006180298018605ca00618179801860f62006181ed801860e2e0061802f8018602860061835d801860e5e0061838080186105e0061837e8018600c2014f84398053e0d4e014f835b8053e0d7e014f83658053e0dae014f83708053e106e014f83768053e0dfe014f837b8053e0de2014f80a48053e0df2014f81948229a00c309170030c211c00c3041f0030c0f6c00c307170030c10a400c3081d0030c109400c304230030c0bcc00c302e50030c249c00c3095d0030c1edc00c307250030c1eac00c306af0030c1c4c00c307b90030c188400c300530030c066400c3005f0030c222c00c300390030c108400c302f10030c1e3c00c307ef0030c0c7c00c3077f0030c1e0400c301eb0030c0c6400c3018d0030c077400c307d90030c1f5c00c304b90030c05bc00c308890030c0a8c00c302c9040f4011e0006004780048011e12ba004782148011e103a004780258011e0f6e004783928011e0f56004783578011e0e26004783dc8011e0c42004780298011e122e004784238011e08420047820f8011e0846004782128011e05e2004781728011e05e6004781ed8011e0e2e004780238018601ca0061801c80186006a006180308053e05be014f81668053e05a6014f81418053e00ee014f83748053e0112014f84458053e06a6014f81938053e06da014f84968053e068a014f824981e3a011307170044c22040113061d0044c1c4c011307b90044c1884011306250044c18b4011307250044c1eac011306af0044c1edc011307270044c1c54011307df0044c1fb4011301050044c1b7c0113078f0044c192c011308250044c057c011301610044c18ec0113072f0044c1914011307010044c19540113082f0044c1974011306fd0044c199c011306f50044c19c4011306ef0044c19e4011306e70044c1a04011306d70044c1a24011306cb0044c1a44011306bf0044c206c011306b70044c1a9c1191006184ae8018608520061840e801860f6e00618392801860f5600618357801860e26006183dc801860c4200618029801860846006182128018605e2006181728018605e6006181ed801860e2e0061802f801861116006180c680186064e01ea802fc1eac00bf07df002fc041400bf078f002fc0c7c03d5) (ReplayFast.packedGroup 3 0x4290001c20740007004b0001c1edc000707250001c1eac000706af0001c1c4c000707b90001c1884000700530001c245c000708470001c10840007041f0001c1094000704230001c0bcc000707170001c22040007061d0001c18940007062d0001c18dc000706430001c1cdc000703db0001c1c9c000707210001c1c7c0007071b0001c1c54000707110001c1c3c000700030002c0014008f09250023c03dc008f01070023c04cc008f035f0023c040c008f07290023c1cbc008f07490023c1d2c008f00470030c0fcc00c302df0030c0b3400c3027f0030c0a0c00c302370030c255c00c309150030c1f5400c3021b0030c24bc00c308250030c02ec00c300590030c1f8c00c304b90030c253400c3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x58316800160c6e00058321800160e4a000583d5800160d5e000583db800160f620005838e800160e360005838c80016122a0005845780016104a000584ad8001612220005835d800161116000583f7800160e7e0005839c8001609260005843b8001610b2000580148001609c2000580608001600460005820380016023a089c8001c25740007) (ReplayFast.packedGroup 1 0x5848b80016108e0005820f8001608520005840e800160846000582128001605e200058179800160e2e00058440800160c3a00058389800160f7200058310800160c4a))))
def a5 : List (Nat × Nat) := [(1,0x19e0a002f013801e005), (2,0x4001c00db06782f81780b004e026012208e02700b8040005), (47,0x3ac1b60cf06402c01400910470218108010)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f801a801be0012006f80b7801be00e6006f8286801be0082006f8282801be052e006f81fa801be0512006f827e801be0146008c8002c000c000b04c10002c012c000b07b90002c1c5c000b04290002c2074000b04230002c1094000b07b10002c2364000b06bb0002c21ec000b07b70002c147c000b07010002c20bc000b06fd0002c1bd4000b07270002c146c000b06df0002c1c94000b07ab0002c1abc000b06a30002c2204000b061d0002c1c4c000b06210002c1894000b062d0002c18dc000b06430002c1c54000b064b0002c1944000b065b0002c1994000b066f0002c19dc000b067f0002c1a1c000b068f0002c2064000b087f0002c1aa4000b06b70002c1afc000b06cb0002c1b5c000b06e70002c1bbc000b06e90002c0be4000b08250002c0ba4000b078f0002c0bfc000b04270002c211c000b04210002c107c000b095d0002c1104000b01d70002c1bac000b06f70002c1f94000b06f10002c2004000b07fb0002c21e4000b06db0002c1b3c000b06c30002c1ae4000b06ad0002c2324000b081b0002c1a44000b06890002c1a04000b06790002c19c4000b06670002c1974000b06550002c1914000b063b0002c19cc000b07390002c1cfc000b03db0002c07ac000b01ef0002c100c000b032b0002c0cb4000b079f0002c1e84000b05190002c1474000b01bf0002c001400df088d0037c086c00df00610037c01fc00df01490037c01bc00eb003d003ac00fc00eb048f003ac057c00eb0477003ac08c400eb02c9003ac08240475006f828e801be0a32006f8260801be0a36006f838f801be0e32006f838b801be0242006f8093801be02ba006f843e801be0296006f80a6801be038e006f809f801be027a006f8267801be09ba006f8292801be0272006f8157801be0a46006f8136801be07a6006f8150801be048a006f81c980ea200c3066b0030c0b04113d00058260800160f720005838b8001608520005840e80016084600058212800160f620005846c800160d760005843d800160f6e0005828f800160e0200058417800160dfa0005837a800160e4e0005828d800160dbe00058392800160f5600058357800160d4600058440800160c3a00058389800160c4200058312800160c5a0005831b800160c860005838a800160c9600058328800160cb600058332800160cde0005833b800160cfe00058343800160d1e0005840c8001610fe00058354800160d6e0005835f800160d960005836b800160dce00058377800160dd20005817c80016104a00058174800160f1e0005817f80016084e0005842380016083e0005828c800160a3a000580df800160842000580eb800160dd60005837b800160fca00058378800160e720005839e800160e7e0005838c8001600720005809080016024e000580958001602ba000580d38001610fa000580e380016099e0005804280016000a006180a48018602960061803a80186029a0061809c80186027e0061809e801860a460061826e801860a4a006181e780186075a0061815780ef2000b03e50002c1304000b07b90002c1c5c000b04290002c2074000b04230002c1094000b07b10002c2364000b06bb0002c21ec000b07b70002c147c000b07010002c20bc000b06fd0002c1bd4000b07270002c146c000b06df0002c1c94000b07ab0002c1abc000b06a30002c2204000b061d0002c1c4c000b06210002c1894000b062d0002c18dc000b06430002c1c54000b064b0002c1944000b065b0002c1994000b066f0002c19dc000b067f0002c1a1c000b068f0002c2064000b087f0002c1aa4000b06b70002c1afc000b06cb0002c1b5c000b06e70002c1bbc000b06e90002c0be4000b08250002c0ba4000b078f0002c0bfc000b04270002c211c000b04210002c107c000b08790002c1b6c000b06cf0002c1b0c000b06b90002c1ab4000b08c90002c206c000b06910002c1a24000b06810002c19e4000b06710002c199c000b065d0002c1954000b06450002c18ec000b06730002c1cfc000b066b0002c227c000b04010002c0b24000b02b50002c00bc000b015f0002c006c0a19000383898000e0096000383dc8000e0c42000383928000e0f56000383578000e0f6e000383d88000e08520003840e8000e084a000382118000e12ba000381ed8000e0e3a0003838c8000e05ca000381788000e122e000384238000e083e000382108000e00a6000380018001607ce0005817080016059e0005816a8001605b20005816e80016047e000581208001604860005811e80016124a0005800280186001200618030801be0fbe006f8249801be08f6006f8297801be0286006f835d801be0e7e006f839c801be002e006f819f801be024e006f844d801be037a006f8092801be080e006f808e8227200c309170030c211c00c3041f0030c108c00c304250030c0bc400c302e50030c0bcc00c307250030c1eac00c306af0030c1edc00c307b10030c1c9c00c3071d0030c1c6400c307170030c21e400c306df0030c1e3c00c306db0030c01a400c306b70030c1a9c00c308c90030c206c00c306910030c018400df01430037c1fbc00df06bb0037c120c00df046b0037c1cfc00df07390037c005c00df00310037c00bc00df03e10037c006c1261006183dc801860e2e006183f680186020a0061841280186008e00608034c1b3c00d304230034c109400d302f10034c1afc00d306c50034c1b2c00d306d10034c210c00d306d70034c214c00d306e90034c1b9c00d307010034c1bbc00d3082f0034c1bf40de90061838b8018611020061830e801860e26006183dc801860c4200618312801860c5a0061831b801860c860061838a801860fda00618325801860ca20061832d801860cca00618337801860cee0061833f801860d1200618345801860d020061833c801860ce200618333801860cd20061832e801860caa00618322801860c7600618319801860cc20061803d8018602de0061834180186076e0061810f8018604ca02a48023c0fbc008f03790023c097404dd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x7170002c10a4000b081d0002c108c000b04250002c1ec4000b08d90002c1aec000b087b0002c1edc000b051f0002c1c04000b082f0002c1bf4000b06f50002c1c9c000b051b0002c1b7c000b07250002c1eac000b06af0002c1a8c000b08810002c1874000b07130002c1884000b06250002c18b4000b06370002c190c000b07150002c192c000b06510002c196c000b06650002c19bc000b06770002c19fc000b06870002c1a3c000b08190002c21fc000b06a90002c1adc000b06bf0002c1b2c000b06d70002c1b9c000b06ef0002c1ba4000b02f90002c2094000b02e90002c1e3c000b02ff0002c109c000b08470002c1084000b041f0002c2574000b04410002c075c000b06eb0002c1bdc000b07e50002c1bc4000b08010002c200c000b08790002c1b6c000b06cf0002c1b0c000b06b90002c1ab4000b08c90002c206c000b06910002c1a24000b06810002c19e4000b06710002c199c000b065d0002c1954000b06450002c18ec000b073d0002c0f6c000b071f0002c1c6c000b0005002bc0fcc00af02cd002bc0b4c00af02d7002bc09fc00af0287002bc0a0c00af0285002bc057c00af04eb002bc147400af04dd002bc133c00af0149002bc015c00df00c10037c018c00df01970037c01bc00eb088d003ac086c00eb0237003ac0d5400eb0361003ac146400eb0527003ac06fc00eb00d100c4401be0e3e006f838d801be09ba006f8060801be00c6006f8049801be00f2006f8275801be0e3a) (ReplayFast.packedGroup 0 0xb00030002c1304000b004b0002c1ee4000b))))
def a6 : List (Nat × Nat) := [(1,0xcf02f013801e005), (2,0xa002f013801e005), (35,0x3ac19a0bc05802b411808b), (48,0x117039c18e0c1058027c11c02e), (52,0xde06c7132871c1e40cf)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x713003ac10ac00eb0621003ac1c5c00eb0881003ac186c00eb061f003ac189c00eb062f003ac18e400eb0645003ac195400eb065d003ac199c00eb0671003ac19e400eb0681003ac1a2400eb0691003ac206c00eb08c9003ac1a9c00eb06b7003ac1afc00eb06cb003ac1b5c00eb06e7003ac1bbc00eb06e9003ac05a400eb08ad003ac1cd400eb071f003ac1c7400eb0123003ac048400eb011b003ac046400eb0405003ac10bc00eb0451003ac234c00eb02ed003ac0cbc00eb03a1003ac105400eb03a3003ac104400eb0393003ac10ec00eb009d003ac021c0115006f821e801be07ba006f80fc801be012a006f8050810b2009700030025c04040097095d0025c10c4009708830025c1084009702c50025c114c009704010025c0adc0097043f0025c111c009708790025c1b6c009707250025c110c009706af0025c1c54009704330025c192c009707130025c10ac009706210025c1c5c009708810025c186c0097061f0025c189c0097062f0025c18e4009706450025c19540097065d0025c199c009706710025c19e4009706810025c1a24009706910025c206c009708c90025c1a9c009706b70025c1afc009706d10025c1b1c0097017d0025c061c009701a50025c0674009702bd0025c10f40097041f0025c0b440097005b0025c22b4009700fd0025c0f6c0097094f0025c25340097042d0025c101c009700a10025c0454009700950025c0f84009703dd011c400160e4e000584ae80016088e0005836f800160e4a00058221800160d5e0005838a80016086600058325800160e2600058215800160c420005838b8001611020005830d800160c3e00058313800160c5e0005831c800160c8a0005832a800160cba00058333800160ce20005833c800160d0200058344800160d220005840d80016119200058353800160d6e0005835f800160d960005836b800160dce0005822680016000600058441800160842000581ed800160872000580028012e0862004b84568012e0582004b80048012e127a004b81c482142000b095d0002c10e4000b044d0002c112c000b07010002c20bc000b06fd0002c1c9c000b04470002c1b7c000b07250002c110c000b06af0002c1c54000b04330002c192c000b07130002c10ac000b06210002c1c5c000b08810002c186c000b061f0002c189c000b062f0002c18e4000b06450002c1954000b065d0002c199c000b06710002c19e4000b06810002c1a24000b06910002c206c000b08c90002c1a9c000b06b70002c1afc000b06cb0002c1b5c000b06e70002c1bac000b06f70002c000c000b01010002c03ec000b08830002c1084000b041f0002c0f6c000b071f0002c1c6c000b00050025c0024009708510025c1bc4009703890025c22c4009708a50025c09cc009702750025c2094009704350025c093c009703ed0025c095c0097025f0025c10f4009704370025c10fc009700cd0025c02e4009700810025c00840097017f0025c018c009700b500564002612ba0009821c800260856000982198002608420009820f8002607b60009838f800260e360009838c800260e2e000981c28002611b6000984518002604e60009813a80026104a0009821a8002607d2000981268002607da0009812c8002604c20009821e80026086e0009821f80026013e0009805c800260102000980318002600d6004c8002c111c000b04430002c1c5c000b04010002c0b2c000b02d10002c0b0c000b02b50002c0aec000b04530002c10fc000b043d0002c0084000b00090002c0014009700390025c00dc009704450025c253c0859000982298002602fa0009822680026089600098380800260e4e00098223800260dbe0009839280026088600098357800260e2a00098219800260c960009838980026085600098310800260e2e00098440800260c360009830f800260c4e00098317800260c7200098322800260caa0009832e800260cce00098338800260cf200098340800260d120009834880026103600098464800260d4e0009835b800260d7e00098365800260dae00098373800260dd600098379800260df600098381800260e0e0009838580026106a0009841880026105e0009837e800260dea000983778002611ae000980c58002602d2000980b280026036a000980db800260dd2000983828002612760009822480026088a000981b880026064a038e8002c0f94000b04470002c110c000b07170002c0644000b01930002c066c000b01a70002c23a4000b002f0002c10bc000b03dd0002c002c000b042d0002c253c000b04450002c06dc000b01210002c1014000b020f0002c07c4000b043b0002c02dc000b009d0002c021c1129000384ae8000e07b60003838b8000e11020003830e8000e0e4e000383928000e0e3e0003838d8000e0e320003838a8000e0e26000383888000e08520003840e8000e0846000382128000e0096000383d58000e0f62000383db8000e0f72000383578000e0c42000383128000e0c5a0003831b8000e0c8600038001800160d460005828d80016098200058220800160a3e0005846c8001610f20005836f800160c9600058380800160d760005836d800160ca200058417800160e7e0005843d800160e7200058367800160cb60005837e800160d8600058332800160dea0005835c800160cde00058356800160cee00058464800160cfe0005840d800160d0e00058348800160d1e00058344800161032000583408001610fe0005833c800160d5200058339800160d6e0005835f800160d960005836b800160dce00058377800160dd2000581748001605f2000583ff800161006000583c780016104a0005817f8001603ae0005821380016108e0005820f800160842000580028002607ce000981678002605ba0009811f8002604820009811e80026091e0009843e80026094a000980188002600ca0009802b800260012006f8017801be07c2006f800d801be03a2006f8286801be07da006f812d801be09ba006f803d801be01820062802bc09cc0cd5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4582238011610f20045836d801160e4a00458221801160d5e0045838a80116086600458325801160e2600458215801160c420045838b8011611020045830d801160c3e00458313801160c5e0045831c801160c8a0045832a801160cba00458333801160ce20045833c801160d0200458344801160d220045840d80116119200458353801160d6e0045835f801160da20045836380116058a004582298011602fa0045815e80116087a0045820f8011605a200458165801160592004582008011600b60045845680116089a00458225801160e0200458393801160dbe00458365801160dae00458373801160dd600458379801160df60045838180116106200458417801160dfa0045837a801160dde0045807f8011601fa004580808011601f6004581ed801160fde0045837480116008a004b80b48012e030e004b80cd8012e033a004b80cf8012e034a004b80d38012e0352004b80d78012e026a004b82058012e0096006f8222801be036e006f8037801d604720075803a801e607c20079806f801e601c20079808a801e6015a00798057801e6080e0079808c801e6023e0079802a801e6010e00798228801e6086e0079821d801e606ee007981dd801e60822007981c9801e602ea0704803ac114c00eb0445003ac06dc00eb043d003ac113400eb044b003ac1c0400eb082f003ac1bf400eb06f5003ac1c9c00eb0447003ac1b7c00eb0725003ac110c00eb06af003ac1c5400eb0433003ac192c00eb) (ReplayFast.packedGroup 0 0x4584ae80116000600458000801160862004584418011608420045815b80116087e))))
def a7 : List (Nat × Nat) := [(1,0x2f013801e005), (2,0x1ae0cf058028012005e02d80b801e005), (4,0x1c1075833c17c0b004800b801e005), (34,0x1cc0da06782fc14009002f00bc01e005), (43,0x8b81dc0be058029811c02e)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6a50046c01e4011b08cd0046c022c011b078f0046c0c8c011b01eb0046c07a4011b01d30046c0764011b01cb0046c0724011b08250046c115c011b04550046c23b4011b00b90046c0204011b009f0046c002c011b00eb0046c03b40031008b818f8022e03b601ea8044c1c5c011308810044c1874011306230044c18ac011306350044c1904011307150044c23440113064b0044c1934011306590044c198c0113066d0044c19d40113067d0044c1a140113068d0044c205c011308c70044c0f94011307230044c1c84011307850044c1e24011307af0044c1a4c0113069b0044c1a540113069d0044c1a94011300790044c247c011300750044c0f8404410079845b801e61142007980db801e600360079805d801e611d20079844c801e60252007980c8801e6128e0120803ac1f1400eb07c1003ac233400eb01d301154010e0006004384418010e0842004384708010e056a004384638010e11c6004384688010e083e004381688010e000a004384ae8010e07b60043838e8010e0e320043838b8010e064e004380f58010e03d2004380228010e00de00438021801d6062e00758477801d60f760075803a801e60396007980e2801e60392007980bb801e6104a00798476801e6013e007980e9801e600160079800c801e6119a00798014801e6003608e8803ac238400eb08d1003ac0f6c00eb0717003ac1e3c00eb095f003ac259c00eb01dd003ac1dac00eb0277003ac0fb404cd004383928010e0d5e004383938010e0dbe004380018010e1106004382108010e056a004384638010e05860043845b8010e07f20043838a8010e11a2004383258010e0802004380808010e083e0043838e8010e0e320043838b8010e0e1e004383f58010e070a004383de8010e0ec2004382308010e0c2e004383808010e0c32004384178010e1186004383168010e0c6e004383218010e0ca20043832d8010e0cca004383378010e0cee0043833f8010e0d0e004383478010e10320043843f8010e0d4a004383598010e0d7a0043803a8010e0d8e0043847a8010e0d9a004380088010e02d60043836b8010e120a004383738010e0dd2004383758010e0de60043837f8010e00f2004383c78010e0396004380e48010e08aa004384768010e00860089804f8022600320089804c8025200f308b7003cc0f9400f301db003cc23e400f308cd003cc06d400f3001b003cc23a400f3019100c4401d60e4a00758357801d60e2a00758468801d60c9600758387801d60f7a007583b0801d60c2e0075830c801d6118600758316801d60c6e00758321801d60ca20075832d801d60cca00758337801d60cee0075833f801d60d0e00758347801d610320075843f801d60d4a00758359801d608c200758001801d6110600758210801d6056a00758463801d605860075845b801d607ca00758200801d601fa00758080801d6083e00758396801d602fa00758010801d60d7600758360801d60d960075836b801d6120a00758374801d602d2007580c3801d612ca007580c9801d6039200758017801d6001608ec8037c011400df094d0037c24d400df07a50037c1e5c0f1d00458204801160f7e004583e080da2000b00030002c220c000b041f0002c2574000b03db0002c1c5c000b08810002c1c94000b071d0002c1c64000b07150002c1c4c000b04330002c186c000b04430002c111c000b042b0002c016c000b064b0002c187c000b06af0002c21e4000b06210002c189c000b06db0002c18bc000b06390002c1914000b06550002c1974000b06670002c19c4000b06790002c1a04000b06890002c1a44000b081b0002c2324000b06a70002c1adc000b06bf0002c1b44000b06c70002c0014008b00010022c10c4008b08ad0022c011400df02350037c08dc00df03dd0037c080400df02030037c07e400df03e10037c234c00df08250037c10f400df042d0037c10bc00df02190037c028400df003b0037c10fc00df00190037c00a411d1004584ae8011600b6004580018011600020045821880116115a004582268011608960045838080116105e0045837e801160e4e00458223801160dbe0045839280116088600458357801160e2a00458219801160c960045838980116085600458310801160e2e00458440801160c360045830f801160c4e00458317801160c7200458322801160caa0045832e801160cce00458338801160cf200458340801160d120045834880116103600458464801160d4e0045835b801160d7e00458365801160dae00458373801160dd60045837b8011610f20045836d801160da2004583638011601fa004580808011601f6004584418011608420045820f8011607b6004582008011605920045816880116058a0045815e80116056e0045822980116087a0045821f8011602fa00458022801be0fca006f8378801be0772006f802c801be00de00758074801d601be007580c5801d6033e00758056801d607c20075800f801d6047200758217801d603f200758216801d6007e00758222801d6120600758025801d6069a078e8037c113400df044b0037c1c0400df082f0037c1bf400df07270037c111c00df06df0037c1c9400df04430037c1abc00df07150037c10cc00df064b0037c1c4c00df042b0037c188400df07170037c220400df061b0037c187c00df06270037c18bc00df06390037c191400df06550037c197400df06670037c19c400df06790037c1a0400df06890037c1a4400df081b0037c232400df06a70037c1adc00df06bf0037c1b2c00df06d70037c1b9c00df06eb0037c1bdc00df06f10037c114c00df006f003ac111400eb01b7003ac062c00eb01a7003ac06ac00eb0123003ac04ec00eb0407003ac046400eb040d003ac0ef408a1006f8229801be088e006f8221801be0e3a006f838c801be0e2e006f84a7801be129a006f8216801be0142006f8025801be0f1e006f818e801be0696006f849a801be08a2006f8202801be0366006f8009801be031e018a8025c1024009703310025c0c8406d5) (ReplayFast.packedGroup 3 0x4384408010e0c3a004383898010e0086009380448024e011a009383b08024e0c42009383128024e0c5a0093831b8024e0c86009383288024e0cb6009383328024e0cde0093833b8024e0cfe009383438024e0d1e0093840c8024e10fe009383528024e00f2009384668024e0116009383c78024e038a00938191807a2011b00030046c220c011b041f0046c22dc011b08a10046c06dc011b07150046c2344011b064b0046c0014011b01010046c03ec011b095d0046c0f6c011b071d0046c1c64011b07170046c1c3c011b06170046c1864011b08c30046c18b4011b06370046c190c011b06510046c196c011b06650046c19bc011b06770046c19fc011b06870046c1a3c011b08190046c21fc011b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xaf8450802be11da00af8466802be064e00af8045802be03d200af8022802be0392078e8049c2344012707df0049c1f8411dd004380018010e1106004382108010e11c20043815a8010e118e004381618010e0e2a004384688010e0c96004384718010e083e004381648010e0802004380028010e02020043807d8010e12ba004381ed8010e0e2e) (ReplayFast.packedGroup 1 0x4380018010e11060043820f8010e0842004381688010e000a004384ae8010e07b60043838b8010e012600438021802be007200af801b802be006a))))
def a8 : List (Nat × Nat) := [(2,0x6d033c1600a0048017801e005), (33,0x7303681ac0cf05f82c014005e017007c01e005), (34,0x10007083541a00a0), (37,0x4001c20de06b833c1920a0), (55,0x2000e407083781a00cf0500234112084), (58,0xda06b03541780a0048822c038005), (60,0x1abc1fc0e006d03580dc05e028010407c03b010007c03a005), (68,0xfe07003681ac0d505e02e814009103701780a004101f008003e005), (69,0x6783341600a004e824411c010), (70,0x1fc0e407003681ac0d406782c014008602f00f8076037010007c01e005), (73,0xe607283681ac005)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13580e4804d6039601358412804d60ee2013580e9804d603aa0135808f804d609da0135827d804d608e201358264804d609120135826b804d6036e01358052804d6018201358040804d601d601358076804d601de0135800c804d600560026808fc1004023f071d008fc1c64023f02b5008fc0aec023f0389008fc09dc023f03e9008fc047c026b0475009ac1334026b050f009ac1234026b04db009ac1454026b0503009ac0284026b000b009ac06dc026b00c1009ac0204026b0019009ac03b401d5011f82008047e0266011f806c8047e0036011f805d8047e11d2011f80778047a026703e50099c1c7c026707190099c04ac0267001b0099c23a4026700330099c01440267002f0099c002c0267046f0099c11b4026700810099c027c0099012b838f804ae0e32012b824a804ae090e012b8248804ae08ce012b8242804ae0172012b8040804ae036e012b8050804ae01d6012b807880132024b07170092c1ea4024b00910092c1ed4024b07b30092c1084024b041f0092c04940257078f0095c0b8c025701c50095c0724025701cb0095c04ac026702c30099c0d8c026704bb0099c1fbc026708250099c0e0402670773018d404ae0802012b8210804ae083e012b838b804ae02560133809e804ce104a0133809a804ce0266013f8274804fe056604e68099c0aec0265013d825d804f6056a04be809ac0fe4026b071d009ac1c64026b01d3009ac0754026b0133009ac1224026b04ed009ac135c026b04fb009ac11c4026b04c9009ac06dc026b00c1009ac0284026b000b009ac0204026b0019009ac03b401d5012b8200804ae0842012b820f804ae0e2e012b8095804d6026a013d806c804f601ee013d800d804f60176013d8412804f611d2013d80ea804f601de013d808f804f60576013d8276804f609ae013d827d804f608e2013d8264804f6036e013d8052804f6010200ea809ac0ff4026b03e5009ac1004026b0717009ac0fe4026b02c7009ac04cc026b0825009ac120c026b046b009ac006c026b000b009ac23a4026b00330017404ce0ece013383b8804ce0fde013381c2804ce04ee013381f480942025704010095c10840257041f0095c1c74025707190095c1c5c025701d30095c0764025708250095c11ac025704c30095c12e4025704c70095c03dc025704b70095c02840257000b0095c06dc025700b90095c0204025700190095c03b401d50125838b804960f5201258048804960f6a012583d98049603b6012580eb804960f4a012580ee804960f4e012583ce80496024a012b8161804ae06c6012b825d804ae0fde012b8412804ae0702012b817680c6a024b07b50092c1ecc024b02d10092c0b24024b00af0092c0494025702b50095c12ec025704890095c13b4025704d70095c13ec025707ef0095c06dc025700c10095c22640257011d0095c13e4025703b101de404960f6a012583d9804960e2e0125825f804960a1e0125827480496091a0125826d804960a2a012583f780496104a012580db80496070a01258060804960ed60125844c8049604ee0125808e80496101a012581de8144a015f02d10057c0b24015f04010057c1c5c015f00af0092c0364024b001b0092c02ec024b08e90092c03bc024b00f70092c2094024b01c10092c070c024b011f0092c0aec024b04710092c13b4024b04d70092c13ec024b04c90092c06dc024b00a50092c020401d5011f826c8047e0996011f82398047e0a0e011f82858047e014a011f80408047e036e00ea807bc12ec01ef02bb025e40366091200d9815d8122a015f03e50057c02bc01b3001b006cc02ec01b308e9006cc00cc01b300ef006cc04a401b30191006cc00bc01b3000b006cc036401ef0479007bc11fc01ef01b7007bc221401ef018b007bc047401ef0417007bc0ef408f900d9838b80366038200d980e380366104a00d9825b80366098600d9825c80366098e00d9804f80366010200d980db803aa015f071d0057c1c64015f07170057c120c015f04950057c121c015f04910057c2094015f00b90057c06dc015f01c10057c070c015f04670057c1214015f00a10057c002c015f00810057c0064015f00ed007540246063e0091819181e3a011b00030046c220c011b041f0046c1084011b02d10046c1004011b01010046c2574011b03db0046c1c74011b07190046c1c5c011b03570046c0c9c011b09350046c07ac011b01e90046c1014011b03350046c0ccc011b006f0046c11ec011b05390046c1fc4011b07f30046c13bc011b00a90046c24a4011b02c30046c0aec011b00130046c21ac011b053d0046c1424011b018f0046c06d4011b016500c44010e0006004384418010e083e004382108010e05a2004380028010e12ba004381ed8010e0e2e004384718010e11c2004381618010e056a00438021802360fba008d83f380236011a0091801c80246006e0091801a8024611420091847680246119a00918193802460116009180f480246008a009180e481e3a011b08c70046c22dc011b03f90046c1c54011b08d10046c192c011b03e50046c000c011b08830046c107c011b04210046c0b44011b02cb0046c0b24011b04010046c0014011b01010046c03ec011b095d0046c0f6c011b071d0046c1c64011b07170046c1c3c011b00af0046c1ef4011b07610046c185c011b008d0048c1864012303270048c230c012301eb0048c07a40123062d0048c18dc012306430048c19440123065b0048c19940123066f0048c19dc0123067f0048c1a1c0123068f0048c20640123087f0048c1a9401230091006cc1e3c01b301c9006cc23b401b300a1006cc002c01b30019006cc00c401b30099006cc063c01b3002f006cc008401b308f5006cc05ac01b30187006cc02ac012d009183be802460eee009184688024607ca0091838f802460e2e009180ed8024603ba009184668024608ae0091800d8024611d20091801980246012200d9801780366122600d980058036608b200d9847680366052600d980e38091a015f00890057c0c9c0089) (ReplayFast.packedGroup 4 0x8d8392802360086008d83d4802360d5e008d83d9802360006008d844180236083e008d82108023605a2008d8164802360802008d80028023601fa008d808080236011a011f808f804960fba012583ef8049610e601258277804960a5e01258428804960d4e0125816180496056a01258372804960d6e0125829e804960a220125836d804960d7e012580db804960da2012583638049602fa01258010804960316012580d280496022a01258203804960232089c808fc0014023f0043008fc0234023f07b5008fc1ea4023f0003008fc03f4023f0101008fc03ec023f0883008fc2574023f03db008fc1c5c023f0091008fc07ac023f01e9008fc0494023f07e5008fc0bac023f011f009ac0d8c026b0387009ac0c6c026b0773009ac1e740f35011f83f48047e0802011f80018047e0202011f807d8047e1106011f82108047e083e011f81ed8047e0e3a011f838c8047e0e2e011f809a8047e0f1e011f80ed8047e03ae011f83d28047e03ba011f83d38047e104a011f80578047e0382011f80e18047e023e013f8276804fe09f6013f8238804fe0992013f8244804fe09ae013f8274804fe036e013f8052804fe0182013f8040804fe0566013f8459804fe01d6013f8465804fe01da0018808fc1fa4023f07e5008fc0ad4023f011f009fc0fb404cd013583f4804d6080201358001804d6110601358210804d6083e013581ed804d60e3a0135838d804d60e320135838b804d6038a))
def a9 : List (Nat × Nat) := [(33,0x3681ac0cf05f82c014005e017007c01e005), (70,0x36819e0bf05802800bc02e010007c01e005), (72,0x1c80d4068833c122084), (87,0xfe07603801b80c105f82b0138092048822811206e02f014008203b017008003e005), (108,0x30417e09c01b00b8038005), (123,0x1820bf05180d805c005), (149,0x1fc0e005602a013809802080f80760370130080038005), (153,0x3f81c00ac054027013005e02080f8076037013008003e005), (158,0x1820bf05180e805c005)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12580f48049603d6012583da804960116012580e9804960f1e012580e282092011b008d0092c1f740125008d8001802360086008d80008023611fe008d8468802361106008d820f802360842008d8168802360596008d816480236000a008d84ae8023607b6008d838b80236011a0125845080496024a0131801e804c6007e01318466804c611da01318045804c60262014780e98051e026a014780e48051e0382014783c78051e0f5e0824809ac07a4026b0091009ac1efc026b07c50105404c611a2013184ae804c607b60131838b804c603d6013180f7804c60122013180e0804c60f5e0131803a82092024b00030092c220c024b041f0092c1084024b02d10092c010c024b00010092c23fc024b02c50092c22dc024b07170092c0f6c024b095d0092c0014024b008d0092c2284024b01b70092c1854024b082b0092c184c024b06110092c183c024b02b70092c231c024b02bd0092c237c024b07150092c2344024b064b0092c0b2c024b02c90092c1004024b00ff0092c03f4024b01010092c03ec024b070f0092c158c024b01250098c04d4026301e90098c051c0263013100a4c2334029300bb00a4c2264029308b300a4c101c0293011d00a4c22f4029307bd00a4c1d840293077700a4c1de40293061700a4c1864029308c300a4c18b40293063700a4c190c0293065100a4c196c0293066500a4c19bc0293067700a4c19fc0293068700a4c1a3c0293081900a4c21fc029306a500a4c23d40293016b00a4c24040293031500a4c068c0293010900a4c10140293010f00a4c083c11d901318001804c611060131820f804c601f601318002804c6080201318210804c6059201318168804c6008601318000804c611fe01318162804c6056e0131815e804c611be0131838b804c607b6013184ae804c6011a01318165804c6116e01318450804c6036e0131830a804c6105601318309804c60c2201318307804c60ac601318092804c602020131807e804c601fe0131809a804c603d2013180a3804c6118e01318468804c607c601318045804c603a6013180ec804c60f1e013180e2804c60392013180e5804c6104a01318469804c611da0131822a804c60eee0131822b804c6045e01318050804c600fa0131805c804c6080e01318075804c60262012280a3c22dc028f08a100a3c06dc028f08c700a3c1eb4028f07c100a3c1f0c028f014700a4c2334029300bb00a4c22640293011d00a4c14b4029303bb00a4c0efc0293041700a4c20140771014783d78051e11a20147838f8051e0e360147838b8051e03a6014780ec8051e104a0147826f8051e03820147803d8051e00aa0147805c8051e11da014780318051e014201478079803aa026b071d009ac1c64026b0717009ac0ca4026b030b009ac0c34026b0309009ac0c14026b0091009ac079c026b0529009ac17bc026b0609009ac16fc026b05c7009ac1f14026b0543009ac01fc026b060d009ac153c026b0545009ac1614026b0605009ac1524026b05ff009ac1534026b05f9009ac1554026b05f3009ac156c026b05e9009ac1584026b05e3009ac15a4026b05dd009ac15bc026b05d3009ac15dc026b05cd009ac15fc026b05c3009ac1634026b05bb009ac1644026b05b1009ac165c026b05a7009ac16a4026b059b009ac1674026b00dd02c94049600060125807f8049601fa012580808049611060125821080496083e012584ae8049607b60125838e804960e360125838b804960a8e012580f5804960a96012581948049606160125818680496061201258182804960122012582a6804960a52012582f7804960c12012582df804960b8e012583e28049600fe01258306804960a9e012582c2804960c0a012582aa804960bfe012582ad804960bf2012582b0804960be6012582b4804960bd2012582b7804960bc6012582bb804960bba012582bf804960ba6012582c6804960b9a012582c8804960b86012582cb804960b76012582d8804960b4e012582d4804960b36012582ce8049601ba05928046c0d6c011b03270046c07ac011b006f00f44010e0006004384418010e08420043802180236011a0125825580496058204ee8046c000c011b08830046c1084011b00430046c04d4011b008d0092c1ea4024b041f0092c0b44024b00050092c2574024b03db0092c1c5c024b00910092c07ac024b01e90092c047c024b012500a3c04fc028f02c100a3c13b4028f003d00a3c00fc028f048900a3c11c4028f008b00a3c07240f1d013f84ae804fe07b6013f838b804fe0122013f80f4804fe0952013f801e804fe007e013f8240804fe08d2013f8045804fe0392078e809ac0b14026b02c3024e404960e2e012580018049611060125820f804960842012581688049600860125804680496000a012583d4804960122012581ed8049612ba012580f58049603d20125808f804960f6a0125839a804960e1e0125838880496000e012580838049601f60125809a80496024a013f824e804fe0976013f8456804fe056e013f8412804fe0402013f80e2804fe0472013f83c7804fe07c2013f80ed8088a024b095d0092c0f6c024b07170092c0244024b01e90092c000c024b00fb0092c220c024b04210092c107c024b02c10092c0494027f0497009fc022c027f0825009fc07140f1d01358392804d60e26013580e9804d603aa01358092804d609e601358276804d609f601358244804d609ae01358399804d6036e01358060822ca024b07250092c1c4c024b02c10092c0ad4024b04af0092c12a4024b04b50092c1204024b04a30092c1ccc024b01b70092c02ec1165008d847080236058208fe8021c000c008708830021c107c008704210021c0b44008700050021c010c011b008d0092c00e4024b00370092c00d4024b0125009ac14bc026b047b009ac0d5c026b0327009ac0cd41269012583da804960f52012584ae8049607b60125838b804960122012580f58049603d20125808f8049609860125823c804960922012580e08049603a60824808fc0d5c00dd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x62d002cc18dc00b30643002cc1c9400b306af002cc1ecc00b30043002cc000400b30401002cc040400b30715002cc12a400b304c3002cc1b4c00b30531002cc0b1400b302bd002cc0adc00b3064b002cc1b7400b30701002cc14cc00b30507002cc143c00b30651002cc20bc00b3065b002cc1bf400b30665002cc1bd400b3066f002cc19dc00b3067f002cc1a1c00b3068f002cc206400b3087f002cc1a9400b306b3002cc1af400b306c9002cc1b3400b306d9002cc1b1c00b306e7002cc05f400b306eb002cc1bbc00b306f7002cc049400b30491002cc02ec00b3001f002cc23a400b300b3002cc064400b300ad002cc061c00b300590098c05a4026306f10098c1f940dd1012583d4804960122) (ReplayFast.packedGroup 2 0xb30717002cc000c00b30883002cc107c00b30421002cc0b4400b3008d002cc001400b307a9002cc024400b303db002cc257400b301eb002cc07a400b3011f002cc1c9c00b306df002cc21e400b30881002cc187400b30713002cc1ed400b30621002cc189400b3))))
def a10 : List (Nat × Nat) := [(33,0xda06782fc1600a002f00b801e005), (44,0x3901b40cf05f82c014006002f008001e005), (70,0xda06b033c17e0b0050017801e005), (143,0x2000e4070835c1a00cf0500234112084), (146,0x3901ae0cf058028814009d0488238108010), (154,0x72033c1700b0050026412208e0440210030010), (159,0xe4070035019e0b00500278122041010807801e005)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x41f0046c1c5c011b008b0046c074c011b01d90046c1e3c011b01c50046c0724011b01cb0046c1e5c011b08250046c23b4011b04550046c115c011b00a50046c0204011b005d0046c01bc011b03590046c22dc011b00d300464017608ae005d821080176083e005d838f801760e36005d820e8017607b2005d81ea8017608be005d8232801760282005d8420801760186005d80ac80172011b04550046c0204011b04090046c1c7c011b07190046c1c5c011b006f0046c0da4011b03170046c0d3c011b02730046c1194011b03e90046c06cc011b00c30046c0134011b00f100754010e0812004384688010e07b60043838b8010e0f5e004383df8010e0f82004381b78010e06b60043818b8010e094e004380008010e11c2004381398010e04ea004383b58010e0ee20824800fc0014003f0003000fc03f4003f0101000fc03ec003f0883000fc1084003f041f000fc0f6c003f0725000fc1004003f02c9000fc0b2c003f02d1000fc010c003f0001000fc0234003f07a9000fc1ecc003f06af000fc007c022b07dd008ac1f7c022b07f3008ac1fd4022b0873008ac12ac022b0851008ac1a9c022b08ad008ac0b14022b02b7008ac1b94022b06b7008ac14f4022b0511008ac1b6c022b06bf008ac1b3c022b06d1008ac1b14022b06c7008ac05f4022b03b9008ac045c022b053b008ac06cc022b018b008ac0694022b01a7008ac051c022b052f008ac0464022b0123008ac04540293003f00a4c0f840293047b00a4c07e40471014783f98051e0fe2014783ef8051e0fba014783d98051e064e014784338051e12520856808bc10640781001f80468007e0f52001f80018007e1106001f820f8007e0842001f81688007e000a001f84ae8007e07b6001f838b8007e0122001f80f58007e03d2001f808f8007e003e0117802c8045e007a0117801f8045e0166011782418045e026204668059c2574016703db0059c1c5c016707a90059c0244016701e90059c022c016701250059c1e3c016701c902354016612ba005981ed801660e2e005983d4801660122005980f48016603d60059826180166024a005980988016609220059801d811e2003f0717000fc000c003f0883000fc107c003f0421000fc0b44003f008d000fc0014003f07a9000fc0244003f03db000fc2574003f01eb000fc07a4003f011f000fc21e4003f06db000fc2204003f061d000fc1c4c003f07b5000fc1884003f0625000fc18b4003f0637000fc1c94003f06af000fc010c003f0001000fc03f4003f00fb000fc1c74003f071b000fc1c54003f0059000fc02cc003f0147000fc106c003f02c5000fc0d8c003f02b9000fc18fc003f0497000fc1204003f04a3000fc191c003f064b000fc02ec003f0655000fc1974003f0667000fc19c4003f0679000fc1a04003f0689000fc1a44003f081b000fc2324003f06a7000fc1adc003f06bf000fc1b44003f06c7000fc22cc003f011b000fc007c022f01bd008bc06fc022f0023008bc12c4022f04ad008bc045c0293039500a4c0df40293011500a4c105c0795014780018051e1106014780028051e0086014780008051e011a0147802c8051e01660147838b8051e083e014782108051e05a2014783d48051e0122014781ed8051e12ba014780f58051e03d20147808f8051e0e4e0147836f8051e0e4a014783578051e0f660147807d8051e028e014983f4805260fda0149841080526092e0149824180526098e01498428805260c5e0149815b80526036e01498373805260c720149825f805260dae01498322805260176014983278052611660149832d805260d8e01498332805260d9a01498337805260d7a0149833b805260d660149833f805260d4a014983438052610fe0149840c81a3a028f000300a3c220c028f000500a3c010c028f000100a3c0234028f005900a3c02cc028f056300a3c1c5c028f041f00a3c1084028f02d100a3c1ea4028f009100a3c0f6c028f095d00a3c07ac028f01e900a3c047c028f07b500a3c1004028f071d00a3c04c4028f01f300a3c153c028f055300a3c1564028f055f00a3c159c028f014700a4c2094029301c300a4c1da4029301c500a4c1e3c029301dd00a4c04ac0293007100a4c22b4029302b700a4c08e4029303e101114051e0e2e014780988051e00060147807d8051e0f52014780488051e0ba2014780008051e11060147820f8051e0842014781658051e0592014782008051e01fe0147807e8051e02020147838f8051e0ee6014780eb8051e0ee2014780ea8051e0b8e014783c78051e05c6014780e58051e0b7e014781238051e0ad6014782b88051e0aee014780958051e00e2014784568051e057a0147815b8051e0bde014784138051e0bda014782f38051e0bc2014782ed8051e0b9e014782e28051e0b7a014782da8051e00e6014780368051e0b220147807a8051e0b26014782cd8051e0b56014782ce8051e01820147805d8136a01eb00a1007ac02940995006d82bf801b60b16006d82c6801b60b06006d82c2801b600da057a8039c0fc400e7047f0039c11bc00e704750039c11b400e704730039c06dc00e7007b0039c030400e700550039c027c00e700410039c03ac00e700f50039401c60e3e0071838d801c60e320071825a801c6093200718234801c60936007180db801c600fa00718052801c6018200718075801c601e200718079801c6009a007180388018a025704010095c10840257041f0095c1204025704850095c0af4025702b70095c122c0257048d0095c01040255013183da804c60f52013180e4804c60382013183c7804c603ae08248059c2574016703db0059c1c5c016707a90059c0244016701e90059c07ac016704010059c10840167041f0059c1c7c016707190059c022c016701d90059c04940167078f0059c12e4016704970059c0724016701cb0059c01ec016702c50059c0af4016702b70059c11ac016704b70059c131c016704bd0059c12fc016700a10059c0104016701b70059c02e40167004d0059c03c401d5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x141805d8050608be0141847480506036a014180428050601de00ea808cc23b40233076b008cc10240233071d008cc1c6402330717008cc1e3c023301cd008cc1e94023301dd008cc1e9c02330253008cc092402330369008cc115c02330929008cc237c02330405008cc03040233045f008cc028402330013008cc06d402330083008cc03b401d501158204804560e3e0115838d804560e320115838b804560392011580e3804560f1e0115822a804560f4a011580ee8045606d20115822b80456067601158060804560102011580318045608c60115803580456014e004c8046c2384011b03270046c0f6c011b095d0046c07ac011b01e90046c010c011b08d10046c0404011b00fb0046c220c011b) (ReplayFast.packedGroup 2 0x115806980456119a0115847080456064e01158468804560e360115838b8045600de0115818b8045604e60115813a8045607d2011583b58045607da011583b880456104a0115808a8046611da0119808c805060f06014180e5805060f32014180f08050608aa0141812a8050604d60141805280506118e01418494805060036))))
def a11 : List (Nat × Nat) := [(15,0x6d033c17e0b0050017801e005), (33,0x1c20da06b03541a00cf05f02c014008d044813c01e005), (44,0x7203801ae0cf0580280122060020808401e005), (46,0x1c108083841580930370140060005), (54,0x6f034f05802a805e00f), (56,0x1fc0ac054027813006102080f805e02000f007401e005), (57,0x3f81740b605602a013006e030810407c02f0100074030005), (70,0x7203841b40d606782f81600a004e824409e02e010007c01e005), (89,0x1c80d706782c014009d048806001e005), (122,0x16c0a802080e4032005), (138,0x2000e407083681ac0d406782f81600a004e024411c08d04481fc09e041017008003e005), (139,0x2000fd07d03d01d80bc), (149,0x1c107f038017e0ac054027013002f0100078038005), (152,0x72035c1440990488234112084)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x95d003cc220c00f3041f003cc108400f30043003cc228400f300c5003cc07ac00f300cb003cc238400f308d1003cc1c7400f3071b003cc1c6400f30717003cc01e40227038b0089c09cc022702750089c0fa40227076b0089c0fb4022707710089c2094022707bb0089c044c028308cd00a0c0504028f011900a3c0774028f025900a3c0954028f078f00a3c23bc028f08c700a3c0724028f024f00a3c02ec028f001b00a3c23b4028f08df00a3c03d4028f002700a3c002c028f0029000c4050607ca01418470805060e3a0141838c80506114a014180e3805060492014184868050611da0141846f80506118e01418066805060016014180508050600360141800c805060062002e808cc23340233041f008cc115c023300c1008cc10840233071f008cc1c740233071b008cc1c6402330455008cc020402330063008cc019c0233006b008cc009c02330023008cc01340233001b008cc0474023303fb008cc029c023300a3008cc231c02330465008cc0ab4117d011382108044e083e011384ae8044e07b60113838f8044e0e3a0113838d8044e0e320113838b8044e0116011380ec8044e0f1e0113822b8044e0392011380e58044e11da0113822a8044e014a011380408044e009a011380278044e00d6011380098044e0032011380318044e0226011980058046607fe0119805e804660186011982318046611be0119814f822fa00f303e5003cc000c00f30005003cc007c00f3005d003cc0f6c00f3095d003cc220c00f3041f003cc108400f30043003cc228400f300c5003cc07ac00f300cb003cc238400f300ff003cc03f400f30717003cc0d9c00f30079008cc1d8402330765008cc1eec0233011900a0c09d40283014100a3c1e0c028f079d00a3c0c6c028f089f03c8405060f1e014183c98050606360141840781e6a023308d1008cc0e14023303890477401e6000600798441801e6083e0079845b801e601a600798002801e6003e00798021801e61142007980db801e600ba007981ed801e612ba00798210801e6018a007980f5801e6019600798470801e60e2a00798468801e60c9600798080801e601f60079838b801e611020079830e801e60e3e0079838d801e60e2600798310801e60f7a00798312801e60fce00798409801e6102a00798316801e60c6e00798321801e60ca20079832d801e60cca00798337801e60cee0079833f801e60d0e00798347801e610320079843f801e60d4a0079803c80466104a011980e0804660386011983b580466038a011984308046611da011980bb8046604e6011983c78046607da011980528046611e6011980ed8046603ba0119804280466119a01198272804660182011980758046601e60062803cc22dc00f300d3003cc1dc400f301d3003cc1dbc00f3081f003cc233400f3007904634032e11c200cb84688032e07b600cb838b8032e0f5a00cb83d78032e01960119841280466120e011983b880466071202748065c23840197095d0065c0f6c019708b10065c1dac019708610065c22ac0197080901394031611c200c58468803160e3e00c5838d803160e2e00c5819480316061a00c58048803160a5200c581398031604ea00c583d780316037e00c583b58031607da00c5841280316120e00c5812b8031604be00c5845280316049e00c5826f80316118e00c580bb8031611be00c5804080316017200c580628032e013e00cb80758032e01e60062802ec000c00bb0005002ec007c00bb0043002ec228400bb0717002ec220400bb061d002ec188c00bb062b002ec18d400bb0641002ec1c5400bb08d1002ec192c00bb064d002ec196400bb0663002ec19b400bb0675002ec19f400bb0685002ec1a3400bb0817002ec040400bb00fb002ec220c00bb0421002ec107c00bb095d002ec0f6c00bb0723002ec1c8400bb071d002ec1c6400bb01ef002ec07a400bb031f002ec0c8c00bb0329002ec0c2c00bb030d002ec024400bb069b002ec1a4c00bb0529002ec1ebc00bb07c1002ec1f0c00bb0695002ec06fc00bb069d002ec1a9400bb005d0065c00040197007f0065c23fc019702370065c08d40197076f0065c0f74019708250065c07d4019701ff0065c23b4019708df0065c0284019700cb008cc0064023300ed008cc049c02330153008cc063c023300eb008cc221402330121008cc0534023303ff008cc060c02330947008cc10340233052d008cc0f340775005d83d7801760f5a005d8468801760e3e005d838c801760e2e005d84708017604e6005d813a8017607d2005d83b880176104a005d8458801760496005d8126801761156005d80bb8017611be005d812c8017604c2005d804280176013e005d826f80176118e005d8026801760172005d80628017601e200ea8021c220c008704210021c107c0087095d0021c0f6c008707170021c0c9c008701eb0021c07a400870043002ec023400bb08b7002ec046400bb0001002ec01740283003700a0c00d4028308ed00a0c2334028301c900a0c022c0f1d01198468804660e2e0119847f80466116a011981ad804660ef2011983b480466046e011983b782092011b03590046c0f4400dd005d804680176119a005d847080176064e005d81ed8017612ba005d80f58017603d2005d80218017611a2005d80808017601f6005d8441801760842005d820f801760e3e005d838c801760e2e005d806980176022a005d820e8017607b2005d81eb801760232005d84768017600ba014180ea8050603ba014183c780506038a014180e580506104a0141822a8050608be0141823180506014a01418042805060272014180248050602ae014a802ec108400bb03d7002ec0f5400bb03d9002ec107400bb041f002ec050400bb005d00a3c117c028f0083022b405060f7a0141849f8050609ca014182a0805060a7e0141804180506018201418420805060152014180ad803aa02330421008cc0f640233041f008cc1c5c023301c9008cc07040233078f008cc259c023301dd008cc01740233045f008cc020c08ad) (ReplayFast.packedGroup 3 0x7f0062c1da4018b069d0062c031c018b08c50062c2474018b08d30062c1a94018b00ef0062c04a4018b01550062c0644018b08cd0062c2214018b01210062c0c3c018b00bb0062c0474018b09470062c102c018b00eb0062c14b4018b03fb0062c05c4018b03cd0062c0e8c0a550079802e801e6000600798002801e6003e00798021801e6114200798468801e6110600798210801e6083e007984ae801e607b60079838b801e611c200798062801e603d60079803c8032e11fe00cb80658044e022601418412805060ef2014183bd808ea022707690089c1dac022702350089c0c5c04e500cb83b88032e0ede00cb813a8032e062e0236803cc000c00f30005003cc007c00f3005d003cc0f6c00f3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x62b003fc18d400ff0641003fc1c5400ff08d1003fc192c00ff064d003fc196400ff0663003fc19b400ff0675003fc19f400ff0685003fc1a3400ff0817003fc1c8c00ff0721003fc0c7c00ff0323003fc0ca400ff030b003fc024400ff069b003fc1a4c00ff0529003fc08dc00ff0235003fc1ebc00ff07bf003fc1f0c00ff0695003fc06fc00ff) (ReplayFast.packedGroup 0 0xff08ff003fc228400ff0717003fc220400ff061d003fc188c00ff))))
def a12 : List (Nat × Nat) := [(33,0x7203841b40d606782f81600a0048813c01e005), (46,0x3901b40d606782c014008802f008001e005), (60,0x3901b40d606782c014005e017008001e005), (63,0xe407003681ac0d1067830417c0a0048823811206e02f014009e041017808003c005), (70,0x1fe0e4070834019e0c10500234112084), (140,0x1c106d03581580a804e024c0c202a013008003e005)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x633006dc076401b70211006dc12e401b70683006dc01ec01b70055006dc02e400c5004f82048013e023e004f81b78013e07aa004f83d28013e0452004e8065c1c5c019708810065c1874019707130065c1ed4019706210065c18940197062d0065c18dc019707a90065c0244019707250065c1abc019708790065c1b6c019700030065c220c019704210065c107c019707150065c1d9c019707730065c075c019701d30065c1dbc019701d50065c192c019701310065c1e3c019702e30065c072c019700bf0065c0314019708ad0065c0d8c019704810065c12a4019704b50065c034400e100c580018031601f600c5844180316084200c5820f8031607b600c5811b80316063600c5831f80316090200c5824d80316095200c5832380316018200c5832a803160cba00c58333803160ce200c5833c803160d0200c58344803160d2200c5840d80316119200c58353803160d6e00c5835f803160da200c5836380316116600c5806d80316037e00c580388031606fa04ac805fc0d5c017f011f005fc0f54009d007983da801e60f660079838b801e6115e0079803c802fe104a00bf83b4802fe0ed600bf8028802fe093a00bf8456808d200f308af003cc1ecc00f30771003cc1dbc00f3007f003cc127400f308ad011b4017612ba005d81ed801760e2e005d83d4801760122005d80f48017603d6005d83da801760f66005d80808017601f6005d844180176083e005d800080176115e005d8092801760262005d802e801e600f200bf8412802fe05da00bf80e1802fe0ed600bf80e2802fe0f1e00bf80ee802fe0f3a00bf8028802fe09da00bf805f8031606c600c5818d80316070e00c581c081fba00a300510139401e60e4a007983d4801e60d5e0079838b801e611020079830e801e60e26007983da801e60c4200798312801e60c5a0079831b801e60c860079838a801e607b600798457801e60c9600798328801e60cb600798332801e60cde0079833b801e60cfe00798343801e60d1e0079840c801e610fe00798352801e60d660079835e801e60d9200798098801e60122007983d9801e60e4e0079836f801e60ee6007980eb801e60ee2007980ea801e60f1e00798171801e603960079803c8031600fe00c5805f8031606c600c5818d80316070e00c581c081fba00ff007f013a402fe0e3a00bf838c802fe091200bf8238802fe09f600bf826b802fe099200bf80db802fe01a600bf8060802fe010200bf8052802fe01d600bf8077802fe01da00bf80158006200ff08db003fc0e240fdd00798369801e609da0079836c801e604ea0079846d801e607120079842881b9a00bb0717002ec22bc00bb0131002ec1ea400bb0091002ec1ed400bb07b3002ec108400bb041f002ec0d5c00bb008d002ec047c00bb041d002ec0f6400bb03d5002ec0f5c00bb004f002ec075c00bb01dd002ec1e7400bb0825002ec0bb400bb01c3002ec0c6c00bb0051002ec11c400bb04fb002ec13c400bb04f9002ec13dc00bb04d7002ec132400bb00d3002ec030c00bb0841002ec02a400bb0081002ec056c01d50051845880146070a07ee8027c1024009f07a90027c1e3c009f03310027c0dbc009f040701a84010e003e004380028010e0006004384418010e083e004384ae8010e07b60043838b8010e11a2004380218013e1142004f80278014600720051801e80146007e0051847f80146119a00518476801460116005184a8801460616005180f58014603d2005180a8801460392005180e0801460f1e005183d782092009f001f0027c000c009f03db0027c01e4009f00010027c23fc009f004f0028c1de400a3077b011d4013e07b6004f84ae8013e000a004f80018013e1106004f820f8013e0842004f807d8013e0202004f800f8013e0086004f802e8013e00f2004f80008013e00fe004f80f58013e11fe004f84508013e11a2004f838b8013e009e00518028802fe116e00bf81b2802fe046e00bf811a802fe0ede00bf83b48209200a307bd0028c23fc00a303db0028c1c5c00a301b70028c034400a30051005fc0704017f01c3005fc1da4017f01c5005fc23b4017f0177005fc08ec017f078f005fc01f4017f00a5005fc0f84017f01db005fc0774017f08cd005fc1394017f00c10077401460f7a0051847f8014611a2005181ed801460e3a0051838c801460e2e005184128014612c6005180e9801460ede005180ea801460392005180e580146119a0051811d8014609ca005184768014602ee005181ee8014600f60051806080146014a0051800c8014601da00ea8027c1c54009f08d10027c192c009f07170027c2204009f061d0027c1c4c009f06210027c1894009f062d0027c18dc009f06430027c1944009f065b0027c1994009f066f0027c19dc009f067f0027c1a1c009f068f0027c2064009f087f0027c1a94009f08ff0027c2284009f071f0027c1c64009f00c50027c2094009f01c10027c070c009f07690027c1dac009f08ed0027c05dc009f02350027c08ec009f007d0027c0294009f03650027c0f84009f08b70027c06dc009f00d10027c032c009f08cd0027c088c009f00ef0027c02fc009f04ff0027c013c00a3004d0028c010400a308df0028c0a6c00a30289014c4013e119a004f84768013e0e3a004f838d8013e0e32004f80278014600a2014180ca805060026014184a3800920227074b0089c0ddc022703b101b9403be0e3a00ef838d803be01d600ef80778009a0197071f0065c1c6c019701d90065c0844019704df0065c231c019700b90065c0154019700eb0065c03cc00c500c583d68031611fe00c58450803160e3a00c5838c803160ebe00c580e9803160ede00c580ea80316018e00c5846680316047600c5811b8031609be00c581ee8031606ca00c5803d80316018200c5845b80316036e00c5845980316118200c580628032e11da00cb80878032e024200cb80938005a018b08b70062c06dc018b01c70062c07dc018b01770062c237c018b009f0062c05ac018b00eb0062c06840629) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6af0027c1ecc009f07270027c1b7c009f04210027c107c009f071f0027c1c6c009f07e90027c1fb4009f08210027c125c009f08510027c18bc009f08ad0027c1b9c009f06390027c08dc009f02350027c1b5c009f06450027c0f84009f03dd0027c080c009f07c90027c07e4009f06cb0027c193c009f09450027c1afc009f065b0027c00a4009f00650027c1adc009f06650027c1a9c009f066f0027c2324009f06770027c206c009f067f0027c1a44009f06870027c1a24009f068b0027c1a3c009f06810027c2064009f06790027c21fc009f06710027c1a94009f06670027c1acc009f065d0027c1af4009f06530027c1b34009f06490027c1b1c009f063d0027c013c01b704c3006dc248c01b7) (ReplayFast.packedGroup 2 0x19608420065820f801960e3a0065838c801960e2e006582048019606ae0065808f80196116a006581b780196083a006581ec8019607aa006582348019609360065824c80196080a0065825680196096600658052801960026006580a982102009f07170027c1ea4009f00910027c1c94009f))))
def a13 : List (Nat × Nat) := [(33,0xe406d035819e0b0050017801e005), (39,0xe083901b40d706782f81460a0048823811a089017808003c005), (40,0x3c81c80cf05f02c015e0a6051023810e02e), (46,0xe406d035c19e0be058028012204f010007c01e005), (50,0x1c107203841b80d7068033c17c0ac0540280130096047023411206e028008003c005), (60,0x72035c19e0be058028011c08d04480b803c005), (63,0x3c81c80cf05f02c015e0aa051023811602e), (95,0xe407083681ae0d006783301820a004e0234112084), (98,0x37816944aa22307003781b40d0067832818c0be05602a014009c04d02600bc02f010007801e005), (101,0x7203681ae0cf05f028012208d04582240bc02f010007801e005), (119,0x27010004101f00f00700300100074034005), (137,0x3f41dc0eb06502ec15a0aa)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f002cc03f400b30101002cc03ec00b30883002cc108400b3041f002cc257400b303db002cc1c6c00b30717002cc016400bb079b002ec209400bb02ed002ec070400bb01c3002ec218400bb031b002ec11ec00bb04d3002ec0e2c00bb093b002ec0dfc00bb0085002ec029400bb053d002ec034c00bb01b5002ec017400cb0065003cc124c00f301e1003cc007400f300ef003cc095400f300bb02884019603b20065827080196069e0065829d801960186006584208019602b600ea802ec11ec00bb0409002ec1c9400bb078d002ec1abc00bb0873002ec1a9c00bb06b7002ec1afc00bb06cb002ec1b5c00bb06e1002ec1f8400bb0537002ec1c0400bb082f002ec1bf400bb07df002ec1f7400bb071d002ec1c6400bb036f002ec0db400bb0405002ec0ccc00bb03d5002ec004c00bb0539002ec14ec00bb015304274016609de005983f1801660e3a0059838d801660ee2005980e98016603aa0059813a801660926005982708016607160059849d8016606fe0059800e80166010600598060801660a7a005980138016601a6005980da8016602aa005980c88016601de005980a5801661082005980c48016607f6005980b6801660a760059829c8016607aa08668027c0084009f00430027c1f74009f00930027c1174009f07e30027c007c009f00050027c000c009f095d0027c0f6c009f07170027c07a4009f030b0027c013c00b304ab002cc08d400b30237002cc080400b3076f04124013e0006004f807f8013e12ba004f81ed8013e000a004f80f48013e0612004f82df8013e01fa004f81828013e0b8e004f81858013e0bde004f80808013e061a004f83048013e1052004f83038013e0c06004f82fd8013e0bea004f82f58013e0bca004f82ef8013e0bae004f82e78013e0b8a004f82de8013e0e32004f82a18013e0a8a004f82a48013e0a9a004f82a88013e0ab2004f82af8013e1106004f820f8013e0086004f81938013e0a5e004f81948013e0a6a004f80df8013e0042004f83f08013e0a6e004f83808013e0fbe004f83ee8013e0e4a004f83c68013e0d5e004f84398013e0d4e004f835b8013e0d7e004f83658013e0dae004f83708013e106e004f837d8013e0e06004f83838013e0e16004f841a8013e1062004f84268013e0cb6004f83328013e0e42004f83c38013e0d26004f843a8013e0d56004f83918013e0f16004f834d8013e0d42004f834c8013e1036004f83488013e0d12004f83408013e0cf2004f83398013e0e3e004f83fb8013e0ad6004f80498013e08ba004f83f18013e003e004f807d8013e0842004f838b8013e0002004f801c8013e09de004f802b8013e0ac6004f813a8013e07d2004f82b38013e0ee2004f82b88013e10e2004f84128013e0aee004f82848013e0496004f82bf8013e019a004f82698013e0b5a004f80428013e013e004f80268013e0b6e004f82c28013e01e2004f80968013e02ae004f82d38013e0b1a004f80758013e10c6004f80a68013e0b22004f81ff8013e080e004f80c18013e0b36004f844e8013e05b605928010c010c004307e10010c1f74004307df0010c2144004306e50010c1b6c004307250010c1e34004306af0010c21cc004306a70010c1adc004306bf0010c1b44004306c70010c024c004307e30010c007c004300050010c000c004300fb0010c220c0043041f0010c2574004303db0010c1c74004307190010c1c5c004301eb0010c07bc004303290010c0c2c0043030d0010c0c9c004305350010c14bc004300210027c12ac009f02350027c08dc009f03dd0027c0804009f02030027c07e4009f03e10027c234c009f05090027c11ec009f04930027c0284009f003f0027c0064009f00290491400860a5e002183f0800860a6e00218380800860fbe002183ee800860e4a002183c6800860d5e00218439800860d4e0021835b800860d7e00218365800860dae0021837080086106e0021837d800860e0600218383800860e160021841a80086106200218426800860cb600218332800860e42002183c3800860d260021843a800860d5600218391800860f160021834d800860d420021834c80086103600218348800860d1200218340800860cf2002183398008608ba002183f18008600060021844180086083e002181ed800860e2e00218000800860072002182778008600ae0021813a800860ed6002181f680086104a0021842c8008604be00218270800860a22002180418008601920021805c800860042004f848d8013e016a004f80978013e015a004f83a18218a0087001f0021c0014008700030021c220c0087041f0021c0f6c008700430027c1ea4009f004f002cc017400b30065002cc016400f3013f003cc00f400f3003f003cc22b400f30951003cc02cc08cd006584ae8019607b60065838b801960f52006580488019603d2006580f5801960f6a006583d98019608420065820f80196011a0065808f8019607b2006581ea8019607ae00658032801e600e200798092801e6026200798412801e60ed20079845a801e609020079801d811a200e307e90038c1fb41075006583d4801960122006580eb8019603a600be802ec257400bb03db002ec1c5c00bb07a9002ec024400bb01e9002ec07ac00bb0883002ec107c00bb0001002ec00dc00bb0035002ec22bc00bb00b3002ec04c408cd004f84ae8013e07b6004f80028013e0e2e004f80218013e0f52004f80488013e03d2004f80f58013e0e4a004f83578013e0f6a004f843c8013e0db6004f800f8013e0006004f80808013e01f6004f84418013e083e004f838a8013e00ba004f803c8013e0196004f8027801960c9600658092801960262006584128019605da006580e1801960ed2006580e2801960f1e006583d28019603ba006583ce8019600ca00718062801c6115a007181b1801c6090200718254801c6096a00718068801c2018b07170062c2204018b061d0062c1c4c018b06210062c1894018b062d0062c18dc018b03db0062c08d4018b00c5006dc0f84044d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x798380801e60fbe007983ee801e60e4a007983c6801e60d5e00798439801e60d4e0079835b801e60d7e00798365801e60dae00798370801e6106e0079837d801e60e0600798383801e60e160079841a801e6106200798426801e60cb600798332801e60cde00798390801e60f0e00798349801e610ea00798355801e60e46007983c5801e60d3600798350801e60d320079840d801e60d2200798344801e60d020079833d801e610a200798372801e60db600798368801e60d8e00798049801e608ba007983f1801e6003e0079807d801e60842007984ae801e607b60079838e801e60e320079838b801e603a6007980ec801e6104a00798270801e60382007980e1801e60ed600798430801e608f600798269801e604e6007981f6801e6010200798052801e607160079849d801e604ce0079829e801e6037e00798069801e600ca0079805e801e6107a00798284801e600160079800c801e6006200798093801e6005e007983a28218a00cb071f0032c1c6c00cb00eb0032c03cc00c5005d822e801760fc6005d838b80176006e005d801a8017608f6005d8249801760382005d80e98209200b30043002cc1f7400b30093002cc0d5c00b30003002cc000400b304ef002cc008400b30005002cc013c00b301e7002cc1f8400b307df002cc214400b306e5002cc1b6c00b30725002cc1e3400b306af002cc21cc00b306a7002cc1adc00b306bf002cc1b4400b306c7002cc117400b307e3002cc1e2c00b3) (ReplayFast.packedGroup 1 0x1e6008600798001801e611060079820f801e6000a00798010801e6009e0079802e801e600b200798297801e6000200798277801e607ca007983f0801e60a6e))))
def a14 : List (Nat × Nat) := [(16,0x6d033c1600a0046017801e005), (33,0x72036819e0b0050017801e005), (39,0x6d033c1600a0044017801e005), (44,0x1c20da06782c014005e010007c01e005), (46,0x72824411a089020808403e005), (50,0x2b010004101f00f007003001680a8040005), (56,0x3f81f80f807903c01c80a3), (60,0xda06782c014009d02f007c01e005)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x97002cc021c0875004f80018013e1106004f820f8013e12ba004f82228013e0862004f82108013e058a004f82298013e036e004f82008013e0202004f815e8013e087a004f80b58013e0312004f80d58013e034e004f80cf8013e0322004f815b8013e087e004f81688013e0592004f81af8013e0866004f83dc8013e0e6e004f807e8013e01f6004f81ed8013e0e2e004f83888013e0246004f84478013e080e004f80868013e021e004f82278013e085a004f80218013e085e004f805d8013e11d2004f808e8013e07c2004f82288013e0472004f80fa8013e104a004f81808013e03a2004f81a08013e07da004f820b8013e075e004f80588013e0de2004f80438013e0276004f821d8013e081a004f81c980eea008703e30021c084c0459002584ae800960862002581af800960f620025843c800960db600258367800960e4a002583d5800960d5e0025838a80096086600258325800960e26002583dc800960c420025838b8009611020025830d800960c3e00258313800960c5e0025831c800960c8a0025832a800960cba00258333800960ce20025833c800960d0200258344800960d220025840d80096119200258353800960d6e00258362800960d7600258001800960202002584418009608420025820f8009607b60025838e800960e320025820480096003e002580128010e046a0043811b8010e07ba004381098010e0faa0043810d8010e085e004381b78010e129a004384128010e080a0043820e8010e07a2004380fa8010e03fe004382298010e085a0043821e8010e019e004380b58010e00760043800b8010e031e01888012c1c5c004b07ab0012c007c004b04090012c2574004b04310012c0d7c004b07b10012c21e4004b06db0012c1b3c004b07250012c1abc004b07150012c10cc004b064b0012c1c4c004b07b90012c1884004b08810012c186c004b061f0012c189c004b062f0012c18e4004b06450012c1954004b065d0012c199c004b06710012c19e4004b06810012c1a24004b06910012c206c004b08c90012c1a9c004b06b70012c1b14004b06bb0012c000c004b01010012c220c004b04210012c107c004b03db0012c1c74004b07190012c1004004b02d10012c0b14004b02bd0012c240c004b092d0012c0dac004b04530012c10f4004b07d50012c0d0c004b03450012c1e3c004b04050012c0ce4004b016b0012c221c004b04510012c10bc004b042d0012c0f74004b01b30012c00ec004b00170012c063c031100218393800860dbe0021839280086000a002183d5800860d5e0021838a8008612ba00218219800860c9600218389800860f7200218310800860e2e00218440800860c360021830f800860c4e00218317800860c7200218322800860caa0021832e800860cce00218338800860cf200218340800860d120021834880086103600218464800860d4e0021835b800860d7e00218365800860dae00218373800860f620021843c800860db600218367800860d8a0021835d800860f6e002180018008602020021807d8008611060021821080086083e002181ed800860e3e0021838d800860e32002180008008608720021800e80086088a0021801080096001200258428800961162002581c480096114a002584128009604e60025813a80096086a0025812f8009604ae002581f480096049e002581f680096087e0025821b80096087a0025805c8009601020025804f8009600c60025803580132004300390010c0f94004304010010c0b24004302c30010c0ad4004302bb0010c114c0043043f0010c10f4004301b70010c05ac004309010010c0624004301930010c069c0043002f0010c2214004303e10010c006c004304070010c08b4085d001d84ae800760006001d8000800760872001d8393800760dbe001d839280076000a001d83d5800760d5e001d838a800760866001d8325800760e26001d83dc800760c42001d838b800761102001d830d800760c3e001d8313800760c5e001d831c800760c8a001d832a800760cba001d8333800760ce2001d833c800760d02001d8344800760d22001d840d800761192001d8353800760d6e001d835f800760d96001d836b800760dce001d83db800760202001d8441800760842001d820f8007607b6001d81a980076003e001d800e800860012002184288008611620021844f80086071200218412800860602031a800ec1c5c003b07ab000ec007c003b0353000ec1024003b02d1000ec00740043092d0010c0dac004300370010c1e3c0043033902164007e0642001f818e81e3a003b0353000ec1024003b07b1000ec21e4003b06db000ec1b3c003b0725000ec1eac003b06af000ec1c54003b0433000ec192c003b0713000ec1ee4003b0621000ec1c5c003b0881000ec186c003b061f000ec189c003b062f000ec18e4003b0645000ec1954003b065d000ec199c003b0671000ec19e4003b0681000ec1a24003b0691000ec206c003b08c9000ec1a9c003b06b7000ec1b14003b06bb000ec1c74003b071b000ec1004003b02d1000ec0b0c003b02b5000ec0aec003b0903000ec114c003b043f000ec10f4003b0407000ec0d0c003b0345000ec05ac003b0451000ec10bc003b01b3000ec006c003b0025000ec06440311000581ed800160e2e0005800f800160086000583ee800160fc60005822e8001601260005801080016000a001d825580076115a001d811a80076046e001d8100800760ede08248002c013c000b00210002c010c000b07e10002c14dc000b07010002c1f7c000b07dd0002c1c94000b078d0002c1abc000b08730002c1a9c000b06b70002c1afc000b06cb0002c1b5c000b06e10002c20dc000b06fb0002c1c0c000b07070002c1c2c000b08350002c20c4000b08510002c1b94000b06db0002c1b44000b06c70002c024c000b0005000ec000c003b00fb000ec220c003b041f000ec1c74003b071b000ec0174003b0059000ec14bc003b0079000ec124c003b011b000ec0074010700250041c04a410c5) (ReplayFast.packedGroup 3 0x21835f800860d8a00218365800860d760021836b800860dce00218375800860dee002180108013e0862004f81af8013e004a004f82228013e009e0059811a80166046e005981ee8016607c20059810980166043a0059810d80166085e0059821f80166104a0059801e8016603ea0059847480166085a0059801480166021e00168027c2574009f04450027c10c4009f035f0027c000c009f01010027c220c009f04210027c107c009f03db0027c1004009f02c90027c0b14009f02bd0027c0adc009f04530027c10f4009f043f0027c06dc009f016b0027c0624009f019d0027c013c00b300e1002cc00f400b3003f002cc10bc00b3042d002cc084c00b30239002cc08cc00b303dd002cc07c400b3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x21820f8008612ba002181ed800860e2e00218440800860e3a0021838c800860e2a00218219800860c3600218225800860c960021830f800860e020021831380086105e00218317800860dfa0021831c800860c8a0021832a800860cba00218333800860ce20021833c800860d0200218344800860d220021840d80086119200218353800860d6e) (ReplayFast.packedGroup 1 0x21843c800860db600218367800860e4e0021836f800860e2600218002800860f7200218310800860e4a002183d5800860d5e002183db800860f6200218001800861106))))
def a15 : List (Nat × Nat) := [(2,0x36819e0b0050017801e005), (14,0x1c80e106782c014009002f007c01e005), (15,0x1c80e106a034419e084), (16,0xe406782c0140090046017801e005), (18,0x1c80e106d833c14009002f007801e005), (33,0x3701b60bc050027c13a08c)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb83dc8002e0e6e000b80808002e01f6000b84418002e0842000b820f8002e0e2a000b83258002e009e000b801d8002e007e000b8005800c605860031815f800c6057200318244800c608e200318465800c609d2003184a5800c6003600318018800ba007f0039001fc00d40921000b82008002e07ca000b83d88002e0e3a000b838c8002e0016003f835d800fe007e007f8006801fe00fe008380718020e0032008380188020e005e00838041802360036008d804380236036e008d827d80236056a05148043c13b4010f02b502874020e0922008380db8125200ff000d003fc1c7400ff0719003fc01fc010700830043c043c010f01210043c049c002d008382008020e07ca008382768020e0a660083815a8020e0576008382878020e0a0e0083800d8020e02d6008380178020e03260188803fc100400ff0491003fc036400ff0495003fc043c00ff016b003fc048400ff01a700c4400fe0802003f81f2800fe08f2003f8238800fe08ce003f823f800fe056a003f815d800fe036e003f823a800fe08e6003f8480800fe0036003f80b5800fe005e003f80c980622001707170005c22040017061d0005c1c4c001707b90005c1884001706250005c18b4001706370005c190c001706510005c196c001706650005c19bc001706770005c19fc001704010005c0f94001707250005c1eac001706af0005c1b14001708fb0005c1adc001702b50005c0aec001706a70005c2394001708c90005c206c001706910005c1a240017068b0005c1a04001706830005c19e4001706710005c199c0017065d0005c1954001706450005c18e40017063b0005c18c4001706330005c18a40017001b0005c002c007f002f001fc00cc11d1003b8048800ee03d2003b8045800ee03a6003b83c7800ee038a0824800ac2574002b03db000ac0074002b0717000ac0014002b07ab000ac0244002b01e9000ac0084002b0879000ac1b6c002b06cf000ac2204002b061d000ac1c4c002b07b9000ac1884002b0625000ac18b4002b0637000ac1c94002b06af000ac1edc002b07b1000ac000c002b0101000ac03ec002b0883000ac1084002b041f000ac1c74002b0719000ac1c54002b0353000ac01bc002b008d000ac1074002b02d1000ac0f64002b03d5000ac0f5c002b0071000ac192c002b003f000ac013c002b0015001dc01e40077063f001dc12d4007704b1001dc120400770469001dc191c007700a9001dc19540077065d001dc199c00770671001dc19e400770681001dc1a2400770691001dc206c007708c9001dc1a9c007706b7001dc1b14007706bb001dc044400770163001dc01fc0077003b0009401fe096a007f820e801fe02a6007f80c7801fe1272007f806b8062200f307b9003cc08d400f30237003cc1da400f3021b0412400560e2e00158440800560c3a00158389800560c4200158312800560c5a0015831b800560c86001580018005602020015844180056083e001581ed800560e3a0015838c800560002001580288005611f60015827d8005609ee0015835d8005601a6001580b1800560312001580c78005608e20015805480056001a001580888005200a3006b0028c209400a3076b0028401ae0ee2007e8027c1ee4009f07ab0027c0704009f01c90027c2094009f01d703c7400fe06a6003f8204800fe0f56003f8048800fe03d2003f81a2800fe0116003f81b7800fe0f2e078e800ec0084003b0879000ec1b6c003b06cf000ec1c9c003b06df000ec1c4c003b0005000ec1ee4003b0621000ec1c94003b07ab000ec1abc003b07b1000ec000c003b0883000ec107c003b095d000ec0f6c003b0717000ec2204003b071d000ec1c64003b0715000ec10cc003b061b000ec192c003b061f000ec189c003b062f000ec18e4003b0645000ec1954003b065d000ec199c003b0671000ec19e4003b0681000ec1a24003b0691000ec206c003b08c9000ec1a9c003b06b7000ec1afc003b06c5000ec1b2c003b06bb000ec1b5c003b06e7000ec0074007f0445001fc013c007f0431001fc0d7c007f003f0035c08d400d702370035c0f7400d703e10035c084c00d7021d0035c086c00d7042f0035c10fc00d708250035c00f400d708e90035c07d400d700290035c10b400d7010f000b400fe12ba003f8218800fe06be003f8222800fe0006003f8080800fe01f6003f8441800fe0842003f820f800fe07b6003f8200800fe0592003f8165800fe05a2003f8162800fe057a003f815b800fe08a6003f821e800fe087e003f80db800fe02d6003f80c4800fe0336003f80ce800fe034e003f80d8800fe00b2003f821d800fe00f2003f806f800fe01c2003f801e800fe007e006b8217801ae085a006b8109801ae03e2006b80358020e0472008382038020e0692008381ee8020e08a20083804b8020e02f2008380c28020e07ea0083820880a3a00f3043d003cc114c00f3016b003cc111400f307b7003cc1ec400f30123003cc223c00f30407003cc101400f3010d003cc043c00f3044f003cc10b400f3006b003cc10bc00f3011d003cc114400f30393003cc0e9c00f303a3003cc1fe4073d006b81f1801ae0426006b80f8808ba00b300b7002cc027400b30087044a4013e12ba004f82198013e000a004f83dc8013e0f6e004f83d88013e0006004f807f8013e0202004f807d8013e1106004f82108013e083e004f81ed8013e0e2e004f80008013e0872004f802780166001200598428801661162005981c480166104a005983b8809d2009f04450027c00e4009f03e50027c1004009f02c90027c0b0c009f02b50027c0aec009f04530027c10fc009f043d0027c06dc009f016b0027c0044009f01890027c064c009f019b0027c068c009f01a70027c00bc009f01090027c048c009f03e10027c006c009f010f0027c101c009f042f0027c10b4009f022f0027c07c4009f043b0027c02dc009f009d0027c021c1129001d800280076003a00248010c0014004307ab0010c2574004303db0010c1c5c004300210027c024403d5) (ReplayFast.packedGroup 3 0x31827d800c606fa003181d680f22001700030005c0004001703e50005c00540017095d0005c0f6c0017001d0005c1c5c001700050005c1eac001700910005c07a4001700210005c1ec4001701010005c220c001704210005c107c001704010005c002c006307630018c1fa4006307ed0018c12ec006300f70018c04f4006304c30018c050c006302c30018c0aec006300390018c1aec006304c70018c0044006301b70018c05ac006301890018c063c006301930018c25140063002f0018c07240063001b00c64002e0802000b80018002e0002000b81f28002e002a000b84ae8002e07b6000b800e8002e0e2e000b80028002e0f56000b80488002e03d2000b80108002e10f2000b836d8002e0d9e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb80018002e01fe000b807d8002e1106000b820f8002e0e3a000b838c8002e0002000b8005800c6115e00318027800c600a20031801d800c611f600318238800c609da0031801f800c60d7600318006800c6021e0031800b800c6021600318093800c6021200318090800c608260031820e800c6037e003180dd800c6036e00318278800c609f2) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xb80028002e0f56000b80488002e03d2000b80108002e1102000b830e8002e0e26000b83dc8002e0c42000b83128002e0c5a000b831b8002e0c86000b83db8002e0f62) (ReplayFast.packedGroup 0 0x2e002a000b84ae8002e07b6000b800e8002e0e2e))))))
def a16 : List (Nat × Nat) := [(5,0x72033c1600a002f007c01e005), (10,0x72038419e0b0050017801e005), (14,0x72033c1600a0048017801e005), (16,0x72033c1600a0046017801e005), (29,0xe406a033c1600a205002741240910470234108010), (39,0x72036c1440990488234112084), (40,0xf2072033c17c0b0057828812408e046822410802e), (44,0x26804101d80dc06a005), (53,0x3c81c80cf05f02c015e0a2047023411602e), (60,0x1bc0db05f028814009f047022410801e), (67,0x3801820bf03000e805c005)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8990027c12c4009f011d0027c0e5c009f03cf0027c12cc009f03ad01e3400fe096a003f8068801ea006307170018c01440939002383d58008e0e3e0023838d8008e0e2e002380e08008e0392002380e38008e009e002383c78008e096e0023824b8008e115e002380ee8008e00fa002381af8008e046e002384a48008e0972002384978008e00ce0023805c8008e00aa00628003c002c000f00150003c000c000f00fb0003c1c5c000f00050003c1eac000f001d0003c0244000f05d10003c2574000f03db0003c07a4000f00210003c1ee4000f00ff0003c03f4000f08830003c1084000f041f0003c1c74000f02c90003c0b2c000f02d10003c001c004700e90011c037c004700e10011c03940047013f0011c18540047059d0011c164c004705850011c0d7c004702bd0011c20ac004705ef0011c184c004706110011c183c0047060b0011c181c004706030011c17ec004705f50011c17ac004705e50011c177c004705d90011c008c0063007f0018c08e4006302130018c086c006307db0018c07cc006305c70018c153c006305cd0018c154c006305590018c157c006305650018c00c4007f04c3001fc00f40905003183dc800c60f560031838f800c60e2e00318412800c60eda003180e2800c60386003182df800c60f1e003182e1800c603ba003182dd800c6048e003182d8800c60ad6003182d4800c60ada003182cc800c60aea003182c7800c60b12057c8011c2574004703db0011c1c5c004707ab0011c0244004701e90011c0704004701c90011c013c0047005f0011c1fa4004704c30011c00f40319000780018001e11060007820f8001e0842000781688001e0592000780058001e002a000784ae8001e07b60007800e8001e0e2e000780028001e0f56000780488001e03d2000780108001e10f20007836d8001e0d9e000784408001e0c3a000783898001e0f72000783108001e0c4a000783168001e0c6e000783928001e0d5e000783d88001e01fe0007838e8001e0e360007838c8001e0e2a000780188001e000e002381628008e057e0023815c8008e0c7e0023824b8008e0952002382348008e0942002382518008e0c8e002383258008e00760023832a8008e09020023832e8008e0176002383338008e0ce20023833c8008e0d02002383448008e0d220023840d8008e1192002383538008e0d6e002383628008e0d76002380878008e001e0023800b8008e0052002380478008e021600238011800fe00b2003f8084800fe080e003f808e800fe093e003f80b3800fe0966003f8258800fe075a003f81c980efa000f00030003c220c000f00050003c0084000f001d0003c2574000f03db0003c1c5c000f07ab0003c0244000f01e90003c0054000f000b0003c00c4000f04010003c1ec4000f01010003c03ec000f04210003c107c000f0007001fc1fa4007f07ed001fc125c007f04c3001fc131c007f0143001fc0af4007f01b7001fc1aec007f04bd001fc2404007f016b001fc2514007f018f00c44001e000a0007839b8001e002a000780058001e0006000784418001e00420007800e8001e12ba000781ed8001e0e2e000783d58001e0122000780f48001e006200078003800fe07e2003f82b1800fe083e003f8210800fe0596003f8164800fe0802003f807d800fe0ba2003f843c800fe0db6003f8367800fe1102003f830e800fe0e26003f83dc800fe0c42003f8312800fe0c5a003f831b800fe0c86003f8392800fe0d5e003f83d8800fe01fe003f807e800fe0202003f838f800fe0e3a003f838a800fe0c96003f801d800fe0ca2003f80f9800fe0cb6003f82a7800fe0cca003f82a9800fe0cde003f82ac800fe0cee003f82af800fe0cfe003f82b3800fe0d0e003f8347800fe1032003f843f800fe0d4a003f8359800fe007e006d803d801b606be006d815e801b6056e006d82f7801b6104e006d82f6801b60bce006d82f0801b60bb6006d803f801b60472006d810d801b60fb6006d8412801b60b8e006d83b6801b6038a006d80e1801b60b7e006d818d801b60f1e006d80ee801b60256006d8039801b6048e006d807a801b60ad6006d82c9801b60ae2006d82bb801b60106006d82e7801b60b8a006d8036802360b7a008d82c8802360b6a008d82cd802360b56008d82ce802360182008d805d8136a010708090134401fe0f72007f83d8801fe07ba007f83b48081200f70717003dc220400f7061d003dc1c4c00f707b9003dc188400f70625003dc18b400f70637003dc1c9400f707ab003dc1abc00f707b1003dc1c7400f70719003dc18fc00f704b5003dc11a400f70647003dc06dc00f70655003dc197400f70667003dc19c400f70679003dc1a0400f70689003dc1a4400f7081b003dc232400f706a7003dc1adc00f706c5003dc1aec00f70901003dc043c00f70017003dc049c111d003f8200800fe0e3a003f838c800fe0952003f8248800fe08f2003f8369800fe0a66003f815e800fe056e003f836e800fe0a0e003f8287800fe0d96003f8050800fe0d82003f835d800fe001e003f80b5800fe0032003f8014800fe0132003f80c7800fe11d2003f804b800fe015601868003c000c000f01010003c03ec000f08830003c1084000f041f0003c2574000f03db0003c1c44000f070f0003c001c007f0107001fc00fc00f7007b003fc06dc00ff04b5003fc0b0409f5007b8200801ee0e4a007b8389801ee00f6007f8160801fe057a007f8279801fe08e2007f827d801fe09ce007f8465801fe0e66007f80b5801fe1296007f80c78062200f70725003dc1c4c00f704af003dc12d400f70469003dc1ccc00f70901003dc043c00f70937003dc049c111d003f8254800fe058204ec8018c1004006307ab0018c10840063041f0018c1c5c006301c90018c071c0063004f0018c1e3c006304b70018c125c006304c30018c0774006302c10018c0b14006302bd0018c0adc006304b90018c12ec006304c70018c12f4006304bf0018c01ec006300b90018c0154006301b70018c027c00c9) (ReplayFast.packedGroup 4 0x4e000e001380058004e002a001384ae8004e07b60013800e8004e0e2e001380028004e0f56001380488004e03d2001380108004e0f62001380018004e11060013820f8004e0e3a0013838c8004e004600138009800c60ec6003183f4800c60fda0031824b800c6098600318235800c60286003181af800c6046a0031811b800c612920031835d800c607ba00318014800c6021e00168009c0f6c002700030009c220c0027041f0009c0014002700210009c00740027095d0009c1c5c002707ab0009c0244002701e90009c002c002700070009c008c002700150009c1ee4002701010009c03ec002704210009c00ec002700130018c0d7c00f10013838a8004e0c960013843c8004e0db6001383678004e0e2e001384408004e0c3a001383898004e0f72001383108004e0c4a001383168004e0c6e001383928004e0f56001383578004e0f6e001383d88004e0c7e001382548004e0902001383238004e0caa0013832e8004e0cce001383388004e0cf2001383408004e0d12001383488004e1036001384648004e0d4e0013835b8004e0d8a0013835d8004e00620013801f8004e0836001381ae8004e0026004f820e8013e037e004f80dd8013e095a004f82598013e06fa004f81d680f120027041b0009c11a4002704a90009c043c0027071d0009c1c640027088f0009c049c002700170009c004c009f000f0027c0374009f00a90027c1284009f))
def a17 : List (Nat × Nat) := [(3,0x72033c17e0b0050017801e005), (9,0x72033c1600a002f008001e005), (31,0x1b704460fe06d827813006e03081780a0041017808003c005), (61,0x1b704460fe06d827813006e03081780a004101f008003c005), (63,0xdb05b026012e089)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1781eb8005e080a033c800ac11ec002b071d000ac1c64002b0329000ac0c2c002b0327000ac217c002b052f000ac06fc002b010f000ac223c002b0127000b40046001e00118003800460006001180008004609de0011800580046000a001183db800460a6e0011838080046105e001183ef800460fba00118392800460f56001183578004610e600118353800460d6e0011835f800460d960011836b800460dc20011841b800460dfe00118426800460cb600118332800460cde00118390800460f0e001183498004610ea00118355800460e46001183c5800460d3600118350800460d320011840d800460d2200118344800460d020011833d800460f62001180a1800460d76001184ae80046088e001183f9800460fe2001183f1800460f72001180808004601f6001184418004608420011820f8004607b60011838f800460e320011838b800460382001180e380046104a001182698004610b200118270800460102001180088005603d6001580a2800560ee2001580e98005601820015813c8005604ea001581f48005604a2001581c58005606fe0015829e8005601a60015800980056002a001d800d800760a22001d841e800760146001d80268007601e200ea800dc0f940037001b000ec23a4003b003300174005600060015844180056083e00158069800560e3a0015838d800560056001583a080056004e001580c882172002304d30008c13bc002308590008c1384002300810008c1f8c002307dd0008c0ca40023030b0008c0c34002303270008c217c002302730008c09d40023052f0008c0fa4002302510008c0fb40023025f0008c06fc0023029d0008c1444002300c90008c02e40023091b0008c01940023012f0008c0564002300a70008c223c002308410008c14e4002304050008c14ec002303d3044d4003e000e000f80018003e0002000f82778003e0016000f80028003e0f62000f83ee8003e0fbe000f80a18003e0d76000f84ae8003e088e000f83f18003e0f72000f807d8003e1106000f820f8003e07b6000f838f8003e0e32000f838b8003e03de000f80f48003e0652000f81858003e061a000f81938003e10be000f81398003e04ea000f82978003e07d2000f83b88003e037e000f84128003e10e2000f81258003e0a12000f82698003e019a000f80088003e010a000f804f8003e009a000f804d8003e025a000f804a8003e0e76088e8005c0014001707b70005c001c001705370005c1c040017082f0005c1f7c001707dd0005c1c94001707ab0005c1abc001708730005c1a9c001706b70005c1afc001706cb0005c1b5c001706e10005c20dc001706ff0005c1ec4001701430005c1aec001707f70005c1fd4001707e30005c1ee4001700030005c0404001708830005c10840017041f0005c1004001702c90005c0b2c0017000b0007c12ac001f02c50007c0af4001f02b70007c14f4001f05090007c1444001f016b0007c0074001f000f000ac03a4002b0189000ac066c002b0059000ac1404002b0291000ac0fd40515000f84418003e0842000f82558003e056e000f82888003e057a000f82848003e06be000f83d88003e0fba000f83ef8003e0286000f835d8003e083e000f81ed8003e002a000f823d8003e00fe000f8007800860472002184a18008607c200218109800860052002184748124a002b0883000ac1084002b02c5000ac0b04002b035f000ac107c002b02d1000ac2574002b0447000ac1f74002b0787000ac1ec4002b00ff000ac0f6c002b0717000ac0054004301c10010c079c004309270010c1e440043092b018d40076000e001d8001800761106001d821080076000a001d83d8800760fba001d83ef800760286001d835d800760f6e001d829b800760e02001d8417800760e4a001d83d5800760d5e001d8439800760d4e001d835b800760d7e001d8365800760dae001d837080076106e001d837f800760016001d825580076058a001d829e80076057a001d82848007602d6001d81608007609de001d820f800760596001d820080076109a001d8390800760f0e001d83498007610ea001d8355800760e46001d83c5800760d36001d8350800760d32001d840d800760d22001d8344800760d02001d833c800760ce2001d8333800760cbe001d84ae80076088e001d80808007607b6001d838f800760e32001d80f48007610aa001d81948007607d6001d803e800760082001d804f8007610d6001d802680076036a001d80ca80622002b0883000ac1084002b02b7000ac1444002b02bd000ac1424002b02c5000ac14f4002b041f000ac0b2c002b02c9000ac1004002b0721000ac1e1c002b0693000ac21d4002b06ab000ac1c8c002b078b000ac1a6c002b06a1000ac1a64002b081b000ac1a44002b0689000ac1a04002b0679000ac19c4002b095d000ac111c002b084d000ac1f8c002b07b9000ac0f6c002b0717000ac1c44002b01eb000ac07bc002b0329000ac0c14002b01c1000ac071c002b086b000ac2094002b04d3000ac2114002b01b5000ac086c002b01d1000ac212c002b009f000ac0fb4002b03ef000ac02e400c9000b80018002e1106000b820f8002e0842000b81658002e0592000b82008002e0fee000b83fa8002e0fe6000b83f88002e0fc6000b80808002e0002000b82778002e0586000b815a8002e0576000b829e8002e0a22000b82848002e02d6000b80088002e0026000b80c48002e0336000b80058005600b20015801b80056006a001582808005608f6001582498005603e2028c8009c10840027041f0009c2464002701b5049d4002e0a12000b81f28002e0fee000b83fa8002e031e000b80c98002e0336000b84a18002e005e000b802c8002e0036000b82808002e0926000b80f880a32000f00050003c1eac000f00030003c220c000f041f0003c2574000f03db0003c1c5c000f001d0003c0244000f01e90003c0054000f000b0003c001c002700130010c04fc0043035f0010c08dc004300790010c084c004304c30010c00f40905) (ReplayFast.packedGroup 3 0xd8007800360022000d823d80036001a0013800a8004e03d60013800c8004e024e001380c78004e0042001381c58004e0a7a001380698004e0026001c8010c09cc004302750010c1dac004307710412400760fea001d83f8800760a7a001d80c4800760826001d839d8007602d6001d80b180076111e001d8284800760a72001d82978007607ae001d814f80ea20033047b000cc213400330721000cc1e1c00330693000cc21d4003306ab000cc1c8c0033078b000cc1a6c003306a1000cc1a640033081b000cc1a4400330689000cc1a0400330679000cc19c400330667000cc197c00330421000cc107c0033071d000cc1c6400330943000cc0064003b00a5041f4005e0812001781b68005e06de))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd838080036105e000d83ef800360fba000d8392800360f56000d83578003610e6000d8353800360d6e000d835f800360d96000d836b800360dc2000d841b800360dfe000d83d8800360286000d835d8003612ba000d8223800360fe6000d83f8800360fc6000d83dc800360202000d807d800361106000d821080036083e000d81ed800360e2e) (ReplayFast.packedGroup 0 0xd8003800360006000d80008003609de000d800580036000a000d83db800360a6e))))
def a18 : List (Nat × Nat) := [(3,0x39019e0b0050017801e005), (5,0x33c17e0b0050017801e005), (6,0x6782c014005e010007c01e005), (10,0x3941ac0d1067828013009102f015c0a004f020808002c005), (11,0x1c20de06e03581a80d00640304140098), (12,0x1c108c03941600af04c008002c005), (13,0x5e02080f807602000f807402c005), (16,0x3b817c0b0057828812408e046822410802e)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6390008c1914002306550008c1974002306670008c19c4002306790008c1a04002306890008c1a440023081b0008c2324002306a70008c1adc002306bf0008c1b2c002306d70008c1b9c002306ef0008c10d4002304390008c000c002301010008c03ec002303db0008c004c002307cd0008c1f4400230011000ec106c003b038b000ec0e6c003b03c5000ec0c6c003b080b03f74004e0e3e0013838b8004e12ba001382198004e048e001382b58004e0aa2001382ac8004e0abe001382b38004e0ae2001382bb8004e0afe001382c38004e0b1e001382ca8004e0b3e001382d68004e0b5e001382dc8004e00060013807d8004e0ba20013821a8004e08720013807f8004e0e320013800e8004e0f96001383e78004e0b7e0013800a8004e0b82001380e78004e0ed60012800ec000c003b00fb000ec1744003b0615000ec20ac003b0613000ec1844003b060f000ec182c003b0607000ec180c003b05fb000ec1cd4003b095d000ec10d4003b0719000ec1c5c003b05ef000ec17d4003b05eb000ec1794003b05df000ec1764003b05cb000ec0074004701cf0011c0bb4004707690197400760aa2001d82ac800760abe001d82b3800760ae2001d82bb800760afe001d82c3800760b1e001d82ca800760b3e001d82d6800760b5e001d82dc800760006001d807f800761106001d820f8007612ba001d838e8007605c6001d800a800760b7e001d80fe800760412001d82e280076087a001d82a7800760b7a001d804f800760aaa001d82db800760b26001d82ad800760b4e001d82cd800760ac2001d82c8800760ad2001d82c5800760ae6001d82c0815e2002706150009c20ac002706130009c18440027060f0009c1cd40027095d0009c10d4002704370009c1124002704390009c03f4002701010009c03ec002708830009c10840027041f0009c0f6c0027071f0009c1c6c002707190009c0cbc00270013000ec0c5c003b040b000ec09c4003b014b000ec0fb4003b0157000ec0564003b0063000ec03740091001580018005601f6001582e8800560c2a00158415800560c2600158308800560c1e001584ae80056089a00158225800560e0200158417800560dfa0015837a800560e4e0015836f800560e4a00158221800560d5e0015838a80056086600158325800560e2600158215800560c420015838b8005611020015830d800560c3e00158313800560c5e0015831c800560c8a0015832a800560cba00158333800560ce20015833c800560d0200158344800560d220015840d80056119200158353800560d6e0015835f800560d960015836b800560dce001583778005608920015807f8005601fa001580808005607b600158171800560f32001582df800560b8200158009800560f9a00158008800560836001581c5800560736001581e28005606360015840581fba002707350009c0cbc002703110009c0c5c002705c70009c1824002705c90009c1834002705d50009c1814002705dd0009c178c002705e90009c17c4002705f70009c1804002705fd0009c04e4002703a502274004608a600118224800460826001180c480046035a001180a58004602720011809b80046089e001181cc81ba20003071f0000c1c5c000300030000c220c000304210000c00040023095d0008c10e40023027d0008c10cc0023027b0008c091c0023056b0008c110c0023041f0008c0b5c002302d30008c0b34002300ff0008c03f4002301010008c1c6c002307190008c1e540023000b0008c073c0023078f0008c16ec002307690008c1e8c002300070008c151c002305970008c152c002305910008c15340023058b0008c1544002305810008c1564002305790008c157c002305730008c159c002305690008c15c4002305610008c15dc0023055d0008c15fc002305570008c161c0023002d0008c163c002305ad0008c1654002305990008c16cc002305930008c1694002300dd02ce4003e0006000f84418003e083e000f82108003e000a000f816f8003e12ba000f821c8003e0502000f82248003e0e2e000f82218003e129e000f82228003e037e000f830a8003e1056000f83098003e0c22000f83078003e0c16000f83038003e0c06000f82fd8003e07be000f838f8003e04fa000f82198003e04f6000f81238003e0ad6000f821a8003e0856000f82268003e05ae000f81668003e01fe000f807e8003e0202000f807d8003e07b6000f83908003e0e32000f82a18003e0a8a000f82a48003e0a9a000f82a88003e0ab2000f82af8003e0ace000f82b88003e0aee000f82bf8003e0b0e000f82c78003e041a000f83e78003e0fa6000f80fe8003e03f6000f82f78003e0b7e000f821e8003e104a000f82fa8003e013e000f82f58003e0b26000f82f28003e0b32000f82ef8003e000e000f82dd8003e0016000f82e18003e0ba2000f82ec8003e0b9a000f82e38003e0626000f81818003e0eea000f817e8003e0fde000f81388003e0f1e000f83fe80bea001b01bf0006c10d4001b071f0006c1c64001b04050006c0cdc001b088f0006c113c001b012d0006c029c001b013900244002e0616000b81868002e0612000b81828002e0bde000b83048002e0b7e000b82e38002e0c1a000b82e18002e0c0a000b82e68002e0bfe000b82e98002e0bf2000b82ee8002e0be6000b82f48178a000f05a30003c107c000f04210003c0b4c000f02cd0003c16c4000f05b30003c16a4000f05ad0003c03540b39000580018001601f60005844180016083e000584ae8001607b60005838b80016000a000783d88001e0f72000780038002e0fba000b83ef8002e0fc6000b82238002e0286000b835d8002e0016000d80068003e0956000f81af8003e046a000f811b8003e00f2000f81ee8003e0426000f810d8003e03d2000f82498003e104a000f81938003e03ea000f82978003e007a00148006c2574001b00070006c111c001b00030006c220c001b041f0006c0f6c001b000d0007c00e4001f052f0007c0c9c001f01eb0007c017403d1) (ReplayFast.packedGroup 3 0x27821b8009e0006002784418009e083e0027838d8009e0e2e002783c18009e002a002780ef8009e0b72002780f88009e0b5e0027821d8009e0b420027805e816720047071b0011c1c5c004700230013c1d7c004f02ed0013c078c004f079d018d4008e0e320023838b8008e104a002380e78008e0ee60023817180c6a003b0385000ec0e240fdd001380698004e019a001382298004e087a001381c58004e06c6001381ce80f0a0023095d0008c11340023044b0008c1c040023082f0008c1bf4002306f50008c1c9c002306df0008c1c94002304430008c1abc002307150008c10cc0023064b0008c1c4c0023042b0008c1884002307170008c22040023061b0008c187c002306270008c18bc0023))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x230013c1f3c004f020f0013c009c005301cf0014c1d7c0053076b0014c0794005302710014c07c4005303ed0014c10ec005300a30014c02f400c9002782d68009e12ba) (ReplayFast.packedGroup 0 0x2300110011c15340047054b0011c151c0047))))
def a19 : List (Nat × Nat) := [(0,0x26108841c80d106782c412008902f007c01e005), (2,0x19e0b0050017801e005), (3,0x1e50e843820b1), (5,0x4c21ef834419e06e02f013c094046), (6,0x1b20d7054026412007103081780a00410180080020005), (7,0x22107203601ae0cf050026412008802f00b801e005), (8,0xe7444210007803b81c80d806b834019e0be05e02e015e0ac0540288140099049024011c08904202000bc04101f00c005c02d01480800300100078030010005), (9,0x4001ae0cf05f02bc12004101f807c020005), (10,0x7ba10007803901b00d7068033c1920be05c02bc12c09004482000bc03e01800a401e005), (14,0x1e40ef072033c15e0a2)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s20 := by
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
  exact h20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1211 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1211 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1211 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1211 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1211 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1211 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1211 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1211 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1211 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1211 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1211 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1211 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1211 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1211 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1211 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1211 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1211 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1211 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1211 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1211 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1211 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1211 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1211 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1211 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1211 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1211 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1211 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1211 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1211 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1211 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1211 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1211 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1211 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1211 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1211 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1211 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1211 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1211 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1211 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1211 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1211 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1211 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1211 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1211 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1211 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1211 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1211 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1211 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1211 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1211 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1211 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1211 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1211 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1211 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1211 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1211 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1211 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1211 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1211 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1211 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1211 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1211 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1211 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1211 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1211 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1211 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1211 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1211 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1211 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1211 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1211 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1211 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1211 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1211 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1211 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1211 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1211 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1211 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 25, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1211 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<5017) : outRef i%2≠0 → outRef i/2<1211 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<5017 → wantedMask (newAt (0+i.val))=get4 s20 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<5017 → wantedMask (newAt (64+i.val))=get4 s20 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<5017 → wantedMask (newAt (128+i.val))=get4 s20 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<5017 → wantedMask (newAt (192+i.val))=get4 s20 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<5017 → wantedMask (newAt (256+i.val))=get4 s20 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<5017 → wantedMask (newAt (320+i.val))=get4 s20 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<5017 → wantedMask (newAt (384+i.val))=get4 s20 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<5017 → wantedMask (newAt (448+i.val))=get4 s20 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<5017 → wantedMask (newAt (512+i.val))=get4 s20 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<5017 → wantedMask (newAt (576+i.val))=get4 s20 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<5017 → wantedMask (newAt (640+i.val))=get4 s20 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<5017 → wantedMask (newAt (704+i.val))=get4 s20 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<5017 → wantedMask (newAt (768+i.val))=get4 s20 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<5017 → wantedMask (newAt (832+i.val))=get4 s20 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<5017 → wantedMask (newAt (896+i.val))=get4 s20 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<5017 → wantedMask (newAt (960+i.val))=get4 s20 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<5017 → wantedMask (newAt (1024+i.val))=get4 s20 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<5017 → wantedMask (newAt (1088+i.val))=get4 s20 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 59, newAt (1152+i.val)<5017 → wantedMask (newAt (1152+i.val))=get4 s20 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1211) : newAt i<5017 → wantedMask (newAt i)=get4 s20 i := by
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
  · by_cases he9_14 : i<896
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
        · by_cases he12_13 : i<832
          · have h := newPg12 ⟨i-768,by omega⟩
            rw [show 768+(i-768)=i by omega] at h
            exact h
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
    · by_cases he14_16 : i<1024
      · by_cases he14_15 : i<960
        · have h := newPg14 ⟨i-896,by omega⟩
          rw [show 896+(i-896)=i by omega] at h
          exact h
        · have h := newPg15 ⟨i-960,by omega⟩
          rw [show 960+(i-960)=i by omega] at h
          exact h
      · by_cases he16_17 : i<1088
        · have h := newPg16 ⟨i-1024,by omega⟩
          rw [show 1024+(i-1024)=i by omega] at h
          exact h
        · by_cases he17_18 : i<1152
          · have h := newPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
          · have h := newPg18 ⟨i-1152,by omega⟩
            rw [show 1152+(i-1152)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
