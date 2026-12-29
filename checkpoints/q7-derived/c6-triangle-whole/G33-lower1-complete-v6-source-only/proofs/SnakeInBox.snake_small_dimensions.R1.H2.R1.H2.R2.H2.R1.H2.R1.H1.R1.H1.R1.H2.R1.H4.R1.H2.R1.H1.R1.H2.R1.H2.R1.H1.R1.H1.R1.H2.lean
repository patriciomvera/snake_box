import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x4295085076040507701db07cc1bb147c1b914701b706d851a14641b54290158101015b056817510fc43410dc13910c813710c443004d44130544153074c156055416808c423808c823008bc12b04a81ab06a41f607b41ec07ac1a4068419f067819d066417405c817005bc120047c11e else 0xce87f10cd08940cd47ef0cdc89144a511543dd0e543250a942242141d74215086021744510f643910a842201de1d2c1e207841fa202c1c120241c020201bf201d0f5438d0c8429c15d1d24160057c76f05087681d9d06000607530ccc32c0cb4331174d0e2431d0a6082420e08310c6) else (if page < 3 then 0x456113c44b50fb43a50cd42b46b61b1c94a28446c4251ca821b149482a4c9492a046a127f4a6e1a8c92927e85da22645d6267c5d8225c5d9226099e44ed12c43e90e842b050c1ffc511144050d13f899d13fc7f314007f4267113a43e4422109842543e10e642a874c103040a1d64952 else 0x1af8bbb1aac6af1a9cb891ac46a82e3c6a91ac0c102e3910b2c985dc2cd45df176cb331778c0d44c50ed14490680d143410d00b2f0d0c3420cf433f2cb113f43ad0b008802250908b852e0916a44b90af42301e30738b110724b0c0720b0b2c1d065053014b05281492b291084191160)) else (if page < 6 then (if page < 5 then 0x43cd0d429f4a7c29eca7129cca75304ca7229d0c123054cb545751362804a032fdca0446fcbbf26891d4471519a44d50f14348bb4251094024f492f24b092d24d0b9c24c893332c917d2c9c89f2274b3a22708a22ce48a12ce0cb0440d0b5200106c46dd198450913244050b31ae86c0 else 0x3940ea73934ece3938ea53b68e4f3a98ecc1a3469c1a4c6903a4c5c817245ca172cebe14505151458eb73ab4dc313bc4f013c842b3a3431f0c8422838f8e35473cc3c2a74a9e2a84a9f2a88aa52a80aa32a98aa7477117345211072a34a8c33251dd476d1d5471d1ba4671167451d137) else (if page < 7 then 0x3d30f7f3b78f4d3daced23d04ecf3d9cf7d3b44f403e00a6b29a4a673b14f343ab0f233d94f213da8e9a3a70f1626489942540e553c7ce513cf4e533c74f4b3c78f3c248c91724749193908f133c48e1022208892228f323cb8802200c8043cb0f2b37107e51fa0f101d887631d90f0a else (if page < 8 then 0x3c9d0393258c7031b4c6b31a8eef3fd0ee23fa0ee13fa8fe43074c193b64ed83b5d01b3028c002ff4bfe3acceb14024e5e3974e5c3f88feb38c0b7b2de8bae2e88bad2e98fac3eacba93f2cfad2ac0ab52ab0aad2ac8aba2ab8ab32ad8abb2abcab42adcab93b6cedf3d38edc3db0edd else 0x1110348091c1053e64f9c3e68f9d3e80fa13584d60357cd5c3e54d50353cd4e35350253e190203e0cf85407d0224130d3534d0d3334c8f77405501640610433468f70403900d404103f3458f6933d4cf433c8cf13d7cff74100f513fc504932e8f493d2104732b4ca7328cca43ca4f28)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x113c3fc0fdc4010fac3dc0f403c50ee83b20ea839c0e3c3800db835d0c6d1e03f80b813f10b053e88ac33e58a9a35a0d653548d3f34dcd203464d1233e0cca3300cb732b0ca231c8c313094c163020bfa2ef8a992a1ca7728649a3255c94d24d88a420507fd1ddc6c91acc5e114b0509 else 0x1e5478f1e2077b1cf47381cc87411cb07211c747141c246ff1bdc6ef1b886d51a0867c19d868719c06681980658191063a18bc624186c60a17f85ef16f45b716c05c216a85a31668593160c57915c456a1590559153454414e04e913704ee13584ce12f44ad128c49b125048e11dc46b) else (if page < 12 then 0x2d7cb562d30a5f2964a522990a4b290ca3928c0a1c279c9db27b09cf27009b426b49a7262498425f898e25e897525a89632578958242890423f891223dc8ef23988dd23488c822f08b1229887c21d8870220486b2170852212084020c8828208881c1f747d01f8c7cb1f0c7b61ea079e else (if page < 13 then 0x4cc49f848b53304cbc99b488132e4cb4924487532c4cac890485932a4ca47ed483120b4c9c6cc480d3254c9069e4801321174931e13e11f10d3d31a3500d283488d54342cd473418d2d33fccdf3368cd43394cce3238c893210c9231ecc5e315cc503194c493104c362f98b742db0b67 else 0x6bc1ac04f013104981210e14d644d54d514d50d364a4135233e928b4d4128a4d3ccf749fd34d49f934c4d2ccae49e92794d29349325d27849dd34831cd2744d1d34631c52674d14c0b49853434d08bef4980bc0495d33f4cf8b7e4950b294930aee4cd933548e53344ccca6c48c1332))) else (if page < 16 then (if page < 15 then 0x35e8d783608d7d35e4d772558cfb2c7081132bc7731dd4ade1dd0add1d6cc8131dc6cb32d0c9b1c98c8031d852b14a4b17110c4402b704422b68ad92fc0bd32f10bc20d383d730503d52f48bc32f04b2e0610acb2b1c11800740012cdcafa1bd46da1b343af0d843510d401c506e81b1 else 0x2e651e13284cb82684c6f2e589a04a7929d4a612914a3128000140162fec14f3844eb5478d3394cdcf634155054414cf3a3ce504a3ce10484118f193c70f1a40e8ef6412d03e40ececb3f38ec93a8cea03ec4fb03a8500a3ebd00839a1021403d00b3668ac03644d903634d8c360cd7e) else (if page < 17 then 0x87019a2dfc9fb102cff333ccca00774b9d1a809313fb8b34074801e3d60884008402006cc1960718d7b356419722081d60d341981f885c617101d53650ef52e78fe6392cf8e3cecf5c3bc8f892468eeb2aa0fe93e3c244246cbaf1d786bd1afc0072b6c88b4158154075020d356800d else (if page < 18 then 0x3450d870c705c70040d982e2cd951a20d8b2214b8d0c742061aa8212354ccf92facd9736387fe171480c0c78d892e5433b3610d7c080c5203e4433c3518aa92a90d9336147f63648cb60d1898f3190d80363c31a24442c43658c953984e65003801233b09fc3bd0e663588128084c207 else 0x4d58b41073cbe12f8c6c82f88be525080112f60883162889604cc32b2eccbe43628bec2e00b8635145c3006c1a61b28ff249d5268496125549891fc47bd202481523b4861232488922f493921f4d0128e415d1f02fa8746)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x224ccc04dd433036ecd904dd4d972ad937514983c722ad3754dd537528a87ef08e4da51e993754dd415e4dd5375363cd9d28a53752a64d984dd50781ae0ab026800102a6820b2e38b8f0cf00152fd8b8908e09b34dd412a000463c0d14895067ccf336f095636f4b600d4416a2af400d else 0x4dd53754dd53754dd53754dd53754dd53754dd53751f093754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd537507753754dd53754dd48a720642140cd13754dd4ac01d745181ad46c24dd4daf36e5375366d3754dd53754dd537508dd3754dd53754dd4abf) else (if page < 3 then 0x4dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd5375355137536c13754dd53754dd53754dd53754dd53754dd53754dd53754dd4017218019d4dd448210507044dd5375 else 0x4dd53754dd53754dd488c4dd53754dd4da34dd53754dd537536313754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd5375367c78136c537536a8f0f4dd53754dd53754dd53754dd53754dd53754dd53754dd537500393754dd537521fc7f34dd42074dd5375)) else (if page < 6 then (if page < 5 then 0x4dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd537539fd3754dd53753c547f14dd53754dd53754dd53754dd53754dd53754dd5375413cc734dd5375355d3754dd53754dd53754dd53754dd53754dd53754dd53753c383234dd53754dd537536793754dd53754dd5375 else 0x4dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd41d34dd4cf24dd53754dd4db44dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd5375) else (if page < 7 then 0x4dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd45274dd53754dd53754dd53754dd4da04dd53754dd53754dd53754dd53753645375 else (if page < 8 then 0x4dd53754dd53754dd53754dd53754dd4dad4dd537536ad3754dd53754dd53754dd53754dd4d954dd53754dd53754dd53754dd53754dd53754dd4dac364d3754dd53754dd53754dd53753a013754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd5375 else 0x4dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd4da64dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53750ccd3754dd5375)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x4dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd5375 else 0x4dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd5375) else (if page < 12 then 0x4dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd5375 else (if page < 13 then 0x4dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd5375 else 0x4dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd5375))) else (if page < 16 then (if page < 15 then 0x4dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd5375 else 0x4dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd5375) else (if page < 17 then 0x4dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd5375 else (if page < 18 then 0x4dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd5375 else 0x8ae4dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd53754dd5375)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x23a1118e842e3809c01e008003a01a00a00323809c02e00f004001d00d00523809c02e00f004001d00d00323809c02e00f004001d00a0033d00e806c01b6c07601b005db01d807c0376c03e01b005db01d80740376c03a01b005f601d00d802ed807c03a01bec03e01d00dfc03a01b005c642231804c00e004001900b00500111804c016007002000c80580291804c016007002000c80580111804c016007002000c8050011900b8054013dc0ae03700bd902b806402f5c06e01f00bd700f805c00f5c06e01900bd700c805c00f5c03e01900bee01f00c805fe01900b801f500e806402b1004800c0040011007003001110048014006001100700300111004801400600200088038019100480140060020008803801110048014006002000880300110804401a009c405e011007cf017807c01f3c05e011007cf00f804401f7807c02200f9e011007801ef008803c00f3c02200f005fc02200f005cd016807401b3405a011006cd00e804401b6807402200d9a02d006802ed00e80340173402200d005da011006802fa011006802e1408a02500a803400e006002e8812402200992029008802648064022009a4032011004c9008802400f48044012007c8044012007,0xe120dfc0de60d820d1e0cba0c560c290bfb0bcd0b9f0b710b430b160ae80abb0a8f0a790a1509b1094d08e908bd088f08610833080507d707a9077b074e072206f50691062d05c90565050104d404a70479044b041d03f003c203950367033b030d02df02b102840256022901fb01ce01a2013e011000e200b400870059002c0000) else (0x7102080c4023c4082031014c101880a4023c4082031016c101880b40230406202d014c101880bc0230406202f016cbc25b2f094cbc23f2f08ecbc2332f088cbc2172e05700f806002f015009801d2e05701b807c03001780a804d2e05701b806002f015009801d2e05701b807c03001780a801d2e05701b807c030017809801d2d094cb423f2d08ecb42232d085cb015803c01800b40540240064b015806c01e00c005a02a0124b015806c01e00c005a02a0064b015806c01e00c005a0240067a02d0158037580ec05e02bd602d015802f580ec05a02bec05a02b005eb01780b4057780b405600bec05e02d015ca423f2908eca423329088ca015003801800a404c0240044a015006801c00c00520260124a015006801c00c00520260044a015006801c00c00520240046701b80bc04fb80bc04e007ce02f014809f701780a404f25081c9014806401600a004a0220026a02d0148097081040420118202100c80460808403a0118202100f80460808403e01d8f84763e1198f84463c09e01f008003e01a00b003a3c09e02f00f804001f00d003a3c09e02f00f804001f00b003a3a119,0xd170ce90cbb0c8d0c5f0c310c030bd50ba70b910b7b0b650b4f0b390b230b0d0aa90a4509e1097d0919090308ed08d708c108ab084707e3077f071b06ee06c0069206640637060905dc05af05990583056d055704f3048f042b03c70399036c033e031102fb0297026a023c020e01e001b20184016e0158014200de007a00160000)) else (if page < 3 then (0x282137a084be8212da0847e8211da0846682111a0020008203e01e00e0060020c104081040438208102080c70410204101ce08104072021c102080e40638208102080f70408203d010e0810407a031c1040810407f8204101f80c70408203f01ec101f80bc03ffc08203f01bff02080fc0770407e03b00fc101f80ec05f0407e03b01bfd02080f403bf408203d016c101e80b403bf408203d01ac101e80d403b0407a035016c101e80ec03b0407a03b016c101e80ec06b3b097cec25b3b08fcec23b3b088ce817403e01e00ec06402a00d4e817407a01f00f00760320154e817407a01f00f007603200d4e817407a01f00f007602a00d4e817407a01e00ec06402a00d4101c80a4033e408203901ac101c80d403304072035014c101c80dc03304072037014c101c80dc06b37097cdc23f3605b00f8070037019009802d3605b01d807c03801b80c802d3605b01d807c03801b809802d3508fcd423b35088cd016807401e00e006a0320124d016807401e00e006a03200a4d016807401e00e006a02400a7501a80cc04bd80dc06a033,0xc7a0c640c4e0c380c220c0c0bf60be00b7c0b4d0b1e0aef0ac00a910a620a330a0409d509a609770949091b08ed08bf089108630835080707d907ab077d074f072106f306c506af06990683066d065705f3058f052b04c704630435040703d903ab037d034f0321030b02f50291022d01c901b3019d0187012300bf005b002d0000) else (0xb0038010006102f01700a0020c205f02e8147f817c09e01ffe05f02b807ef815c09e01ffe05f02b813ff817c0b601fbe05b027807ff817c0b604fc205f027807f0817c0b601ffe06102f816f0817c0b604fae8496b80dc03e01800ba05a02a01330817409a01dfa06102e8137e81740b601dba05b0268077e81740b604dc205d02d8077e81840ba05bad84b6b611dad03680f405e02e016c09401aa9840f881840a2011e205102680470814409a011e206102881378814409e011c205102780468813c092011a204f02680478814409e04da784be9e11da784469c06e02f014009e04a023003a9c0ce03701780a004f025003b3c09e04b007e781bc0a204fcf02f814409f4d0a0d3425b4d088d342174c06601b00b80500268128019ac0b604b005eb02d813c097ac09a04b005e5816c09a04bb604d025802f5816c09a04bb604f026812e8e103c7033811c00f8e057023801f1c09e047003e7027811c00f8e067024811e8a125a2840e8213b,0xb640b000ad20aa40a760a480a1a09ec09be099009620934090608d808c2085e0830080207d407a60778074a071c070606f0068c06760648061a05ec05be059005620534050604d804c204ac0496043203ce039f03700341032b031502ff02e902850257022901fb01cc019e01700142012c00fd00ce009f00710042002c00160000))) else (if page < 6 then (if page < 5 then (0xbe8476fa119be03f010007d03d01d00b803cbe03f010007d03d01b00b803cbe03f010007d03a01b00b803cf606b02d80eff81ec0b603bfe07b03580eff81ec0d605bfa07b02d80efe81ec0d603bfa07b035816ff81f40f605bfe07d03d81aef2137bc84b7f81dc0ae037fe07703380dff81dc0ce057fe07903b80deea15dba03d00f807803a81c80c8054fa07903a80d6e216bb88586e214db884b6e211db88466e00f004001c40dc06c0340142e00f004001c40dc06c03400c2e00f004001c40dc06c02800c2e00f004001c40d806802800c3f81bc09e02fde06702780bf781ac09e02ffe06f03580bff81c40de04fe206f03380bf881bc0d602ffe07103781aeda145b603b00f807003681a80c804cfa06d02680b7881b409a02dfa0710368137681ac09a02dfa06d03580b7e81b40d604de206d03580b7881b40d604dfa07103681aed611fb58446d40ea03d01b80d806b02500aac6103b0856ec214db084bec212db0847ec2111b003800c205e02e01600a0020b0038010006102f01700b0020,0xc100bfa0be40b800b1c0ab80a8a0a5c0a2e0a0009d209a409760948091a090408ee08c0089208640836082007bc078e07780762074c07360720070a06a6064205de057a054c051e04f004c2049404660438040a03f4039003620334030602d802aa027c024e022001f201dc01c60162014c01360120010a00f400de00c800640000) else (0x3841820a1048f08304142099c10508264123c20c105082770414209d048e0828413a099e1060828413f820a104f82470414209f04ce0828413e09dde050027c134096047007b7817c0a004f826812c01ede05f028013e09a047007b7817c0a004f825811c01ebf04f826c12f780a004e826812808c00e6e028013a09a04a0230039b80bc04e826812808c00e6e02f014009d04a02300397e0bb04f826f6813c09c04d824811401ada05d0270136092045006b6817409e04d824811401abb04f8274137f20d905c8267601700a004c8258128088b8050026412c09404400636014009904b0250110018d805c028013209404400635816c09e04b824810c016b704f826412f600a004882381180880086802c012208e04602200215c09e048023c1140860076782bc13e08fcf057824411f810b1e0020008103f01f00f00700304081c40c20418103c8184083020790388106040fa061020c081f40e20418103e81e40830207f0308106040fe071020c081fc0f20418103f81f40837f0b8dfc2837f097dfc23f7e07f02000fe07a037017807d7e07f02000fe076037017807d0207f03d81befa179be85c6fa16bbe8586fa15bbe8536fa13bbe84befa12d,0xde60db70d880d590d2a0cfb0ccc0c9d0c6e0c3f0c100bba0b640b0e0ab80a890a3309dd09870931090208ac0856080007d107a2074c06f606a0064a05f405c5056f051904c304940465044f03eb03bc038d035e032f030002d102a202730244021501ff01e901d301bd015900f500c600b0009a0084006e00580042002c00160000)) else (if page < 7 then (0x1820bf05b82bffc1820bf05de082fc17609fc105f82ec15f820bf05d82dff41820bd04efe830417a0adc105e82b413bfa0c105e82d7f41820bd05de082f417609dc105e82ec15bfe0fb05f82efe817c0bc05d82c815403afa05f02f01760b204d00ebe81780bb05902a813403abf05d82cc1377e0bb05982afe41820b904cfc83041720a9f906082e416b820b905a82a7e41820b905bdf82dc14e097bf05b82cc12f7e0b7059829ef01700b50590290128034f405e02d41640a404a00d3c81740b60598288124032f106082c4123e20c105882a7041620a9048f883041620adc105882b4123820b105682a7c41820b1057e082c415e0a9c105882bc15bdc0be05802bc1540a60177702c015e0aa053023805ddc0be05802bc15408e0177702f81600af053023805d7e0af053823fbc15e0ab053df82bc1560a7ec05e02c015a0aa0520232f01600ad055029011802cec05e02b41540a404600b3b01780b0056829011802cbf05d82bc1577a0bb05682afa815c0ac055828811402aea05d02b01560a204500aba81740ae055828811402aeb05782b4157760af05682afa01700b00548298148088b805802a414c0a404400a3a01700b00548290110028e907382a414f6c0ae054029c1440860137302d81500a7051021804dcc0b6057029c1440860135b82bc1520a7,0xf410f120ee30eb40e850e560e270df80dc90d9a0d6b0d3c0d0d0cde0c880c320bdc0bad0b7e0b4f0b200af10ac20a930a640a350a0609b0095a090408d508a608770848081907ea07bb078c075d070706b1065b060505d605a70578052204cc0476042003f103c2036c031602c002910262020c01b60160013100db0085002f0000) else (if page < 8 then (0x3c41d20e7054fc83c41d20e7f607703a01ce0c6053019a000e106f03701b00d00304001c20de06e03601400608003841bc0dc06802800c10007083781b00d00500183841ba0d9050f083741b20d1ff06f833c13ffe0df06d833f841be0cf04fff83841be0cfe106f835c19ff80e006e83681a80cc02e7003741b40d406602700b9fa0e106e8277f41ba0db04ef083741b609dfd07083741b7f40de06e036c19409a02d7c03801b20d606a03200b1c00d906b035019009802c7c03641ac0d406402600b1f20e106c8267841b20d704cfc83841b20d7f10708344123e20d10678247841a20cf048f883841a20cfff077837c19fdc0de068033c1940c60477703781a00cf065023809ddc0de067832818c08e02777837c19e04fd1067823c09fde0d1067813f4419e0c7027f7834419e0c7df068833c18fa20cf065813fac1b60cf065f3835c19e0c7808304142041808304162041c10588284083820b90508107041720b1020c041820bd020e082f4142041c105e82c4083820bd05c8106020c105f81070417e0a1020e082fc162041c105f82e4083820bf05e8106fc1760af04fff830417e09fff06082fc15f820bf057827ffc1820bf05be082fc16e09f,0xdea0dbb0d8c0d360cdf0c880c310bda0bab0b7c0b4d0b1e0aef0ac00a910a3b09e509b609870958092908d3087d082707d107a207730744071506e606b706880659060305ad0557052804f904ca049b046c043d040e03df03b003800350032102f202c3029302640235020601d601a701780149011a00eb00bc008d005e002f0000) else (0x4b805e440231e00f85002c041f20e1060c041f20f1060c041fa0e1060c041fa0f1060c041fe0f9060c041fe0fd060c001fe0fa07b03b81bc07e8003fc1f40f607702f80fd0007f83e81ec0de05f01fa000ff07b03b81bc0be03f7f83ec1ee0bf8003f41f40f407603700f90007e83e81e80ec05e01f2000fd07d03d01b80bc03e4001fa0fa076037017807cfd07a83b41bbfe0fb07582effc1f60eb06dfe83ec1b60bbfd07d83ac177fa0fb075836ffc1fa0fb06dff83f41f60eb8003e41ec0f407403600f10007c83d81e80e805c01e2000f907b03d01b00b803c4001f20f60740360170078f90748364173f20f50748367e41ee0e906cfc83dc1ea0d9f907b83d41d3f00f707903981ac0b603b7f83dc1ae0b7ff07b839c1aff20f7073835ffc1f20f706bff83e41ee0e7fc07a83c81c80d405a01d3f41f20f505ac001e20ee07603a01a00708003c41dc0ec07402c00e10007883b81d80d005801c2000f107703a01a00b00387883b41d20b1f107683a41a3e20ef07683a7c41de0cf057ff83c41de0cfff07883bc1d7f80ed07503901980ac0367e83c41da0adfd07683ac15bfa0f107683afe81dc0ec075832815406af807803a41cc0e406401a3c01d20e60720320150068f807483981c80c805401a3e41e20e9054fc83a41ce0a9,0xeef0eda0ec50eb00e9b0e6b0e3b0e0b0ddb0dab0d7b0d240ccd0c760c1f0bf00b990b420aeb0a940a650a360a0709d809a9097a094b091c08c5086e081707c0079107620733070406d5067f0650062105f205c30594053e050f04b80461040a03b303840355032602f702c802990243021401e501b60160010a00b4005e002f0000))))) else (if page < 14 then (if page < 11 then (if page < 10 then (0x9c04c0214038018fe04281f8027f808503e004fcc10a013f004281c0027c0085030004f3810a04e009dd0214074013b604280d80276808501a004eb810a02e009d60214058013a804280a00273c08500f004e7010a01c009cc0214030013f30480214021c60e073c19dcf02772c195cb02571c18dc7023704181c1020404103fe07ffd03efd81efe40f3ee077f503af981cfc40e3de06fed036f581afa40d3ce067e1030ef817f740bbb605bd902ceb815f440a37e03fbd01edd80eee40736a035b3019d880c6bc05f5a02dab015d480a69c04f420219f00fce80766c03732019,0x70406c80699066a0648061905ea05bb058c055d052e04ff04d004a104720443041403e503cf03b903a3038d03770361034b0335031f030902f402df02ca02b502a0028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x16c0a804280d8051680a804280d00515c0a804280b8051580a804280b0051fc08503f008ff010a07c011fc02140f0023f3042808fc010a070011f002140c00238502a808f3810a04e011dd0214074023b604280d80476808501a008eb810a02e011d60214058023a804280a0047fc09e04281f803df809e04281f003df009e04281e003de609e042807a7810a07300f78027810a07000f4f02140ca01ee004f02140c001ece04f021409c01eba04f021407401eb604f021406c01eb404f021406801eae04f021405c01eac04f021405801ea804f021405001e9e042808c03dfc09c04281f8039f809c04281f0039f009c04281e0039e609c04280727010a07300e78027010a07000e4e02140ca01ce004e02140c001cce04e021409c01cba04e021407401cb604e021406c01cb404e021406801cae04e021405c01cac04e021405801ca804e021405001c9c042808c0393c09c0428078039fc09804281f8031f009804281e0031e609804280626010a07300c78026010a07000c70026010a06000c67026010a04e00c5d026010a03a00c5b026010a03600c5a026010a03400c57026010a02e00c54026010a02800c4c0214046018,0xda10d650d290ced0cb10c820c530c240c020bd30ba40b820b530b240af50ac60a970a680a3909fd09c109850956092708eb08bc08800844080807cc07900754071806dc06ad0671063505f905ca059b055f053004f404b8047c0440040403c8038c0350032102e502a9026d023e020f01d30197015b011f00e300a7006b002f0000)) else (if page < 12 then (0x3c019c085038013b3810a06502770033810a0600277f02e810a07e01d7e02e810a07c01d7c02e810a07801d7982e810a03aba04281cc075e00ba04281c00757408503280eb8017408503000eb3817408502700ebf816c08503f00dbe016c08503c00dbcc16c08501b7802d810a07001b7002d810a06001b5b02140aa036ce05b021409c036ba05b0214074036fe05a02140fc034fc05a02140f8034f805a02140f0034f305a02140696808503980d3c016808503800d38016808503000d33816808502700d2e816808501d00d2d816808501b00d3f815c08503f00bbf015c08503e00bbe015c08503c00bbcc15c0850175702140e602ef005702140e002eae042819405dc00ae042818005d5c08502a80bb3815c08502700bae815c08501d00bad815c08501b00bad015c08501a00bbf815808503f00b3f015808503e00b3e015808503c00b3cc1580850165602140e602cac0428194059c00ac04281800595808502a80b33815808502700b2e815808501d00b2d815808501b00b2d015808501a00b2b815808501700b3f815008503f00a3e015008503c00a3cc1500850145402140e6028f005402140e0028e005402140c0028ce054021409c028ba0540214074028,0xe160dda0dab0d6f0d330cf70cbb0c8c0c5d0c210bf20bb60b7a0b3e0b020ad30a970a5b0a2c09f009b40978093c090008d108a20866082a07ee07b20776073a06fe06c206930664062805f905bd058e0552051604da049e0462042603ea03bb038c035d032102f202b6027a023e020201c6018a014e011f00f000b40078003c0000) else (if page < 13 then (0x18d0c431b02d806d888c1a235c4460fc4060d8d0168034c1c5f9117e0e2fde0c2fcc5c0ae0175fa2f288b6fd179efc17962c05600b2f31744453798ba7790ba31402a0051748b7a223ba05bb111dd02dec440a20115bc2d3887ede16a6dd169e1e04f007ad4164c43b698b270e0270039648aff0c02600315f8ad2213848124012ad0555fe07e02140fc07cfe07c02140fc078fc07c02140f8078fe07982140fdfc08503f01cff01e608503e7e02140f8073f807982140f1f008503c01cff81e008503f01c3f01e008503e01c3e01e008503c01c3cc1e00850387802140e6070fe04281f80cbf808503e0197e010a078032f982140cbe00850380197f81c008503f0183f01c008503e0183e01c008503c0183cc1c00850307002140e6060f007002140e0060e004281940c1e608502aff033810a07e0277c033810a0780276702140e604e,0xa210a0909e509c009a80990096c0947092f091708f308ce08b6089e087a0855083d0825080107dc07b7079f077b0756073e0726070206dd06c506a1068906650640061c060405c8058c0550052104f204c304940465043603fa03be03820353032402f502c6029702750246020a01ce01920163013400f800c900a7006b002f0000) else (0x2b007802f600f005c700b801e3803c00f1c012007b802400f1804e7e07f01fbc91dfe7c07e01f3bf1dae7807c01e3b51d544e7da8eaf3903c80e5d58e82271eac743ea873f138f543a0ce00f003874239689afa11cbfa01cac4d7d00e5bcf8e573503a80d5cb8e32267e58717133f2c38cf2a38bccc0e603371838189978b1c044cbc58e073203900c9c08dda261e046efe006ed9801c0060ddc6d912deee36dcb40da02d6da362895f6d1b1f6c1b165606b015b631ac44ab2a03500a9ac0d3624fd6069dd5c69b93819c04ed38687126c980cc02668833989264806401232f192f2e19272518d4477928c6f920c6b1d02e80758d8c42237c6c623,0x7d607b607970776075507340715070206de06c606a2068a066606410629060505e005c805a3058b05670542052a050504ed04d504b1048c0467044f0437041303ee03c903b1038d036803500338031402ef02d702b3028e0276025e023a021501f101cc01b4019c01780153012f010a00e600ce00b6009100790061003d00180000)))) else (if page < 16 then (if page < 15 then (0x11a08589042d182164c10b1608587042f3019f5039ef035812f681ac057bc0da06bce047013ef033809f7819c08fa40ce027d2067023e5012f5032ed032d880e406a0330190045cc0d7ac0cf94047cc0cbac0cbec0b601bba05b00ddd02d812fb815c02f5c08e017ee057023df02b805ef815c08f640ae047be05902bf502add02ad902ad480e405a02b01500256c027cc0b754027cc0ab6c0ab5c0ab740a204d92047004e9024811e8812408f46033015809c048023801a8806402a0130090004ca055ca04dca049cc0475808e5011e6013d804ee013a804e580ac0175806c0172c01e00b,0x725071006fb06e606d106bc06a70693067f065e063d061c05fb05da05b9059805770563054f053b04f104dd04c904b504a1048d046c044b042a040903e803c703a6038503640343032f031b030702bd02a902950281026d025902450224020301e201c1016a0120010c00f800e400d100be00ab0098008600740062004100210000) else (0x1c7033813f941c095838e0cf033cb424e0e581aef80fc04001f40f4079036010406bc107083781b00d005881825a12b01fc0be04fbc03e010007d03c81d80b004101af9313ff7f13ef6b13cf57139f43138f2f135c08044012005001800963065831c0e406402a012c08e02200900124e124071c0af27092038e007ec05802b41540a40467d02f81760b2055026b9c1c6ce865fce465df3059fd83cfdc1e7ea0f3fb07582afbc1d60abfb07783afb41d60abfb07683afbc1da0ebe7063829fdc1ce0a7e9073829fdc1d20e7f207503981c80a2f3075f9839fac1cff60db04dfd836c197ba0db04dfb835c12fae0c704bfb835c18fbe0d7063ec835c12fee0d906bec835c18fbe0d906bf903681ac0d404979836fcc1afb60d7e606b03381900c70437303581900c7043011b9410baa085cd042e482169410b2a085,0x9d509b2099c096b093a08c90872083407c307ab0793077b0763074b073306e9065e062d05fc05b3056a0554053c0524050f04fa04e504d004ae048c046a04480426040403e203c0039e037c0340032b0316030102df02bd029b027902570235021301f101cf01ad018b014f013a0125011000c7007e00690054003f002a00150000)) else (if page < 17 then (0x9702b80ce04701f00c005e00e8e016c09a04101e007402200c005c9c0e70275f81fc08003f81b80ae04f01f00de6807c03c01c80d406601e00e006a03200a4cc2480e3833e7008003b81d80d005801c2480e3833c0cf1c04e017008203b010007c03a00c9a84cc071037813f8c12e03701ac05e02d00fcd4266037813c05fc7073833ee809801820a104281740b604dcc036017009e04d025010405a020008803801926833810a04f0027e83c41dc0eb07403041611603f41d60c10580214059cb0670214009b60ce04280122e1080304140085027803c0171405c02500f005401d00d005001c00c005c7422e06082b410a06b015802fc41820a0048823810b3f03f41f40f6077030417607eac04501b009403c01800b405401a0070030017820bc05d82bc15a08501642012f07803041780ad04282000e206e02800c00580200070032e810a06a03301680ac03a0095702280dc04a01f00c005e02a00d003801800b8a01d00b005302140510e036c1780a004280736c1780a004e82140398209e04e02040bc05c020808003e01d00d0038019a70ce6085ff07903bc1c80cf0514d426603f81bc09fc706b833f7c19e08f8003fc1fa0eb06f033c17de00ed07503901980ac8003c41dc0e806802c3c81de0e406782bc1450007e83e81e80ec05e45c0ee05f02c014c08e0174001c20de06c03401413803b81d80e806082bc10207f020f2c1b60cfff07983b81bc0bebe04f007e082dc15e0aa054823805d33071c1ae04f9b01d807c03801b80c804d6004001840bc0580280082c008003081780b805001055400500180099c0ae0478b01d60bc058029011802c9684ac0f388024009e030010004401800888014006002000880380190005e02080f8078038018008003e01a0074fc0fa07703841bc0c105f01fa5c0ae03901b80c803e01d80dc06002f011004801c004,0x155014ec147b145713e6135b132a12d212a1123011f2119b115d113a10d4103d0fff0fa90f510f210ef20e8d0e030d9e0d550cf00c590c030b360ad30a3c09f109a6095d08b90894084b080d07ea07c80771072806de0695064b05f305a90537051404d804b70461043003d90382032b02f902d80280025c01f801a1011700b20000) else (if page < 18 then (0x6c7039ce00f207883ac1c20cf05682173c1820ad05002140217401fa0e1060828010a01ce847192aa08b825c0ae037010407c0300168038009b1010bfc0e004281c80be05a027ec63398216e8027810a01ef405e02e016a0858b038210107f82140599c085039016809f9e0b0050021402110028010406002d00e804401d0a07b02f813c03f74047423611708b01fe0c105f82140dc04100f803a000ff07d037817c08503f70307f02140fc072ddc6c502d015b4d0217c81ce0ce042c580bc05d02c015c08501600aae802f01740a004f02140391602f016008501d80bc057e20e106082c010a0108003fc1f40f206f02bc10bbc0be04ff00560214082031008f302d81500a7042d782b4154090042c7813c07f027810403e01a008803bf817409c04281f803e01b8003fc1f40ee06f02fae00f004001fc0e206c0278104023c707e03c81cc0cf04281f3f81f80f00428204083fc0fc04282040e2041e003c810bfa0b005682a810be608502080e4053f80f007683a810b7007983c015a0aa04282000fa06bf105782b4154085008f982e010a0348003cc1bc0dc068028010a060fc06e8368138085f306702164010a0108b81dc0ea06082c015e0ac053023810a02eb10480214060010cea085e84719035019a000fb07b83c81e20e106f035019e0a00497903841be0d4067824aaa04b815c06e01f00c005e02d014803800955009e02f00780127008003f41f20f207883b81c80d005802880e13509984b42560bf03f810007f02780f806fe40f1077839019e0a2ff079037c1a80cf0497041fe0fa07b03b81bc07e8802400a0030014808002200e003cb815c03e01800bc04600e880240092047018008002200e,0x1373135b12f612ad125411ad1195113f111a10e810ac106110250fe90f850f490ea20e4b0e0c0dda0dc20d930d2e0cd50c7d0c340bdd0bbc0b730b370afb0a8a0a3409ea0979092208d90890086d083107f507b9074806ff06d0066c0630060e05ec05600524050c04da044f04060379033a02a1021501cc0183012c00bb00640000) else (0x1bbc4e617c08083fc1e40e4070028010a08003701700aa04f016ed82141000550274001f408504001b80aa00b9f04282000abfc08504001568010a055010d08214100055e10428156000fd07d837810a07e02a80c2aa00bc02200f0024281ec0abfa0f106082b410a02cfc07002f014008502a8072140aa031016c400a004101800b403a011003c700b804101680740280119802c00e004001780b80580286702140abfa0f207883ac1a00cf05802176381680adb1c4ca24e079013b398330190071028813e7313283f01ac0ce04281f2e8027010a01cd620d403501980c80540260120044004d385d0124828410a00d005eda3629a70d362550e385881ac0cf06581c80c804b0116c7132871c1e40cfdde261db625bd3a24fd1224dd8e257b24219ad0211b4c21db7421fc9023bbc8229c68237c1822fc40235d0c249bf022ddd86afd8e272d8e0f3d8e212d8e055aa8023,0xa8d09bf0983092c08fd08ce089f0870084e07ea07ab0789074006ea06bb06570600059b0579051604f104b20466040e03dc035c0303024f021001f801e001c801b0019801800168015001380120010800f000d800c000a80090007800600048003000180000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1202 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<4950 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i else 0x800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000028004001100000000000000010000002100004000102080000000200000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4951 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4951 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4951 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4951 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4951 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4951 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4951 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4951 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4951 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4951 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4951 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4951 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4951 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4951 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4951 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<4951 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<4951 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<4951 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 50, refAt (1152+i.val)<4951 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1202) : refAt i<4951 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<4951, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1202) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4951, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1202
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20b80b68082e055a020b81538082e0562020b81598082e0dda020b83788082e0dd2020b836c8082e1072020b84448082e12a6020b84438082e11be020b82168082e071a020b81c88082e0f6a020b842f8082e081a020b821c820a2004f09410013c181c004f072b0013c1b8c004f07e90013c1e2c004f07190013c1aec004f07290013c23d4004f07270013c236c004f06b70013c1b04004f06c70013c1b44004f06e10013c22d4004f04cf0013c1334004f07790013c1e24004f09570013c256c004f04c90013c2224004f07390013c11b4004f00270105c254c041704950105c2524041708e70105c166c041700ff0105c25340db1002783038009e116a002782678009e12b60027839c8009e08da002784aa8009e0e6e002784ab8009e12b20027839a8009e0e520027847a8009e0e4e0027846d8009e1256002783598009e0ef6002782b58009e0caa002784818009e11e2002783e98009e0d1a002783438009e0cfe0027833b8009e0cde002783338009e0cbe0027832c8009e1236002784ae8009e0c9a002784a08009e0f12002783bc8009e004e020b83cb8082e106a020b83eb8082e09b2020b80f68082e0402020b8105810d61112043583c5810d6107204358264810d60e5a0435831f810d60c9e04358324810d60c8a04358320810d60c7a04358395810d60dc6043583f4810d60dbe0435838c810d60d760435835b810d60d8204358363810d60dae0435848c810d60daa04358365810d6099a0435823c810d6110e0435846f810d6119a0435821a816ce094205b381be816ce072205b382d9817760bba089183428224611ce089184488252e10d2094b8079820020e730955039cc1cdc0e730957039cc25640e730735039cc1ca40e7308f5039cc1c9c0e7308db039cc24ac0e7306b3039cc1dec0e73056b039cc19540e730903039cc23c40e7307d3039cc1a340e730687039cc19fc0e730677039cc19bc0e730667039cc197c0e730659039cc246c0e73095d039cc19340e730941039cc181c0e730789039cc1de40e730027039cc1e5c0e730835039cc1f5c0e7304d9039cc07b40e730201039cc0a2c0e73094f039cc1cac0e7306e3039cc1e2c0e730719039cc1aec0e7306b7039cc1b040e7306c7039cc1b440e7306db039cc1b9c0e7306eb039cc1fb40e7308b5039cc13340e73073904a5c1bb41297027b04a5c127c1297014d04a54009e0ef6002782b58009e0caa002784818009e11e2002783e98009e0d1a002783438009e0cfe0027833b8009e0cde002783338009e0cbe0027832c8009e1236002784ae8009e0c9a002784ab8009e12b2002783948009e11ea002783938009e11b6002784958009e12aa002783598009e129e002783278009e123a002783038009e0e56002783718009e0f160027838c8009e0d760027835b8009e0d82002783638009e0da20027836d8009e0dce002783758009e0fda0027845a8009e099a0027839c8009e0e6a0027839b8009e12c2002780f68009e0402002781458009e004e095f83768257e04f6095f824f8257e029a08408013c2584004f077b0013c15ac004f06550013c240c004f08f10013c1f4c004f068d0013c1a1c004f067f0013c19dc004f066f0013c199c004f065f0013c1964004f091b0013c2574004f064d0013c181c004f08b50013c133c004f09410013c255c004f002704afc166c12bf08fb04afc00b412bf095b04afc243412bf08eb04afc1de412bf078904afc222412bf04c904afc244c12bf072b04afc1b8c12bf07e904afc1e2c12bf071904afc1aec12bf072904afc23d412bf072704afc236c12bf06b704afc1b0412bf06c704afc1b4412bf06e104afc245412bf06df04afc1b5c12bf091904afc1b5412bf06cb04afc133412bf044d04afc253412bf08df04afc1b6412bf086d04704009e12aa0027839b8009e12ae002784ac8009e0e6a002783948009e11ea002783938009e11b6002784958009e0d66002783bd8009e0ad60027832a8009e1206002784788009e0fa6002783468009e0d0e0027833f8009e0cee002783378009e0cce0027832f8009e0cb20027848d8009e12ba002783268009e12c2002780f68009e0402002781458009e0ef2002783c48009e1282002783038009e12b6002784448009e129e002783958009e0dc6002783c58009e0e320027835d8009e0d6e002783608009e0d8e002783688009e0db6002783738009e0dd6002783f68009e0fd20027836f8009e0dae0027836a8009e0d960027845a8009e099e002782668009e0e72002784b28009e004e095f82268257e08da095f84348257e119a05b28013c1cdc004f07390013c181c004f08b50013c1334004f072b0013c1b8c004f078b0013c1c64004f06bb0013c1ca4004f08f50013c1c9c004f08db0013c1adc004f06c10013c1b1c004f06d10013c1b6c004f06e70013c1bac004f07ed0013c253c004f09550013c255c004f09590013c1cd4004f092b0013c1acc004f077b0013c15ac004f06550013c240c004f08f10013c1f4c004f068d0013c1a1c004f067f0013c19dc004f066f0013c199c004f065f0013c1964004f091b0013c2574004f064d0013c07b4004f02010013c0a2c004f09650013c2524004f07790013c1e24004f09410013c256c004f08890013c1324004f072d0013c18fc004f064f0013c1924004f06450013c1904004f063d0013c2434004f09130013c2454004f09190013c133c004f04790013c258c004f09530013c237c004f08cd0013c257c004f03910013c2384004f05b30013c2044004f00270473425960dda096580a5809ea12c7095504b1c1cdc12c7095704b1c256412c7073504b1c1ca412c708f504b1c1c9c12c708db04b1c24ac12c706b304b1c1dec12c7056b04b1c195412c7090304b1c23c412c707d304b1c1a3412c7068704b1c19fc12c7067704b1c19bc12c7066704b1c197c12c7065904b1c246c12c7095d04b1c193412c701ed04b1c080412c7028b04b1c256c12c7060704b1c1cac12c706e304b1c1e2c12c5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x77b0187c1e2c061f08390187c0e4c061f03910187c239c061f03890187c0e1c061f03830187c0e3c061f037d0187c0e34061f016d0187c05bc061f015f0187c132c061f07830187c1df4061f07790187c1e24061f06d90187c082c061f04350187c1ed4061f08670187c10cc061f07bb0187c1edc061f07d70187c1e5c061f030f021cc10940873082d021cc1364087304a9021cc1044087304a3021cc0f0c0873043902b5c15ac0b3702b102cdc155c0b3705f502cdc17940b3705bf02cdc16940b37002d02cdc02dc0b37009f02cdc03840b3700e502cdc23940b37083f029b415ae11ea056b8359815ae0a9a056b82f5815ae0bbe056b82da815ae0b3a056b8495815ae005a056b805b815ae013e056b846d815ae01c2056b80fb815ae009e056b80758020a08730585021cc0ac40b19043583c2810d60f06043583be810d60ef6043583ba810d60f16043583d7810d610be04358259810d6080a04358246810d6061a0435824580c0a0417077b0105c1e2c0417042d0105c1ed40417085f0105c10340417043904144009e11ea002783bd8009e0ef2002783c48009e0f16002783948009e0e560027838c8009e0e4e002783038009e0dc60027835d8009e11b60027845a8009e0fd20027835b8009e1256002782668009e099e002783608009e0d8e002783688009e0db6002783708009e0dce002783758009e0fd6002783778009e0fda002783f78009e1282002784aa8009e0d66002780138082e0996) (ReplayFast.packedGroup 0 0x61f))))
def a0 : List (Nat × Nat) := [(19,0x10a055), (261,0x10007f83f41f40f907b83c81e20ee06082f0160085), (391,0x27007f83f41f40f7079033c1820bf04282040e0041), (538,0x3f41f00f107703ac1820b805b02c015c085), (1202,0x27c0be03f010007a03a017008202d)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa580b78029602be00a583c1802960efe00a583bd802960ef200a583c4802960f1600a5841c8029608d600a580528082e061e020b82178082e085a020b83cb8082e0f6a020b82548082e0756020b81ea8082e055a020b81558082e0876020b83578082e0d52020b84788082e086e020b83e98082e0d1a020b83438082e0cfe020b833b8082e0cde020b84898082e121a020b84068082e0cda020b846c8082e0f12020b80138082e0d42020b83578082e0d52020b83518082e0d3e020b834e8082e11ea020b846d8082e0726020b81c88082e11ce020b823e8082e0712020b81c38082e0f0a020b83c38082e0eee020b83ba8082e0056020b810580eee057a03bb826c80eee077603bd81de810f60fae043d83c6810f60946043d83ef810f60e7e043d83a2810f6121e043d8041810f60d2e043d8044810f60d2a043d800f800ea086f0551021bc10dc0a99043b83c5810ee0d6e043b8495810ee0d66043b821b810ee0db2043b830b810ee0d76043b8360810ee0d8e043b8310810ee0da2043b8371810ee0fd206e0821bc0f0c086f03f3021bc10f4084103d581c980f56072203d5847380f56071203d581c380f560f1603d5837680f560ab203d5830e80f560c5e03d5845d80f560b8203d583f680f56005603d5835d80f560dc603d583eb80f560dd603d5826c80f560dce03d5810580f560db603d5835b80f560da203d5836381b02061f077b0187c1e2c061f08390187c0e4c061f03910187c239c061f03830187c0c3c07ab02af021c40c3e0982030f826580c3e0f0a030f83c480c3e0466030f818780f56094e03d583ce80f5607aa0437821b810ee0786043b83db81082061f04cb0187c0c3c08770637021dc0ab408770611021dc0f0c07e5030f826580c3e0562030f815480c3e0c26030f81e180fca046706250119c0aa40c4d00a5826580296099200a583bd802960f1600a5841c8029608d600a5846f80296072600a581c88029611ce00a581c480296070e00a581c180296071e00a581be80296071a00a580b58029602da00a580b78029602be00a5846c802960d3600a58485802960d6a00a5823c802960f0200a583be802960ef200a583c480296046600a5818780296014a043b821d815ae0f2e056b841a815ae0f3a056b83d3815ae0866056b83eb815ae059a056b83da815ae09b2056b821a815ae0c42056b830b815ae0ade056b827b815ae0aa2056b82f7815ae0bc2056b82dc815ae0c4a056b8288815ae0dc6056b835d815ae005a056b8158815ae008a056b83f4815ae0d7e056b8305815ae07ee056b8370815ae0d8a056b81ef815ae0da2056b8369815ae0a62056b8364815ae00c6056b8434815ae010e056b807582002087704c1021dc1dec0877078b021dc20e408770393021dc0e44087708e7021dc0e2408770387021dc0e0c0877016d021dc05bc0877015f021dc23640877069b021dc242c08770791021dc12a408770437021dc219c087707b7021dc1f5c087704d9021dc08ec087706b7021dc1ae4087706af021dc1aa4087708f1021dc1f4c0877043b02b5c1a340ad7068702b5c19fc0ad7067702b5c00b40ad7020b02b5c244c0cd9043b8265810ee0aae043b82a8810ee0562043b8416810ee078606b2811dc08ec08770757021dc1d3c087706e3021dc1aec087707e9021dc1b04087706e1021dc1b440d8d023b835e808ee0d8a023b8258808ee0f5e023b83f3808ee0d9a023b844c808ee0da6023b8360808ee0dc2023b835d808ee0fd2023b83a881b8a041703930105c0e44041708e70105c0e24041703870105c0e0c0417037d0105c0e34041708f50105c1abc041708db0105c1aa4041701f70105c23c4041707d30105c1a34041706870105c24640417067f0105c2454041706850105c19dc0417067d0105c19bc041709130105c013c041706670105c2434041700830105c197c041708e10105c2344041700890105c234c041701ad0105c239411a900a58264802960ef600a583c580296107200a5823580296098200a5823e8029611be00a581c480296070e00a581c18029606fa00a5846c802960d3600a58485802960d6a00a5847a8029608f200a583c2802960ef200a583c4802960eee00a583ba80296085e00a5821680296041600a583cb802960f6a00a58310802960c2e00a582b78029609ee00a582a8802960bde00a582f0802960b7200a5825480296075600a58371802960d7600a58015802960fd200a5835f80296057a00a58370802960da200a58363802960d9200a58360802960d8600a5835b80296014a023b846d808ee009e023b8407808ee0222023b83c6808ee0232023b81dd808ee047608008119c132c046704c90119c1dec0467078b0119c20e40467046b0119c1304046708df0119c0e4c046703910119c239c046703890119c0e1c046703830119c0df40467038d0119c05ac0467016d0119c057c046708d90119c1a6c0467090b0119c23d4046704790119c1de4046707890119c0acc046702af0119c10e40467042f0119c10b4046707970119c1ed4046704a90119c12d40467043b0119c1834046706090119c1acc046704f50119c15b40467054d0119c17ac046705df0119c16d4046706e30119c1aec0467092b0119c1ae40467002b0119c1fa4046708db0119c1b04046706df0119c013c046708990119c08cc0ad700a502b5c20040ad701190088410ee098e043b81ec810ee07ee043b821d8117208730389021cc0e1c08730789021cc009c087306a1021cc23640873069b021cc242c087306b5021cc1e2c0873062b021cc186c087306e9021cc155c087305bf021cc1b8c087306bb021cc1fac0873002b021cc1afc087306e7021cc1b14087306db021cc1b44087306d3021cc1b1c087306c9021cc1b04087306b7021cc1abc087306a9021cc23c4087306a3021cc1f4c0873069f021cc1a3408730687021cc24640873067f021cc245408730677021cc19bc08730913021cc199c0873090d021cc197c087308e1021cc21b408730233021cc21ec0d85) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x30f803780c3e008a030f806c80c3e01d6008680dcc05b40373015f00dcc132c037302af00dcc110c0373060300dcc18ac037308e900dcc155c037301b902df406ee0f0a01bb83c5806ee0966040680dcc11e40373078700dcc21840373003100dcc07c40373069500dcc0364037301bb00dcc064c037301b900d840c0e08f2030383c180c0e0efa030383c380c0e061a030382bc80c0e0b06030382c380c0e0a7e030382c480c0e0af6030382c080c0e016e0303843080c0e11d20303801880c0e01be0303834a80c0e0326030380f880c0e0372030380dd806c20417077b0105c1dd40417048b018140296099200a582658029611be00a581c480296072600a581c380296072200a581c68029602da) (ReplayFast.packedGroup 2 0xc0e0996030380dd80c0e03720303815780c0e0886030382c680c0e0bca0303804f816fa037305e100dcc16e40373009f02c3400c60416003180b6800c602de003180af800c6060600318246800c60376003180dc800c60bfe00318310800c60aa2003182f7800c60bc2003182dc800c60a2200318474800c60062))))
def a1 : List (Nat × Nat) := [(24,0x3d81e00e606c03381820ba05c02d81600ae056027813008504081b8082026), (82,0xff07d03c81bc0cf0608214102041), (220,0x3c016c0ae05402140e0027), (221,0xf00748398150085), (261,0xe605b02b814e085), (281,0x3f01f00f004282040e0041), (285,0x70313883c81ce0e4), (385,0x7b03c01cc0d805c02d815c0a80428204082027), (490,0x1fe0fc079039819e0c105f82140f805a02080f8060020), (540,0x1fe0f8079030417e08503c01c4082011)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1338265804ce006201338187804ce00de01338097804ce0f9e013383bd804ce0f160133841c804ce0ef2013383c4804ce111201338264804ce08ca01338157804ce056201338154804ce0c4e01338309804ce07860133844b804ce074604208097c1f3c025f077b0097c1e2c025f08390097c1de4025f07890097c2224025f04c90097c1194025f08310097c1134025f07b50097c10cc0f2d006f8018801be0f9e006f83bd801be0f16006f8187801be1072006f8262801be02ca006f80b6801be02de006f80af801be0996006f823c801be071a006f81b3801be071e006f81c1801be0722006f81c3801be0726006f81c4801be11ce006f81de801be07ce006f8037804be0f6a012f8433804be0fae012f826c804be03da012f818a804be07aa012f81f5804be0472012f82a9804be0a9e012f829e804be09ca012f82a4804be0a8e012f82a1804be0a82012f82a2804be005e012f805b804be0202012f8097804ce026601ad809d806b611ca01ad80d68200204730867011cc1f5c047304d9011cc12c404730785011cc1e1c0473078b011cc00b404730415011cc1a14047305ed011cc17c4047305af011cc165c04730919011cc1aec047306e3011cc006c0473068d011cc1fa4047307d3011cc1b7c047308f1011cc1aa4047306af011cc1adc0473023b011cc1b0404730899011cc08e4085700bb0215c21ac085700e50215c03bc085708e50215c0324085704a30215c24e4085704b7043941056005a0415823c8105600c60415820a810ae0abe042b82c8810ae014a042b82d0810ae0b3e042b8274810ae0b2a042b809b810ae0276042b8400810ae11960084820ac018c082b0407020ac04ac082b012d020ac02dc082b05ad020ac04040b55040780168101e026e040780998101e010a040780d58239207d7089b01f5c1f5407d7068f01f5c1a2407d7068101f5c19e407d7067101f5c19a407d7078301f5c1df407d7051b01f5c148c07d7093501f5c14a407d7052701f5c148407d7052501f5c00ac07d7066301f5c02dc07d7010101f5c04bc07d7013b01f5c038407d7048b01f5c027c07d7030d032e40f560ef203d583bb80f56090a03d5818180f56107e03d5824180b4a064b05510192c018c0bdd031583c180c560efe0315824880c8a03db077b00f6c1ddc03db048f018a402960b2e00a582ca802960b2600a58080804b200df03930037c0c3c00df03910037c239c00df03890037c0e1c00df00310037c0d9c00df038d0037c1f3c00df016d0037c05bc00df015f0037c1e0c00df077f0037c1de400df07890037c1ebc00df04550037c112c00df07c10037c1f2400df07970037c0eec00df03250037c20d400df03030037c1f5c00df04d90037c029400df02ad0037c156400df05f70037c170400df03d50037c169c00df05390037c07b400df002b0037c01bc07d701d701f5c006c107900a583bc802960f1200a58018802960f9e00a5818780296111200a581c980296071a00a581c78029606ce00a581c180296077a00a581f380296089600a5822a802960f2e00a581c480296077600a5818180296114a00a581f580296106a00a583eb8029609b200a5825280296072200a5847380296070e00a582628029602ca00a580b78029602be00a5847a80296014a040783598101e0a9a040782f58101e0bbe040782da8101e0a5a040784958101e0056040780808101e00c60407846d8101e025a040780f88101e026e00848052c00c4014b044b0052c1de4014b07890052c1f3c014b030f0052c2224014b04550052c0e34014b03930052c0e24014b03670052c0eec014b03030052c2294014b04630052c0e3c014b03830052c0ef4014b03e70052c0fb4014b00a50203c1e5c080f03910203c239c080f04cb0203c0f2c080f03f50203c0f0c080f02330203c0abc087103ed83c480fb60f1603ed825f810aa07d704cb01f5c175407d702ad01f5c0aa407d705cb01f5c174c07d703cb01fb40f9e0f0603e783c080f9e0932034a81dec1dec077b077901dec125c068d030f801880c3e0f9e030f826480c3e0996030f823c80c3e0f06030f83c080c3e0ef6030f83bc80c3e0f12030f83c580c3e09b6030f846b80c3e10b2030f83eb80c3e0f6a030f83cb80c3e09a6030f822580c3e08ae030f83e280c3e0f42030f83cd80c3e0f46030f823280c3e071a030f81c780c3e0706030f81c980c3e0712030f81dd80c3e0606030f845280c3e014a030f825f80c3e0856030f824c80c3e0696030f824b80d1a014b04cb0052c0294061f03f7018740eee0ef203bb83bb80eee090602d28187c0294061f04cb0187c184c061f02a90187c11140c21030383c080c0e0efe0303824280b82014b04cb0052c0ab4014b02b10052c11140c6d0031823c800c60ef2003183c4800c6006200a5805280c0e09b60303845180c0e10b2030383eb80c0e0f2e030383d08134a014b00310052c1324014b04cb0052c1e04014b077f0052c1de4014b07890052c1e1c014b07770052c2224014b03e70052c0fb4014b03eb0052c0f04014b07cd0052c1f2c014b060f0052c11a4014b02ad0052c0e34014b037d0052c0e4c014b06310052c1174014b04ab0052c0f84014b04850052c0b84014b04830169400c6099200318265800c60f06003183be800c611be003181c7800c60706003181c8800c6070e00318018802960f9a00a583e5802960f6200a584518029608d600a5810580296082e00a5831180296055e00a5831680296088e00a580dd80296091a030c8018c1324006304cb0018c237c006303890018c0e4c006303870018c0e44006303830018c0e3c0063037d0018c0e34006304790018c1e0c006307810018c1dfc0063077d0018c1dec006307790018c1e240063078b0018c22d4006300a50018c136c006308d70018c2164006307d70018c1ed4006307970018c134c006307a50018c1e6c006307a30018c0b34006308870018c12e4006307bf0018c1f1c006304150018c0c940063020b0018c00c4060703030187c12340619) (ReplayFast.packedGroup 3 0x6f83e7801be061e006f8444801be1072006f8037804ce08ca01338097804ce026601ad83da806b608aa01ad83cb806b6085e01ad83ce806b6035a02338255808ce114a023381f1808ce05f20233844b808ce046602398155808e6055e063680d6c132c035b01ad011cc0abc047302b1011cc0aa404730627011cc184c047303c301fc406b6099601ad831b806b6055a01ad8155806b60c2201ad8119806b6078603f88099c132c026700310099c0c3c0267006f0099c04bc026707cf0099c1dec0267078b0099c20e4026707790099c1e24026708890099c1324026704650099c10b4026707b70099c04cc035b063700d6c0ab4035b02ab00d6c1844035b023300d6c225c035b03c300d6c0e8c0841))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x7890037c225c00df03c30037c0e8c00df082d0037c108c00df07b70037c1f040f6900318265800c60ef6003183bc800c60f12003183c3800c60f1600318264800c60062) (ReplayFast.packedGroup 0 0x133830a804ce055a063a8037c1dec00df078b0037c1f3c00df088b0037c1de400df))))
def a2 : List (Nat × Nat) := [(24,0xff0608214102041), (55,0x4001f60f707883841bc0cf06082140e0041), (82,0x4e81740b605a02b010a07a01f00f005801a), (151,0x4001fe0fd07d833c17c085), (153,0x3f81f80e004282040fc041), (246,0xea05d02b8156085), (385,0xbc0500274134085), (394,0xbc05802b4154085), (402,0x3c017409e04281c003a01b), (477,0xda05d0278136085), (478,0xf205d02d8166085), (490,0x1780ba050027813a085), (499,0xbc05c02d4164085), (502,0xfc07a83c8168085), (515,0x13b067827809e04101f00c005a02000f8074034011)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4981e1801260466004983eb801260472004983528012605520049826c8012603ea0049841b80122055307870154c1e2c055307af0154c0ff4055304270154c20b4055304b70154c0cfc0825023983c8808e6079602398412808e607f20239817c822920093078b0024c1874009306bb0024c18c40093062f0024c1b8c009306ed0024c1fb4009306eb0024c1b9c009306db0024c1b44009306c70024c1b04009306b70024c1abc009306a90024c23c4009307d30024c1a34009306870024c19fc009306770024c19bc0093090d0024c184c009301330024c23640093069b0024c242c009306b50024c1afc009306c50024c1b3c009306dd0024c1dec009307b50024c23f4009306650024c1b24009306c30024c0f0c009307790024c1e24009308950024c222c009304fb0024c18fc009305750024c1954009306670024c197c009306590024c193c009306490024c1914009306410024c18f4009309210024c245c009308f50024c1aac009308b50024c11e4009307850024c1ddc009307750024c1e5c009306a50024c0eac0093080f0024c1e34009303bf0024c11ec00930049011cc0e8c04730391011cc0d1404730339011cc0d0c047307f5011cc0fd40473089d011cc1704047302bd011cc1974047304a7011cc0f3c047307a9011cc121c047302e9011cc224c04730643011cc11fc047300e7011cc001c00b1004983c5801260c3a0049835d801260c6200498317801260dc600498376801260fda00498375801260dce0049836d801260da200498363801260d820049835b801260d5e004983548012611e2004983e9801260d1a00498343801260cfe0049833b801260cde00498486801260cca00498309801260266004981e1801260ef2004983c480126112a004983bd8012611160049827d801260c7e004982ba801260caa00498333801260cbe0049832c801260c9e00498324801260c8a00498320801260c7a0049849080126122e0049823c80126119e004982118012608420049823e80126096e00498201801260cba0049811c8012607e6004981fa80126094e004981e7801260956004981ed801260c860049849a80126000e0049800d8012610120049802f8012600fe004980688012600b20049803b8012601920049802480aa60e060810811cc11f40473077b011cc15d404730655011cc1e2c0473061d011cc1aec04730631011cc18bc047306e3011cc1bb4047307ed011cc1bac047306e7011cc1b6c047306d1011cc1b1c047306c1011cc1adc047306af011cc1aa4047308f1011cc1f4c0473068d011cc1a1c0473067f011cc19dc0473066f011cc199c0473065f011cc19640473064f011cc192404730921011cc0be4047302f3011cc0bf404730935011cc156404730643011cc006c04730047011cc001c04730809011cc0224010502338099808ce0c6202338433822ea026708d90099c1e24026700270099c1a840267078b0099c1874026706bb0099c18c40267062f0099c1b8c026706ed0099c1fb4026706eb0099c1b9c026706db0099c1b44026706c70099c1b04026706b70099c1abc026706a90099c1a8c0267069f0099c1a6c0267090b0099c1ad4026706bf0099c1b24026704db0099c24dc026706990099c20640fad00a98018802a6035a00a9845b802a6117200a980b2802a602d600a980b6802a602de00a98265802a611b200a9834d802a6121600a9835a802a608f200a983bc802a60f1200a983c5802a60de200a9830f802a60c6a00a98319802a60c7600a98099802a60fde00a9835d802a60dc600a98156802a60dde00a9835f802a60dd600a98373802a60db600a98368802a60d9200a98050802a609b600a9842c802a60c0a00a983eb802a6103207968050c23640143069b0050c242c014306b50050c1e2c0143061f0050c1aec014306bf0050c18d4014306330050c1b8c014306f10050c1fbc014306ef0050c1bac014306e70050c1b6c014306d10050c1b24014306c50050c1b3c014306dd0050c23d4014308dd0050c1adc014306af0050c1aac0143077b0050c1de4014307890050c222c014308950050c0f0c014302330050c233c014304230050c10840143047d0050c12dc014304b30050c0ff4014304030050c1ed4014306c30050c163c014308fd0050c1f0c014307fb0050c16a4014307d70050c1364014302390050c0e4c014302f90050c0bf40143053b0050c14640143001b0050c001c014308090050c02bc014300a90050c122c014300a10154c0ccc0b85023982d4808e608fa023983bc808e609fa0239831f808e60ef6023982bb808e60caa02398319808e611ba0239835b808e60d5e02398354808e611e2023983e9808e60d1a02398343808e60cfe0239833b808e60cde02398333808e60cbe0239832c808e60c9e02398324808e60c8a02398320808e60c7a0239847a808e60d560239831a808e608f2023983c4808e607e6023981fa808e6094e023981e5808e6079e02398255808e60f2e02398352808e60a32023981ed808e6000e0239829d808e6003602398404808e600be0239803f808e601a20239802c808e600ee02398064808e600920239838182042046703c30119c18d4046707790119c1e24046708950119c13f40467063f0119c1dec046705770119c1954046706330119c2374046706b70119c1abc046706a90119c23c4046707d30119c1a34046706870119c19fc046706770119c19bc046706670119c197c046706590119c193c046706490119c1914046706410119c18f40467091d0119c246c046708f50119c1aac046708b50119c11e4046703a30119c0e44046703990119c0cfc046703450119c0ce4046703430119c1fd4046703f50119c16a40467089d0119c170c0467058f0119c129c046703cb0119c0f3c046709510119c1e5c046706a50119c1464046708410119c1ea4046700070119c006c0467003f0119c017c046700590119c11fc046700470119c0ba40c9901ad80d6808ce0c7602338154818e2035b02a100d6c0a8c0c6d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7850054c1dec015307790054c1e240153078b0054c1e5c0153088b0054c2254015303d90054c0fd4015303f90054c0e8c015302fd0054c129c015304210054c24fc015303d10054c0ff40f69004980188012602ca004980b58012602da004980b78012602be004982658012611b20049834d8012612160049835a8012611ea004983bd801260ef2004983c4801260f160049845c80126116e004980d68012601520049815080126054e00498318801260dda0049830e801260c5e00498309801260fda0049835d801260dc600498375801260d7e00498373801260d8a0049836d801260da200498369801260d8e00498364801260d820049835b801260d5e004983558012602660049844580126112a) (ReplayFast.packedGroup 2 0x54303cf0150c1454054304bb0150c233c054304230150c10840543047d0150c12dc054304110150c100c054305a30150c162c054304410150c006c054308a90150c001c054300990150c2024054300d10063406b6098e01ad81cd806b6074201ad822e806b607e204448054c0f0c015304bb0054c12bc0153))))
def a3 : List (Nat × Nat) := [(36,0xfc0608214102041), (80,0x8003f81f20f1070833c18208503f01c00c004101e00e0060020), (84,0x2000fd07903c41c20d6067830410a041), (153,0x7e033810a07c), (214,0x4001fa0fa07c83d81e80e106082840f0041), (281,0xe383f010a07c), (284,0x2000fc07c83841bc0d7068030410a060), (336,0x10007e83e41e60f107703841b20d006082c010a04f01e00c004001d), (340,0x2000fc07c83c41dc0e7068030410a070)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4781df8011e090a004782548011e095e004782638011e0062004780b28011e02d6004780b68011e02de004780af8011e004e004782618011e008e004b81fc8012e07ee004b82518012e075a004b81cd8012e0742004b81798012e05fa004b815e8012e0666004b81a98012e061e004b80168012e0082004b80828012e010a004b80258043e0112010f80468043e097e010f83b88043e0eba010f812a8043e0076010f803c8043e04ae010f800e8078a020b00310082c0ccc020b04850082c12a4020b00490082c120c020b03d70082c114c020b08c10082c0a940649004b80208012e1142004b82428012e004e004b823c8012e0f06004b80428012e0112004b80468012e021e004b801c8012e11ca004b801d8012e00f2004b80838012e020a004b80038012e003a004b80f18012e0e26004b83af8012e03ca009a8023c132c008f07790023c1e24008f08950023c0124008f03d90023c0eac008f03bf0023c12a4008f00310023c129c008f03cf0023c0d4c008f00470025c0d5c009703a10025c0c3c0097004100254011e0062004781e78011e06a6004782538011e0996004783bc8011e0f120047844a8011e0092004781ec8011e0756004781df8011e0952004782638011e07b6004781878011e0082004780258011e008e02ad817980ab6087e02ad815680fae0736045c8156c00c4055b03330156c0d4c055b00490156c05ac055b016d0156c05bc055b015f0156c1dec055b078b0156c113c055b07ab0156c1ed4055b02ad01f5c100406cd03ab825780eae05fe03ab81e280fd2008f03bf0023c00c4008f03530023c0104008f00490023c0f64008f04a90023c1de4008f07890023c2254008f016b0023c05b4008f016f0023c057c008f08f50023c1dec008f078b0023c2284008f004b0023c0e8c008f02f30023c0ccc008f004701d5c236c075706b701d5c0fac075702ad01d5c001c075703ab01f8c015c07e307b501f8c08ec07e306d901f8c00b407e3005f01f8c070c007103eb83c180fae0efa03eb818580d9a009707790025c1e24009708950025c12bc009704cb0025c0fd4009704a30025c0edc009503db81b780f6e085208ec8025c2284009700310025c0d4c0097016b0025c05b40097016f0025c23d4009704790025c1dec009707790025c0f6c009702a50025c13f4009705770025c18cc0097063f0025c1954009708dd0025c1adc009706af0025c236c009706a90025c011c009708f10025c121c009707d30025c1a34009706870025c19fc009706770025c19bc009709130025c199c0097065f0025c19640097064f0025c1924009706450025c19040097063d0025c247c0097008b0025c00040097005f0025c016c0097047f0025c012c07d702e501f5c0e040bcd03db845080f6e006203db81a980f6e02d603db80b680f6e02de03db847a80f6e08f203db83bd80f6e0ef203db83c580f6e0c4203db830b80f6e0ade03db827b80f6e0db203db837180f6e0d7603db832a80f6e0c7e03db83f480f6e0dc203db836880f6e0d8e03db836080f6e0d6e03db835780f6e11b603db835480f6e11e203db83e980f6e0d1a03db834380f6e0cfe03db833b80f6e0cde03db848980f6e0cce03db832f80f6e0cb203db832780f6e0c9203db832280f6e0c8203db831e80f6e123e03db802380f6e090e03db804580f6e000203db802f80f6e00b603db823f80f6e009603db817280f6e070205e08045c11e4011700290045c215c10210001801c800060076000180008022e002208108023c00c4008f03530023c05ac008f016f0023c057c008f03330023c00b4008f00470045c020c0117008b002d40efe009203bf801880efe077203bf817c80efe06ea083e81dcc14ec077302a5029840d9e0b1e036781528161a06a7051901a9c0a940a2102ad845080ab6000e02ad802080ab6055a00568199c1544066702a502ad40c3e0bae030f815281732057b0429047640ab6114202ad801680ab6095202ad804580ab600be02ad804280ab6007202ad824180ab600c602ad80e180ab607ae02ad8229817ba054304790150c1de4054307890150c228c0543085903cb4039e095e00e780248039e098e00e780188039e02ca00e780b58039e02da00e780b78039e02be00e782658039e078600e780548039e0f9a00e783e78039e0f9600e784838039e0c6a00e784788039e054600e783e98039e0c5a00e783468039e0d0e00e7833f8039e0cee00e783378039e0cce00e7832f8039e035a00e7847c8039e055600e784738039e054200e7825c8039e077200e7820c8039e07e600e781fa8039e094e00e781e78039e095600e7828a8039e01ce02ad845480ab6088e02ad802080ab6083602ad820180ab608be02ad82c580ab606e602ad800380ab60b4602ad802b80ab6010209448073c145401cf04790073c1de401cf04f90073c18fc01cf077b0073c15c401cf06550073c241c01cf08f10073c1f4c01cf068d0073c1a1c01cf067f0073c19dc01cf066f0073c199c01cf065f0073c196401cf064f0073c192401cf06450073c190401cf063d0073c16f401cf09510073c0d4c01cf03570073c0d6401cf05e30073c174401cf058b0073c027c01cf00410073c001c01cf00d90073c039c00ad02a183e680a860f9e02a183e580a860c5a02a1815580a86035a02a1847380a86120e02a1847880a860fa602a1834680a860d0e02a1833f80a860cee02a1833780a860cce02a1832f80a8611f202a183bc80a8609f202a1831f80a860ef602a182b880a860caa02a1832c80a860c9e02a1832480a860c8a02a1832080a860c7a02a1848980a860f6202a181e180a86097602a1823c80a86084602a1821080a86054202ad820880ab6080602ad841280ab6088a02ad82d180ab60b1602ad841980ab607d202ad81a980ab606b602ad81c780ab60aaa02ad82f180ab6118e02ad828a80ab6005a02ad802280ab6104e02ad804180ab6092602ad811e80ab601d608928155c131c055703990155c0e7c0557045f0155c107c088d) (ReplayFast.packedGroup 3 0x3f7002dc1a1c00b703cf002dc19fc00b70353002dc19dc00b7066f002dc199c00b7065f002dc196400b7064f002dc192400b70645002dc190400b7063d002dc000400b7005f002dc016400b7005b004ec001c013b0041004ec0d9c013b030f004ec0d64013b036f004ec10a411d9009b804d802760c72009d8157818a2013702a3004dc0a940c49000580138001608f2000583c180016013a000583f1800160006000580028026e0136010980c281c6a013b0027004ec11e4013b0783004ec0274021301830084c026c0213000b038d40416093201058387804160e2601088025c1e14009707890025c129c07a1004782658011e0ef2004783c48011e112a004780248011e07b2004781d58011e1142))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x81d002dc00c400b7009b002dc228400b704af002dc012400b7016b002dc05b400b7016f002dc132c00b708f5002dc11e400b7077b002dc1de400b704fd002dc15dc00b70633002dc237400b7063f002dc195400b706b7002dc1abc00b708db002dc1aa400b701f7002dc1d0400b7073b002dc23c400b7055b002dc1f4c00b702f3002dc1a3400b7) (ReplayFast.packedGroup 0 0xb7))))
def a4 : List (Nat × Nat) := [(0,0x155022009002800c004001d00c804401c004), (2,0x10a06402600b004a0220090044014009), (35,0x7c83c81e00e106d833c182085040817809e041), (37,0xf806c8358130085), (45,0x3c01c20de06e030412008504081f80be05a028013c08201d), (69,0x55411708401820a0042813c02200f), (77,0x1fc0f80780214102041), (115,0x1e20e106b033c182085040817809e041), (130,0x26807401e00e006a023), (336,0x35819c085), (341,0x4001fa0fa07c83d81e80f106082c40f0041), (350,0x1fa0f905e02e016a085), (391,0x3f81e00b40428204082034), (409,0x3f81e009e042820408201e), (425,0x3f81e00980428204082018), (435,0x3f81e00a80428204082028), (469,0x4001c20de06e033c182091), (476,0x3f81e009c042820408201c), (479,0x7803841b60c1042820408201c)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e583f7807960d7601e5831f807960caa01e583718079611e601e5835b80796056201e58377807960d7e01e58357807960c7201e58375807960d8a01e58354807960dce01e583678079611e201e5836d807960dba01e583e9807960da201e583698079603c601e58346807960d9201e58450807960d0e01e580e0807960cfe01e5833b807960cde01e58489807960cce01e5832f80796122e01e5832c807960c9e01e5832480796123a01e58322807960c8201e5831e80796005201e580fa8079603ca025781d18095e07320257819c8095e0686025784208095e0cda0257832e8095e0222025784348095e01ca089280f2c07d403cb047900f2c236403cb069b00f2c242c03cb06b500f2c1e2c03cb061f00f2c1aec03cb06bf00f2c1b1403cb06cf00f2c18cc03cb06e300f2c1bc403cb07ef00f2c1bbc03cb06eb00f2c1b9c03cb06dd00f2c078c03cb08a100f2c1de403cb04fd00f2c18fc03cb077b00f2c15dc03cb065500f2c237403cb06b700f2c1abc03cb06a900f2c23c403cb07d300f2c1a3403cb068700f2c19fc03cb067700f2c19bc03cb066700f2c197c03cb065900f2c193c03cb064900f2c191403cb064100f2c18f403cb002900f2c245c03cb06db00f2c1b4c03cb009d00f2c175c03cb088b00f2c12ec03cb078100f2c1dfc03cb088f00f2c0eb403cb025500f2c026403cb025700f2c24d403cb01e5012fc0dd404bf083f012fc0f7404bf0039012fc0b7404bf02ed012fc022404bf0483012fc021411dd025782488095e0036025780888095e01a2025780638095e019a0257825b8095e091e025783b68095e0d9a025782278102a04ab0783012ac1df404ab065d012ac0d6404ab04030185407d6129a05a880f2c18cc03cb08dd00f2c1adc03cb06af00f2c1aa403cb08f100f2c1f4c03cb068d00f2c1a1c03cb067f00f2c19dc03cb066f00f2c199c03cb091700f2c197c03cb04c700f2c1e0c03cb078100f2c1dfc03cb077d00f2c24d403cb037500f2c20fc03cb03dd00f2c0b7403cb03a100f2c0bd403cb07ad00f2c146403cb045b00f2c001c03cb041d00f2c0c2c0cb901ab83bd806ae0f1601ab8150806ae006201ab8023806ae00b601ab8445806ae097601ab83c4806ae0ef201ab83cb806ae095201ab8024806ae02da01ab80b7806ae02be01ab8265806ae11b201ab834d806ae121601ab823c806ae0f0201ab83bf806ae054601ab8153806ae0c2201ab8359806ae0c1a01ab8304806ae09ea01ab82b6806ae125601ab835c806ae0dc601ab8479806ae0d7601ab831f806ae0caa01ab8357806ae0d8201ab83f4806ae0d5201ab8363806ae11e201ab8368806ae0fa601ab8370806ae0d1a01ab8343806ae0cfe01ab833b806ae0cde01ab8333806ae0cbe01ab832c806ae0c9e01ab8324806ae0c8a01ab8320806ae0c7a01ab8073806ae03c601ab8450806ae005201ab80d5807960a5a01e581ba80796107e01e581ee8079605ba01e581d18079605ea01e5817680796090601e58447807960a1e01e5847780796010a01e5825180796000e01e58044800e203c7077b00f1c1e2c03c7088b00f1c12ec03c7034500f1c0f1c111d01ab8024806ae008e01ab8153806ae021e01ab83bc806ae09ea01ab831f806ae0ef601ab82b6806ae0caa01ab8359806ae125601ab8357806ae0d5201ab8478806ae0fa601ab8346806ae0d0e01ab833f806ae0cee01ab8337806ae0cce01ab832f806ae0cb201ab8327806ae0c9201ab8322806ae0c8201ab831e806ae0f1201ab8013806ae0d4201ab8351806ae0d3a01ab80b6806ae08f201ab83c2806ae0f0e01ab800d806ae005201ab80d58078e11ca01e380df8078e037a01e383488078e0d2a01e3834b8243a0357004700d5c0a9c035702a300d5c1844035700e700d5c01240357010f00d5c1acc0357092b00d5c1abc035706a900d5c23c4035707d300d5c1a340357068700d5c19fc0357091100d5c02740357067500d5c1de4035704f500d5c18fc0357077b00d5c15b40357065500d5c19dc0357066f00d5c199c0357065f00d5c19640357064f00d5c19240357064500d5c19040357063d00d5c244c0357003100d5c016c0357060d00d5c1b8c035707e900d5c1b7c0357078b00d5c1824035706bb00d5c23640357069b00d5c242c035706b900d5c1b04035706c700d5c1b5c035706d500d5c1b2c0357083700d5c1b44035706e100d5c0a840357088b00d5c12ec0357016d00d5c057c035704cb00d5c11e4035700d100d5c0394035708f700d5c0ce40357018500d5c0edc111d00e782c28039e06b200e680c2c0ce4030b049300c2c1244030b016500c2c05b4030b077b00c2c1dd4030b048d00c2c0264030b00c700c2c0334030b04b700c2c123c030b082300c2c0cbc030b033100c2c0ff4030b037f00c2c122c06090029801480616004a08108088c2394022309470088c00941021010f84a68167200a304810028c010400a300570028c014400b90109835980426125601098357804260d5201098478804260fa601098346804260d0e0109833f804260cee0109848980426122a0109848c804260f02010983be804260a1e010981778042605960109823f8042605860109833e8042604be010980888042602260109824580426013e01098080804260cda010983428042607160109815d804260672032c8073c1e0c01cf077d0073c161401cf03430073c100c0615009d81b78027606ae02bc802dc18d400b702a703074011e0542004780188011e11ea004780238016e0f2a005b831a8016e054a005b83118016e01ce005b80f78016e03ea005b83568016e0d4a005b849481aaa008f02a10023c0124008f00310023c132c008f08f50023c1de4008f07890023c1e2c008f07970023c2254008f00a90023c12a4008f03d90023c0efc008f03ab0023c026c008f0047002dc06ac00b7005b004ec0a94013b01f5004ec1884013b0617004ec1b64013b08db004ec1b8c013b06bb004ec1adc013b07e9004ec1b04013b06e1004ec1b440d8d) (ReplayFast.packedGroup 3 0x1ab8265806ae011201ab803f806ae01a201ab8066806ae018e01ab8247806ae0eda01ab825b806ae0d9a01ab80d58095e05e6025781998095e00ca008480d5c1214035704af00d5c0fdc0357082500d5c12ac035703b500d5c0eb40357007700d5c102c0357006b00d5c11440bdd004780188011e008e01ab80d58079603ca025781528095e054e060a80f2c18a403cb02b3030a406ae0f1201ab83bc806ae006201ab8023806ae00b601ab83cb806ae095201ab8150806ae009201ab80b2806ae02da01ab80b7806ae02be01ab8265806ae11b201ab834d806ae121601ab835a806ae08f201ab83bd806ae0f1601ab80d5807960de201e5830f8079609fa01e582bb807960c6601e5846e807960c2a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1ab8152806ae0c2e01ab835d806ae0d7e01ab836c806ae0f2601ab8310806ae0dc601ab83f4806ae0dc201ab8368806ae0d9201ab840c806ae0fae01ab826d806ae07ca01ab8252806ae11ea01ab8363806ae0d8201ab835b806ae11b601ab80f7806ae0d8a01ab8369806ae013601ab81e5806ae009201ab80b2806ae02da01ab80b7806ae02be) (ReplayFast.packedGroup 1 0x6ae092201ab8018806ae03ca01ab8023806ae11b201ab834d806ae121601ab835a806ae0f16))))
def a5 : List (Nat × Nat) := [(20,0x554027804401e004), (35,0x1ac0c1042820409e041), (40,0x8c015c0700350100074032008), (45,0x1fc0f30700214102041), (78,0xfd07c830416a085), (115,0x3e41e20e006082140c0028), (132,0x13607883b81c00cf06082e013e08503f81800ae03e01c00d4052018), (135,0x3f41e20e006082140c002c), (136,0xaa8110028013c0820300168074022004), (194,0x13804b01f20f1077030415e08e04282040fe04101a80b405200c), (213,0x111078030410a08103f813c08202d012007401c00c), (241,0x4e010007e83e41e40f10678304122085), (242,0x1fc0f00700214102041), (250,0x3f81fa0f106082140fc02c), (298,0x8a01f20f106082c010a028)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16500d5c05bc0357015f00d5c132c035708d900d5c1a6c0357090b00d5c1ad4035708f500d5c11e40357077b00d5c1de40357078b00d5c0a940357062100d5c185c0357056f00d5c13dc035706d900d5c1b8c035706bb00d5c19540357063f00d5c1fa4035706bf00d5c1b84035706d100d5c1b1c035706c900d5c1b040357081900d5c1adc035707d700d5c1abc035708db00d5c136c035706a900d5c07bc035703e500d5c23c4035707d300d5c1a340357068700d5c19fc0357067700d5c19bc0357066700d5c197c0357065900d5c193c0357064900d5c19140357064100d5c18f40357025700d5c12140357025f00d5c22840357002900d5c06ac042b02f3010ac0bf4042b0217010ac0ccc042b0353010ac006c042b0065010ac0104042b0085010ac023400f501ab8018806ae013601ab83c5806ae054a01ab830b806ae0d7601ab836c806ae008e01ab83c9806ae0c4201ab8371806ae0fd201ab8370806ae0da201ab8363806ae0d8201ab835b806ae0d5e01ab8354806ae11e201ab83e9806ae0d1a01ab8343806ae0cfe01ab833b806ae0cde01ab8333806ae0cbe01ab812b806ae099601ab80f2806ae079601ab846c806ae0d3601ab8485806ae0d6a01ab835f806ae0d9201ab840c806ae0fae01ab826d806ae07ca01ab812f806ae114201ab80d58085606ce021581ac808560ef20215827b808560c7e021583bd808560ade0215832a808560cb202158327808560c9202158322808560c820215831e8085600920215804e80856061e021582578085602da0215823c808560f02021583be8085607ee021584128085609560215825180856042a02ad808880ab600fe02ad84a280ab6008202ad816380d4a042b0031010ac0794042b0047010ac2364042b069b010ac242c042b06b5010ac1e2c042b02a5010ac185c042b06bb010ac1afc042b06d9010ac1e4c042b0621010ac1b8c042b07e9010ac1b84042b06d1010ac1b24042b0819010ac1f5c042b04db010ac0f94042b009b010ac0f2c042b04cb010ac2094042b04a3010ac12bc042b03f7010ac1b1c042b06c1010ac1adc042b06af010ac1aa4042b08f1010ac1f4c042b068d010ac1a1c042b067f010ac19dc042b066f010ac199c042b065f010ac095c042b025f010ac2284042b01ab010ac0d9c042b090d010ac0124042b0783010ac1dfc042b0665010ac0dcc042b033b010ac0854063d025f817f8097e078a0824812bc00c404af01e5012bc012404af03b9012bc0be411f101ab823c806ae0ef201ab8152806ae09ee01ab831f806ae0ef601ab82b7806ae0caa01ab83c5806ae0c2e01ab835d806ae0db201ab8023806ae0f2601ab8310806ae0dc601ab83f4806ae0dc201ab8368806ae0d8e01ab8360806ae0d6e01ab8357806ae0d5201ab8478806ae0fa601ab8346806ae0d0e01ab833f806ae0cee01ab8337806ae0cce01ab832f806ae0cb201ab8327806ae0c9201ab8322806ae0c8201ab831e806ae005201ab823e806ae121a01ab8489806ae006201ab80f2806ae11b201ab834d806ae121601ab835a806ae0d7e01ab8364806ae103201ab83eb806ae09b601ab81f2806ae0d8a01ab8369806ae106e01ab804d806ae079601ab8257806ae009201ab80b6806ae02de01ab80af806ae099601ab83c1806ae0efe01ab80d58095e0cca025781b98095e042e025781fb8095e104a025782518095e042a0257818f8095e06420257819a8095e091e025783368095e01b6025780728095e0076025784428095e00220810810ac11e4042b0779010ac0a94042b04f7010ac18fc042b077b010ac15bc042b0655010ac1e2c042b0617010ac1aec042b06d9010ac011c042b0793010ac1884042b06e3010ac1fa4042b06e1010ac1b44042b06c7010ac1b04042b06b7010ac1abc042b06a9010ac23c4042b07d3010ac1a34042b0687010ac19fc042b0677010ac19bc042b0667010ac197c042b0659010ac193c042b0649010ac1914042b0641010ac18f4042b0029010ac11f4042b04a5010ac23d4042b08db010ac2364042b069b010ac242c042b06b5010ac1afc042b06c5010ac1b4c042b06c9010ac20dc042b0031010ac026c042b01e5010ac0f2c042b04c3010ac0124042b016d010ac05bc042b04cb010ac12dc042b040f010ac1164042b07b5010ac1b34042b0431010ac09bc042b019d010ac1114042b039f010ac0d6c042b08b3010ac0d4c042b048f010ac0004042b021501094085e0092021783c58085e054a0217830b8085e0d760217836c8085e008e021783c98085e0c42021783718085e0fd2021783708085e0da2021783638085e0d820217835b8085e0d5e021783548085e11e2021783e98085e0d1a021783438085e0cfe0217833b8085e0cde021784868085e0cca021781b98085e094a0217847a8085e11b6021780f78085e11b20217834d8085e12160217835a8085e0d7e021783628085e0da6021783648085e106e021780188085e03ca021780b78085e02be021783c18085e0efe021781d18085e05e6021784068085e11660217818f8085e0666021783668085e091e0217825b8085e00ca021781378085e033a021780428085e042e021280d5c11e40357077900d5c0a94035704f700d5c18fc0357077b00d5c15bc0357065500d5c1e2c0357061700d5c1aec035706d900d5c011c0357079300d5c1884035706e300d5c1fa4035706e100d5c1b44035706c700d5c1b04035706b700d5c1abc035706a900d5c23c4035707d300d5c1a340357068700d5c19fc0357067700d5c19bc0357066700d5c197c0357065900d5c193c0357064900d5c19140357064100d5c18f40357002900d5c11f40357003100d5c0794035708d900d5c1a6c0357090b00d5c1ad4035706bf00d5c1b240357081900d5c1f5c035704db00d5c0f940357004900d5c026c0357009d00d5c0c3c035703cb00d5c12bc0357016d00d5c05bc035704cb00d5c02640357001b00d5c06ac04af003b012bc202404af04a3012bc001c04af03f3012bc0bf406a5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2158373808560db602158368808560d920215840c808560fae0215826d8085607ca0215812f808561142021583bc8085609fa0215831f808560ef6021582bb808560caa0215846e808560d6e02158357808560d5202158478808560fa602158346808560d0e0215833f808560cee02158337808560cce0215832f808560cb202158327808560c9202158322808560c820215831e808560052021583148085603860215812b80856094a0215847a8085611b6021580b68085602de021580af8085605e60215817e808560666021581a98085603e20215803280856000202158044802120357003100d5c01240357009b00d5c02740357030f00d5c011c035701e500d5c0f2c035704a500d5c1e4c0357) (ReplayFast.packedGroup 2 0x10bc120c042f0065010bc01ac042f055b010bc17e4042f037b01734085608f202158265808560062021580f280856008e0215804d8085607960215846c808560d3602158485808560d6a021583c58085603560215830f808560d760215835f808560f2602158319808560dc602158378808560fde02158377808560dd6))))
def a6 : List (Nat × Nat) := [(213,0x3c018208504081fc09e041), (266,0x3c01820a1042820409e041), (267,0x1fc0de060828011c08503f016c03a01b), (299,0x17401e00c1042820408201c), (303,0x4001c20de06c033c182091)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7d70012c134c004b04d10012c062c004b07870012c11e4004b08610012c1a54004b001d0012c06f4004b07170012c1ffc004b05cf0012c158c004b08e90012c1d64004b02110012c1f8c004b00250040c21f40103007f0403401e609b6007983eb801e609a600798268801e60316007983c3801e608f200798430801e60d2a0079800e801e6037a0079838b801e60ffe007983c0801e60efa00798164801e60a0200798289801e60eb200798474801e60422007983f1801e6004a0079843e801e600fe0806803ac132c00eb0047003ac026c00eb0257003ac12ac00eb0215003ac11f400eb0485003ac1e4c00eb0165003ac05b400eb016f003ac11e400eb0781003ac1df400eb077b003ac1e1c00eb078b003ac020400eb03cb003ac06c400eb0079003ac136c00eb08d7003ac218400eb07d7003ac1ed400eb0695003ac134c00eb04d1003ac1ffc00eb04b5003ac1c5c00eb01bd003ac007400eb07a5003ac062c00eb00750156c0b24055b007f0156c1404055b04e10156c144c055b003b0156c1d64055b00250156c08440fc50081826580206008e0081804d8020604ae0081825580206042a008183c980206009200818018802060ef6008183c580206055a0081825380206079a008183cd8020607de008181498020609a6008183eb8020609b60081844580206036e0081804081ed2055b009b0156c011c055b00310156c132c055b07810156c1df4055b01b10156c01e4055b04db0156c0a4c055b07d70156c0b24055b07a5026940a4e0a2e029381518146204af04af012bc085c04af04d3012bc1f5c04af04db012bc0f9404af03c301fa4085e095e021783d08085e0f3603f6810ac2284042b034504674020609020081825d802060092008180188020602d6008180b78020609960081810a80206084600818416802060822008181ff8020603ca008180038020600ae008180408085e128a021782d28085e054605a8810ac1204042b0031010ac05ac042b016f010ac0cfc042b0343010ac0794042b0007010ac015c042b0081010ac2514042b05a5010ac0a8c0b5101e582c6807960546058e80dbc1dec036f078b00dbc222c036f04bb00dbc1e14036f07af00dbc1034036f093f00dbc109c036f034300dbc12cc0809010d823d80436005a010d80db804360ab6010d81518155a00f304af003cc121400f3009b003cc011c00f30791003cc012400f30031003cc059400f3016d003cc05bc00f304cb003cc11e400f30787003cc06c400f304db003cc218400f307d7003cc1a5400f304d3003cc1e9400f307a1003cc209400f303f7003cc128c00f303c9003cc228400f3001d003cc12ac00f30075003cc01fc00f3003b003cc11ec00f3002f003cc00b400f300790086c043403cb009d00f2c06dc03cb055b00f2c0a8c0aad01b783bc806de0eee01b78175806de05ca01b78241806de05b202d48086c16ac021b05450086c0e1405c9007980b7801e602ca00798257801e6099600798023801e60136007980d8801e609b6007983eb801e609a6007983d0801e607ee00798255801e6090a007983c3801e608f200798430801e60d2a00798412801e6079200798450801e6003a0079803a801e6021a0079840c801e611b20079834d801e612160079835a801e60f160079838b801e60d760079835f801e60d9200798368801e60db6007983c9801e60062007980b5801e6020e00798371801e611d200798373801e600f201b78375806de0fd601b78377806de0dd201b783f7806de054606f08083c1264020f07710083c1dcc020d00798261801e60f0e0079823c801e6099600798023801e60136007980d8801e610c20079834a801e609b6007983eb801e609a6007983d0801e6104a007981e4801e611420079800e801e60946007983d2801e6090a00798024801e6098e007980b2801e602d6007980b6801e602de007983c1801e60efa00798397801e603560079803c806de090601b78032806de0e9601b7803a806de00fe01b7801d806de101201b7823d806de000e01b78175806de0a7e01b781a1806de06b201b7820180c2a036303e500d8c0f0c1049007980f7801e60e6200798397801e6090a007983c9801e60f2200798265801e608f2007983bd801e60f0e007983c5801e609b60079846b801e610c2007983eb801e60f6a0079834a801e609a600798268801e60ffe0079825a801e60e2e007980c9801e603b6007983d0801e603160079803c806c6104a01b180e8806c6021a01b180db806c6094601b181e4806c6039e01b1843b806c6114201b18149806c60e2601b180d8807960eb201e5801280796042207e280d5c130c035704af00d5c026c035704bb00d5c011c0357079300d5c0124035704c700d5c00c40357016500d5c05ac0357016d00d5c05bc035704cb00d5c1dec0357078b00d5c187c0357057700d5c0ad4035700a100d5c0adc035704db00d5c235c035707d700d5c1ed4035707ff00d5c12d40eb1009b80238026e094a009b83c98026e0092009b80188026e02ca009b80b68026e02de009b82658026e11b2009b834d8026e1216009b835a8026e11ea009b823c8026e0ef6009b83bc8026e0f16009b804d806ae03ca01ab804e806ae095e01ab81e5806ae061e01ab80d5808560de20215830f8085609fa021582bb808560c66021583148085611ba021583f7808560d760215831f808560caa02158371808560d6e02158377808560d7e021583578085611b602158375808560d52021583738085611e20215836d808560fa602158368808560d1a02158364808560d0e0215840c808560cfe021583eb808560cee0215826d808560cde021581f2808560cce0215812f808560cbe02158450808560cb20215812b8085603860215832780856090a02158324808560c8a02158320808560c7a0215801480856042a021781fb8085e104a021782558085e076e0217810b80ab6055a02af802080abe000202af803f801e2055b00310156c026c055b07810156c1df4055b03530156c0d6c058d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x983508002611b20009834d8002612160009835a8002611ea0009823c800260f0a000983bd800260f0e000983c5800260546000982b9800260c560009830d800260caa00098371800260d7600098373800260d7e0009836d800260d8a00098368800260da600098363800260d9200098366800260d820009841b800260d6e000983578002611b6000983548002603de000980ce8002611e200098351800260fa60009834e800260d1a00098343800260cfe0009833b800260cde00098333800260cbe0009832c800260c9e00098324800260c8a00098320800260c7a000980c580026003600098156800260d2a0009834b80026121e0009834880026037e0009800480abe000202af802f80abe00fe02af80da80abe00b202af803b80abe036602af803480abe0df608108156c088c10c5018b84a681692004b00750012c1c1c004b009b0012c0854004b00470012c1e4c004b00490012c00c4004b01650012c05b4004b016f0012c132c004b08d90012c1a6c004b090b0012c1ad4004b04790012c1dec004b07870012c1e2c004b01b10012c136c004b08d70012c2184004b07d70012c1ed4004b06950012c134c004b08190012c12d4004b07170012c1e94004b06bb0012c1afc004b06c90012c1b44004b06db0012c01e4004b00410012c00940317009d00c5c0204031706e700c5c1b8c0317062b00c5c0a8c0c6500818375802060fd600818377802060dd2008183f780206054606f08012c136c004b) (ReplayFast.packedGroup 1 0x98018800260526000980408002608fa000982428002601360009802380026094a000983c9800260092000980b28002602d6000980b68002602de000983c480026004e))))
def a7 : List (Nat × Nat) := [(4,0x84c1f00ea060826010a08103f81700b004f020807402200e), (18,0xe106c0304140085040813c08201d), (58,0xe1060828010a081027810403a014), (60,0x36019c0a004b02140d404f02080f006002000e8060024011), (64,0x76b07f03e0102041), (77,0x1e00c1042820409e041), (131,0x26807301e00e006a014), (134,0xfe07c03781b40a004e025810a081027810402200f), (197,0x3f41f00f106082140f002c), (213,0xf9070830410a08103f01c809e041), (216,0x4001e20e106c035c19e0a0), (219,0x2000fd07c03c81e20eb068033c182085), (242,0x3f81f00a80428204082028), (266,0xf1070830410a010), (267,0x2000e106e035c18e0a0), (299,0x2000f107083701ae0a0), (329,0x3f81f00980428204082018), (342,0x6601ac0b804f026812808202d010004401c00c)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x77b0001c1de4000707870001c1e2c0007019d0001c0a9c000706b30001c1834000706090001c13d40007056d0001c043c000700e70001c172c0007092b0001c1ae4000706e30001c1aec0007063f0001c1954000706af0001c1b04000707e90001c1aa4000706c70001c1b7c000708f10001c1a8c000706d10001c1b54000707d30001c1a74000706e10001c1b2c0007068d0001c2064000706870001c1f5c0007067f0001c136c000706770001c078c0007066f0001c244c000708a10001c199c0007065f0001c19640007064f0001c1924000706450001c19040007063d0001c00a40007000300c2c064c030b01bf00c2c06f4030b069100c2c1a54030b069704874000e08f2000382658000e0092000380238000e0f260003804d8000e0daa000383658000e1032000383eb8000e09b6000380f18000e1142000380148000e0ef6000383c58000e1116000383638000e0dae0003841b8000e0132000382468000e09220003825d8000e02d6000380b68000e02be000380578000e01a2000380728000e11ee000382498000e0672000384478000e076e000380c28000e0026000384088000e000601b38053806ce015a01b38259806ce091601b3842f8227a033b009d00cec1294033b079300cec2364033b069b00cec242c033b06b500cec23d4033b047900cec1e04033b077f00cec1dec033b077900cec1e2c033b06f100cec187c033b04fd00cec15dc033b063300cec2374033b061500cec07d4033b05d700cec14ec033b07ef00cec1aec033b063f00cec1954033b06e300cec1adc033b037500cec1bbc033b06bf00cec1abc033b08db00cec0b6c033b06eb00cec1b14033b06a900cec079c033b04ab00cec1b9c033b06cf00cec23c4033b06db00cec1b74033b07d300cec1b44033b068d00cec1b24033b068700cec2064033b067f00cec1f5c033b067700cec136c033b066f00cec222c033b01e300cec199c033b08a100cec197c033b091700cec0704033b065900cec193c033b064900cec1914033b064100cec18f4033b002900cec0624033b048d00cec0264033b019300cec02bc033b020500cec080c033b04a700cec01d4033b051900cec001c033b00a700cec02b4033b04b300cec122c033b076300cec1b0c033b043100cec0ea407f5019384428064e007601938009820420313065d00c4c0d0c04a9010d805e8003a00eb0781003ac1df400eb0481003ac0d6c058d0009804d80026008e00098252800260f2600098024800260062000980b68002602de000982658002611b20009834d8002612160009835a8002611ea0009823c800260f02000983be800260ef6000983bc800260f1600098004801d6004a0075804e801d6001600758378801d60c3e0075827e801d60aee00758319801d611ba0075830a801d603ea007582eb801d60fde0075835d801d60c7e0075832a801d60dc60075835b801d60dde0075835f801d60d5e0075846d801d60dd600758362801d60d52007580eb801d603ce00758373801d60d9e00758478801d60db60075836e801d60fa600758368801d60d1a00758364801d60d0e0075840c801d60cfe007583eb801d60cee0075826d801d60cde007580f1801d60cce00758450801d60cbe007580e0801d60cb200758327801d60c9200758322801d6124200758320801d60c7a00758088801d600fe00758102801d6128a00758101801d6008200758253801d60c86007581ad80b1a001700490005c00c4001700250005c02740017009b0005c011c001704a50005c1e4c001701650005c05b40017016f0005c132c001707890005c009c001706a10005c23640017069b0005c242c001708f50005c11e4001707850005c1dec001707790005c1e1c0017078b0005c0a9c001706b30005c1834001706090005c13d40017056d0005c043c001700e70005c172c0017092b0005c1ae4001706e30005c1aec0017063f0005c1954001700990005c1abc001708db0005c1b04001707e90005c1aa4001701ef0005c1b1c001706df0005c23c4001706a30005c1b44001706d70005c1b54001707d30005c1a74001706e10005c1b2c0017068d0005c2064001708370005c1a1c001707d70005c19fc001704db0005c19dc0017088b0005c078c0017066f0005c244c001708a10005c199c0017001b0005c197c001706590005c193c001706490005c1914001706410005c18f4001700290005c002c00eb0691003ac243c00eb0697003ac1a5400eb01db003ac06f400eb0193003ac239400eb02ad003ac01fc00eb01b5003ac226400eb087d003ac06cc00eb018904084002e0052000b800d8002e0d8e000b836b8002e0daa000b83658002e106e000b82468002e0922000b80b28002e02d6000b80b68002e02be000b80df8002e001600758472801d6015e00758068801d601ca00758053801d6018e0075847b801d609660075825b8208a004b0025003ac184400eb02a3030a40096054e00258158818e2001304850004c026c001300470004c1294001307930004c1e44001300490004c00c4001301650004c05b40013016f0004c132c001307890004c009c001306a10004c23640013069b0004c242c001306b50004c23d4001307850004c1de4001307870004c1e2c001302150004c095c001304ab0004c01d4001307070004c18fc001300250004c129c001307990004c0f2c001303cd0004c1e6c0013079f0004c0fbc0013010d0004c0204001304d30004c1f5c001304db0004c06dc0013000900cec187c033b063300cec2374033b01f500cec1aec033b06e300cec1adc033b001b00cec1afc033b06e700cec1abc033b08db00cec1b14033b06db00cec1aa4033b06d300cec23c4033b06a300cec1b34033b07d300cec1a74033b019d0157c1a34055f02ad0157c1a1c055f09190157c1a54055f067f0157c1a5c055f06770157c243c055f066f0157c1a44055f06670157c06fc055f065f0157c2394055f007f0157c01dc055f04830157c01ac055f00650157c1a14055f08ef0157c0dec05d1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x29300c2c0bcc030b02ff00c2c026c030b021500c2c0204030b03a300c2c12ec030b004700c2c1294030b079300c2c0124030b016d00c2c05bc030b04cb00c2c2364030b069b00c2c242c030b06b500c2c23d4030b077b00c2c1e2c030b02a300c2c18ac030b061b00c2c062c030b055700c2c1b8c030b06bb00c2c006c030b002d00c2c1b9c030b06bf00c2c1b6c030b06d100c2c1b1c030b06c900c2c1b04030b081900c2c1adc030b07d700c2c236c030b04db00c2c0194030b088b00c2c0f0c030b08c300c2c06dc030b042100c2c0224030b07b500c2c0ffc030b080900c2c001c03c90009829d80026054605368001c026c000700470001c0124000700310001c132c000700090001c000c030b002500c2c095c030b03df00c2c14ec030b02a3029b4000e00120003804d8000e008e000383c98000e0092000382658000e0ef6000383c58000e00060185847c8061604ae018581e5806160cbe018581ef80616036201858333806160a5e018582998061609b60185846b806160cde0185835d806160dc6018583eb806160f6a0185833b806160fd2018583ff80616096a0185833f806160dbe0185844c806160d0e01858360806160d1a0185835b806160fa601858357806160d5208f08001c01240007009d0001c00240007009b0001c011c000707930001c00c40007016b0001c05b40007016f0001c132c000707890001c009c000706a10001c23640007069b0001c242c000704790001c1e140007) (ReplayFast.packedGroup 0 0x30b003100c2c000c030b002500c2c0be4030b000900c2c0bf4030b))))
def a8 : List (Nat × Nat) := [(1,0x1820a0042820409e041), (4,0x3f81f009c042820408201c), (5,0x70030410a08103f813c08201d), (18,0x1fc0f80700214102041), (58,0x1f20d80608280132085), (134,0x10a045012807602d00d003801800b), (194,0x3e018208504081fc09e041), (196,0x4500f9078830410a028), (201,0x155022009002800c005a029010004401c004)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4383578010e0a32004382ad8010e0dd6004383548010e005a004383738010e11e20043836d8010e0fa6004383688010e0d1a004383648010e0d0e0043840c8010e0cfe004383eb8010e0cee0043826d8010e0cde004384458010e0cce004382108010e10be0043848b8010e0766004383da8010e0312004382588010e0862004382468010e0132004380038010e07f60043801c8010e091600438057802b20017003d0005c00c4001700490005c00240017009d0005c00940017010b0005c130c001700030005c0e8c001703a10005c026c001704bb0005c011c001704a50005c1e4c001701650005c05b40017016f0005c132c001708d90005c1a6c0017090b0005c1ad4001708f50005c1dec0017078b0005c002c008706f10021c187c008706330021c2374008706150021c07d4008707ef0021c1aec008706e30021c1adc008704910021c1bbc008706bf0021c1abc008708db0021c1bac008706c50021c1aa4008701d70021c079c008706e70021c1b3c008708f10021c1b6c008706dd0021c1f4c008706d10021c1a34008706c90021c1a1c008708190021c19fc008707d70021c19dc008704db0021c19bc0087088b0021c078c008706670021c10840087085f0021c1094008708a10021c245c008704a30021c1ed4008704b70021c006c008701890021c10c4008700990021c110c008700c70021c129c008702090101400f6004a003d8004800f60006003d81d1800f60736003d804d800f60976003d8023800f6094a003d83c9800f60f22003d8024800f6098e003d8018800f602ca003d80b6800f602de003d8265800f611b2003d834d800f61216003d835a800f611ea003d83bd800f60f12003d83c3800f60f16003d81fe800f60f6a003d8206800f6007a004382428010e0016004383788010e0c3e004383198010e11ba0043830a8010e03ea004383f78010e0d76004383718010e0d6e004383778010e0d7e004383578010e11b6004383758010e0d8a004383548010e03ae004380f38010e0dce004383678010e11e2004381f08010e0db60043836e8010e0fa60043822d8010e0da2004383468010e098a004383e28010e08a2004383648010e1232004382118010e0d0a0043840c8010e0946004380358010e0fae0043826d8010e03c6004384508010e00360043803b8010e00fe004380e88010e11ca004380d78073a007b0031001ec0094007b0009001ec026c007b0403001ec010c007b0003001ec00f4016b08a1005ac0bdc016b052d005ac0a9c0a75004382c28010e054e058e801ec11f4007b0031001ec0124007b0009001ec0274007b0025001ec042c007b0003001ec05b4007b016f001ec00f4008700b50021c02bc0087004300c1c18540307053b00c1c0704030702f500c1c0bb40307051900c1c156c0307000700c1c00b400710043823e8010e004a004380018010e008e004382528010e02da004380b78010e02be004380138010e11ea0043823c8010e054e004383598010e0c120043827a8010e0ada004382968010e12560043817a8010e05da0043846d8010e0a1e004382a68010e03de004380038010e005a004380428010e01060043801c8010e00da004380218060e037e018380de8060e0fc6018380c181c6a021705cb0085c0a9c0bad003d8004800f60136003d8201800f60966003d8012800f60006003d8024800f60062003d80b5800f602da003d801e8042e054e010b80fa8042e0a76010b804c8042e05ea010b80538042e000e0518801ec043c007b052d001ec0264007b02f5001ec029c007b000702874009600920025800480096013a00258261800960006002581d18009607420025804d80096008e002583c98009602ca002580b58009602da002580b78009609960025844d800960faa00258347800960d1200258340800960cf2002583388009608f2002583bd800960f0e002583c580096042a002581e58009605f20025817f8009605e60025817e80096004a003d80d9800f609b6003d846b800f610c2003d83eb800f60f6a003d834a800f609a6003d80de800f60f46003d8221800f60966003d8201800f6007a010b828f8042e126a010b828d8042e09fe010b82928042e000e010b832f8042e005a010b801c8042e0cd6010b80578042e10ba010b804c8029a007b078b001ec1e1c007b0479001ec1e4c007b01b3001ec2184007b0695001ec1c5c007b06bb001ec0854007b01bd001ec0274007b04a5001ec0674007b06b7001ec0074007b06c1001ec06ac007b07e9001ec1b8c007b0513001ec173c007b0553001ec1624007b0041001ec041c007b002d001ec001c007b010b001e406ce097601b383bd806ce0f1601b38445806ce078601b3849f806ce084201b381fe81ed2035706df00d5c1b54035704bb00d5c1e4c0357077b00d5c1e2c035706c700d5c1b2c035706d100d5c2064035706e100d5c1f5c035704db00d5c222c035703c3044740676013a019d825d80676098e019d847a806760d5e019d846d806760d52019d8478806760fa6019d8346806760d0e019d833f806760cee019d8488806760cde019d833a806760cce019d8486806760cbe019d848b8067611de019d80c480676005a019d8032806761186019d80448067601aa019d80c280676129a066480c2c009c030b047900c2c1244030b001b00c2c0264030b08e500c2c0334030b00c700c2c06fc030b01bd00c2c12dc030b075b00c2c1db4030b071b00c2c08b404550025800480096006200258319806aa001300030004c026c001300470004c1294001300490004c00c40013016d0004c05bc0013015f0004c1e24001300270004c1a84001308f50004c1e14001307870004c0094001302150004c0be4001302f30004c0024030b018500cec18cc033b08dd00cec07d4033b055b00cec1adc033b001b00cec00b4033b06af00cec236c033b06a900cec0194033b01f100cec1a8c033b008500cec20f4033b069d00cec0224033b01db00cec2394033b069500cec06fc033b069700cec243c0d21) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x43001cc0a9c007306b3001cc183400730609001cc043c007300e7001cc14b4007306b9001cc1b8c007306bb001cc123400730099001cc0bd4007302ed001cc1b04007307e9001cc143c0073054d001cc1b7c00730007001cc00b4007306d5001cc1b2c00730819001cc1f5c007304db001cc222c00730421001cc217c007304a3001cc0ecc007307b5001cc00e4015f04b10057c10c4015f00af005ac0fec016b048b00564010e08fa0043825d8010e0f260043846c8010e0d36004384858010e0d6a004383bd8010e0f16004383788010e0c3e004383198010e11ba0043830a8010e03ea0043829d8010e0fde0043835d8010e0dc60043835b8010e03820043817a8010e05da004383778010e0d7e) (ReplayFast.packedGroup 2 0x13000b0004c00f4001300310004c012400130009001cc027400730025001cc042c00730003001cc0e8c0073009b001cc12ec00730047001cc1e4c0073016b001cc05b40073016f001cc132c007308d9001cc1a6c0073090b001cc1dec0073078b001cc11f40073))))
def a9 : List (Nat × Nat) := [(4,0x182085040813c082011), (5,0x182085040813c08201d), (18,0x1c20c1042820409e041), (194,0x4b022008503e01c009e04101e00d406002d014807402200e), (217,0x10007e83e41e40f1070833c160085)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb002bc133c00af058b002bc0cdc00af04cd002bc1e0c00af077d002bc126c00af08a9002bc0c3400af011b002bc0c040bc5004984838012611e2004983e9801260d1a00498343801260cfe0049833b801260cde00498333801260cbe0049800580126099e004982668012609120049847380126012e004980498012611f2060e8023c002c008f04cd0023c1234008f08b100554010e0016004382678010e0942004381bc8010e01be05bc8018c1f44006307cf0018c002c006304cf0018c123c006300bd0018c02e4006305f30018c16f40063036d0018c0de406c9000b83c48002e004e000b83508002e11ea000b846c8002e08f2000b83c38002e09ba000b83fe8002e116a000b82698002e09a2000b826b8002e09aa000b842d8002e1042000b83c98002e097a000b84838002e09f2000b830c8002e0ae2000b83f08002e0d46000b834e8002e0d3e000b84978002e1252000b83568002e0ff2000b80cc8002e0eb2000b834a8002e10e2000b834b8243a000704cb0001c1e24000700270001c1a84000708d90001c11e4000707850001c1dec000707790001c1e1c000707750001c1e2c0007015f0001c05bc0007016d0001c05ac000701650001c00c4000700490001c000c001704d90005c1f5c001704d30005c13440017000b0021c0094008702a30021c0a94008700430023c228c008f08d70023c17fc008f06990023c1e3c008f04f30023c1804008f05fd0023c15a4008f06030023c1ed4008f02150023c249c008f069f0023c1294008f063f0023c1b8c008f06bb0023c1954008f009d0023c12d4008f083b0023c1a8c008f07e90023c1724008f07d30023c1aa4008f093d0023c1b7c008f068d0023c1abc008f06870023c1adc008f067f0023c1b04008f06770023c2264008f066f0023c1d84008f01870023c063c008f07690023c199c008f06910023c197c008f09170023c243c008f06590023c0624008f06970023c193c008f048d0023c1a54008f06490023c1914008f06410023c18f4008f08110023c0054008f0047002bc026400af00ab002bc02cc00af087d002bc23e400af02f902954011e129a05988021c1344008708f50021c20d4008708670021c00e4008707cd0021c1f3c008707950021c1f2c008709070021c18b4008706230021c06b4008702ab0021c23c40087009d0021c0854008703c30021c1f4c008705d10021c1a34008706870021c19fc008706770021c19bc008706670021c197c008709170021c23e4008701890021c1234008700430023c1aac008f09290023c1ab4008f0047002bc0e5c00af0373002bc111400af0447002bc168c00af04a7002bc0f3c00af04b3002bc026400af0515002bc010400af0007002bc015c00b700b100534011e090a004783e88011e0f96004783e78011e098e0047822f8011e08ba0047825b8011e0822004782558011e0b460047800d8011e0132004780638011e01a60047803b8011e0906004780328011e00d6004782aa8011e0be6004781bd80d8a0087078b0021c1864008706bb0021c23d40087003d0021c1adc008706c10021c1de4008704f90021c18fc0087077b0021c15c4008706550021c241c008708f10021c1f4c0087068d0021c1a1c0087067f0021c19dc0087066f0021c199c0087065f0021c19640087064f0021c1924008706450021c19040087063d0021c1214008708d90021c1e24008700270021c1a84008706a30021c1a7c0087069d0021c188c008707d10021c1ecc008707cb0021c1f3c008708670021c20d4008704d10021c134c008704c70021c11e4008707870021c1ddc008706a50021c1fec0087018d0021c1f7c008706c30021c20440087090f0021c1b2c008700110021c1a5c008707e50021c1a54008706cd0021c066c008700430023c12dc008f04110023c168c008f00990023c0304008f00c70023c04e4008f00d30023c011c00b7049d002dc0db400b7045d002dc12ac00b70077002dc120c00b70361002dc0d8c00b7031d018c4011e0be6004781388011e00ce012a8021c0044008707790021c13e40087063f0021c1dec008705710021c1954008709070021c23c4008707d30021c1a34008706870021c19fc008706770021c19bc008706670021c197c008706590021c193c008706490021c1914008706410021c18f4008706230021c1f2c008707cf0021c11e4008707770021c20a4008704230021c0db4008704b90021c1064008705f30021c16f4008700c30021c019c008709510422400f60d4e003d8357800f60d62003d83558202a007308d9001cc1a6c0073090b001cc1ad4007308f5001cc1de400730789001cc1e2c00730797001cc02a4007304a9001cc188400730617001cc1b64007306e3001cc1aec007307e9001cc1afc007306e1001cc1b44007306c7001cc1b24007306c1001cc1b0c007306b7001cc203c11b50025826c800960fae0025846c800960d3600258485800960d6a0025847a800960f1600258378800960c3e0025831a800960c660025846e800960c0a002583f7800960d7600258371800960d6e00258433800960dde0025835f800960d5e00258375800960d5600258373800960ff60025836d800960d860025836881b22001700030005c1364001707d70005c00c4001708d90005c1a6c0017090b0005c1ad4001708f50005c1e2c0017005b0005c0024001702a70005c1bc40017061f0005c18cc001708dd0005c1814001707ef0005c1aec001706e30005c1adc001708670005c1bbc001706bf0005c1abc001706eb0005c1aac001706e70005c1fec001706db0005c1b0c001706d103644002609b2000983eb8002611b20009834d8002612160009847a800260ef6000983c5800260bf600098359800260c1a000983048002610ce00098495800260d7200098371800260d76000983da800260d5e00098360800260fd20009825a800260d560009836f800260ff608988001c00c4000700030004c00940013000b0004c0024007308a1001cc0bdc0073052d001cc0a9c0a75) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5b82678016e099a005b80018016e0926005b819b8016e1036005b80248016e0bc6005b80a7805c20087058b0021c241c008708f10021c1f4c0087068d0021c1a1c0087067f0021c19dc0087066f0021c199c008709170021c244c008707d10021c1ecc008707cf0021c002c008704cf0021c1334008700030021c1e14008707830021c1df40087077b0021c1ddc0087078b0021c127400870043002dc0d8c00b70365002dc120c00b70319002dc003c00b70493002dc11ec00b70337002dc012400b70057002dc05c400b7005b004dc0c3401370843004dc227c01370359004dc10640811005b83e78016e0f9a005b80058016e099e005b82668016e0602005b81948016e0bc6005b80ab8213a00af) (ReplayFast.packedGroup 2 0x4dc00c401370491004dc002c013704cf004dc03340137017b004dc03bc013700d7004dc033c01370047004dc016c0137036d00214016e0b16005b80188016e0922005b83d98016e0ef6005b83bb8016e0be6005b818b8016e00e2005b80868016e08f6005b804d8016e00ae005a804dc002c013704cd004dc16f401370151006f4016e0016))))
def a10 : List (Nat × Nat) := [(1,0x608214102041), (4,0xf207002140c004e), (5,0x380085), (18,0x7f02140fc04e), (24,0x1fa0f304280b405600b), (28,0x8003f41e40e6070835819e0c104281c008e041), (30,0x1bb8d8a0f3), (33,0x4fc14009704281fa0f3073033c1780bb05602140dc06802500f006002a014009801800b), (35,0x9403cc10a06801800a404c024), (36,0x1fa0f306782c010a021), (43,0xf30578214072028), (45,0x28012e08503f41e60cf05d02140dc05b02500f006002d014009801800b), (77,0x27e07e83cc1cc0cf04281b80d005b02500f006002d013009001800b)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x698267801a6099a00698001801a6014e00698034802ae092200ab800c802ae016a00ab8114802ae015600c380648030e050200c3813c8030e04ee00c381338030e04da00c381298030e0de200c382f98030e0c5a00c381be8030e08de00c3846f8030e078204688055c1f44015707cf0055c002c015704cf0055c123c015700bd0055c02e4015705f30055c16f40157037901b2401a6014e00698021801a60f0e006983c4801a6004e00698350801a6120e00698351801a60d3a00698487801a60d2e0069834a801a603b2006980cb801a60f6600698005801a6099e006983c1801a60efe006983be801a60eee006982d1801a600b600698055801a609be0069847d801a6067a0069817b801a605f60069818f801a606460069829a801a60a2a00698457801a6091e006980348030e008200c381e38030e10aa00c3823d80afa015705a30055c010c015701d90055c065c015707950055c1f3c0157000b0055c133c015704cd0055c000c015707830055c1dfc015707870055c026c0157033f0055c0c7c015703230055c12dc0157048f0055c02ac018701a10061c071c0187060f0061c02bc018703110061c1064018705f30061c01c40187026d0061c09e4018702890061c0a14018701cf0061c04ac018704ad0061c1284018701550401402be008600af83bc802be09f200af831f802be0ef600af82b8802be0caa00af8483802be11e200af83e9802be0d1a00af8343802be0cfe00af833b802be0cde00af8333802be0cbe00af832c802be0c9e00af8324802be0c8a00af8320802be0c7a00af8005802be099e00af8266802be000600af823c802be0eee00af82de802be01e600af84a8802be01ba00af8071802be050600af8007802be0e9a02788055c168c015700430055c1de4015704f90055c18fc0157077b0055c15c4015706550055c241c015708f10055c1f4c0157068d0055c1a1c0157067f0055c19dc0157066f0055c199c0157065f0055c19640157064f0055c1924015706450055c19040157063d0055c002c015704cf0055c1334015700030055c11e4015707770055c068c015702870055c09e40157074d0055c09b40157000f0055c17cc015709510055c212c0b79009b80058026e099e009b82668026e0006009b83c38026e0c46009b81128026e01fe009b80e48026e0482009b8126806820087000b0021c13340087049f0021c051c014d003183c5800c60c320031835d800c611ea0031801e800c60d6e00318360800c60d8e0031836b800c60dbe00318372800c60dd600318377800c60fde003183c3800c60f1200318013800c60d4200318483800c60d460031834e800c60fca00318365800c610ea00318487800c60d2e0031834a800c608f2003183bc800c609f20031831f800c60ef6003182b8800c60caa00318478800c60fa600318346800c60d0e0031833f800c60cee00318337800c60cce0031832f800c60cb200318327800c60c9200318322800c60c820031831e800c609a600318268800c610ce00318361800c6031e00318408800c60ed2003183b2800c60ec20031848f800c6001600318267800c6099a00318058800c60062004382d18010e06e6004384a68010e0c460043802d8010e0086009b80b18026e02b6009b809e8026e0be6009b84258026e0b7a009b804d802ae039200ab84a8802ae02c200ab83b2802ae001600ab8267802ae099a00ab8001802ae1092087e804dc002c013704cf004dc137c0137033d00614016e0f0e005b83c48016e004e005b83508016e0d46005b834e8016e121e005b834b8016e0d2a005b84788016e0fa6005b83468016e0d0e005b833f8016e0cee005b83378016e0cce005b832f8016e0016005b82678016e002a005b8498823ea0087000b0021c133c008705a30021c2534008706230021c0dcc008704c70021c065c008707cb0021c1f3c008704cd0021c000c008707870021c010c00b703a3002dc0e9400b708fb002dc20a400b7045d002dc072400b704b7002dc12ac00b70245002dc09340341004380058010e099e004382d18010e129a004383118010e06e6004380cb8010e120e004384788010e0fa6004383468010e0d0e0043833f8010e0cee004383378010e0cce0043832f8010e11ea0043801e8010e1256004382668010e0006004383c18010e0f02004383bf8010e0f0e004380618010e063e004380e48010e096e004381228010e0492004381268010e10fa004380d08010e0a6a004382558010e10ca02da8018c02c4006301970018c002c006304cf0018c1334006304910018c0064006300310021c050c0087009b0021c02d400870043002dc032400b700ab002dc0db400b7039b002dc0dd400b7005b0057c14d4015f01770057c21f4015f039904734010e016a0043804d8010e0016004382668010e0162004380a18010e0062004382488010e02f600438021802ba018704c70061c241c018708f10061c1f4c0187068d0061c1a1c0187067f0061c19dc0187066f0061c199c0187065f0061c23d40187003d0061c24ac018707cb0061c1e54018707cf0061c002c018704cf0061c1334018707890061c1e1c018704df0061c239c0187039b0061c0e9c018702f70061c0bfc018708650061c0f8408b900b58005802d6099a00b583bf802d60efa00b5824a802d601e200b5807b802d601f200b582de802d609be00b58311802d6078e00b5815c80afa0137000b004dc1334013700b1004dc050c013700f5004dc0264013500b18005802c6099e00b182e8802c606de00a6802dc00c400b70019002dc124400b70197002dc002c00b704cf002dc133400b700af002dc032400b700ab002dc0e6400b7039b002dc0dd400b708e7002dc14d400b7087d002dc03a400b7007d002d402be01de00af80678016a015704c70055c1f2c015707cf0055c002c015704cf0055c12dc015702270055c117c0157047103114010e0016004382678010e06da004380778010e019e00428053c1f44014f07cb0053c1e0c014f07810053c0d240ba1) (ReplayFast.packedGroup 4 0xb0018c133c006304cd0018c000c006304790018c1e0c0063077f0018c1e1c006307e50018c1b5c006306cb0018c1b7c006307e70018c21d4006306c30018c1b940063090f0018c1d84006307650018c063c006307690018c1bac006306970018c2044006306ef0018c1a54006307ef0018c065c006300310023c08cc008f01d90023c010c008f00690023c0e5c008f03990023c0e6c008f08a90023c239c008f00150023c026c008f00ab0023c168c008f03690023c0dc4008f05f30023c14d4008f00710023c09b4008f00930023c01dc008f00b30023c04d4008f027f0023c09e4008f027b0023c12dc008f02530023c1f6c008f062d0023c123c008f01890023c04a4008f00fb0023c040c008d00ab80cb802ae03b200ab8005802ae099e00ab8266802ae073200ab81cd802ae11ce00ab800a802ae013600ab81ce802ae071a00ab83e8802ae0f2a00ab83e7802ae0ef200ab83bb802ae015600af8247802be0e0600af805e802be017200af82f9802be0b7a00af81b5802be0fb200af820c802be05ae00af815d80cba015707870055c1ecc015704910055c1e2c015702290055c104c015700b50055c065c015701d90055c00540157009b0055c12ec015700430055c0324015700af0055c069c015704190055c0684015704a30439401a60086006983c3801a60f1200698013801a60d4200698483801a60d460069834e801a6121e0069834b801a60d2a006980ec801a60f9e006983e6801a60016))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8f10018c1f4c0063068d0018c1a1c0063067f0018c19dc0063066f0018c199c0063065f0018c19640063064f0018c1924006306450018c19040063063d0018c245c0063078b0018c1864006306bb0018c23d40063003d0018c1adc006306c10018c1b1c006307890018c009c006306a10018c1a8c0063069d0018c219c006304d10018c134c0063) (ReplayFast.packedGroup 0 0x18c1de4006304f90018c18fc0063077b0018c15c4006306550018c241c0063))))
def a11 : List (Nat × Nat) := [(24,0x4d61c7079833c10a05b), (33,0x7982140fa03d), (45,0x1b184920cf056821401a00b), (77,0x1e60f004281f40dc05c026812802200c), (83,0x7982f010a034), (88,0x7e83cc10a034), (90,0xf3067821406202d)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x93005ec0e94017b04df005ec20a4017b03450417401ae0fa2006b83e7801ae0016006b8267801ae0906006b8035802f600ca00bd82f9802f60aaa00bd81bd80d8a017704c7005dc1f2c017707cf005dc002c017704cf005dc12dc0177021d005dc117c017704710311402ce0fa200b383e7802ce001600b38267802ce091e00b3805d802ce017e00b382de802ce0be600b381bc80d92015f00b10057c002c015f04cd0057c14d4015f01450057c1f3c015f07cd0057c133c015f036d0057c0e64015f038d0057c0e74015f03730057c17cc015f00490057c239c015f05a30057c02fc015f02750057c01ac015f00b50057c006c015f00770057c04d4015f00d30057c04ac015f00c90057c0554015f021d0057c1bc4015f06230057c105c08d100ab8034802ae016200ab8263802ae0f6600ab8018802ae0d9a00ab83bc802ae09f200ab831f802ae0ef600ab82b8802ae0caa00ab8483802ae11e200ab83e9802ae0d1a00ab8343802ae0cfe00ab833b802ae0cde00ab8333802ae0cbe00ab832c802ae0c9e00ab8324802ae0c8a00ab8320802ae0c7a00ab846c802ae0f1200ab8013802ae0d4200ab8351802ae0d3e00ab834e802ae0f9600ab83e7802ae09a200ab8005802ae099e00ab8266802ae08f200ab83c2802ae0f0e00ab8255802ae0e9600ab83a4802ae00e200ab829a802ae03b600ab80eb802ae0d2a00ab8307802ae0d2e00ab8239802ae121e00ab822e802ae08c200ab8348802ae06da00ab81cd802ae0e4600ab838f802ae0be600ab83ee802ae102200ab81cc802ae11ce00ab8024802ae06e600ab825b802ae0f6600ab8005802ae099a00ab83c3802ae0f1600ab82d1802ae016a00ab80a1802ae105e00ab805f802ae001600ab8267802ae0eee00ab800b802ae109a00ab8064802ae08f600ab8068802ae10a200368038c131c00e307cb0038c1f3c00e3000b0038c133c00e304cd0038c1e0400e3077f0038c121400e303750038c0b6c00e303a7022e401a60f160069830c801a60d760069847a801a6007a0069835b801a60d8200698433801a60f6600698018801a60d9a006983aa801a60d8600698365801a60daa0069836f801a60dca00698375801a60dde006983f7801a60fce006983bc801a609f20069831f801a60ef6006982b8801a60caa00698483801a611e2006983e9801a60d1a00698343801a60cfe0069833b801a60cde00698333801a60cbe0069832c801a60c9e00698324801a60c8a00698320801a60c7a0069846c801a60f1200698013801a60d4200698351801a60d3e0069834e801a60f2a00698268801a609a600698005801a6099e00698266801a608f2006983c2801a60f02006983bf801a60f0e006983bb801a6046600698021801a604d200698059801a60d2a0069834b801a6121e00698348801a60fba00698390801a60e3e00698408801a600d200718255801c603aa007180ee801c60e9600718307801c60a6a0071817c801c605be0071816d801c60732007181ce801c606e2007181b5801c611ce007182d1801c605a600718009801c601820071805a801c60442007181f4801c60192007181fa801c60272007181d8802aa00d302690034c010c00d3000b0034c133c00d304cd0034c000c00d300690038c168c00e300c10038c02d400e302210038c09e400e302810038c0a3c00e300c90038c004c00e300170038c137c00e305350038c0bdc00e308e70038c0d1400e3023f0311401a6033e00698134801a6008600698483801a611e2006983e9801a60d1a00698343801a60cfe0069833b801a612260069848c801a60f6600698005801a6099e00698266801a60006006983c1801a60efe00698248801a610a600698034801c6015e0071813c801c6096e0071810c801c60c460071819f801c60fb60071818f801c60636007180f6801c60736007181ce801c606e20071820c801c611ce00718439801c60a6a00718049801c6075e00718008801c600ee0071809a801c2015f00690057c1244015f02690057c010c015f07b30057c1e54015f000b0057c133c015f07830057c1dfc015f02890057c0a14015f028d0057c073c015f00af005ec12b4017b0213005ec12dc017b0219005ec188c017b033f005ec1f6c017b031f005ec0c6c017b01ed005ec106400e100b38134802ce008600b38005802ce099e00b38266802ce000600b383c1802ce0efe00b380ec802ce043e00b3813c802ce051200b38142802ce04fe00b38140802ce051a00b38147802ce016600bd8247802f6017a00c382d18030e00d200c384568030e067e00c381918030e073600c381b88030e11ce00c3829a8030e012600c3800e801da017b048f005ec1f44017b07cf005ec002c017b04cf005ec1334017b00bb005ec02fc017b05bd005ec17cc017b0379005ec0d94017b07d9005ec0e64017b039b005ec0dac017b0483005ec239c017b0535005ec007c017b0093003b402ce032a00b383d9802ce001600b38267802ce099a00b38109802ce015e00b382d1802ce016a00b38064802ce019600b38010802ce003e00b3829a802ce09be00b3817b802ce11ce00b381cc802ce068200b38053802ce0132058a8057c12e4015f07950057c1f3c015f07cd0057c002c015f04cf0057c1244015f00690057c073c015f04ad0057c01c4015f00ab0057c212c015f05bd0057c08dc015f08870378402ae001600ab8266802ae0be600ab8095802ae094200ab80aa802ae103e06f08038c1f3c00e3000b0038c133c00e304cd0038c0e3400e3039d0038c0da400e308bf0038c17cc00e3012b0038c05540c6900698005801a6099e00698034801c606d2007181b8801c60be600718035814d200d304830034c1f4400d307950034c1f3c00d3000b0034c133c00d300690038c14d400e3006b0038c019400e305f30038c155400e3037b01b1401a6001600698267801a60f02006983bf801a60f12006983c3801a6090a00698181801a605ba0069817c80f8a008f04910023c0304008f00190023c02d40191) (ReplayFast.packedGroup 3 0x69000bc02c4002f000b000bc1334002f0145000bc02ac002f07b3000bc00c4002f06cd000bc1de4002f04f9000bc18fc002f077b000bc15c4002f0655000bc241c002f08f1000bc1f4c002f068d000bc1a1c002f067f000bc19dc002f066f000bc199c002f065f000bc1964002f064f000bc1924002f0645000bc1904002f063d000bc2364002f0789000bc009c002f06a1000bc1a8c002f069f000bc1a74002f0479000bc1e1c002f05a3000bc02d4002f00b3000bc02ec002f00bd000bc02fc002f0021000bc005c018706950061c2044018706970061c243c0fb900bf8064802fe01a60076805ec1ecc017b07cb005ec1f3c017b000b005ec133c017b04cd005ec1e1c017b078b005ec0124017b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1183e9800460d1a00118343800460cfe0011833b800460cde00118333800460cbe0011832c800460c9e00118324800460c8a00118320800460c7a0011846c800460f1200118013800460d4200118351800460d3e0011834e8004608f2001183c380046003a00118008800860d2a00218408800860d2e0021848781f72002f0535000bc01ac002f) (ReplayFast.packedGroup 0 0x1183bc8004609f20011831f800460ef6001182b8800460caa001184838004611e2))))
def a12 : List (Nat × Nat) := [(8,0x38e0f3042807402200d), (11,0xe383cc19e0bc056027010a05b), (35,0x2580f306782140d806b02680f005a00b), (52,0x38e0fc079833c10a05b), (53,0x1e60bc042816c03a01b), (56,0xfd079837013a085), (85,0x38e0f306782140ba05b), (87,0x9f81fa0f306782f414009c04281ac0b805b), (89,0x1e60bc04281ac05a02b), (93,0x3f41e60bc04281b40d602d), (95,0x5602700d805c01e00c005a02a010007403400c)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4cf0010c0dd4004304c70010c1f2c004307cf0010c1334004307870010c008400fb05a3003ec20bc00fb0013003ec117c00fb03a50473400860c460021800580086099e002181ba800860606002182418008600e2002181ef800860c1e002183ca80086099a002180018008611f60021804b80086039600218010801f605a2007d803e801fe0be6007f80ff801fe04ea007f8107801fe049e007f80e7801fe0ede02408036c01c400db03df0036c183c00db000b0036c133c00db03750036c1f2c00db07cf0036c133400db00030036c122400db03930036c0e9c00db02f70036c0bb400db08290036c137c00db05550036c12dc00db01eb0036c004c00db05a30036c253400db06230036c072c00db01ff0036c093c00db001f0036c03fc0481001f83e78007e0f9a001f825c8007e045e001f823481bc2002707790009c13e40027063f0009c1dec002705710009c1954002709070009c23c4002707d30009c1a34002706870009c19fc002706770009c19bc002706670009c197c002706590009c193c002706490009c1914002706410009c18f4002708d90009c1e24002700270009c1a84002706a30009c1a7c0027069d0009c11e4002707870009c007c002700130036c1a5400db08110036c1a5c00db090f03ee4005e0016001782678005e06ea001780588005e0ef20017827c8005e0c7e001783bd8005e0ae20017832a8005e120e001784788005e0fa6001783468005e0d0e0017833f8005e0cee001783378005e0cce0017832f8005e0cb2001783278005e0c92001783228005e0c820017831e8005e099a0017823c8005e0eee0017800b801b60b46006d805a801b60286006d8059801b60176006d8064801b601a2006d8067801b600fe006d8244801b605ee006d8176801b609be006d82aa801b6003a006d8408801b6033e006d8036802be0046000e803fc002c00ff04cf003fc0dd400ff0017003fc168c00ff00b3003fc02c400ff04cd003fc050c00ff00b5003fc02ec00ff00c9003fc033c00ff01d3003fc034400ff07b3003fc1f2c00ff07cf003fc1e1c00ff078b003fc0c0c00ff007f0057c137c015f08e70057c0d14015f03a50057c20bc1051007f8241801fe00e2007f81ef801fe0c1e007f83bc801fe09f2007f831f801fe0ef6007f82b8801fe0caa007f8483801fe11e2007f83e9801fe0d1a007f8343801fe0cfe007f833b801fe0cde007f8333801fe0cbe007f832c801fe0c9e007f8324801fe0c8a007f8320801fe0c7a007f83ca801fe0016007f8267801fe099a007f823c801fe0eee007f804b801fe003a007f8408801fe033e007f8007801fe0046007f82aa801fe05a2007f803e801fe0be6007f813a8073a002f0071000bc0f7c002f060f000bc002c002f04cf000bc0dd4002f0779000bc13e4002f063f000bc1dec002f0571000bc1954002f0907000bc23c4002f07d3000bc1a34002f0687000bc19fc002f0677000bc19bc002f0667000bc197c002f0659000bc193c002f0649000bc1914002f0641000bc18f4002f0795000bc1334002f0003000bc11e4002f0491000bc2534002f0623000bc005c00ff0303003fc23ec00ff0483003fc025c00ff00ff003fc072c00ff0021003fc0b4400ff05f3003fc09d400ff007d003fc204c00ff0205003fc083c00ff001d003fc201c00ff01cf003fc1c041021007d83e7801f60f9a007d8256801f603d2007d8378801f608da007d81c48119a0043000b0010c1334004300970010c0c0c004304830010c1244004307790010c13e40043063f0010c1dec004305710010c1954004309070010c23c4004307d30010c1a34004306870010c19fc004306770010c19bc004306670010c197c004306590010c193c004306490010c1914004306410010c18f4004304cf0010c000c004304790010c1554004303d50010c07ac0043084b0010c204c004305bd0010c081c004309510010c05640109001783078005e0ef20017827c8005e0c7e001783bd8005e0ae20017832a8005e120e001784788005e0fa6001783468005e0d0e0017833f8005e0cee001783378005e0cce0017832f8005e0cb2001783278005e0c92001783228005e0c820017831e8005e0016001782678005e099a001780018005e08f2001782448005e05ee001781768005e09be001782aa8005e01fe001780e58005e03d6001780ff8005e040a0017800e8005e100e0017801182042002300ab0008c01a4002300b10008c131c002307d10008c1f2c002307950008c1f3c0023000b0008c133c002304cd0008c000c002307790008c1e24002307870008c1ddc002305350008c0514002300210008c12240023039b0008c0e4c002303a70008c01ac002300170008c1174002304910008c2534002303e10008c188c002302ff0008c0bcc002302fd0008c137c002305550008c0b5c002305150008c004400fb00ff003ec048c00fb0077003ec05dc00fb0171003ec054c00fb036302f94008600d20021805880086001600218266800860a6a002180a2800860156002183c5800860c320021835d8008611ea0021801e800860d6e002183608008610ce002183d980086006200218366800860eaa00218361800860d960021836a800860dbe00218372800860dd600218377800860fde002183bc8008609f20021831f800860ef6002182b8800860caa002184838008611e2002183e9800860d1a00218343800860cfe0021833b800860cde00218333800860cbe0021832c800860c9e00218324800860c8a00218320800860c7a00218489800861232002183ca8008609a2002182678008608f2002183bb80086015e0021803580086002e0021824880086129a0021847d800860c46002180498008601fe002180088008600ee0021803f8008603a20021803e80086003a0021840880086033e0021842980086001e0021823d800860046002184a8800860aaa002182de80086070a00218425800860be60021816a8008604ea0021817380086095a01ce800ec11f4003b06f9000ec1bdc007d) (ReplayFast.packedGroup 3 0x1383668004e0f160013830c8004e0d760013847a8004e007a0013835b8004e0d82001384338004e0eaa001383618004e0d960013836a8004e0dbe001383728004e0dd6001383778004e0fde001380348004e0156001380088004e09a20013800b8004e00da001380058004e099e001381ba8004e0f96001383e78004e08e2001384148004e0822001382d18004e0026007d826f801f6068a08e68010c1ecc004300310010c1b340043078b0010c1864004306bb0010c23d40043003d0010c1adc004306c10010c219c004307550010c1b0c004306cb0010c1b54004306df0010c1b94004306eb0010c1bbc004307ef0010c01a4004300ab0010c0044004304d10010c005c0043006d0010c002c0043))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x118372800460dd600118377800460fde00118034800460156001180088004e06ea0013800b8004e00da00138009800860c460021803e800860042007f824a801fe01fe08e6803ec131c00fb07cb003ec1f3c00fb000b003ec133c00fb04cd003ec1e0c00fb077f003ec12dc00fb021d003ec117c00fb05a3003ec0e94063d001383d98004e0062) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x11801e800460d6e00118360800460f66001184338004609a20011800580046099e0011826680046006200118366800460eaa00118361800460d960011836a800460dbe) (ReplayFast.packedGroup 0 0x1183c5800460c320011835d8004611ea))))))
def a13 : List (Nat × Nat) := [(8,0x1c7079833c10a05b), (14,0x44008e0300100044018007), (15,0x9f82000f305f01c40de06b), (62,0x3f41e60bc04281c40da06b)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f10018c1f4c0063068d0018c1a1c0063067f0018c19dc0063066f0018c199c0063065f0018c19640063064f0018c1924006306450018c19040063063d0018c134c006304d10018c0634006308110018c002c006304cf0018c00c4006f04750036400c609a20031841a800c611ea003183ca800c6002200318356800c6125200318355800c60d4a0031839e800c60e8a0031823c800c60ef20031827c800c60c7e003183bd800c60ae20031832a800c6120e00318478800c60fa600318346800c60d0e0031833f800c60cee00318337800c60cce0031832f800c60cb200318327800c60c9200318322800c60c820031831e800c609a6003180c6800c61022003183c3800c60f1200318013800c60d4200318351800c60d3a0031846c800c60d3e003183ef800c6121e0031834b800c60d2a00318009800c60466003183d9800c60f160031830c800c60d760031801e800c60d6e00318360800c610ce003183fd800c60d8600318365800c60fca00318366800c6043e0031836a800c60dbe00318372800c60dd600318377800c60fde00318018800de00d20037804d800de09860037839f800de0f96003783e6800de001600378267800de00fe00378222800de006e0059826f80166068a0059800580166099e005983c2801660f120059847380166119e0059817d80f4a006f0043001bc002c006f04cf001bc1334006f0003001bc0054006f0037002cc0f3c00b3060f002cc077c00b301c7002cc025c00b30815002cc0a2c04f10037823e800de001600378266800de116200378021800de099e00378001800de0a2a0037804a800de000e0037802c800de00be0037813e800de006e00ab8392809e20137000b004dc1334013708b1004dc010c013704cf004dc000c0137039f004dc0e840137035b004dc239c01370515004dc11f401370015004dc025401370007004dc01640137005f004dc09f401370037004dc1c9404f1007f8005801fe099a007f8458801fe091a007f8261801fe0f96007f83e6801fe099e007f8001801fe0c46007f80dd801fe0892007f8223801fe059e007f81cf801fe0742007f81c7801fe0a2a007f8473801fe003e007f804a801fe000e007f80e4801fe00b2007f81238090200d300310034c130c00d309070034c23c400d307d30034c1a3400d306870034c19fc00d306770034c19bc00d306670034c245c00d307cb0034c1f3400d3000b0034c133c00d3058b0034c062400d303590034c188c00d3006d0034c111c00d304b30034c01a400ff0231003fc08bc00ff001f003fc16f400ff03870378401b60c46006d80cd801b60016006d8267801b6099a006d823b801b6074a006d81d3801b608de006d8307801b611ce006d831a801b603be006d800a801b6045e009a8034c188c00d3021f0034c010c00d3019b0034c241c00d308f10034c1f4c00d3068d0034c1a1c00d3067f0034c19dc00d309130034c246400d307b30034c002c00d304cf0034c133400d300030034c090c00d3024b0034c094400d300470034c084c00d3085302d1400c60f9e003183e6800c6001600318267800c604ca00318135800c60de2003182f9800c606fa00318237800c608ce003181e0811a2002f021f000bc010c002f0907000bc23c4002f07d3000bc1a34002f0687000bc19fc002f0677000bc19bc002f090d000bc1f3c002f07cd000bc002c002f04cf000bc1334002f0003000bc18b4002f07f1000bc0084002f0261000bc0994002f026b000bc011c002f06f1000bc17cc002f037d000bc23ac002f08df000bc0f0408d10013823c8004e0ef20013827c8004e0c7e001383bd8004e0ae20013832a8004e120e001384788004e0fa6001383468004e0d0e0013833f8004e0cee001383378004e0cce0013832f8004e0cb2001383278004e0c92001383228004e0c820013831e8004e09a6001382688004e106a0013847a8004e0f2a001380088004e0d5a001384948004e0d56001383528004e031a001384088004e0f66001383c58004e0c320013835d8004e007a0013835b8004e0d82001384338004e0ff6001383618004e0d96001383f28004e0d9a001383c38004e0f12001380138004e0d42001383518004e0d3a0013846c8004e0d3e001383ef8004e121e0013834b8004e0d2a001380cd8004e0e8a0013839e8004e0e860013848b8004e12260013848c8004e0016001382678004e099a0013824a8004e016a001382d18004e10a60013802d8004e0026001784a68005e04660017800b800c611ce0031823e800c601f600318079800c60b160031812a800c60b7a00318316800c6118a00318188800c60be600318135800c600620069810f800820063000b0018c133c006305d10018c0d5411510021800580086099e00218266800860006002183f880086052207f6800bc02d4002f05a3000bc002c002f04cf000bc1334002f0167000bc0584002f015d000bc1254002f0907000bc23c4002f07d3000bc1a34002f0687000bc19fc002f0677000bc19bc002f0667000bc245c002f0003000bc1e0c002f077d000bc0e6c002f03a1000bc029c002f00170010c03ec004300f30010c162c004302550010c0c34004305bd0010c18b4004303010010c212c004307f10010c178c004305f30010c098c0043010100894005e0016001782668005e099e001781cd8005e014e001783bf8005e0efa001783bb8005e09be001784678005e05e20017817d8005e078e0017817b8005e0c1e001782aa8005e0a2a0017815f8005e0a6a001780ef8005e00c2001780208005e08f608548009c02d4002705a30009c1254002704d10009c20d4002708f50009c1e54002700110009c1ab4002709290009c1aac002706a50009c1cf4002707cb0009c1f34002708670009c002c002704cf0009c1334002707850009c1e0c0027077d0009c1e240027078b0009c188c002700ff0009c03f4002704df0009c23ec0027058b0009c0bfc002702fb0009c0e84002703a70009c0c2c002703d30009c12cc002704090009c130c0889) (ReplayFast.packedGroup 3 0x667000bc197c002f0659000bc193c002f0649000bc1914002f0641000bc18f4002f04d3000bc1344002f018d000bc2044002f073d000bc1d0c002f0233000bc00c4002d00378005800de099e00378266800de1152003781cb8029a006302330018c1ecc0063078b0018c1864006306bb0018c23d40063003d0018c1adc006306c10018c219c006307950018c0044006306ad0018c24a4006306ab0018c1fec006306c30018c1b2c006307e50018c1b34006307870018c1e24006300270018c1a84006309070018c1a8c0063069d0018c23640063069f0018c20d4006306a50018c1f7c0063090f0018c1a5c006306950018c11e4006307790018c13e40063063f0018c1dec006305710018c19540063))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7b3000bc1f94002f06cd000bc1e1c002f0789000bc009c002f06a1000bc241c002f06a3000bc1a74002f08d9000bc1a7c002f0835000bc1a94002f07df000bc243c002f0697000bc1a54002f0479000bc1de4002f04f9000bc18fc002f077b000bc15c4002f0655000bc23c4002f07d3000bc1a34002f0687000bc19fc002f0677000bc19bc002f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x6c1000bc219c002f0795000bc0044002f06ad000bc24a4002f06ab000bc1fec002f06c3000bc1b2c002f06d5000bc1b7c002f06e5000bc1bac002f06ef000bc1fbc002f) (ReplayFast.packedGroup 0 0xbc00dc002f078b000bc1864002f06bb000bc23d4002f003d000bc1adc002f))))))
def a14 : List (Nat × Nat) := [(9,0x1c7079833c10a031), (11,0x1c707e03cc19e085), (16,0x1f80f804281f40f407903b01b00b0035), (27,0x3cc10a034)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5b81de8016e07ce005b82e48016e0afa005b84338016e0416030c8024c1364009307d70024c002c009304cf0024c1334009303910024c0e3c009307830024c1df4009305db0024c15fc009308670024c082c0619004780058011e099e004781bd8011e0702004782668011e071e004781c68011e0f06004783c08011e11620047808e8011e0242004781de8011e069605c48018c002c006304cd0018c16b40063011d0018400ee0016003b8267800ee099a003b8017800ee005a003b800f800ee0a86003b81c0800ee0b5a003b808e800c6001600318267800c6099a003181c8800c6071e003183c1800c60efa003182bd800c6061600318186800c60f72020a800fc002c003f04cf000fc1334003f038f000fc0e34003f0385000fc0de4003f037f000fc0ef4003f03e7000cc002c003304cd000cc15140033011b02a34005e0976001780058005e099e001782668005e00060017845e8005e046a0017814f80a5a002b04c7000ac002c002b04cf000ac1334002b085d000ac1994002b0399000ac103c08b5001383828004e0dfe001380d08004e034a003a8008c1b64002306210008c1b84002307e903714003e10ce000f841a8003e09a2000f82698003e0016000f82678003e099a000f80018003e0f12000f80138003e0d42000f847a8003e11b2000f823c8003e0ef6000f83bc8003e0f0e000f83c58003e0f9a000f83ca8003e0f96000f83d98003e120e000f827c8003e0c32000f82b88003e007a000f84788003e0d46000f831f8003e0d76000f832a8003e0d6e000f83e98003e0d3a000f834f8003e0d82000f83468003e0d0e000f833f8003e0cee000f83378003e0cce000f832f8003e122e000f832c8003e0c9e000f83248003e0c8a000f83208003e0c7a000f80088003e0d5a000f84948003e0d56000f83528003e0ff6000f80c68003e0e7a000f839f8003e0fbe000f83618003e1022000f84878003e0d96000f834b8003e0fca000f836a8003e0d2a000f83668003e0dbe000f83728003e0dd6000f83778003e0fde000f80098003e006e000f800b8003e002a000f8007800660936001984588006602d20019802b80066024a00198091800660b7a00198316800660a2a001980c480066088a00198223800660c46001981e78006609660019810d80066046200198307800660486001980e280066049e0814800ac002c002b04cf000ac1334002b0003000ac11c4002b0473000ac0e74002b03a5000ac11b4002b0623000ac183c002b007d000ac0124002b0635000ac0714002b022f000ac2054002b024f01204003e098e000f83c38003e0f12000f80138003e0d42000f84838003e0d46000f834e8003e121e000f834b8003e0d2a000f83d98003e0f96000f83e78003e0016000f82678003e099a000f83c58003e001e001583118005604360015800c80056003e0015841780056002a0031822f800c60732003181cd8239a003f0787000fc1e24003f0027000fc1a84003f0907000fc1a8c003f069d000fc243c003f0697000fc1a54003f000f000fc0064003f04c7000fc066c003f07cb000fc1e54003f07cf000fc002c003f04cf000fc016c003f0373000fc1174003f04ab000fc00c4003f001f0023c137c008f08e70023c0bfc008f02f701f04007e0c46001f810d8007e006e001f84838007e11e2001f83e98007e0d1a001f83438007e0cfe001f833b8007e0cde001f83338007e0cbe001f847a8007e007a001f84958007e0016001f82678007e099a001f80018007e0f0e001f80e48007e003e004780d08011e0942004781c98011e0352004781068011e02e2004784a18011e028a08f88018c188c0063021b0018c002c006304cf0018c1334006303a30018c0e440063001f047d400660f0e001983c480066004e0019835080066120e00198351800660d3a00198487800660d2e0019834a800660c460019810d80066098e001980cd800660f66001983e5800660f9e0019800580066099e00198266800660f1600198244800660092001981c8800660732001984148006608ba001984178006609560019802d80066003e08fa8007c00dc001f019b0007c1de4001f04f90007c18fc001f077b0007c15c4001f06550007c241c001f08f10007c1f4c001f068d0007c1a1c001f067f0007c19dc001f066f0007c199c001f065f0007c1964001f064f0007c1924001f06450007c1904001f063d0007c002c001f04cf0007c1334001f04790007c1e04001f077f0007c1ddc001f00590007c168c001f01430007c0304001f02230007c0064001f00470007c033c001f00310007c0e8c001f03990007c0ce4001f03450007c16f4001f04df0007c2544001f00150007c003c00bf0093002fc120c00bf02e1029a400c6006e00318005800c6099a0031802c800c60b46003180a1800c6044600318023800c6041200318267800c6000600318024800c6002a0031826f800c611ce00318467800c605ee00318307800c60a6a003180f080802002b00150018c11f4006300370018c002c006304cd0018c168c006301430018c131c006307cb0018c1e54006307cf0018c133c006300030018c1de4006307770018c011c0063017b0018c0344006302090018c05c4006304a10018c00c400bf04ab002fc1c9400bf0071002fc117400bf003b002fc205400bf036d002fc0e6c00bf047b002fc1bf400bf0023002fc183c00bf02d5002fc155400bf03e90173400c6006e00318005800c6099a003182d1800c6028600318023800c6034e0031800a800c60336003183c3800c60062005f80d08017e0a6a005f80e38017e00e2005f81ef8183a00b3000b002cc133c00b3049104a6400c6006e00318005800c6099a003180a2800c6090a003183e8800c60f9e00318267800c60006003182d1800c6018200318023800c6017e003180bd800c6090600318033800c602e2003182f9800c60942003181b680d8a003f000b000fc133c003f04cd000fc000c003f0787000fc188c003f001f0018c0724006302410018c09340341) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4cd0034c13bc00d3011b02764017e0016005f82668017e1136005f83ea8017e0d1e005f83448017e0d02005f833b8017e0cf6005f83418017e0cea005f808d819f2001f000f04514016e0016005b82678016e00b6005f81c28017e0aaa001e802dc226c00b707d5002dc1a3c00b70689002dc1a0400b70679002dc19c400b70669002dc198400b70479002dc1dec00b70779002dc012400b7064d002dc14f400b704e5002dc150c00b70655002dc18fc00b70951002dc196c00b7063d002dc194c00b70641002dc19240c890049826c801260fae0049800580126099e00498266801260722004981c780126071a004983c1801260efa004981c08012606f600498023801260092005b808d8016e1152) (ReplayFast.packedGroup 2 0x1b60016006d8267801b6099a006d81c7801b6071a006d83bd801b60ef2006d81bc801b606fe006d81de801b607ce006d802f801b60cde006d8333801b60cbe006d8034801b60c7e006d8320801b60c8a006d8324801b60c9e006d832c801b60caa006d82b1801b6023605648034c002c00d3))))
def a15 : List (Nat × Nat) := [(7,0x71c1e6085), (8,0x74107903c010a070), (9,0x6602400d805c028013406002b010004401800b), (10,0x11604001fa0fa075837010a02c), (11,0x1fc08503f81e80e206c02f013c07c011), (12,0x16c0b404f021407201e), (15,0x1e40bf057821407201e), (24,0x17e0b6057021407202e), (29,0x3c817e08502780e402200f), (35,0xbf04f8214072029), (36,0x17e0ae04f821409c039), (44,0x7e83c415a085), (45,0x2fc10a04e01c807802200f), (47,0x60d05b02d010a039), (52,0xb605a0214072013), (54,0xad20f205f82bc10a039)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x338013800ce0d420033823c800ce12a20033831e800ce005e00338351800ce0d3e0033834c800ce106a003383cb800ce0cce0033832f800ce0cae00338328800ce092200338019801060076004181c980106094200418001801060de600418387801060c7e00418320801060c8a0041832580106108200418049801060036004180b88010602f600cc8017c00b4005f07d30017c1a34005f06870017c19fc005f06770017c19bc005f06670017c197c005f04d90017c1f5c005f000f0017c1dec005f078b0017c2414005f06410017c1914005f06490017c193c005f06590017c1954005f07530017c15a4005f092d035d400b609b2002d83eb800b6001e002d83c2800b60f0e002d83c5800b611e2002d841d800b6124e002d849d800b60d76002d838a800b60e2e002d8348800b60d2a002d849281a4a0047089b0011c1f540047068f0011c1a24004706810011c19e4004704790011c1dec004707790011c00bc004700290011c19b4004705610011c13ac0047063d0011c19cc004706550011c18fc004706670011c19040047065f0011c1914004706590011c193c0c91000780058001e099e0007844d8001e0faa000783478001e0d12000783408001e0cf2000783388001e0cd2000783308001e08f2000783bd8001e0ef2000781c28001e000e002380148008e005a0023831e8008e0c9a0023829e8008e09ca0023832a8008e0c7e0023832d8008e0c82002383298008e0c9206448003c002c000f04cf0003c0e14000f005b0003c1e2c000f04d90003c1f5c000f00070011c152c004708ef0011c153c0047065f0011c1aec004706670011c24b40047066f0011c23c4004706770011c1f4c0047067f0011c1a340d0d000783c58001e0ef6000780058001e099e000781c28001e00b60007826c8001e0fae0007804d8001e0f6a000782688001e0df2000782698001e099a000781c68001e071e000781bf8001e06f2000781de8001e07ce000781c98001e07aa000782498001e00760007823d8001e0722000782508001e1136000783ea8001e0d1e000783448001e0d020007833c8001e0ce2000783348001e0cc20007823c8001e0122000780118001e10220007831e8001e00fe000782468001e012e00078003801061056004180558010606620041832880106091e00418189801060cb60041832a801060a3a004180578157a000f000b0003c1334000f00fb0003c0244000f04d90003c1f5c000f04d30003c133c000f03930003c0e3c000f04a10003c000c000f07850003c1e04000f077d0003c1dd4000f078f0003c176c000f05e90003c1724000f052b0003c1e94000f079b0003c0504000f02cd0003c05c4000f050d0003c05d4000f00410003c001c00bb0045002e402ae001600ab8267802ae06fe00ab8269802ae091a00ab804b802ae099a00ab807d802ae08f200ab8268802ae0df200ab8011802ae102200ab831e802ae012200ab83c5802ae0ef600ab81c2802ae00b600ab804d802ae0f6a00ab81c6802ae071e00ab81bc802ae077a00ab81f3802ae072600ab81ea802ae092600ab801d802ae08f600ab81c8802ae094200ab8001802ae0ef200ab83c4802ae106a00ab8415802ae0f2e00ab8198802ae091e00ab8189802ae015600b18057802c60b2a00b182cb802c60b2600b180a0802c600c600b18080802c602e200b180c0804c2015f000b0057c1334015f00fb0057c133c015f00030057c029c015f001b0057c0524015f00cd0057c05ec02e100ab8005802ae099a00ab8267802ae072600ab81c6802ae0ef200ab8420802ae09c600ab8325802ae0c7e00ab832281902014f078b0053c1d7c014f00990053c1aec014f06750053c24b4014f09110053c23c4014f067f0053c1f4c014f068d03434026e10ce08d6804bc1ef4118d007f8005801fe099a007f8048801fe099e007f81c6801fe071e007f81bf801fe06f2007f81de801fe07ce007f81c2801fe0726007f81ea801fe0722007f8250801fe0006007f83c1801fe0efa007f83bd801fe0ef2007f804b801fe0caa007f803f8026e0c8a009b83208026e0c7e009b83848026e0e1a009b82788026e09de009b82718026e09ce009b80a08026e061a009b82458026e064e009b808a8026e062a009b80bf8026e09d2009b807b805c2012f000b004bc1334012f0091004bc133c012f0385004bc0e34012f0393004bc0de4012f03d5004bc0e44012f038f004bc1284012f0003004bc1e0c012f077d004bc1c44012f0713004bc158c012f051d004bc159c012f055d004bc0514012f0063004bc0c34012f0131004bc0c9c012f0181004bc0c54012f0171004bc03dc0abd007f8324801fe0c9e007f826c801fe0fae007f8268801fe0016007f8266801fe099e007f81c6801fe071e007f81de801fe07ce007f81c8801fe0942007f8001801fe1136007f83ea801fe0d1e007f8344801fe0d02007f833c801fe0ce2007f8334801fe0cc2007f83c1801fe0efe007f83be801fe0ef6007f83c5801fe0cb6007f832c801fe0ca2007f832f801fe0cc6007f8325801fe0cce007f8335801fe0cba007f8323801fe0cde007f8185801fe061a007f833b801fe0cf6007f83dc801fe0916007f833f801fe0d06007f833a801fe0f6a007f8343801fe0d16007f833e801fe028a007f8406801fe0d1a007f8342801fe01ee007f83e9801fe0202007f80b8801fe11e2007f841d801fe02fe007f8491801fe124e007f840b801fe0d32007f83a1801fe106a06a4802dc155400b7000f002dc00b400b704d903eb400ee0016003b8266800ee00b6003b8017800ee0076007f8458801fe00ae05bc802dc009c00b70479002dc1dec00b70779002dc1e2400b7078b002dc136400b707d7002dc134400b706f9002dc016c00ff0023003fc00ac00ff0811003fc18f400ff000f003fc01b400ff05b1003fc16dc00ff05bb003fc158400ff04eb003fc20d400ff0867003fc1f8c00ff0797003fc1ed400ff0211003fc073400ff04a9003fc12d400ff0759003fc203c0e65) (ReplayFast.packedGroup 3 0x66f0019c24340067080d0019c1244006706670019c197c006709190019c00ec006703930019c0e3c006704a10019c1df4006703810019c0dec006703bd0019c082c006706850019c0f9c006708d10019c00cc008306550020c19640083064f0020c19240083091d0020c1914008308410020c1904008300930020c18fc008300af0020c0c3409cd00338005800ce099e00338266800ce0722003381c6800ce0f16003383bd800ce000e00338011800ce09b2003383eb800ce001e0033804d800ce0f6a003383bf800ce0f0600338016800ce0fa600338346800ce0d0e0033833f800ce0cee00338337800ce121a00338406800ce027e00338489800ce0cda00338468800ce0f12003383bc800ce11b2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7790019c2364006700270019c1a84006704790019c00b4006707d30019c1a34006706870019c19fc006706770019c244c0067066d0019c25440067063d0019c00bc006706a30019c1a7c006706990019c20d4006707970019c002c006704cf0019c1334006703910019c0e340067078b0019c1dec0067009b0019c1ed40067077f0019c1e0c0067) (ReplayFast.packedGroup 0 0x6700070019c008c006704d90019c1f5c0067000f0019c1e240067))))
def a16 : List (Nat × Nat) := [(3,0xbf057821402200f), (17,0xae042813c02200f), (22,0x19cc10a04e), (23,0x36395a410a04e), (25,0xbf04f821402200f), (45,0xf304f021402200f), (75,0xc705b02a014e085), (77,0xe383c81ce085), (83,0xe383c819e0b404280b4052025), (87,0x38e0f206782d015808501f00e005a02a014808003a011)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd839280036001a00ab834a802ae0d2200ab8492802ae121e00ab8349802ae0d2e00ab83e9802ae0d3a00ab8346802ae123200ab8342802ae11a200ab806d802ae01c200ab8066802ae019200ab83b5802ae0ece00ab83af824ca0147000b0051c1334014704cf0051c0e34014703930051c234c014708ef0051c0e3c014704a10051c000c0147089b0051c1f540147068f0051c1a24014706810051c19e4014706710051c1e040147077d0051c1dec014707790051c24340147066b0051c19bc014709170051c19dc0147067f0051c1a1c0147068b0051c1a34014706850051c1f4c014700630051c0504014708f10051c00b4014709070051c00ec014700850051c2014014700eb0051c220c014706550051c19640147064f0051c1924014709210051c014c014703e70051c125c014703470051c0d340147034f0051c0174014701270051c0b2c0c850053844d8014e0faa005383478014e0d12005383408014e0cf6005380058014e099a005382678014e0726005381c78014e0f02005383be8014e00be0053833a8014e0242005380918014e00ba005383218014e06a202ca801dc07c4007701f7049e400ae0016002b8266800ae01e6002b8003800ae099e002b81c9800ae071e002b81c6800ae0942002b8001800ae1136002b83ea800ae0d1e002b8344800ae0d02002b833c800ae0ce2002b83c0800ae0efa002b81c0800ae0712002b81bd800ae0056003b801d8014e02fa0053808c8014e0276005380208014e008e005380248014e0146005384868014e0cd6005383378014e122e0053833b8014e0cf60053802e8014e0cfe005383418014e0cea005383438014e0d160053833e8014e0d1a005383428014e013e005383e98014e027a005380808014e11e2005380b88014e102e0053808a8014e01260053804a8014e00a600ab823f802ae126a00ab849e802ae059600ab8181802ae0a3200ab8241802ae04e6012c8051c011c014700410051c001c0147000b0051c1334014700f30051c133c014703810051c0e240147037b0051c00ac0147003b0051c04ec0147017d0051c0e4c014703910051c0e3c0147038d0051c1284014700030051c1e040147077d0051c01fc014700670051c05c4014700930051c0254014709350051c0c0c014704830051c0b8c014702cb0051c1424014705070051c142c014701010051c23440261007f846a801fe0cca007f824780c5200cf000b0033c133400cf013f0033c050c0b8d005d800580176099e005d8266801760722005d81c7801760f06005d83be80176061a065c8024c002c009304cf0024c1334009303910024c0e3c009307830024c1df40093077b0024c1dd40093048b0024c082c009303070024c0c240093048d01854011e0082004780058011e099e004781c08011e099a004781c88011e071e004783c18011e0efa004780238012600be00498337801260cce0049848b801260cba0049818580126061a004983dc8082a0083000b0020c133c0083037b0020c0e04008304cd0020c0e3c0083038d0020c1dec008307790020c1264008303e70020c22a40083049701a3400ee0016003b8267800ee099a003b81c8800ee071a003b8250800ee08f2003b83bd800ee1106003b8019800ee0caa003b8247800ee0cb2003b818a800ee0c9e003b8324800ee0c8a003b801d80106016e004182d4801060b3e004182ca8010609d2004182d080106047a0800801dc11e400770779001dc13c4007705f9001dc165c007705d9001dc18fc0077023d001dc02e400770641001dc03640077063d001dc028c102100338005800ce099e00338266800ce0722003381c7800ce0942003383c1800ce0efa0033806d800ce01c20033811e800ce0916003382f3800ce013e003381868163a0057000b0015c133c0057037b0015c0e04005704cd0015c03cc005703910015c0e3c0057038d0015c1284005700030015c11e4005707830015c1dfc0057077b0015c1e2c005704d90015c01240057002d0015c1f5c005707d30015c13440057000f0015c026c0057068d0015c0ef4005707b50015c082c005706870015c2464005703e70015c19fc005709150015c1a14005706770015c24440057067d0015c19bc005706750015c2434005701010015c04f40057080d0015c23440057002b0019c18f4006709010019c1954006706590019c193c0067091d0019c00cc00770093001dc006c00770171001dc05cc00770181001dc007400770131001dc019c102100338016800ce0fa600338346800ce123200338342800ce09b2003383eb800ce001e00338269800ce001600338266800ce099e003381c9800ce071e003381c6800ce094200338001800ce0f02003383be800ce0ef2003383c4800ce10820033849a800ce0f2e00338181800ce106a003383d2800ce0f3600338241800ce059a00338098800ce0a1a003380c0800ce012a01708015c002c005704cf0015c1334005703910015c0e340057078b0015c1dec005704d90015c1f5c0057000f0015c026c005707b50015c1dfc005707830015c00b4005707d30015c1a34005706870015c19fc005706770015c19bc0057090d0015c2034005700f30015c195c005706510015c001c005703930015c1284005700030015c1e24005700270015c1a84005708d90015c1de40057002f0015c1a8c0057069f0015c1a64005708350015c1e5c0057002b0019c193c006706590019c1954006706f30019c220c0067063f0019c05f4006706410019c05c4006706450019c024c0067064b0420400ae001e002b83c4800ae0ef2002b841a800ae0f2e002b8248800ae0016002b8266800ae099e002b81c9800ae0722002b81c7800ae071a002b8250800ae0f06002b83be800ae0c92002b848e800ae0c8a002b8420800ae0c82002b8049800ae0c7e002b8057800ae061a04e68003c001c005700230015c00b4005707d30015c1a34005706870015c19fc005706770015c19bc005709130015c199c0057066d0015c197c005700330015c00ac11dd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xab8468802ae0cde00ab8333802ae122e00ab8055802c601ca00b18074802c6027600b18472802c600ee00b18095802c6094600b18255802c603fa00b18471802c6114e00b181fa800220157000b0055c1334015704cf0055c0e4c0157038f0055c1284015707810055c1df40157077b0055c220c015700e10055c19540157048b0055c19640157005d0055c193c015701270055c1924015702cb0055c24840c85000d800580036099a000d826780036071a000d81c88003600fe000d800d800360292000d82488003601e6000d80038003608fa000d825080036004e000d823c800360f0a000d83c4800360f0e000d804480036011a000d806a8003601d6000d847280036007e000d803b800361106) (ReplayFast.packedGroup 2 0x2ae005600ab8005802ae099a00ab8477802ae012200ab8250802ae000e00ab8267802ae071a00ab81c9802ae07aa00ab8469802ae01e600ab8051802ae001a00ab8042802ae095a00ab8043802ae08fe00ab81c8802ae00fe00ab800d802ae029200ab81ca802ae0d0e00ab848c802ae0cfe00ab8342802ae0cee))))
def a17 : List (Nat × Nat) := [(3,0x5f821402200f), (6,0x116047c17e0ba057027010a02f0100074034011), (21,0x174017e0ae04f821405e011), (25,0x4b81fc0bf05b02b810a04f01800bc05400e), (29,0x363817c09e01f), (32,0x5f82d413e085), (35,0xbf057027c10a039), (36,0xbf05b02b814e085), (41,0x183445021805f82d010a039), (46,0x22805f829810a028), (51,0xba05a021407a02d), (63,0x8b01780ba05802b810a02c), (81,0x174045a0bf05d02b813c08501800bc04000e), (85,0xc905d005f82e815c08501c80bc034011)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3770019c0df4006700490019c01cc00670033003dc243400f7066b003dc19bc00f70917003dc19dc00f7005d003dc19fc00f70683003dc1a1c00f7067d003dc1a3400f7009f003dc1f4c00f708f1003dc00b400f706a9003dc23fc00f7003b003dc1abc00f706b7003dc237400f7023d003dc036400f700eb003dc0a6c00f70085003dc0a5c00f70879003dc1d34127900738005801ce099a00738267801ce0726007381c8801ce071e007383c1801ce0f02007383be801ce0ef2007383ba801ce007e00738186801ce0afe0073808f801ce0a0600738165801ce058e0073823f801ce0f3e02c4801fc002c007f04cd001fc133c007f0393001fc0e3c007f0781001fc1df4007f0779001fc1dd4007f011d001fc049c007f0509001fc0b2c007f02c7001fc11fc007f079f0162400ce001600338267800ce001a003381be800ce099a00338015800ce11de00338048800ce01e600338003800ce08fa003381c9800ce0722003381c6800ce094200338001800ce08f2003383c1800ce0efe003383bc800ce00f600338241800ce0e1600338181800ce0c7e0033849a800ce00c200338019800fe09b2003f8012800fe0fae003f8268800fe00ee003f8406800fe0292003f800d800fe007e007380b8801ce03f2007380b9801ce02fa00738440801ce003a00738441801ce10fe0073838e801ce032207e28019c01ec0067002b0019c23bc0067000b0019c1334006704cf0019c0e4c0067038d0019c120c006703030019c24d4006700610019c1de40067070b0019c18fc0067000d0019c0df4006703770019c0244006700f30019c001c006703910019c0e3c006704a10019c000c006700a30019c00fc006706650019c0c540067048f0019c0d74006700330039c0f9c00e7017d0039c039400e701710039c01cc015701450055c0534015708070055c1754015701c30055c25340b99003f8005800fe099a003f8477800fe0122003f8079800fe08fa003f8267800fe0006003f823c800fe0ef6003f80a4800fe0036003f80b8800fe02f2003f80b9800fe02fa003f8041800fe007e00ab8441802ae0dea00ab832a802ae102200ab832c802ae0c7a00ab8327802ae0c8200ab83248191200f7000b003dc133c00f7000d003dc0df400f70377003dc133400f7002b003dc23bc00f70091003dc03cc00f70007003dc0e4c00f70391003dc0e3c00f7038d003dc128400f70003003dc1dec00f7007b0055c0214015708050055c0224015700eb0055c081c015708830055c1954015706590055c193c0157091d0055c02ac016f07d7005bc1364016f0033005bc123c016f0315005bc1994016f0149005bc052c016f0143005bc0314016f0935005bc201c016f0303005bc0704016f035f005bc0f9c016f05d5005bc23e40b9500ab8005802ae099a00ab8267802ae072600ab81c8802ae071e00ab81c6802ae000600ab83c1802ae0f0200ab83bf802ae0ef200ab83c4802ae001e00ab803b802ae101a00ab80a4802ae029600ab80a1802ae126a00ab8420802ae046600ab816d802ae060600ab83cb802ae11f200ab8255802ae06be00ab841a802ae07ce00ab82e4802ae0b9600ab80e08204a00f7000b003dc133c00f7000d003dc0df400f70377003dc00ac00f708ef003dc133400f70393003dc0e3400f70789003dc009c00f706a1003dc236400f70779003dc01ec015709350055c20fc015700a30055c1364015700250055c1f5c015701f90055c07cc0157000f0055c24f4015707970055c1a8c015708350055c1a7c0d3100a3847a8028e03e200a380fd8028e03ee00a3846d8028e0c6600a3846e81ada00f7000b003dc133400f70091003dc03cc00f70007003dc133c00f70391003dc0e3400f704a1003dc000c00f70783003dc1dfc00f7007b0051c021c014700eb0051c05e4014701710051c05240147080d0051c1994014700770051c0c54014707d70051c123c01470033026c401ee0016007b8266801ee0122007b8267801ee0722007b81c6801ee11ea007b83c1801ee0efe007b83a0801ee00aa007b8406801ee00ee007b83eb801ee09b2007b80f8801ee03f6007b846d801ee0c66007b846e81ada00ef077b003bc1e2c00ef000f003bc026c0f690055823f80156090a0055825680156000e0055823e8015600160055826780156099a005581ca801560726005581c780156094200558001801560f02005583be8015602920055800d8015602e2005580b98015602ee0055847280156007e0055803d8015600ee005582518015600aa00a382558028e03fa00a381658028e07ea050e8006c002c001b04cd0006c00ac001b08ef0006c0244001b00f30006c001c001b047d0006c133c001b03950006c0e4c001b03910006c0e3c001b038d0006c1284001b00030006c1e04001b077d0006c0f54001b08d30006c028c001b007f0006c0524001b001b0006c02c4001b000d0055c02ac016f0087005bc0214016f0171005bc11fc016f04ad005bc05cc016f0177005bc2394016f003f005bc01ec016f0077005bc128c016f0055005bc12ac016f01fd005bc0b2c016f03f50287402c611de00b18005802c6099a00b1844d802c60faa00b18347802c608f200b183bd802c60ef200b183c5802c60e1600b18032802c600c600b18030802c60c7e00b182f9802c60d0a00b182f6802c60ace00b182f8802c6123200b18345802c60d7600b1832a802c60dc600b18346802c60cfe00b1832c802c60fd200b183e9802c60cee00b18327802c60dbe00b18478802c6005a00b18489802c60c9200b1836a802c60d5200b1849e802c6007600b18322802c60d5e00b18320802c60d6e00b1831e802c60d8200b18408802c60d8e00b18365802c6009a00b1836b802c6010600b18434802c601d608f68055c001c0157000b0055c1334015700f30055c00ac015708ef0055c0244015700a30055c133c0157038d0055c0e4c015708d30055c0f54015704a10055c0034015700850055c02ac0163068d0058c1f4c016308f10058c00ec0059) (ReplayFast.packedGroup 3 0x2b82db800ae0d76002b8336800ae1226002b833b800ae0cfe002b8343800ae0d1a002b83e9800ae11e2002b8354800ae0d5e002b835b800ae0d82002b8363800ae0dae002b836a800ae0d96002b8494800ae1246002b8016800ae000e002b8005800ae099a002b8267800ae0726002b81c7800ae0942002b8001800ae0f02002b83be800ae06f6002b81bb800ae06fa002b82a1800ae0b5a002b82e1800ae0146002b8048800ae111a002b814c800ae0106002b823f800ae008a002b816581412001b00070006c1284001b000b0006c133c001b04cd0006c000c001b089b0006c1f54001b068f0006c1a24001b06810006c19e4001b06710006c03cc001b002b0006c23bc001b00910006c00340067))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd0019c19b4006706730019c24340067002b0019c01fc006700f70019c16bc0067013f0019c244c006706770019c19fc006706870019c1a34006707d30019c00b4006708f10019c001c006703930019c1284006700030019c150c006708d30019c02440067003b0019c018c1009002b82de800ae0b76002b8371800ae0fd2002b836f800ae0f16) (ReplayFast.packedGroup 1 0x19c002c006704cd0019c133c0067038d0019c0e440067089b0019c1f540067068f0019c1a24006706810019c19e40067))))
def a18 : List (Nat × Nat) := [(6,0xba00bf057021405e011), (21,0x17e0bb057021405c011), (25,0x174017e0ae04f0214070011), (31,0x17e0b604f0214072029), (42,0x2fc10a05f01c00c005a02000e806802e011), (57,0x17e0b6053027810a039), (59,0x71c1d4085), (81,0xfe042817c09e01f), (88,0x5d005d02b813c08501f00c005e02d010007403600e)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3d5000dc0e3c0037037f000dc241c003703bd000dc0f9c00370033000dc2424003707e9000dc1b7c003706d5000dc23fc00370387000dc1aa4003706af000dc1adc003708dd000dc24a400370923000dc00ac003704a1000dc000c0037078b000dc006c003f0525000fc149c003f052f000fc046c003f06bb000fc05c4003f06c1000fc0a74003f06c7000fc1b2c003f06d704464006e0016001b82678006e001a001b81bc8006e070a001b82668006e071a001b81c98006e07aa001b81c78006e06fe001b84838006e077a001b81f38006e0066001b83548006e1252001b84918006e11fe001b81c38006e0d5e001b835b8006e11ba001b83f98006e1212001b83f48006e0dbe001b836a8006e0056001b80038006e0942001b80018006e0f16001b800d8007e02e2001f814e8007e003e004d82a3801360a9e004d835d801360d82004d8363801360d96004d836b82232003f000b000fc133c003f04cd000fc000c003f0171000fc05e4003f0805000fc020c003f0063000fc0194003f05d9000fc013c1279001b83548006e1252001b84918006e11fe001b80058006e099e001b80068006e070e001b83578006e0d6e001b846e8006e0fe6001b82668006e071a001b81c78006e06fe001b81bc8006e120e001b81de8006e07ce001b84958006e070a001b81c98006e07aa001b80158006e000e001b81ca8006e0722001b82508006e08f2001b83c28006e0ef2001b83c48006e0f0e001b800f8006e00e6001b802f8006e00da001b81938006e0cde001b831e8006e062a001b84868006e0cca001b800d80136006a004d804480136011a004d8472801360946004d80de80136037e004d80e0801360d2a004d8348801360d66004d84928013610c2004d844a8013607ea004d8349801360956004d83e98013610de004d83468013612320684801ac0214006b0083001ac0184006b0065001ac2044006b004d049e400ce001600338266800ce006600358294800d6028a05c68019c002c006704cd0019c04f4006701410292400ae0016002b8266800ae0126002b80488146a001b00070006c002c001b04cd0006c133c001b03930006c0e44001b038d0006c1284001b00030006c226c001b07d50006c1a3c001b06890006c1a04001b06790006c19c4001b000d0015c197c005706670015c19ac0057066f0015c19cc005706770015c19b40057067f0015c03cc005706870015c1a2c0057068d0015c1f4c005708f10015c00b4005706a90015c23fc005706af0015c1adc0057002b0019c00cc006b0381001ac0e0c006b0377001ac2374006b007f001ac1a14006b03d5001ac08f4006b08d1001ac04fc006b00db001ac05f4006b0171001ac024c006b0091028d400ce001a0033832f800ce0cce00338337800ce0cee0033833f800ce0d0e00338346800ce0fa600338016800ce11e20033844d800ce0faa00338347800ce0d1200338341800ce0d020033833c800ce0ce600338336800ce0ce200338334800ce0cc600338003800ce094200338005800ce099e00338024800ce0cfa0033802e800ce013e00338019800d606f6003581be800c20067089b0019c1f540067068f0019c1a24006706810019c19e4006706710019c19a40067000d0019c198c006700490019c01740067048d0019c197c006706670019c19cc0067066d0019c19bc006706770019c1a0c0067067d0019c027c006700070019c19ac0067000b0019c1334006700f30019c19fc0067068b0019c1a1c0067068d0019c1f4c006708f10019c00b40067002b0019c241c0067067b0019c133c006703910019c0e3c0067038d0019c1284006700030019c01fc006706850019c0ef4006704910019c23440067013f0019c0f9c006700e10019c19d4006700ed0019c03bc0067017d0019c0264006701710019c0334006700350056400c61212003183f4800c60dbe00318354800c60d5e0031835b800c6125200318491800c611fe00318005800c6099a00318079800c6099e00318001800c60f160031846e800c6047a003183f9800c601b200318075800c605360031814b800c6052a0031843c800c604ba0031849e800c60e9a00318137800c611860031844c800c60a9e0031836081aea005700470015c00ac006300490039400ae008e002b8005800ae099e002b8266800ae02d2002b8484800ae0fd2002b836f800ae0d52002b8357800ae0d6e002b8494800ae1246002b847f800ae0722002b81c6800ae0942002b8001800ae0f16002b81c1800ae06ee002b846e800ae0d0a002b811e800ae0fe6002b8468800ae01b6002b8075800ae0536002b814b800ae052a002b8138800ae04e6002b849e800ae0e8e002b812d800ae0106002b844c800ae0a9e002b836081aea001b000b0006c1334001b04cf0006c0e4c001b038f0006c0e34001b089b0006c1f54001b068f0006c1a24001b06810006c19e4001b07810006c1df4001b077b0006c00340057066d0015c1584005709130015c19cc005706550015c199c005706590015c245c0057064f0015c1924005709210015c00ac006300310019c014c006703e70019c0d340067034f0019c0174006701270019c0b2c0a09002b8005800ae099a002b8267800ae071a002b81c8800ae1136002b83ea800ae0d1e002b8344800ae0d02002b833c800ae001a002b8336800ae0ce6002b8486800ae00560033803f800ce01ee003382d7800ce027e003382de800ce0b7600338371800ce0fd20033836f800ce0f16003382db800ce0d7600338489800ce0cee0033833f800ce0d0e00338346800ce0fa600338478800ce0d5200338357800ce0d6e00338360800ce0d8e0033836b800ce0daa00338365800ce125200338491800ce005a00338250800ce000600338019801ee0712007b82e1801ee00f6009581c08025602e2009582d680256053a088c803dc003400f7000b003dc133400f704cf003dc0e4c00f7038f003dc0e3400f70781003dc1df400f70093003dc025400f70935003dc141400f70303003dc0b8c0595) (ReplayFast.packedGroup 4 0x6e0016001b82678006e001a001b81c28006e099a001b81c68006e0726001b81bc8006e07aa001b81bf8006e070e001b80038006e0722001b81c78006e0942001b83c18006e0efa001b83548006e11fe001b84838006e0d5e001b81de8006e0d6e001b81f38006e11ba001b80198006e0036001f807f8007e01ee001f807d8007e003e004d80268013e061a004f829f8013e0b02004f82bf8013e0afa004f82c38013e0af2004f80318013e0202004f84558013e1186004f82478013e026e01308026c006c009b001f0026c002c009b04cd0026c03ec009b00f70026c133c009b01670026c23fc009b000d0026c0e1c009b06a90026c1abc009b06b70026c2374009b038d0026c0e3c009b037f0026c0de4009b09070026c0ef4009b03e70026c0e14009b00070026c0e44009b04a10026c1e0c009b077d0026c122c009b03270026c0c54009b05410026c1654009b05970026c15e4009b08c90026c164c009b00630026c0c2c009b04030026c0404009b08c30026c1694009b01170026c0964102d001f80058007e099a001f807d8007e01ee001f807f8007e099e001f80068007e070a001f81c68007e0726001f81bc8007e07aa001f81c88007e071e001f83c18007e0efa001f82988007e0a42001f828f8007e1156001f819380c320037000b000dc133c0037000d000dc0de400370385000dc13340037038d000dc0e4c0037))
def a19 : List (Nat × Nat) := [(6,0x5f82b810a011), (13,0x6c705f821409e011), (21,0x9e04e0214042011), (24,0x36383f815c09e042813c07c037017809802200e), (25,0xba05a027010a03d), (26,0x1b1caa811e04f017807c02000f807401c004)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xd8269800360f4a000d83be800360f02000d81c7800360f36000d8166800360efe000d8450800360582000d823d800360942000d82f4800360bb6000d82868003600c6000d80228021a000f000b0003c1334000f04cf0003c0e4c000f03910003c0e3c000f038d0003c1284000f00030003c1e0c000f077f0003c001c001b000d000dc0e1400370379000dc0dfc003703d5000dc00ac0037001b000fc1364003f002d000fc1f5c003f07d3000fc003c003f0077000fc1a34003f03bd000fc1a1c003f0919000fc0f9c003f067f000fc2454003f0685000fc00cc003f0677000fc2444003f067d000fc19bc003f0675000fc199c003f090d000fc007c007f011b001fc197c007f080d001fc05c4007f08ef001fc234c007f0179001fc018c007f0085001fc0154010d001b80058006e099e001b80068006e070a001b82668006e071a001b81c98006e06f2001b81ea8006e0056001b81bf8006e070e001b80038006e071e001b82508006e0006001b800d800fe11e2003f83e9800fe0d1a003f8343800fe1232003f833f800fe122a003f8342800fe0cee003f8488800fe0cfa003f8337800fe0cce003f832f800fe11de003f8469800fe0146003f80a0800fe00c6003f800f800fe100a003f801f801360236004d802b801360cea004d81de80f9a003f0667000fc245c003f090d000fc0034003f000b000fc133c003f04cd000fc0e44003f038d000fc03dc003f00fb000fc1994003f005d000fc0c9c0629) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1b836081aea001b000b0006c133c001b03790006c0e14001b04cd0006c0e34001b03930006c0f54001b038f0006c0dfc001b03910006c001c001b08e70006c228c001b03bd0006c0f9c001b00330006c1dfc001b077d0006c2284001b02c10006c0cac001b00730006c0e1c001b078b0006c1dec001b08d70006c1ed4001b04b50006c0a84001b04a50006c136c001b07d70006c11ec001b04a10006c000c001b08ef0006c234c001b008f0006c05c4001b01790006c0034003707ff000dc028c00370805000dc1c2c00370063000dc0194108d000d800580036099a000d804780036099e000d81bf8003606f2000d81c2800360726000d81c880036000e000d8473800360542000d826d800360fae) (ReplayFast.packedGroup 0 0x1b835b8006e0dbe001b838b8006e1132))))
def a20 : List (Nat × Nat) := [(3,0x2fc10a011), (6,0x5d005f82bc10a030), (13,0xeac6ef07201a80cc04d)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1203 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1203 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1203 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1203 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1203 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1203 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1203 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1203 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1203 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1203 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1203 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1203 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1203 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1203 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1203 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1203 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1203 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1203 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1203 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1203 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1203 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1203 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1203 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1203 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1203 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1203 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1203 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1203 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1203 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1203 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1203 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1203 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1203 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1203 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1203 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1203 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1203 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1203 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1203 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1203 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1203 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1203 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1203 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1203 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1203 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1203 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1203 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1203 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1203 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1203 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1203 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1203 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1203 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1203 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1203 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1203 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1203 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1203 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1203 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1203 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1203 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1203 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1203 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1203 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1203 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1203 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1203 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1203 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1203 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1203 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1203 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1203 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1203 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1203 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1203 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1203 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1203 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 53, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1203 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<4981) : outRef i%2≠0 → outRef i/2<1203 ∧ newAt (outRef i/2)=i := by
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
  · by_cases he39_58 : i<3712
    · by_cases he39_48 : i<3072
      · by_cases he39_43 : i<2752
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
            · by_cases he46_47 : i<3008
              · have h := routePg46 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
              · have h := routePg47 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
      · by_cases he48_53 : i<3392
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
            · by_cases he56_57 : i<3648
              · have h := routePg56 ⟨i-3584,by omega⟩
                rw [show 3584+(i-3584)=i by omega] at h
                exact h
              · have h := routePg57 ⟨i-3648,by omega⟩
                rw [show 3648+(i-3648)=i by omega] at h
                exact h
    · by_cases he58_68 : i<4352
      · by_cases he58_63 : i<4032
        · by_cases he58_60 : i<3840
          · by_cases he58_59 : i<3776
            · have h := routePg58 ⟨i-3712,by omega⟩
              rw [show 3712+(i-3712)=i by omega] at h
              exact h
            · have h := routePg59 ⟨i-3776,by omega⟩
              rw [show 3776+(i-3776)=i by omega] at h
              exact h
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
        · by_cases he63_65 : i<4160
          · by_cases he63_64 : i<4096
            · have h := routePg63 ⟨i-4032,by omega⟩
              rw [show 4032+(i-4032)=i by omega] at h
              exact h
            · have h := routePg64 ⟨i-4096,by omega⟩
              rw [show 4096+(i-4096)=i by omega] at h
              exact h
          · by_cases he65_66 : i<4224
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
      · by_cases he68_73 : i<4672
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
            · by_cases he71_72 : i<4608
              · have h := routePg71 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h
              · have h := routePg72 ⟨i-4608,by omega⟩
                rw [show 4608+(i-4608)=i by omega] at h
                exact h
        · by_cases he73_75 : i<4800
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<4981 → wantedMask (newAt (0+i.val))=get4 s21 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<4981 → wantedMask (newAt (64+i.val))=get4 s21 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<4981 → wantedMask (newAt (128+i.val))=get4 s21 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<4981 → wantedMask (newAt (192+i.val))=get4 s21 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<4981 → wantedMask (newAt (256+i.val))=get4 s21 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<4981 → wantedMask (newAt (320+i.val))=get4 s21 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<4981 → wantedMask (newAt (384+i.val))=get4 s21 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<4981 → wantedMask (newAt (448+i.val))=get4 s21 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<4981 → wantedMask (newAt (512+i.val))=get4 s21 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<4981 → wantedMask (newAt (576+i.val))=get4 s21 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<4981 → wantedMask (newAt (640+i.val))=get4 s21 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<4981 → wantedMask (newAt (704+i.val))=get4 s21 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<4981 → wantedMask (newAt (768+i.val))=get4 s21 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<4981 → wantedMask (newAt (832+i.val))=get4 s21 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<4981 → wantedMask (newAt (896+i.val))=get4 s21 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<4981 → wantedMask (newAt (960+i.val))=get4 s21 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<4981 → wantedMask (newAt (1024+i.val))=get4 s21 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<4981 → wantedMask (newAt (1088+i.val))=get4 s21 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 51, newAt (1152+i.val)<4981 → wantedMask (newAt (1152+i.val))=get4 s21 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1203) : newAt i<4981 → wantedMask (newAt i)=get4 s21 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
