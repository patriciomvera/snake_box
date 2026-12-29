import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x9148c909108c842b81c8071c1f407c41f007bc16f06a01a620bc1a4018080e0f810d642b42bc0b042be42b0261099826408045dd08f023b176c5da08e90ab07041c007a01e7134c504067819d14004ff066805d06d425706e42e30b882e1064022f0a3400a07901e307881830608181 else 0x2da8b650944bb82ed8bb52eb4bac2eac1af06acb5e2d7510a43750b41d88aa12ca0aa01d489c91d3ca8a2718af31d449c82a2068017185e4178c5b216cc8a7142910743690b120104ca136881513644d844190e643650b00b182c70b382c943950d842bc26d09c4270433c20509188ca) else (if page < 3 then 0x2528949252094c252cd4621908ab22b4b9b34dd13244b510c437d0b61d947691d9c76632ec7571d50c251d54c281d58c293090c2744f51031a1c6861a246851a2056916dcb9816e4c882e584000ffc3fa0ff10b50b50b500b542d80b5c2f12db82f22edc2ef2d9cb663080c1d2db0b6b else (if page < 4 then 0x2cd4b392cecb3c45591534539136446911043c10e342e8cc22c70b1b2c68b2a455110f43890b92c20b062c14cbe3300dd13278ac72ad4afa32a8d52453110e42e0a982a50c9b36c8a4d3238c9034f4a3a452d10d43810b727689dd27709db27389cb2730c322734c3330bcc31434cbca else 0x3cd4fa33ef8fba3f3cfd02ba0aee2ba8f083df4f053ee0fbd3c1ca823eeca2c3ed0f793e84f7826fc9b926d89b5230cf8a398cf7a225c89e2268f703864e163c0cf323c0473a1d2073f1cf45d53c64e5b39685a316a05a53bc8e113baceea38342da3a68e08394020b38d0b322cccb37))) else (if page < 7 then (if page < 6 then 0x3524f7f3e0d0153e050134200d0a3414d030000cc43cdcf3b32c902c40ad065327cc943c38f0c3210c4a312cc4d313102740d9008409502440d4e8d310cc3a3108c4130ecc3e2f2d01d40610172e2cb7c2decb822de4b7f2df8ff53cf8b402d04b462d08b472d28b432d20b4b2d34f33 else 0x3728db43638d6a3570d533520d3e34b4d0d333ccc132acc9d3244c7b3158bde2e78b2b2bec9d425388d420f08171fe475d1a2c5ec14404e213044030bdc25307e41b23780dde3774ddc4248dcd3f54fd741a4dc43ef0d8a3620d873618d613e98fa73ea4fab4108d5540c503040bd08b) else (if page < 8 then 0x12b4d7112fc4a834684a033c0cdc1278cd4128c4be31d0c6b318c4a21238ab111cc98c11d898411bc97911d446c11ac45d11584521f9c7dd1ec444c112c449113c447110c43f113457b1098422052415f053013404c815d04dc0f603d40cb034c0ca0584b2e455cff32d70fe73788dd2 else (if page < 9 then 0x26147ac1ec895c1e5c84e1c8871a1c607321c9470d1c207101cc47021c047241c007161c1070f1bfc6d81b446cd1b306d41b046ab1cc069f1cb071c1a706a11a6c7031b4c6971ab86951638587167c57615f859e15c459115c05501530553152c53b14e859d14cc53215cc52314a4522 else 0x2890a0026409ad2678982260498025f898726b09772674976263897b26189752590962258495a256095d221087321c0877225086c21bc86b217884c2140da035fc7e634a87f633d87dc33c87db33787da33547df3790c781fd47d931d4d0831907de2b8cacd1f28ab21f247b026707b3)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x27407c114424208e41a2066418a027007d4645190463918d46291893654d7036f8da23464ce933a0ce3336ccda3360cf8334ccf436f4da13660d8031a8c6834acc7933dcc623184ce6337cc603358c652b20ae52b6cad52aecab82b90abe2998a602978a7629a8a7529a4a172828a09 else 0x20e4b7634e0d1634507ea1f8cd511f88d3c34e47e13478d15344c5e817a4bba143c50d3224b721384c6f317cc5d12c449c32a449b323cc8a1268c6e3178c5c2f64bb108241f807dcb9907d8b642d8813b319c11f2f68bd50478b9a2e54b8f1e7479110b824108fc1aa067c18706100d6) else (if page < 13 then 0x3c890683c8506640790643bed0013bf10003b8d050413504b3b14ed34158ed2413104a40b4e8540a10264064ba84044e3c403100a3fe0ff73fd8df72d5904e40b9029404900d401cf573d54f543b24e443870e14382ce0737f4eca397ce1538309fb3668d9336488d02344bbe353083b else (if page < 14 then 0x275825600d0ea20b480813e44fb326ec2f51cdcf4e3f6cf443418f463ec82f416a49af04bc73e3ce809926e89b21da82f600c0b7406e0258362c9cf3a4cfc82c5cebb41f0c30309907b41f4f5d3e38f7340150043dd10034204f6541e907841d8f523d6cf5a4208f5941dd0753c8cf20 else 0xf7440a1d246a5260c1e900082d11c7c2ac096c3e909a8c370950c2d0fdcf112c582c33a84050097c2750f7ce8b09b02552cf8f4001500590f6c3f4066025e0190c443204c2c0a943f90194ec20144eba3d40b3f0b4ced01fe87453610da41ed41652e447420aa4d3b3a28de33b5c74e))) else (if page < 17 then (if page < 16 then 0xf783e2019804e07ecbc901603eb08d82760ae44db00340122c046c0156423807f06e008dc03c010c7401b2c707000c00907f420608081dd01fc2ab0aa84070f8c3ea01082ca08b09b03a50faf40d0f5e40cc6d226c41d507502860a2c4ce201d00637cc00500dc00c00102600fc4062 else 0x3724cd0342cd0c3284c582f38b8c2bc4a8427088a03444c5a462003300f90322ea501627002593400d832cc42730a980522e20b300168cfe00c40080ae01e000d8b8700d46fe2e103e8004c2741a30c7e1b3c6d0308c0411d1cc82100401100400400a1446e110444233ec6f205b03e1) else (if page < 18 then 0x3644d8d3438d313440d323528d0f34d06921a4c6941e3c78e1d2cdc036f0dee3784d124648c7f3214c59316cc803218ca0463cb852e34bcc462cb862e38bcd4630a832bc11872908a852bbd186270518525509c3461089f460c8a1460917e37c4dd045f517b45e9170458d15e456028a else (if page < 19 then 0x1df477b017c015106c417105440d005007a01e407801dc07401cc06e01b406c01ac069019c02c00ac02a00a00270094022007c01d007001a005c81f2074267172027b0a0428009e0284072821205dcc512d4cba42c8cb0b2a6c9e332b8cc9202476d35985ab16b441e35acd6c3640d8f else 0x11951b182af0b2c03f0aa02ae1b14d8907e82a4088068e01242b101302b00f940320ab403d0f9c97f002c25d0f686c20a9c2a3012068d33f07362cbc6901ddc05c015c07e0b3c046011c2c4012c69108306c834c06c4102006300587891e1877e)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then 0x306d1914645191464519107c43c9464425931dc93a1aa519100d8299464519146451910fa003e35f02a8464487b0fa919119c000c46442da19d03e91b8cd2601c0d77014904d00f0eb22ec0fb800c842e35d804510241d4002d1914645191464519146443cb000004609903c8013c03a else 0x33b51914644c670f311910105191372519119b519100d5191464519146451914645191464519146451911c9519122b005b302519146446a33231191464466430191912d646a726883c72c6067219bd191464519146451910744d7d340c04046451914645191464519130b8c1c4644074) else (if page < 3 then 0x46451914645191464506909a05122dc475e4644589464519146451914645191464519146442ca0931191098919132f919146446a40160f5246451910968d00464467a4644d8100c51911acd191464519146451914645191332424832283cd011119146451913d6429b35e5191464473c else (if page < 4 then 0x46451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191249919146451914645191464519146451914645191464519146451914645191464519146446714645191 else 0x464519146451914645191464519146451914645191464519146451911d0119146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914644043464519146451914645191))) else (if page < 7 then (if page < 6 then 0x46451914645191464519146451913065191309d1914644925464519146447264645191099d191464519146451914645191464519146451914645191464519146451914645191464519126cd1914645191464519146451914645191464519146451914645191464519146451914645191 else 0x464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914644d5046451914645191464519146451914645191) else (if page < 8 then 0x464519146451914645191464519146451914645191464519126e91914645191464404e4645191464499446451914645191464519146451911151191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191 else (if page < 9 then 0x46451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191 else 0x464519146451914645191464421e4645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191)))) else (if page < 15 then (if page < 12 then (if page < 11 then 0x46451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191 else 0x46451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191) else (if page < 13 then 0x464519146451914645191464519146446b5464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451911c6d1914645191464519146446b4464519146451914645191464519146451914645191 else (if page < 14 then 0x46451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191 else 0x46451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191))) else (if page < 17 then (if page < 16 then 0x46451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191 else 0x4645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914644b6c4645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191) else (if page < 18 then 0x46451912d51191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191 else (if page < 19 then 0x46451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191 else 0x1191464424e464519119d5191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191464519146451914645191)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 10 then (if page < 5 then (if page < 2 then (if page < 1 then (0x7602d015802f580bc05a02bbc05a02b005f602f01680ae521119402a00d003801800a404c0089402a00d003801800a4048008d20390148027480a404a009e4052025004d202701280264c0a601b00b8050027011001b380bc04e007ce029013801f380bc052027bc052027003c9014806401a00a004a0220026a02d01480960808403a0118f84763e1118f02780bc02000f806802c00e8f02780bc03e010007c03400e8f02780bc03e010007c02c00e8e84463809c01e008003a01a00a00323809c02e00f004001d00d00323809c02e00f004001d00a00323409a02d00e803c01b009002ad80ec03a01bb601d00d802fb00e806c0176c03e01d00df601f00e806fe01d00d802e321118c02600b0038010006402c0088c02600b00380100064028008b201900a8027900c80540136403201700ad701b807c02f5c03e017003ee01f00b801eb807c032017dc03e01900bfc032017003c5012805401a006002a012002440120030010004401c00c004440120050018008002200e006440120050018008002200c00451027804401f3c05e011007cf00f804401f3c02200f003cf008803c0176807402200d84022009002800c002400c00492029008802648064022009a4032011004c9008802400f48044012007c8044012007,0xebf0e920e640e370e0a0df40d900d2c0cfe0cd00ca30c760c120be40bb60b880b5b0af70aca0a9c0a860a700a0c09a80944092e08ca08660802079e07700742071506e706ba068e0678061405b005820555052704f904cb049e04700443041703b3034f02eb02870259022b01fd01cf01a10174011000e200b400870059002c0000) else (0x17c0a204f023d1027812c08f9604f025802f2c0d604f025e5816c09e04bd605b027812f2c09e04d025eb02781340976c09e04d025e3813c08e0079e049023801f3813c092047ae04f024811e8212da0847682111a0020008203e01e00e0060020c104081040738208102080ff0408203f01cff02080fc03ffc08203f017c101f80bc03ffc08203f01bc101f80dc05ffc08203f01dc101f80ec03f0407e03b017c101f80ec06f0407a02d00ece817407a01f00f007603200d7b01d80ac037f80ec05601b820390148066080e406a0198203901a80a7b80dc0660179a84b66a11d9a8446680b403a00f00700350190092680b403a00f00700350190053a80d404a015ea03901a8097901a809402ba80cc04a0159784b65e11f9784765e1119702b807c03001780a804c00e9702b80dc03001780a804c00e9702b80dc03e01800bc05400e9702b80dc03e01800bc04c00e96847e5a11d968446580ac01e00c005a02a0120032580ac03600f006002d0150032580ac03600f006002d01200325611b9502a80d403a01700ac04400ad602d015802f580ec05a02b,0xcbd0c8f0c610c320c030bd40ba60b770b490b1b0aec0abe0a900a620a4c0a360a2009bc098d095e092f090108d308a508770849081b07ed07bf0791076306ff06d106a406760648061a05ec05d605c005aa054604e204b404860459042c0416040003ea03d40370030c02a80244022e02180202019e013a00d600c0005c002e0000)) else (if page < 3 then (0x7d036813405bc40da04d016ed035813405bf40da06b016f103681ac05b0207903881a6d00e803c01a40cc06402400a3881a4092029e206903380a7881a40ce049f2071034819ec2141b084eec212db08476c2111b003800c205e02e01600a0020b0038010006102f01700a0020b0038010006102f01600a0020b0038010006102e01600a002081030817c0bbfc0be04f00fdf02b813c03ffc0be057027df02d813c03ffc0be05b027e102f813c03ffc0c205f027e102f815c09f840be05b027d742975d095fd02e813403b840ba04d00efd02e816c03b740b604d00ee102e816c03b5806c01e00b205602a0120031840b204900cf90308164093840b205700cf903081640af840b2057024f1028813c023840a204f008d102781240234409e04d008d3c2234e03701780a004f025011801d4e06701b80bc050027812808d4e06701780a004f025011801d4e06701b80bc050027812801d4e06701b80bc050027811801d9e04f023803f3c0be04f023e7813c09600fcf02f813c0973c096047007ef027812c08f7c09e04b023e781bc0a204fcf02f814409f9e051027811f7814409e047,0xd1b0ced0cbf0c910c630c350c060ba20b740b460b180aea0ad40abe0aa80a920a7c0a1809b4095008ec08bd088f08610833080507d707a9077b074d071f070906f306c506970669063b060d05a9057b054d051f04f104c3049504670439040b03f50391032d02c90265020101d201a301740145011700e900bb008c005d002e0000) else (if page < 4 then (0x2040fe061020c081fc0e20418103f81e40830207f03e8106fe17dbf85c6fe161bf8506fe12fbf84b6fe11fbf8476fe111bf03f810007f03d01d80dc05ebf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03ebf03f80fe07a03b01b80bc03efe07b03b80fefa179be84b6fa11dbe8446f80fc04001f40f407403600f2f80fc04001f40f406c02e00f2f80fc04001f40e806c02e00f3e81ec0da05dfa07b03a8176040fe07d03dde81f407e03e01ec0e406a02d5e81f407e03e01ec0e406a01d5e81f407c03d81c80d405a01d7f03e81ec077fc0fa07b02dff03e81ec0d7790b0de425b79088de01f008003c81d80e806801c5e01f008003c81d00d005801c7903b81a40b30207f03c81deec0f603c01dc0e406602b00dbf81dc0ce057fe07903b815ff81e40ee067fa07903a80d6e2161b884b6e211db88446e00f003881b80d806802800c2e00f004001c40dc06c02800c2e00f004001c40dc06802800c2e00f004001c40d806802800c3f81bc09e02fde06702780bf781ac09e02ffe06f035813f881bc09e02ffe071037813f881bc0ce04fe206f035813eda11bb603b00f807003681a80c804c,0xd5a0d2b0cfc0ccd0c9e0c880c720c5c0c460c300c1a0c040bee0bd80b740b100aac0a480a1a0a0409ee09d809c2095e08fa08960868083a080b07a7074306df06b106830655063f0629061305af054b051d04ee048a045c042e040003d203bc03a60390037a031602b2024e01ea01bc018e01600132010400d600a8007a00640000) else (0x1820bf05d827f0417e0bb057e082fc1760b7fd06082f416bfa0c105e82eff41f60bd05ddf02f01760b20550268075f40be05e02ec1640aa01d7d02f81780bb0550268075f20c105c8267e41820b9054e082e4152099f906082e416bf20c105c82df041720b704cfb02f81700b7059029806dfa0f505e82d7d01780b805a8290128034bb05b82d4167e20c105882a7c41820b1057e082c415e0a9ee05f02c015e0aa05300bbb817c0b005782a811c02eee05f02c015e0a604700bbb817c0af055029811c02eea05d02b01560a204500abac1760af055dd82bc15608bf107482c4153700b005482981480880147402e01600a90530290051d00b805802a41480880147382dc15e0a7b7057829c10f5e0a9053821f841820a104cf0830414209fc1050827c133bc0a004f826812c08e00f6f02f814009f04d025803dbc0be050027c13408e00f6f02f814009f04b023803db40ba04e026c12408a00d6d82ec13e09bdb04f826c1177609f04d822f6014009904b0250110018d805c028013209604a0063601700a004c8250110018d705b827c12fae09f04b821f5c13e09904bdb827c1320979f04c825c10f9c09e048023c1140860076782bc13e08fcf04f823c10f9e09f047822f2815409a047023011600ac90548264113020710308106040f2061020c081e40e2041,0xf410f120ee30eb40e850e560e270dd10d7b0d250cf60cc70c980c690c3a0c0b0bb50b860b300b010ad20aa30a740a1e09c80972091c08c608970868083907e3078d0737070806d906aa067b064c061d05c70571051b04c5046f0440041103e2038c033602e002b102820253022401f5019f01700141011200bc008d005e002f0000)))) else (if page < 7 then (if page < 6 then (0x3e81dc0ec075832815406af10748324153f20f107482a7e41e20e9064f883a41ce0a9f1074839c193f20f1074839e000e106f03701b00d00304001c20de06e03401400608003841b80d806802800c1fc0e006f83681ac0ce02f7f037c1b40d606702780bdbe0db067827f841be0db04ff003741b40d406602700b9fa0e106e8337f41ba0db066fe83841ba0dbfa06f03701b60ca04d016be01b20d606a0320130058f90708364133c20d906b8267d81bc0d806b831812c056e006883381980c80480143c01a20ce0660320120050f0070034419c0c80480143c01c00d10660320120050f1070834419be20e1068833f841a20cf064f8834419e0cde1068833c19bc20df068833fb81bc0d0067832818c08eef06f833c09f9e0cb063813fbc1a20cf027ef834419e04fd1067831c09fa20cf065813fb01b80d0066832811804ceb06d833c197d60cf066832f6c19e0cd065f403601a00c90630220091ce0c7043811f5c18e087023f3835c18e047c9063821c08fce0c9063811f5c1920c7023f3833c1920c780030417c0bc05c02c0141820b10508107041720a1020e082e4162041c105e8284083820bd05881070417a0b9020e082fc142041c105f82c4083820bf05c81070417e0bd020e082fc15e09f,0xe820e2c0dfd0dce0d9f0d700d410d120cbb0c640c0d0bb70b610b320b030aad0a7e0a4f0a2009ca09740945091608c0086a081407be07680739070a06db06ac067d064e05f805c9059a056b053c050d04de04880459042a03fb03a503760347031802e902ba028b025c020501d601a701780149011a00eb00bc008d005e002f0000) else (0x1f2079f703bf881c7bc0dfda06deb035f481a79c0cfca065e1030ef817f740bbb605bd902ceb815f540aba2051cd026e48126fc07f7603baf017d680b6ac0574e027a5012d1808e7c03f3a01d9b00dcb805e5402b2601391008c7803e2c0171200987003c001fa0fa07a03b01b807c8003f41f40f406e02f00f90007e83e81d80dc05e01f2000fd07a03b01b80bc03e7e83ec1ea0edfe07d83c81d40da05d01ebf41f60db05dfe83ec1d60bbfd07d83ac1b70007c83d01d00d805c01e3f41f20f505ac001e20ee07603a01a00708003c41dc0ec07402c00e10007883b81d80d005801c2000f107703a01a00b00387f03bc1d40e606702b80ddde0eb06782bfc41de0cf057f883bc1ce0aff107783ac15fe20ef075833ff01da0ea072033015806cfd07883b419bfa0ed0758337c41da0eb066fe83c41da0eb,0x9c109ac09970982096d09580943092e0919090408ef08da08c508b0089b08860871085c08470832081d080807f307de07c907b4079f078a07750760074b07360721070c06f706e206cd06b806a3064c05f5059e0547051804c204930464043503de03af0358030102aa025301fd01ce019f01700141011200bc008d005e002f0000)) else (if page < 8 then (0x1fc0f003f01c0027e009303981c3f81ca07e009ff01f80ca013f004981c00cbfc0e003f0180027f80e004981f00c1e00e004981c00c1e00e00380180027c00930328183941c0060009ff03540fc013fc04981f00abe009303801578012606002af003540c0013e505d00e80277409302a80ebf815c07e017004eb81260650177282b805c013e0057024c0c002ee0057018005c013ae049815405daa0ae017004ee815c03a017004ed815c036017004f94150028009f002a00c0028009d702a005c028009f8024c0e0023e004981800475c093017008ff813c07e00f004ff013c07c00f004fc013c07000f004f9413c01e009f002780c001e009d7027805c01e009d4027805001e009d1827803c013e004c024c0c0018e004c01800300139e04c0078030013fe03f01cc00bfc0e503f0017940e6005fe07001f80c0005e0039818000bfc0d503f0017801aa060002d701cc05c005f005701c005c005f004f01c003c005e504f007800bc009e030007800bca093002e7832c18204f02581078c1c0e3831b8e046e08303f40fbf607b,0xc6d0c310c020bd30ba40b750b390afd0ac10a850a560a2709f809c9099a096b093c090d08de08a208730844080807cc079d076e073206f606c7068b064f062005f105c20586054a050e04df04a30467042b03fc03c003840348031902ea02c8028c025d022e01ff01d001940158012900ed00cb0082006c00560040002a00150000) else (if page < 9 then (0x1c00ae051818005dc00ae03000b8047aa0ae017008ed815c0a301b00bb80150060014008eb81500a301700a3f813c07e039807bf01e009e03e01c003de009e03981c003dfc0e504f01f803dca09e039807bf81c009e03f018003de00e004f01c00c001ee507002780c001efe06a82780fc01efe04f01f80aa01efc04f01f00aa01ed504f01cc03de009e038015403daa09e032807b9413c05500f70035413c06000f7002780c005500f7802d013c07001a007bf815c09e03f00b803d5c09e03980b803de00ae04f01c005c01ed5057027805c01eae04f015405c01ef005402780e002800f7f028c13c07e00f7f02780fc02300f7e028c13c07c00f78028c13c07000f7802780e002300f72827804601ee004f018004601ea304f015403d5c0a304f00b803d5c09e017008c03d500a304f00a003d5009e014008c03dfc09803f01cc031fc0f004c01f80e0018fe07282600fc018f007002600e006000c72838013006000c7f035413007e00c7e02600f805500c6a82600e6018f004c01c00aa018fe05702600fc02e00c7002b813006001700635415c0980170062b81300550170063e015009803c00a0031c00a804c0180050018fe05182600fc018fe04c01f8046018fc04c01f0046018a304c01540315009e04c00a003c018a304f026003c0189e04c008c03c018,0xf410f050ec90e9a0e5e0e220de60daa0d610d250ce90cba0c710c280bec0bb00b740b380b090acd0a9e0a6f0a3309f709ae0965092908e008a40868081f07e307a7076b072f06f306c406880659061d05e105a50569052d04e404a8045f042303e703ab037c034002f702ae0272023601ed01a40168012c00f000c10078003c0000) else (0x7f035416807e01a5d02d00aa03a01a7802b80e60700177f039415c07e0177282b80e602efe07002b80fc0600177e038015c07c03000bb8015c07303000bbc01c00ae038018005dca0e0057018005dfc0d505701f805df80ae03e015405daa0ae03980bbc015c07002a80bb5415c0650177282b80aa02ee006a82b80c002ee005701800aa02efe05d02b80fc03a0175d02b80e603a0177802e815c07001d00bbf816c0ae03f00d805d6c0ae03980d805daa0b605700d805dfc0a803f01cc051fc0e005401f80c0028f007002a00e00600147283801500600147f035415007e0147e02a00f80550147282a00aa028e005401800aa028fe05d02a00fc03a0147f02b815007e01700a39415c0a801700a3f814607e039ff03c014607e0387f03c00fc070011ff028c0fc065fe07281f8047fc0e005181f80c1fc0e003f0180047f80e005181f00c1f80e003e0180047e00e005181c00c1e00e00380180047c00a30328183941c0060011ff035414607efe05181f80abfc0d503f008ff80fc055011fe028c0f8055e006a828c0c1c00a30300157801aa060011ff02e814607e01d7802e814607001d7282e8074023ba0518154075aa0ba01d008ff815c07e017008eb81460730177282b805c023,0xe570e1b0ddf0da30d670d380cef0ca60c6a0c210be50ba90b6d0b3e0b020ad30aa40a680a2c09e309a7095e091508d9089d0861081807cf07930757071b06ec06b00667061e05e205b30577053b050c04dd04a10465042903ed03b103750346031702e802b9028a025b022c01fd01ce019f0163012700f800c9009a005e002f0000))))) else (if page < 15 then (if page < 12 then (if page < 11 then (0x2a0059002c60138c0173005c60079801ec00f3002d80178b1c0f811bbf621ac7581a7739197f2f192ff81f007e03c01cff81e007e03981c3f81f00e503f01e3f81ca07e039ff03c00fc070032ff03e01c007e03c0183f01f00e003e01e00c1fc0e003f01cc0c1fc0f007001f80e0060fc07803800f80700307803800e60700307f03941c007e0307f03800fc0650307e03941c007c0307f03e01aa07e03c7f03540fc073f806a81e00e7fc0f006a81f80e1fc0f003f01c00abf00f003c01c00abfc0d503f0197f81ca07e02aff03801aa07e0307f03800fc06002afe03800f806002af003540e6060f007003540e0060f007001c00c0055e006a81940c1ca0e00300157c017407303800ebf81ca0ba03f00ebe01ca0ba03c00eb9417407301d7f038017407e03000ebc01c00ba0380180075fc0d505d01f8075c00d505d0180075fc0b603f01cc06dfc0f005b01f80e0036f005b01cc0e0036fe07282d80fc036e505b01cc06dfc0d505b01f806daa0b603980dbf816807e03980d3f81c00b403f0180069e00e005a01c00c0034,0xc6a0c580c470c340c210c0f0bfc0bea0bd90bc70bb60b9e0b860b6e0b560b3e0b260aea0aae0a720a430a0709be0975093908f008a7086b082f07f307b7077b074c071d06e106a50669063a060b05cf05930557052804ec04b004810452041603da039e036f032602dd02a10265022901e001a40168013900fd00ce009200490000) else (0x1a40ce027d2067023f7034819f68197481979808f5808f981af3808f9819f5819f2808f981975819738196d812c037740b601bba05b025f702b805ec815c02fdc0b2057b2057023d500af502add02ad902af3009db009f302dd7009f302bdb02bd5009f302adb02ad702aed02e8136e81340974a06501a80b404c025802b4812401364092009d2059024d102480274812408f64092047ca005ca0559a005ca04daa04d92005ca049aa0499a049ac0472808f60139601b005d601b005c7013801e700b801e7004801ee009003ca005,0x6710650062f060e05fa05e605d205be05aa05960582056e055a05460532051e04fd04dc04bb049a0479045804370423040f03fb03e703d303bf03ab03970383036f035b03470333031f02fe02dd0286026502440223020201e101c001ac019801840170015c014801340120010c00f900e600d400b3009300720052003200130000)) else (if page < 13 then (0x6f836c137f60df06dee836c137f60dd06dee836c197be0dd06deb831c12fbe0d7063ec835c12fb20d7063ea8257d41abba0d5d906af903681ac0d40496b824f6c1afaa093db06aeb8357b41ba0cdd10668237b41a20cddd06883374419a0cbea06d03381980cb025748364193a20c9044f48344193b20d1064f4832418fb20c9063e8832418fcc0d6067032018e086e606b032018e0860237283579419baa0cde5064ea832734193660a3ab051d3828e6c1273608d045e3829c10f8e097043e3823c10f2e08f043cb822410f46093a3045d1821e4c10fcc067ec0e7dc0e7d40e7ac09602bda06b015ed035812f781b40d7dc0ce027,0x7a7078507630741071f06fd06db06b9069706750653063e0629061405ff05c305ae05990584056f055a0538051604f404d204b0046704450423040103df03bd039b0379033002e702d202bd02a80293027e02690254023f022a021501f301d101af018d016b01490134011f010a00f500e100cd00b900a500840063004200210000) else (if page < 14 then (0xb801e40e206e036019c082030cc036017009e04d025010405a0200088038019c703901900b4054026004800e004df067823e5c0ae03701ac08203e01780b401de005f007683a81c80cc0564001e20ee07403401610007883ac1a00be05802bc11c02ede04f007df028013e093047007bc81de0e406782bc1450007e83e81e80ec05e4001c20d50680282000e106f03541400608003841bc0d80680282000f107603a01a00b0be04f007ea82e014009904b0063ac19e0be05802bc11c08b0177903681ac09202d015800bc20cf06082f813e096047007b7c1ae09fe004001840bc05c02800c0040011002f3831c17c0b0057823805d7c0b0057828c11c02eb002000c205e02e0140041c0027803eaa002800c004ce057023c4012004f018008002200c0044400a0030010004401c00cf007281c3a003940de04f017f2833c13e092047c001f20e506c02e2fc0fe04001fc0f407602780fbc81c20df06a027c125b101cbc7033813f8e057027e9c3398397a01c5c1d40e6afc0a3ed07582af9c18e0a7f7073831fbc1ce0c7e9073829fa41ce0c7f7074839f9414bea0e5ed072f48397c81d40e6072028bac147ce0a3eb073f2828fac1cbce0e5fb06d826f6c19609b,0xe0c0da80d110ca00c7e0c0d0bfc0bb30b690af80ad70a8e0a4509fb09be0974092a08e008bf0876081307bd075a073806bb0665061c05c505a20570054f04eb04940472043303f703ba0356030d02f502d202af028a02580240021e01fc01da01b8019601740152013d0128011300fe00c200ad00980083006e0059004400220000) else (0x23807c03901800b4056026010405a01d00d0047e01c80c005d02d0158098012de067830415e0a004f826803de40e0067830417c09e04902380c002e014007b8019e09f049023c0c002e8a015007203400a80267411c05d01e80a803e01e00ec072022010007403400c005002400c0049701fc09e03e01d80c005e02d0077083501a20cf05001c003d1107e03c813c08003f81f00bc04f02080ec06002d00e804401d3c05e02e010407c03b010007c03a00e0065f02e811c07e01fc0fa07703901900b804101d80e405a01d008cb0078030016808c0190007903841be0cf050024809f0004101f00f0060029010006402200e0066c506d03580fe05f027dc010007f03881a009e030008f5836c17c0bc05d82a81357e04001fc0e604f01f47813c05e01f00ec04001f00e803b4419e08faa814e03701780ae050027807c03601700700138010006102f0140092047018008002200c9601940780300168032c008003e81840bc04f0100074023bc0be050027c12c08e9601b007802d0118033300d605c0278134094041016808002200e00676b07f03e01020418003841b80d70638282aa013c02200f002554088014009e04101800b403a0110024ec19e09e027810407c030016808003e01d00d0046e007f03e81c409e04101680462005002080c005a01d008801e3805c02080f003a01400880335883500d406603201500980480110013a007001d40e6027eee36281680adbc0be04f8f02780fe04f020807c0340110075c01e008003f81c40d804f0208046aa04b80dc04f01f00ec06002f0168013c81c20df06a033c12555025c0ae03700f806002f01680a401c004f206f835019e09f0497903c41de0e4067828b04162093020cb815c06702380f806002f007728338127c0c1e40ea072008f3c17c0a0049807a000f107703a019a0b00386c504981ce5c0ae03700f806002f011ec406a00178e04f024cf024c03df809004001f40f404f02680f006002d010007402200efe06f033c001e20e406782f81600af049823bf812607eddc6c5049f1825c06e03580bc05a01f,0x17ca173216d0166d15d615801536145013df138912bd12331167111d10b9102f0fe30f7f0f290edf0e6e0e4c0db20d280cde0c6d0c240bda0b430b040aba0a7b09fb095608f2088e082a07aa076b0739071806a7063605b6056d04e00497044e041f03bb0399035a031e02c702a2024b0226020301e10130010f009e007c00570000)))) else (if page < 17 then (if page < 16 then (0x7f01fc0f80610278104074030016807c03a011fc06781fc0fa06102781040740300168074023b807c03201800ba05a02a01300900048f01fc0e406f03201780b405402780f804402000f807402400e0024701fc0cf06081fc0f406402f016809e04902080f806002f016808803a011007002ab807c03001740b40540264b023807f03e01ec0c005e027810407403001680740220048e01ec0b60410168074023b80bc04f0268118082030016807402200b9601ec0d603c01800b40197e09703f810007f03d01b80c805a02b015009e04101800bc05a022009003ae807803a81c80c805401280565807f03b81a80b405401e00c005a012006002800c0049604700fa07b035016808203a01800b805a01e00e80440140060025f01f808003e81e80aa03c8003c81d80d0067830413c07002a80b803d780bb056010007703a01ac0d006002b015009003801b00623807d02d810405a01d008802e9c0cf06081fc0ee06e03501900bc05a02a014009e049020808802400e0057903801a80cf05f02ec14009f04702280c003600f4b023807d03d812c082030016807402200b9604700fe07d03d81a809004101f80e806002d00e80440140049601fc0ee06a02d015009804801e00c005a0120060013c81ac0d406782f81760a004f823803d0007603941a00cf05002780e002e00f4001e40e1067830417c0a004f824811c070030007a5806a02a013009004101e00e807203001700b401800a0048018009900a804c024010407201500480180091c08d01f408203a016807803a014008802a5406a01d00b80560220054680b403a00f006c02400a8f02780ee05e02b00f8072022010007c03a01200700265812a03500f007403001700b4018005bf053825811e08e03f819e0c103f81f40dc05e02e813c08203e01d00e406002d00e804401d7e0be053825811e08e03f81f80cf06081fc0fa05e02e013c08203e01d00e406002d00e804401dc80d406402d015009e04902380880257e09604701fc0cf03f81f40bc051027810407c03001680740231c02a810405a01d008cb00fe07703901a80b4054026012007803001680480180049701b807c030017809801d2e03f813c07c03001780b401c00bf207703901820be05782a414409204700bb3c15e0a2049023e000f107703a01c80d406782c3c41c80d4068833eb01500a5e407083501a20cfee06f02f81600af051028013e08e017007bb81d60c105f02bc1520a2049023805d900a8048022410c008c804c024011208600456027012008d04500333015809c0480234019a80b404e0254124014e405a02b014a0a20127203501980c8a2049022810dfc07f037018409e04101d80c005a01d00880280120060024741fc07f037018409e04101f00c005a01d00880240092c03f81dc0e406a02d0150078030016804801800a0030012fe080030817809e04101800b403a012008802801200600247007802000e804c0197e0b803f810007f03881900bc05a02c815009e04c02080f806002d0110046fc0fe04001fc0c806102c815c0a804f02600f8044004,0x22f3225c21c52148206f1f621f0b1e4c1df51d6c1d151c221bbe1b0c1a3319dc19511892182e173b1697160c1540148e1411139312ee12151199110e10b710600fae0f300e090cd50c590b8d0b430a840a2d09bc093208f608920856083407f8076e06f106a8065f061605cd0584053b050c04dd041f036d02ae01ef01a500b20000) else (0x3b583e00f1c581c80e00320183811bb41c0060dde0e00306ec06d016b5883581a805602a69a06601332f832009192017403ac460b601b5fb05700bae982a0051c58dda0e40326c434d83500a99c8c9355010c0060025540450028009c6067700095c00654001e20e706782f81600af05500bafc14e09603f818207f03d01b80c805e02d01500a004f024811808203c01800b40360120070032000fd07083781a00cd0500182000fd078834019e0cd06082bc0e10007e83901c00d0067833418209303801800834a09603701a00cf066830413809002d013c09804b02080f006002d0064780fe04f020807c0340110076402a013c098048011004802200f00269a0260122fc0fe06081fc0f407603701780831c08003f81e40c105001fc0c0054028813c08203001680740220048003f41c80e106f03501a00c705001825811c03e01c00cc06403001580a804f026012809004101800b403a01100700180092408a04200c805402400b404a02200e805402401100480180092e08d01fc0b404f01f00c005e02d00f006c02400e8f01fc0f806002f01740a8051027810404401f00e80480220098a015005a029012805402401100480134e0394098048a004d023c07f03e01900bc054026012008203c018008003e01d00a804801c0090024001e40e106f833c14004f00f4001aa0d005001800980488003f81f80f2050013c0820300168074023900a804c024008802400a0030012f812c07e01f40e806b02e00f006002d0065001fc0f2077030413c08e04001f808203c01a80c005c028010007b6283f81e407e03201680adfc0de06783041460a004d01f805c01efe072837819e0c105002680fc02e00f4001fc0f207203841a80d105001f80c805602a013e000fe07903901c20df06802800fc06403001580a804f01e008003a0110060013781820bb050027c13409600f6c507f01f80e606402b69a028813c0230007203301900c205e02b015009e04802080c005a01d00900440140060024001c80cc06403081780a804f02400b404402000e804802200a0030012380ce03f81c80c8054028013c082030016807402200b00271c1e40f107203841a80d00560288138092048022809800cf2075038018e0c105f02380e0060017004e000f2075031c18209e038018005c01e009c001e40ea068031c18209e03800b803c0138003c81c20dc068028013e09203064a05d027807401e8e03f80fe07d033015809e048023810407c030016807c03a0110034b023811007f01fc0f8061027810407c03a01800b403a011,0x1d1a1cf51cb61c841c5f1c3a1bfb1bd61bb11b8c1b671b421b1d1aeb1ab91aa11a6f1a3d1a271a1119fb198a185617f2178116e91603159f152314fe148d13b413361229115d10b80fec0f6e0f3c0e2f0dcb0d740ce90c7a0bef0b160abd0a4009c3091e081e07bb076f073d064b056604a703e8035e02d3024801d7019800bf0000)) else (if page < 18 then (0x1d0c1e4072e860f003870307503981c806a0330193a11c5c1d40e6035019ba11c0c1d40e40350193a003a81cc06a03374038b83a80d5d08e060e607201980c9d00e2e0e60335d22d3828813c02200f5a9051027804401eba00a204f008803d748b520a20115d02d38288045740b4e09e00f76907f03e00fc078ed20fc07c01f00f1dac1fc07eed60fc03e74038183900c9cf8e2fb141b40d602d015b771b141ac056d620da06a01680a9bb8d620d402a6ee06d03580b4056dd80d602b6ee36283680b5bb0d8b9cc1980c802601234e19cc190048cbe0cc02669c32fe9c0660320098048d340c802469c3398330099a68ce7928c420b601b62305d00eb25188f2502e816c03a01b64805b00db25188417403ac90621c445f905700bb1117ef1102d015c03401762005700bb1017e6fd1744150028bf45d3bf00a80145f82e8da62bfcd708002026b83e80f535895f2b890f2b090b118817bb0d3f4c192df42d3b4811800c,0xb1d0af80ad30a7a0a2e09e209a30971092508f308a70868082907f707c507930754071506f006cb069906810642061005d1059f0560053b050904f104b20480045b0443040403df03ad03950363033e032602e702c2029002780246022e01ef01ca01b2018001680143012b011300ee00c900b10099008100690052003b00240000) else (if page < 19 then (0x23607203501980c80228a81c80d4066032008b901900b405602a01300900120027202d01580a8022009002800c004b681c80b405602a004ab207202d01580a8012a581c80b405602a004a2a07202d01580a8012c8054026012004401200500180097b03201500980480025dc0c805402601200097503201500980480025b40c805402601200095d03201500980480025640c805402601200092b032015009804800249c0c8054026012000925032015009804800246c0c805402601200091503201500980480024240c805402601200097b01100480140060025dc04401200500180097501100480140060025b4044012005001800969011004801400600257404401200500180094b01100480140060024ac044012005001800925011004801400600246c044012005001800915011004801400600242404401200500180092d07301d80dc068033811804d1d07301d80dc068033811804db40cc03d01b00bc05c02d814009a04a00d00323a0da03d01780b805b025006a5a0cc03601700a004d0250032e20cc03601700a004d0250032c20cc03601700a004d02500323a0cc03601700a004d0250032fe0cc03601700a004d0250032220c803401600a004902300222208a02500a803400e006002e22086023009802c00e004001e2310241a00508143df06503180940468103df065012bde1d082f807def0e8417803ce806ee0b801c6ec34d05800c243111c1bc0dc02f017242111c1bc05ed3864a0a40126482fb05000826b12b41dc06eb5057f04c0062d302600315f8aaa09200976a39f83c81e007203874107903c00e4070ed474107901cbb41cfc1e4072,0x12da1290124611d71168111e10d4108a10400fd10f870f3d0ef30ea90e5f0e150dcb0d810d370ced0ca30c590c0f0bc50b7b0b310ae70a9d0a530a0909bf0975092b08e1087d08190782071e06ba065605f2058e052a04c6046203fe03cc0380034e031d02ec02bb028a023e020c01db01aa01780146012100ef00a3006400320000) else (0x8003f81dc0e4070037c1ac0d0067033018e0c103801a80cc06403001780ac05401700880250007e83c81dc0e006f834019e0cc06082800e0060017007a5811c08003f81e40d006082800fe06e032018009e04101800b403a0110074b80fe06e02080c005e0260074b02380fe06081fc0f806e03201800bc05c028013c09a04101800b403a011007002c0092c08e04442000fe070034018207f03e01c00c806002f013c09a04101800b403e01d008803a5811c08003f81e40d006082800fe064030013c09804101800b403a0110074001fa0f207203801be0d4068033c1900c104901c00c002e00f4001dc0e506801c25811c07f032818207f03e01c00dc06403001780b4050027813009204602080c005a01d00d804401c00a96047019407c03901c00dc06403001780b4050027813009204101800b403a01a008803ad812c03e01c00c804f026012c07803001680300170007903801be0d006782800c0054026012004401ebf04b023c11c07f03040fe07c03701900c005e0278130082030016807c03a01100700125811c07f037c18207f03e01c40c8060027810406002d00e804401d2c08e03f818207f03e01c40c806002f013c082030016807402200e0024b023810007f03c81c20d006082800fe070032018009e04101800b403a0110075f825811c08003f81e40e407083401980c706082800fe07003301900c0056027811c08203001680740237e09604701fc0c103f81f00dc06a03301900c005e02b013c08e04101800b403a01b00880180092c08e03f819c0c103f81f00e006403001780a004f026010406002d00e804401d0007903841be0d405001900b4054027813009002200f805c02400a0024702000fe07903781a00c105001fc0c8060027810406002d00e8046000e5070034018207003000bb8e12d03901900a8050027813405a02200e804801e00c005001800955425a11c08003f41e40e106f03401820a0030014009e04101700b404001e00e803c0195c08e03f81e40e006f030414008e03f81f00e206e03201800bc04f024810406002e016808803c01d00d0047c81c80e006f035419e0c105002380e0060017007a5811c07f03801bc0c105002000fe07c03701a80cc064030016809e049023010406002d00e806c02200ebf04b823c11c07f03c81c80e0067830410007f03e01b80d406603201800b404f026010406002d014008803a01a008803afc12e09604782380fe07003781aa0cf06082800fe07c032018009e04101800b403a01b0088038009888b4e0e006f030414009a047018005c02200f4001fa0f207203841bc0d00660280124060de050026812608e00f5f81fc0c103f81cc0dc05e020dd22d3838013c060011007b11169c1c00ae03000b80457e09604701fc0c104001fc0f807603701800bc04f02080c005a01d00880123811107f01fc0e206402d813c082030016808803a0110024b023807c03801900c005401e00c005a02000e803000b2e03f81b808203001780a801d2c08e04441fc07f03e01b80c005e0278134082030016807c03a01b00880380092c08e03f819e0c103f81f00dc06403001780a004f026810406002f01680ac03a01b00880380092e08003f41e40e407083781a80d0064830414009a03f81c00c004f02080c005a01e0074b02380fe06081fc0f806e03201800ae050027812808203001680ac03a0110070012e8038013c060011007b6c19e0aa04f823011600ae0067830414009303000b803dd08e2e0a3035019a000f207883801a00cf06082f815e0aa04901c00c002e00f7203501980c805a02b0150044012e406a03301900a804c0240088009c80d4066032008802400a0030012da07203501980c8022ae81c80d4066032008a4a07203501980c8022,0x2a84295d289e27ab2747262d250624132347230a21bc20a21ffd1f581e3e1d651c7f1b7f1a3118fd17fd1717163e15da150113e5128a11e610980f160dd50d3b0cb00c670c030baa0b510a5e099f08ed088907890655053b042e03e2038c032902ea022b01bc014d00de0094004a0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1271 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<4501 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i else 0x14000401180415082000000000000000000010451405000000000400400040000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4502 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4502 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4502 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4502 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4502 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4502 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4502 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4502 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4502 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4502 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4502 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4502 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4502 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4502 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4502 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<4502 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<4502 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<4502 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<4502 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 55, refAt (1216+i.val)<4502 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1271) : refAt i<4502 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<4502, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1271) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4502, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1271
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x92d8431824b61152092d844f824b60e36092d844b824b606aa092d806a824b6012a092d8278824b611ca092d82c2824b60d8e092d844a8242211f70879047dc219411f708cf047dc231c11f70703047dc159411f7087b047dc20d411f708d9047dc241411f70841047dc218c11f708a9047dc1c6c11f707a1047dc172411f705c50399421061172084183178230a0e37089f038dc1c6c1083089704ca41e860afa07a181aa81e8601aa07a1804a81e8609e207a182c2825ba0e370777038dc22840e370281038dc095c0e370311030cc1b340f4104f1806a81eba098708790261c15f40987005b0261c0d24098701550261c035c0987084b0261c00fc098700510261c163c0987003b0261c160c098706c70261c20ac098705b90261c124c098703e30261c1ccc098709090261c159c098708950261c1594098708e50261c225c0987089f0261c22a4098708630261c22e40987062f046140b56105e02d5837080b5605de02d5842980b5605ba02d5826180b5609e202d5831980b560d1202d5834980b560d2a02d5835f80b56118a02d5836f80b5610c602d5839080b5604b202d5845480b560cc602d5844f80b5605aa0619844b8186611320619847281866000e090a8278c214c09e309af0278c1e4409e3062704cc4130e10a604c384608130e0ac204c384588130e114a04c3844d8130e05de04c3816e8130e0dc204c384178130e0afa04c3802d8130e069204c380aa8130e01ae04c384258130e007e04c380288130e0b1e04c3801d8130e0b0604c383638130e105604c38261813c6108204f18278818660712085c8261c16e4098706890261c1a4c098706950261c1acc098706bf0261c239c098706df0261c2354098707210261c0964098702d50261c2424098704c3030cc001c121904f18429813c60dc204f184d7813c60f2204f1830c813c607ca04f18390813c60c9604f1839180c5a07fb082d01fec031407fb000f01fec016c07fb033d01fec1ed407fb078501fec270c07fb036b01fec0ff409e3008f0278c07b409e301a10278c1b0c09e3057d0278c210c09e3001d0278c1bb409e300150278c26ac09e304f1038dc0dec0e3701fd038dc1d7c0e370199038dc16c40e37017d038dc20bc0e3703c1038dc20c4077d04f181fe813c603da04f184e1813c606d604f18047813c6001e04f1802d813c6067a04f183da813c60d8604f182be813c6108604f1800e813c60dda04f184d5813c6002e04f18008813c6002a04f1819d813c60e7604f18062813c60f0a04f18416813c609e2071b84e081c6e0782071b81ae81c6e13d6071b842e81c6e0712071b835781c6e137e071b833881c6e1196071b823e81c6e086e071b825281c6e10f6071b814081c6e04ae071b837781c6a0783001501e0c27840783043701e0c1244078303c1047dc1c94077d04f18008813c6002a04f18376813c6001e04f18372813c6106204f1842e813c6062a04f181c4813c6070e04f18358813c60d5e04f18338813c6119604f18433813c6077e04f181ae813c6137e04f183c8813c6069604f18320813c60c8604f1814e813c605da04f18477813c60d2204f1833a813c6120a04f18180813c60cc604f1839081b7a077f085d01dfc0e24077f067101dfc1c3c077f06af01dfc005c077f001501dfc0cec077f036b01dfc2124077f097b01dfc0d9c077f02e901dfc198c077f03bf0278c0a040dd503fd84e180ff606d603fd800780ff600b603fd806280ff60f0a03fd83da80ff6105a03fd81c180ff606a603fd81a380ff6067a03fd83b380ff6139a03fd837a80ff6003203fd837680ff6002a03fd800880ff6002603fd849f80ff6128203fd84a180ff6128a03fd84f080ff60b2a03fd81fe813c606f604f180fe813c602fa04f18044813c6011604f180cc813c6033a04f180fa813c60d8604f184d5813c6134a04f1841e813c6009a04f18024813c60bbe04f183c4813c6010207c281fec016c07fb000f01fec20b407fb07b501fec031407fb078501fec270c07fb076701fec273407fb09e101fec0d7407fb001701fec004c07fb001101fec005407fb06ed01fec1bd407fb036b01fec27ac07fb085d01fec0e2407fb038701fec1ac407fb06af01fec19c407fb08cb01fec0c5407fb03fd0278c0bac09e3087b0278c0d9c09e3065b0278c25e409e307910278c17c409e3054b0278c13c411f70643047dc0a7411f708fb0496c0c34125b0257037840c560d0a0315834380c560d260315834a80c560d7e031584ee80c560dbe0315812b80c5207fb06e501fec273407fb082d01fec270c07fb001501fec005c07fb005b01fec003c07fb07b501fec031407fb078501fec1d9c07fb09e101fec0d7407fb09eb01fec217407fb038701fec043407fb038901fec19c407fb06af01fec1ac407fb001301fec004407fb001901fec1bd407fb079101fec272c07fb064101fec190c07fb02ed01fec0da407fb067501fec24b407fb066301fec0ddc07fb017b01fec1c8407fb098701fec1b7c07f909eb815d827ae106209ea84f0c005c13c3001504f0c1bd413c3074304f0c1bb413c3001904f0c0cec13c3084904f0c0d6c13c3070f04f0c217413c302bb04f0c20c413c3099104f0c242413c3089504f0c278413db01fd04f6c278c13db063504f6c125413db045504f6c137c13db08c104f6c239413db028104f6c158413db08b104f6c229413db09e904f6c18e413db07ad044e427a606f609e9819e827a602e209e98005827a6032e09e980ce8006a13c7087904f1c233c13c7072504f1c159413c709a904f1c22fc13c7089b04f1c158413c708b1045242786132209e184ee8278613d609e1831a8277a139b000f04e6c0314139b076704e6c270c139b036b04e6c016c139b078504e6c1ed4139b082d04e6c0e0c139b033d04e6c2744139b09a104e6c273413c3084304f0c007413c309e104f1c0d7413c709e304f4c27a413db037904f6c064c13db018d04f6c1c2413db09dd04f6c27ac13db085d04f6c0e2413db06af04f6c19c413d9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xff840b803fe025200ff8091803fe105e00ff816a803fe098600ff8082803fe10ba00ff81c4803fe070e00ff8358803fe0d5e00ff8076803fe01fe092d8080824b6062a092d84d5824b611fe092d847d824b60ace092d8432824b60aca092d82df824b60926092d81f1824b608a6092d8420824b610c6092d8454824b6113e092d844b824b611ca092d844a824b61212092d8363824b610c2092d8278824b60c3e092d8310824b609ba092d8140808aa11f70879047dc231c11f708d3047dc21ec11f702a104784041610f2010582d5804160afa01058082823ee020e08fb84d5823ee11f6092d82dd824b60b7e092d82dc824b60926092d8294824b607c6092d8399824b60ace092d82b2824b61082) (ReplayFast.packedGroup 2 0x20b02ef0082c0b74020b08530082c1b94020b08490082c1724020b033f0082c2344020b09af0082c1594106900ff8007803fe00b600ff819e803fe07fa00ff8027803fe0d8600ff82be803fe018a00ff8048803fe0ece00ff80f4803fe013e00ff802c803fe105a00ff8360803fe0b56))))
def a0 : List (Nat × Nat) := [(127,0x10007f03c81bc0d006082800fe064030013c082030016807402200e), (130,0x10007e83c81c20de06802800c806002a013c098048011004401e004), (394,0x8003f81ca0d006703040e006e), (479,0x7f03c81be0d40670304140072032015009e04c009004401e004), (480,0x8003f81fa0f2070037c1a00c105001fc0e4064030015009e04c02080c0040012008803c018004), (510,0x8e04001fc0f2068030414007f032018009e04101800b403a011), (609,0x4781c007f032018009e04c024010404401f00e804401c009), (632,0x12e03f813c08203001780b401c00b), (780,0x1dc0de05f02c015e0a004f823805c01e), (909,0x31003c41c00de067830414009203000b804401e), (976,0x9701fc0dc06402a013c09804802080c005e02d011004801c009), (1056,0x34e19cc098048), (1149,0xe846c5072038018e06603201800ac047), (1265,0x169c1e40e006f835019e092030015004401e), (1268,0x1000710370140092030014808002200c), (1269,0x2000fd079037c1a00cf0660304140070030013c05c01e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x107819f8041e07c2010784ef82172020300130080c0044020300150080c1bb4020300190080c20c40203085d0080c1ac40203070f0080c0404020f037b0083c07f4020f01990083c05dc020f09890083c16fc130d0101800a8040610620101842e80406071201018338804060e1e01018357804060d62010181c3804060dca0101800b80406002601018008804060dda0101818a804060166010182b480406132a010182dd804060b7e0101846680406130e010181728040606ea0101822d80406086a01018223804060d220101812b80406061e0101834e81bc2015b00ff0056c0dac015b000f0056c0314015b03fd0056c0244015b07670056c016c015b033d0056c013c015b06c30056c07a4015b00590056c20b4015b06c10056c16ac015b08170056c04a4015b01230056c20bc015b00b70056c26ac015b00ad0080c130c020301010083c16e4020f05250083c0f8c020f04530083c1b4c020f07250083c232c020f085d0083c21ec020f03890083c0e1c020f06b1005940406105e010184328040613aa010184638040610ba0101818a8040610f6010181c480406070e01018358802ca015b03fd0056c07a4015b00ff0056c0dac015b004f0056c003c015b005b0056c1b04015b00b70056c26ac015b01230056c0cf4015b06c30056c16ac015b082f0056c04a4015b08170056c0314015b00910056c1d9c015b082d0056c02b4020308310080c2174020303150080c0e24020303870080c1ac4020306af0080c19c4020300b30080c15a4020308d30080c159c020308650080c1594020305bb0080c2104020308cd0080c218c020302e50080c22a4020304350080c227c020308970474402ce11fe00b3846c802ce11e200b38482802ce0d4200b3834e802ce053a00b3818e802ce060e07908056c0ff4015b01e90056c03fc015b036b0056c013c015b000f0056c016c015b06c10056c02dc015b09ab0056c048c015b033d0056c1b0c015b05ab0056c20bc015b01290056c15f4015b00c50056c0244015b07670056c02cc015b009f0056c0164015b082d0056c0e0c015b03490056c035c015b084b0056c00fc015b003d0056c0144015b058f0056c00ec015b09c50056c160c015b01050056402de020e00b78080802de070e085c8056c02b4016f06bf005bc2774016f0315005bc0c4409c100ad82dc802b60b7a00ad8062802b60ece00ad82be802b606d600ad806b802b6069200ad8028802b60b0600ad84a9802b604fa00ad842e802b6071200ad8358802b60ce200ad84c3802b605d200ad83f6802b60cea00ad833e802b6108a00ad80f1802b605da00ad81be802b60f8200ad80d7802b60c8200ad80d6802b60f2200ad805b802b6004a00ad80568097e060e025f829c8097e05ae041a8056c1744015b05d30056c0e0c015b032f0056c0ccc015b025f0056c09dc015b00ad027e409f60df2027d8394809f607ca027d8390809f607a2027d81ee809f604fa07068082c2554020b03550082c064c020b00950082c1bdc020b09870082c1804020b08450082c0e04038500ff8007803fe00b600ff819e803fe07fa00ff8027803fe0d8600ff82be803fe018a00ff8048803fe0ece00ff80cf803fe03d200ff8416803fe01fe0105819d8041600320105836e804160dda010583a180416002a0105800b8041613560105808280c4e06ba031382ce80c4e062604df826f814ae06f6052b80fe814ae02fa0198826fc270409bf07cf026fc14ac09bf0495026fc115409bf09b9026fc137c125b02570496c2174125b02810496c1bbc125b03890496c1b3c0d2107cf847f81f3e0f2207cf83e681f3e10ba07cf81c481f3e070e07cf835881f3e0d5e07cf814e81f3e053607cf847881f3e10f608ca83e6c189c0f9b07cd03e7c22540f9f090903e7c0ed40f9f03ef03e7c19b407a507cd843c81f36119e07cd82b281f36117e07cd82b081f36116207cd845281f36113607cd84d481f36134e07cd833681f36094e07cd848281f3611ca07cd846c81f36112e07cd843d81f36113e07cd846381f36115207cd843281f36116e08628336c0a040cdb02570336c0c440c31031381ae80c4e06760313831380c4e0dc20313817780c4e0dca031384d780c4e06d20313816e80c4e0d260313834a80c4e0cc60313833680c4e07120313842e80c4e02220313849780c4e02fa0313835f80c4e0f9e0313836f80c4e050e07cc8082c0cec020b00150082c189c020b00170082c004c020b00110082c1bb4020b00190082c15f4020b092d0082c0dec020b01fd0082c1d7c020b01990082c16c4020b01770082c0414062708790189c2654062705bf0189c124c062705250189c114c062704dd0189c261c062702810189c0dc4062706b10189c05bc062706910189c2174062704c10189c0c4c0f3d010584178041606760105800a804160c4e0105800b804160dc2010581778041610a6010584d780416020a0999816e8266608ae09998270826660cc609998140826660cde074c8496c005c125b00150496c0cec125b092d04ccc27041333099904d6c124c135b052904d6c114c135b04dd04d6c095c135b028104d6c1864135b06ef04d6c0c3c0d210999800b82666125a099984e08266610f20999819d82666002a09998313826660afa099983a1826660dda099984ca826660e1e099980058266610ba099984dc82666119e0999816a826660aca0999845f826660ac20999845882666133209ad844a826b6121209ad81f7826b610a203d284ccc22941333089b04ccc2704133309a904ccc269c1333028104ccc2144133304a704ccc132c133306e903d642656105e0995842382656109209958432826560b92099582e281cca125b033b0496c0054125b06270496c005c125b06ed0496c15f4125b06e50496c214c125b09af0496c0b54125b06bf0496c2774125b03150496c0414125b031102704189e0c4e09ac816ac0d6c05ab000b016ac1e4405ab0693016ac1a5405ab06bf016ac277405ab06df016ac096405ab04bb016ac0c440629) (ReplayFast.packedGroup 3 0x35d0083c0c54020f08670083c1e44020f06410083c190c020f029d0083c0bb4020f08ef0083c0da4020f06750083c2414020f092f0083c198c020f03770083c1c840dbd010180098040600220101800a804060dda0101800c804060afa010180808041e10f201078083806be06f601af80fe806be0ebe01af80cc806be02ee01af82d8806be105e01af84ca806be0b7e01af81f1806be08a601af84c3806be0e4a01af835882172020f00170083c0054020f09c10083c041c035f036100d7c16e4035f03e300d7c114c035f06d300d7c1c94035f08cb00d7c2174035f087b00d7c0e24035f038700d7c1ac401650107800b8041e13820107843c8041e002a010784ca8041e0782010781ad8041e0e1e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xad0080c0064020306ed0080c0054020300170080c26ac020301010083c0d74020f01af0083c27ac020f03150083c2174020f03890083c0e1c020f06b10083c1abc020f06710083c0434020f08cb0083c041c04bf02eb012fc21ec04bf065b0059406be06f601af80fe806be02fa01988083c2174020f03890083c19c4020f03870083c1b94020f) (ReplayFast.packedGroup 1 0x15b082d0056c0314015b000f0056c016c015b033d0056c0ff4015b004f0056c07a4015b00910056c067c015b06c30056c1d9c015b00ff0056c0dac015b))))
def a1 : List (Nat × Nat) := [(86,0x4001fc0f2068030414007f032018009e04101800b403a011), (89,0x70308003f41e40e406a034018e07203801980c8047), (91,0x1bc0a204f), (130,0x5f825c0fe06081fc0f807203201780b404f02080f807403001780b4044012007002800c004), (215,0x17003f81c40dc050026810406002d), (362,0x8003f81a80d006603040e006e02480b8022009), (787,0xde050024c11c01e), (822,0x1e20de067830415e0a004f823805c01e), (998,0xaaa0f207203801bc0d4067830414008e03901c00c806002a00b804401e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xff8338803fe119600ff8331803fe06ce00ff833a803fe104a00ff8176803fe0d6600ff8388803fe0c8200ff8433803fe103a00ff83c8803fe0b7a00ff83da803fe120600ff8027803fe11de00ff8360803fe0d3a00ff8350803fe025200ff829d803fe060e031c8030c02b400c308dd0030c1c1400c3082d0030c031400c3000f0030c016c00c303470030c0cf400c30061007fc0d7401ff05a1007fc167401ff0123007fc007401ff0057007fc013c01ff008f007fc027401ff0121007fc067401ff0785007fc1d9c01ff00ff0172c152405cb05510172c21f405cb04af0172c14cc05cb07910172c240c05cb08d90172c21ec05cb08c70172c219405cb08b70172c218c05cb08a90172c227c05cb08970172c239405cb08950172c242405cb01170172c11a405cb02eb0172c217405cb02e50177c0dec05df017d0177c09f405df08f30177c1a2c05df08ef0177c061c05df01990177c066c05df00db0177c05bc05df020d0177c226405df07770177c228405df02550177c0a0405df06e9030c40b9606ba02e5829980b960a9202e583c880b9611ba02e582a880b96120602e5817580b9610ba02e5846b80b960ece02e5838280b96120e02e5838d80b96055602e48175c0e2405d706b10175c23bc05d7029d01c340b9611ba02e582a880b9611ae02e5848380b96120602e581ae80b960a6602e582a480b960f2202e5825780b960ece02e582d080b960e0a02e581c180b96048a02e5838d80b96050e02e5814680b9604ae02e5812c80b96099a02e5839380b96019202e5828d80b9605ae02e5847980b960d1602e5818080b96064a02e5847780b96065e02e5803180b9606d202e5817180b96013202e5833d80b9606a2075c816bc0d4c05af017b016bc01f40115011782ce8045e118e011784328045e116e011784318045e1152011784818045e06ba011783c88045e0b420117812f8045e022e02d780be80b5e057a02d780c280b5e030e02d7847980b5e0d1608ee815ec0dec057b025f015ec0d24057b0199015ec036c057b0053015ec0144057b003f015ec1d54057b0877015ec197c11950117846b8045e1206011784838045e022e02bd81bc80af6055602bd845080af604ae02bd812280af6062e02bd842e80af60c8603888155c063c055701910155c23cc0557068b04774045e012a011784508045e04ae011781228045e10ba0117808b80aae071202ab835880aae053a08ee8122c1c8c048b07a90122c0c64048b02f50122c0c040d2100ff8382803fe068e00ff8370803fe05de00ff8372803fe135e00ff81b4803fe05ba00ff8359803fe009600ff8331803fe068a00ff81b1803fe0cde00ff8412803fe007e00ff8022803fe08da00ff840d8148200c300ad0030c237400c307050030c20b400c300c50030c003c00c3005b0030c0cf400c300ff0030c152400c305310030c0fd400c305510030c12b400c303a10030c21f400c304af0030c14cc00c309030030c236400c3087b0030c231c00c308650030c22dc00c308170030c211c00c308730030c218c00c3001d0030c1c3c00c308a90030c015c00c300770030c023c00c3009d0030c048400c3019d0030c217400c3089f0030c225c00c308e50030c225400c309090030c040400c304690030c0184048b027d0122c23cc048b068b0122c0914055701870477409f61152027d81a9809f602ee027d8045809f60106027d8040809f600fa027d842f809f610de027d8450809f60446077a8122c0dec048b070f0122c2174048b035b0122c1a2c048b02ab0122c23bc048b00e90122c05b4048b01970122c036c048b020d0122c1ddc048b08a10122c0a04048b06e90122c08ac048b02bd0122c1884048b0673031d4083606aa020d83d880836012e020d80338083600f606c68030c11a400c307050030c0fd400c304ad0030c12bc00c308a90030c227c00c308970030c239400c308950030c242400c3070f0030c217400c308d70030c237400c305510030c240c00c305330030c0e8400c305490030c241c00c308510030c1c6c00c307230030c0c1c00c3031d0030c0c6400c303730030c0a1c00c302450030c133400c3000b0030c0184041b07270106c063c041b01910106c23cc041b068b04774018601b2006180678018601920061803a8018610de00618030808360d8e020d8430808360672020d810681f62020307050080c0fd4020304ad0080c12bc020305310080c14cc020308c70080c2194020308b70080c218c020308a90080c227c020308970080c2394020308950080c2424020308470080c1c3c0203085d0080c21cc020308dd0080c1544020309030080c0e8402030101013ec097c020f0107013ec061404fb0187013ec23cc04fb068b04774097e02a6025f80a78097e1196025f832f821da020f037b0083c0d24020f070f0083c2174020f00c50083c041c04bf08f3012fc1a2c04bf02ab012fc23bc04bf00e9012fc05b404bf011f012fc065c04bf00db012fc014c04bf0051012fc00fc04bf003b012fc1d5404bf097302d94041e06f6010781a98041e02ee010780458041e0336010783048041e0b52011e804ac0d24012b0355004ac034c012b0097004ac0254020f00530083c0144020f058b0083c161c0d8d0101846b8040611ba010182a880406120601018257804060742010182a480406120e01018428804060e46010181838040609ea0101818c80406063a0101806980406048a01018266804060e4e010180c780406032201018479804060d1608ee807fc237401ff0705007fc0d1c01ff033d007fc1b8401ff02ef007fc1b9401ff0853007fc0da401ff02dd007fc26bc01ff0663007fc1a1401ff0687007fc1a2401ff06b3007fc12c401ff0535007fc156401ff0363007fc19bc01ff0825007fc240c01ff06ab007fc15ac01ff0569007fc233c01ff0565007fc20d401ff08b9007fc049401ff0863007fc007401ff08a9007fc013c01ff089f007fc012c01ff0897007fc0d1401ff0045007fc00fc01ff08e9007fc206c10dd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x61841680186001e0061802d80186067a00618030803fe01fe010182a4804060a62010181fa804060aa2010182568040610fa01018257804060a66010184818040611b20101843d80406118e0101843280406116e0101840b8040610c60101800e8040611520101802b80406011e0101804e804060242010180ce80406113e0101844b8040611ca0101844a804061212010180808045e06ba0117808b80b960f2202e5823480b9605d602e5839282172020305310080c14cc020308c70080c2194020307050080c211c020301010172c1c3c05cb04690172c1c9410b900ff846e803fe0e0a00ff8416803fe018a00ff8007803fe00b600ff8372803fe0eca00ff842e803fe071200ff8358803fe0d5e) (ReplayFast.packedGroup 2 0x80c1c14020306e50080c0404022f046d008bc13e4022f06b5008bc201c022f0281008bc1b84022f02dd008bc08ac022f066f0331404060dca010183828040601fe010183b2804060d6a0101842e8040608c2010183578207201ff085304d740186015a0061846e801860e0a))))
def a2 : List (Nat × Nat) := [(48,0x4001fc0f20680304140064030013c082030016807402200e), (74,0x2aa04b823c06e02f010406002f010007c01c004), (127,0x2000fd07903901c20de0680280124060), (128,0x10007f03f41e40e1068030414008e03f01900c004f01e00b804001e00e8044018004), (131,0x1d00e2e5540b8053825811e06683040e407102f01500a004f0260124082030016808003e01d0090038018004), (262,0xaa812e037019c07c03001780b401c004), (290,0x8003f41e40f107203501a00cf06482c0144070), (303,0x376017c09e01f), (318,0x32415502580de067830414009f03881ac0780300168078018004), (341,0x74038b81bc09e02f), (350,0xdd85540b8053823c0c103881b80d8050027810406002000f807401c004), (363,0x9601ac09a03c01800bc05a00c), (373,0x74038b871c19204f)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x38900a0c18540283068d031e40406001e010180628040600c2010181af8040600b60101819e80406003a01018047804060ece01018027804060f0a010183da8040603ce010180ce80406105a010181c18040602020141831b80506028203a382d080e8e05ca03a3835f80e8e058e03a3842e80e8e071203a381c380e8e01da03a3817680e8e0b8e03a3817780e8e135603a381b580e8e02aa03a3823580c4e0e3a0313842e80c4e070e031381c480c4e0d2e0313834a80c4e0d120313834280c4e0c660313816e80c4e0cbe0313815180c4e11a20313843080c4e0aca0313848480c4e0d5a0313844a80c4e10c60313847280c4e11520313844f8225a05bb085d016ec0e2405bb0383016ec198c05bb063d016ec0b74062706210189c187c062703330189c1a0c046102ef835f80bbe0d2a02ef834980bbe06f202ef80c980bbe063602ef812b813da05db085d0176c0e2405db03870176c03b405db06af0176c1ac405db05a10176c003c05db00c50176c016c05db033d0176c007405db008f0176c1d9c05db004f0176c1e1405db07b50176c204405db09870176c25e405db00f10176c05ec05db0139037e40b96031201ae80a0c003c028300c500a0c0d7c0283005b00a0c0cf40283001d00a0c023c0283076700a0c013c028307b500a0c0424028305ed00a0c17c4028303a300a0c050c0283070f00a0c2174028302bf00a04050e106a0143839b81592028303a300a0c0d7c0283000f00a0c016c0283033d00a0c0074028301e700a0c023c0283004f00a0c1d5c028302c700a0c1afc028301fd00a0c273c0283075b00a0c05540283035900a0c0344028300cd00a0c11ac0283022b00a0c142c0283051d00a0c086c0fa10109831b804260c660109800780426018a010981af8042600b60109819e80426003a01098047804260ece01098027804260f6a010980ce804260242010981a980426068e01098084805060ada014182bf805060b02014182cd8050613420141802680506009201418046805060112014181bd8050603fa014180c4805060bbe014183fa805060c0e0141816780506032e0141807b805060286014184c1805060562014182fe8050602a2014182d98047a0213000f0084c03140213035f0084c016c0213033d0084c00740213008f0084c1d9c0213004f0084c1e14021307b50084c04240283037b00a0c0b1c028309c700a0c21740283081100a0c05340283070f00a0c1bec10550109800780426018a0109802d80426067a0109800e80426011e010983b380426009e010983c2804260f6a010980ce804260d7e010980fe804260312010984e78042613460109839680426032e010980a88042601ee010980bb8042602da098a8080c01840203035f0080c003c0203005b0080c0cf40203001d0080c013c020307b50080c079c0203019d0080c02740203008f0080c20b4020303830080c1e8c0203085d0080c0e24020303870080c1abc0203070f0080c18fc020300ed0080c1e44020308bb0080c0d740203064f0080c0b84020302c90080c2194020307450080c21d4020308d30080c1594020305690080c2104020308630080c045c020301010084c198c021307610084c184c021307150084c271c0213063d0084c23fc021301fd0084c1a2c0213072d0084c05dc11ed0101800780406018a010183b3804060f6a010181c18040600b6010181b380406020201098084803da022f000f008bc016c022f033d008bc0074022f008f008bc013c022f036b008bc2744138d010982f8804260c1e01098062804260ece010983c280426068e010982bf804261342010980248042603fa010980c4804260fea010983ad804260fd6010980a080426019a07be8080c0d9c020307850080c0e0c020303470080c25bc020307fb0080c012c020303450080c0104020302db0080c0c9c10dd00f78007803de00b600f78062803de0f0a00f783da803de0efa00f784bd803de0afe07388030c20b400c303830030c031400c3000f0030c016c00c3033d0030c018401ef0385007bc0e2c01ef0859007bc216c01ef06c9007bc0e2401ef0387007bc1ac401ef06af007bc1c3c01ef00f3007bc042401ef010b007bc03dc020300f90080c03ec020300ed0080c03f40203082f0080c211c0203001d0080c013c0203008f0080c079c020307b50080c1e14020307670080c1d44020308650080c20940203098b0080c20ac0203060f0080c1834020309a10080c07f403c90061841680186018a006180078018606a60061802d80186068e0061819e8018600c2010181b7804060bd2010182d2804060bce010182cc804060b3e010182d1804060ea201018417804060122010183c2804060202011780948045e1086011782ab8045e0a8e011783828045e09660117807f8045e0eca0117842e8045e0712011781c38045e0d5e011784078045e0ce2011780768045e0672011783318045e06ce09788080c003c0203005b0080c0314020300610080c1d44020300910080c1e140203008f0080c167c020305990080c20bc020305a30080c1694020305e90080c20b40203033d0080c00740203073b0080c1d04020300150080c0044020300170080c0404022f0879008bc128c022f03ed008bc233c022f0909008bc1594022f0895008bc2104022f08e5008bc218c022f0897008bc22a4113d0101836e80406067601018062804060122010183c2804060b3e010182cc80406105e010182d1804060bce010182d2804060bd2010184de8040610620101842e80406071201018357804060ce2010184bc8040606ce010183318040605d2010181ec80406050206ea8030c20b400c300c50030c003c00c3005b0030c02b400c307050030c237400c300610080c0cec020306f50080c1d0c020300150080c005c02030101008bc1524022f0531008bc0fd4022f0551008bc12b4022f04af008bc14cc022f0909008bc240c022f0895008bc2364022f08e5008bc21ec022f0897008bc231c022f089f008bc2194022f08a9008bc22dc10c5) (ReplayFast.packedGroup 3 0x89d008bc229c022f0255008bc0a040c31010180308040606be010184168040607060101806280406001e0101802d80406067a0101800e80406009e010180478040603ce010183da804060f0a010183b38040602020117832c8045e0cb60117831a8045e0c620117832e8045e0dc6011781b58045e056a011784e88045e05d20117842e8045e059e0117808b80e8e05da03a384d080e8e071203a381c380e8e0d5e03a3838780e8e0b8e03a384d580e8e01da03a3846a80e8e06f203a380c980e8e0ace03a3827380e8e0aca03a3812b80e8e050203a3846180e8e10c603a3845480e8e113e03a3844b80e8e028203a3847280e8e112a03a3848480e8e10c203a3831180e8e0c3e024e80a0c21740283))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3a383c280e8e076e03a381eb80e8e009e03a380cf80e8e050203a3836180e8e0e5a03a380cb80e8e0c3203a380bb80e8e0b6203a3812a80e8e131203a380b780f22022f08a5008bc226c022f0015008bc0cec022f0627008bc005c022f06f5008bc1d0c022f06ed008bc2124022f0909008bc27a4022f0895008bc2394022f08ed008bc225c022f) (ReplayFast.packedGroup 1 0x3a380fe80e8e0d1203a3800b80e8e002a03a3837680e8e0dea03a3819d80e8e018a03a3800780e8e00b603a3819e80e8e022e))))
def a3 : List (Nat × Nat) := [(48,0x8003f81e40d0050018009e04101800b403a011), (123,0x11c03e01c80c806002d015809804802080b403a011), (128,0x8003f81e40e106082800fe064030013c082030016807402200e), (132,0x1fc0e5070834418207f03e01c80c80600278130082030016807402200e), (139,0x31103b81bc0c1051028010007103201500a004f02600c0044020009004401e00c), (160,0x6b03381900a3), (161,0x1ca0d403501980c80540260120044004), (366,0x8003f41e80f207603981c20de06b035019c0c8050027c12401e), (370,0x17003f81c40a004f026810406002d), (374,0x19c0cc03f81c80c80500278134082030016807402200e), (375,0x80039418207f03981c00de04f), (393,0x10007e83c81ca0e106f035019c0a004f81680a802200f004800c004), (465,0xc440f007703941bc0c105001fc0e407103201500a004f026010406002d011007402200f)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9a303bf40c4e11fe0313843c80c4e119e031382b280c4e11760313842080c4e10ca0313843180c4e118e0313845480c4e10f60313844f80c4e11b20313848280c4e03fa031380c480c4e0e5a031380cb80c4e02ee0313847b80c4e0d160313834780c4e11e2031380b780c4e0bfe0313844c80c4e13ce0313845080c4e050207ac8174c003c05d300c50174c016c05d3033d0174c007405d3008f0174c1d9c05d3019d0174c013c05d303910174c119c05d309a30174c07f405d301890174c273c05d3072d0174c065c05d301510174c044c05d301770174c1dfc05d300f70174c05b4136d02c5800780b16018a02c583b380b1600b602c583c280b160f6a02c581c180b1602aa02c5806b80b16109602c5801e80b16068a02c5801f80b16058a02e982cd80ba60ff209d28162c233c058b05650162c22ec058b08410162c2194058b08630162c2324058b086f0162c0c9c05b5010180308040606be0101806280406001e010181a980406068e0101819e80406020202c5819d80b160dba02c5800880b16002602c5800b80b16058a02e9831c80ba60cb202e9832d80ba60c6a02e9831880ba60cba02e981b080ba60dc602e983cb80ba6056a02e9842e80ba6028202e9817480c4e059e031381c480c4e0d620313835780c4e0e1e0313818980f3e07a203cf827380f3e08f603cf81e780e8a07a3085d01e8c0e2407a3014101e8c095c07a3028101e8c1b3c07a3069101e8c18f407a3030d01e8c188c049d03bf832d80efe0cb203bf831c80efe0b9203bf81e780efe119a03bf812b80efe050203bf82b480efe0d9e08f081d1c21740747038701d1c0434074706af01d1c1ac40747038901d1c1b74074706f501d1c0cec0747035301d1c25e40747098701d1c26fc0747013901d1c0dd40747017b01d1c1fb40747069101d1c19340747008b01d1c24e4074702a501d1c0d440747034501d1c08240f1d0313800b80c4e0676031381e080c4e118a0313845e80c4e11fe0313843180c4e0aca0313845480c4e0ace0313845080c4e11a60313812b80c4e0502031382b480c4e0d9e08f08162c0404058b00170162c004c058b00110162c0054058b06f50162c1d0c058b033b0162c0184058b035f0162c20b4058b00c50162c003c058b02c50189c2174062703890189c1c3c0627063f0189c21c4062705610189c22c4062708a50189c226c062703a30189c0d74062707910189c1a240627071d0189c0f44062709090189c2254062703d70189c23b4062706b50189c1c74062709090189c2254062706890189c23b40627059d0189c2174062706f50189c0efc062705c7018940f5e0e3a03d7834b80f5e0d2a03d7834280f5e087203d7824080f5e050203c881e8c1c7407a3069701e8c1a5407a3068501e8c0edc07a303d701e8c0a04079103bf82ce80efe06ba03bf81c380efe021a03bf835780efe0d6203bf81c480efe0dba03bf837a80efe067603bf84bc80efe121203bf84df80efe130e03bf81b380efe027203bf844a80efe02f603bf83f680efe0cc603bf847680efe127203bf833980efe068a023081d1c01840747082d01d1c0404074702c501d1c21740747038901d1c18fc0747070f01d1c1abc074706b101d1c005c0747001501d1c0cec074703c101d1c23fc074703a301dfc18dc077f068501dfc1a1c077f069501dfc1a5c077f071d01dfc20d4077f08c501dfc1594077f086301dfc22a4077f08a101dfc0efc07a3045701e8c0a04079306b501e4c21740793038901e4c0b7407930673011540efe0dea03bf843a80efe119e03bf832f80efe0ad203bf846880efe0ad603bf82e480efe11f203bf82f9821220747010101d1c20b40747006101d1c0b140747085d01d1c1c3c074703c101d1c0e240747063f01d1c22ec074706af01d1c1ac40747038701d1c004c0747001101d1c0054074706f501d1c0e0c074700c501d1c003c0747079101d1c0b84074702c901d1c1d140747014101d1c0e8c077f03c901dfc07f4077f03bf01e8c16fc07a307b501e8c024407a3019f01e8c1d9c07a3072d01e8c05dc130d03bf80fe80efe10ba03bf838780efe078203bf835880efe0dea03bf806280efe001e03bf802d80efe077e03d182bd80f460f0a03d184c480f46033e03d180bb81cb20793090501e4c23640793056901e4c234c0793086501e4c0f94079306b5022d40e8e119603a3843380e8e078203a3800b80e8e002603a3800880e8e002a03a3837a80e8e067603a3806280e8e001e03a3831380e8e0cc603a381b380e8e01ee03a3804880e8e033e03a383b380e8e074603c980fe80f260e5a03c980bb80f26130e03c982df826220747090501d140f060dea03c182de80f060b9603c182fa821220747036701d1c189c074708d901d1c23bc0747056901d1c0a940747073301d1c1e3c0747086501d1c116c074704e501d1c089407470281011640b16002e02c5800980b16002202c5800a80b160dda02c5836e80b160dea02c5819d80b1606be02c581c180b16018a02c5800780b1606a602c5802d80b16068e02c5819e80b16058202c5816280e8e057e03a3815b80e8e022203a3816380e8e0f4603a383b780e8e03fa03a381e080e8e074603c982ca80f260b3a03c9817280f2602fa03c980ce80f2603ea03c980cf80f26034203c9804480f26011603c9849980f260d8603c984d280f260f0a03c9809c80f260fce03c9849f80f26128203c984a180f26128a03c9804080f26107a03c983e180132074701fd01d1c1a240747000f01d1c016c074708c101d1c1584074708b101d1c0e8c079305bd01e4c172c022d03c1834b80f060d2a03c181c180f06018a03c181a380f060ece03c1821c80f06090203c1804880f06050203c183bd80f060c3203c181a280f06051a03c1802580f0606d2032c81d1c23040747056101d1c22c40747068901d1c00540747033b01d1c189c074706f501d1c1d0c074703a301e0c16fc0783059701e0c2424078308c501e0c22540783086301e0c2394078308a901e0c227c112d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4f01e7c0404079f082d01e7c0e0c079f036301e7c0544079f066301e7c273c079f04ef01e7c1dec079f028101e7c1a0c079f061901e7c0a34065d0391843c80e46009e039183da80e46119e039182b280e46117e039182b080e46001e0391806280e46011e039183b380e4600b6039183c280e46013a039181c180e4606aa0391806a80e460326039183b880e4609e2039184cf80e460dee039181a880e46072203cf83c780f3e10be03cf819a80f3e121203cf84c380f3e112a03cf81b880f3e11ca03cf834880f3e112e03cf817f80f3e113e03cf8192822aa0723000f01c8c03140723008f01c8c1d9c0723004f01c8c264c0723020901c8c198c0723034501c8c088c0723036301c8c14640723) (ReplayFast.packedGroup 2 0x1ecc003c07b300c501ecc023c07b3076701ecc016c07b3004f01ecc1e1407b307b501ecc067407b301fd01ecc268c07b3072d01ecc05dc131503d7827780f5e0f9a03d7814080f5e10c203d7810c81d32079f006101e7c0ad4079f02b701e7c1d5c079f035f01e7c003c079f005b01e7c0cf4079f001d01e7c023c079f))))
def a4 : List (Nat × Nat) := [(128,0x4001fc0f2070830414007f032018009e04101800b403a011), (354,0xddc17e09604782380fe07e83781b80d4065032018207f03901900c004f026010406002d00f807402200e), (372,0x3f81e00e006f033c1820a004f01fc0f807203201800a004f026010406002d00f007402200e), (393,0x5c025c0f207803b81c80e006a032018209f04902380fe07203201800a8050027813009004101800b402200e), (456,0x4441fc0fd07903c01dc0ec07203801a80cf065028813e09204702300fe072032018009e04c02080c005e02d00e804401c004), (465,0x7903901b40ce066028812408c03901900a80500278134078030016808803a0120078030014006), (479,0x3a103c41aa0c7060827c11c066032015805c013), (480,0x1cc0c804f026012002200f), (484,0x8003f41e80f207603981c20d4067032017c0a004f824811c01e), (487,0x2000fe07903c01d80dc06a033c1820a004f82480fe064030015c09e04101800b805a01e00e804401c004), (488,0x3c81e20e406b03381900c1057827c11c02e), (491,0x1e40f007203801bc0d706a033c1820a004f82380e407003201800a802e011007800c004), (492,0x8883f81e007f03901c40cc06402b013c0820300168074022004)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1518440805461106015184888054600e201518027805460122015180cf805460d86015183b38054602a2015582df805560926015582298055609ba01558294805560502015580fe805560f5a0155839680556032e015582608055602ee015580b78261a02a3001700a8c005402a306f500a8c1d0c02a306ed00a8c0cec02a3087900a8c053402a301fd00a8c065c02a305b100a8c22ec02a3084900a8c219402a305c900a8c17140e6500718030801c60f4e00718002801c6002a0071800b801c60202007184c8801c6056a00718159801c6022a00718088801c605620071815b801c60dea007183a1801c60dda0071836e801c606760071843c801c606be00718416801c6070600718062801c6001e007181a9801c600b60071819e801c60f6a007183c2801c6119e00718484801c60aca0071844a801c6117e007182b0801c61162007180a6801c603fa00718449801c6121e00718445801c6122a00718444801c61246007180a8801c60696007182c8801c608fa0071821b801c60ece00718140801c6011e007180d0801c60c32007183d6801c60d86007180cb801c6052200718146801c60f4a0071823b801c600e20155848e8055612260155848d8221a02a3000f00a8c016c02a300c500a8c1e1402a307b500a8c005c02a3001300a8c004402a3001500a8c1bb402a306dd00a8c1bd402a3033b00a8c212402a3094b00a8c26c402a3034504dd40536094a07cc8002c0404000b08790002c0184000b035f0002c003c000b005b0002c0cf4000b001d0002c013c000b07b50002c0014029b085d00a6c0e24029b038700a6c1ac4029b06af00a6c1c3c029b063f00a6c22ec029b02d100a6c2194029b063700a6c23ec029b073300a6c171c11fd000580808001600c2000581af80016105a000581c180016068e0005819e80016056e00058002805360c66014d831b805360d26014d834a805360d2e014d81658053606f6014d818d80536051a014d8196805360dce014d81b4805360cf202e28002c0184000b02b50002c003c000b00c50002c0d7c000b005b0002c0cf4000b001d0002c023c000b07670002c013c000b07850002c1ed4000b019d0002c0274000b01010002c20b4000b03830002c0d4c000b03470002c21f4000b07a70002c0014029b05a100a6c0b94029b054b00a6c129c029b03f100a6c2414029b08d900a6c21ec029b08c700a6c2194029b08b700a6c218c029b08a900a6c227c029b089700a6c2394029b089500a6c2424029b006500a6c119c029b00f100a6c23cc029b068b00a6c23bc029b070900a6c044c029b08a100a6c1dec029b034500a6c012c029b05b700a6c16d4029b013900a6c022c029b087700a6c265c029b065f04654044e0e120113806a8083201e3033d0078c003c01e303530078c0d1c01e3035d0078c1e5c01e305a10078c031401e3005b0078c03c40227017b0089c1d240227008b0089c04e4022703510089c020c022708770089c264c10bd006582d080196001e0065806280196011e006583b38019600b600658027801960f0a006583da8019600ae006580aa8019601ae0065842580196007e006583fc82672000b00610002c1e9c000b02b50002c003c000b00c50002c0d7c000b005b0002c0cf4000b001d0002c023c000b07670002c013c000b07b50002c079c000b019d0002c0274000b00570002c0404000b08790002c20b4000b03830002c001400cb05c70032c170c00cb05ed0032c17c400cb039f0032c152c00cb07330032c273c00cb01fd0032c062400cb08650032c044c00cb01970032c211c00cb09b70032c05c4136900058030800160f4e000580808001610f2000581af80016001e0005802d80016067a0005800e80016009e000583da80016119e000582b280016033a0005804e80016105a000581a98001611fe00058002801960c5e00658322801960c8e00658324801961172006584398019610c6006584328019611520065846380196113e0065843d8019611b200658482801961206006580fe8019603120065839680196032e006580bb8019611ee00658345801960d1e00658478801960bfe006580b58019602de006584f38019610fe0065844c801961142006581358019604aa0065819080196047e0065818f80196069a07928002c0184000b07a70002c0ad4000b02b10002c1d5c000b035f0002c003c000b005b0002c0cf4000b001d0002c079c000b008f0002c013c000b00570002c0404000b08790002c20b4000b02cb0002c1944000b02c50002c189c000b082d0002c0e0c000b00610002c0d7c000b01010002c0ad4000b07a70002c21e4000b000f0002c016c000b033d0002c0074000b00570002c013c000b008f0002c079c000b02b10002c0b2c000b06510002c0b14000b02e90002c0adc000b07570002c1ed4000b019d0002c0274000b03130002c166c000b00050032c129c00cb09cf0032c0f8c00cb015101ec4001600c2000581af800160202000580078001600b60005819e80016003a0005804e80016033a00058027800160f6a000583ab80016056e000583d380016105a000581c180016056a0005843c8001600ae000580478001603ce000581588001605960005832880016058a00058174800160626000582cd800160caa0005832980016018a000583b3800160722000581e780016029a000581b88001601d2000583488001607ba000583318001607c6000582778001607ae0005814080016066a00058002801960e9a006583d6801960686006582658019600ca092681f1c1c2407c701fd01f1c05b4032d03dd81c180f7606ce03dd819180f760efe03dd81a280b6a029b059b00a6c0ba4029b087d00a6c003c029b00c500a6c016c029b033d00a6c0074029b008f00a6c1d9c029b004f00a6c1ed4029b012100a6c0d1c029b03d900a6c13bc029b090500a6c1dec029b08d900a6c23bc029b034500a6c21ec029b068b00a6c012c029b077f00a6c232c029b08f300a6c1774029b014d01eec0f5c07bb018d01eec03ac023d) (ReplayFast.packedGroup 4 0xe300610038c1e9c00e302b50038c001400e301110038c005c00e300130038c004400e300150038c1bd400e307430038c1bb400e306dd0038c0cec00e301010038c0d7c00e3082d0038c0e0c00e300c50038c003c00e303530038c016c00e303470038c0cf400e300710040c0d74010305950040c16740103014d0040c07f4010302e50040c05f40103019d0040c07d40103019f0040c0684010300890040c022c0103074b0040c24cc010306c30040c2694010307850040c04e4010307e70040c24fc010309410040c250c010309450040c020402a3083d00a8c1f0c009900718030801c60f4e00718002801c6002a0071800b801c60202007184c8801c6056e00718009801c6002200718376801c60dea0071819d801c610f2007181af801c6018a00718007801c606a60071802d801c6068e0071819e801c602a200718317801c606b6007183cb801c610e600718440801c6110600718488801c600e2016b8048805ae033e016b83b3805ae02aa016b82df805ae0926016b8229805ae09ba016b8294805ae0502016b80fe805ae0f5a016b8396805ae032e016b8260805ae02ee016b80b78261a02ab06f500aac212402ab086500aac172402ab05c503994054600c2015183d380546000a0151800a80546002e015180808054613220151815a80546056e0151800980546002201518376805460dea0151819d8054606be0151806280546001e0151802d80546067a015183c8805460caa))
def a5 : List (Nat × Nat) := [(2,0x8003f81e40d406082800fe064030013c082030016807402200e), (50,0x8883f80fe07c03901900c004f026810406002d00f807402200e), (56,0x2000fe07903901a80cf06082800fe072032018009e04101800b403a011), (120,0xdd8554096033c13e06b0278134082030016807402200e), (137,0xaa812e03f819c08203001780b401c004), (170,0x1bb8d360d4032015009e04c024008802200f), (497,0x17007801fc0e20670280124082030)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f8152801fe0272007f8077801fe11e6007f83c7801fe0e92007f819c80e8a00df082d0037c0e0c00df00610037c020400df03850037c001400df07050037c01fc00df085d0037c0e2400df063f0037c03d400df033b0037c005400df00170037c01bc029b068500a6c1a54029b069700a6c11b4029b04f900a6c0a040791006f807a801be0022006f8376801be0dea006f803f801be10ba006f81c4801be070e006f8076801be00c2006f831f801be0e1e006f8357801be0d62006f8416801be0706006f8040801be070a006f8002801be06be006f8062801be001e006f81a9801be00b6006f819e801be103e006f83c8801be0b7a006f82df801be093a006f824c801be0f6a006f8164801be130e006f84a6801be009e006f8048801be033e006f829d801be06ea006f80bb801be0d86006f8348801be0112006f80cd801be0332006f834e801be00de014d80ba805ca01eb0061007ac01fc01eb085d007ac0e2401eb063f007ac1c3c01eb08bb007ac0e1c01eb00ed007ac1abc01eb06b1007ac20b401eb0383007ac020401eb0385007ac001401eb08dd007ac1c1401eb035f007ac003c01eb005b007ac0cf401eb001d007ac013c01eb008f007ac1ed401eb0865007ac207c01eb0819007ac209401eb0637007ac1a1401eb0687007ac0e9401eb0903007ac0d9c01eb02cf007ac23d401eb0663007ac0dec01eb00f500a6c1d14029b083f00a6c0da40e91007f8416801fe0706007f8030801fe0102007f81c2801fe000a007f846e801fe0e0a007f81af801fe018a007f8007801fe06a6007f802d801fe068e007f819e801fe0582007f83ab801fe057e007f815b801fe0562007f8159801fe058e007f83d1801fe0f2e007f81c4801fe0d7e007f8342801fe0d0e007f8344801fe074a007f81fd801fe0962007f829a801fe0ab2007f8481801fe0d56007f82b5801fe0ad2007f8467801fe0aca007f8356801fe10c6007f8454801fe113e007f844b801fe11ca007f844a801fe1212007f83a1801fe0e82007f802b801fe009e007f8047801fe013a007f803f8053608da014d813e8053611ea014d80c380536029a014f81068053e06b2014f80678053e0192014f836a8053e0a1a014f82908053e043607d080a6c11b4029b069700a6c1a54029b038300a6c0d1c029b04f900a6c2084029b028100a6c0d14029b061900a6c012c029b028d00a6c0da40659007f846e801fe0ab2007f8481801fe074a007f8359801fe0d2e007f834a801fe0706007f8062801fe068e007f8079801fe09f2007f803f8053610be014d808080536029a014f80658053e0a42014f813b8053e048e014f81968053e0412014f81b48053e068a004a80a6c0d24029b075900a6c014c029b052100a6c0d14029b024701044040602a6010180a78209200ff04f9003fc1a5c00ff0695003fc1a2400ff0687003fc0e0c00ff00c5003fc0d4c00ff0347003fc0ce400ff003b003fc012c00ff0369003fc0ccc00ff032d003fc0a0c00ff0275003fc0a3400ff0521003fc094400ff007f0125403ce0d0e00f38342803ce0d7a00f38069803ce0e0200f38106823d20103035f0040c03140103000f0040c016c0103033d0040c0e2c010308590040c216c010306c90040c0e24010303870040c1c3c0103064f0040c0ac4010300f30040c03ec0103001d0040c18fc010300ed0040c0b3c0103004f0040c023c0103037b0040c1ed4010307850040c1d9c010307510040c268412dd000580308001606be0005841680016018a000580078001600b60005819e80016000a008182f4802060b4a008182cc802060b3e008182d1802060ea200818047802060122008180d0802060d820081839d802060e82008183c28020606760081837680206002a0081800880206002e008180388020610f200818293802060946008181f680206119e00818484802060aca0081844a802061082008184728020610c60081844b802061152089e8038c0dbc00e3035f0038c01c4010306590040c18d4010306310040c138c010304590040c1b8c010302b50040c0f44059d007182fc801c60bee007182d1801c60bce007182d2801c60bd2007181b7801c606be007183d1801c610ba007181c4801c60d5e0071831f801c612f2007183c8801c606ce00718170801c60592007183a2801c60336007181fb8198a000b00610002c0d7c000b033d0002c0404000b00050038c18e400e306350038c18c400e302cb0038c0b4400e3037b0038c1d5c00e302b50038c01c4010300150040c005c137100718030801c606be00718002801c60c6a00718080801c6067a00718318801c605a20071815a801c60eae00718165801c606f600718296801c6092a00718248801c607c2007181cd801c60cd20071832e801c60cce0071831c801c6105a007181c1801c6001e0071802d801c6003a0071802b801c6009e00718047801c6013a007180f3801c6136600718425801c608aa007184dc801c606aa0071806a801c60326007183b8801c609e20071837b801c60a2a0071813b801c604fe00718196801c6045a00718180801c6044600718348801c60f1e007181b8801c6066a09868002c0404000b00610002c0d7c000b033d0002c001400e3033b0038c005400e300170038c01c40103085d0040c0e24010303870040c1ac4010306af0040c1c3c0103063f0040c22ec010302cd0040c0b44010306370040c0d74010303c10040c23fc010308fb0040c2194010304530040c1374010303d10040c0a04010306710040c19cc045500718002801c6002e0071800a801c6067600718080801c600c2007181af801c6067a0071815a801c600e200818319802060c6e008182328020609da0081833680b2a00e300050038c1bb400e306dd0038c040400e308790038c018400e3035f0038c003c00e3005b0038c0cf400e307a70038c01c4010305c70040c16f4010305c30040c152c010309ab0040c1ccc010301fd0040c079c010301f50040c2194010301970040c1b0c010302e50040c16c4108d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4cd007ac083401eb026b007ac13d401eb0255011f403be00fe00ef812f803be057a00ef80be803be10e600ef80838211a00ff0185003fc061c00ff08f3003fc1a2c11dd006f8416801be0706006f8030801be0102006f81c2801be000a006f846e801be0e0a006f81af801be018a006f8007801be06a6006f802d801be068e006f819e801be00de007f831c801fe0cb2007f832d801fe0c6a007f8318801fe06c2007f824f801fe07d2007f824d801fe0a82007f8371801fe0f2e007f8481801fe056a007f846c801fe10ba007f82b4801fe0712007f81c3801fe0d62007f8357801fe0e1e007f8469801fe119a007f8076801fe1196007f82b3801fe10ce007f82b2801fe11de007f845e801fe0d16) (ReplayFast.packedGroup 2 0x7ac153c01eb03f5007ac1c1401eb04ad007ac12bc01eb08b7007ac218c01eb08a9007ac227c01eb0897007ac239401eb0895007ac242401eb0533007ac0e8401eb0549007ac0d7c01eb0353007ac1e4401eb0873007ac191c01eb0649007ac05f401eb019b007ac022401eb0199007ac1bfc01eb016f007ac0d3401eb00db007ac155401eb))))
def a6 : List (Nat × Nat) := [(2,0x10007f03c81820a003f818009e04101800b403a011), (55,0x10007f03c81c20a0032018009e04101800b403a011), (56,0xb804001fa0f207083441820a004802380dc065030013c06002e00f0048014006), (63,0x74038b81c40de04f), (64,0x3800d103e018009e04101800b403a011), (119,0x74038b9bb0d345540b8053825811e06081c80e2054028013c082030016808003e01d0090038018004), (121,0x7402aa071825c0e5027810406002f016807c01c004), (122,0x34d05c025c12c07f03c01c00d106603040fc06e033818008203c01800b401c00c), (128,0x36283f81e407e032017c09e01f)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85b007ac0e1401eb00f500a6c0534029f063f00a7c0c1c05a100818062802060f0a008181a3802060afe0081804080132029b037b00a6c1d9c029b035300a6c259c029b073700a6c20ac029b018100a6c1594029b033900a6c022c029b084100a6c0d44029b086300a6c22a4029b08a100a6c095c029b025300a6c18a4029b062303c74046610ba01198387804660d5e01198358804660ece011981a9804661316011984bd80466031a011982c0804660232014d83048023201eb0847007ac219401eb0733007ac15a401eb00f500a6c17c4029b09ab00a6c0de4029b018900a6c064c029b013900a6c23f4029b010700a6c0e64029b08a100a6c1cdc029b08a900a6c1594029b08410431404e611ee01398345823c2020f02570083c0c5c020f03190083c190c020f030703c8403d6131600f58059803d606f600f580bb81cb200e3082d0038c0e0c00e300050038c018400e3036d0038c052400e301270038c07fc00e3005b0038c003c00e3033d0038c007400e301610038c057400e3013d0038c04dc00e3015b0038c031400e3004f0038c1e1400e307b50038c079c00e3019d0038c027400e3008f0038c021c00e303850038c01c401eb02b1007ac0ad401eb07a7007ac03d4020f00ef0083c26ac020f075b0083c0624020f01930083c0d64020f00d10083c0334018100f58043803d6070a00f58007803d6018a00f583b3803d600b600f583c2803d60f6a00f581a9803d6068e00f582bf803d60b0200f58026803d6011a00f58044803d6068a00f58040803d606ee00f58303803d60f0600f581ca803d6030200f583bd803d6030600f5841d80e5a01df01270077c052401df036d0077c07fc01df033d0077c007401df01610077c056c01df008f0077c1d9c01df00ef007ac063401eb0709007ac262401eb012b04c5403be024e00ef80a4803be06da00ef80ff803be067a00ef800e803be02c200ef80ad803be03ce00ef80ce803be024200ef8047803be06a600ef8037803be0b5a00ef83a9803be025600ef83af803be023e00ef84b9803be12ee00ef84eb803be0b6600ef8304803be0c0a008a8043c0e2c010f08590043c0ae4071100718416801c6070600718002801c600c200718093801c600b6007180a4801c606da007180ff801c6001e0071819e801c6003a007180b0801c602b6007181b2801c602ba0071809e801c6026e007181b4801c6018a00718047801c60ece00718027801c60f0a007183da801c603ce007181a3801c600e2008784d58021e0eb6008781bc8021e0312008780c98021e06b2008780688021e019a0087838c8021e018200878043803be0afe00ef804080132018307190060c13ec0183046f0060c148c0183050f0060c1c940183020f0060c1f440183021b01154021e0be2008782f68021e0b86008781c18021e010e00c183c880306060e00c1842880306063200c1818e80306089a00c1826c80306090600c1826980306051a00c1839280306065e00c1819280306064e00c18348803060cc600c1834e803060d3600c1810d80b4a010f035b0043c1cdc010f05650043c2104010f08630043c22a4010f08a10043c095c010f02450043c18a4010f062b0129401c600c2007181b6801c6029200718093801c603fe0071802d801c6001e0071819e801c6003a007180b0801c602ba0071809e801c6026e007180ad801c6018a00718047801c60ece00718027801c60f0a007183da801c603ce007180ce801c606a6007181a3801c600e2008782b68021e0afe008782c08021e009a008780468021e0112008781bb8021e0c0e008780408021e0f06008780c08021e130a00878384801ca010303530040c16040103008d0040c0224010306070040c15b4010300d50040c0334010307bf0040c021c0f85007381a2801ce0306007384bb801ce008e007382eb801ce018208448038c049c00e301490038c0db400e301ff0038c0cf400e3001d0038c058400e3015b0038c023c00e307670038c01c400e7018d0039c1c2400e709890039c04ac1315007181b6801c6029200718093801c603fe0071819e801c6003a007180b0801c602ba007181b4801c602b6007180f3801c6024200718047801c600de007181ad801c60ea600718095801c60f220071808f801c612e6084c8037c1d9c00df01490037c07fc00df096d0037c25ec00df05d70037c1e0400df08450037c033400df03810037c1fb403850061809380186001e0061802d80186067a0061800e8018600ae006180a48018606920061806b801860eb207fe8002c20b4000b03830002c0314000b000f0002c016c000b033d0002c0184000b035f0002c0204000b03850002c001400df006f0038c1d4400e305470038c0fe400e3008f0038c068400e306c10038c1cec00e3033b0038c1bb400e300150038c004400e300170038401be105a006f81c1801be00c2006f8040801be070a006f8002801be11ba006f8037801ce0a9200738298801ce0aa200738299801ce10fa00738481801ce11b20073843d801ce118e00738432801ce00e600ef842e803be0e1e00ef8175822ea00e700610039c0d7c00e7082d0039c0e0c00e700810039c0e1400e700050039c01bc00e703a10039c0fd400e707050039c12b400e704af0039c14c400e705330039c152400e708dd0039c154400e709030039c236400e7087b0039c231c00e708650039c22dc00e708630039c22a400e7089f0039c225c00e708e50039c225400e709090039c1d0400e7019d0039c048400e7009d0039c023c00e700770039c015c00e707430039c21f400e700c50039c003c00e7005b0039c1d5c00e702b70039c0ad400e707a70039c153c00e7007f0039c03bc00e704690039c09f400e708f30039c1a2c00e708ef0039c03d400e7062f0039c194c00e706510039c22ec00e7016d0039c065c00e700db0039c037400e702010039c083400e705550039c13d400e702810039c186400e707ad0039c0a3400e704cd0039c0cb400e7000b0039c01cc020f031f0083c01740a05) (ReplayFast.packedGroup 3 0x8880a6c1c64029b079900a6c185c029b062500a6c23b4029b07250116403d60ece00f581a9803d60f8a00f580c08022a00e300050038c052400e301ff0038c049c00e3036d0038c20b400e303830038c031400e3000f0038c016c00e3033d0038c007400e3004f0038c023c00e301210038c058400e3019d0038c079c00e307b50038c1e1400e307670038c057400e301370038c04f400e300610038c01c401eb085d007ac0e2401eb0387007ac1ac401eb06af007ac1c3c01eb00ed007ac211c01eb0865007ac1ccc01eb0569007ac046401eb060f007ac17c401eb060d007ac1d6c01eb0715007ac04e401eb0359007ac020401eb01e5007ac035401eb0379007ac062401eb010b007ac23f401eb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x153844d8054e01ea015382f58054e0fda015380f28054e029a015380a78054e069a0153802f8054e02a2015381b48054e026e015381578054e12f2015381548054e06c6066280a8c0df402a300c500a8c003c02a3005b00a8c0d1c02a3073900a8c012c02a300ab00a8c1f0c02a305c100a8c06b402a3037f00d94053e06a6014f80468053e0c0e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x15380078054e018a015383b38054e12a6015384a78054e128e015384a28054e1286015380ff8054e0706015381a98054e068e0153819e8054e10a2015381838054e10d6) (ReplayFast.packedGroup 0 0x54e0e32))))))
def a7 : List (Nat × Nat) := [(2,0x4001fc0f2050018009e04101800b403a011), (48,0x7f01fc0f8061027810406002d00f807402200e), (55,0x5f82580fe06081fc0f807203701900c205a02c815009e04c02401040780300168048018004), (56,0x4001fc0f2072035014007f032013c082030016807402200e), (57,0x17e0b683f818207f03901b80bc05a02c815008202b00f006c02400a), (64,0x12c08e01fc0b404101f80c005a02000f0074018005), (67,0x70019e04f), (96,0x7903c01a80cf05f02800e607001d00d805c01e), (119,0x1fc0ca06081fc0f807203201840b4054027813008203c01800b40400120088038018004), (122,0xb604b02540ec03e01c00d406402600f007403001700b401800a), (131,0x4001fa0f107703901a80d0063830415e070), (140,0x29c12c06701fc0e406402f01680a80500278130078030016804801c00c), (156,0xe8470307201a80cc064), (166,0x1748b4e0f206a033c17c0ac050027012008e046808803c00c), (167,0x4b00d603c01800b404800c), (168,0x5e02ec11c08d02000ee07203401980b805802080e807003601a80b404a01e00e804802200a), (169,0x2d385f82f012c08e04001fc0fd07903c41a80d006783341820be05002380fe07203801b80d006403081780b0054026010407403801b00c005c02d014007803a012008802800c004)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14d80a680546056e0151815a805460f4e015183138054602a2016b82e4805ae0af6016b82e2805ae0f0a016b8027805ae03d2016b8048805ae02c6016b80cf805ae0d86016b80ae805ae02b6016b83c6805ae0f16016b809e805ae0b5e016b8068805ae02a6016b8423805ae12d6016b82f5805ae0fda016b80aa805ae03ca016b82b4805ae06fa016b846c805ae035a016b8482805ae0362075e80a8c1b2402a3038500a8c1bb402a306f500a8c049c02a301ff00a8c052402a3017100a8c0db402a300c500a8c003c02a3005b00a8c0cf402a3015100b5c013c02d701e900b5c024402d7016300b5c1b0c02d7015d00b5c056c02d7013700b5c04f402d705af00374054602220151800b80546002601518008805460dda0151837a80546024e015180ff805460292015180b88054606da0151806280546001e015181a98054600b60151819e8054602a2016b81ae805ae0b2a016b809e805ae02ba016b839c805ae02c2016b80b2805ae1262016b8361805ae0ece016b80bd805ae0f1a016b849f805ae1282016b84a2805ae128e016b841e805ae0f8a008c80a8c1bd402a3074300a8c242402a3089500a8c1b2402a3038500a8c005c02a3001300a8c004402a3001500a8c1bb402a3033b00a8c049c02a301ff00a8c052402a3017100a8c0db402a3000f00a8c016c02a3033d00a8c054402d7008f00b5c07b402d7016500b5c1b0c02d7015d00b5c056c02d7078d00b5c04dc02d705af00b5c25b402d7084900b5c25ec02d705f300b5c175c02d701e500b5c0e040385015180938054603fe015180a48054602e2015181b680546018a015180078054600b6015183b38054612de015180a8805ae02c2016b80ae805ae02b6016b809b805ae0256097880a8c049c02a301ff00a8c052402a3017100a8c003c02a300c500a8c1d9c02a3096f00a8c254c02a3094f00a8c251c02a3094500a8c250c02a3036d00a8c016c02a3033d00a8c1b0c02a3078d00a8c1e1c02a305b100a8c16bc02a3000b00a8c200402a3015b00a8c0d6402a300d100a8c036402a301bb00a8c068c02a3075f00a8c03d402a3090500a8c17ac02a307ed00a8c053c02a308d900a8c079402a3034d00a8c017c02a3056900a8c054402d708cf00b5c04dc02d7056500b5c25e402d708bf00b5c0d8c02d7056100b5c05ac02e708b100b9c229402e7016d00b9c18ac02e708e500b9c1eb41139017181b6805c600b6017182e7805c60f6a017180b180572029b08ff00a6c01c4029b06c900a6c0e14029b001700a6c004c029b001100a6c0054029b06ed00a6c1bd4029b033b00a6c0014029b014900a6c07fc029b012700a6c0db4029b082d00a6c0e0c029b00c500a6c003c029b005b00a6c0cf4029b014d00b8c172402e3033f00b8c15ec02e305c500b8c1e1402e3004f00b8c07a402e3009100b8c058c02e3019f00b8c1b0c02e3015d00b8c056c02e3033700b8c1e3402e3078b00b8c04f402e3036500b8c16bc02e3035900b8c034402e3084700b8c25ac02e3015500b8c15a402e308d900b8c054c02e305eb00b8c1fb402e308f100b8c079402e3037d00b8c06b402e301b100b8c1d7c02e3090500b8c05bc02e3079100b8c214402e303b300b8c0f3402e303cb00b8c1c9402e3022b00b8c086c0fa1016f814c805be05ea02a680a9c1bd402a7096d00a9c259c02a7096100a9c005c02a7001100a9c1bb402a7098900a9c03d402a7075f00a9c17ec02a701e500a9c0e040385014d8038805360d92014d81c2805360dda014d837a80536000a014d80a48053603fe014d80938053606da014d8416805360706014d806280536001e014d802d80536067a014d80a68054e009e015380f48054e0122015380b18054e0d86015380ae8054e02b60153809b8054e027a015382d7801ba029b007100a6c0444029b001700a6c004c029b001100a6c1bb4029b06f500a6c0014029b014900a6c07fc029b012700a6c0db4029b00c500a6c003c029b035300a6c016c029b033d00a6c053402a7035d00a9c165402a7013d00a9c057402a7073900a9c058402a7016500a9c24c402a706c300a9c1d9c02a7017b00a9c1e3402a7093f00a9c250402a7094500a9c251c02a7083d00a9c1f140119014d8038805360026014d8008805360dda014d837a80536000a014d80a48053603fe014d80938053606da014d8416805360706014d80078053600b6014d819e80536029a015380478054e03da015380b28054e0d86015380ae8054e02b6015383c68054e026e015382d78054e12da015384bd8054e1092015382eb8054e0be6015380f28054e070201c280a6c01c4029b001300a6c0044029b06f500a6c0014029b014900a6c07fc029b012700a6c0db4029b00c500a6c003c029b005b00a6c1d9c029b096f00a6c053402a7016100a9c057402a7015b00a9c04dc02a7012b04bc4053600e2014d837a805360026014d800880536001e014d8062805360ece014d84b78053606b6014d83c88053612a6014d84a780536128e014d84a2805361286014d836480536070a014d800b80536002a014d83a1805360dda014d819d80536000a014d80a48053603fe014d80938053606da014d8416805360706014d81a98053600b6014d81a380536067a014d8361805360b62014d82d7805360016014d83c6805360f0e014d80ad805361002014d80dd805360346014d81ac8053601a2014d806c805360ebe014d838c805361212014d844a8053602a6014d84828053611b2014d82b480536119e014d82b280536117e014d82b0805361162014d8452805361136014d80a6805be01ea016f82f5805be0fda016f80a7805be03ca016f81a6805be00be016f80a8805be06d2016f809b805be12f2016f81b1805be0cc6016f8154805be055e016f81bb805be0116016f81a8805be02d6016f80b6805be0dd2016f821e805be0fa2048c80b6c094402db024d00b6c095402db062900b6c227411c9016b8225805ae0fa204d6807ac1d9c01eb0353007ac1f1401eb00f500b5c0ddc0115) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6b100a8c1abc02a3070f00a8c205402a305c900a8c15ec02a3078500a8c013c02a301e900a8c024402a3016300a8c067c02a306c300a8c057402a3015b00a8c1e3402a3078b00a8c04f402a300d100a8c054c02a3084700a8c25ac02a307ed00a8c055402a301e500a8c15a402a3037d00a8c236402a308f100a8c06b402a302a100a8c0a7402a3069d00a8c1a8402a301b100a8c21d402a3079100a8c1d7c02a3056500a8c241402a3071700a8c210402a3025700a8c218c02a308a904504053600e2014d8009805360022014d800a805360dda014d837a805360676014d800280536024e014d80ff805360292014d80b88053606da014d8416805360706014d806280536001e014d802d80536067a) (ReplayFast.packedGroup 2 0xa6c23fc029b000500a6c049c029b01ff00a6c0524029b017100a6c0db4029b082d00a6c0e0c029b00c500a6c003c029b005b00a6c0cf4029b007100a6c1bd4029b06ed00a6c1b24029b001100a6c004c029b001700a6c0e14029b014d00a8c217402a3038900a8c0e1c02a3))))
def a8 : List (Nat × Nat) := [(122,0x5b025812a03e01c00d406402600f007403001700b401800a), (166,0x4001fc0f2072035014007f039019009e04101800b403a011), (169,0xbf05c02580fe04001fc0f807203501900bc05a02a013c09804801e00e806002d011004401e00c), (182,0x17e8b4e0ee06082f815e0aa04700b8050022), (183,0x78839c1b00d00678324110048), (184,0x8003081780aa05002080b403a011)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10b80078042e00b6010b819e8042e0d86010b83c68042e002e010b80388042e0c6a010b80938042e03fe010b80a48042e02e2010b81b68042e018a010b81a98042e0216011782ca8045e027a011780ae8045e02c6011780b28045e12620117839c8045e0ece011780bd8045e127e011784a08045e128a011784a38045e0f8a0117841e80232021700050085c07fc021701490085c003c0217005b0085c0cf4021706c30085c20b4021703830085c01bc021700130085c0044021707870085c1bb40217078d0085c1b24021703850085c01c4021706690085c199c021701270085c05c40217036d0085c042c022f0165008bc0574022f015b008bc04dc022f05af008bc2124022f097b008bc121c022f05d7008bc09dc022f01e5008bc0e040661010b80388042e0c6a010b84608042e0ac2010b84588042e114a010b832e8042e0e86010b84848042e112a010b80028042e0026010b83768042e0022010b80078042e00b6010b819e8042e0d86010b83c68042e066e010b83648042e070a010b800b8042e002a010b819d8042e0c72010b80938042e03fe010b80a48042e02e2010b81b68042e105a010b81c18042e018a010b81a98042e0ece010b84a38042e129e010b84248042e0b5e010b80058042e0b62010b80048042e02b6010b80b18042e0346010b84008042e0ebe010b81ac8042e01a2010b807a8042e06ea010b83f68042e01de010b81bb8042e0de6010b80458042e06a2010b80858045e0622016c8085c19ac021706650085c1124021704150085c1344021702150110403be0cd200ef832d803be0cce00ef81c1803be066600ef8196803be04ea03288037c049c00df01ff0037c052400df01710037c0db400df00c50037c003c00df005b0037c0cf400df001d0037c013c00df008f0037c048400df01610037c079c00df07850037c1d9c00df015d0037c056c00df016b0037c04dc00df013d0037c021c00df03850037c03bc00df038d0037c01bc0217018d0085c1c240217098b0085c04ac1311006f80a4801be023e006f82d3801ba00e300050038c052400e301ff0038c049c00e3000f0038c016c00e3033d0038c045c00e3060f0038c183400e3014d0038c007400e300710085c079c021703850085c07940217038b0085c216c0217010b01c3405360dea014c8038c045c00e300050038c052400e301270038c003c00e3005b0038c0cf400e3001d0038c01c402a301e700a8c26ac02a301890177405360c1a014d82e5805360c1e014d80a48053603fe014d80078053600b6014d819e805360dda014d8008805360026014d80f28053603ce014d83c381b0a022f0005008bc049c022f01ff008bc0524022f0171008bc0db4022f082d008bc0314022f000f008bc016c022f033d008bc0534022f0151008bc045c02e7016b00b9c15f402e705a100b9c1bd402e706d100b9c007c02e7013700b9c023c02e70121008c405ae10ba016b81c4805ae070e016b8076805ae0e1e016b8357805ae0d62016b8093805ae03fe016b80a4805ae02e2016b8007805ae00b6016b819e805ae102a016b8008805ae1022016b80278007202a3069700a8c1a5402a3014900a8c07fc02a3012700a8c0db402a3038300a8c031402a3000f00a8c016c02a3033d00a8c15dc02a3057300a8c15bc02a3078500a8c013c02a3016300a8c1b0c02a306c100a8c057402a306ed00a8c0da402a3078d00a8c0ccc02a3032d00a8c09d407bd011780438045e070a011780028045e024e011780ff8045e0292011780b88045e06da011784168045e0706011780628045e001e0117802d8045e067a0117808b80546009e015180f4805460122015180b1805460d86015183608054602ba015180ad805460afa0151837680546026e0151809e805460b5e006e808bc0534022f0005008bc049c022f01ff008bc0524022f0171008bc0db4022f082d008bc0314022f000f008bc0d4c022f005b008bc0cf4022f0151008bc045c02d7059500b5c04f402d7015d00b5c1ce402d7016100b5c059402d706c300b5c1b0402d7073b00b5c1d9c02d706ed00b5c004402d7001700b5c24fc02d7094100b5c251402d7094700b5c204c02d7078d00b5c20f402d705eb00b5c1f1401190117834b8045e0d2a011780938045e03fe011780a48045e02e2011781b68045e0706011780078045e00b60117819e8045e022e016b8047805ae02ca016b8361805ae0d82016b839d805ae02ba016b80ad805ae0dda016b8008805ae06d2016b82d7805ae0f1a016b8199805ae065a016b8424805ae04ea048a80a8c021c02a3038500a8c1a5c02a3069500a8c001402a3014900a8c07fc02a3012700a8c0db402a3082d00a8c0e0c02a300c500a8c003c02a3005b00a8c0d1c02a3057f00a8c1bd402a306d100a8c0e3c02a3004d00a8c018402a3036900a8c0d1402a3039300a8c0cb402a306bb00a8c1c9402a3028301164045e010e011781c28045e024e011780ff8045e0292011780b88045e06da011781c18045e018a011780078045e00b60117819e8045e022e015181bc805460312015183768054613ba0151800e805460562015180b08054601de0151809b80572022f000f008bc0314022f0767008bc18dc022f08c1008bc1584022f08b1008bc021c022f0385008bc1a54022f0693008bc1a24022f0633008bc049c022f01ff008bc0524022f0171008bc0db4022f005b008bc0cf4022f016b008bc1b0c022f06c1008bc0544022f0017008bc2124022f02b7008bc0ad4022f02cb008bc002c022f011700b9c0c6c02e7025700b9c09640975016b834b805ae0d2a016b80a4805ae03fe016b81b6805ae0706016b8062805ae02c2016b80f3805ae02ba016b80ad805ae06d2016b809b805ae06ca016b8199805ae065a016b8037805ae0702016b8145805ae04ea016b8098805ae03c6016b835c805ae019a051e80a8c052402a3012700a8c0db402a3033d00a8c1b0c02a306c100a8c005c02a3084900a8c0b5402a305b100a8c16bc02a3075f00a8c068c02b5) (ReplayFast.packedGroup 3 0x3328085c0014021701270085c07fc021701490085c05c40217036d0085c20b4021703830085c03140217000f0085c016c0217006f0085c0044021700130085c042c022f004f008bc023c022f0161008bc1e14022f0767008bc0574022f015b008bc04dc022f013d008bc25e4022f012b04244042e00e2010b80028042e0292010b80ff8042e024e010b80628042e001e010b802d8042e067a010b83618042e022e010b8085805aa022f0631008bc18d4022f065b008bc1964022f036d008bc1724022f05c5008bc1e14022f08d5008bc058c022f0567008bc0574022f015b008bc1594022f013d008bc16bc1179010b84168042e0706010b80028042e00de010b80888042e0026010b83768042e0022))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x117832c8045e000a011780a48045e03fe011780938045e06da011784168045e0706011780628045e001e011781a98045e00b60117819e8045e0afa011782c08045e0dea011783688045e003e011780308045e026e011780278045e011e011780b08045e03ce011780408045e0dae011780448045e02b6011782eb8045e06ee0117835b8045e0702) (ReplayFast.packedGroup 0 0x11783348045e0cba0117832d8045e0cce))))
def a9 : List (Nat × Nat) := [(55,0x1fc07f03e01c80c8061027810406002d00e804401c004), (56,0x10007f03c81a80a003f819009e04101800b403a011), (119,0x8003f81fa0f207603a81aa07a), (133,0x2000fe07902800fe072032013c0820300168074022004), (139,0x10007f03c81aa0a003f813c0820300168074022005), (166,0x3f80fe073030813c082030016807402200f), (181,0xce03f81c80c8061027810406002d00e8048022004)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x13d0065c059c019700cb00b4c18e402d3065900b4c196c02d3063500b4c18c402d308d900b4c15a402d3003100b4c233402d3056700b4c04ac02d30565045e4059e0022016780098059e109201678095825e2019700050065c0db4019701270065c016c0197000d0065c05840197015d0065c04f4019701370065c0da40197015b0065c003c019700c50065c023c019707670065c013c019707850065c0674019701210065c0274019700570065c05c4019700710065c2374019709030065c1c140197082d0065c0d1c0197033d0065c032c02cf035b00b3c1c3c02cf075300b3c16b402cf012b00b3c0e2c02cf085d00b3c25cc02cf082500b3c0e1402cf06b300b3c219402cf079100b3c22dc02cf086300b3c22a402cf016700b4c21dc02d3086700b4c235c02d3016900c1c0aac0307007f00c1c04b411410169808f805a6109a016983d3805a6032e090680b3c22a402cf090300b3c197c02cf08cb00b3c219c02cf08d700b3c031c02cf08a100b3c04b402cf037b00b3c01fc032d012d8483804b6058608508065c0d94019708dd0065c240c019707050065c25ec019703630065c1abc019705d50065c17640197012f0065c04b4019706630065c0e2c0197085d0065c0e14019700cb00b3c1a4c02cf069700b3c109c02cf055b00b3c09b4064100cb84238032e10ca00cb84638032e11b200cb84338032e0ad200cb84678032e0aca00cb84208032e10c600cb84548032e113e00cb844b8032e021600cb84728032e112a00cb84858032e121200cb80638032e114200cb83d58032e00aa00cb84748032e05ce00cb81408032e0ef600cb81158032e044a00cb810981e3a00ab0349002ac014400ab00550065c0d64019700cb00b3c0d1402cf003b00b3c21bc02cf085f00b3c0c9c02cf027700b3c091c04dd00c784548031e113e00c7844b8031e021600c784728031e112a00c781558031e023e00c781c68031a0217068d0085c1a3c0d5500c784548031e113e00c7844b8031e0d5200c784848031e012a00c784748031e05ce00c7805f8031e10de00c7806481caa017f0227005fc0c9c05b5000d80388003611ba000d8481800360e0a000d800280036024e000d83a080036001a00bf831c802fe0cb200bf832d802fe0c6a00bf8318802fe093e00bf81f4802fe093600bf846c802fe121200bf82b4802fe112a00bf8472802fe112e00bf844f802fe115200bf8431802fe006200bf82b3802fe0aca00bf8461802fe0b2a08b88018c234c006305c1046440036001e000d802d80036067a000d836180036000a000d80938003602e2000d80388003606da000d806280036001a003182e4800c60b8a003183c2800c6104a003180b1800c610ca003180ae800c602b60031809e800c60b5e08468006c0014001b01270006c003c001b005b0006c1b04001b033d0006c1b0c001b01710006c01c4001b08dd0006c240c001b036d0006c0034006301650018c05740063015b0018c042c0063013d0018c16bc006305ef0018c17cc006304b10018c211c006308650018c231c006308670018c23cc0063068b04774003600e2000d838280036000a000d8093800360e82000d848480036112a000d80078003600b6000d8360800360d92000d81c280036002e000d800880036002a000d8376800360676000d839d80036067a000d83618003602e2000d846e800361206000d8416800360706000d806280036068e000d83b3800361282000d84aa800360216000d80b48003602ce000d80b1800360346000d8006800c606d20031809b800c6027a003184bc800c61092003180a8800c606c600318357800c60016003182d8800c60012003181a2800c60cc60031842e800c6009a00318341800c60cfe003181a0800c60042003180b9800c602ea00318018802fe06ae00bf805f8031e018e018382218060e089e018383748209a02eb038300bac1a5402eb06970199400c611b2003182b4800c6119e003182b2800c6117e003182b0800c6116200318452800c61136003180a4800c6044e003080b9c1fb4038d00c781ac8031e018e01738115805ce02e601758336805d6032e01758214805d6042a051080b9c106402e70215026a402fe0ee600de8018c1c140063048f0018c136c006304bf0018c0a04006306e903d6400360022000d800780036018a000d83b380036128e000d84a2800361282000d849f80036002e000d819b8003606a6000d802d80036068e000d839c800360096000d81a28003602a2000d82ca80036107a000d804680036029e000d83e280036017e000d806f800360eea000d805c800360062000c80a8c1b2402a3038500a8c005c02a3001500a8c212402a3070f00a8c217402a3014d00a8c22c402a3056100a8c22fc02a308c100a8c159402a3063700a8c233c02a308d902b4405360e0a014d8452805361136014d80a4805360e4a014d83bd805361046014d845380536112e08e480a4c110c11d9011781c08071a021701270085c0db40217015d0085c056c0217013d0085c16bc109100718002801c6024e007181b6801c6105a007181c1801c6018a00718007801c600b60071819e801c603fe007180a4801c602e2007180388042e0bd2010b82d28042e0bce010b82f28042e0ea2010b80478042e03da010b80488042e02ca010b83618042e0d82010b839d8042e0f0a010b80ae8042e02b6010b83768042e0d92010b80088042e12aa010b809b8042e0f1a010b81c28042e12f2010b82eb8042e108a010b81c08070a00e300050038c052400e301ff0038c049c00e3036d0038c20b400e303830038c003c00e3005b0038c0cf400e300710085c19640217065b0085c18d4021706310085c045c0217010b00a6c171c029b05c300a6c053402a308d500a8c007402a3006100a8c159c02a3016100a8c079c02a3045d00a8c159402a3015d00a8c056c02a3075b00a8c04f402a300d100a8c22f402a3050700a8c1c3c02a3013300a8c04c402a3038b00a8c107402a3053f00a8c0e1402a3021500a8c09b40db5) (ReplayFast.packedGroup 4 0x266116e009984318026611520099800780266018a009980938026600b60099819e802660dba0099800e80266011e009983b380266009e009983c2802660f6a0099804e80266028a009980a580266028e009984818026606da009981a380266108e0099845d80266027a0099802580266068a0099804c8032e10ba00cb81c48032e070e00cb81758032e053600cb84338232a0133035d004cc227c01330897004cc1b7401330731004cc0dac01330903004cc0e0c01330087004cc043c01330385004cc1bf401330749004cc0ddc0133017d004cc262c013300990065c0b8c019706630065c21dc019708670065c235c0197010b0065c23cc019709070065c23a4019708e50065c0c2c019707a70065c1dec019708950065c0c64019708a10065c2424019702870065c0a340197020d0065c08bc0197032f0065c033c019700c90065c086c01970325045740266113e0099844b8026612060099832f802661196009984338026611ae009980858026611e6009984838026611d20099818580266064600998156802660f4e009983bd8026606320099817f8026611420099812c8026606a20099844c8026600c600988006c01c4001b08dd0006c240c001b00050006c049c001b036d0006c0314001b000f0006c016c001b01710006c00340197004f0065c023c019701610065c1e14019707670065c05740197015b0065c04dc0197))
def a10 : List (Nat × Nat) := [(6,0x4001fc0f205002000e406402f013c0820300168074022004), (24,0x3771b141b40d6), (42,0x1920aa811e07e836c1820af02f010404001f00e805801c004), (56,0x4001fc0f205001fc09e04101800b403a011), (76,0xed469a32504001fa0f2072035014009203901900c205f02781200820300168074022004), (95,0x7e83781b80db06502ec13e05a), (99,0xe80717324053825c11e07e83701b60cf06082480bc05a028013c08c04101800bc05a022010004801c004), (133,0x1d00e2e0a3), (139,0x5e80fc07c03d81c80d405a), (150,0x1da8e7e10007e83c819e0cd06082bc0e4070), (164,0x1748b4e0fe04f01f804401e), (166,0x6222d383f81e40d4067830414009a03f00b804401e), (168,0x7402d383f81e40d405002680fc06402a013c098022009004401e004), (179,0x7203201840b405902a013c098022009004401e004), (185,0xbd04b01f407e03e01ec0e405a01e00c005a00c), (186,0x10007e83e81ca0dc)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f0010c015c0043000d0010c080c0043036d0010c0314004303470010c0084005f08250017c25d4005f097b0017c2194005f013d0017c22dc005f08bb0017c057c005f07390017c012c005f08630017c0d94005f01350017c0d14005f08a90017c00bc025f089f0097c225c025f00c70097c0e2c025f085d0097c0e14025f00db0097c0144025f00630097c029c114100c781c48031e070e00c781758031e053600c784338232a014f07050053c0534014f08950053c1aa4014f08e90053c1c940ef5006380628018e001e006381aa8018e05ae006384c58018e03220063838f8018e0f62006383f78018e00ce09788010c0014004301270010c003c0043005b0010c0cf40043001d0010c013c004307b50010c01c4004308dd0010c240c004308d90010c15a4004308cf0010c15940043000d0010c08140043082d0010c1abc0043038b0010c2174004303850010c036c004300210031c018c014f013d0053c211c014f08410053c2194014f08630053c231c014f08a90053c219c014f08a10053c235c014f010b0053c241c014f012d0053c1e9c014f02570053c09140f210063806d8018e0e0a006381b18018e0cc6006380078018e00b60063819e8018e003a006380278018e0f6a0063846e8018e12060063846c8018e0ad2006384678018e0aca0063845f8018e0ac2006384588018e02c2006380478018e00ae006381028018e0406006381b68018e018a006381a98018e068e006380af8018e0e72006380258018e06ca006382ec8018e025e006381a08018e068a006380288018e029a0063844a8018e1216006383548018e008e006384548018e10c60063845b8018e1186006384328018e02d2006384638018e10ce0063846b8018e1202006384838018e11c2006383d38018e0e460063817c8018e04da006381228018e06420063818e8018e04ae0063818f8018e06ee0063825e8018e11460063802e80222008f089f0023c2284008f08970023c23a4008f02e703bd400860d5e002181c580086070a0021842e800860e0a002181b1800860cc60021809380086001e0021802d80086067a0021800e80086009e002183da8008602420021804e80086011e0021802b8008611ba0021848180086018a002181aa80086008e00218431800860042006381b48018e027a006384238018e10ca006384638018e10ce006380638018e0556006383628018e0dee09888010c003c004300c50010c2374004301270010c016c0043033d0010c00740043008f0010c02740043004f0010c1ed4004307050010c0d8c004306630010c1abc0043085d0010c011c004308630010c0e2c004303850010c0584004301210010c015c0043036d0010c0d1c0043015f0010c1ce40043004b0010c0d94004305d50010c17640043012f0010c01440041004781aa8011e12060047846c8011e0ad2004784678011e0aca0047845b8011e1082004784328011e05ae004784638011e10ce0047846b8011e0556004784798011e120e0047804b8011e0616004781918011e055a004781808011e06a202fe8010c0d04004308dd0010c1c14004308a90010c227c004308970010c029c004308670010c231c004308650010c211c004308bb0010c0b5c004301710010c05a4004308990010c0084008f01910023c018c0f61002181a2800860682002181a98008612fa002184bf8008600420047802e8011e011a004782c58011e00f2004680b8c242c02e3040d0472405a604d20169810380872019703510065c01e40197086f0065c09fc0197027701374029e06aa00a784818029e11ae00a780858029e018e00a781558029e120e00a7833c8029e0cee00a7837b8029e012e00a783918029e11e600a781a88029e060202fe8028c0d2400a1000d80388003611ba000d848180036000a000d80068029e028e00a780a28029e104a00a783598029e11b200a782b48029e014e00cb832c8032e0cb608cc8053c0014014f000d0053c0514014f00710053c051c014f08250053c159c014f05650053c22fc014f05610053c003c014f00c50053c049c014f005b0053c0cf4014f06dd0053c0074014f008f0053c1d9c014f004f0053c1e14014f07b50053c1acc014f01610053c0274014f00e10053c052c014f07310053c0dac014f08dd0053c240c014f07050053c20b4014f08650053c22dc014f08630053c22a4014f089f0053c225c014f00990053c0d6c014f070f0053c1e44014f038b0053c2174014f03850053c043c014f00a70065c0da4019700cb00b4c198c02d3087700b4c219c02d308d700b4c042c02d308e900b4c239402d3089500b4c242402d3015900b4c228402d307ab00b4c1ba402d3012d00b4c0a0402d307ad00b4c27a411310159804e8056601920159843780566019e015981a28056604460159842f8056600f609288067c09fc019f081b0067c08b4019f02190067c082c0f1d00cb83878032e071600cb81c28032e10ba00cb84548032e113e00cb844b8032e120600cb832f8032e055200cb84658032e10ce00cb846b8032e021600cb84748032e11ca00cb805f8032e112a00cb84378032e121200cb80648032e114200cb83d58032e0dd200cb80968032e050200cb84f48032e0f5a08988064c03240e5500a784128029e0d6600a781ad8029e0f2200a783da8029e10ca00a7845b8029e10c600a784548029e113e00a7844b8029e001e00a7802d8029e018a00a783c28029e12e200a783b38029e11ba00a784818029e0e0a00a781b68029e068e00a780ac8029e0e7200a780258029e06ca00a780998029e026200a781a08029e068a00a780108029e014e00cb83318032e10ee00cb84338032e11ae00cb80858032e120200cb84748032e11ca00cb84708032e121600cb81368032e042e021e8053c22a4014f089f0053c225c014f07670053c197c014f02a90053c0b7c014f08cb0053c0b6c014f08670053c0c8c014f03270053c042c014f08f30053c21bc014f08e90053c053c014f077b0053c029c019708a10065c032401bd) (ReplayFast.packedGroup 3 0xbe80c1c0d540307035300c1c022c0307009700c1c0ddc0307060300c1c06440307098500c0404d6088608e88097c0d54025f03490097c014c025f07590097c00ec025f00510097c0d14025f002b0097c00b4025f09490097c1b1c025f09090097c2254025f002f0097c218c025f08b70097c2194025f08c70097c219c025f02ab0097c1bdc025f05b3008f400be1152002f8437800be115a002f844f800be064e002f813b800be04f6002f8137800be112e002f831582392004300050010c049c0043000f0010c016c0043033d0010c00740043004f0010c1ed4004300710010c2374004309030010c2364004305690010c233c004305650010c22fc004305610010c22c4004301610010c02740043))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7050097c0d8c025f06630097c0b7c025f02a90097c2374025f09030097c0e0c025f00c50097c04bc030f018300c3c0d44030f007d00c3c01e4030f018500c3c218c030f08b700c3c2194030f08c700c3c219c030f08d700c3c23cc030f090700c3c0c2c030f032300c3c0c1405fd018584548061610de0185844f80616112e0185809a8061605ce) (ReplayFast.packedGroup 0 0x25f))))
def a11 : List (Nat × Nat) := [(6,0x2000fe0790280100072032013c0820300168074022004), (16,0x10007f03c81c80d405001c80c805e02d013c09004101800b404401d009004401c004), (23,0x6482d383f41b60c104d00e806c022), (35,0xc400db06783041440a004d00b804401e), (40,0x4780bc03e010007c02c00e), (49,0x12e09601c80c805e02d01580a804f026810407c03001780b404401d009004401c004), (83,0xc445d007f03c81a80cf06082bc14009a03f00b804401e), (99,0x1d0038e0e406481900ac04f), (100,0xaa812e037013c08203b01800bc05a004), (101,0x64807e83e818209f04d00bc05a02b), (103,0x3781ae0cf06082ec1440a004f826812401e), (151,0xa704b825811e07f03f41e40e406a033c19a0c103f01c80e006402f01680ae054028013c09804602080f806002f016808804001d0090038018004), (154,0xba00fe04f01f804401e), (172,0xc9055408883781ae0cf060828814009f04901b809e04a02080c005e02d00f0038018004), (180,0x6c03241820a90500264128018), (184,0xba00fe04c01f8044018), (193,0x12e09601f00e4070032013c09803e01e00c005e02d015008801c00c), (194,0x32403f81fa0dc06d833c19407e02d00e804401e)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x121001bc0584006f004b001bc1ce4006f015f001bc0d14006f0043001bc00fc006f0045001bc1784006f0341001bc216c006f0385001bc036c006f0135001bc00dc0237085d008dc046c0293038900a4c1ac40293070f00a4c03b40293082b00a4c261c0293035d03a4400de10b6003781c2800de006e0149843180526029201518236805460da6082080a4c22dc0293086500a4c231c0293085b00a4c0e140293036500a4c08140293020300a4c23740293090300a4c23640293086700a4c15a4029308d700a4c042c029308cf00a4c24040293090700a4c1594029308e100a4c1e9c0293072300a4c22fc0293056100a4c22c40293014d00a4c052402a3035b00a8c04cc02a3079100a8c242c02a3012d00a8c09b402a3021f00a8c085c089d01498461805261082014983178052605f20149837e8052606ee031c809ac216c026b0385009ac04bc026b06bd009ac0aac026b0191009ac063c026b0867009ac261c026b08c7009ac2194026b08b7009ac218c026b0037009ac2174026b011b009ac03b40711012f81aa804be0dee012f83d8804be023e012f838f804be0b120986801bc1c14006f08a9001bc21bc006f089f001bc09dc006f0897001bc04d4006f06d3001bc09fc006f00cf001bc18ac006f062d013940086000a0021809380086022a0021800680086040a002180388008611ba00218481800860e0a0021806280086001e0021802d80086004200378258800de0ece0037825a800de011e00378360800de067600378364800de002a0037800b800de070a00378220800de090a0037801b804be104a012f8432804be0256012f842e804be0e1e012f8063822ea025707250336400de06c600378357800de0cc60037842e800de05ce066c8010c0014004301270010c045400430021001bc00dc025700110095c004c12f1011581b68045600b6011582e7804560b9a011583da8045602c6015e801bc01c4006f0705001bc0084006f0743001bc2424006f0895001bc1b24006f0385001bc005c006f0015001bc0cec006f0005001bc0034006f0205001bc2374006f0903001bc20b4006f0363001bc16e4006f06af001bc198c006f085d001bc00dc022b035b008ac1654022b0151008ac1a0c022b067f008ac19ec022b0175008ac2364022b0791008ac15a4022b08cf008ac1594022b08bf008ac1584022b08b1008ac2294022b089b008ac0524022b01150095c22a4025708630095c22dc025708650095c231c025708670095c235c0257010b0095c04b4025708e50095c229c112d0115844f8045611420115844b804560cda0115825b82392006f0021001bc1abc006f085d001bc0454006f0111001bc01c4006f0705001bc0d8c006f0663001bc16e4006f0743001bc2424006f0895001bc0034006f06c9001bc0e14006f00dd001bc036c006f0013001bc0044006f0955001bc005c006f0015001bc2374006f0903001bc0014006f0127001bc20b4006f000f001bc0d4c006f005b001bc0d1c006f033d001bc2124006f035d001bc04f4006f0797001bc2204006f0883001bc2444006f0885001bc00dc0257014d0095c22c4025705610095c22fc025708710095c1594025706330095c233c025708d902b4400de06ba003781c1800de018a003781a3800de068a00378341800de0d020037833f800de0cf600378025800de012200378497800de02e6003781bb800de112200378197800de111e00378145800de050600378146800de111a0037848c800de122e0037848d800de11120037848f800de124200378491800de056609248010c00140043000d0010c080c004300710010c2374004309030010c1c14004301270010c20b4004303830010c03140043000f0010c016c0043033d0010c0074004300570010c013c004301610010c1ed400430021001bc1a14006f0687001bc1a4c006f0695001bc1a5c006f06b3001bc156c006f0735001bc1aac006f0825001bc0e14006f056b001bc0d8c006f06af001bc036c006f0569001bc198c006f085d001bc233c006f0565001bc1ab4006f0863001bc00bc006f046d001bc1aec006f02e7001bc00dc025703690095c05d40257032d0095c1a0c025702830116400de06da003781a3800de02be00378025800de06ca003781a2800de064200378142808b2004300050010c049c0043000f0010c016c0043033d0010c00740043004f0010c1ed40043009d0010c023c0043000d0010c0814004300710010c23740043082d0010c0e0c004300c50010c0084006f035b001bc1654006f070f001bc1e44006f038b001bc2174006f0385001bc036c006f00370095c2094025708650095c22dc025708630095c22a4025700e70095c22840257012d0095c235c025708670095c21dc0257065f04654039e030600e7803e8039e00f600e784c58039e12f200e780c88039e00ce07b0801bc0034006f0021001bc1c3c006f038b001bc0e14006f00dd001bc036c006f085d001bc0d6c006f0791001bc1654006f0005001bc049c006f000f001bc016c006f033d001bc0074006f004f001bc1ed4006f0071001bc2374006f0903001bc2364006f0569001bc233c006f0565001bc22fc006f0561001bc22c4006f0121001bc0274006f008f001bc00e4006f0057001bc0814006f0203001bc20b4006f012b001bc039c006f012f001bc00dc030f086300c3c22dc030f086500c3c231c030f086700c3c235c030f010b00c3c2404030f090700c3c04b4030f08e100c3c1e9c030f072300c3c0c1c030f08a700c3c0c74030f037300c3c0bec030f092b00c3c002c113100378382800de06c600378331800de11520037844f800de11420037844b800de005e00378053800de026a00378112800de0cfe00378140800de041e003783a6800de0cda003781a1800de096e00378374800de11ca003783c7800de0f5a00378109800de113200378485800de001600368017c0d24005f00530017c1d64005f003b0017c0144005f03450017c00ac005f002d0017c1b1c005f002f00c3c22541211) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x4380078010e00b6004381a38010e067a0043846c8010e0ad2004384678010e0aca0043845f8010e0ac2004384588010e029a004381a28010e0096004380278010e0122004380b18010e126e004383618010e02be004381c08010e0fda004382d78010e038a004384c38010e1092004381ab8010e06e2004381ae8010e125e004381148010e05c6004381bb8010e0c2e004381978010e11ca004383488010e0506004381468010e112e0043836c8229a006f0071001bc1c14006f0021001bc0d9c006f0663001bc0014006f0137001bc049c006f0115001bc0034006f08dd001bc240c006f036d001bc20b4006f00c5001bc003c006f005b001bc0d1c006f033d001bc0074006f004f001bc0274006f) (ReplayFast.packedGroup 2 0x10e006e004380888010e00e2004383828010e0e86004384848010e112a004380088010e0026004384aa8010e0d92004381c28010e002e0043800a8010e0676004380028010e00420043809b8010e06ce004380938010e022a0043846e8010e1206004381b68010e105a004381c18010e018a))))
def a12 : List (Nat × Nat) := [(16,0x10007f03c81a80a003901900bc05a027810406002d00e8048022004), (23,0x32404781fa0db06082480bc05701f008804001f00e804801c004), (27,0x2000fe0790350140072032017809e04101800b404401d009004401c004), (33,0x4001fc0f2072035019e0a003901900bc04f02080c005a02200e8048022004), (115,0x12e09601f00e407003201680ac054027813007c03c01800bc05a0220090038018004), (138,0x3081780aa05002080b403a011), (149,0x7903c41a80cf06082bc14009f049023805c01e), (151,0x53825c07203701900bc050027812808203e01800bc05a0220090038014004)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x42b0011c09b4004705410011c1564004704b90011c1c140047055d0011c1e9c004707230011c0c1c004700290011c0c640047002d0011c09640047021f0011c08740047021303ce40086074e00218382800860b96002182fa8008609720021845b8008610c60021845480086113e0021844b8008611ca0021844a8008612120021801b800860716002181c28008610ba002180108008a006f0389001bc0e1c006f070f001bc03b4006f08bb001bc0a7c10c10023845b8008e10c6002384548008e1142002382a08008e0ab20023825c8008e006e002381028008e0aba002380118010e0f4e0043812b8010e048a0790801bc1564006f04b9001bc22dc006f0863001bc22a4006f08a1001bc1ba4006f0705001bc1eac006f0541001bc0db4006f0347001bc056c006f015d001bc0d94006f0369001bc04f4006f0847001bc21cc006f035b001bc16bc006f0133001bc16b4006f0131001bc10ac006f055f001bc09b4006f0023001bc0dec006f0195001bc0ddc006f0029001bc00b4006f021f001bc0874006f0343001bc186c006f0051001bc1e74006f035903d6400b6068207948014c0e0c005302790014c0c7c0659002382a08008e0ab2002382ae8008e0f4e08508010c0d24004307050010c172c004305f50010c12e4004308a90010c227c004308970010c2394004308950010c2424004303a70010c18440043060b0010c0314004303550010c034c004300950010c014c004307590010c01440043018b0010c0d140043003b0010c21bc0043055d0010c1b1c004302770010c161c004300230010c00a40043009b0010c10ac004305130010c0d440043027b0010c098c004302730010c0a5c0043025b0010c0964004305050010c133c0043005d0010c02e4015d000d80388003611ba000d800280036105a000d806280036001e000d81a98003600b6000d81a380036067a000d848180036001a002182be800860afe002182c0800860dea002181ce80086074a0021838880086003e0021846c80086118e0021802780086011e002182b48008610ce0021839c80086009a00218046800860112002180a78008606d20021809b80086068a002181a88008606ee0021847980086104a00218464800860646002183578008610ba002181568008605fe0021815d80b6a001b00710006c2374001b09030006c0014001b00210006c051c001b01450006c2094001b06b30006c2364001b05690006c0034005b06590016c196c1199000d8002800360042000d80a28003600e2000d80a380036104a000d82b3800360aca000d845f800360ac2000d845880036001a002d8007800b600b6002d8062800b6024e002d819e800b60dba002d800e800b6009e002d83c2800b6011e002d83b3800b60066002d81c2800b601b6002d80ab800b6068e002d8025800b6068a002d83da800b60d66002d804e800b60296002d8102800b611ba002d8382800b6105a002d81c1800b610ca002d845b800b60132002d8431800b60b2a002d8387800b61152002d8073800b610ba002d844f800b61142002d844b8029a004300050010c0034004302050010c080c004300710010c2374004309030010c0084005b06390016c1964005b06310016c127c005b03e90016c126c005b05430016c14f4005b00330016c0e14005b002d001bc0cec006f0015001bc005c006f0463001bc13ac006f03d1001bc0a04006f0257001bc19b4006f0723001bc0ad4006f06ef001bc1bc4006f02f30348400b600e2002d8002800b6024e002d8416800b6001e002d802d800b6067a002d800e800b600ae002d8027800b6011e002d804e800b20067038b0019c21640067085b0019c0e24006703870019c1ac4006700f90019c03ec006700ed04c3400b6040a002d829e800b60406002d82a1800b60cd2002d8333800b60cb2002d831c800b60706002d8062800b606a6002d81a3800b601b6002d8016800ce0b820033809b800ce119600338025800ce10ce0033801f800ce008a00338019800de08c60037828b800de09d60037813b800de04fe0037812b800de065a0037814b800de06ee00378135800de04ce00378044800de098e0037802e813fa005b06390016c2364005b05690016c14f4005b049f0016c196c005b06590016c1c14005b03530016c21dc005b08cd0016c219c005b06af0016c2174005b07230016c00b4006f0463001bc00cc006f04eb001bc1eac006f0281001bc095c006f066d001bc0944006f02b5001bc0d44006f0319001bc0ddc011500338334800ce0cce003381c1800ce06aa00338155800ce0dee0033804b800ce11e60033803c800ce06020033828b800ce04ee032c8016c0144005b03430016c00b4006700270019c1424006704210019c09940db50021800280086024e0021808a80086001a002181028008600e20021846e8008612060021838280086018a002180078008600b600218010800ce0b92003382e2800ce07f6003383c2800ce07fe00338412800ce009e00338432800ce0d820033819d800ce0d920033800a800ce002e003381c2800ce077a003381ed800ce02560033842e800ce0e1e00338063822ea004300710010c1c14004300050010c049c0043036d0010c03140043000f0010c016c004303470010c0cf4004300210019c0d9c006701370019c198c006700370019c1d9c0067008f0019c0244006701650019c1b0c006706c10019c012c006707390019c057c0067033b0019c0054006703450019c00cc008704410021c102c008706d30021c085c046100378038800de0e0a00378010800de06ce00378331800de000a00378093800de022a00378006800de040a003781b6800de067a0037801b8010e0dda004383648010e070a004380218046e10ba011b81c48046e070e011b83878046e0536011b84248046e06ba011b83c88046e05a203148021c00dc008706c90021c0e14008700170021c00540087033b0021c00140087000d0021c0814008700710021c1c1400870043008dc1afc0237046d008dc04ac09f1) (ReplayFast.packedGroup 4 0x4703a70011c1c14004705cb0011c17d4004704b90011c22dc004708630011c22a40047089f0011c225c004708e50011c2254004709090011c00dc0047038b0011c0e140047085d0011c1504004705590011c18440047060b0011c0314004700230021c080c008702050021c03740087055f0021c1574008707a70021c1c8c008700430022c0da4008b013d0022c21cc008b03070022c0c64008b00290022c0964008b05050022c133c008b005d00574010e0972004382ac8010e0aba004383918010e0a82004383d38010e0abe0043845b8010e10c6004381b68010e018a004381a38010e0092004380258010e02be004381a08010e068a004381b28010e0086004583c880116117600458183801160b5e00458099801160632004582158011605220045812c80116043e0045810e801160426079c8021c1c8c008707a70021c0d4c008702f90021c09140087031d0021c0a44008703770021c0c840087008b0021c0cac0195002381d38008e0e0a002382e58008e0bea0023825c8008e116e002384318008e11520023844f8008e112e002384728008e112a002384848008e006e002381c58008e070a0023842e8008e06da002381a38008e02b6002380ae8008e06ca002381b48008e027a002384238008e10e6002381ad8008e0b5e002380998008e0b5a002380988008e0abe002380118010e06f6004380c58065a0047))
def a13 : List (Nat × Nat) := [(6,0x8003f81e40a0039019009e04101800b403a011), (16,0x69a0b8058026812e08f04001fc0fd079028012007e03981840bc050027810406002d010007c03a00e), (17,0xd341700b004d025811c08003f81fa0f2050027c12007e03981840bc050027810406002f016808003a00c), (20,0x4001fa0f907603701820b5), (22,0xd405a027012a092), (25,0x7000e40640278088024004), (27,0x69a2aa071c09e004)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x990069c02dc01a707b70069c025c01a701fb0069c06a403c100b9804c802e6120600b98482802e611b600b98391802e6027600b9818c802e606ee01d08058c18a40163062b0058c042c016309050058c02bc0163047f0058c08d4086500af81888094a014308c70050c02640143000f0050c0d4c014300a10057c08d4015f08790057c21ec015f08cf0057c1c0c015f08d90057c1594015f09050057c2104015f07230057c218c015f03190057c22a4015f03770057c2284015f008b0057c0d44131900a182e08028606c600a18007802860ece00a183c28028612ba00a184ad8028612b200a184ab80286013200a181a9802860e1a00a1847480286112e00a1844f80286115200a1843180286108200a182b280286119e00a182b48028610f200a1846c80286046e00a1839480286120a00a18391802860f5200a1818c8028606ee00a1804480286011600a18050802be0b1607c28050c003c014307850050c0d1c0143004b0050c0134014303690050c20dc0143083d0050c0bc4014300010050c0d940143064b0050c0b64014302fb02024009e001a0027814a8009e06be002780948009e01320027805b8009e0246002780928009e018a002780078009e00b60027819e8009e01ae002780108009e004e00a1842e80286071200a181c3802860d6200a183578028601da00a18029802860f6a00a1802c8028601c600a180278028603d200a1804880286109600a18028802860d8600a183b380286007600a1826180286013600a184c38028612a600a1811b8028603f600a180fc8028606ea00a183f680286092e00a1820f802860d2200a1842280286004a00a18351806b200a700fd0029c008400a700d70029c0d2400a701230029c049400a701290029c25ec00a7003f0029c1cbc00a700590029c024c00a70803041f4009e0042002780068009e052a002781af8009e02520027804c8009e016e002780918009e024a002781448009e018a002780078009e00b60027819e8009e0206002780218009e00a6002781c38009e0d86002780228009e004e00a182dc802860f6a00a1802c8028601c600a180f480286012200a183b380286098600a1811b80286013600a180fc8028609d200a1824b8028607ce00a1820f802860f5600a18374802860f5a00a1800381312013700d7004dc0d24013700df004dc1f0403c1002780078009e00b60027819e8009e00a6002783618009e00420027806b8009e001a0027814a8009e06be002780948009e01320027805b8009e0246002780928009e102e0027847f8009e10ca002784638009e004e009b802c8026a004f00210013c035c004f00c50013c003c004f005b0013c212c004f00510013c00fc004f003b0013c160c004f097b0013c25bc004f05db0013c009c014305ef0050c17cc014307670050c04e4014301ed0050c21ec014301df0050c0784014302370050c07240811009b840b8026e10ca009b84638026e06be009b80948026e0132009b805b8026e0246009b80928026e0126009b80f58026e00f2009b83db8026e03f60096804cc1a4c01330695004cc1b7c0d7d0097846d8025e1206009784338025e11ae009780858025e1202009784838025e11be009783918025e0f520097818c8025e05f2009781798025e0f220097818181a4200f301eb003cc024c00f30059003cc031400f3000f003cc078400f301e3003cc1fb400f307f103d940116016e004583808011200a700d70029c02dc00a701230029c015c00a7004f0029c023c00a701e70029c1edc13a5004581aa80116016e0045806b801160e26004584f3801160ee2004583d78011600420045809180116024a00458011801160b0a004582dd801160f6a004584c38011603d2004583008011603be004580f080116039201048021c035c008700b70021c048c008700a10021c027c008700a30021c07bc008707b704e94008e06aa0023838981e82004303490010c03140043000f0010c016c0043058f0010c1e1400430059039740036018a000d800780036000a000d80938003600e2000d83828003611ba000d8006800860bd2002182d2800860bce002182cc800860b3e002182d1800860bc6002182f2800860ea200218259800860a6e002181fc80086120600218047800860e820021848480086112a0021847280086112e0021844f80086115200218431800861082002182b280086119e002182b4800860ad600218477800860d1608f28006c01c4001b07050006c0014001b01270006c20b4001b00c50006c003c001b005b0006c0d1c001b033d0006c0034004305f50010c16f4004305c30010c172c004303a70010c12e4004305590010c1504004308190010c2194004308b70010c158c004308630010c1584004308a90010c22c40043089f0010c225c004308e50010c2254004309090010c1d0c004307410010c015c0043004f0010c023c0043009d0010c02c4004301610010c0674004300370010c0e2c0043085d0010c0e14004300210011c043c0047036b0011c1cc40047014b0011c11cc004700230021c2284008700a70021c1eac008706e90021c0a04008703450021c04ac008707ad0021c012c0087055d0021c133c0087013d0021c055c008709e904234008e013a002380ac8008e0192002383318008e10de002381138008e04fe0023840d8008e045a0023830e8008e0416078e8010c0e9c004307050010c172c004305f50010c12e4004308b70010c218c004308a90010c227c004308970010c2394004308950010c2424004300370010c0e2c004303850010c2174004305630010c1584004308b10010c1504004305590010c0db4004300c50010c0d1c004300210011c11cc004707250011c008c008708a10021c029c008707ab0021c1ba4008702810021c0d140087012b0021c08ac008707ad0021c18640087004b0021c01340087055d0021c0a440087013d0021c0d04008702050021c211c0087015b0021c0d6c008705af0021c04cc008703650021c10ac0087021d0021c084c0f39) (ReplayFast.packedGroup 3 0x1e3007cc07ec012d006d8007801b6018a006d83b3801b600b6006d83c2801b6001a006d814a801b606be006d8094801b60132006d840b801b610ca006d8463801b610ce006d8091801b6024a006d84ae801b6004e006d805b801b60512006d8069801b603e2006d80f7801b603ee006d8011801b60162006d8050801b60152006d846c801b61206006d846d801b603f2006d80368037a015305690054c21ec015308cf0054c08d4015305650054c23a4015308410054c225c015308630054c22a4113d006d83b3801b60132006d81a9801b61206006d8482801b611b6006d8391801b60382006d818c801b606ee006d8044801b603a6006d81a6801b600da00a980548017a01a7035f0069c04a401a7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6d814a801b606be006d8094801b60132006d840b801b610ca006d8463801b610ce006d8013801b6016e006d8091801b6024a006d8144801b600da00fb84bd803ee0fe200fb807c803ee03de00fb80fb803ee004600fb8058803ee015200fb846c803ee120600fb805c803ee03f208da807cc0d7c01f30129007cc026401f300b7007cc1edc01f3) (ReplayFast.packedGroup 0 0x6d8007801b6018a006d83b3801b600b6006d83c2801b6001a))))
def a14 : List (Nat × Nat) := [(6,0x2000fe079028009e04101800b403a011), (16,0x7f027810405a01f00e804c02200e), (17,0x9701fc0dc06402a013c09804802080f806002f016804801c009), (19,0x10007f03f01e40d406081fc0e406403001780a204f02080c005a01f00e804401c004), (33,0x25e0fe06783040fe06403001780a204f02080c005a01f00e804401c004), (34,0xe304b81fc0c103f81c80c805e028813c08203001780b403e01d0088038012004), (41,0x7f01fc0e406603201800ac054028813c08e04101800b403e01d008803800c004), (54,0x25811c08003f81f80f206a033c18207f03901900c005e02a014409e04101f00c005a01d0088038012004), (60,0x23e0fe04001fc0e406e02f015009804802080f806002d00e8048022004), (75,0xdda10007e03c81c80d4068033c16007c03c01c80e0064), (76,0x1000728340160070), (77,0x5f828011e07f02000fe06e02f015808203c018008804001f00e804801c009), (80,0x36284b023810007903501a00cf06082f81600a205081c80e0064030015c0a804c02400f007403001700b404001e00e8044012004), (84,0x3811bb41a80c105102840c0054026012004401e), (87,0x78833c17c0b005782a814c02e), (88,0x717079033c1820be058028c142072038018005c01e), (92,0x3a085f02000fc079034019e0b005102000f4072038016c07801d), (105,0x37685f825811c08003f81f80f206a033c16007f03901900bc057028813c08203e01800b403a011), (124,0x37685f825811c08003f81f80f206a033c16007f03d01c80c805e028813c08203e01800b403a011)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd380508034e0ace00d382b28034e108200d384318034e115200d3844f8034e112e00d380558034e01a600fd806a803f6114200fd8058803f601b200fd8474803f6105200fd811a814ba01a7089f0069c225c01a700f90069c1d9c01a705bf0069c0a2401a702950069c078c01a701e10069c1fb401a700d3007ec0364114100f982dc803e60b7600f9843b803e60cbe08ca806cc026401b308ff006cc219c01b300b1006cc23a401b3020f006cc08d401b3087b006cc14a401b306ef047b4034e0f5e00d384f38034e0b0a00d383008261a014305d10050c16e4014305cf0050c16ec014302950050c0264014308c70050c1ccc014300ab0050c15a4014308790050c2364014302350050c24140143045f0050c10d4014301cf0050c1c8c01430377018c4007e004e001f80068007e052a001f81af8007e0252001f804c8007e016e001f80918007e024a001f840b8007e11fe001f80628007e001e001f802d8007e10ca001f800f8028610ba00a181c480286070e00a18358802860d5e00a180768028611f600a1811a8028600d200a182bd80286077600a183c280286131200a180fc8028603d200a181ba80286037a00a180f18028601aa08088034c1c3400d308ff0034c25ec00d303670034c198c00d302a10034c0a8c00d308f10034c218400d305690034c242400d308cf0034c225400d305650034c238c00d308410034c225c00d308630034c22a4113d001f80068007e052a001f81af8007e0252001f804c8007e102e001f84328007e118e001f84338007e0246001f80928007e12c2001f80138007e016e001f81448007e11fe001f80628007e001e001f81a98007e00b6001f819e8007e0206001f80558007e003e00698071801a6009e0069804f801a603d200698048801a603ae00698361801a60ece00698050801a601aa00698068801a6019a00698058801a601520069846c801a6120600698482801a60e46006983d4801a60632006981b9801a606ee00698044801a60116006981a8801a600d200d384228034e00d600d3805c8034e12f600d383998034e0aee00d3843c8034e0f8a00d3811a8034e06ea00d381d98034e10ae06908035c06ac00d701a90035c23c400d702f3043f401a60122006983b3801a612c2006984af801a60fda006980ee801a61312006983e2801a606e2006982b8801a61276006981a7801a600d600688050c1d9c014300ab0050c0264014300df0050c0784014301e30050c1fb4014309890050c1804014301ab0050c069c014309e70050c025c014301c10050c06fc0143097b0050c15dc0143057303e54007e001a001f814a8007e06be001f80948007e102e001f84328007e118e001f80558007e0206001f804c8007e10ce001f80138007e016e001f80918007e024a001f81448007e051e001f847f8007e018a001f80078007e00b6001f819e8007e0f0a001f800f8028601ca00a180478028603da00a180ec802860d8600a180508034e01aa00d380688034e019a00d3806c8034e016200d3807d8034e015200d3846c8034e120600d384828034e11b600d383918034e01f200d383d48034e063200d384bd8034e01a600b8807dc231c01f705ef007dc17cc01f70139007dc15a401f7087b007dc1c0c01f70235007dc08dc01f7043b007dc10c401f70401007dc1c8c01f707ab007dc1eb401f700070216403e6052a00f98144803e6013200f98433803e601aa00f98058803e601b200f98066803e601a200f980f6803e6051e00f9847f803e6015200f9846c803e6120600f98482803e60e4600f983d4803e6063200f98069803e6108a00f980d5803e6035200f98478803e605e6087e8069c0dcc01a701b90069c0e0401a701dd0069c06f401a709890069c23dc01a703710069c0c0c01a706a70069c24f401a707910069c230401a7034f0069c0be401a705610069c094c01a7087f0069c06d401a708b10069c228401a701a50069c22ac01a708b50069c228c01a7025b013840286001e00a1802d80286018a00a183c280286015600a180f180286014200d383f8825ea015700990055c07ec015701f9004b4028612b600a1804c80286018a00a1802d8028601be00a180f08028603c600a180d580286035200a1804b80286038200a180de80286131200a182bc802860aea00a183e481f1a003f000f000fc016c003f00c5000fc1e14003f000d000fc0a54003f035f000fc04a4003f0099000fc205c003f0865000fc231c003f0867000fc048c003f0125000fc25ac003f0963000fc2584003f095d000fc2564003f0027000fc02dc003f0289000fc0d4c003f0347000fc0cf4003f0767000fc007c014300db0050c0354014300d10050c0334014300d90050c02c4014300a90050c2364014309030050c2414014308db0050c1c8c014307a90050c0c64014303730050c0ddc014300890050c022c0143034d0050c0214014306c30050c02840157097b0055c1fc40157013b0055c1f74015700b90055c01240157096f0055c1f14015701f70055c076c015708370055c0004015708450055c017c015700ab03ef4021606a60085800780216018a0085804c8021611b200858482802160e460085818c8021606ee00858045802160112008583d48021612060085846d8021601b2008580668021601aa0085806d8021600b6008583c28021612c20085847f80216036e008580ea8021603ce0085803680216108a008580e980216010a00d3805c825ea010b000f0042c016c010b00c50042c1e14010b09690042c256c010b05c10042c1f4c010b01a90042c020c010b07e903e3401b606a6006d81bb801b60116006d81a8801b606e6006d83b3801b6068e006d83f6801b603ba006d847b801b6010a006d8181801b60b16006d83c8801b60096006d817c801b60396006d80da821fa003f000f000fc016c003f00c5000fc1e14003f0817000fc2194003f08c7000fc048c003f0125000fc0034003f0295000fc0cf4003f006d000fc007c01a701e70069c034c01f300f9007dc1fc412f5) (ReplayFast.packedGroup 3 0x7bb006f4009e12f600278015825ba003f000d000fc0a54003f00c5000fc003c003f0353000fc016c003f0347000fc0cf4003f035f000fc04a4003f0125000fc048c003f00b7000fc0264003f0027000fc007c01a705cf0069c174401a707b50069c013c01a7009f0069c07a401a700910069c075c01a706c30069c1d9c01a700d3008dc217402370389008dc0e1c023706b1008dc03b40237010f008dc20a40237045f008dc08d40a5d010f807c8043e10ce010f82df8043e11fe010f809c8043e131e010f84c38043e10f6010f819c8043e046a010f83868043e101e045a807ec0d5401fb07af007ec1bdc130d00d3814a8034e013200d3807c8034e10ce00d383b38034e0ba200d382e78034e0512))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2b80f3800ae03aa002b8090800ae01c2002b802b800ae0692002b806b800ae1096002b83ac800ae007e002b83fc800ae005600d384e98034e03f200d3806f8034e0f7a07ba8015c015c0057005b0015c035c005703490015c1d64005701e70015c0754005701210015c023c0057004f0015c0384005700c50015c01940057013f0015c07e40057) (ReplayFast.packedGroup 0 0x2b8007800ae018a002b8047800ae0ece002b802d800ae009e002b83c2800ae0f6a))))
def a15 : List (Nat × Nat) := [(15,0x8003f81f80f206a03040fe07203201800bc051027810406002d00e804401c004), (19,0x3901900b4054026012004401f00b8048014004), (21,0x4441fc0fc06783040fe07203201800bc04f02080c005a01f00e804401c004), (52,0xf2072035018e09e03901980c805602a013009004700f004800c004), (53,0xed674238183c41d20e403f81dc0c8057), (54,0x1dace847030bc04b025411c07883b41d20e406a02000fe07d03d819007e03c01d00e006002e016808003a00c), (66,0x1c0c25811c08884001fc0fc07903501a00cf06082c014407f03901c00dc06402f015009804802080fc06002d00f0074022004), (80,0x1b142f810007e03c81a80d0067830414207f03901c00c806002a810407801e), (85,0xdda10007e03c81a80d006782c010207f03901c00c8041), (108,0x37697402000f2068033c1820be05802bc14207203801a80c806002a80b804401e), (124,0xdd8055), (125,0x74236283c81c80cf06082f81440a103801900c002e0118078022009), (126,0x12e03f81c80dc066032013c08203e01800bc05a022009003800c004), (135,0x71c1e40e406a03401820ac050827012007203801a80cc064030015409802200f003000c004)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b0041c03140107008f0041c1d9c0107004f0041c1e14010707b50041c079c010701d50041c04840107000d0041c0a24010702950041c23fc010703530041c0d1c010708670041c02c40107014b0041c0214010701490041c0d6c010707ed0041c1e44010708450041c0534010702350041c21ec010708d90041c240c010709050041c02e4010708db0041c1c8c010707a90041c0c64010701790041c01ac010706570041c022c010709730041c2134010700830075c047c01d700eb04bc40536026a014d844b80536029a01518374805460e46044a80a6c23fc029b014500a6c1584029b08bf00a6c1594029b08cf00a6c15a4029b08d900a6c240c029b090500a6c02e4029b07a900a6c2344029b006b00a6c197c10e9014b83d18052e0f4e014b843d8052e120a08d880a4c0a540293028900a4c03540293086700a4c02c4029300cd00a4c03440293000f00a4c03140293008f00a4c1d9c0293004f00a4c1ed4029308ff00a4c02140293035b00a4c1e440293014900a5c08d40297087b00a5c2364029708f700a5c24140297030b00a5c0c0c06310149809a80526112e014980a48052e0dd2014b83918112a029308ff00a4c05140293056100a4c22fc0293056500a4c233c0293056900a4c2364029308f700a4c241402930303018c40516113e014583868051611620145840280516116a01458453805160f560145812880516049e01458123805160476078e8042c003c010b00c50042c023c010b07670042c013c010b07b50042c0a54010b0085005440106001e0041802d80106067a0041800f80106003a0041801580106018a00418047801060ece00418027801060f6a0041807080106001a0041814a801060082014581ae805160292014580a28052e06f2014b80c98052e031a014b83848052e026200e880a4c0a54029301fb00a4c07e40293014700a4c0264029300ab00a4c1e44029308c700a4c2194029308b700a4c218c029308a900a4c227c0293089700a4c04d40293023500a4c12ac0293054d00a4c154c0293072300a4c0be40f510147815b8051e0262011a80a2c003c028b005b00a2c0cf4028b001f00a2c0074028b01e700a2c0754028b012100a2c0274028b008f00a2c013c028b00e100a2c015c028b000d00a2c0a24028b029500a2c0314028b00df00a2c078c028b07ed00a2c0514028f077100a3c0704028f08db00a3c1db4028f090300a3c08d4028f054500a3c0fcc028f054d00a3c21f4028f04f300a3c1ddc028f011b00a3c1bbc11e5014583f9805160f7a07ba8020c003c0083005b0020c0cf40083001f0020c00740083002b0020c03140083008f0020c1d9c0083004f0020c1ed4008300e10020c0034008302890020c0a540083004100a2c0de4028b019300a2c0634028b070900a2c04c4028b00e900a2c07e4028b010900a2c236c028b011b00a2c231c028b090300a2c2194028b08b700a2c218c028b08a900a2c227c028b08a100a2c225c028b013500a2c08d4028b020f00a2c1534028b087d00a2c1bbc11e500e983b3803a6130200e98144803a6052a00e981a9803a601be00e9807480516118e0145843280516116e014584318051611520145844f8051611420145844b80516026a0145811980516041e014583668051604a2014584728051606a20145848580516011a014583b1805160176014581a68017a026b08e9009ac238c026b08950354403a611fe00e9809c803a6051200e9814a803a610ce00e98074804d610f601358058804d610ca0135811a804d6116e01358474804d610c60135844b804d61152089e8098c1a4c026306950098c0c6c0d7d00e98144803a6052a00e9847f803a610ce00e9809c803a6016200e982b4803a610f600e98467803a60e0600e9811a803a6046e00e982b2803a611d200e9845f803a6112e00e982b0803a6116200e98452803a6114e00e9844d803a60f5600e98476803a60f5a00e98485803a60ec6089c8020c04c40083035b0020c003c0083005b0020c0cf40083001f0020c00740083002b0020c03140083008f0020c1d9c0083004f0020c1ed40083000d0020c0a54008301330020c07ec008301f90020c0424008308db0020c231c008309030020c1acc008308650020c046c008307910020c22dc008308630020c22a40083089f0020c225c008301450020c08d4008304ab0020c15340083087d0020c010401d305530074c1c8c01d307a90074c0dd401d302f30355401060266004180fc80106001e004180628010600b60041819e80106003a00418047801060ece00418027801060f0a004180f38010602420041804e80106001a0041814480106008200e9809a803a60b8200e98465803a60cc200e9809d803a6023e00e980748051e01d6014784e48051e01fa014784c38051e11420147819c8051e1252014781a882632028b043f0474404ee068e013b82ee804ee0bc2004a809ac003c026b00c5009ac016c026b033d009ac0074026b008f009ac1d9c026b004f009ac1e14026b07b5009ac079c026b0121009ac21dc026b07b9009ac0aa4026b085504ec40106001e004180628010600b60041819e80106003a00418047801060ece00418027801060f0a004183da801060fe2004183f98010610ee004183dc801060552004184ec80106008209da8099c003c026700c50099c016c0267033d0099c00740267008f0099c1d9c0267004f0099c1e14026707b50099c079c026701210099c078c026701e10099c1fb4026707f10099c1ee4026707db0099c047c0267038d0099c1f5c0267058d04ec404c6001e01318062804c600b60131819e804c6003e0131800e804c6011e013183b3804c6009e013183da804c6108e01318432804c6118e01318084804c601a6013180c6804c60e1209888084c0034021302950084c07e4021300ab0084c046c0213010902a24046e0f46011b83d38153201a7000f0069c016c01a700c50069c013c01a707850069c1ed401a701e70069c023c01a701e30069c078401a707ed0069c1fc40f65) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xeb81ae803ae019a00eb8062803ae001e00eb802d803ae068e00eb819e803ae027e00eb80bf803ae0e1600eb8025803ae0dfa00eb82c681f52010b00990042c0adc0261008380208020e019a008380688020e01aa008380078020e00b60083819e8020e003e0083800e8020e0056008380628020e011e008383b38020e009e008383da8020e001a008381448020e052a0083804180216118e0085843280216116e00858431802161152008584568021610de0085844f8021611420085844b80216026a00858107802160d9a0085837480216049e0085812880216047a0085812481a42010700410041c0334010700d10041c0354010700db0041c003c0107005b0041c0cf40107001f0041c00740107) (ReplayFast.packedGroup 2 0xeb8062803ae001e00eb802d803ae067a00eb8385803ae0fda00ea808fc0034023f0295008fc0a24023f0085008fc219c023f00b1008fc052c023f000f008fc0314023f0767008fc1ed4023f08db008fc2694023f07f3008fc240c023f014d008fc2364023f0235043d403ae0b2a))))
def a16 : List (Nat × Nat) := [(32,0x2000fe07e03c81a80cf06081fc0e407003201800bc04f02080f806002d00e804401c004), (65,0x8003f81f80f2072035019e0c103f81c80e006e03201800bc04f026010406002d00e804401c004), (66,0x2000e506782c00e004f), (105,0x8883f810007f03901b80bc04c024010407c0300168074022004), (116,0x14009603c81dc0e406a033c1820a104001c80e006a03301900c005402080f807803001700b404001e0088038018004), (117,0x9604701f808003f81f409e04d02080fc06002d00e804401c004), (132,0xdda10007f03f01e40d4067830410207f03901c00c80600278130082030016807402200e), (141,0x7e03901a80d106781f00e0060), (143,0x37685f82f812c08e04001fc0fc079035019e0c104001fc0f807203801b80c806002f013c08203a01b00c005c02d00f0074022004), (152,0x1000770394160070), (153,0x1fc0cf06082000fe07203801b80c806002f014009e04c024810407c030016807402200e), (154,0x2e8027804401e), (157,0x4700b604b01e008003a00c), (162,0x32517e41dc0cf05f02c014409e01d00d805c01e), (163,0x2000fc06a034419e0b003e01c00c004f), (165,0xdda0f207203501a20cf03901c00c8060)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa90011c0094004708d90011c240c004709050011c1d1c004707230011c0bcc0f51000381aa8000e0f5e000384f38000e0dee000384b78000e00ce09888000c0034000302950000c02140003001f0000c0e0c000302890000c23fc000300c50000c003c0003005b0000c0cf4000306c30000c1b04000305ab0000c205c000301230000c0004000700930001c0394000700a30001c0244000700b50001c1ed4000707850001c2194000709650001c008c000700030021c0d2c008700fb0021c212c008708330021c00fc008707f5039c4000e052a000380428000e102e000383da8000e10ca000384638000e10ce000380918000e06be000382d58000e0706000381448000e0006004380588010e01520043801e8010e11b2004384828010e048a0043818381e420007000f0001c016c000700c50001c1e14000707b50001c048c000705ab0001c0d1c000708390001c20cc0091000180078000600b6000183608000602460001840b8000606be0001819e800060d86000182d580006001a0001814a80006010a0001800f8000607060001814480006018a000183b3800060006000180008010e0b76004382df8010e0f6a0043807c8010e013e004380f48010e10ce00438021801e6016200798022801e6046a00798294801e609ba00798122801e610a207908022c116c008b07e10022c0914008b030703c84010e0f5e004383b88010e13ce004382c280412000307670000c0a24000302950000c2194000308c70000c219c000300010021c010c008b00b10022c02a4008b003d0022c2364008b09050022c0914008b030703c84010e0fda004382f58010e10ce004383b38010e052a0043847f8010e06a6004381aa8010e00fa0043837b8010e0116004380f78010e06ee004380f18010e007a004383468010e0216004384788010e1206004384828010e10f6004383a38010e0dbe0043811a8010e046e0043817d8010e080600438003810ba007b00a9001ec2364007b0905001ec1c8c0631000184338000612ce000183b38000607060001847f8000606a6000184c4800060056000181b880006011600018012800060d1e000180588000611ee0001803d8000610f60001811a80006046e0001820180006075e00018000825ba004b00a90012c1a44004b08d90012c2414004b07230012c0c040631000380078000e00b6000383608000e102e000380068000e052a000380428000e004a000384328000e0006003d84338231a004b000f0012c016c004b06c10012c0cf4004b06c30012c040c004b03870012c010c004b00450012c0084004b03490012c0314004b07670012c048c004b035f0012c16ac004b000d0012c0a54004b00850012c007c004b03830012c173c004b05b90012c1ed4004b076b0012c0164004b00e30012c07a4004b084b0012c0144004b04c30012c026c004b003b0012c160c004b02370012c07ec004b09470012c253c004b09530012c03d4004b05eb0012c1fb4004b08450012c0df4004b01ad0012c0094007b0413001ec106c007b0407001ec2144007b024503c84000e0042000380078000e018a000383b38000e00b6000383608000e02460003819e8000e0d86000382d58000e0006003d802c800f61096003d8028800f6007e003d801d8009a0007000f0001c016c000706c10001c048c0007033d0001c1b0c000705ab0001c2574000709590001c255c000701030001c0e1c000700430001c0114000700210001c0314000707670001c0cdc0007000d0001c0a54000700850001c007c000703830001c0a24000702930001c00f4000703750001c053c0007034d0001c020c0007096f0001c160c00070003003cc000400f30051003cc01e4014b01fb0052c0294018706290061c18ac0187010b0061c090c018709050061c02bc08e900a5834880296009a00a5844c80296113e00a584548029610c600a58420802960aca00a58467802960ad200a5843c8029611b200a5811b80296120a00a58208802960e4600a5817981ea2009b023f0026c1a7c0485003d8007800f600b6003d8360800f60246003d819e800f60d86003d82d5800f612ce003d84b2800f612c2003d84ae800f612b2003d84ab800f60692003d8062800f60ece003d81a9800f6068e003d8015800f60112003d81a6800f60106003d807a800f612de003d81ab800f6007a004d83b5801360006004d839f80136009a00a583fa8029600be00a583f880296014a00c28041c003c010703470041c15c40107003b0041c20f40099002b81bb80602003f00c5000fc003c003f005b000fc0cf4003f001f0015c00740057004f0015c023c005707b50015c1e14005707670015c01040057002b0041c2174010708110041c0e24010703870041c1c3c010700ed0041c20ac0107035d017640106033a0041804780106009e0041839e8273a0057000f0015c016c0057033d0015c007c0057001d0015c00ac008300c50020c023c008307670020c013c008307b50020c0034008302890020c0a54008308ff0020c0104010700d50041c0344010700cd0041c021401070083008fc0de4023f018d008fc1c24023f0139008fc15a4023f08cf008fc1594023f08bf008fc1584023f00eb008fc218c023f08b7008fc2194023f08c7008fc219c023f087b008fc02c4023f0235008fc04d4023f0145044b403ae115200eb8456803ae10de00eb844f803ae114200eb844b803ae026a00eb8107803ae0d9a00eb8128803ae049e00eb8124803ae047a06908041c0034010702950041c0214010700410041c0334010700d10041c0354010700db0041c003c0107005b0041c0cf40107001f0041c00740107002b0041c03140107008f0041c1d9c0107004f0041c1ed4010701e70041c0754010702890041c0d4c010700830075c0d7401d700eb008fc051c023f011f00a4c231c0293086500a4c22dc0293086300a4c22a40293089f00a4c22840293089700a4c04d40293023500a4c083c0293054d00a4c12ac0293072300a4c0c64029306ef00a4c0ddc0611) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x358047800d60ece00358144800d6052a00358147800d60526003581a9800d6008600358463800d610ca0035845b800d610c600358454800d6113e00358450800d6112e00358374800d6026a00358472800d6046a00358119800d6041e0035843e800d6121600358128800d611ae00358004800d606a200358096800d6011600358046800d60e8e003581bb800d6006a003983d3800e60ca2003981f8800e60052003983d6800e60a020039802e82262006b034d001ac1ba4006b024f001ac0d3c006b0077001ac00e4006b0025001ac213c006b07ad001ac2264006b0075001ac0174006b05ad001ac1404006b00350033c0c7c00cf0341012e4010e05120043814a8010e06a6004384338010e02960043846b8010e004a004384828010e120e0043846c8010e0e8e0043843d8010e046a004381708010e0e1a004382258010e0f56004383748010e04a2004383d68010e06a2004382228010e0116004380468010e00ba004381bb8010e005204508012c1c8c004b0307018c4008e024a002380078008e018a002383b38008e00b6002383c28008e0f5e002383b88008e025e002383f98008e027607f68001c00040007008f0001c079c0007001f0001c0e0c0007004f0001c015c000709d30001c003c000700c50001c1d9c0007005b0001c1e14000707b50001c02740007000d0001c0a54000700850001c0a24000700d30001c211c000708650001c231c000708670001c052c000700030011c02c40047) (ReplayFast.packedGroup 0 0xd601ba003581ad800d60f22))))
def a17 : List (Nat × Nat) := [(0,0x4402000fe079035019e0c103f81c80e006e03201800bc04f02080f806002d00e804401c004), (1,0x8003f81e40d406783040fe07203801b80c806002f013c09804802080f806002d00e804401c004), (15,0x4001fc0fc079035018207f03901900c005e027810406002d00e804401c004), (17,0x14e09704b02380fe06783040fe07c03901b80c806002f013c09204101f00c005e02d00e804401c004), (18,0x4001fa0f207883901a00cf06682c0144070), (21,0x5b00f807003681a80c804c), (26,0x4442000fe07e83c81c80d406783041440a104081c80e0064030015009204101e00c005c02d010007802200c), (30,0x6ed08003c81d80e406a034019e0c1058028814207203801900c0054026012004401e), (32,0x8883f818207f03881900c005e027810406002d00e804401c004), (34,0x4001fa0f207203501a00cf06082c014409e038015405c01e), (38,0x39c1700b00548290110028), (117,0x32403c81dc0e406782f816003a01b00b804401e)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10001c049c000701ff0001c01bc0007001d0001c05840e9d0001800680006052a0001806280006001e000181a980006068e0001819e80006003e000181c1800060006000180008008610ba002181c480086070e00218358800860d5e002183878008601da0021801d8008606be0021840b80086024600218010801060132004180598010601aa0041806b801060ad2004180208010e0f6a0043807c8010e01220043843d8010e0ece0043811a8010e021e0043821a8010e08b6004382238010e06ea004380838010e061e0690801dc003c0077005b001dc0cf40077001d001dc013c0077008f001dc271c0077035d0176400860006002180008008610ba002181c480086070e00218076800860e1e00218357800860d620021800f80086001a0021814480086052a002181478008606be0021840b8008602460021804c800860166002182b4800860042003b801d8010e0082004382498010e046a04348020c23fc008308650020c23ec008307330020c08d4008305c90034400ee0c5a003b8315800ee001e003b802d800ee0692003b8029800ee0b9e003b83da800ee0ed6003b802c800ee0912003b8425800ee068a02728010c007c004300030010c00040043085d0010c0e1c004306b10010c0e240043000d0010c0a540043035f0010c0264004300b30010c15a4004301230010c205c004300ed0010c1c3c004306af0010c0a24004308ff0010c03140043000f0010c00840077003b0020c15ec008307670020c0244008307b50020c2194008300690020c08d411f5003b81c3800ee0d62003b81c4800ee052a003b81af800ee0132003b8059800ee016e003b8091800ee102e003b8076800ee0e1e003b8007800ee06a6003b81a3800ee067a003b801d801060b7e004183da8010601f20041808780106013e0041843d8010606ea0041807e80106046a0041834880106088e0041822d801060d420106801dc2194007700a9046340086016e002180918008610ba002181c480086070e00218076800860e1e00218357800860d620021806280086001e0021802d80086067a002181a4800860042003b8029800ee0b76003b82e7800ee0f6a003b8399800ee0ed6003b802c800ee013e003b8048800ee0ace003b8425800ee0ece003b82b2800ee00760041807e801061082004184c38010610c6004181ba80106115200418437801060d2200418450801060d9e00418352801060d4200418152801060422004181238094a0007000f0001c016c0007033d0001c04a400070041000e40006003e000180068000605120001814a80006018a000180078000600b6000180428000600020003806a8000e01a2000380668000e01ae000380018010e009e004380478010e0f6a004383b38010e007e004380588010e006a004384828010e11b2004382b48010e119e004382b28010e117e004382b08010e00860045811a8011610f60045827780116118e004583748011610ca0045807580116116e08628021c04d40087044b0021c225c008706e900a2400d60f4e00228001c0214000708ff0001c0cf4000706c30001c1b04000705ab0001c0d7c000708170001c048c000700250001c219400070003001ac0d2c01f50025807c8009610ce0025805880096008a0025811a800960a52002381228008e004a07908001c21940007003f0001c231c000700b10001c00f4000700a90001c2364000709050001c09140007030703c840006001a0001814a80006010a0001800f8000605120001806280006001e0001802d80006067a000180008000e06f20003805b8000e0326000380c68000e0e120003800e8000e00ae000380708000e009e000380478000e0f6a000383c28000e0ece000380018008e01d200238011800d606ba003583c8800d6007e00358058800d600720035801a82412007f087d001fc219c007f0235001fc231c007f0135001fc2194007f0897001fc22dc007f089f001fc218c115100398477800e60d1608f2801ac1e9c0489002380478008e0ece002384c28008e0706002381448008e052a002381a98008e1312002380158008e0116002381a88008e006a002383148008e0162002381298008e10fa0023811a810ca0007005b0001c212c0007003f03fc40006001a0001814a80006010a0001800f80006070600018144800060002000380278000e011e0003804e8000e0242000380018008e00ca00238011800e60072004383148010e0c56004380588010e10fa0043811a8010e086600438057810f20073000d001cc0a5400730085001cc0d7400730791001cc007c00730383001cc00e4008707a70122400e6024600398007800e6018a003983b3800e600b6003983c2800e60f6a00398144800e6052a003981a9800e6120a0039846c800e60ad200398467800e60aca0039845f800e60ac200398458800e6114a0039844d800e60072004384638010e10ca0043845b8010e10c6004384548010e113e004384508010e112e004383748010e026a004384728010e046a004381078010e112a0043843e8010e07e2004381288010e1212004381a88010e01e2004380458010e11e6004382db8010e0db2004384f28217a007308d9001cc048c0073000f001cc031400730767001cc016c00730785001cc0a2400730295001cc0d4c00730867001cc21ec00730235001cc1c34007308ed001cc112c00730895001cc1ba4007307ab001cc242400730251001cc0d440073008b001cc05ec007305b7001cc23cc007309e5001cc1b6410bd002380918008e001e002380628008e0ece0023802d8008e0f0a002381a38008e0f5e002384cf8008e025e002384cd8008e0b6a004a8001c00040007004f0001c1ed4000701e70001c04840007009d0001c023c000700570001c0034000702950001c02140007001f0001c0e0c000702890001c03140007000f0001c016c000709d30001c000c0047035b0011c0494004707910011c04cc00470023001cc00d4007300b1001cc21f400730235001cc0b0400730433001cc21440879) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xf0001c016c00070003000ec1e14003b00e3000ec007c003b0091000ec00240039001f800f80086046a0021811980eaa003f03b5000fc08dc0751001d8144800760676001d83a180076002a001d8008800760026001d800b80076052a001d8042800760006001d81a980076108e001d84ae8007610ca001d80aa80076118e001d843c800760296001d801e80076046a001d811b800760156001d81bb800760752001d806f800760112001d8003800760176001d81a68017a0007082b0001c00240007000b0001c000c003b0235000ec08cc003b0425000ec105c003b03ad000ec103c003b072303d64000e0e1a000384758000e1212000383bc8000e046e090c8000c003c0003005b0000c0cf40003) (ReplayFast.packedGroup 2 0x3814a8000e010a0003800b8000e002a0003819d8000e05120003847f8000e0006001d807d8007610ca001d845b80076108e001d8431800760016001d845480076113e001d8450800761132001d8374800760f5a001d838380f0a000702950001c0214000700170001c004c000700110001c0054000707430001c0cec000702890001c03140007))))
def a18 : List (Nat × Nat) := [(0,0x10007f03c81a80c103f81c80c805e027810406002d00e804401c004), (1,0x10007e03c81a80cf060828814207f03901c00c806002a013c09804101f00c005a01d008803c012004), (15,0x1820a10300078030013), (17,0x4001fa0f207883901a80d006782c0144070), (18,0x2000fd07903901a80d0067830417c0b005081c80e0064030015405c01e), (26,0x2000fd07903c41c80d406782c0144070), (28,0x3a01c5c0d4066), (31,0xe2c0e406a0304142064030015004401e)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7800c8001e018a000780078001e00b6000780038008610ba002181c480086070e00218358800860e1e0021802c80172000f000d0003c0a54000f02890003c0004000f033b0003c0054000f00170003c019c000f07430003c0064000f00c50003c003c000f03530003c016c000f033d0003c000c000f00db0003c0344000f00cd0003c0084000f07850003c007c000f00410003c013c000f00910003c1c8c000f07a90003c014c000f06c30003c0ddc000f00070012c00ec004b008b0012c1e44004b03510012c0c0c004b02510012c1a44004b02f701e240086052a002181448008600ce002180348008611360021847f80086018a002180078008600b60021802b80086046a00218010800960f6a0025807c80096004a006f8294801be09ba006f80eb801be0296006f843d801be0a5e006f8377801be11ee006f80de81f8a004300670010c01a40043089b0010c015c004302350010c21e4004303530010c0cf4004300210037c233c00df001b0037c159400df008f0037c22fc00df05610037c22c400df004b0037c1ba400df02510037c03ac00df03510037c218c00df008b0037c22dc00df03770037c219400df00530037c231c00df09050037c236410f500698452801a610d600698436801a6116600698374801a604a200698127801a604920069811e81a4200cf06cd0033c10cc00cf0235023f4019610ba006581c38019607120065814480196018a006580078019600b60065819e8019600b20065802f801960c660065831b80196062a006584388019605a2006582b080196046a00658458801960872006584528019611360056802fc0a2400bf0295002fc23fc00bf00c5002fc003c00bf005d002fc17cc00bf0767002fc010c00bf0139002fc024400bf07b5002fc017c00cb02350032c23ec00cb087b0032c219400cb08cb0032c0a6c1175005f80348017e0862005f81ae8017e0d9e005f83c88017e0d22005f831f81bba00b3033d002cc1e1400b30059002fc013c0035005d84c380176008a005d81ba801760d22005d836780176053a005d834e801760d42005d8272801760e2e0790802cc0cfc00b3001f002cc010400b30007002cc016400bb0235002ec0f4c00bb080d002ec0f1c00bb030d03cf40166067e005981d9801661016005981d880166061a079e8022c261c008b096f0022c0dd4008b035d0022c1a44008b029d03c84000e00020003800b8000e0026000380088000e002a000383a18000e0dda0003800c8000e0676000380068000e05120003814a8000e018a000380078000e00b60003819e8000e010a000380018011600360045807080116009e004580478011603aa004580f3801160f6a004583c2801160ece0045801f8011601620045802280166006a005984828016611b2005982b480166119e005982b280166117e005982b0801661162005984528016611360059802b80166046a005981f88016610f60059848480166118e0059844a8016610ca0059847280166116e0059844b8016610c6005984548227a00af070d002bc23b400af0895048440116052a00458144801160f6a0045800780116018a004583b380116007e004580588011600b6004583c28011606a6004580228015e046a005781198015e10f2005784678015e0aca0057845f8015e0ac2005784588015e0096005783748015e04a2005781a88015e0116005781bb8015e00a6005782a68015e084a005781f88015e03f2005783d68015e01be0057805e8132a00a707a7018c4012e07aa004b84d38012e112a09088022c003c008b00c50022c1d9c008b005b0022c1e14008b09510022c1ed4008b03530022c1c34008b01350022c2424008b08970022c2254008b089f0022c23b4008b08a90022c226c008b08630022c21ac008b08b70022c1ba4008b02510022c2194008b03510022c231c008b008b0022c052c008b03770022c02ac008b03190022c037c008b01e30022c0784008b04710022c1fb4008b07f10022c1f94008b01cd03b44000e001a0003814a8000e010a000380008000e002e0003800a8000e0e860003819d8000e05120003800180116004a004580228012e0696004b8058800fa008b00250022c00d4008b00410022c010c00410025807c80096029600248021c10ec0087023502524010607de0041811a80ee20007000d0001c0a54000700850001c0004000700170001c0054000706ed0001c0a24000700410001c000c0087034b0021c02c4007d0041814480106052a0041806280106001e004182ce801060b2e004183da8010601f2004180f4801060122004180eb801060296004183b380106014200418055801060ace004180f1801060aca004183f6801061082004184318010611520041844f8010611420041844b80362000702950001c0214000701110001c005c000700150001c1d0c000700190001c0cec000702890001c23fc000700c50001c003c000700030020c0d74008307910020c00ec008300210020c1d9c008300fb0020c2194008308b70020c218c008308a90020c227c008308970020c00f4008302350020c12a40083013f0020c05fc1269003d8386800f611c6003d844a824220077001f001dc001c0077003b001ec08d4007b03d3001ec0fbc007b03c7001ec1ba4007b02fd03d4400ee0772003b81d8800ee0e46003b817e81ea20043001d0010c08d4004302330010c21e4004308cf0010c1594004308bf0010c1584004308b10010c008400770865001dc22dc00770863001dc22a40077089f001dc228400770897001dc239400770895001dc24240077070701f840086114a0021844d8008611ce0021843c80086118e002183818008610f6002184848008611b20021844a80086121a002184828008611ca002184d380086000e00218391800860f5a089c800ec1c34003b08eb000ec2424003b0895000ec23b4003b089b000ec2294003b086b000ec22c4003b06e9000ec1584003b07ad000ec22fc003b0869000ec1594003b0007000ec233c003b090d000ec08dc10f1) (ReplayFast.packedGroup 3 0x380068000e052a000381448000e00020003819d8000e002a0003800b8000e00ce000380098000e0022000380038000e0af6000382f78000e00060021842e800860712002181c3800860d5e002183878017a0007000f0001c0314000700070001c1d9c000700910001c1ed40007005b0001c0cf40007008f0001c1b0c0007000d0001c0004000700150001c010c000702950001c0a240007033b0001c005c000700670001c23fc000700030010c03ec004307a70010c1c8c004300d10010c2194004308b70010c218c004308a90010c22b4004308a10010c1bbc0043024f0010c08f40d21000780068001e052a000781448001e00020007819d8001e002a0007800b8001e00ce000780098001e0022))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x10001c0cec000700150001c005c000700670001c004c000700110001c1d0c000706ed0001c0064000700030003c0214000f085d0003c1ac4000f06af0003c1c3c00c9) (ReplayFast.packedGroup 0 0x781a98001e05ca000780be8001e0342008a8001c0034000702950001c0a240007))))
def a19 : List (Nat × Nat) := [(1,0x2000fe079035018207f03901c00c806002f013c0820300168074022004), (3,0x1fc0e2050027813408203c01800b405400c), (14,0x15541e40e406a033c1820be051028413c08e030015005c02200f0048022009), (30,0x5d02aa827803c012), (34,0x7903901a80c705101c80cc06402a012008e022009002800c004), (37,0x31115541c00ae03000b8044012), (41,0x10007883b81d80e406a033c160070), (43,0x1748aaa0a204f008803c012), (51,0xc105f02c01460a1047018005c01e), (52,0x17ec1e40e406782f81600a204700e806c02e)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x6c3000dc01240037078d000dc20f4003707c500464000e0002000380208000e002e000380098000e00220003800a8000e0e86000383768000e00320003819d8000e001a000381448000e052a000380338000e0006001b800d80086004a002180108010e09420043811a810e20083010d0020c044400830387042e40096076e0025811a80faa0043003b0010c07f4004302950010c0a4c0043000f0010c016c004300250010400ee08ae003b811a81492004b06990012c1a4c004b06370012c18cc004b033d0012c1654004b09e90012c2304004b05610012c22c4004b08a50012c226c004b00570012c08d4004b02330012c13b4004b04c90012c108c004b02410012c08fc004b00090012c08e40f350021834b800860d2a0021831b800860c66002181478008610e2002184b7800860ac2002181728008602fa00218458800861266002184528008606d20021809f80086113600218196800860a8a0021811a8015a003701fd000dc0dec00370295000dc0a240037033b000dc005400370017000dc019c00370743000dc0064003708ff000dc03140037000f000dc016c00370021000dc006c004b085d0012c0e24004b03870012c1ac4004b070f0012c0094007705bf001dc1e140077019f001dc0b940077072d001dc05dc1311002580fe8009606f600258009800960022002584c380096008a002580bb800960f6a002580cf81cb2004301fd0010c03140043000f0010c016c0043033d0010c164c0043057b0010c17bc004305f30010c1d9c004300070010c04e40043008f0010c0244004301a10010c15a4004306c30010c1ed40043075f0010c233c004305b10010c1594004308470010c2104004308650010c218c004308c70010c22a40043087b0010c227c004302350010c225c0079001b80fe8006e06f6001b800a8006e0dda001b800c8006e018a001b80078006e00b6001b819e8006e0036002182e4800860b7e002183c280086003e002180278008603d20021804880086033e002183618008605ca00218396800860ebe0021839e800860012002180bb800861312002180a9800860bf60021806680782003701fd000dc0dec00370013000dc0044003706ed000dc25540037001b0010c16ec004307b50010c07a40043019f0010c1cb40043075f0010c1cf4004301770010c261c004305fb0010c0784004308450010c03340043038100e14006e03fa001b81bd8006e0026001b80088006e0dda001b800c8006e018a001b80078006e00b6001b819e8006e0042001b800d80096009e0025804780096033a002580f380096134600258396800960e7a002580bb800960f1209a48010c07f4004302950010c0a240043033b0010c0054004300170010c019c004307430010c1bb4004300190010c0074004302350010c08cc004308790010c233c004305650010c22fc004305610010c22c40043004b0010c1ba4004302510010c0d44004300070010c2124004309e90010c00240043040f0010c0eb40f59) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x2d10005c194c06350009800c80026022a000980ff8002606da000980098002600220009837680026018a000980078002600b60009819e800260012000b82f98002e0ece000b80478002e03da000b80b28002e0d86000b80ae8002e0e9e000b80ad8002e0f1a000b809b8002e027a000b82d78002e12da000b84bd8002e0bae000b84228002e070201c28004c05ac001300190004c0454001301ff0004c005c001300130004c0044001300150004c1d0c001306ed0004c0cec001302890004c0a54001302930004c03140013000f0004c016c0013033d0004c251c0013094f0004c006c001305950004c0084001301610004c07cc001301630004c0594001306c30004c0cdc001300090005c1e340017000b0021c013c008700f50021c2004008707ed0021c0344008708450021c0df4008700430024c18a40093062d0024c1b3400930261023c4010e05120043814a8010e052600438021801260092005981198016611ca090a8027c0e0c0ff9004981ba801260fda004980a7801260d22004980f180126069a0049806880126009a00498034822720087070d0021c015c0087089b0021c21a40087086b0021c1ba40f59002181b6800860032002180ae8008602b60021809b8059a00370947000dc251400370941000dc24fc00370115000dc07fc003700c5000dc003c00370353000dc016c00370347000dc0cf40037096f000dc204c0037013d000dc17ac003706cb000dc058400370163000dc05940037) (ReplayFast.packedGroup 1 0x1708d90005c23c4001709030005c24140017068d0005c236c001700350005c21740017011d0005c0e24001700b30005c1a74001706a10005c0a740017))))
def a20 : List (Nat × Nat) := [(1,0x10007f03c81a80c103f81c80c806002f013c0820300168074022004), (4,0x7f03c81c80c105081fc0e407003201840bc04f02080c005a01d009004401e004), (5,0x3a11c0c29c10007903901c00d405802400f807203801b80cc06402f014009e04a), (13,0xfe03f81c80dc06403081780a004f024010406002e016808803a012008802800c004), (16,0xb002000e406403081780a804f026008804001d009004401e004), (18,0x1ca0c1050818003c013), (29,0x1ca0c105081800aa01e), (32,0x13c09600f)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1271 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1271 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1271 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1271 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1271 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1271 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1271 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1271 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1271 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1271 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1271 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1271 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1271 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1271 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1271 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1271 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1271 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1271 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1271 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1271 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1271 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1271 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1271 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1271 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1271 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1271 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1271 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1271 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1271 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1271 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1271 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1271 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1271 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1271 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1271 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1271 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1271 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1271 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1271 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1271 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1271 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1271 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1271 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1271 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1271 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1271 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1271 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1271 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1271 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1271 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1271 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1271 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1271 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1271 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1271 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1271 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1271 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1271 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1271 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1271 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1271 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1271 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1271 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1271 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1271 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1271 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1271 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1271 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1271 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1271 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 17, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1271 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<4497) : outRef i%2≠0 → outRef i/2<1271 ∧ newAt (outRef i/2)=i := by
  by_cases he0_35 : i<2240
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<4497 → wantedMask (newAt (0+i.val))=get4 s21 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<4497 → wantedMask (newAt (64+i.val))=get4 s21 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<4497 → wantedMask (newAt (128+i.val))=get4 s21 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<4497 → wantedMask (newAt (192+i.val))=get4 s21 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<4497 → wantedMask (newAt (256+i.val))=get4 s21 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<4497 → wantedMask (newAt (320+i.val))=get4 s21 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<4497 → wantedMask (newAt (384+i.val))=get4 s21 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<4497 → wantedMask (newAt (448+i.val))=get4 s21 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<4497 → wantedMask (newAt (512+i.val))=get4 s21 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<4497 → wantedMask (newAt (576+i.val))=get4 s21 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<4497 → wantedMask (newAt (640+i.val))=get4 s21 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<4497 → wantedMask (newAt (704+i.val))=get4 s21 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<4497 → wantedMask (newAt (768+i.val))=get4 s21 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<4497 → wantedMask (newAt (832+i.val))=get4 s21 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<4497 → wantedMask (newAt (896+i.val))=get4 s21 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<4497 → wantedMask (newAt (960+i.val))=get4 s21 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<4497 → wantedMask (newAt (1024+i.val))=get4 s21 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<4497 → wantedMask (newAt (1088+i.val))=get4 s21 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<4497 → wantedMask (newAt (1152+i.val))=get4 s21 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 55, newAt (1216+i.val)<4497 → wantedMask (newAt (1216+i.val))=get4 s21 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1271) : newAt i<4497 → wantedMask (newAt i)=get4 s21 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
