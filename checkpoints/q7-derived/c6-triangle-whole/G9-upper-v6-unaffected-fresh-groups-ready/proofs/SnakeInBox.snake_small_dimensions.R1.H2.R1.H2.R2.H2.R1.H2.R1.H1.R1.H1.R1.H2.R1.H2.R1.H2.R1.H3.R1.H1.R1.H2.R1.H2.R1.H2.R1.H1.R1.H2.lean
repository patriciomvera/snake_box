import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x19406c810a86cb1bf86c70f145d70f205dc1a2c5d617646fb1a1c6ff1be83af19d85840e086c20e105821a086cc1b1067219bc66a0c60307160030d3ccc5d404f050e14300fa142450614142fb0df83c2105c2e70df037b0ef8f110e980f50e7c0f2017c34003680d8029003f00f803d else 0x1f748f41f689073e00f7b3dd4f6b3d20f2d3c6c3cf0f288090f348a70e343910e307d81f5c38f22547d60ca87d420043201f40328208c3211f483241ffcf743da8f473cb0f1a3cacf191e6010504087e31f88f181e50f7001c806f1e8c7a21e5cf373ca4f1711d44d713344d113484d3) else (if page < 3 then 0x3e10f7f3de0f6f3d9cf5f3d30f3f3cc4f1f3e38f893e0cf3022d070522b07041c1c8ae2494f883c746d51b5c89a1b6089c243469023e8f873e04f7c3dd8f3c3cb8f1c192465a197c65c213865d245c65e2140933246092720f0838242883a24885df17905e120288f7202c920161858b else 0x37d4c55358cdd837d0dd230dcd483740c36373cdc9301cbfc2ffcd572da0d242cb4d5f3480af0347cd1c2fd8c4e3248cab2f7cb2331b0b2130c8a983098c252a58ada2d70b592d60b0c2c2cb0a2b90ae02b7ca7a29e4a781db47731dd076f1dd48dc1de89551dec9563e40f8f3e34f8a)) else (if page < 6 then (if page < 5 then 0x35aceeb35b0ef43aa8ca23a70c5e3168e843afce823ab8c193048e813054e9739f8c173058ea03a00bca2f2cb702cc0e8a2be4e7139ace5f335077e1e1c77f1e0078538387811e107863834cc537f0cc0388ccc237dce383268d963250ddf3644e1e325cdd63750c79374cc573598ddb else 0xf403920d643320a38149041c0b701d4e4f394cee23950ee33c20e553b90f093c28e483924e3938b4f033840e14380cec53810e063b20ef93790de63bc0db8254096525a496e259896b25c496725b096f25a096d25d09703aa0ea53bdcea73664d9d3a7cd9a3a74eee3bfcd6935b8e87) else (if page < 7 then 0x3a80de036c062014404e011804000f00473eb8fad3ea0f99181460317f05f617cc5f216b45540f6c2a0181c6771464dc1199cd1513fc9c126d49aa268498a24e892d249891b24388fb23948c922e08a4227485f210c80d1fb07e01ec879d1ce47181ba46d9198c5e7163854713c445e else (if page < 8 then 0xd50de724c8d323bd8eed3ba8e7430f0ec239ccc3b3b00e723af8c9b2d98b65324cc912d8cc7131c0c582bb0ae930a8c292b98c963150b1c2c6cb1a2c4cb0d2c24a932a40a8d2a00a7b2a085441e708f51fa07e70ecc8a81eb4356225c3c904e81390f0c3a30e280ab02a834403e00ed else 0x2d3c9ef281057c254cd091838a7237a4a1a27b097528e026a3ebce3527c4ccd093ce3b367cea33330ccb33689851064ea43b74a0d2840a2628089840960a110084bac1ee078d3418cf21e30b1d3560d0c342878e024c117337868a38c4dc019e86c9342c69401d0ac40640b7f29b09c2)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x29c43640cf84f625e497a23b48ec26c436a0ef03771ff0fa51be0fa417a8fa13e80f0725488d921cc81f1f2c6c0183ce4d3e6002e03247921990e5e398476527e89f72770a0a1780cff0ba8cfe2d4c73830fc9c71dac25b3864e30000043b1078abc3a1436c0154e0a24006ce05b8faa else 0x3190c1d3084c672ad8ab33678bd4344c75b1d74b4c396402d2ebcb2f2d1cab02e18a6639e0ad12d40b4e2ce0ab216641283824e443900c1c2e0cac82aecce13390ce2382ce0c38c8ea9338cb3f38cc7513b2cca4329475c1d9075e2d14ee030acda032ecdc637c0df13118a7332a460c) else (if page < 12 then 0x1ddcb912e3408e2c7c70c22786df1b746e011e448011dc64404608b11c3470f22e447604646b208fc79f08f02451e44395067018f01f478f024409206503331c9c72a12c084512bc10a047433702306dc390cba9317ce222de0ec33364e9b2abcbab2eb8e672ec0e582b4cb803b70e41 else (if page < 13 then 0x2fcc82511f8656138416706089a8266c47306802b51cfc3f201902b9068448e07f43e62b58814274815306042cd27542c10b0819e20443862858c82278c9fc28889e526bca690dd09c817882441b443fd29a00f0375410132b4caf3240a0b275c9993068a372350a081e78754381ccd2 else 0x17bc1b90a40566074c995113c25315204a6176c281124c8f021c849207508741c2c871263820607ec5c610d0b9217e4b9909cc82d1d5c65709c026f0754e2e2544be705ac4d62e58c060438ad421644ef23b88351038d00081082c11a01d21c7417d3414986137871c1060443288ca24))) else (if page < 16 then (if page < 15 then 0x106c69627d8d8e0e6839b21d8c7438f49a73374e3c3200b2432048b031ccc6d3280eb43a64c7f3a34eb33ad4c692c04b062c1cb333a24c883224ebd3a3ceb738a49b813ac92a208885a19d44c91218284073824d37105fe1aa444e129040d06d42890a281b71ccc43617fc73410dcded else 0x8a88e42e2043f32c015f33ec42d26fc95a1d4060d07b01ba2244eca37fce6638dcdc3256c95c200c4380a9ca1b2a187bf13b449e2f84a1c191c9e6073424127909d612409d138f8c0d0bd42fe1918baa1c809630adcd011cc49e7335ccfc118049109285da0924a201328ed328aca06) else (if page < 17 then 0x6fce1b11c84882cec1be182cd0e3434004090005c1e2c43d1d64dfb32f04660a0ccc8020874a1d9cb7c37d83e7284c9db3e44ac91d8c87c2854b0320b83f717c0ee7120cb613c381d907084b5103c5d033184a3340c24b3c18be417b058d17eca7612d01cc1cec175208473a04a85d1 else (if page < 18 then 0xf6417812086d31b14a1d07d41ab07d03fa17a06081828209077017906b45fa05dc09b05d8a0f0570c8b3370819112c5e928d8a3a34bc1c5070c9ba3ae499a32f8ea2391c8dd26f04b634d06540a58660196cdf90de8173038849407e8a9d3324e7c3b246881e64aae2ab4d0f38bc724 else 0x3ecc4c318085f817b8601132c60017dc60409185ed0bf43da11b40a02d20723)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x3fa4750255c71f08c461b18401cf25f441f18704bc2f640003ad461917c495626381e71284e0808c04153bac61a1068bbc10dc98c37b82960dec90e2260a4c128060e28e84ad13548f4024c5fe18304c0139c37805cc001058c164056843610a01d239d41a4184861e0be82f7064061f else 0x3fa4fe93fa4fe93fa4fe93fa4fe91148fe93fa4fe93fa4fe93fa4fe912a4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa49950f84fe93fa40603fa4613263cc8b09e065a3fa40a53fa4fe93fa4fe93fa4fe93fa4fe908f87673fa429212ecfe91d4c04d3fa442d3fa4a0202802482250fe9) else (if page < 3 then 0x3fa4cfa3fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe907b0fe93fa4fe9249cfe92330fe93a18fe93fa4fe91064fe93fa4fe93fa4e100c10fe93fa4fe93fa4fe93fa4fe93fa4fe91cc0fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa46203fa4fe93fa4fe93fa4fe9 else 0x3fa4fe928201f1112cfe93fa4fe93fa4fe93fa44183fa4fe93fa4fe929b49fa1da06213fa4fe900bcfe93fa443510ccfe928bc6de3fa4fe93fa4a243fa47543fa4fe93fa4a303fa4fe93fa44493fa4fe93fa4fe93fa4fe93fa4fe93fa42623fa4fe932ecfe919a4fe93fa4cde3fa4fe9)) else (if page < 6 then (if page < 5 then 0x3fa4fe91810fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa46033fa479e31e4fe93fa4fe93fa47ac3fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa479427c8fe93fa47693fa4fe907e8fe93fa4c7d else 0x3fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe91d24fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa404b3fa4fe93fa4fe93fa4fe93fa4fe93fa4fe9280cfe9) else (if page < 7 then 0x3fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa43473fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa46e21e58fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe9 else (if page < 8 then 0x3fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe92614fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe9 else 0x3fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe9)))) else (if page < 14 then (if page < 11 then (if page < 10 then 0x3fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe9 else 0x3fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe9) else (if page < 12 then 0x3fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe9 else (if page < 13 then 0x3fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe9 else 0x3fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe9))) else (if page < 16 then (if page < 15 then 0x3fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe9 else 0x3fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe9) else (if page < 17 then 0x3fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe9 else (if page < 18 then 0x3fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe9 else 0x3fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe93fa4fe9)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x18204101f80c7f80fc076037fc07603700fff02080fc06ffc08203f01dc101f80ec06ff407a02d00efd01e80d405bf408203d00efd02080f405bf408203d01ac101e80d405bf407a03b016fd02080f40770407a03b01aff03d80fc0770407e03d01dfb01d80cc037ec07e03b019f902080e40530407202900cf902080e406f0407203700cc101c80dc0530407203701aff03b80fc06fe40ee03901bf701f80dc067f80e406e033ec06e035019f102080c4023c4062029008f102080c4053c406202d008cb4253c40da031016e202d0128037d01880b404b880b4056025ec05a02b005d280d4052025ca02d0148097501680a404b84082021008e102080840338408202100ee1020808403f0404201f008e1010807c0330404201f00ce1010807c03b1f088fe03b00f806ed807c03600bec03e01d00dfc03a01b005d700f805c00f5c03e01900bcd0088034017d008803401724052011004c9008802400f48044012007c8044012007,0xb410b120ae40ab70a890a5b0a2d09ff09d109a309750947091908eb08bd088f08610833080507d707a9077b074d071f06f106c3069506670639060c05df05b1058305550527051104e304b60489045c042f040003d203a503770349031b02ed02bf029102630235021f01f201c40197016b013d010f00e100b500870059002c0000) else (0x7903881a4093e40e2069032f1034819c093e40e2069033d8429f610a6d84293610a0d8425b6108fd84223f40c205d00ee102e813403bf40c205d026e102e816c03bf40c205d02df902c8124033e40c205900ce102c8124033e40c2059024f902c815c093840b205700cf903081640af840b2057024f10308144023c40c2051024f1030814409b4409a049008f10288134093c40a204f008f1030814409f4409e049008f1028813c0934409e04d008f1028813c09b4f0a4d3c2834f096d3c23f4f088d3423f4d088ed026812c08b6c09e04b005cf026812c017ac09e04d025db027813409749088e9024811c08b470a2d7027811c00f3c092047003e7027812408f5c09e049023e5026812408b41094d0423f41088d0010004101f00f0070030010608204082021c102080c40438204101c80870408203d010e0810407e021,0x9f309c509970969093b0925090f08f908e308cd08b708a108730845081707e907bb078d075f0731070306d506a70679064b061d05ef05c1059305650537050904db04ad047f0451043b0425040f03f903e303cd03b70389035b032d02ff02d102bb028d02770249021b01ed01bf0191017b0165014f00eb00bc008d005e002f0000)) else (if page < 3 then (0x17f0a7dfc29b7f0a4dfc2837f09ddfc26f7f096dfc2537f08fdfc2237d0bcdf42c37d0a7df423ff40f607502eff03d816c077fc0f606b02dfd03d816c077fc0fa07b01dff03e81ec0b7fc0fa07b035de42c379088ff03b815c06ffc0ee06701bff03b819c0affc0f207701bff03c81dc0affc0f2077033fd03c81d406bf40f2075032dc42c3710a7dc429b710a4dc42537108fdc42237004001c40dc06c0340140061e207102880c7c4102071018f881c40d2031f103881a40a3e207103680c7c40e206d034f881c40de031f103881bc0a3e208103881bfc40e206f034f881c40de06dfe071037813f881bc0ce04ffe071037819f881bc0d604ffe07103781af881b409a02dfa07103680b7881b40ca02de206d0328137e81c40da065e206d0358137e81c40da06be206902480a7c81c40d2029,0x9990983096d09570941092b091508ff08e908d308bd08a70891087b08650837080907db07ad077f07510723070d06f706c9069b066d063f061105e305b505870571055b0545052f0519050304ed0489045a042b03fc03cd039e036f0340031102e202b302840256022801fa01cc019e01700142011400e600b8008a005c002e0000) else (0xf906082e416f820b905b8267041720b7054e082e416e0b5c105f82e416fee0bf05b82cefc16e0b304bdf82dc1660a7f705c82dc167720b7059825efc1720b7059dd82dc16a0b3f106082c4123e20b10548247c41620ad048f882c415a0a9b1056829411b7a0b10568297ac1760ab045f883a41620a9e905c82a414b720a905282279416a0a9052f282b41520a5e10608284123c20c10508267841820a104ef0830414209fc1050827c1237609f04d822eec13e09d04dcf827413608bd705b827c12f6e09f04b821f5c13e09904bdb827c1320979f04c825c10fa209104682273415a091046e6827412208dad04e824411b9a091046822eb412208d045ce824411a08bc90548244113920990488226a4132091044e48244112087a9048822410f32091044821e040e2061020c081e40e20418103e81c40830207f0308106040fe071020c081fc0e20618103f81e40830207f03c81c6040fe07d020c081fc0fa071bf85f6fe179bf85c6fe161,0xb5c0b2d0afe0acf0aa00a710a420a1309e409b509860957092808f908ca089b086c083d080e07df07b007810752072306f406c5069606670638060905da05ab057c054d051e04ef04c0049104620433040403d503a603770348031902ea02bb028c025d022e01ff01d001a101720143011400e500b6008700580042002c00160000))) else (if page < 6 then (if page < 5 then (0xf10748394153f20f10748397c41d20e7054fc83c41d20e7e106e83641a3fa0e106e8277f41c20dd066fc83841b2099e106c8324133f20e106c8327e41c20d906bf083641ae0c98083c41c20d1f10708344123e20d10648247c41c20d1064f8834419a091f1070834419be20d10668327c41a20cf048f0834419e091f1070834419fe20d106783277c19e0c7047ef833c19608fdd066832c11b9e0cd065822fac19e0cd065ec832418e089e706b833c18fce0cf064831f9419a0c9062c001820be05e02e01600a0c105882840830106082e4083820b905081070417a0a1020e082f417204180830417a0b9c105f8284083820bf05881070417e0b9020e082fc17a0b9ff06082fc13ffe0c105f82df0417e0b704fff830417e0bbc105f82ec13f820bf05d82de020fd06082f7f41820bd04efe830417a0adc105e82b413bfa0c105e82d70417a0b5056fe830417a0bbc105e82ec13bf60bf05d82cfec17a0bb059de82ec16609bbf05e82ec167f20c105c8267e41820b9054fc83041720b5,0xbec0bbd0b8e0b5f0b300b010ad20aa30a740a450a1609e709b809880959092a08fb08cc089d086e083f081007e107b207830754072506f606c706980669063a060b05b405850555052604f704c804980469043a040b03dc03ad037e034f032002f102c2029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x13a01d9900ccb805e440231e00f8d006c5802e240130e0078083c41c20c18083e41e20c18083e41e20e18083f41e20c18083f41e20e18083f41f20f18083fc1e20c18083fc1e20e18083fc1f20f18083fc1fa0f1ff07b837c17f0107f837c17ffa0f506e82f7fc1fa0fb05dff83f41f60ebf907a8364173f20f707a82e7fc1ee0d705bff83dc1ce0d7f907b839c16ffe0f907b82dffc1f20f706bff83e41ee0e7f907a839416bfa0f907a82d7f41f20f5072c001e20ee07603a01a00b08003c41dc0ec07403400e1e20d105881c6020f105881c6020f106881c7c41d20b1038f883a41a20718083c41d2071f107682c40e3e20ed06881c7c41da0e9038f883bc162071f107783440e30107883bc0e3e20ef07481c7fc1e20ef067f883bc1ce0cfff07883bc1cfe20ef075833fc41da0cd056fe83c41da0adfd07883b419be20ed07282b7c41da0e5066fe83c41da0e5fd07883b41d7e20e906482a7e41e20e9054fc83c41d20c9,0xb350b200b0b0af60ae10acc0ab70aa20a8d0a780a480a1809e809b809880958092808f808c8089808690839080a07db07ac077d074e071f06f006c1069206630634060505d605a7055004f904ca049a046a043b040c03dc03ad037e034f032002f102c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 7 then (0xd803c0172c01a00bd80340171c02e0079c01e007b803c00f1c012007b802400fe009003d801f8b1c0f811bbf581a76bf15aff815c07e0175701cc05d5c0550176702b809c02ecc057013005d900ae02400bab815802e0165702a005c028ae04f00b803d5c0900170042b810a02ef106082cc0e2041019f8830414a0710208097660b2d980cb4a0a4d2809202081ff03ffe81f7ec0f7ee077ef037f681b7ac0d7d2069e7033f28197840c3be05fdd02eec81675c0afa2051cf027e681372c09792049c7023e28116fc07f7a03db901cdb80dec40635a02da9014d3809e840433e01f,0x70c06ed06cc06ad068c066c064d062c060d05ef05de05c605ae0596057e054f052d050b04dc04ad047e044f042003f103c203a00357030e02f802e202cc02b602a0028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (if page < 8 then (0xe406602d015009004700be9416bd08e2e0ea07301fc0e206fed0728297ac1cfd60e5e7072fb835c18fbe0d704bfb837c1afbe0d7063ec835c12fee0d906bec835c18fbe0d906bee82f413bba09d046de827411bba0a104ede828413b4209d046ee82741377a09d04dec82e4133b2099044d08264113b209904bdc826412f32097044da8276d41339608f045d5823c1173608f045e582341173608d045c782341178e08f043d3823c10f2e08f043e3822410f2e089043c5821f4819c04fd40ca045ea069032fb02d812ef816c097740b601bf605d02ddf02b811ec815c02fdc0b2057ba03d00edd00e8037d00e8036e808403b7403a01bb203900cd900c8027900c8026c806402f2c03600bac01e00b,0x8780823080d07b40792077d076807530731070f06ed06cb06a9068706650643062105ff05dd05bb0599057705550533051104ef04cd04ab048904670452043d041b03f903d703b503930371034f032d030b02e902c702b202910270024f022e020d01ec01cb01aa0189016801470126010600e500c400a300820062004100200000) else (0x7e83b01c20d006683101199e0a2048823c10988c3480e105082441097004001c40dc06c0268124060029f507881d40e3e20ed07303341455fc15c02ef7064031c10d88c3660b58003841a00c105f02d013e084a204f824411e084d283c40e3c20dd06c8334168084aa804f00f803fa01c0e000fd07d03d01d80bccf051027c11e084ff06f827e9c0cc06401b80bc05b028013c01d0007f83b81bc0cb06382fb660df067830017e0aee106f833f841be09fdf067827e000e106f03341920a0fc07a8390168074b5009c04c010404201fff06f833ffc1c20dfb404e0260109820b4050827c109c20c105a0284109820b40508244109f00f507202d00e955003e011007f082d014209f042554005001b841a00cf065031811de20d10488130091b30788304083e20ea0748324145e20ed07302b4145010708304083820be04f826812c091045e9415a0a9ff07883bc1c80a2f1077839019e0a2d283040834803b81a00ae05002781240112c03600c005a02a0120032000e106e035c1a00a0be02000fa06c03281700780358003f41e80ec06e02f37c1ae0be05c02dc165fc0c005f82cc15c09e019ecc076037ea0730390145a501ad380dc05e028013c094007e805c02c01520a40444780bc02000f806802c00ebe050027c1340960476b02d813009704351022810c084,0xf470ef10eb50e690df80dc90d8d0d680d390d140cb00c740c510c080bd60bbe0b740b380b160aa50a4e0a0409e209c0099e0954091808cc08aa08880859081d07e107a50769073706fb06d6068d0651062105e505a905790523050004c404880465040103aa036002fc02b20269021301f001c101ab0154010b00b4006b002f0000))))) else (if page < 14 then (if page < 11 then (if page < 10 then (0x3981ac0c8063821aee05401a00700317f06b01d80bc05802b811802d7f05a01d007803801a80c8049da8e82072e86072e8470307503900d4064e8470307303900cc064ed60fe03f5a804e0260038018b4c09c00e5a604c00632f8330099a70cbf88c17403acbc623bf20b405700d005d7e8ba77e0ba3a40786900e1bbc1c0060d620d602b01534e833809d97c190048c460b601b5fb05700bb641a406057e2aad54043021000d55011408400572033018a044b605a02cc065c80c8062f2033018b80040d005a02c01520a204f8244109680a104f8244109c20be05d82d014409f0470213fc1e20e106482d0122084b803c010007103701a00a002dff07883901c20be05b828ad3008403e0118003fc1dc0e406f02f816e0a2d705f028814009f04b823811b3e09104782100fe03fd28270131b00d0066032418c0880426ef07883341820a003e01800b6041aa804f008803ff01f60ea06e82ebf41f40f40760370179a505702b015002ec461b302080fc03f6980c202100ffc83841700a004c8258111d20e5064da600e00629006802c014009200f003c001f20f60740360171d08e2e0e5035019afc07f038815c09e04101bda62aa04400e2050014808002200eddc6b1,0xe1e0de20da50d410cdd0cb80ca00c540c080be30ba40b7f0b5a0b350b1d0af80ae00aa10a890a710a5b0a450a2009ee09c909a4097f095a0937091f08ed08bb088c085d083b0819080407a10765070206ac064805f205c0055c04f904b0048d043703c403920356030d02d00291025f020901e701c2016b012100e2008b00180000) else (0x3e817c0bc05d82a81357c0b805b82c814c096f605f02e016e0b204b7d02f81780bb059026b401600a00488238111a00b00500244118088fe06002fc1740b60576002c415c0ac0540243d01780b805a82c81497c0bc05c02c01400408002f81700b00500103b01a00cd0650310119d80dc06803341940c4a301980ac04e023801bb81bc0d0067831811ddc0de068033c18c08bec05e02c015a0aa04658028012208e04602237817c0a004f826811d9c0ae048023c114086f0070034419c0cc0647403601a00c90620223b01b80d00668328119d80dc068033418808cd0058028012208e0466802c012208e0460223a815c0ac0558228055980ac04e023411400c8003e41e80e806c02e2000ff07d03d81dc0be8003fc1ec0ee06f02fb7817c0a004f826812dbc0be050027c12c08ee805c02c01520a60446c02e014009904b0222000e106e03601a00a08003841bc0dc06c0282000e106f03601a00a08003e41ec0f406c02e2000f907b03d01d00b88003f41f40ec06e02f2000e106f03701b00d08003841bc0dc0680283701780a004e82681190007e83e81e80dc05e40017c0b805802740810007c83d81e80e806c6002fc1740b6057027bf817e0ba05b02b813d0005e02e01600a002040017c0bc05c02c00810005f02f01600a00207602f01600ad0520232020fe07e03e01e00e0a204f8274136097fe077839419c0aec105f82d016609fff06082fc1680b3f807b83981ac0b6fe07b83981ac0b6f806c8358190098e606b033818e086fe070037c19c09eba05b02cc15c02e,0x11d21189114010f710ae1065101c0fd30f8a0f410ef80eae0e650e1c0dd20d890d400cf70cae0c650c1c0bd30b8a0b410af80aaf0a660a1d09d4098a094008f608ad0864081b07d20788073e06f406aa0660061605cc0582053904ef04a5045b041203c9037f033502eb02a20258021c01e001a40168012c00f000b40078003c0000)) else (if page < 12 then (0xf106082e81680b30388106000e1068030417c09f0474001fe0ee05f028013e08e9401a00700300148098011a00cd058028013e091045df010007d03a01b00b803cbc02000f207603a01a00b17804001e40ec07402c00e2f008003c81d80d005801c5e010007903b01d00d0038a0030010003e01c00c004140060020007c03c0180082800c004000f007003001050018008001f00f00700309601b007803001680900197c04001f40f40740360172f808003e81e80d805c01e5f010007d03d01d00d803cbf02000fe07a03b01b80bd4006000f807803801800825806c01e00c005a02a0065d80fc07703901980ac036a701b80bc050027811801d4e03701780a004f025011a9c06e028013c0940460075380dc05e028013c09400ea601b00b805002681280893a03d00f807803b015006a3c05e01f008003e01a00747807c02000f806802c00e88014006002000880380114803401600a004902301129006802c01400920440045200d0058028012408c0088f017807c02000f805801d1e02f00f804001f00d005afc08003f81d80dc05e01f5f810007f03d01b80bc03eb002000c205e02e01400416004001840bc05c02c0142c008003081780b00500104400a0030010004401c00ca601b00b805002681100193603b00f8070037013005a5006801c00c00520240045e010007903a01a00b0038ff07b03c41dc0e105f7f83c41c20cf05f023bdc1ae0be050027c135fe0fd077038417c0bbf106482a41400910477f83e41e80e8070835ffc1c20dc0680304141fa0f107083781b00cdd0058028012208b0446f034019e0ca063023bb81bc0cf065031811ddc0de068033c1940c6ee06f034019e0ca0477403601a00c90630313a01b00d00648318111bc0a004f826812c08e8003fc1f40f6077037a000ff07d03b81bc0be,0x14c4146e141713c01369131312bc1265120e11b71160110910b2105b10040fad0f560eff0ea80e510dfa0da30d4c0cf50c9e0c470bf00b990b420aeb0a940a3d09e6098f093808e1088a083307dc0785072e06d70680062905d2057b052404db04920449040003b7036e032502dc0293024a020101b8016f012600dd0094004a0000) else (if page < 13 then (0x8003f41c20de06682801230007083781680a004201c40a204fb4c14006002000f203e01d80c00415c0ac038810406374034a09e02080862007102480c0052020008803ad304400e2049018008002200ee820fc03e74107c01e2d3050018008003e80f806e0300105a82aa027813809804001fc0dc05e02d80f804001f00d803b3c1980c905a02c015a0a2050824411c0880420042000ff07e83e41e20b405102100fc07c03c01c40810007f83c41c80e106b82f81440a004f818003d4808f01a00bc058028012407c02000f801fa019a0c906082d01600a90510244108010ce04001b80c205e02d814009e02000d803a000fe06e03081780b605002680f80760208003f81b80c205b028013c07c02000777034019e0be051027c11c084027007b2017c0a8050027c13a08e0468227c41c20cf05a0288122084038813bc419e0b405682881400910470212d3155022005001800800360110075a62aa04400a0049018008002200eaa8110048018409e0300168064023c80d005a02c014a0a00488238109a00b405802b41440a00488238021a00c905a02c01440a00488238021dc0dc057028013c07c01f00d003a000ee070834019e0a0047018009d7804001e40ec06803080dc033e20ee070833c1680a204f8212000fc07083601a00cc0500273b81bc0d0067832414408e0426f02f816e0b4051027c1220848003841bc0d006482d0140084ee06f034019e0cd0510238109fe0f1072038417c0bb05101fb781ac0a004f826813008e0437c835c1820a004c824410e018cd05a02881400910468224109d08e060b405282100d4066016d380fe06e030813c09a04a0075e010007903b01a00b004101bc001c20d006082f813e08e00f5f02d814009f04d026011c086a601b00b8050026803c0170007e83b01b80bf05d82ce9c06e02f014009e046005c001fe0ee07202dc14409f8003fc1dc0e405d828813f0007883841bc0cd05002778417c0b404f826812c084e105b82d013e09a0470213fc1f20f4070835c170078e106482e01520a004c825be41c20de0680304168084ff078838419e0a00470183c41c80b40588294122084a401c40ca058026812408d0007f82dc1600a90500102000f907b03c41c20c905c4001820bb05b82d41600a0,0x19d4197d190c1899185d181e17ba1754172f170a169715d61532148d13f5136a12e0125611cc114f10d210620ff20f820f0f0e9c0e290db90d490cd90c6a0bf90b950b320ace0a6b0a0809a4094108de087b081807b5074f06eb0687062305c00569051204bb0464040d03b60360030a02b4025e020801b2015c010500ae00570000) else (0x6942000e407082c015c0ad03e01e008002eaa811e05b017807c03b010007c01da506702b813c00ffe07803901c20cd06482fc13e091028813c051ac429e08003f81b80a803e010007c01dd0434a10007e83901c20c105602440f1ac40fe05f02a007f2f869429c0e106882440fe06e02a003b4a0ae01700b005197cb4c160068824410006102f01500a0020be02000fe07d036018409a03b016d540b081b00d005c0280134092044007eb10b882000fe06e030814007c020f007202b80fe06f0327423819ac41dc0e406f834019e0cd04701fc0f606402b01535885f82c008003f81b80c205001f008358858410007f037015007c02000f803b5896980f206102e81640a97c04001fc0fa06c030816c079ac40b405602a74108083040f8078d6217f04001b80c2054028013c04000ed6208003f81b80c2054028013c07c0200076cc34a0ae03f81ec0ee05701700b6fc08003f81f40dc05b01f007f4a0e105f027c11d900ae04801c40a202eee07203781a00cf052823b3815c01f007eb103f817c0a804ffd070830417c0b00568280081e00ae02080c6b502b812001f007d54057024003e00fd6217104001fc0dc05401f008003e00e8003f41f40ec0708334179e0070d2837817c09f048da60880140060029010004401d6980c2041010c001fe0e406f034019e0a20476941c80c105882467010006102f01700a003c010007403400ce807203601920c604469d07003380e2051ba01a504f0240043d08e060e403f81c40de064e8470307201c40de064027d8010007d030816c0a002000fc001fe0e406f034019e0be0516b10b0053810006e03081500a004f010003b5881840be054027da60d985001800ae04000f806002e016808358850410007f037015007c02000f803b5885f813c08003f81d80dc04f01f5a60a0044018008002800f8060020008803bfc1f60f7072031c1450107e83d41c80b403a5a60480104043ac42fc08003f81d80dc05402780fad4024008202100feb102f815009e01f8003e41c20de06802d01400848003f41c20de06802d0140084,0x17b7172c16b9167c15e5156514e514a6142613e9135c12eb126b11f811af10ee106e0fee0f950f310eff0ec00e400db30d420cde0ca10c580c020bd30b940b310b020ac30a840a0409ad0998095b08f508c3085f08220798074f071006d10678061f05bb055704ca048b03fe037e030b027e023501eb01b90146010700c800640000)))) else (if page < 16 then (if page < 15 then (0x5a6020808403f88c366035be05e02dc1440a004f82741340910427603a81ae0cc06582f01600ada7835c0f405e02e016c09401ab0835c0f405e02e016c09401ad620d702d0152000e106b034014009b8003fc1ec0ee06b02fbfc1fa0f4070835817807c8003ec1c20d60680282000ff07883ac1bc0d605f6f8358137ac09f04d822fec1ac09bd602deb02ec13e09bd604f8274137c20dd06b0277f41c20dd06b7083741ac0cddd06b026f741ac0cbdf06e835bec1ba0d6fa06f03701ac0ca04d6b82e813809b04575035c1980cb04575035c19c0cb0456b033c19608bd60678334197c00dd06b8330139f80dd06b8330139fe0fd07d835bec1ac0cbfb06f835bfc1f60d605df80304150080b4c09003080872f83f0198071036eb10a701fc0f607703701ac0bc054028013f2f83c01c20ce05802b412208f028df010007d036017007e03b019f8008311969828010007f83f41dc0de06002f81680b304000f8060020aa814c0a401b00d005c02c014009a049007e232aa06cc23c05e02a00f804001f007742358955029c0e503701780a8050027803a000ff07c83b81bc0be05a02cf4a0ae03280bb1186cc074036d6206102f815003fac4b4c16004001e40c205e02a0140041ac4b4c16004001f40c2054028008003fac4aa811e02f015007c037010007c01d5a815c090027803ebf024009e00fd6255408f01780a803e01d808003e00eb6057027808203fb6057010407e01ffc06602b80e206d0175d02b813c04101fdd02b808203f00ffc03dc18e0b6,0x118b1159113410b710540ff00f8c0f5a0f100ec60e700e260dcf0dad0d7e0d5c0d470d180ce90cba0c8b0c5c0c3a0c180bf60bd40b8b0b4f0b130ad70aa80a790a3d0a0109d209b0098e095f093008fe08bf083207bf075b0746067805eb056b04de047a044a041803d9035902d90259021a01e80168012c00f000a7006b002f0000) else (0xd625540d285380dc06102a014009e02d0075a60d283901820b1030fc02f817a0b905a02cc1500a004f827411db307f02b807e01f8003fc1e20e405d828813f6982c205e02800c004001f008803a000ff07703901bc0be05a02cc145ac423e07602d01600a804f02480dc03fa507f03841820be040f4107e03e01020718002f81780b004c81034a0e505700bba11ac4aa814e03701900a8050027807c01d55023c05e025811c07c02000f803b2f838019805d02b4001fa0f907b03c41ca0d88003fc1dc0de06b830416fca0d806803341920c6d9069017e0bdbf05e82d81680b3f1077033c19a0ca06482c014408e04482100e30007883b819e0cd06482c014408e04201c7801900710288137f815c04101f807e000e106803341920c105a02c01440a004882100900108003841a00c905a027c109dc0e806f834019e0c9048823810fe20ef068033c19a0c905102441080710245d00d283901a00cf0510278108021d625a60b002000c205e02a014009a020d005a02c01520a204f8246000f9070834016809f0425c00fe07103601a00a004f02080c3c41c80de067833414408e0426b12aa04781740b602f015007c02000f803b58955029c06e02f01500a004f024803bc41dc0de067832414408e04278833c1820b4054828812208e0426232d306cc1fc0e504001fc0f207203701840a805001f0083c419e0b405482881400910470212000ff07d03b81ba0befb07603701a00ce06683101235502fe0ce03701780a004f01800800236a02000f107083781a00cd0208084023d08e0617e0b8039010007f03c81c40dc05e028013409203e0187703b01be0d006783341940c40476b10bf02000fe07d03c81b80bc05401f7883b81d20df068033c19a0c905102380e3a00c906082d01600a204882381080108003fc1c80d006782f814588c36607f02080ffb81c80de068033c14408e0424001fe0f107703841a00c105f0283fc1e20e407082f81680b30516232d306cc2800c004000f806002d014808358850410007f03701840a003e0106b12aa05380dc06b02f01500a004f00774238185fc1c80b405282100fe06e033019009e04d01d80b758955029c06e03381780a8050027803b4a100072030417c0b00548280109a405702400c202e010ff83f41f40f407883b01b9e20ee06f033c19a0c90510213b81bc0cf0648288122084,0x1aec1a5f1a131989194c18f51882181117911747170816be168e1601158e154f14f814a11458142813ec135512ca128e125211a0114910d9104f0fdc0f5c0f060eaf0e3e0ddb0d4e0cce0c6b0bfb0b3a0aca0a800a1d099d091d084f07df075f06d50658060105c2055f04ee048b03fe038b030b024a01ca0159010f00b900560000)) else (if page < 17 then (0x22207f03901b80a805002780f804001f0074001fe0fd07703b017c0bc05dd0018008001e00dc06603001065f2d315f82200e1068814009e0300106802c01440a004f8244119ac410007203701840a805002780f804001f007622057028805d748b520a2ba05a70517903901c40d406900c002400d4e06701c80dc05e02a013c09a0490074a00d003801b80c0052011003ff83e81f00f107703981c20d006081071181fc07e01f8003f41f20c105f02d01600a00207f83f41e20ee06f02f816ffe0bf05a02cc13f4006002000e203e01b80a404155029c14c03701780b8059028013c09a04a024803fc41c20d8067830413f5502c206802c01400920300100044011a00b405802a412208e0420103640408003fc1e20ee06f033c17c0910474001fe0ee06f030417c0bb05bf7034019e0c1051027c10804e00f65f0d203041760b705a82a814409f0426082ec16e0b4051027c11c084d90697a01820b505802b4152088d2040017c0b505801035883f81c005f02a67830416e0b4051027c109ee0d705f02e814009f04e022b5883800be054027e940fc01efe07e02b81020410176941f20f107683a41c96982800c005602a010007d01f00c0041980ac04d82374a0ffd625a608f018407c02000f803b2f96981c00cc04001780a004f01f008003e00ecbe5a60b0038019808002f0140041ac42c008003081700a002000fe5f0b803c01c20de05002000dc05001800b74a0c105f827f5896982c008003e81840a004f0107f83f41e20e406f02f8145ac429c07b03b81b80bc054028013c01db20d283f81e1a5072038419e0a904f82474a17c0a704041e00e407003341820ae04882000fe06e03601a40bc04f01e00bbc01c80ae04001b8053a508f02b813c09002f015005dbe0d70530238110087cbe160070033019008002f0140041ac423c05e02e81640a803e010007c01da501fda62aa04400a0041016808002200ed625540d285381fc0e405702400c805e02a014009fa5078030407fa507c83a01920c105f02e015c0a9050027c12208e0067030b804041e00c1037014006002d,0x17e6175b16f71693161315bd152314f114cc14a7144513c7136312e612b4124311ed11b1114d10a6105d0fdd0f7a0f640ef30e8f0e1f0d9f0d3c0d260cd00c860c470bf10b8e0b4f0b2c0ae30a990a1909ea09d4096e08d4086107fb076e073e06cb067505f505c5056e046e042503c1037803050285026f01fc0155012500730000) else (if page < 18 then (0x17e08003841a00cf06082b810007f03700b803da40bf03841bc0c005702000fe06e02f014007c02e010004401d88c36617e0a0030010007f037017807c0300106b107083640fe07702a00df5885f810007f03701780a803e01d80dfc41c80d0067827c1091107f02b810007103780b804000ed204441fc0cf05702000a0030017008003e00ed984441fe0ae02080b804000eff078833c1680b304f821003d7008003841bc0d005a02b813e08003881b80a00300176cc1c20de05f02b813e08e0176cc1c20de05f02b813e09101769d088838019c08003881b80a80200076232aa06cc222080038815008202000f803a000ee070833c15c0a0038814008002e010004401db308f03f815c02e010007c01de20ee06f033c15c090038814405d1008003b81c20cf05702800a0030017008002200e8003c41c20de06e836415c0a0017004401a00b004e9028011f078830015c08003f817807c030017008002200eee068033c14009f0426b10d903b81c20cf057028010003e01e00e005c02000f804401d0007f83f01dc0de06e83641ae0d00678272000ff07e83b81c20d00678283641a407703841a00cf048821009d88c2fc08003f81f40f206e02f015003fb30d204001c20c1057024010808003701b00d00310177c83c41c20cf06082d0109e20ee074037819e0c90630310109980c5052eb1311955036611e02a013c07c02000f803ba11ac4b4c06e032014009e03e010007c01dbbc1fe0c00420206000ff07e83d01d80e106b4001fe0fd07c83941c20b803c6901fe0bf05a027ff41ee0f107703a81c20de06b833ffc1fa0f807883b81cc0de06b02ffb59d041e20b404202040e2061ed66230d2035c16a0a1040e5f0b003c41a20cf04001780a0020f107282e01600ad054829b041780ae05001c4082031f106802e01600ae05682a414009904202000e206e02800f805c0200085702b0150071018e902000c1057028012008404001c40dc06c03400c7fc1e20ee06783041760b7b002000c2057028008003e019b50554088027013005001800b40400110074400a0030016808002200e005d800e206102f015c09204101065f2bf04401e20e106881400600200074001fe0ee06f02f814009f04d021ffc1ec0f1077030413fe20e506e03341940c9ff07e03e41e20e70720362f808003e81e80d806501d80d6880640260117fc1e20de0678334194087f1077037819e0cd065021e8e000fd07d03b01c20d605e5f810007f03d01b80ae03e,0x1c3d1ba51ad91a3f19e61966191d18ac181417b0174d169b163715d3155314c6142113bd134d12a81203114410fb102d0fa20f3e0ecd0e4d0d9b0d450cd50cb30c260b990b5a0b030a9f0a6209f20982091c08c3085007fa07a406bf068305de058805240497043303cf034f02de0295024c01f601920162010c00b600ae00570000) else (0x6cc34a10007f03e41c80d8064830017a0b405882b81580a505080e405da50a004001fa0f907883bc1c80e106b834019c0cd064830016208403e0180041600ae03800bab80e00500175701c008002eae04f81c005d5c0700170086b81000700175701fc0de04f0177883841920c105a02b80f20770175380e206e02f016c09e04d0075f81e20e106082d415c08003f81b80bc03e0175a804e0260082021008c001c20d006082b814009103f81dc05c01ebf03841bc0d0067830415c08003f81b80bc03e0170083b01820b505802b815a08f017004401a009f107282f016a0b005682335885f81e20e106f034019e0c105a021010007f03701780a803e,0x7df06f905f905ca059b056c053d050e04df04a3043303cf033702eb026001ae012400ce0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1170 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<4019 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank) i else 0x8002000000000000000000000000000000000000000014200001001000201201250220000000000000000000000000200400000000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4020 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4020 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4020 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4020 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4020 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4020 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4020 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4020 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4020 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4020 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4020 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4020 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4020 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4020 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4020 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<4020 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<4020 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<4020 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 18, refAt (1152+i.val)<4020 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1170) : refAt i<4020 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<4020, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1170) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4020, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1170
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10d81ab804360a2e010d848180436120a06c88077c0c0401df07050077c22840e11009d844280276017a009d823980276098e009d84398027606be009d80ec802760862009d824a8027611c6009d826d802760e46009d843780276011e06908025c2214009700bd0025c21cc0097034f0025c12e4009708530025c23840097046f022040106110a004181a88010609960041826e8010610e200418343801060956004184298010610de004180ec8136a005b08850016c1384005b04e50016c0d9c005b04810016c1354005b031f0016c11ec005b047d03214007e00820674800dc22140037034f000dc02f40037029d000dc0ab400370635000dc117c00370353000dc11f4003708dd000dc0d4400370873000dc138400370783000dc133c003702f7000dc0a9400370469000dc139400370367000dc0d7c00370719000dc1e1c00370007000dc090c003704bd000dc092400370551000dc103c00370327000dc09ec003705b3000dc0d54003700eb000dc01040ce9000784428001e06620007805e8001e10e6000782708001e09ca000781b38001e0902000781b48001e08c6000782398001e098e0007813e8001e04fe000783378001e06aa0007806c8001e0082000780038006e10ae05ae800ac2214002b0355000ac0924002b040f000ac0cbc002b0473000ac131c002b034f000ac092c002b04c3000ac0d7c002b0873000ac1384002b04e5000ac0d9c002b0743000ac1dcc002b0015000dc100400370323000dc0c6c0037031f000dc02f400370481000dc0da400370361000dc13d400370329000dc115400370449000dc093c003704d5000dc0d8c00370811000dc0644003700cd000dc036400370865000dc0bc40037001b000fc1544003f0327000fc16c4003f0775000fc0554003f00f3000fc1b8c003f0161000fc16fc003f03a7000fc1694003f05f3000fc0164003f004b000fc1c6c10a5001b84428006e05e2001b81778006e0996001b826e8006e10e2001b80168006e0f0e001b800d8007e003e009d80d880276033a04ec8016c0bd4005b00bd0016c0334005b03550016c0c74005b04730016c0d94005b05af0016c03b4005b00ef0016c03cc005b05c70016c16f4005b05bf0016c1afc005b03810016c1594005b01b30016c0274005b03570016c2294005b088b0016c0434005b002d020e4090e017a024381568090e053a024381528090e069e024380ef8090e0892024384428090e10e6024382708090e09ca024381b38090e0902024381a78090e017a024381528090e053a024381568090e03be0243822a8090e09aa0243847a8090e06a6024382348090e08e6024382638090e06be024381b18090e0de6024384328090e03220243812180ade05ea02b7815b80ede099e03b7825e80ede019a03b782b380ede0f4a03b7819380ede0ea203b7817b80ede08fa03b781db810f60ee6043d83c3810f60986043d800a810f60b66043d80768171a056f0885015bc02f4056f0363015bc21cc056f04e1015bc1394056f0367015bc1204056f0455015bc1354056f0191015bc0ab4056f029d015bc11a4056f034f015bc0a14056f07a1015bc0d54056f02f7015bc11f4056f0351015bc1e1c056f00cf015bc0104056f08f102d64090e110a0243805e8090e06c6024384398090e09c2024382728090e06ce024382408090e069e024381528090e053a024381568090e03be0243822a8090e09aa024380c88090e11ea024381a98090e10ca024381af8090e0de6024382348090e08e6024382638090e0ad2024382a98090e097a024381938090e050a024383d08090e06aa0243817b8090e08fa024381a88090e0f0e024380678090e0082024384788090e0b66024382d68090e0b86024380768090e0006024382e38090e06f6043680efc221403bf078300efc077403bf04bd02b440776110a01dd83de80776110e01dd81db8100203b3088500ecc21cc03b3046f00ecc1df409bd0195817c8065608e6019582638065606ca019581a7806560d7e0195824e8065606a60195847a80d72031f041700c7c1184031f074103a74062e110a018b84398062e08de018b83be8062e09be018b826d8062e10de018b817c8062e017a018b82398062e098e018b81af8062e0086018b80cc8062e0d16018b83278062e026a018b84718062e11de018b81a98062e11e6018b8229823aa01930477021e4030600a20868805ec2214017b0873005ec1384017b04e5005ec0d9c017b0481005ec0da4017b0463005ec0d3c017b04d7005ec1adc017b0345005ec0ff4017b082f005ec211c017b07e9005ec0d8c017b0915005ec246c017b0431005ec063c017b0195005ec20dc017b066f005ec1354017b091d005ec0c84017b091f005ec1824017b0351005ec02f4018308350060c0764018302810060c15c4018304cf0060c12f4018301df0060c03240183047f01ad402f6110a00bd8439802f609c200bd8272802f606ce00bd8240802f609ae00bd8417802f606c600bd848a802f6123600bd80ca802f609aa00bd805e8030608aa00c1835b803060fd200c182118030607fa00c181a780306068a00c1848f803060c1200c181a880306123a00c1819080306106e00c181a080306056e00c1814380306051e00c182078030609ce00c1846180306019200c181ac80306048608c4805ec2214017b04d7005ec20bc017b0363005ec0d7c017b0873005ec1384017b04e5005ec0d9c017b0919005ec0d4c017b06f3005ec0ff4017b06b7005ec1fa4017b034f005ec0d14017b091f005ec1824017b0813005ec023c017b0351005ec0c2c017b091d005ec0c84017b0481005ec2454017b091b005ec0654017b04d5005ec0da4017b0463005ec063c017b066f005ec20dc017b018b005ec211c017b0431005ec245c017b0341005ec202c017b04d1005ec0304017b00bd00eec0d6403bb035b00eec0a0403bb026d00eec165403bb028f00eec09cc03bb02b700eec14e403bb092100eec1ce403bb06b900eec0c4403bb01dd02ecc248c0bb1) (ReplayFast.packedGroup 3 0x4550037c02f400df02ad0037c0a7400df02ab0037c0cc400df08730037c138400df04e50037c0d9c00df04810037c0da400df04630037c132c00df04dd0037c21c400df035f0037c08c400df01cd0037c072c00df069d0037c168c00df03f50037c123c00df027d0037c09fc00df03390037c133c00df066f0037c0d5400df00590037c022c00df05ef0037c037c00df00d70037c13b400df04d30037c01bc033b08b5033840436110a010d805e804360556010d814e804360096010d80218043608aa010d815680436055e010d8152804360996010d826e8043610e2010d823980436098e010d81a7804360b5a010d82e18043611b6010d817a80436046e010d822080436039a010d80e580436113a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6f8046801be02a6006f805e801be055a006f814e801be0556006f8234801be10e6006f8270801be09ca006f81b3801be0902006f81b4801be08c6006f8478801be01de006f80378035e0f2e00d784678035e044e00d781118035e0ce200d782668035e09c600d780328035e011600d7802a8035e00a200d783378035e050603548037c221400df) (ReplayFast.packedGroup 0 0x1be110a))))
def a0 : List (Nat × Nat) := [(3,0x7883a41ca0ae04001840bc05002480b8040011), (10,0x3480ee07603901be0d006783341960c405702a014c079034012405c01f), (13,0x1e20e906f033c19a0ae04602000c202e), (15,0x4400e2049014808002200e), (22,0x6230d204001dc0d00678244108060), (32,0xae04800b804201f), (37,0x4001dc0e106782b80a0040017008002200e), (55,0x4441e20e9070833c1820ae0400140082030017008003e00e), (78,0x1b307882b810005e028010406002e010007c02200e), (94,0x2b80e002e), (96,0x9401a008203701800a4022007), (100,0x1f00f50788390168071), (119,0xff07883b819e0c1057010407e01f), (134,0x8803c41d20e1067830415c050017008002200e), (197,0xd984001c20d005701e40a004902080b802200e), (199,0x8003f41e80ec070033017809c), (202,0x3c41c80d005700b802200f), (236,0x2fc86cc15c02e), (238,0xf107703901bc0cf066832811a084), (239,0x1e20ee07603901bc0d00678334194084), (289,0x7883a41c80cf066832815c02e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x35d009dc0d3c0277045f009dc04ec031704d900c5c0edc031703fd00c5c211c031706cd00c5c12e40317050f01a4404ee110a013b81a7804ee06ba013b822f804ee0602013b805e804ee10e6013b8270804ee09ca013b81b3804ee0902013b81b4804ee08c6013b81af804ee08d2013b812a804ee11ea013b809d8062e08de018b84298062e0992018b84268062e0856018b842c8062e0c4a018b819b8062e0536018b814e8062e064a018b81128062e0fb6018b81168062e0442018b81b18062e099a018b82808062e0326018b847f8062e11f2018b80c28062e027a018b83378062e00aa018b83138062e0be2018b80808062e08ee018b81aa8062e03a6056e809ec0fcc027b02bf009ec09ac027b05090298404ee110a013b81ae804ee04aa013b81a7804ee08be013b805e804ee0872013b832a804ee0c7e013b81a8804ee053e013b8151804ee0f9a013b8365804ee0276013d8104812e202770885009dc21cc027704e1009dc0d3c027700bd009dc10e4027703a7009dc115402770255009dc18fc0277029f009dc14d402770467009dc139c027707cd009dc133c027704e5009dc0d9c02770481009dc0da402770463009dc1f040277066f009dc03fc02770681009dc1c1c027707ed009dc0c9402770327009dc0cac0277045f009dc182c02770363009dc0cdc02770469009dc0c0402770473009dc131c02770043009dc23ac0277013d009dc04ec0317018300c5c1c94031708ff00c5c062c099103b7844280ede060203b7826c80ede0e5203b781fe80ede081a03b7838e80ede0fd203b7821080ede107203b7826f80ede0dca03b7806b80ede09b603b7840a80ede10de03b781aa80ede1032068a81d3c2214074f045501d3c0954074f063f01d3c0a7c0a55034d80a880d36090a034d804a813ea05fb0885017ec21cc05fb04e1017ec0d3c05fb046b017ec108405fb04d9017ec0a0c05fb04cf017ec079c05fb043f017ec02f405fb0361017ec139405fb0367017ec120405fb0369017ec118c05fb04f7017ec0d7c05fb0221017ec212405fb01c7017ec12cc05fb04cd017ec0c8405fb02a1017ec0ac405fb0259017ec097c05fb01ed017ec135405fb05fb017ec134405fb08b1017ec0d8c05fb0913017ec0c6c05fb01c5017ec111405fb020f017ec070c05fb0405017ec156c05fb0579017ec0fbc0e7101c584428071609ca01c581b380716090201c5826a807160d3201c581108071608d601c581b48071608c601c5817e80716063a01c5829f80716080a01c583b380716038a034d819180d360802034d83f180d360c5e034d833780d3601b2034d80a580d360b62034d80c0816da063b0699018ec0bec063b01bb018ec134c063b0095018ec0344063b0151018ec13ec0909031b821080c6e09b2031b81a6812fa0413034f0104c214c041303490104c143c0413056b0104c1464041301fb0104c14040413020f0104c082406370445018dc0f24080901fb8287807ee03fa01fb80ff807ee03f6031b83fd8111203db088500f6c02f403db02b100f6c0a8403db087300f6c0d3c03db031300f6c17ec03db036300f6c01f403db044500f6c06e403db040500f6c0adc03db085300f6c15ac03db051900f6c0d2403db01ed018dc083c0a0102b7844280ade00ee02b7803c80ade09c602b78424813320373031300dcc070c037303d300dcc138c03730077028c401f6110a007d8189801f60372007d829f801f6080a007d83b3801f600fa02b7826680ade109202b780fe80ade082a02b782ff815aa00fb0313003ec01e400fb007d015bc214c056f07eb015bc138c056f020901a4406e6062601b980dc80ade079202b7826680ade00f2056a80e3c2214038f046b00e3c071c056f02f9015bc12dc056f0877015bc1924056f0577015bc0bd4056f062d015bc195c056f0549015bc20c4056f0445015bc0f1c08510283844280a0e03ce0283817c80a0e04c6079e813dc221404f70913013dc21cc04f704e1013dc139404f70367013dc11cc04f70365013dc0d7c04f70787013dc1c440da502498442809261226024984398092609c2024982728092606ce024981af80926069e0249817b8092608d6024983c381b4a0487059f0121c06ec0487083d0121c0fb4048703bd029f408060372057a80cec2214033b087300cec0d3c033b031300cec2194033b023f00cec110c06a5015380708054e02b2015380a181782021b024901214037e09c200df82728037e06ce00df82408037e06d200df82318037e06d600df827a8037e07e600df81fa8037e04fa00df81fd8037e0f66066e8063c2214018f08730063c1384018f04e50063c0d9c018f04810063c01bc018f04d50063c0c7c018f00bd0063c0ab4018f029d0063c11a4018f035f0063c0d3c018f03530063c23d4018f084d0063c1144018f045f0063c2354018f048f0063c12e4018f04c90063c035c018f06350063c1964018f04cf0063c11bc018f04e70063c22dc018f00c7006fc12d401bf0841006fc001c06a1006f8442801be063e006f805e801be055a006f814e801be08d2006f8439801be069e006f80378037e06a600df831f8037e109a00df82378132200df08850037c0d3c00df08730037c02f400df04690037c0aac00df029d0037c0ab400df032b0037c00b400df03510037c115400df08dd0037c11cc00df04c70037c0d7c00df06bd0037c012c00df006f006fc010c01bf04c9006fc076401bf04db006fc21bc01bf00d7006fc238c01bf064f006fc1acc01bf0359006fc0a1406a900d784428035e017a00d784398035e09c200d782728035e06ce00d782408035e069e00d7845e8035e032603628037c221400df00bd0037c0aac00df029d0037c012c00df00430037c115400df02ad0037c0a9400df03610037c21cc00df04e10037c139400df03670037c120400df03690037c118c00df04f70037c0d3c00df010d0037c01bc01af0199006bc065c01af0193006bc19bc01af0671006bc13bc01af060d006bc0af401af0201006bc18441175) (ReplayFast.packedGroup 3 0x1d3809d8074e06a601d382398074e098e01d3835e8074e008201d3812a8074e08d201d384398074e09c201d382728074e06ce01d382408074e06d201d382318074e086201d382158074e088201d384638074e0d0201d3846d8074e0cde01d383388074e0fda01d384788074e01de01d383ce8074e044601d381138074e09c601d382668074e00ca01d3802a8234a0097035d0025c1154009700bd0025c062c009708dd0025c04ec009703530025c11cc009704c70025c1af4009700410025c0d44009704b90025c0bb40095018b84428062e0276018b81a98062e06ba018b81a78062e09b2018b83948062e07fa018b82068062e0fd2018b80208062e09be018b812b8062e09b607c6809dc22140277))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4730116c131c045b06bd0116c0104045b03510116c170c045b05ad0116c21cc045b04e10116c0d3c045b06730116c1a44045b06510116c0d64045b008f0116c1714045b07830116c0dc4045b04e70116c002c086d01d384428074e031601d381ae8074e069e01d3805e8074e0caa01d381a88074e084601d380258074e008601d3822a8074e11ba) (ReplayFast.packedGroup 0 0x116c2214045b00bd0116c2374045b))))
def a1 : List (Nat × Nat) := [(37,0x3b81c20ae048013808002e), (55,0x3c41d20e106782b805c020), (62,0xc4610007883041680b0050027c13208e04201fc0e203f), (99,0x3c41d20cf05700b804001e), (107,0xc0057020408202e), (111,0x31196983660fe07883a41ca08003f81c80e206102a014007c020), (134,0x7883ac1d20e4067833415c02e), (157,0xe1057027c09c02e), (158,0x2000fe07c83a01ca0e106c82e016c0b5), (169,0x17c04001fc0fa07903601940c205b), (197,0xf007082b809c02e), (206,0x2000c105e02e01680b005701fc07e02e), (220,0x62308002c014009f04e826c0fe03f), (226,0x65f07003301820bb050027c13209104202000fe07103701500a004f024810407c037), (227,0xd0064030417c0b4058027c122084), (233,0x3901c20c105a02b809c02e), (246,0x3c41a20c105a02c015c0a004f823807e02e), (253,0x1820bd05c82dc1680b3050027c11c084), (256,0x3d817c0b805b82c813e099), (260,0x2000c105a02c015c0a004f823808002e), (278,0xb4c11007883b81bc0cf06002b812008001f00c005c01f), (289,0x7b835c17c0ba050027c138099), (292,0x69015c09f04782000fe061028013c07c02e), (317,0x3480ae04802000fe061028013c07c02e), (321,0x3c41920c105a024411c084), (347,0x62306082d013e08e04201fc08203f), (382,0x6082ec1680ae04f824408202e), (397,0x1820b605a02cc0e2041), (398,0x358827c13209703f81c40c20540278124082037), (422,0x3580fe07102f01600ae04f024810406e016), (467,0xf1070837019e0b4050027c108071)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8d811c802360462008d8046809160332024580cb80916032602458337809160ce202458277809161172081e8046c2214011b004b0046c02f4011b018b0046c11a4011b08730046c11bc011b04c90046c0f14011b03c30046c132c011b04dd0046c21c4011b013b0046c0d4c011b08530046c112c011b035d0046c01bc011b04550046c0d3c011b02550046c0934011b08cd0046c2374011b03510046c11cc011b04c70046c1af4011b04370046c130c011b02570046c08f4011b02990046c0234048b00190122c0914048f07450123c0a54048f058b0123c0ef4048f074d0123c10ac048f052d0123c1384048f04e50123c0d9c048f035f0123c134c048f000f0123c0ae4048f02310123c08e4048f05610123c0eac048f00430123c1204048f03690123c118c048f08f10123c03bc048f05a30123c1a3c048f07370123c1cf4048f05c50123c11c4048f03f90123c138c048f06710123c004c048f0247015fc1024057f0065015fc13b4057f0355015fc015c01150299844280a6610e60299823780a6610a60299805e80a660086029981e180a66078a0299826580a6609ba0299843880a6608e60299826380a66113a029982e180a6606ae0299817880a6600060299842280d52048b08850122c0934048b035d0122c062c048b02550122c21cc048b004b0122c11bc048b08530122c02f4048b04690122c1324048b042b0122c0f14048b03c30122c132c048b04dd0122c21c4048b013b0122c0d4c048b044b0122c01bc048b02570122c08f4048b02b90122c08c4048b04550122c1584048b034f0122c2334048b03510122c010c048b04730122c131c048b06bd0122c2374048b03610122c1384048b04e50122c0d9c048b04810122c0da4048b04630122c13dc048b08af0122c0fc4048b0245014cc168c0533042d014cc23c40533089d01ab40a56110a0295819380a56049a029581ae80a5603160295812a80a5610e60295802580a5608de0295842980a56017a0295823480a5609920295821580a56078a029581e180a5609960295826e80a5610e20295809d80a5606a60295822580a5600de0295823980a56098e029581a780a5609860295812b80a56047a0295815c80a56066a0295811b80a5604620295821b80a56119a0295835e80a5608aa0295827080a5609ca029581b380a560902029581b480a5608c6029581af80a5609a6029583aa80a560ea6029583ac80a560e9e0295800780a560b160295833880a560b02029581df80a56032e029581b180a560fa2029582bf80a560de60295827180a560b76029580ad80a5600ca029580b28177a04af0885012bc0d7404af024d012bc062c04af0255012bc115404af0561012bc0eac04af0873012bc012c04af046f012bc214c04af00bd012bc11a404af034f012bc233404af0351012bc010c04af013b012bc0d4c04af0473012bc131c04af06bd012bc237404af04c9012bc10ac04af03c5012bc0f0c04af04cb012bc137404af0871012bc112c04af04e1012bc139404af0367012bc120404af0369012bc118c04af0535012bc14ac04af08db012bc0f9404af076b012bc1d6404af0671012bc065c04af08f1012bc1e5c04af0583012bc089c04af0701012bc09b408e1024d84428093610e6024d80258093608de024d842980936017a024d80c58093608d2024d8264809360856024d81e2809360786024d82658093609ba024d8438809360276024d81a9809360896024d81ae8093604aa024d822a8093609c2024d82728093606ce024d823980936098e024d81b28093606be024d81a780936066e024d814d809360546024d814c80936052a024d81b1809360fa2024d8379809360326024d84838093602de024d80088093605ee024d835f8093608f6024d82a7809360aee024d829a809360a56024d80e98093606da024d8177809360986024d81dd80936086a024d81f280936048e04fe80e9c10dc03a704c500e9c0bcc03a703af00e9c164403a7075300e9c09340e9100118379800460b76001182e3800460cd60011836c80046001e0011800680046086e00118008813b2009708850025c0d740097018b0025c09540097013b0025c0d4c009704550025c02f4009708730025c1384009704e50025c0d9c009704810025c0da4009704630025c11cc009704c70025c0d7c0097034f0025c1954009700410025c1af4009701d30025c12e4009708530025c012c04af0441012bc231c04af02ed012bc0cdc04af029b012bc1a0404af0363012bc1fe404af08df012bc1fb404af06f3012bc05bc120101d384428074e03a6025781fa8095e07e60257809d8095e06a6025782398095e098e025780c58095e06ba025781a78095e017a0257832a8095e0d7a025780208095e06a20257812a8095e08d20257822a8095e10e6025782708095e09ca025781b38095e0902025781b48095e08c6025780218095e045a025782158095e0882025784638095e0c6e0257829a8095e0a56025783408095e0cde025782678095e0d96025782338095e0fda025783988095e01fe0257812b80afe11b602bf847880afe0f2e02bf811180afe09360866812bc221404af0351012bc02f404af0043012bc11cc04af04c7012bc1af404af0041012bc21cc04af04e1012bc139404af0367012bc0d7c04af0337012bc0a6c04af0133012bc0d8c04af07d1035d408b6110a022d81a8808b6017a022d8021808b608e6022d8263808b60d7a022d8020808b608d2022d8439808b609c2022d8272808b606ce022d81af808b60992022d806b808b603b2022d824a808b611c6022d826d808b610de022d81168095e066e0257814d8095e06c60257846f8095e0de60257834a8235a03a7088500e9c04ec03a7035300e9c11cc03a704c700e9c062c03a7035d00e9c0d3c03a700bd00e9c195403a706bd00e9c010403a7035100e9c11a403a7045500e9c21cc03a7035f00e9c108c03a7004b00e9c010c03a701d3012bc132404af00d7012bc125404af08e3012bc08b404af01d9012bc136c10dd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x8850025c02f4009703610025c21cc009704e10025c1394009703670025c1204009703690025c118c009704f70025c132c009704dd0025c21c4009704730025c131c0097034f0025c0d74009704550025c04ec009703530025c062c009704690025c09540097004b0037c0f1400df03c30037c11bc00df08530037c132400df044b0037c10ac00df006f0046c0934011b08cd0046c2374011b03510046c1af4011b00430046c0234048f036d0123c0bcc048f04c50123c0854048f0247012bc23c404af08db012bc16b404af089d012bc08f404af000b012bc0d5c04af02b9012bc0a4c06b5024782158091e04aa0247822a8091e06560247811c8091e048a024781188091e0a6a024782958091e0c86024784688091e076a024783a981632048b08850122c10ac048b02550122c1154048b07970122c1684048b05810122c1e74048b023d0122c0ed4048b03f30122c0fd4048b02b90122c1634048b04750122c1d240e7502398442808e608560239812a808e608aa02398467808e6047a02398118808e60572023981448207a042b0199010ac065c042b0193010ac19bc042b0671010ac13bc042b0215011cc0af40473059903b640236110a008d8439802360096008d82378023610a6008d805e802360316008d8234802360992008d82158023606ba008d822a8023606c2008d82708023609ca008d81b3802360902008d81b48023608c6008d827b8023608e6008d826380236069e008d82618023604ae) (ReplayFast.packedGroup 0 0x97))))
def a2 : List (Nat × Nat) := [(8,0x1ac4b5055408f027813809804001fc0dc05401f008003e00e), (37,0x7082b809c02e), (233,0x15501d40de06e834019e08e0468224108006), (266,0x76b3a083a01c20c105a82040e2041), (278,0xf106f033c1800ae048010405c01f), (284,0xff07e83c41dc0e8070833c182041), (290,0x3fc1e20ee074038419e0c105f022810e041), (332,0x8803a01820b505802b80a002e010004401c007)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbf000ec1ee4003b017f000ec16d4003b0693000ec04fc003b0087000ec1204003b0369000ec118c003b036b000ec0d84003b04f5000ec139c003b001d0093c19bc024f01490093c1e9c024f01470093c1b64024f015f024340076110a001d82658007609ba001d84388007600de001d81a980076011a001d81a780076024e001d82228007610e6001d82708007609ce001d8025800761226001d804080076017a001d80c98007609ca001d81b38007606be001d823980076098e001d83628007608ca001d8215800760606001d8042800760082001d801080076030a001d826780076017e001d83dc8007602fe001d8349800760672001d82da80076027e001d81328007603ce001d800e806a6010e01a98102806a60c1a01a98138806a6091201a98299806a60a7201a9831e806a6066201a98152806a604fa01a9813c806a605aa01a983a8806a60f7e01a98207806a60ee601a98317806a6022201a980b0806a6080201a981ab806a609c601a980d5806a603b6055e8093c2214024f08730093c1384024f04e70093c012c024f09130093c0d7c024f04e50093c0d9c024f06c50093c02f4024f01930093c01bc024f00810093c11cc024f04c70093c0d4c024f04650093c10ac024f03030093c0214024f00410093c0084024f04cb0093c1374024f08710093c0234024f01850093c133c024f00bf0093c1ee4024f017f0093c16d4024f033b0093c1a4c024f03390093c02d4024f013f0093c0994024f00830093c021c024f04810093c0da4024f04630093c07e4024f04d30093c1214024f014d0093c0524024f04cd0093c19bc024f00310093c1efc024f03350093c1c1c024f021b0441400c6110a003180ff800c604ca003183b8800c60eb60031819d800c603ce0031805e800c610e600318270800c609ca003181b3800c60902003181b4800c608c6003181b5800c606c20031827a800c608e600318263800c6069e00318198800c6024e00318298800c608ee003180ab800c6043600318441800c60a520031811f800c605220031817a800c603520031810f800c606ae00318261800c609c6003180188175a02af067100abc113402af0157024340616110a018581328061603ce018580258061608e6018582638061606a6018582328061612260185805e8061610e6018582708061609ca018581b3806160902018581b48061608c6018581b08061609ea018581af80616069e0185818c806160c6e018583e78061609ce0185805d80616037a018582228061603f2018583ad806160a72018581928061604da018583378061612220185834980616030a024d80bf809360bde024d807e81f9a03f306c500fcc120403f3036900fcc118c03f3077300fcc106c03f3090f00fcc09d403f3017f00fcc1b3c0ce101bd8137806f6034a01bd829c806f6094201bd81f581d42011b03c50046c0f0c0895006f8442801be0856006f805e801be0326006f8025801be1226006f8439801be09c2006f8272801be06ce006f8239801be098e006f81af801be069e006f803780236011a01bd80de807e606a601f98432807e603d201f98190807e6018a01f9805d807e6017e01f981a8807e606b601f981ac807e603ce07ce80f4c119403d306f700f4c1b1403d305cd00f4c174c03d307e500f4c05bc03d3069300f4c20740b6901bd8442806f6011a01bd8037806f6085601bd805e806f6032601bd8025806f6122601bd81af806f610e601bd8270806f609ca01bd81b3806f60d8a01bd8239806f6069e01bd8180806f608a601bd833e806f603d201bd80de807e605ee01f98387807e6056e01f98132807e6121201f98475807e6030605b680f4c221403d3042b00f4c02f403d3046900f4c0d3c03d3030b00f4c04a403d3012d00f4c010c03d3067900f4c228c03d3046b00f4c09940c9101bd8442806f6009601bd8489806f606be01bd8439806f609c201bd8272806f606ce01bd8362806f608e601bd8263806f6027601bd8130806f6112e01bd8267806f6016207b8809dc221402770453009dc012c02770913009dc0d7c02770873009dc1384027704e5009dc0d9c027706c5009dc02f402770473009dc131c0277034f009dc23ac027707cd009dc04fc027707b9026740236110a008d8037802360856008d805e802360326008d8234802360096008d84898023606be008d84398023609c2008d82728023606ce008d836280236063e008d823980236069e008d81e2802360786008d8046804ee06a6013b8229804ee02da013b80c5804ee048e013b809d806f6121a01bd8189806f600ee01bd803c806f609c601bd8266806f603d201bd80fc806f60c0201bd8425806f6056a01bd80f3806f60bfa01bd81df806f60ab201bd80de809360766057c8123c2214048f04530123c0bdc048f070f0123c079c048f02650123c21dc048f05770123c14d4048f05fd0123c0884048f02130123c0eac048f03b90123c18c4048f03e902c24084e110a021382298084e0802021381d68084e0b0a021383a581dc20317067900c5c084c1151016d8025805b6017a016d805d805b6017e016d81ad805b6089e0358809dc22140277017f009dc05b402770453009dc012c02770913009dc0d7c02770873009dc1384027704e5009dc0d9c027706c5009dc0c7c02770473009dc131c0277034f009dc1ee4027707ab009dc225c02770359009dc0d4402770535009dc14ac02770269009dc11ac027701e7009dc15dc02770755009dc06840c61008d8442802360786008d81e2802360096008d84898023606be008d84398023609c2008d82728023606ce008d8362802360996008d826e8023610e2008d823980236098e008d81808023608ca008d8432802360022008d80b78243200df08850037c02f400df01930037c012c00df09130037c0d7c00df08730037c138400df04e50037c0d9c00df06c50037c0c7c00df04730037c131c00df034f0037c073c00df01c90037c110400df03510037c0d4c00df00c50037c010c00df08650037c1eac1219) (ReplayFast.packedGroup 3 0x1d813280076011a001d80c280076099e001d805f800760f72001d805c8007602fe001d805a800760d26001d82da800760672001d800e800c6024e00318337800c60352003183b9800c60db2003183ab800c6090a003180a6800c60a7200318266800c604e200318222800c60362003180188076e0aea01db81788107a035306cf024f4049e0902012780a48049e0f460127824f81b62003b0885000ec012c003b0913000ec0d7c003b0873000ec1384003b04e5000ec0d9c003b06c5000ec02f4003b0193000ec01bc003b0081000ec11cc003b04c7000ec0d4c003b0465000ec10ac003b0303000ec0214003b0041000ec0084003b04cb000ec1374003b0871000ec0234003b0185000ec133c003b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1d8037800760106001d804280076010e001d8040800760606001d821580076017a001d80c9800760096001d84898007606be001d84398007609c2001d82728007606ce001d8362800760656001d82408007606d2001d8231800760996001d826e8007610e2001d823980076098e001d81a78007606a6001d8232800760082001d80108007603ce) (ReplayFast.packedGroup 0 0x76110a))))
def a3 : List (Nat × Nat) := [(14,0x7883841820ae04f01fc08202e), (55,0x7883841820ae03f810405c020), (70,0x5a805a810404201f), (147,0x35885f81e20cd060828010007f03c81dc0dc06002f015008203e), (157,0x8003841a00b4057027c10007f02800c005c00e), (171,0xe8474138b83f01ea0b403f81ec0e8066), (182,0x4001c20de05702800a202e), (194,0x8003c41c20c906082d015c0a004f024410007f01f00e005c010), (197,0x30416a0ae05001c4082031), (212,0xdde17e07883341820a004001fc0dc06002d810407c01f), (222,0x2000e106f83401980c90500264122084), (244,0x358955013c08003f81b80a805002780f804001f), (252,0x6b108003841ae0d0050027410007f03881b80a804f02680f803e00e), (265,0x4001c20d005d028013e09c0470228112084), (291,0x2bf04001e20e1060828013e09c04c021009e00f)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2ed0037c02f400df04690037c0d3c00df01290037c04b41191005984428016610e6005980378016606a6005984328016200df08850037c007400df04b90037c21cc00df08530037c11bc00df00310037c076400df04db0037c21bc00df03490037c0bb400df00bd0037c11a400df004b0037c244c00df035f0037c138400df04e50037c0d9c00df06c50037c11cc00df04c70037c0d9400df034f0037c114c00df050f0037c239c00df046d0037c1c4400df02610037c133c00df07b90037c02c400df08790037c04a400df012f0037c04b411910059844280166003a0059825c8016610e6005984298016608de005980188016603b20059826d8016610de005981a780166088200598176801660096005984898016606be005982708016609ca005981b3801660d8a0059805e801660902005981b48016608c6005981b08016609ea0059823980166098e005981a98016608ca005980a38016603d20059845f8016610fe0059805980166025e005980c480166031a00598196801660ba6005983dc8016610f200598338801660cde0059818b8016606b2005981408016604da0059829c801660b120059813980166062a04c08018c22140063034f0018c1104006302ed0018c012c006300bd0018c0c84006300c50018c02ec006300bf0018c0d440063035b0018c0d64006301e703e740076110a001d805e8007608d2001d8025800761226001d81af8007610e6001d82708007609ca001d81b3800760d8a001d823980076098e001d80c980076003a00318264800c60f360031802c800c602f600318018801be06a6006f8232801be0d2a006f80f4801be026208fa8018c22140063017b0018c01bc006300590018c21cc006300bd0018c11a40063001d0018c13240063079b0018c11bc006301930018c012c006309130018c0d7c006304e10018c1394006303670018c1b14006304730018c0d940063034f0018c114c006304390018c00c402fb016d00bec099402fb035100bec1c4411f9017b8442805ee00de017b802c805ee10e6017b805e805ee08d2017b800e805ee0992017b83cd805ee08de017b80c9805ee0096017b8489805ee06be017b8270805ee09ca017b81b3805ee0d8a017b8239805ee098e017b81a7805ee02de017b809d805ee028e017b81a8805ee06a6017b8132805ee08f600308037c221400df00590037c02f400df04690037c007400df04c90037c076400df04db0037c21bc00df08730037c1e6c00df046f0037c064c00df004b0037c244c00df035f0037c138400df04e50037c0d9c00df06c50037c120400df03690037c118c00df04730037c131c00df034f0037c099c00df02e90037c0acc00df02e50037c19bc00df06710037c1e8c00df016f0037c05e400df013b0037c0d4400df01470037c11ec00df006f01a94051e09c2014782728051e06ce01478232823020277031f009dc03140277004303d5401be110a006f805e801be069e006f817c801be08d6006f83e1801be0c92006f833c820ca00b30885002cc02f400b30469002cc007400b304c9002cc076400b304db002cc21bc00b30873002cc1e6c00b3046f002cc064c00b3004b002cc244c00b3035f002cc138400b304e5002cc0d9c00b306c5002cc120400b30369002cc118c00b3034f002cc0c0c00b3077f002cc1a2c00b30353002cc0be400b3046b002cc099400b30031002cc0ba400b302b3002cc0b9400b3066f002cc1f0c00b30649002cc19c400b30355002cc0d5c00b30679002cc1e8c00b300590037c01b400df017902f2400c6110a00318229800c6009600318489800c606be00318439800c609c200318272800c606ce00318362800c6063e0031805e800c60902003181b4800c608c600318239800c6098e003181b0800c6069e0031829a800c60a56003183e0800c60d02003183e6800c602da00318192800c6064e00318233800c60cde00318338800c60e6200318267800c609ce0031807f800c60f46003180be800c602f6003180bf800c60e4a086a800ec2214003b00bd000ec064c003b004b000ec244c003b035f000ec21cc003b04e1000ec1394003b0367000ec1b14003b031f000ec1204003b0369000ec118c003b0361000ec13d4003b0473000ec0d94003b034f000ec10ac003b006f000ec0c0c003b0081000ec021c003b0083000ec0074006304530018c05b4006300210018c139c00630031009dc0ab402770261009dc0994027704cf009dc1c440277086b009dc059c0277013f009dc05fc0277090d009dc1a24027705b5009dc0ce40277033b009dc02d40277066f009dc02e402770445009dc04ec028f027700a3c23e4028f026b00a3c1334028f075d00a3c0894028f061300a3c1d34028f061500a3c0f04028f03b10200404ee09ca013b81b3804ee0902013b81b4804ee08c6013b829b804ee0a46013b8193804ee04ea013b823b804ee0ce2013b8398817d201730271005cc0814091100b582da802d6090200b581b4802d606d600b580a4802d60f4e00b580a3802d60db200b580af8121a006308850018c21cc006304e10018c01bc0063001d0018c0084006304e70018c10ac006303030018c114c0063016d0018c021c006300810018c02f4006301930018c012c006304cb0018c1374006308710018c11cc006303650018c00c4016b0351005ac1c44016b013b005ac0f14016b03c30485400c6110a00318229800c60a560031829a800c602da00318180800c6009600318489800c606be00318439800c609c200318272800c606ce00318362800c6017a00318239800c6098e003181a7800c608d6003180f3800c610ee00318484800c60bfa003182bb800c607be003182db800c60442003181e7800c602fe00318109800c6048e00318487800c60ba600318179800c60db20031804d810da004308850010c114c004303030010c10ac004304cb0010c1374004308710010c0d3c0043025d0010c1ea4004306170010c0d440043046b0010c079c004305f70010c17f4004305770010c08840425) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x36700edc1b1403b700bd00edc120403b7036900edc118c03b7047300edc131c03b7031300edc219403b7035300edc114c03b7046d00edc23a403b708e700edc0ad403b7026100edc097403b702f700edc15ac03b704cf00edc139c03b707b900edc04fc03b7017d00edc01bc03b7018900edc063403b7067100edc218c0cdd006f8442801be10e6006f8237801be0062006f8037805ea02fb088500bec21cc02fb04e100bec139c02fb04b900bec0d3c02fb085300bec11bc02fb044100bec02f402fb070700bec044402fb06c301ab405ee110a017b805e805ee10e6017b8270805ee09ca017b81b3805ee0902017b81b4805ee08c6017b8099805ee08f2017b807f805ee06aa017b8101819ba00df) (ReplayFast.packedGroup 2 0x21f84428087e0972021f81a78087e10e6021f84298087e08de021f82208087e05da021f805e8087e10c6021f815a8087e03ce021f82368087e0082035280edc221403b7001d00edc12e403b7087300edc214c03b7046f00edc00c403b7034f00edc110403b702ed00edc012c03b7091300edc0d7c03b704e100edc139403b7))))
def a4 : List (Nat × Nat) := [(14,0x1e20e105701fc08202e), (16,0xf107083341820ae04f810405c021), (24,0x3c41c20c105a02b80a202e), (44,0x1e20e105701fc05c020), (55,0x36617007883841820b9057024010006e036013409202e), (90,0x74235885f82e008003f81e40ee07103701780a8050026812407c030), (92,0x4001f20f60740384182099), (157,0x5540bf81c40dc05e0278104040011), (163,0x6232aa06cc23c05402780f804001f), (189,0xb803041720ae04001b80d8050026812406002e), (190,0x70833017c0b005701b408002e), (237,0x1e20e105701fc07e02e), (271,0xfd07c83c41c20be057010005c021)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x885000ec012c003b00bd000ec21cc003b04e1000ec1394003b0367000ec1204003b0369000ec118c003b0363000ec0074017704d9005dc1ca40177081b005dc1fa4017701d9005dc136c0177014f005dc19dc017706a5005dc12e4017706ad005dc02ec017f017f005fc0164017f0341005fc0624017f018d005fc19c4017f06ff037a402ee110a00bb800e802ee09b200bb840d802ee03b200bb826d802ee0e5200bb80a7802ee0d4a00bb83f4802ee0cee00bb825c802ee0d5a00bb8437802ee06a600bb8255802ee009600bb818f802ee0df600bb8181802ee0e3a00bb81fe802ee068a00bb81b1802ee122600bb805e802ee10e600bb8270802ee09ca00bb81b3802ee06c200bb827a802ee08e600bb8263802ee06be00bb81a7802ee0fce00bb8378802ee017600bf805f8057e0c96015f81ad8057e06b2015f83968057e092e015f83308057e034e015f80eb8057e0aea015f82c98057e0362015f82008057e0946015f81d88183a029f088500a7c0074029f072900a7c0c0c029f04d900a7c1fa4029f081b00a7c012c029f036300a7c244c029f00bd00a7c21cc029f04e100a7c114c029f006f00a7c2054029f005900a7c1bbc029f018300a7c05fc029f014f00afc1ad402bf082300afc12e402bf06c100afc209402bf00bb00afc02fc02bf035b00afc1be406b1014f84428053e0fd2014f838e8053e06be014f84398053e09c2014f82728053e06ce014f81b18053e0d8a014f805e8053e08e6014f82638053e06a2014f80628201a00df01930037c12e400df082303f740166110a0059826c801660fd2005984058016607fa005981a2801661226005981af8016610e6005982708016609ca005981b3801660d8a005982408016606d2005981b08016609ea005981a780166102a00598344801660b6a00598377801660da20059836c8016602c2005980af801660e36005980a7818aa003b0885000ec012c003b0363000ec244c003b035f000ec21cc003b04e1000ec1394003b0367000ec1b14003b00bd000ec11cc003b04c7000ec0d94003b034f000ec007400b304b9002cc214c00b302ed002cc11bc00b30441002cc00c400b300590037c087c00df01f30037c061400df00410037c1c4400df03530037c11b400df02b50037c098400df025d0037c15ac00df04cf0037c139c00df017d0037c1ee400df013f003740616110a018580ed80616003a0185825c8061610e6018584298061608de0185801880616069e0185822080616069201858176806160096018584898061606be018582708061609ca018581b3806160d8a018582408061606d2018582318061608e6018582638061605f2018580f38061604ca018582b5806160a320185823680616061e018581a980616030a020782328081e099e020783dc8081e02fe020783448081e0b6a020780fb8081e0ce20207810d8081e0422020782228081e03fa050080fbc138403ef04e500fbc0d9c03ef06cf00fbc056c03ef06d900fbc05440e3501f38442807ce043e01f381b1807ce03b601f3802c807ce003a01f3825c807ce10e601f38429807ce08de01f38018807ce069e01f38220807ce069201f38176807ce009601f38489807ce06be01f38270807ce09ca01f381b3807ce0d8a01f3805e807ce090201f381b4807ce08c601f381b0807ce09ea01f38239807ce098e01f38287807ce06a601f38232807ce008201f380f3807ce03e601f78338807de03ee0207828e8081e062202078103808860fb2022182718088603ea022180ad808860b6a022180c38088602fe022183dc808860fce022181ac80886021202218301808860bba022180a1819ba03ef088500fbc016403ef001d00fbc214c03ef01d900fbc136c03ef086f00fbc21cc03ef046f00fbc0d2403ef04b900fbc143c03ef035300fbc12ac03ef004100fbc012c03ef047300fbc131c03ef046500fbc076c03ef003100fbc0d3c03ef044100fbc0bb403ef091300fbc0d7c03ef04e100fbc139403ef036700fbc1b1403ef030f00fbc07dc044301850110c1334044304cf0110c1ee40443017f0110c1a24044306cf0110c05440db101f38442807ce06c601f3802c807ce10e601f3800e807ce10a601f38237807ce069201f3825c807ce0a1e01f381a9807ce008201f38132807ce03ce01f380ec807ce09b601f38437807ce095601f38025807ce08e601f38263807ce08ca01f3810f807ce03b601f38018807ce069e01f38220807ce05da01f38489807ce06be01f38270807ce09ca01f381b3807ce0d8a01f38240807ce06d201f38231807ce041a01f38337807ce002601f38187807ce03ee01f380c2807ce099a01f38267807ce029601f383dc807ce02fe06928009c12e4002708530009c11bc002704410009c1a04002704650009c0d240027050f0009c1384002704e50009c0d9c002706c50009c1474002702070009c1f640027021b0009c138c002701f30009c1114002704eb0009c004c0443038f0110c0884045703e30115c09bc045704d30115c133c045706450115c1ee40457017f03494088609ca022181b3808860d8a0221829c808860a76022183a88088604e6022180d2808860ee602218273808860146022180b0808860eee045a8106c12e4041b04410106c214c041b03490106c08340443051d0110c1f640443021b0110c07d4044301f30110c1114044304910110c0f3c044305390110c0b540a65021f84428087e06c6021f802c8087e003a021f825c8087e069e021f84398087e10a6021f82378087e0882021f81a48087e05da021f805e8087e09c2021f82728087e06ce021f82408087e06d2021f82318087e0312021f80c68087e0ce2021f83378087e043e022182878088606a6022180208088603ce0221813280886041a0221828e808860fb20221810d8088603ea022180f980886088a0221824880886079e0221829c8088605aa05328106c143c041b04410106c08ac041b01f70106c0814041b051f0106c1114041b020d0110c09d4044305270110c0b3c0a71) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7f3005fc22dc017f04db005fc0c4c017f0353005fc21bc017f077f00a3402ee110a00bb800e802ee105e00bb826c802ee05be00bb8223802ee069e00bb8439802ee08f600bb8132802ee0a5600bb8193802ee0a6a00bb80b3802ee016600bb8025802ee017a00bb8270802ee09ca00bb81b3802ee090200bb81b4802ee08c600bb8265802ee09ba00bb8438802ee08e600bb8263802ee06be00bb83cb802ee062600bb8114802ee044e00bb8111802ee06a600bb8266802ee09c600bb8232802ee0d0a00bb8389802ee082200bb8429802ee010600bb83bf802ee011200bb8046802ee10de00bb8340802ee0d0600bb8233802ee09b600bb8338802ee0cde00bb8398802ee09be00bb80a2817d2003b) (ReplayFast.packedGroup 2 0x53e110a014f84178053e09b2014f82128053e0692014f82378053e0a1a07f2805fc2214017f001d005fc20bc017f04d9005fc1094017f02df005fc111c017f004b005fc11cc017f04c7005fc21cc017f035f005fc12e4017f04c9005fc0d24017f046f005fc0764017f))))
def a5 : List (Nat × Nat) := [(9,0xc465a62aa04001fa0e106802fc1700b0048821010007f03701500a004f02000f804201f), (14,0x7f038415c02e), (44,0xd985f81e00ae04001fc09e02e), (55,0x6941fc0e104f82040fe071), (93,0x53c1dc0e106082b812202e), (95,0x23c0e4070830015c02e), (167,0x188c36610007f83901bc0c1), (251,0x31186cc2fc08003f81f40f6077037015007c01f), (262,0x8003f81fa0f9070834017e0b405802b8108040)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb78263802de06ca00b781a7802de016e013f824a804fe06a6013f821c804fe11ce013f80b6804fe06a2013f8388804fe0086013f8327804fe112e013f831b80d62016f0885005bc02fc016f001d005bc20bc016f00bb005bc1324016f01d9005bc136c016f086f005bc21cc016f046f005bc12e4016f00d7005bc02dc027f00b1009fc02cc027f04d9009fc0b7c027f0447009fc012c027f00bd009fc11cc027f04c7009fc0d94027f035f009fc0d3c027f0147009fc0d4c027f0439009fc239c027f016d009fc0d44027f0711009fc010c0d2100bf8442802fe003a00bf8417802fe017600bf8264802fe03b200bf826d802fe10de00bf8439802fe08de00bf81a4802fe097200bf8059802fe009600bf8239802fe098e00bf81af802fe062600bf842f802fe06a600bf83bf8051a01770885005dc04fc017700b3005dc00740177082f005dc1364017702df005dc111c0177004b005dc02f401770873005dc1384017704e5005dc0d9c01770481005dc0da401770463005dc132c017704dd005dc21c401770473005dc131c0177035f005dc0d3c017700bf005dc0c4c01770229005dc089c01770223005dc0d4c017704cd005dc138c01770465005dc1a1401770713005dc104401770303005dc010401770853005dc05b401770265005dc02ec031b008900c6c021c031b008d00c6c165c031b053500c6c0cdc031b04b100c6c1a04031b068300c6c119c031b04cf00c6c19bc031b073100c6c03fc026500bf8442802fe027e00bf8058802fe016600bf800e802fe105e00bf826c802fe05be00bf8223802fe009600bf805e802fe10e600bf8270802fe09ca00bf81b3802fe099600bf826e802fe10e200bf8239802fe098e00bf81af802fe069e00bf80c6802fe066e00bf8151802fe054200bf814e802fe017e01d780b68075e025e01d780d88075e06a601d782328075e0d0a01d780eb807ce03e6021f84218087e040e021f83008087e099a021f838581c4a040f08850103c0d4c040f08730103c1384040f04e50103c0d9c040f04730103c131c040f035f0103c138c040f07050386407ce110a01f381a7807ce10e601f38270807ce099601f3826e807ce10e201f3805e807ce003a01f38223807ce105e01f3826c807ce05be01f380b6807ce036201f381a9807ce03ae01f3817c807ce0a6a01f382cb807ce09ca01f381b3807ce090201f381b4807ce08c601f38258807ce0d0201f38341807ce08ce01f38267807ce0e6201f383f6807ce0cde01f3807f807ce026601f380ed807ce007e01f3833c807ce115201f3803f807ce06aa01f3810b807ce046a01f384538111203b7056b00edc146403b703d100edc0f84088901d784178075e09b201d7816f8075e088e01d7829a8075e0b2e01d782728075e06ce01d782408075e06d201d782318075e039a01d782588075e0d0201d783418075e08ce01d782678075e0e6201d783f68075e0cde01d7807f8075e026601d780438075e0ad601d7828c8075e07a201d781f081112039b008d04214072e0aee01cb82a78072e079e01cb81ef8072e089601cb8421811120363088500d8c11ac0bf9012f8442804be003a012f8417804be09b2012f816f804be0996012f826e804be10e2012f81a7804be06a2012f8097806c6032601b18020806c606a601b18236806c6078a01b181e1806c6121608428097c0074025f082f0097c1364025f02df0097c02f4025f034f0097c04a4025f012f00d8c04b41145019382398064e06ca019380258064e0e22019381a88064e003a019384178064e09b20193816f8064e088e0193829a8064e0b2e019380b68064e098e019381a78064e0b86019382d68064e11b20193821b8064e0532019380028064e0c6e0358805fc2214017f001d005fc20bc017f04d9005fc02f4017f018d005fc0a8c017f00bf00c9c02c4032702df00c9c012c032704cb00c9c13740327087100c9c11cc032704c700c9c0d940327034f00c9c0c0c032701cf00c9c1104032701cd00c9c072c0327035100c9c1c440327084300c9c03140327004300c9c08dc032705ad00c9c2274032702f500c9c240c06ad018d844280636017e018d81f9806360162018d800e80636105e018d826c806360096018d805e806360996018d826e8063610e2018d823980636098e018d81b28063610e6018d81a7806360176018d81a8806360e22018d80628063602fa018d81a9806360082018d80c4806360882018d80e6806360396018d82378063610a6018d802180636047a018d811b806360b5a018d844e8063605ea018d848180d5a0313088500c4c012c031300bd00c4c0d44031300c500c4c11cc0313036500c4c1c440313001d00c4c20bc031304d900c4c0b7c0313087300c4c13840313034f00c4c1e5c0313089700c4c04940313012900c4c04bc0313012d0451405f6105e017d826c805f60b46017d8223805f605be017d82c0805f60392017d83cb805f604c2017d812e805f6030a017d829b805f607ce017d80be806260ec601898162806260a82018981e58141a030b082f00c2c1364030b02df00c2c17ec030b05a300c2c111c030b058100c2c1d3c030b059f00c2c0f54030b03bd00c2c1cfc030b059d041e405f6105e017d826c805f60b46017d8223805f605be017d82c0805f607ce017d83b1805f60a16017d82a0805f6112a017d81388100a017f0885005fc02cc017f001d005fc20bc017f04d9005fc0b7c017f0447005fc0cac017f0425005fc02fc02fb00bb00bec059c02fb030100bec072402fb022900bec186c02fb058100bec199402fb074f00bec1d8c02fb053700bec150402fb089500bec0f2c0805016784428059e10e60167800e8059e088e016784178059e09b20167816f8059e017e016780a78059e10a6016782398059e06ca016780258059e0e220167819f8059e09c2016782728059e06ce016782638059e06be016781a98059e0d0a016780208059e02be016782568059e0c66016783858059e0dfa04e280afc0c4c02bf022700afc088c0f75) (ReplayFast.packedGroup 3 0xbf81e2802fe078600bf8485802fe03620350805dc20bc017704d9005dc0b7c01770447005dc0a8401770261005dc1604017705a3005dc05f401770185005dc0b24017702c1005dc14dc01770763005dc141c017703cb02a0402de110a00b7800e802de088e00b780ec802de11ce00b7826d802de10de068a8058c22140163001d0058c111c0163082f0058c02ec016304b90058c1324016301d90058c136c0163086f0058c02fc016300b1005bc1dfc016f068b005bc239c06a500b18442802c6017e00b1800e802c6105e00b1805d802c6099200b180ec802c609b600b18437802c610e600b18237802c6097200b18058802de09b200b7816f802de088e00b78025802de017a00b78270802de08e6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x21005bc0d4c016f0465005bc1a14016f077f005bc0104016f008d005bc21bc016f0265005bc12c4016f04db005bc133c016f01d9005bc1ee4016f04c9005bc0cdc0f2d002184428008606060021800e80086105e0021826c8008605be0021805e8008609960021826e8008610e2002181a780086016e0021826480086004200bf805d802fe08da) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2df0010c111c0043004b0010c21cc004304e10010c1394004303670010c132c004304dd0010c21c4004304730010c131c0043035f0010c0d3c004303030010c05b40043) (ReplayFast.packedGroup 0 0x10c2214004300b10010c00740043082f0010c13640043))))))
def a6 : List (Nat × Nat) := [(16,0x1c20be057010405c021), (88,0xa7838415c02e), (93,0xff07083441980c105f028013e071), (151,0x8803a01c20d006082f81600ae05002400dc02e), (175,0x1ac4aa811e07f830417e05e02a008003e00e), (179,0x4781c80e1057027812002e), (190,0x3fc1dc0e6070830417c09f), (194,0x7f83b81c20dd06602f814009f), (196,0x2200ee070830417c0ae050024005c020), (201,0x8803a01c20d006082c015c0a004800c005c020), (216,0x8003841a00c105f027c122084), (229,0xb501a408003741b20d005f02c0140091047021004201f), (230,0x2d406902000be05a82c004201f), (237,0x10006e836417c0b40580280108040), (259,0x11e05d02b813c05e02080b804000e)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4182638010608ca004181a880106008200a180af80286003200a182e1802860b5a00a180c98028611b200a1821b80286000600a180028028606aa00a1814280d62006308850018c0074006304470018c20bc006304d90018c0b7c006300210018c21cc006302270018c1334006302230018c138c006304110018c214c006302310018c05b4006300bd0018c1f6c006308a90018c08a4006303530018c099400630041009f40086110a0021800e80086105e0021826c80086017a002184398008600420031825c800c610a600318237800c603b20031826d800c610de003180188028604ca00a1805d8028606a200a181a980286095600be8018c22140063001d0018c20bc006304d90018c0084006304b90018c21cc006308530018c11bc006300310050c02c4014302df0050c012c014304e10050c11cc014304c70050c0d7c0143034f0050c11b4014300b701a940086003a002184178008609b20021816f80086017a002181a780086026e002181a980086004200a1826480286017600a182fe80286036200a1817b80286110a00a184398028609c200a182728028606ce00a1802580286016200a1800e80286088e00a184178028609b200a1816f80286026e00a181a980286004200a1826480286039200a180b68028608e600a182638028606be00a181b08028609ea00a1805e80286017600a183cb80286084a00a1819b802860e4200a182408028606d200a182318028609ee00a181a78028608da00a1814e80286042a00a18151802860a5600a1829a8028606d600a181a880286008600a1809780286015a00a1805080296026a00a58052802ae089e00ab8139802ae0eae00ab8267802ae0ce200ab83b9802ae04d600ab81d0802ae0cde00ab82e7802ae01fe00ab804b802ae026600ab80828121a014b08850052c21cc014b04e10052c1394014b03670052c012c014b00b10052c11cc014b04c70052c0d7c014b03610052c13d4014b07210052c0c9c014b03250052c02f4014b04810052c0da4014b04630052c0dac014b04e70052c027c014b03590052c09b4014b02690052c19bc014b04d30052c1d64014b039b0052c1cc4014b05cf0052c04cc014b00a50055c03e4090d009f804f802ae090e00ab804b802ae01f600ab82e7802ae0b8200ab8055804ca013f0107004fc0294013f0133004fc173c013f009f02e5402ee039200bb8417802ee09b200bb812e802ea004308850010c04dc004303530010c008402cf001d00b3c20bc02cf04d900b3c0b7c02cf044700b3c012c02cf00bd00b3c21cc02cf04e100b3c11cc02cf04c700b3c0d9402cf034f00b3c11bc02cf01d900b3c239c02cf043900b3c136c02cf035100b3c1c4402cf016d00b3c21bc02cf004300b3c23bc02cf064f00b3c21e402cf07cd01ac404de110a01378010804de01620137800e804de105e0137826c804de05be01378223804de00960137805e804de10e601378270804de09ca013781b3804de0902013781b4804de06d6013781b0804de09ea01378239804de098e013781af804de069e01378232804de0d0a0137809b8059e09920167806b8059e0692016782378059e0f2a016780628059e06a20167823d8059e02da016783908059e02320167808a8121a018b08850062c21cc018b04e10062c1394018b03670062c012c018b035f0062c1a14018b04730062c131c018b04650062c0074018b082f0062c1364018b00bd0062c031402cf0043004e404de110a01378025804de08e601378263804de08ca01378180804de00420137800e804de105e0137826c804de05be01378223804de067e0137805e804de10e601378270804de09ca013781b3804de0902013781b4804de08c6013781b5804de09960137826e804de10e2013781b0804de09ea0137805f804de078a013781e1804de0312013780e7804de06a201378062804de00860137809b8059e066e0167808c8059e022a0167808e8059e0242016782c08059e090e0167819d8059e095a0167840f8059e0c66016780b380636099a018d8385806360ce2018d8271806360032018d80478063602ca018d8032806360b5a018d8045806360bbe018d802980636072604ec809bc2214026f00bd009bc0d44026f0043009bc012c026f00c5009bc21cc026f04e1009bc1394026f0367009bc0d7c026f0685009bc11cc026f04c7009bc1194026f0301009bc02c4026f001d009bc20bc026f04d9009bc0b7c026f0447009bc0cfc026f0481009bc0da4026f0463009bc0d84026f04f5009bc1f9c026f0721009bc1094026f081f009bc18cc026f0167009bc1604026f0671009bc138c026f013700c6c0594031b033b00c6c065c031b010900c6c0194031b013300c6c0e940bb9018984428062600420189805f8062610e6018982708062609ca018981b3806260096018981af806260d0a0189823980626098e018982328062601620189800e80626105e0189826c8062605be0189822380626017a018981b08062609ea018980b68062603160189809f806260f2e0189819b806260e420424809fc2214027f0873009fc1384027f04e5009fc0d9c027f004b009fc0d7c027f0685009fc11cc027f04c7009fc1194027f0301009fc02c4027f001d009fc20bc027f04d9009fc02f4027f0481009fc0da4027f036b009fc0d84027f04f5009fc0984027f0265009fc225c027f04cf009fc0064027f07b9009fc059c027f0119009fc0454090d00bf8442802fe10e600bf8270802fe09ca00bf81b3802fe009600bf81af802fe0d0a00bf8239802fe098e00bf8232802fe060200bf8058802fe003a00bf8417802fe09b200bf805e802fe090200bf81b4802fe06d600bf81b0802fe09ea00bf81a7802fe088200bf8018802fe016e00bf8150802fe04c200bf8132802fe031200bf8267802fe003200bf83dc802fe02ce00bf808c802fe022a0486805bc1104016f04e5005bc0d9c016f0685005bc1194016f082f005bc1364016f02df005bc111c016f0797005bc18dc016f0337005bc1ee4099d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x11d0050c0484014304870050c1a84014300a10052c19c4014b067f0052c1d64014b04e70052c1dcc014b00930052c028c0b9500a180b280286082200a184298028600ca00a182ef80286067600a180ae802860b0600a1819c81fc200ab0411002ac214c00ab026d002ac09a400ab066f002ac1d6400ab0199002ac0154014306710050c019401150041844280106003a004184178010609b20041816f80106088e004180108010610e60041811380106099a004181118010609c6004182088010610a60041811880106006200418295801060a6a004180b680106017a004183ed801061152004181178010609c2004182728010606ce004180258010606be004181148010606a6004183428010608e6) (ReplayFast.packedGroup 2 0x2ac0c9c00ab0325002ac104400ab0853002ac08c400ab04e5002ac0d9c00ab0685002ac119400ab0313002ac20bc00ab04d9002ac0b7c00ab0447002ac120400ab0369002ac118c00ab036b002ac057c00ab00af002ac023c00ab00550050c133c014307b90050c0cdc014301190050c04540143))))
def a7 : List (Nat × Nat) := [(16,0x7082f815c02e), (24,0xe1068830415c02e), (32,0xe106082b812002e), (42,0x3a1197caa814e07f83841ba0d906082fc12207102a014009e03b01b80c004001f), (79,0xe847170b8053829814807282000e206e02e01600a004f026812406000e), (93,0x3fc1c20d106082f813e071), (98,0x1b307082b8100041017008003e011)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5581b58015606c20055827a80156069e0055802a8028607e600a181fa8028607f600a1847d80286008600a1833c8028606a200a1825a8194a008308850020c0bdc008301810020c03c40083035f0020c0074008308730020c1384008304e50020c0d9c008308410020c0d8c008304810020c1354008300bd0020c0334008307290020c11a4008304c90020c11bc008304b90020c035c008303690020c0dac008303610020c13d40083034f0020c0104014300890050c0d74014300550050c0fcc014303f50050c0fec014308fb0050c010c014306790050c0d44014304b5032940226110a0089817b8022603020089807b8022601ea008980788022610e60089805e802260e5200898234802260992008982378022609720089806b8022609c2008982728022606ce0089824080226003a0089826a8022608e60089826380226069e008984898022604f60089824e8022611f6008982da80226096a008981858022602520089833c802260746008983248022608160089812f80226086e008983108139a00ab0885002ac0bdc00ab0181002ac03c400ab0873002ac138400ab04e5002ac0d9c00ab0481002ac007400ab04d5002ac02f400ab00cd002ac1ca400ab0469002ac132400ab04b9002ac035c00ab0369002ac0d8400ab04f5002ac11cc00ab04c7002ac0d3c00ab07bd002ac23d400ab04e7002ac096400ab0351002ac010c00ab08fb002ac047400ab011f002ac1a8c00ab0093037440106110a004183b0801060646004181af80106003a004184398010609c2004182728010606ce004184208010606c60041805e801060902004181b48010606d6004181b08010609ea004181a7801060fc6004181ce801060b6a0041808d8010602260041808b8010606ba0041824381ef2004308850010c21cc004304e10010c1394004303670010c1204004303690010c118c004300210020c19c4008303130020c02f4008307290020c11a4008304c90020c0764008304db0020c21bc0083046f0020c0d24008304b90020c035c0083001d0020c13540083035f0020c217c008303530020c012c008300ed0020c03c40083004104164012e0e32004b80668012e104e004b82d78012e1132004b806d8012e0db2004b807181232008308850020c02f4008307290020c11a4008304c90020c0d24008308730020c11bc0083085f0020c0d4c008303130020c0764008304db0020c21bc008304b90020c035c008304730020c0d940083034f0020c0bdc008306bf0020c1b1c0083029b0020c0964008307990020c162c008306350020c0fcc008303f50020c0a24008300410025c17a4009706970025c0c44009703570025c078c009702b90025c1de40097027d045940106017a0041818580106007e0041815c8010604fe03548010c2214004308730010c1384004304e50010c0d9c004304810010c0074004304d50010c02f4004300cd0010c0c4c004307290010c11a4004304c90010c0764004304db0010c21bc0043046f0010c0d24004304b90010c035c004304730010c0d940043035f0010c0d3c004300210020c13340083071b0020c07ac008301f10020c0194008300410025c217c009703530025c1c54009700ed0025c03c40097082d0025c17a4009702f70025c1afc009706c70025c0c2c0097003f0025c19e40097029b0025c0964009703550025c22ac0f310041844280106097200418032801060e520041806b8010610e6004182708010609ca004181b38010609020041800e8010609aa0041805e8010606be004181b1801061082004180ad80106006200418078801060302004182f480106024a05b48010c2214004308730010c1384004304e50010c0d9c004304810010c0074004304d50010c02f4004300cd0010c0c4c004307290010c11a4004304c90010c0764004304db0010c21bc0043046f0010c12e4004300d70010c0d7c004300210020c0d4c008308b70020c0d8c008308410020c00c4008300f10020c06040083066d0020c0494008305b70020c16d4008301510020c05640db100318066800c60b660031844c800c601c206d88010c2214004303130010c02f4004307290010c11a4004304c90010c0764004304db0010c21bc004303490010c0d1c004304b90010c035c004308730010c1384004304e50010c0d9c004304810010c0074004304d50010c11cc004303650010c0d7c004303010010c1c54004304130010c03b4004300f10010c20b40043066d0010c2174004302f70010c1afc004306c70010c0c2c004306790010c0d54004302590010c0a6c004306af0010c09fc0043028d015c40076110a001d805e8007610e6001d82708007609ca001d81b3800760902001d81b48007608c6001d823980076098e001d81af80076069e001d802580076003a0021841780086088e0021826c8008605be0021805880086004200318189800c600620041825c8010609920041806b801060692004182378010603b20041842f8010609b6004181a98010610de00418232801060d0a004183bf80106028e0041806280106011e004181a88010604ca0041823d80106096200418340801060d06004180b680106099e00418338801060cde004183dc80106024a00418336801060cf6071a8018c2214006300210018c02c40063001d0018c20bc006304d90018c0b7c006304470018c012c006300bd0018c21cc006304e10018c1394006303670018c1204006303690018c118c006304cb0018c1374006308710018c0d84006304f50018c11cc006304c70018c0d7c0063034f0018c08a4006302270018c088c006303530018c1334006304e30018c1044006308530018c1f6c006302310018c22a40063016d0018c00c4008305350020c14ac008303250020c0c9c00830041002ac0154011300850044c020c011300890050c1dfc0143008d0050c21bc014306810050c1a0c014306370050c119c014304db0050c19c4014307310050c19bc014304cf0050c137c014300ff0050c0514014305a50050c05ac0be9) (ReplayFast.packedGroup 3 0x3950055c044c015701170055c047c0157048d0055c121c015703870055c1ef4015706a30055c16fc01570093027340296110a00a5805e80296069e00a58021802960cf200a581a880296096a06528050c2214014308730050c1384014304e50050c0d9c014304810050c0074014304d50050c0344014301810050c03dc014300f30050c03c4014300bd0050c0334014307290050c11a4014304c90050c12e4014300d70050c11cc014304c70050c244c014300950050c23ec0143061d0050c04b40143048b021b40156110a0055817b801560302005580788015610e60055805e801560e5200558234801560992005582378015609720055806b8015609c2005582728015606ce005582408015606d2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3670020c2104008303630020c1204008304d50020c02f4008300cd0020c1ca4008304690020c1324008301d90020c136c0083086f0020c11bc008304b90020c035c008303690020c0dac008303610020c13d40083034f0020c0bdc00830041002ac1b6400ab00d1002ac028400ab035d002ac0154015700a50055c17a4015705eb0055c23ec0157) (ReplayFast.packedGroup 1 0x20c2214008301810020c03cc008300f10020c0d7c0083001d0020c21cc008304e10020c13940083))))
def a8 : List (Nat × Nat) := [(14,0x38415c02e), (16,0x10007f83781800bf057012405c020), (24,0x1ac42c008003e81c40c205e02a0124082020), (32,0x5841fc0de06002b813e04901f00b804000f), (37,0x1ac4b4c16004001c40c2054024810404001f), (68,0x2c20c0057027c0fe05e02e016c0a004f01f00b804000f), (80,0xb0830015c07f02f015c09e04901f00b804000f), (82,0xf106782d015c09f047010406202e)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7248052c2214014b08730052c1384014b04e50052c0d9c014b04810052c0074014b04d50052c0d7c014b00bd0052c1ca4014b04690052c1324014b03490052c11bc014b00a10052c217c014b03530052c1c64014b03690052c118c014b00210052c0b6c014b06710052c0b5c014b03130052c0764014b04db0052c21bc014b04b90052c035c014b04730052c131c014b034f0052c02dc014b00bf0052c1c8c014b04d10052c1a9c014b00ed041040286110a00a1839480286017a00a1801080286056600a1815880286053e00a181898028610e600a1823480286099200a1823780286069200a181a380286097200a1806b8028609c200a182728028606ce00a1824080286003a00a1826a80286069e00a181b180286082600a180508029606b200a58052802ae09a200ab8353802ae049200ab813d802ae05f200ab825a8191a014b08850052c115c014b045f031d40286110a00a1805e802860e5200a1823480286099200a181a380286069200a182098028606be00a1800e8028610e600a182708028609ca00a181b380286108200a181b180286004200a181898028603b200a1826d8028610de00a1825c8028601ae00a182408028609aa00a1806680286014200a5802080296011200a5822b80d72014300cd0050c1ca4014304810050c0da4014304630050c1c5c014300310050c19bc014302e3033840086110a0021818980086017a002183948008608d2002182648008603b20021826d8008610de002181a480086068e0021825c8008601ae002184398008609c2002182728008606ce0021824080086003a0021826a8008606be0021801080286065200a1822b8028609a200a1835380286014a00a181b180286082600a1805580286099e00a18044802860b5e00a182d980286113200a1806d802860db200a1807181232011308850044c21cc011304e10044c1394011303670044c12040113001d0044c1354011304b90044c035c0113035f0044c244c011306d30044c0604011300a10044c16d4011306d90044c0e74011100ab8442802ae014a00ab81b1802ae10e600ab8270802ae09ca00ab800e802ae017a00ab8394802ae08d200ab8264802ae004200ab822b802ae0d4e00ab825c802ae01ae00ab8189802ae06ce00ab8240802ae09aa00ab8268802ae122600ab83c8802ae068e00ab81a4802ae082600ab8194802ae015a00ab80c0802c2014b08850052c21cc014b04e10052c1394014b001d0052c02f4014b07290052c11a4014b04c90052c0084014b04570052c1a9c014b04d10052c0ca4014b03130052c0764014b04db0052c21bc014b046f0052c0d24014b04b90052c035c014b03670052c1204014b04d50052c0da4014b04630052c11cc014b04c70052c0d84014b035f0052c217c014b02d90052c0d4c014b06c70052c051c014b08750052c03b4014b008f0052c0494014b004b0052c1c5c014b05af0052c17ac014b03590052c19bc014b03250052c0c3c014b0281024440086110a0021818980086017a002183948008608d2002182648008603b20021826d8008610de002184398008608de002181a48008609720021806b8008609c2002182728008606ce0021824080086003a0021826a8008606d2002182318008608e6002182638008606be002181a780086004200a581ac80296014a00ab842f802ae06a600ab838c802ae016e00ab8391802ae01da00ab805f802ae09a200ab8353802ae104200ab8415802ae104e00ab838b802ae0b5e00ab8338802ae064e00ab8337802ae064a00ab805580316050200c5802a81482017f0885005fc12e4017f034f005fc08b4017f029b03c0402de110a00b7817b802de0d8e00b7814d81eda014b08850052c0084014b03590052c0c4c014b08730052c02f4014b07290052c11a4014b04c90052c11bc014b03490052c0d1c014b04b90052c035c014b001d0052c1384014b04e50052c0d9c014b035f0052c0d3c014b03630052c2104014b04130052c02bc014b00ad0052c03c4014b01810052c02c4014b035d0052c117c014b00a5005bc1edc016f0337047d402c6110a00b18439802c6017a00b18394802c608d200b18264802c608de00b1825c802c601ae00b18270802c609ca00b181b3802c6090200b1800e802c609aa00b181a7802c6049200b18489802c604f600b1847d802c605f200b1825a802c604c600b18185802c60c9206788057c2214015f03590057c21cc015f04e10057c1394015f03670057c1204015f001d0057c1354015f00bd0057c0d3c015f03210057c1a9c015f00cb0057c033c015f045f0057c0d6c015f03510057c1f240f6d00ad8442802b606be00ad800e802b610e600ad8270802b609ca00ad81b3802b6108200ad805e802b60e5200ad8234802b6099200ad80ec802b609b600ad8437802b6069200ad825c802b601ae00ad8240802b609aa00ad81b4802b608c600ad8414802b60e2e00ad82d7802b60b6600ad8337802b6064a00ad8193802b6050200ad802a802b60ae600ad8055802b60ce200ad8074802b601c200ad8246802b601aa06d88055c0a3c0c3d005580fa8015603d604888010c2214004303130010c02f4004307290010c11a4004304c90010c0764004304db0010c21bc004303490010c0d1c004304b90010c035c004308730010c1384004304e50010c0d9c004304810010c0074004304d50010c0d7c004300cd0010c008400ab0841002ac104c00ab0041002ac16bc00ab05b3002ac226400ab00db002ac1b6400ab00e3024640106110a004181af80106003a004184398010609c2004182728010606ce004184208010606c6004182408010609aa0041805e80106019a0041823980106098e004180758010601e20041807b8010600820055802a802ae09a200ab848981ee200ab0885002ac02f400ab0729002ac11a400ab04c9002ac076400ab04db002ac21bc00ab0873002ac11bc00ab04b9002ac035c00ab034f002ac117c00ab00a5002ac1a5c00ab0691002ac0d5c00ab0351002ac12d40ca5) (ReplayFast.packedGroup 3 0x4630050c2144014302590050c0b74014306350050c19bc014304e70050c1cc4014300d90050c03fc014300e5039240086110a0021805e800860e5200218234800860992002180ec8008609b6002184378008610e6002182378008606920021825c8008601ae002182708008609ca002181b38008609020021800e8008609aa002181b48008608c60021823980086098e002181af80086069e0021818980086004200a1814f80286056200a180508029610be00a5816e8029605b600a5816b8029606a600a58337802960ce200a58052802ae099e00ab8066802ae009600ab806c802ae01fe00ab8076802ae01e600ab807a802ae105a00ab817b802ae0d8e00ab831a802ae09ce00ab8398802ae01ca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4630050c11cc014304c70050c0d7c0143034f0050c0a6c014304490050c02940143022d0050c11f4014308510050c0b6c0143004b0050c19c4014300ed0050c028401570495041640296069e00a5847680d4a014308850050c0bdc0143033d0050c03d4014300f30050c11240143029b0050c0334014304e50050c0d9c014304810050c0da40143) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4c90050c0764014304db0050c21bc014308730050c11bc014303490050c12e4014300d70050c1384014304e50050c0d9c014304810050c0074014304d50050c0da40143) (ReplayFast.packedGroup 0 0x50c2214014300210050c02f4014307290050c11a40143))))))
def a9 : List (Nat × Nat) := [(16,0xc005f82b805c020), (32,0x2c20fe06f030015c09f02480f805c020), (42,0x4001f20e806c02fc16e0b3), (68,0xb0830015c09f03f81780a004f02480f805c020), (80,0x3fc19e0c0057012405c020), (82,0x7f83c419e0b405982b805c01e), (87,0x3c41bc0ae04f814409002e), (91,0x7f83c41bc0c9057021003e00f), (95,0xff078837819e0c906002b805c01f)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa580448029608a200a581a980296097200a580008029606c600a583cd8029606be00a5800e8029609c200a582728029606ce00a584208029603b200a5826d8029610de00a5806b80296090200a5826a8029608e600a58263802960a9a00a581eb80296035600a580d98029609d600a582618029609ce00a58334802960fa600a583e28029601ce00a580768029601e200a5807a80296030200a5846f8029611f600a5808e81882014307290050c11a4014304c90050c12e40143079b0050c1384014304e50050c0d9c014301a70050c067c014301a30050c133c014304c50050c13a4014300cd0050c012c014300db0050c03b4014300f10050c03cc014301810050c198c0143011f047d40226110a008980248022606ba008982288022606a60089805e802260e52008982348022609920089825c8022610e6008980008022606c6008983cd8022606be0089800e8022609c2008982728022606ce008984208022603b20089826d8022610de008982378022601ae008982408022609aa0089823980226098e008981a780226061600898092802260262008980948022600860089801f802260cf2008981a88022606aa0089812c8022608fa008983d88022600be00898025802261052008981ac802260366008980d38153200bf046f002fc1ca400bf04e1002fc139400bf0367002fc120400bf0369002fc118c00bf00f5002fc060400bf06df002fc16d400bf05b7002fc0cec00bf01f7002fc19c400bf005b002fc111400bf04eb002fc0f3400bf054d002fc06ac00bf01b3002fc130c00bf04e7002fc039c0c41005b81488016e07b6005b80d78016e07b2005b828b8016e0a5e005b824c8016e03a2005b823b81a32009308850024c02f4009307290024c11a4009304c90024c12e4009308730024c0004009303630024c1e6c0093035f0024c0074009304e10024c1394009303670024c2104009301d90024c136c0093086f0024c11bc009300d70024c1204009304d50024c0d3c0093031f0024c030c009309130024c09ec009305030024c0be40093046b0024c12d400930049002dc0c2c00b7003f002dc19e400b70355002dc192400b7059b002dc1bb400b70089026740126110a0049817c801260002004981b18012609720049806b80126017a004983948012608d2004982648012610e6004983cd8012609c2004982728012606ce0049824080126003a0049826a801260f22004981af801261082004980ec8012609b6004984378012608de0049847d801260d2e004980c08012606ae004983768012603c606488000c2214000300bd0000c1ca4000304690000c1324000301d90000c136c0003086f0000c12e4000300d70000c21cc000304e10000c1394000303670000c12040003001d0000c1354000304730000c131c000303610000c0d7c000300010024c0ca4009304490024c1174009304d10024c1a9c009303530024c1194009304950024c1c8c009308750024c03b40093008f0024c0494009308270024c16bc009305eb0024c17a40093038b0024c0e54091900018442800060142000181ac8000600420001805e800060e5200018234800060992000180ec8000609b6000184378000610e600018237800060692000181a38000609720001806b8000609c2000182728000606ce0001824080006003a0001826a8000606d2000182318000608e6000182638000606ca000181af800060156000181a980006014a0001805780006015a000182688000606a200018388800061076000180218000611de00018241800061012000182e1800060b5a000181aa8000606ae000181788000603c200018142800060162000180788000601ee000180b4800060d220001800080126091a004981c8801260012004981c98012610f6004982f380126086e0049838d80126061e004981b98012600b600498204801260ba6004980e880126023a0049840f801260bbe06708000c2214000304730000c0d94000308730000c1384000304e50000c1ca4000300bd0000c11a4000304c90000c0d240003046f0000c02ac000300a50000c1344000300210000c0d4c000300ad0000c1c44000303510000c0284000300af0000c0764000304db0000c21bc000304b90000c035c000308ef0000c010c000303670000c12040003001d0000c13540003035f0000c20ec000305c30000c16b4000300b10000c03c4000306910000c03dc000301550000c0d64000304c70000c120c000303550000c0a14000308090000c0d5c000301e10000c0d1c000303690000c118c000303890000c0e1c000300010024c179c009304370024c017c0093037d0024c002c0093071b0024c17340093035b0024c0124017f0337005fc047c017f025b005fc0a4c017f0627005fc0ae4017f02dd0337402c60b5e00b182d9802c6071200b181c981232015708850055c0284015703590055c0084015700bd0055c1ca4015704690055c1324015701d90055c136c0157086f0055c21cc0157046f0055c0d24015704b90055c035c015704e10055c1394015703670055c12040157001d0055c1354015703690055c118c015703610055c0d7c0157034f0055c1254015700b70055c02fc0157082d0055c1344015706a70055c03b40157008f0055c21d4015707150055c0cdc015701250055c19c4015702db039340286110a00a1801080286017a00a183948028608d200a182648028603b200a1826d8028610de00a184398028608de00a181a480286097200a1806b8028609c200a182728028606ce00a1824080286003a00a1826a8028608e600a182638028606be00a18050802ae09a200ab8055802c606a600b180588031608ba00ac8058c2214016301d90058c136c0163086f0058c02f4016304730058c0d94016303510058c1c44016300430058c23bc0ce500ad8442802b6069e00ad8235802b60c7200ad825a802b60a0200ad82ad802b60a7e00ad80e1802b60ebe00ad80dd81112015704e10055c1394015703670055c12540157004b0055c03b4028d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x729002bc096400af0089002bc114400af0353002bc02f400af0469002bc132400af04b9002bc21cc00af0001002bc0d8c00af079b002bc0d7c00af001d002bc138400af04e5002bc0d9c00af0841002bc076400af04db002bc21bc00af00d7002bc120400af04d5002bc015c014b03570052c1a5c014b00f10052c012c014b03590052c0284014b00cb0052c0d6c014b07c90052c1e84014b07cb0052c1004014b01ad0052c092c014b07d702a640286110a00a1823e802860e5200a1812c8028609ca00a181b380286090200a1826a8028606d200a1823180286105200a1838a802860e2e00a183e4802860faa00a183388028605c6066e802bc221400af0049002bc0d7400af034f002bc0d4400af047d002bc1ca400af0259002bc022400af0451002bc0d4c00af00bd002bc11a400af04c9002bc12e400af0873002bc000400af0363002bc1e6c00af035f002bc007400af04e1002bc139400af0367002bc210400af01d9002bc136c00af086f002bc11bc00af00d7002bc120400af04d5002bc11cc00af04c7002bc192400af00a5002bc0bc400af03cd002bc028400af04e9002bc0d5400af00570055c17ac015700f10055c023c015700910055c012c015708df0055c0d64015701a10055c1314015703770055c17e40157011f0055c04ac0f2100a5844280296009200a581ae802960e5200a581a88029604b200a5843980296017a00a5823480296099200a5823780296069e00a5823e802960c92) (ReplayFast.packedGroup 0 0xaf0885002bc012400af035d002bc0d3c00af0351002bc11f400af))))
def a10 : List (Nat × Nat) := [(0,0xff06002b805c020), (36,0x1be0c0057013c05c020), (43,0x37c1800b005700b8040010), (45,0x3f41f40f105a02c015a0a90508274122071), (47,0x6232d3155036616106802c015a0a9050824411c08404001fc0e206e03601840bc05402800f804001f), (68,0x1be0c005700c405c020), (80,0x65f2d305801c00cf06482c012208404001c40bc054028012004001f), (86,0x6f02f81680b3057027c12202e), (88,0x5a60b002000c205e028008001a009)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x918112802460a2e009182668024606960091847b8024602e205a68022c2214008b04e10022c11ac008b02830022c133c008b01e70022c066c008b04e50022c0d9c008b04810022c0da4008b04630022c067c008b01a30022c1004008b04450022c0704008b02170022c14a4008b05170022c0c9c008b034b0022c0754008b023f0022c0894008b04cd0022c23dc008b00450048c0604012304f90048c16c4012304770048c0c94012300d90048c151c0cdd008984428022605e2008984898022610e6008982708022609ca008981b38022606be0089800e802261076008981a780226108e0089826c80226000200898235802260506008982678022610a60089817e8022609c6008982408022609aa0089805e8022603360089823980226098e00898088802260056008981aa80226033e008980d18022608020089826280226088a008980e08022601320089802f802260fb600898112802260a520089826680226064e0089847b802260302008980bf802260b62008982e88022601a20089805181b6200bf0885002fc100400bf01c1002fc11ac00bf0481002fc0da400bf0463002fc101400bf0623002fc06fc00bf077b002fc134c00bf021b002fc19c400bf015b002fc1bac00bf01870440400ae0222002b8081800ae0056005f823c8017e027205a68024c22dc0bf5003b8442800ee069e003b8235800ee017a003b8439800ee09c2003b82bb800ee0a9e003b8324800ee096e003b8178800ee05ea003b8316800ee06ae003b81aa800ee09ce003b8015800ee0206003b8088800ee0bc6003b801d8169a008308850020c0d3c008303530020c11ac008300010020c079c0083001d0020c02f4008308730020c1384008304e50020c0d9c0083035f0020c0c7c008302590020c2134008305770020c153c008303370020c0a6c008302f50020c0d8c008308410020c1924008304b70020c20fc0083062d0020c0d5c008303550020c1334008304e70020c00ac008308f70020c04440083017302f1400fe078a003f81e1813b2004302830010c0694004303c5027640006110a000184398000609c2000182728000606ce0001824080006003a0001826a80006097200018000800860d62002184378008609b6002180ec80086108e04c88000c2214000308730000c1384000304e50000c0d9c000304810000c0074000304d50000c02f40003034f0000c1ca4000300490000c0004004303210010c1a9c004300cb0010c0334004300cf0010c0d6c004303590010c0d44004307c903c140006110a0001802480006017a000183948000608d20001826480006097200018439800060002002181b1800860f36002181af80086003a002182708008609ca002181b380086108200218010800fe03b2003f826d800fe10de003f8237800fe0692003f806b800fe0902003f826a800fe06d2003f81b5800fe06c2003f827a800fe069e003f801f8010606a6004180568010606a20041813d801060086004181ae8010608be0041802b80106066e0041802e801060f6e0041845680106008204ce802bc12e400af079b002bc138400af04e5002bc0d9c00af0791002bc23ec00af05eb002bc17a400af0181002bc16bc00af05b3002bc0e2c00af03950246400fe110a003f805e800fe0e52003f8234800fe0992003f825c800fe10e6003f8000800fe06c6003f83cd800fe06be003f800e800fe09c2003f8272800fe06ce003f8420800fe03b2003f826d800fe10de003f8237800fe01ae003f8240800fe09aa003f8239800fe098e003f81a7800fe0602003f802b800fe0616003f8092800fe0252003f8021800fe007e005f833c8017e03d2005f81a88017e06aa005f81ae8017e04b2005f823e8017e0c92005f802f8022600960089805080d6200af0885002bc012400af00bd002bc1ca400af0469002bc132400af04b9002bc21cc00af0001002bc0d8c00af079b002bc0d7c00af001d002bc138400af04e5002bc0d9c00af0841002bc076400af04db002bc21bc00af00d7002bc120400af04d5002bc0da400af036b002bc0d8400af04f5002bc11cc00af04c7002bc0d9400af034f002bc014400af0147002bc237c00af035d002bc0bdc00af06bf002bc096400af005d002bc1e4400af08fb002bc1a5c00af0181002bc0d5c00af01e3002b40176110a005d819b801760226005d808b80176090e0798802bc221400af0473002bc0d9400af0001002bc02f400af0729002bc11a400af04c9002bc237c00af06bf002bc0d7c00af0873002bc131c00af04b9002bc0d8c00af079b002bc051c00af035d002bc007400af04e1002bc139400af0367002bc210400af01d9002bc136c00af086f002bc035c00af0481002bc135400af034f002bc012c00af00a101ac4014601da0051804780146104e005182d7801460bd6005182f4801460716005181ca81232009308850024c0d7c0093001d0024c21cc009304e10024c1394009303670024c0004009308410024c02f4009307290024c11a4009304c90024c12e4009300d70024c1204009304d50024c11cc009304c70024c012400a3035d0028c114400a303530028c022400a30051002bc033c00af043b004e40146110a00518044801460092005181ae8014608a2005181a980146017a005183948014608d20051826480146097200518439801460002005181b1801460f36005181af80146003a005182708014609ca005181b3801461082005180ec8014609b6005184378014601ae005182408014609aa0051823980146098e005181a78014606a20051812c8014608fa0051802b8014605520051815180146055e005180f28014603c6005181aa8014606ae005183c98014601e200518047801460122005180bc8014600960051846f8014606b2005183e5801460802005182628014606de005181bb8014606ea005182dc8014600a2005d841480176104e005d80d6801760496005d81938154a00a3079b0028c0d1c00a301230028c04ac00a305b50028c17e400a3005d0028c01440e35) (ReplayFast.packedGroup 3 0x2f8270800be04be002f8273800be054e002f8156800be09ca002f81b3800be06be002f800e800be1076002f8000800be0506002f8267800be10a6002f817e800be09c6002f80f3800be0902002f826a800be0336002f81b4800be08c6002f8178800be036a002f8044800be06ae002f8022800be06aa002f8081800be0122002f8017802660b6a0099847b802660676009980ad8026602c200998266802660ce2009983b9802660c720099810c802660ea2052e8017c2214005f00bd0017c040c005f08730017c1384005f04e70017c0004005f01830017c05c4005f04790017c169c005f07070017c00bc01330219028b40246108e0091826c8024610a6009182708024609ca009181b3802460fb6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x8980228022602ee008980bf802260f720089830e802260702008981bf80226012a008982e48022602c206d88022c1384008b04e50022c0d9c008b05b70022c23dc008b03390022c1334008b02250022c07f40401002f8442800be108e002f81a7800be08d6002f805e800be09b2002f8150800be0562002f8024800be06c6002f8489800be10e6) (ReplayFast.packedGroup 0 0x22609c2008982728022606ce008980d580226035e0089826180226088a))))
def a11 : List (Nat × Nat) := [(0,0x30015c02e), (16,0xb500f1064830412208e0448210038018), (21,0x2000e206e026812407003501800b4052008), (23,0xd903441680ae050027c122089028013c07c03c01c00d406002e), (29,0x1a00b405802b814009f048812407803801a80c005c010), (31,0x2d402d4038018), (32,0x3c419e0b4057028012208001f00f007603501800b803c010), (34,0x6230bf030416409f04c82000fe06e02f015007c03b), (36,0xd204001fe0ee05a028013e08e), (40,0x358969823e0c004001840bc05001f00c004001f), (43,0x31196983660c004001fc0dc06102f0140060020), (46,0xe8471706f034019e08e04201fc0e206f), (47,0x358830417c0a004f8274130091043021010007f03701b00c205402680f807602d), (68,0x6232aa03041680b2056827c12208d04202000fe06e02f01500a004f02480f807803b)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f805e800be021e002f81af800be003a002f8170800be1082002f81b1800be05d6002f8337800be0556002f81a7800be09aa002f81b0800be09ee002f8458800be08e6002f8263800be06ca002f8017800d6004a00358075800d601ee003580a0800d6006a003781a8800de007a0037801b800e609a200398388800e6122600398326800e60b86003983c7800e60ba600398099800e606e6086c801bc2214006f035f001bc21cc006f04e1001bc1394006f0367001bc1204006f001d001bc1354006f0023001bc1ca4006f00bd001bc0d3c006f0369001bc118c006f0361001bc13dc006f08b1001bc0004006f02eb001bc19bc006f02e7001bc19c4006f02e1001bc2104006f02ab001bc00bc006f0025001bc0604006f0363001bc0ac4006f029f001bc0c7c006f0037001cc232c0073084d01a9400de110a0037805e800de006a003781a8800de007a003781af800de10e600378270800de09ca003781b3800de09020037800e800de09aa00378011800de0e52003781a7800de06d200378231800de06c20037827b800de116200378000800de05d600378337800de05ce00378338800de05c200378420800de055600378017800de004a00378076800de01d6003781b1800de0562003781b5800de09ea00378089800de022e00378014800de090e0037847a800de032a003781a9800de11be003782e1800de10a600378178800de04760408801ac2214006b035f001ac21cc006b04e1001ac1394006b0367001ac1204006b001d001ac1354006b0023001ac1ca4006b00bd001ac0d3c006b0369001ac118c006b0361001ac13dc006b08b1001ac0004006b02eb001ac19bc006b02e7001ac19c4006b02e1001ac2104006b02ab001ac00bc006b0025001ac0604006b0363001ac0ac4006b04b7001ac0d4c006b08cb001ac046c006b035d0019c22140067047d03da400be110a002f8000800be10e6002f8270800be09ca002f81b3800be0902002f800e800be09aa002f805e800be069e002f8065800be019a002f8067800be06b6002f81ac800be0cc203508014c044c0053011703154009e110a002780008009e0046002783948009e05c2002781b18009e10e6002782708009e09ca002781b38009e0902002781b48009e08c6002781738009e0ce2002781758009e0cde0027805e8009e069e0027800e8009e09aa002781b08009e09ee002784588009e00e2002780338009e00da002780398009e09be002784298009e09b60027838d8009e10de002780a58009e0c82048c8012c16bc004b05b30012c034c004b00e1036c4008e110a002380008008e10e6002382708008e09ca002381b38008e09020023800e8008e09aa0023805e8008e06d2002381b08008e09ea002381af8008e069e002381818008e0046002581a48009608de002580ec8009609b60025843780096092600258358800960e66002581a98009608d60025828780096015a002581948009608ba002582288009606c600258268800960d4e002580c8800961226002580128009e09b20027802c8009e0e6a002784028009e0686002781a28009e0e3a002783f48009e0ffa002780c38009e0306002780ba8009e02fe002781838009e084e0027842a8009e0f12002783778009e095e002784008009e06620027801c8009e006e0027801a8009e102e002782738009e0aae002780d38009e0aba002784188009e080a0027817d8009e094e002782698009e004e0029838d800a602a200298014800be0b52002f8187800be0ada002f8401800be043a05148014c2214005308730014c0d3c005303610014c13d4005304e10014c1394005303670014c1204005303690014c02f40053001d0014c1354005300010014c008c0053046f0014c0764005304db0014c21bc005304930014c0d4c005303490014c1ccc0053050f0014c02b40053045d0014c0d8c005304510014c1344005309130014c0644005300250014c0164005304d90014c0d140053071d0014c1fa4005307350014c0c0c005307fd0014c1e24005303070014c1bbc005306a70014c060c005304af0014c2004005300390014c0ca40053017f0014c0d0c005300350014c061c005308170014c139c005300270014c138c0053046b0014c1ac4005308550014c155c005301a70014c1574005304270014c20c4005304050014c129c005307390014c00cc005303310014c11cc005304c70014c0d7c005307ff0014c0c14005303a90014c0ddc0053053d0014c18ac005304370014c08cc005303330014c0bcc0053054b02bf4009e030e002780c88009e08c6002783c68009e0dd60027807c81b5a004b08850012c21cc004b00230012c11bc004b03490012c0004004b04e10012c1394004b03670012c1204004b001d0012c1354004b01d90012c136c004b086f0012c124c004b03530012c143c004b034f0012c1ccc004b046b0012c1ac4004b03030012c02f4004b01e70012c0a0c004b02090012c0ac4038d002384428008e0606002380008008e10e6002382708008e09ca002381b38008e09020023800e8008e09aa0023805e8008e09960023826e8008e10e2002382398008e098e002381af8008e069e002384238008e10a60023826c8008e0f0e002380cd8008e0046002580128009e004e00298358800a60052002f8040800be010a002f8041800be010e002f80f3800be06a6002f8437800be08d6002f826d800be007e002f826f800be05fa002f8271800be0bfe002f8020800be0506002f8268800be0d4e002f8267800be1076002f801d800be0542002f8156800be0562002f812f800be09ce002f8024800be06c6002f8489800be005e004582ae8011605ea004580448011606ae004584188011601220045847b80116008a0099826680266088a009981128026607ba077a8048c2214012300bd0048c0444012308730048c1384012304e50048c0d9c012304810048c0074012304d50048c066c012300010048c060c012301730048c11e40123017b0048c178c012303550048c0d2c0811) (ReplayFast.packedGroup 3 0x3b80a4800ee01a605f2801cc221400730023001cc1ca400730001001cc21cc007304e1001cc139400730367001cc12040073001d001cc1354007300bd001cc0d3c007300cd001cc033c00730359001cc0d440073047d0141400de004a003780a0804ca006b0885001ac0d7c006b001d001ac21cc006b04e1001ac1394006b0367001ac0004006b0023001ac1ca4006b02e1001ac2104006b0363001ac1204006b0369001ac118c006b02e7001ac19c4006b02eb001ac19bc006b04d5001ac02f4006b04d1001ac1a9c006b0913001ac0094006b01410099400be110a002f8439800be09c2002f8272800be06ce002f8240800be06d2002f8231800be0046002f8394800be0002002f8173800be0ce2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2781738009e0ce2002781758009e0cde0027805e8009e069e0027826a8009e06c20027827b8009e1162002781b58009e09ea002781848009e021e002780178009e06aa002784528009e02020027801a8009e0072002780128009e006e002780aa8009e02d2002780898009e022e00278013800ee090e003b836d800ee0d46003b836c800ee0286) (ReplayFast.packedGroup 1 0x2784428009e06be0027800e8009e10e6002782708009e09ca002781b38009e0002002780118009e0e52002781708009e1082002781b18009e0902002781b48009e08c6))))
def a12 : List (Nat × Nat) := [(17,0x2b805c021), (18,0xd6216004001f40f206102f01500a0020), (19,0x2020b405802b805c02d), (20,0x74238182d014a08403f81c40de02d), (25,0x3c419e0c105a02a4122084), (26,0x80833815c08003601a006002e), (27,0xd6208003e81e40e206e03601a00c205e02a0140060020), (28,0xcf05a02b80a202e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6382718018e09a60063839d8018e0ce2006382d78018e090e006380828018e01da006380b48018e00e2006381038018e002e006384298018e080e006381a38018e001e006383958018e098a006380728018e1112035a8027c2214009f04490027c008c009f07290027c0a6c009f00350027c009c009f05430027c0ce4009f05810027c0d3c009f00010027c00e4009f03530027c02f4009f08730027c1384009f04e50027c0d9c009f04810027c0074009f04d50027c0da4009f04630027c0d84009f04f70027c22c4009f04730027c131c009f035f0027c0064009f01550027c03b4009f00710027c03bc009f007b0027c214c009f04e30027c0d24009f01d90027c1c7c009f020b0027c136c009f066f0027c1fac009f086f0027c13a4009f07f50027c04b40c8100198442800660b020019801a8006600460019839480066017a001981a78006610e6001982708006609ca001981b38006609020019800e8006609aa001981b48006608c6001981b08006609ee001984588006606be001980368006609c6001982088006610a60019838180066110a0019805e8006610e6001981af8006609c2001982728006606ce0019824080066003a0019826a8006600460019839480066069e001981b48006608c6001981b08006609ee0019845880066006a001982c08006600da0019827180066082200198429800660086001980008006608e6001982638006600e20019800c8013e011e004f82e18013e0b5a004f80588013e10de004f826d8013e09be004f80278018e00c6008a8036c120400db03690036c118c00db02d30036c1cdc00db06710036c1a7c0ee500698442801a6069e00698000801a60072006981a9801a6006a00698013801a6004600698394801a6017a00698439801a609c200698272801a606ce00698240801a6003a0069826a801a606d200698231801a606c20069827b801a6116200698239801a6098e006981af801a600e600698036801a605ee0069823e801a600b2006981a8801a609de0069814d801a60892006982c0801a60a8600698040801a6008600698077801a600e200698076801a6003200698047801a60b5e006982e1801a60b5a00698058801a610de0069826d801a609be00698041801a6099a00698027801a6011600698188801a600d6006980348021600c6008583388021606ae00858271802160522087c8041c1204010703690041c118c010702cb0041c0b14010704d30041c034c0cdd00818429802060a32008182b5802060692008181058020603de05008039c221400e7034f0039c000400e700390039c0d4c00e700350039c009c00e700230039c1ca400e700bd0039c21cc00e704e10039c139400e703670039c120400e7001d0039c135400e703690039c118c00e703610039c13dc00e708b10039c11cc00e704c70039c0d7c00e702a10039c22b400e702530039c096400e700470039c03ac00e700ed0039c133c00e703510039c1af400e704ef0039c007c00e704490039c160400e703550039c01c400e700ef0039c214c00e705190039c181400e703490039c082c0a0100718270801c609ca007181b3801c60e2600718386801c6099a007184278138a00db08850036c0d3c00db00010036c00e400db03530036c00d400db00270036c008c00db07290036c02f400db08730036c138400db04e50036c0d9c00db04810036c007400db04d50036c0da400db04630036c0d8400db04f70036c22c400db04730036c131c00db03650036c0d7c00db00670036c0d8c00db08650036c1b9c00db00590036c10ec00db06bf0036c1e7c00db00330036c194c00db054f0036c15dc00db04cf0036c0d5400db08a50036c0d5c00db062d0036c040c00db04e70036c044402650067814d8019e0892006782c58019e08b20562802cc138400b304e5002cc0d9c00b30865002cc1b7c00b30827002cc16bc00b306e1002cc05bc1019004784428011e10e6004784328011e006a004780118011e0e520047805e8011e069e004782708011e09ca004781b38011e09020047800e8011e09aa004781b48011e08c6004781b08011e09ee004784588011e08e6004782638011e06be004784568011e04b20047835e81b7a008b058f0022c0a840b2100398442800e6088600398228800e608be003982ad800e60a7e00398289800e6088a003980dd800e6036e003983b281002006b0885001ac0074006b00bd001ac21cc006b04e1001ac1394006b003903534009e110a002781af8009e06c20027827a8009e10e6002782708009e09ca002781b38009e017a002782408009e003a0027826a8009e0046002783948009e069e002781b48009e08c60027827b8009e1162002780008009e05d6002783378009e05ce002783388009e05c2002781b18009e1082002780178009e004e003581ab800d605620035814f800d608e600358263800d6004a0035807b800d6030200358465800d606a600358221800d611aa00358268800d60082003583c7800d60f160035801e800d601fa00358084800d2008308850020c131c008302f70020c1274008306490387400f606d6003d8243800f609e2003d81fb813ca006b0885001ac0004006b0023001ac1ca4006b02e1001ac0d8c006b035f001ac0d84006b04f5001ac21cc006b04e1001ac1394006b0367001ac02f4006b0481001ac0074006b04d5001ac0da4006b0463001ac0bac006b066f001ac0b9c006b0671001ac2104006b002f001ac0604006b07a3001ac05a4006b0035001ec01fc007b0853001ec0d1c007b003b001ec0134007b0149001ec1c6c007b06d9001ec03840e55003b81a3800ee09c2003b8272800ee06ce003b80c0800ee0f46003b80aa800ee0bb6003b8030800ee02b2003b838d800ee0db2003b8023800ee01a605ee8017c1ca4005f04810017c0da4005f036b0017c044c005f01170017c048c005f011d0017c047c005f04870017c0094005f06a30017c0554005f01690017c054c005f01430017c1b64005f01490017c034c0be5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7b8239801ee098e007b8076801ee00e2007b8077801ee10a6007b8040801ee03b2007b821f801ee09b6007b81a8801ee10de07f48039c112400e700230039c1ca400e704730039c0d9400e702f70039c21440d7d006384428018e069e006380008018e0072006381a98018e006a006380138018e0046006383948018e017a006384398018e09c2006382728018e06ce006382408018e003a0063826a8018e06d2006382318018e06c20063827b8018e1162006381b58018e09ea006382398018e098e006381af8018e00d20063821f8018e06a20063835e8018e00b2006382778018e0536006382248018e0b02006382a18018e009e006382668018e109e006381658018e10c2006380418018e0952) (ReplayFast.packedGroup 2 0x1ee110a007b801a801ee004e007b81a7801ee0002007b801c801ee06a6007b819b801ee00e6007b8224801ee0a86007b82c0801ee017a007b8011801ee0e52007b8092801ee10e6007b8270801ee09ca007b81b3801ee0902007b800e801ee09aa007b81af801ee0e32))))
def a13 : List (Nat × Nat) := [(12,0x2c010007f83b81bc0be05a02b80bc037017007c02200e), (19,0x2020b405802b80a002e), (23,0x3a11ac410007f03e81e40e206f03081780a8020), (26,0x5a02b80a202e), (28,0x19e0c105f02d013e084), (29,0x6230d9858410007f03e81e40ec06e03401840bc054), (30,0x74238181a80cc064), (32,0x2bf03401680b0056828009e00f), (34,0x3c41bc0cf065031811c071), (35,0xd106782d015c07f037017805c01f), (39,0x3fc19e0be05a02c015c05e01b80b802200e), (44,0x188c10007f03701840bc054028008003e00e), (49,0xcf05f02d01600ae03701980bc02e), (51,0x4001fe0f1068033c17c08e), (52,0xcf05f02d01600ae05001b80bc02e), (54,0x1ac42c00ff07d82ec10006102a014004001f), (56,0x188caa811e08003fc1dc0de06082f80bc05401f008003e00e), (57,0x10007f83b819e0be05700b803e00f), (61,0x16107f833c17c0b405802b80de02e), (64,0x10007d83dc17c0b0057028008002e), (65,0x1ac41fe0f705b81840b2054)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf81b48003e08c6000f81b08003e09ee000f84588003e0b66000f82d78003e10ea000f80068003e01c6000f81c68003e0db2000f81cc8101a001b08850006c0c04001b00350006c008c001b07290006c02f4001b034f0006c21cc001b04e10006c1394001b03670006c1204001b001d0006c1354001b03690006c118c001b03610006c13dc001b08b10006c16cc001b03270006c16bc001b00010006c0d7c001b000b0006c1b64001b07e30006c0e7c001b069f0006c11d4001b04070006c19c4001b03850006c1234001b086f0006c136c001b01d90006c214c001b02070006c01b4001b021102974002e110a000b81928002e006a000b80118002e0e52000b805e8002e069e000b84398002e09c2000b82728002e06ce000b82408002e003a000b826a8002e06d2000b82318002e06c2000b827b8002e1162000b80008002e113e000b80698002e01a2000b82468002e0cde000b81ac8002e10de000b81408002e09b6000b80ec8002e10a6000b83848002e058a000b80ff81222001308850004c00d4001300270004c008c001307290004c02f40013034f0004c21cc001304e10004c1394001303670004c12040013001d0004c1354001303690004c118c001303610004c13dc001308b10004c0004001304730004c131c0013035f0004c00e4001303530004c1c640013000b0004c018c001303510004c1af4001300690004c0164001304ef0004c0a6c001304490004c150c0013004f0004c0ce4001304cd0004c213c001307df0004c2184001302c50004c020c001304e30004c134c001306710004c19bc001305af0004c03e4001301550004c03b4001305f30004c17bc001300710004c081c001301450004c0c3c001300170004c137c0013051b0004c1494001304070004c136c001303110004c003c0013000d0004c21bc001304370004c1234001300e90004c00240d5500698442801a600160069805e801a606c200698439801a609c200698272801a606ce00698240801a606d200698231801a609ee0069808b801a600e604ee8031c221400c7000b0031c21cc00c704e10031c139400c703670031c120400c7001d0031c135400c7035f0031c0d3c00c700010031c00e400c703530031c1c6400c700350031c009c00c700230031c1ca400c700bd0031c10fc00c7047d0031c096400c700690031c019c00c7011701b14002e110a000b84398002e09c2000b82728002e06ce000b82408002e003a000b826a8002e06be000b81a78002e0002000b801c8002e06a6000b838c8002e006a000b80118002e0e52000b805e8002e06d2000b82318002e06c2000b827b8002e1162000b81b58002e09ea000b80318002e023a000b808f8002e00e6000b81b18002e0226000b82438002e007a000b80028002e06a2000b821f8002e08fa000b81418002e04b2000b82a78002e0aee000b82678002e05ea000b81788002e0c5a000b82738002e101e000b80498002e01e6000b807a8002e0b7e000b82d58002e01a207e28002c2214000b00850002c21cc000b03630002c2194000b00bd0002c008c000b07290002c0494000b03370002c1384000b04e50002c0d9c000b04810002c0074000b04d50002c0d7c000b07190002c00d4000b00270002c0d3c000b03690002c118c000b03610002c13dc000b08b10002c11cc000b04c70002c10ec000b08f30002c170c000b05ad0002c021c000b00ed0002c209c000b05af0002c0c9c000b03250002c22b4000700230001c170c000702f10001c1ca4000704730001c131c000700890001c093c000702510001c002c000704370001c0014000700030048c0d64012303550048c0a140b0d000b80118002e0b5a000b817a8002e0e52000b8005802461136009181ad8024606ae009181498154a011308850044c008c011305ad0044c0bd4011305c30044c1ca4011300bd0044c11cc011304c70044c0d3c011300890048c10dc0123000b0048c226c0123035b0048c0d5c012307d50048c0a4c012304bd02a840226110a008981788022600460089839480226017a008981a780226000a008980018022606b2008981aa802260faa0089814280226097605548043c171c010f05bb0043c0dec010f0371021b40216110a008584398021606c60085843280216017a00858011802160e520085809280216066e008581a78021609c2008582728021606ce0085824080216003a0085826a8021606d2008582318021606c20085827b802161162008581b58021609ea0085823980216098e0085803d8021606a20085835e8021611e6001a803dc221400f7047d003dc096400b9001b84428006e10e6001b82708006e09ca001b81b38006e0902001b800e8006e09aa001b81af8006e0e32001b801a8006e0046001b82398006e098e001b82e18006e0b5a001b800d801ee01da007b82e3801ee0b76007b81bd801ee06e20436800dc2214003702f5000dc0bc400370873000dc1384003704e5000dc0d9c00370481000dc0074003704d5000dc0d7c00370719000dc00d400370027000dc008c00370729000dc02f40037034f000dc0da400370463000dc0d84003704f7000dc22c4003708ad000dc209c003705af000dc02c40037086f000dc136c003701d9000dc214c0037007b000dc1b64003707e3000dc1a7c0037001b0042c19c4010b028f015c401ee110a007b8192801ee0046007b8394801ee10e6007b8270801ee09ca007b81b3801ee0902007b800e801ee09aa007b805e801ee06d2007b8231801ee069e007b844c801ee01a6007b81ac801ee0cde007b83c1801ee0502007b825d8155200e708850039c0cdc00e708730039c138400e704e50039c0d9c00e704810039c007400e704d50039c0d7c00e7034f0039c000400e700390039c0d4c00e707190039c00d400e700270039c008c00e707290039c02f400e703690039c118c00e703610039c13dc00e708b10039c112400e705430039c01cc00f7007b0042c22b4010b05af0042c019c010b00830042c11f4010b04cd0042c006406a1) (ReplayFast.packedGroup 4 0xc708850031c0cbc00c708730031c138400c704e50031c0d9c00c7035f0031c007400c704d10031c20ec00c700350031c008c00c707290031c02f400c7034f0031c120400c704d50031c0da400c704630031c0d8400c704f70031c22c400c704730031c131c00c7049d0031c239400c7078b0031c03dc00c700b30031c16bc00c705b30031c0c9400c703270031c003c00c703530031c117400c700630039c134c00e706d90039c1f8c00e700e10039c11d400e706710039c207c00e703f50039c01a400e7066f0039c036400e703590039c096c00e708910039c090400e707470039c0eec0aa10069816181f8200c708850031c0c9c00c700350031c008c00c707290031c21cc00c704e10031c139400c703670031c120400c7001d0031c135400c700bd0031c0da400c704630031c0d3c00c703230031c034c00c700d10031c035400c707690031c19bc00c703590031c103c00c700170031c123400c7086f0031c136c00c701d90031c214c00c700430031c16b400c702f50031c013c00c706710031c039400c7035b0031c11d400c7025b0031c09040aa1004f81448013e0e7a004f815d81e12002f0885000bc19bc002f033f000bc1ca4002f00e9000bc0e4c002f0671000bc199c002f004302d64003e110a000f84398003e09c2000f82728003e06ce000f81af8003e003a000f841d8003e006a000f80118003e0e52000f805e8003e069e000f82408003e09aa))
def a14 : List (Nat × Nat) := [(1,0x8804001dc0e406f83701b00d006782c015c05001800b802200e), (2,0x1fc0e406782d01600ae03780b803e011), (4,0x19e0be05a02c015c02e), (5,0x5802000ff05a02b80b205701f80b803e01c), (6,0x16008f04001fe0e605a02b80bc03f017007c03800e), (7,0xb004782000ff07302d015c06e02780b803e00e), (11,0x1d0422010007f82d010807803881840ba050010007402200e), (13,0x2200ee072037819e0b405802b807c030017007c02200e), (39,0x3fc1fa0f907883941b80d6), (49,0x2000ff06702f81680ae037019c05c011), (52,0x8003fc1fa0f907883941b00d7), (61,0xe84717078837819e09104201fc0e206f), (67,0x55408f017807c02000f803801a009)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4e7004cc197409c5009384428024e10e6009382708024e069e009382398024e06be009381b08024e09ea0093800e8024e0002009380118024e0e520093805e8024e09ca009381b38024e09020093826a8024e06d2009382318024e09ee009384588024e006a009380138024e09a2009380348024e099e0093836c8024e1076009382638024e06ca009381928024e01b2009383378024e04fa009380498026605160099815c8026604be009981a8802660e2200998472802660daa0099839080266003e0099807b8026606aa009982d9802660406009981ce8026609120099819c8176a012704cf0049c1394012703670049c1b640127083b0049c139c0127080f0049c1f8c012700a30049c03d4012700f70049c216c0e4100698272801a606ce0069841d801a60e5200698240801a609aa00698263801a60086006983f1801a60b660069807b801a60e420069817b801a60506070e8021c2214008703f50021c10bc0087028b0021c096c0571000b84428002e10e6000b82708002e09ca000b81b38002e06be000b800e8002e0012000b82688002e1076000b801a8002e004e000b80118002e0e52000b805e8002e069e000b82408002e09aa000b81b48002e08c6000b81b08002e09ee000b84588002e0086000b82d78002e0b66000b81928002e064e000b8005801a608ba00698039801a609a60069836c801a60fc600698070801a60ce20069840f801a6051e006981fa801a600d2009383378024e01b2009381ac8024e04b6009384488024e0482009383a38024e077605508039c221400e703270039c0c9400e700230039c1ca400e708730039c138400e704e50039c0d9c00e704810039c007400e704d50039c0da400e704630039c0c8c00e700d10039c034c00e707690039c0d6400e7066f0039c10bc00e7000f0039c19c400e700e50039c0d6c00e7025b0039c018c00e7088f02074018e07e6006381208018e0fba006382aa8018e075e05048007c2214001f004f040f4002e110a000b84398002e09c2000b82728002e06ce000b81af8002e003a000b82688002e1076000b801a8002e0046000b83948002e017a000b81a78002e0902000b826a8002e06d2000b82318002e06c2000b827b8002e1162000b82d98002e0b5e000b81a98002e0d8e000b843a8002e0d36000b80598002e001e000b81cc8002e0016006381c68101a001f08850007c008c001f07290007c21cc001f04e10007c1394001f04d10007c0d4c001f06c70007c0d9c001f04810007c0074001f04d50007c02f4001f034f0007c0da4001f04630007c0d84001f04f70007c22c4001f035f0007c00d4001f069b0007c02cc001f000f0031c0a5c00c7083b0031c16cc00c705af0031c134c00c706d90031c0b2400c7065f0031c038c00c705450031c101c00c7006d0031c0e1400c702070031c123400c708530031c21bc00c701d9026d4010e110a004380318010e10e6004382708010e09ca004381b38010e06be0043800e8010e0012004382688010e10760043801a8010e0046004383948010e017a004381a78010e09020043826a8010e06d2004382318010e06c20043827b8010e1162004382398010e098e004381b28010e01da0043807b8010e00e6004383888010e0f72004382e98010e0b9a004380218024e06a6009380488024e086e009380548024e0706009381ff8101a008708850021c0d84008704f50021c21cc008704e10021c1394008703670021c1204008703690021c018c008700090021c1344008704730021c131c008700350021c0d7c008700f70021c00740087083b0021c0d94008700730021c1c440087078f0021c00f4008700230021c1ca4008707210021c1094008703510021c05a4008701410021c009c008700bd0021c0d3c008704d50021c118c008704f70021c22c4008700010021c110c0087045d0021c224c008707f70021c207c008705810021c0204008704e30021c19c40087033b0021c010c012700650049c0424012701330049c0e940bb900738442801ce01ee00738076801ce00c600738439801ce09c200738272801ce06ce007381af801ce003a00738004801ce09a20073841d801ce006a00738011801ce0e520073805e801ce069e00738240801ce09aa007381b4801ce08c6007381b0801ce09ee00738458801ce000200738239801ce098e007380398024e0632009381418024e05ee009382358024e0ba6009382e68024e06a6009380488024e086e009380548024e0706009381ff8101a0123009b0048c0de4012306d90048c197c080d00858487802160db20085804d80216014e04368039c221400e700010039c0d3c00e7043f0039c21cc00e704e10039c139400e703670039c0d7c00e7001d0039c002400e704d10039c20ec00e700350039c009c00e700230039c1ca400e700bd0039c11cc00e704c70039c133c00e707b90039c0bdc00e706c70039c0d4c00e701c70039c0a840bf5006384428018e10e6006382708018e09ca006381b38018e06be0063800e8018e0012006382688018e10760063801a8018e004e006380118018e0e520063805e8018e069e006382408018e09aa006381b48018e08c6006381b08018e09ee006384588018e0002006382398018e098e00638031801ce06a20073821f801ce00e60085814180216099e0085804b8021601f60085804480216101e008580798021601ee0085830e802160f160085804280246086e0091836c8024601a2048a8044c22140113025f0044c153c0113062d02bb40216110a008584398021609c2008582728021606ce008581af80216003a0085826880216107600858011802160e520085823980216098e008581a7802160c3a008582e8802160f1600858261802160146008583638021606b6008581a98021604be05f68039c221400e7032f0039c21cc00e704e10039c139400e703670039c0d7c00e7001d0039c20ec00e700350039c11cc00e704c70039c0d3c00e702f70039c11ac00e7078b0039c0d4c00e700f70039c02cc001d) (ReplayFast.packedGroup 4 0x276110a009d81af8027610e6009d82708027609ca009d81b3802760db2009d80058027606c6009d800e802760012009d8268802761076009d801a80276004e009d8011802760e52009d805e80276069e009d82408027609aa009d81b48027608c6009d81b08027609ee009d8458802760002009d827a8027608e6009d826380276099e009d804b802760132009d832d802760daa009d802c802760f72009d81a98027601ee009d8221802760b5e009d82d98027601b2009d807080276073a009d8337802760ce2009d82ed8027610c6009d80268027600ee009d82668027609c6009d80ff802760422023e804cc0bdc0133070f004cc10fc0111009782678025e09ca009781b38025e0db20097841d8025e0902009781b48025e09ce009784078025e0fc6009780518025e01ea0097807b8025e0816009782e88025e0f720097821b8025e012e0099831080266020e00998085800f2012708850049c0d7c012708730049c1384012704e50049c0d9c012706d90049c002c012703630049c0074012700090049c13440127083b0049c00d4012700270049c008c012707290049c02f40127034f0049c1204012704d50049c0da4012704630049c0d84012704f70049c22c4012700010049c13d4012704730049c131c012705110049c01a401270093004cc16bc013300f7004cc1c84013302f7004cc1b1c0133070f004cc0d4c0133043f004cc071c01330209004cc0224013301ed004cc0bf40133))
def a15 : List (Nat × Nat) := [(5,0x3fc17c0b405802b80dc02e), (7,0x7f83f41f20f106f03701ac0be), (33,0x4001e20ee07283341920b0), (49,0x7403941b00d6068033819a0c9), (52,0x1d08cbe57e08003b81ca0e006483041680b004202000dc05602a014009e020), (57,0x2000ff06f033817c0ae02e81640ae02e), (66,0x358955029c07103701780a804f026812c08e00e), (68,0x7883341680b0050024411c084), (72,0x1ac423c0ce04001b80c205e02a014009e047010007c01c007), (73,0x7282f81680b005701b80ac02e), (75,0xe8465f2aa03801980c804001c40dc05602a014009e020), (76,0x57e07883341820b4058021009e00f), (78,0x6402f81680b005701b80ac02e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4e50026c0d9c009b04810026c0da4009b00090026c1344009b00bd0026c002c009b01190026c0454009b003d0026c0dac009b04870026c118c009b04f70026c046c009b04ef0026c008c009b07290026c0474009b01250026c0cdc009b035f0026c0074009b083b0026c00d4009b00270026c0d3c009b04d50026c22c4009b00010026c110c009b045d0026c17ec009b08930026c1864009b061b0026c1604009b081f0026c0bdc009b046b0026c0204009b04e30026c1334009b033b0026c19c4009b03510026c013400a705af0029c16cc00a700730029c03840db1004d84428013600ca004d803a80136006a004d8011801360e52004d805e80136069e004d84398013609c2004d82728013606ce004d824080136003a004d826a8013606d2004d82318013606c2004d827b801361162004d80758013601e2004d80b4801360b5a004d804580136111a004d82ef801360726004d80298013609be004d82468013609b6086e8005c2214001708730005c1384001704e50005c0d9c0017035f0005c0074001700090005c13440017083b0005c00d4001700270005c008c001707290005c02f40017034f0005c1204001704d50005c0da4001704630005c0d84001704f70005c22c4001704690005c0004001704730005c131c0017000b0026c0d8c009b004d0030c01dc00c300990030c239400c306d30030c016400c303530030c110c00c300950030c018400f3046b003cc16bc00f30351003cc03dc00f305d3003cc173400f3009b003cc10dc00f3037d003cc16b400f30129003cc04b4114500618442801860016006181b180186006a006184398018609c2006182728018606ce0061824080186003a0061826a8018600460061839480186017a006181a78018606d2006182318018606c20061827b801861162006181af801860012006182688018608e6006180008018600ee0061804c801860da60061841d8018600b2006181a980186012a00618221801860daa0061847280186009a0061819180186004e006181928018601a2006181cb8018601a6006181ac801860bb6006183378018604b600618030801e6050200798271801e600c600798049801e606a20079804e801e600f2007f803f80286099a00a182e18028603fe00a1817880286091200a1835480286058e00a181da81412013b056b004ec1464013b0205004ec083c088900958442802560002009581a78025608860095801a80256004e0095843980256056e02088049c1294050500778442801de10e600778270801de09ca007781b3801de06be0077800e801de001200778268801de10760077801a801de004600778394801de017a007781a7801de09020077826a801de06d200778231801de06c20077827b801de116200778000801de08e600778273801de012600778407801de00ee0095817b802560506070e803bc221400ef0023003bc21cc00ef04e1003bc139400ef0367003bc0d7c00ef001d003bc002400ef04d1003bc20ec00ef0729003bc02f400ef034f003bc120400ef04d5003bc0da400ef0463003bc0d8400ef04f7003bc22c400ef0035003bc139c00ef0093003bc20a400ef086f003bc136c00ef01d9003bc214c00ef05b3003bc039400ef0671003bc013400ef05af003bc034c00ef066f003bc002c00ef0363003bc009c00ef0001003bc1b4c00ef0059003bc01e400ef0077004ac0d4c012b04cd004ac138c012b0443004ac07fc012b0211011f4024e110a009380058024e06c6009384398024e09c2009382728024e06ce009381af8024e003a009380048024e09a20093841d8024e006a009382408024e09aa0093805e8024e08e6009382638024e01ee00938049802560c52009580428174a012708850049c0604012700f70049c03cc0127004d0049c002c012703630049c21cc012704e10049c1394012703670049c0d7c0127001d0049c0024012704d10049c20ec012700350049c008c012707290049c02f40127034f0049c1204012704d50049c0da4012704630049c0d84012704f70049c22c4012700010049c13d4012704730049c0bdc012706c70049c1c3c012703530049c10fc012702830049c071c012704cf0049c07b4012700d10049c0254012706890049c16d4012706070049c05340127072f001e40136110a004d84398013609c2004d82728013606ce004d81af80136003a004d80048013609a2004d841d80136006a004d8011801360e52004d805e80136069e004d82408013609aa004d81b48013608c6004d81b08013609ee004d8458801360002004d8239801360db2004d804e80136009a009382738024e0fc6009380518024e0b660093807b8024e0b9a0093817b8024e0506070e8026c2214009b009d0026c0d7c009b08730026c1384009b04e50026c0d9c009b06d90026c002c009b03630026c0074009b00090026c1344009b083b0026c00d4009b00270026c008c009b07290026c02f4009b034f0026c1204009b04d50026c0da4009b04630026c0d84009b04f70026c22c4009b04690026c0004009b04730026c131c009b025b0026c0264009b08e50026c0164009b03530026c110c009b004d0049c16cc012700f70049c174c012705cd0049c02a4012704c30049c10dc012705f70049c0dcc012703510049c170c012701290049c04b41145004d8442801360002004d81a78013606be004d84398013609c2004d82728013606ce004d824080136003a004d826a801360046004d839480136017a004d81b48013608c6004d81b08013609ee004d845880136006a004d80058013606c6004d80048013609a2004d841d8013608e6004d804c8013600b2004d81a9801360886004d836a801360db2004d832d801360126004d801380136064e004d807080136073a004d8338801360bb6004d814780136009a00a1826680286014200a5810880296043600a5827180296088a00a5803b8029603fa056a8050c00d4014300270050c008c014307290050c0004014300bd0050c0674014304170050c07fc0191) (ReplayFast.packedGroup 3 0x7582a2801d6064600758168801d60fc60075812f801d6051e0075815c801d60f5a00758217812f200c308850030c008c00c307290030c21cc00c304e10030c139400c303670030c120400c3001d0030c135400c300bd0030c0da400c304630030c0d7c00c303ed0030c134c00c308990030c034c00c303590030c19bc00c302630030c0a0400c302c10030c0ae400c3028702074014e110a0053801a8014e0046005383948014e017a005381a78014e10e6005382708014e09ca005381b38014e09020053800e8014e09aa005381b48014e08c6005381b08014e09ee005384588014e06be0053838a8014e111a005384378014e09be04da8026c2214009b03610026c13d4009b08730026c1384009b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x66f0029c0a0400a705af0029c0c9400a705b30029c0d4c00a704e30029c081c00a707050029c023c00a701650029c019400a70053003ac022c00eb0163003ac0c3c00eb044d02a340186110a006181938018610e6006182708018609ca006181b38018606be0061800e8018609a20061841d8018600460061839480186103e00618030801d60ede) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4810029c007400a704d50029c008c00a707290029c0d3c00a703690029c118c00a703610029c13dc00a708b10029c19c400a700310029c0d6400a700350029c009400a7) (ReplayFast.packedGroup 0 0x29c221400a7035f0029c21cc00a704e10029c139400a703670029c02f400a7))))))
def a16 : List (Nat × Nat) := [(5,0x17c0b405802b80dc02e), (38,0x17c0b405802b813e02e), (41,0x5802000fc07202e81680ae04f01b00ca05e02080c005c00e), (48,0x5802000ff07e83b81c80ce05f02c015c09102e816408202e), (73,0xf1064830416809f04882100fe03f), (78,0x2000f906082f81760b40580280108040)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x8181888020609b6008184378020600fe00818337802060286008182fa802060dba05a4803fc214c00ff0349003fc00d400ff0027003fc15ac00ff0001003fc0d3c00ff009d003fc07fc0a01006b8442801ae10e6006b8270801ae09ca006b81b3801ae0902006b81b4801ae08c6006b8076801ae00ea006b8338801ae02d2006b80aa801ae0012006b8026801ae06a6006b8363801ae06c2006b827a801ae09a2006b805e801ae0016006b808c801ae022a006b801e801ae09ee006b808d801ae09de006b8011801ae0e52006b808f801ae023a006b819b801ae06be006b800e801ae1076006b801a801ae004e006b81a7801ae09aa006b8458801ae0002006b8103801ae00ee006b8427801ae00d6007f811f801fe0622007f803c801fe0cde007f8162801fe0ede007f82a2801fe04160414803cc050c00f305dd003cc0cec00f30545003cc0ce400f3008302f9401ae061a006b8240801ae06d2006b8231801ae061e006b80ff801ae03fa006b8337801ae088a006b80a1801ae05fe006b82d2801ae0bda006b8069801ae01ba006b82ea801ae0db2006b827e801ae01c2006b80358106200ef0885003bc0d4c00ef0023003bc21cc00ef04e1003bc139400ef0367003bc11cc00ef04c7003bc0d7c00ef04cd003bc1c2c0e2500758442801d6001200758026801d606a600758363801d610e600758270801d609ca007581b3801d60902007581b4801d606d600758268801d6017a00758005801d60232007581b0801d609ea0075808a801d6090e00758231801d609ee0075808d801d609de0075819b801d606be0075800e801d610760075801a801d6004e00758011801d60e5200758000801d600ca00758103801d605a600758108801d60f5e007582a2801d6047e00758293801d6059a00c88032c00d400cb00270032c000400cb034f0032c214c00cb056b0032c146400cb03490032c084400cb021b0032c140400cb01fd022240186110a006180268018606a6006181b08018610e6006182708018609ca006181b3801860902006181b48018608c60061827b80186017a006180048018609a200618005801860236006182778018606be0061800e8018610760061801a80186004e00618011801860e52006181a78018609aa006184588018600c2006584298019603b20065826d8019610de0065838b801960e2a00658337801960cce06708030c221400c308730030c138400c304e50030c0d9c00c3035f0030c007400c300090030c134400c3083b0030c00d400c300230030c1ca400c300bd0030c0d3c00c304810030c135400c303690030c118c00c303610030c13dc00c308b10030c16cc00c305af0030c013400c303530030c0dac00c3000b0030c046400c304f50030c045400c304870030c046c00c304ef0030c0cdc00c300270030c018400cb06710032c1a7c00cb00250032c00c400cb00e50032c1dcc00cb066f0032c0d6400cb035b0032c10cc00cb076f0032c0a0400cb02c10032c11d40571) (ReplayFast.packedGroup 3 0x32c002400cb04d10032c20ec00cb00350032c008c00cb07290032c02f400cb034f0032c120400cb04d50032c0da400cb04630032c0d8400cb04f70032c22c400cb0065003fc01fc010306710040c00940cdd006b8442801ae06c2006b827a801ae10e6006b8270801ae09ca006b81b3801ae0902006b81b4801ae0012006b8268801ae017a006b8005801ae0232006b808a801ae007a006b8011801ae0e52006b808f801ae023a006b801a801ae004e006b81a7801ae003a006b826a801ae08c6006b827b801ae1162006b81af801ae02aa006b8076801ae02d2006b803a801ae0ce2006b80358020610a6008182b5802060a32008180ec80206061e))
def a17 : List (Nat × Nat) := [(48,0x58017c0b405802b812202e), (50,0x3589a742c00e005f02d01600ae050015008002e), (53,0x58417c0b405802b814002e), (58,0x8f03f417c0b405802b814002e), (59,0x8f02d815c09e02f010405c00e), (60,0x6b10be05e02000ff07702f816e08003e81e40d806803281840a803c)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s18 := by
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
  exact h18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1170 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1170 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1170 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1170 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1170 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1170 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1170 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1170 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1170 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1170 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1170 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1170 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1170 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1170 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1170 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1170 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1170 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1170 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1170 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1170 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1170 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1170 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1170 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1170 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1170 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1170 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1170 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1170 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1170 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1170 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1170 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1170 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1170 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1170 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1170 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1170 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1170 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1170 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1170 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1170 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1170 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1170 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1170 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1170 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1170 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1170 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1170 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1170 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1170 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1170 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1170 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1170 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1170 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1170 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1170 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1170 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1170 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1170 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1170 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1170 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1170 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1170 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1170 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 41, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1170 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<4073) : outRef i%2≠0 → outRef i/2<1170 ∧ newAt (outRef i/2)=i := by
  by_cases he0_32 : i<2048
  · by_cases he0_16 : i<1024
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
            · have h := routePg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
    · by_cases he16_24 : i<1536
      · by_cases he16_20 : i<1280
        · by_cases he16_18 : i<1152
          · by_cases he16_17 : i<1088
            · have h := routePg16 ⟨i-1024,by omega⟩
              rw [show 1024+(i-1024)=i by omega] at h
              exact h
            · have h := routePg17 ⟨i-1088,by omega⟩
              rw [show 1088+(i-1088)=i by omega] at h
              exact h
          · by_cases he18_19 : i<1216
            · have h := routePg18 ⟨i-1152,by omega⟩
              rw [show 1152+(i-1152)=i by omega] at h
              exact h
            · have h := routePg19 ⟨i-1216,by omega⟩
              rw [show 1216+(i-1216)=i by omega] at h
              exact h
        · by_cases he20_22 : i<1408
          · by_cases he20_21 : i<1344
            · have h := routePg20 ⟨i-1280,by omega⟩
              rw [show 1280+(i-1280)=i by omega] at h
              exact h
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
      · by_cases he24_28 : i<1792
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
        · by_cases he28_30 : i<1920
          · by_cases he28_29 : i<1856
            · have h := routePg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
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
  · by_cases he32_48 : i<3072
    · by_cases he32_40 : i<2560
      · by_cases he32_36 : i<2304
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
            · have h := routePg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
        · by_cases he36_38 : i<2432
          · by_cases he36_37 : i<2368
            · have h := routePg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
            · have h := routePg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
          · by_cases he38_39 : i<2496
            · have h := routePg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
            · have h := routePg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
      · by_cases he40_44 : i<2816
        · by_cases he40_42 : i<2688
          · by_cases he40_41 : i<2624
            · have h := routePg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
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
            · have h := routePg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
    · by_cases he48_56 : i<3584
      · by_cases he48_52 : i<3328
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
            · have h := routePg63 ⟨i-4032,by omega⟩
              rw [show 4032+(i-4032)=i by omega] at h
              exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<4073 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<4073 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<4073 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<4073 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<4073 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<4073 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<4073 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<4073 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<4073 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<4073 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<4073 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<4073 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<4073 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<4073 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<4073 → wantedMask (newAt (896+i.val))=get4 s18 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<4073 → wantedMask (newAt (960+i.val))=get4 s18 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<4073 → wantedMask (newAt (1024+i.val))=get4 s18 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<4073 → wantedMask (newAt (1088+i.val))=get4 s18 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 18, newAt (1152+i.val)<4073 → wantedMask (newAt (1152+i.val))=get4 s18 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1170) : newAt i<4073 → wantedMask (newAt i)=get4 s18 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
