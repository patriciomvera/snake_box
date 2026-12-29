import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x18410174024ff83f981451488521147c5e404245e504185e0040c5df3f905b1146c0b914680b8144855701c006f01b454f149851e100c2c80d782b50ea02bb3f8c38c0e3438f03f83880e1838503ec32a018c31f0c7431c029813a04ec13704d80e803940e4038c0af02c00ad02b0043 else 0x3ff8fec204cfeb20081110440853214084f21390263ff083f01dc0762040073203c80e40c90254030ffb3fa4413107066a103c41e19b04101068668108c66f104441b19a441d19ac6250eb83b21d503b14090ffa0e605b71c5836616d4ff90ccc6b70ba02ed0bd4662169c2e618442eb) else (if page < 3 then 0x1cac916261d04140c105b40a901f40446941a5898a19e06801a089a018a862921f462f26345bb2128848416904540a4fff3fb48b922e88bb24ec43f10d88a024988a20eec3b621e83b521e492421e091d0dbc3730db88460db4843243c8420c103070c083090c0c30621bd028407500f else (if page < 4 then 0x36e8db736d4db42c64de33770b172c58dd914e0c2d32c0b8d33e0b8b2c44cb72c3cb0e32b0b0d32a8ca92c30c8d2d24c3d30a4bc52ddcb4f1f487d31f6c7d425609e21f547e325649e325689e428c506a419105e412502d400cff14120a1528d075d1d7076024ac99d4188a181ca072a else 0x3514eb03538e503554e56351cd4f3544e533494e393480d243b54d2338d4d073878e873418e853414e1c3a10ce43818cdd3370ead3384e033acccbe37a0de639f4cbc3794c8c37f8c7e38c4c813924c8338b8dc63710bd0370cdc13700dbf3864b983868e173854b933850dbe36f0b5d))) else (if page < 8 then (if page < 6 then 0x3f10a1727749db275c9da27649d827dc9f427d4f7a39a8f7b3f14e5a3dcce3c3900f6a38fcfcb3f1ce093838f4e3830fbf3dd4d2d3d98ceb3d2cf4a33a4f8a3270c963d1cc993d84f43326cc9a3db0f453d10f5f3db4f623d80bd83c8cba13d44f483d18b1f35e8e643520e523510e54 else (if page < 7 then 0x28cca1b26d49a6264c975258494124dc921245c8d522c885b207c79f1dd47611d0872c1b706ab1a2c63417b45c8158c4ce0ef039e0dd433a0c38274054011303080793c34f113c48faf3f58f133f60eef3bc0ef13bc8fa43f44ee33b90fcf3b18ec93b28ecb3e70fc83aecf903ae0f93 else 0x2224887221888322048632170830209c74d1d247451c3870d1c1c7011bfc6f5194464f192064118f860117f85fb17dc595164c58f162c58115d456b291c4ff22344f40a7c29e0a682970a542900a30a4228e0a28253088b21948331c403e90a9452939c06af36c85112958a4d2900a35)) else (if page < 9 then 0x32b4cab2b48cd22e14b842c6cb122c24b062c0caed2b44af828145ec216499b17a855f158881d261498014d05330e7439c24949230ce4338206890e23fc80623ec8f923e88f813b84e90e2410a03cc0e20194056014c04b4219085420107228d8a262890a07252c94a252090224008fc else (if page < 10 then 0x38f8d891f787f7004034f16b0d6e3b9cda038146dd060ca571250eb13a7cf172a10e253d6ce243d68fce388cf593f30fca37acdee3cf4f3c3f0cdec3cecfc03ef8dd0373cdce3f04fb83ed4cc43304f8d3ce4cc23e2cdc8368cd263478d1c2f2ccfd33f0cfa3394b5a3368cd82d60cae else 0x37c465a241842827504142cb0d8534e886b16745a00d40ec025e908227109ce09889a92784d9d2a2465d2ba4ea02aac06b2a08ab927f908707a0a873568a8608a8ac73db8d593560a0d3dbcfa92a8caa62ae0a993a48a0c08dc2332a9c0282a68c1e366c9d33610d8a1cb4dfa3684d9e)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x20e486d41f907f1c4c75241f475141f063541ec6c91669079181d07841d09df254095123b089022448381c506cb18242b10ac8f0a1f348f741c40300354a113f64df039c46ac20dc88f3c78f2421907cc2a3cab43a3c9c029d0c123a44bb909289bf2714d8f2cd4836003893c3b44ced else (if page < 13 then 0x1f14f083328cc9390cd4b3934eab3a9cea83aa4f85333caea2dc4d353088e463458e4c2b94e13135c33c23780090d1c3430d005470c60316035811c046811b00c808902280db035c0d800d403628009ff28049652658963289ca37292496c13984e50e983a70d6ca25422090d420c826 else 0x307cb743840fa83bf0cf0344cd113284ca23294cf33750c5631687c436b402b2ecc12f1ac0c0c0278df537d05d836085da1764c593910e453afce2a3748eff3becc9f2fb8ca42cd8ca31344b2b35d0d713b04ec23ba0d722eb4efd3bacee93e7c7b63e54d301528cef383c7c31f1c7ca)) else (if page < 15 then 0x2a50535336caa22b00c9e2b14a9f1eec001087409701f04711b1439f11d447e24b476611b81e5080c1e604901e9088021e088c784079c3790dec378064418201ec08201e87f802601870c3c7851e2078b12648b4127c498125412a01f449629643123bf8cec3eb4ed93e38d693044ca6 else (if page < 16 then 0x1d8c1ed31d4c8f15c41c21ee8d5d1334d953a289ed0ff81c922781f912e0ef925f46703f78a1312f468410ccab52828ab611d0a3b2424a3e28bc46305507b10acc04d078847f0b480e102003d6360c59607d817a29a8a772e04ca729bca702aa4a442acca652b74e8b0ae462d1ec8723 else 0x28786ea2780d5f3580a4a356c254111c2552778c2330ece4e32382d9123c2d805f0d9631b0e4f125c60e31b8ce30b1416d12cc2061104d3f19901b206fc2fd301cc74322cd5335a81600dd8d492ed02b40d746892fe019530248b00b1cb3a3a9493d2d08c3028587bc3ecc1fa15bc567))) else (if page < 20 then (if page < 18 then 0x8701c0117843b119071814f8d431268485083422b1860bc112101bc2d3476431ac8f5118044e23a848906b06e8075490a2fa8e55253c42229307cb10ac79a17145c429045841d64e830ba82151bb88d22870591287cc02199897730288c72ed82563988c873518c7205701a13c30328 else (if page < 19 then 0x3584e823a044163ef4e730b902182050a532f883f22340e3430d8a551bdcb2a11341d306b81c43504276071c19f26ccd5710e849c09e0c061274c0134f82ff0b4c4910670c6a06a0d91075026f06a42390fe045a11b047b11d8dd73ed0ea435341aa09e427305ac39105a4458371c647 else 0x24b0b9033fccf934acf813430f8233d4b6e2e80f533d5cf4f3450d153b78f883b34ece3e44f583e10ee03b7cf8622cca51398096925a8c5410c453b38dc5aa350042d09b45b8098cef407b85a937dc4cb25707891e289a31e5c79c10b027208688f623cc1fe1290e7406d840e35cc228)) else (if page < 21 then 0x2920fa7332022129e86873be068f3650a7d36343ed08284b6120caa03058be726e0abb270416826f0aaf2ac09762ac899426f867e3a34d681f20ed81e90d8c3648d8b37c88a70bf09c30fbcabf3a88a8e3b3c5c241ac6df140c3800e1037d24888f13b5cef73884e2035b0d0b33ecd0e else (if page < 22 then 0x19604d024d8f8c3160eb436888683ef0e72114c4e406242af2a946e605b84481110c4819f46f31f947ce1218c7806dcd8e1f5c45931c027719d01a3135842620807e12ab4a831b846e211e02f706006eb2ff0be609c07903530d3c12304882a706e40d28211134ca7c36b090706d4ea3 else 0x422c7b5095c7b70c9817019b846726dca9819701c63a209c9126cc8a22582e23e0c90b)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0xdcce92356449605f0ddf15a4ccf3ac45ca0dc10e6439838335c0a903a389734398b7e0be02260004f4e1a84e1f2948a92062415e24282f5106ca940dc84300c74a8c34904ac3864993111846f0bb47760b641e006d42f735a4ddb394c2f42a3c02d0cb0a8d2a38eb60b904ad2a44a93 else 0x3ee82dd1ff099b2bc4bf23d9ca21125c1843698dc736510e6439899a200c8163a286bc375d0e61b7d0e60bcce7d33ad0e62a2ccea4398a3a3c786a543990e612cc1b312e49523a9ccc6124c4910a14bb33c24c2c10607d723c04d50b707b425144483aa418312fc4c022e8e521254db6) else (if page < 3 then 0x43990e643981a729507d82dc0ae44060173089498f4398d1e391cdad4398a204398e5d2810e7f4398aee43990e643990e64398002360cb6e4398c7f43990e6439822407910e6439815f12610e609dcd8d12d50e643990e6236d0e643990e608804c60cb41df1250c5043987e7360818b else (if page < 4 then 0x43990e643990e643990e643990e643990e643990e643990e643990e643984dd439823f43990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643982d72a0d0e643990e643990e643990e643982d811090e643990e643990e6439837143990e6 else 0x43990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e6))) else (if page < 8 then (if page < 6 then 0x43982ef43990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e6 else (if page < 7 then 0x43990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e6 else 0x43990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e6)) else (if page < 9 then 0x43990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e6 else (if page < 10 then 0x43990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e6 else 0x43990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e6)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x43990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e607790e643990e643990e643990e643990e643990e643990e643990e6 else (if page < 13 then 0x43990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e6 else 0x43990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e6)) else (if page < 15 then 0x43990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e6 else (if page < 16 then 0x43990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e6 else 0x43990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e6))) else (if page < 20 then (if page < 18 then 0x43990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e6 else (if page < 19 then 0x43990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e6 else 0x43990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e6)) else (if page < 21 then 0x43990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e6 else (if page < 22 then 0x43990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e643990e6 else 0x43990e61a8024007d416843990e643990e643990e643990e643990e643990e643990e643990e643990e643990e6)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then (0x2080c405e02d9784b65e12997847e5e111c405a025006fa0310168097680b4056025c405a02b012fe03b01780af580ec05600bd603b01780afb01780ac017ac05e02d015de02d015802fb01780b405729088c101c80c4053a4062029012e20290128027901880a404b4809c04a009c4052027012fe037017809f380bc04e007dc05e027003de029013801f701780a404f4a0650168096940ca029012e1020808403f0404201f008c1010807c0330807c0320118202100f8076100f80740231f088df010807c037f80ec03e01bb603b00f806fb00f806c0176c07601d00ddb00f8074037d807c03a01bf807403600bae03700f805f700f805c00f5c06e01900bd700f806402fb807c0320178402200d004e202d0088036680b402200d9a01d0088036d00e804401b3403a00d005cd00880340176804401a00be804401a00bc4052011004c9014804401324032011004d2019008802648044012007,0xad20aa40a8e0a780a620a4c0a1f09f209c40997096a093c090e08e108b3088608590843081507e707ba078d07600733070606d806ab067e0651062205f305c505970569053c050e04e104cb049d04700442041503e703b9038c03600332030502d702a9027c024f022201f401c60199016b013d011000e400b70089005b002e0000) else (0x29e11fa78446f813c096047a68446e8134096045d604f025802ed813c09600bd605b027812f5816c09a04bd604f026812ed813c09a04ba484be9211fc205902881273813c08e007ae04f023801f3815c0920479e049023801f3813c092047ae04f024811e82137a084be82129a0847e82111fe03f017807ff80fc06e01ffe03f01b80bff01b80bc03ffc07e03b00fff01f80ec05ff80ec05e01ffc07603700ffe03b01b80bff810407e01ffe04101f80be080fc05e01f8203f01b807e080fc06e02f8203f01d807e080fc07602ffa04101e80b6080f405a01dfa03d01d8077e810407a03b8203d01d80767612f9d847fd80ec06601bf204101c80a7c81040720378203901b8066080e406e0299b847fb80dc066017ee03901b80ce080c4052011820310168047880c405e011e204101880bf880c405e029c405e029008f101880bc05b880bc05a011,0xa420a2c0a1609e809d209a409760948091a08ec08be0890087a08640836080807da07ac077e07500722070c06f606e006ca06b406860658062a05fd05cf05a105740547051a04ec04be049004620434040603d803aa037c034e032002f202dc02c60298026a023c020e01e001ca019c016e0140011200e400b60088005b002d0000)) else (if page < 3 then (0xfe07903b80dff81e40ee057fe07903b819eea13dba84cee214fb884bee212db884a6e00f003881b80d806802800c2e00f004001c40dc06c02800c2040e206d034ff037813c05ffc0de067017ff03781ac05f0207d03881b7e81b409a02de206d02680b7e81b40d604de206d03580b6040f2071034f10348124053e40e2069024f1034819c093610a7d8428361097d8423f61088c081840b20518103081740a30206102f8146040fe06102fff02f816c03f840be04f00fe102f815c09ffc0c205f02de102f816c09ff40c205d00ee102e813403bf40c205d026dd02d813403bf40ba05b026fd03081740b7840ba05b026c081e40c2059f20590248067c81840b2019c20590248067c81840b2049b20570248067c81640ae049f206102c815f081640ae049c205102480470814409a011a204d02480470814409e011a204f02480468813c09a011c205102781369e12fa784b69e129,0xaa40a760a480a1a0a0409ee09d809c209ac0996093208ce089f08710843081507e607b8078a075c072e06ff06d106a30675065f06490633061d060705d805a9057a054b051d04ef04c1049304650437040903db03ad037f0351032302f402c60298026a023c020e01e001b201840156012800fa00cc009e00700042002c00160000) else (if page < 4 then (0xb905882a414bd20a90538296e41520a7052d882a414e0a5e7057829c10fce0b7057829f9c16e0a9053db82a414e087af054829c10f6e0af054829f941520a5012cf826c12e08fa104f826c12f7609f04d822eec13e09d04dcf827413608bd705b825c10fae0b704f825f5c13e097043db827c12e087d705b826412f6e09904b821f5c13e09904bdb827c1320979f04c825c10fe20d105882474412208d044e782bc13e08fcf057824411f9a0ad0488236b412208d045d48264122089810388184083020790308106040f2071020c081f40c20418103e81e40c30207d03c81c6040fe061020c081fc0f20418103f81e40c30207f03c81c6040fe07d030c081fc0fa0718103f81f40f37f0bedfc2c37f0a7dfc2837f097dfc23f7f088df42830207d03d81d6040fe07d03dff03d816c077f40f605b01dff03e81ec077fc0fa07b02dff03e81ec0d7790b0c081fc0f2077fe07702b80dff81dc0ce037,0xad80aa90a7a0a4b0a1c09ed09be098f09600931090208d308a408750846081707e807b9078a075b072c06fd06ce069f06700641061205e305b405850556052704f804c9049a046b043c040d03de03af03800351032202f302c40295027f02690253023d0227021101fb01e501b601870159012b00fd00cf00a1008b005c002e0000) else (0xbf05d82bc13ffe0bf05d82defc1760b704fdf82ec16e0afff06082fc13ffe0c105f82bf0417e0af04fe082fc16e09fc105f82ec13f820bf05d82bff41820bd04efe830417a0adc105e82b413bfa0bd05d8277f41820bd05de082f417609dc105e82ec15bf60bb059826fec1760b3055fd82fc1760b3bf05d82cc137f60bd05d82cef41760b304dde82ec1660abbf05e82ec167f20c105c8267e41820b9054e082e4152099b905b82a4133f20c105c82df041720b704ce082e416e0a9ff07b82fc16fee0b7059825fdc16e0b3053df82dc1660a7f705c82dc167720b7059825ee416e0b3053f88304162091f106082c4153820b10548247c41820b1056e082c415a091f106082c415f820b10578247041620af056f682f415a0a5ed05882b414b620ad0528236f41620ad052f682b41560a5bd05682ac14b620ad0558296fc1760af055f582ec15608beb05d82bc157d60bb05682afac15e0ad055d782b415608bbb05782b4157d20b90548297a41620a9052d882a414a089,0xbc00b910b620b330b040ad50aa60a770a480a1909ea09bb098c095d092e08ff08d008a108720843081407e507b607870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 8 then (if page < 6 then (0x1fe0f907b839ff41f20f503ac001e20ee07603a01a00708003c41dc0ec07402c00e1e20ee07603a01a00b00384001e20ee07603401600708003c41dc0e806802c00e10007883b01d00d005801c2020f106881c7c41d20d1038f883b41a2071f107683a41a3e20ef06882c7c41de0e9068f883bc1da0e9f1077833c15ffe0f1077833fc41da0cd056fe83c41da0adfd07883b419be20ed07582b7f41e20ed075c041f20f1074f883a41920a9f907883a4153f20f10748327c41d20e7054fc83c41d20e7e106e83641a3fa0e106e8277f41c20dd066fc83841b2099f90708364193f20d906b8327841b20d704cfc83841b20d7f10708344123e20d10648247c41c20d1064f8834419a091f1070834419be20d10668327c41a20cf048f0834419e091f1070834419fe20d10678327841a20cf064f8834419e0cdf1077834419fe20ed0688337841ba0d1066f6833418a08ded066832c18bd60cf065822fac19e0cd065f883a41a20c9e106c8344193ae0cf063821f0417a0b9050e082f41720b1ff05f82bc13ffe0bf05b82befc16e0af04fff82fc1760af,0xcb10c820c530bfc0ba50b4f0af80aa10a4a0a1a09eb09bc098d095e092f090008d108a208730844081507e607b707870758072906fa06cb069c066d063e060f05e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 7 then (0x7c81e7dc0efde06fed036f481a7940cbc2061df02fee8177640b3ae057d1028e7813f2c0978e047bf01fde80f6ec07772039b701bda80d6c40635e02fad016d580aea40534e027a1010ce80766c037320199700bc880463c01f1a00d8b005c480261c00f0107883841830107c83c41830107e83c41830107e83c41c30107e83e41e30107f83c41830107f83f41e3fa0f506e82f7f41ea0ed05efe83ec1da0bdfd07d83d417bfa0fb07a8377f41f60f5076ff83ec1d60bbff07e83ec177fe0fd07d83afe41ea0d905cfc83d41d20b9f907b83a4173f20f707a82e7e41ee0f506cfc83dc1ea0e9ff07b839c16ffe0f7073835fe41ee0d705bff83e41ee0d7,0x7eb07d607c107ac07970782076d07580743072e0719070406ef06da06c506b0069b06860671065c06470632061d060805f305de05c905b4059f058a05750560054b05360521050c04f704e204cd049d046d043d040d03dd03ad037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0x1fc0ce03f013be019c0780276701cc09dc00ce030013b380aa04efe06601f80999c0cc0270133f819007e02467032009c048fe05d01f8075c00ba03000eb3817404e01d7f02d80fc036fc05b01f006dc00b603000dad80aa036ce05b013806d740b601d00dbf815c07e0177c02b80f002ee0057018005d9c0ae02700bb3015c04c0177f02b00fc02cf805601e0059c00ac03000b33015804c0167f02a00fc028f805401e0051c00a803000a33815004e0145d02a0074028ae05400b8051580a801600a3f814607efe03f008f3814604ece027008ff012007c0087c02400f0010e004801800212005500867024009c010ba04800e80215c0900170043f810a07efc04281f3e010a078e004281833810a04ecc04281332010a048b604280da7810a01e900428043d41660a503a80cc04bb30596cc065a505269404901040ff81fff40fbf607b,0xa2509f609c709a509760954092508f608c708980869083a080b07dc07ad077e075c072d06fe06cf06a006710642061305e405b505860557052804f904ca049b046c043d040e03ec03ca03a803860357032802f902d702a80279024a0228020601e401c201a0017e015c013a011800f600ad00970081006b0055003f002a00150000))) else (if page < 9 then (0x17209904bd0826412f6a0859d04cd5823c1173608f045e3829c10f8e097043e3823c10f4e08f043cb823c10f1e089043d282162c10fec0e7ec0d602bde06b025fb03781af681ac0579c08e027ee067013ef033811fb81bc0cfbc0d2067ea065012ed0328097d816c0377c0b601bf605d02ddf02e816fb815c02f7c0ae017be057023df02c815fa8156a8116e8156c8156d8156b81573011ca023f403a01b9602b005ec01e00bf006802e700b801e7007801ee00f003c7004801f8b1c0f811bbf581a76bf15aff81f807e03e7f03e00fc078fc07c01f00f1fc07e039ff03800fc060fc07001f00c1f00e003c0183f80fc055f803c0157800c0055,0x7cd07ab07890774075f073d071b06f906d706b506930671064f063a0625061105f005cf05ae058d056c054b052a050904e804c704a60485046404430422040103e003bf039e038a03760362034e033a03260313030002e002bf02a00282026202420223020201ea01d201ba01a201730144011500f300c400950066004400220000) else (if page < 10 then (0x6941ca0adf1077839015e0a2fc07c02040e2041d28304083c80d40660320088014006b5057f00e0062e008003881b80ca05002680c00530007b83841ae0d00504001fa0f40760370179d40e6072028a000f907a03c41b00b8054e9406b1e02f008003e01a00b003a8811408604258010006102d81600a0020d982ec16fa505af403601a00c90630312bc1440910478213ec1d60abfb075832fbc1d60abef075832fec1de0ebed07582afb41d60cbfb07683afbc1da0ebe7063829fdc1ce0a7f7073831fbc1ce0c7f7077839fa41ce0a7e9073831fdc1d20e7ef074839fd41ca0a5ed0728297a41ca0a5eb073f583979c1cbee0d704beb831c12fee0df06bef835c18fb20d704bfb83641af6a0b3052d2828f7417a09ddd0508276f414209da104e82377413a09bbd04e826e8413a09bd905c8266e4132089d90508266e4142099a104c822764132097,0xa470a2409e809ac0989093409020891084707fd07ce07770761070a06db06840661064b060205c605a405820560053e051c04fa04d804b6049404720450042e040c03ea03c803a6038403620340031e02fc02e702d202bd029b027902570235021301f101cf01ba0198017601540132011000ee00cc00aa00880066004400220000) else (0x2e886941580a8d282b81580a80176941580a802ae230d9810407e01fff07883b01d00c105781c3f817403f017807fe41c20b8050026412c088d283901820b1057828b4a0cf06082bc14409fd2839419804cc440a801469405a029b4c01c00c4001f20f60740360171d08e2e0e5035019b771ac6000fd07883b81c80d005802881080708003c41dc0e8073030415a0a203855402780bc01ffc0fa07803b01d60ce06502b815406ef507881d40e3e20ed07303341459e0af051023c1095fc15c02ef7064031c10d88c3660b58003841a00c105f02d013e084a701c40dc05e027812403e007a204f824411e084d283c41d20c90560288109a507881c7a01c0e5c06b02780c005e02d013003b3c14409f0478213fc1be09faf051027c11e084a7033019006e02f016c0a004f0077e83841ba0d905a0213841be0cfe106f827f7c19e09ffc07a8390168074ff06f833ffc1c20dfb404e0260109820b4050827c109c20c105a0284109820b40508244109f80f807a8390169f00f507202d00e955005e011007d5400f804401fc20b4050827c109550014006e105a0284122084ee068033c1940c60477883a81d20c90514001e20ee07603041720a90387883b41cc0ad0517f83bc1c80af0515e010007903b01a00c204901c69415a0a9ff07883bc1c80a2f1077839019e0a2,0xf460f140ed70ea70e680e120dd60d800d360cec0cbc0c970c740c4f0c050bc60bae0b300abf0a8d0a1009e109a509690944091508f0088c082807ec07950772075a06f606ba0698065c05eb05a20580055e053c050004de04bc048d0451041503d9039d0361032f02fd02c1029c0260021701db0177013b00ff009b0078003c0000))))) else (if page < 17 then (if page < 14 then (if page < 12 then (0x1a70ce60c802465f06601334e197f4d19cf2f188416c036c460ba01d65e311e5e31082e80759c8c437e41680ae01a00bb1117ef1117e4168034bf45d105400a2fd174efd174415802cbf05d1b4c57fd201c3811bb41c0060dde0e00306b106b01580a9ac0d360ce02769d067013b2f832009188c16c036c400b401a5f805600b2b51554120010afc0900086c83480c0d90690081b10d36054afc555aa8086042001aaa022810800ad906940e9b20d283d2bf86941580a8ba05b02d01676c0b405980cabf83200915fc19c04ee40640317901980c5d283401940ac0540288118084026600102d014209f0488212000f507203841bc0d005a02801090107a83c41c80e105a4001e20ee06803241600a204201c3b81c80be05b82c015e0a20470213b816e0b005782a811d0107f83d41e20e405a76037019a0ca0620232aa00bc03e00fff07a83c41c80d005a02c015a0a204201c3fc1fa0f107203401600a204201c2000ff07703901bc0be05b828be41e20b705802a414c088d983201740b60245a02b0088014006ce03f81840bff80fb07503741757c0bc05d82c815409a,0xced0cbb0c960c7e0c660c340c0f0bf70bc50bad0b6e0b560b240af20ada0aa80a900a780a620a300a0b09d909a70982095d0938091308ee08bc089708740851082c081407e207b0078d076a0738070906da06b50690066e064c05db05c6058a051904cf045e03ee03a5035b031202e0025601e60182012c00ef00b4008500490000) else (if page < 13 then (0x2000be05e02c01400408083f81f80f80700303e01720b605a02a0131800b905b02d0150098fe077839419c0aec105f82d016609fff05f82d01660affe07c03dc1cc0b6f807b83981ac0b6fe07b83981ac0b6fe07c03dc1ac0b6fe07c03dc1cc0d6f806c8358190098e606b033818e086ea067033019608afe070037c19c09ece057027812008ffe07803bc19c0aefc070037419809cc105f82d01660afe605b02b814e086cb05d02b0157c80d406603201680ac0540117203501980c805401a00880380189981c80b405602a5401a0088038018005001aea05401a00700313302a00d00380188b815006801c00c5fc1cc07603701a00ce04601353c1ac07602f01600ae04600b47c1ac07602f01600ae04600b4e02280b804a01e00a804001d00d003801800ba082700b803c010007403400c8882700b803c010007403400c8f82700b803c010007403400c98043016008c0380130080032016007002000f1104c016007002000c80580111f04c016007002000c80580112f045012805401a007003001711045012805401a00700300171f045012805401a007003001711043011804c016007002000f1f043011804c016007002000fda8e82072ed073f03974303974238183a81c806a03274038b83a80d5d08e060e607201980c9da41fc0f803f01e3b483f81f807e03e76b07f01fb8b1bb41c8064ba45a9051008ae8169c144022b5057f04e0072d30270039698130018ed20fc07c01f00f1cf8e2fbb8d8a0d602b6ec362e730660320098048,0x116e112410da10911048100c0fd00f940f580f1c0ee00ea40e680e2c0df00db40d780d3c0d000cc40c880c4c0c1d0bbb0b4c0b0f0aba0a7d0a400a03099f093b08d7084007dc07780714067d061905b5055104ed0489042503c1039c0377035f031302e102950256021701f201c0018e015c012a010500e000a100890057003f0000) else (0xee06f033c1940c60476502a813408e046022fe81dc0ec07583281550007f83e81ec0ee06f4001fe0fa077037817df40be05e02ec15409afc06002f41740b404e7e02f41740b40560272f81700b7059029812dec0b805b82c814c096f605f02e016e0b204b7d02f81780bb059026bd817c0b805b82c814de00b105702b0150090f006883381980c804840017c0b80580280081d00b805802a414c0a48b015806c01800b801bb01780b005682a81195809c048023411400c9901c807403601a00cfb81600af055029811d50098048022410c008f807483981c80c80547803a41cc0e406402a2e815c0ac0558228055c80b405602a014a0a2ea05d02b015608a0157502b81580ab04500ab801a20ce0660320121e00ef075039819c0aefe07783a81cc0ce0574001f20f40740360171f80ed07503901980acee05f02c015e0aa0534001fe0fa07b03b817d0007f83d81dc0de05f6f02f814009f04d025b7817c09f04d025811dec0be05c02dc14c096e805c02c01520a60447b02f816e0b2053025a640b201b00d0066022d805c02801320960444001c20de06e03601410007083781b00d00504001f20f607a03601710007c83d81e80e805c4001fa0fa07603701790007083781b80d00506e02f014009d04d0232000ff07d03d81bc0be8003f41f40f407602f2000fd07d03d01b80bc8003f41f40f40760372000be05c02c013a0408003e41ec0f407403630017e0ba05b02b813dcc0b6054029c10c026fa05f02ec1640aa04d7d02f81780bb05902aa000bc05c02c01400408002f81780b80500102000be05e02e0160040,0x1258120f11c6117d113310e910a01057100e0fc50f7c0f330eea0ea10e580e0f0dc50d7c0d320ce90ca00c560c0d0bc40b7b0b320ae90aa00a570a0e09c5097c093308e908a00857080d07c3077a073106e8069f0656060c05c30579052f04e5049b0451040703be0374032a02e00296024c020201b90170012700de0094004a0000))) else (if page < 15 then (0x6941c20be051027c122084f505b02d01660a503a8097c41920b805802a414c099e105f02d013e09a04b0213c41c80b405882bc14a084d806483041520a004c825be41c20de0680304168084f107202d01620a50488212000be05e02a414a0a00207883901820b405882941094e02f014009e04a023003a5006801c00c00520260044400a00300088038018008a0030010003e01c00c00417403e01e00ea07203200d27807c02000f406802c00e50018008001f00f0060020a0030010003e01e00e00417c04001f40f40740360172f808003e81e80d805c01e50018003e01e00e00600209700f806002f015009801d2e03700f806002f015003a5c06e01800bc0540260074b00d803c01800b405400c9701b807c030017809801d4e03701780a004f023003a9c06e028013c0940460075380dc05e028013c09400ebf01fc0f4076037017807d2e03700f805e02a013003a7407a01f00f007602a00d4e80f403e01e00ec06401a9d01e807c03b01900a80351e02f00f804001f00d003a3c03e010007c0340160074400a00200088038018008880140060020008803801110018008002200e00600229006802c01400920460225200b005002481180880088f017807c02000f805801d1e02f00f804001f00d005afc08003f81d80dc05e01f5f810007f03d01b80bc03ebf02000fe07a03b017807d6004001840bc05c0280082c008003081780b805802858010006102f01700b0020b002000c205e02c01400416003081780b805802800829806c02e014009a04a0064400a00300100044018008b002000c205c02c0140041dc0be05802bc14c0860424d80ec03e01c00dc04c016ff07b03c41dc0e105f7b835c17c0a004f826bfc1f40f607883b81c3fe0fd077038417c0bbff07c83d01d00e106bff83841b80d00608283c41ce0af05502a411dec0de06c035c18c096,0x154714f0149a144413ee1398134212ec1296123f11e91192113b10e4108d10360fdf0f880f310eda0e830e2c0dd50d7e0d270cd00c790c220bcb0b740b1d0ac60a6f0a1809c1096a091308bc0865080e07b70760070906b2065b060405ad055604ff04a8045103fa03a3034c02f5029f024801ff01b6016d012400db009200490000) else (if page < 16 then (0x2f808003e81b00be05b01e5540d285380dc06402f01500a004f01600a001da508003841bc0c905002474a10007f838419a0c1048e220d280b005155025c06e01b80c005e02d00f803bfc1fa0c105d82a414a0a00206941fe0fd06082d81660a90505d00d282781200218003fc1f20e406782f8145a508003fc1c80cf06082cfc01800ae04781c6c008003e81840b6050010007ed3030012008003700f806002f014809404000ed6206102f815009fd08e0655409703900dc06401f00c005e0290075d00d2823c082021d283fc1fa0f907703901bc0bee80717035019bf813c04101f80bf641a507e83e7a083d40f807803ada60480104043c5c1fc07203881bc05fac40be054027807e000f907083781a00b405002134a0738003f41c20de06802d0140084b4c14006002000f203e01d80c0041a507e02b015007cb4c055e820fc03e74107c01e34a14007e030016c08001f00c005a020aa80ae04801b80bc03e01800bc05a02500f806402200e8003f41f20f107202fc1720b4059829414408402060026010005801f00e005202000c80580233c05e028012407c037010007c02200c003d3819c07203701780a804f026812404400e8003f81b80c205e02d814009a03e01d8082aa058415c06e02800f806002f0100047701780a004f01f00c005e00e006802ed3155022005001800a403a0110070023b81a00cf05f028813e08e042013803de20ee07482f81760b005782a414a0a2ee074030416e0b005782a411e08401455409701b807c03b01800bc05200eb4c5540880140092030010004401dc80d005a02c014a0a00488238109a5078839017c0b4057828811c084f7077033c1900be055827c11c08b8003fc1fa0f607703781b00c604b6941bc0be051028013e08e04277034019e0a2050027c11c084f1077038419e0b4051027c109fe0f107203841760af05101fa000e106f03401920b40500213fc16e0b4051027c12208e0426f035814009f04d026011c086d986941fa0fa07603701780b4aa811e02f00f803e01d00d0047a11c0c1680a504201a80cc02d80036417c0b805a02c0108040bc02000f20760340160082037,0x1882182b1791173a16e316b1163e15db1577153814e1148a144e13ea135013111277123811d411a21166113610f710c51079103a0fd60fc00f5c0ee90eac0e940e6f0e4a0dcc0d180c730be90b5f0ad40a4a09ca094e08ce085107d4075706e4067106010590052004af044b03e80385032202be025b01f80194012e00c800640000) else (0xd284001fa0f9070830417a0a903e01e3660fc03e00e806dd041ea08103f81d40e3a5080030417c0b305802b4141a507c83841820be05802b4141e00c105f02c015a0a004081ff4a10006082f81660b00548282b502b812001f007e941fc0ce02f807eb5033812001f007f801c2000ff07d03bc1c80de06e036419a0c806082f816e0ac051024011fa508003fc1f20e406082f81780bb05b02a813e08fd284001fe0fc07c83901be0c105f02ec16c0afd284001c80c105f02f0123bb8d8a1a504001f40c205002780c0040011b4c16004001f40c205902b814009e020ddc6c50d282000f2061028013c060020008e220d284400a0030010004401d0007f83f41dc0e406f02f8145a506f02f813e091d284001fe0e405f02ec16e0afb001f40c205e02c0140041d00dda1a5097039009e03e01800bc05ba507f830413e091ff06f03601ae0c605b8267771b1434a06102780f806002000f8046d304400a0030014808002200eb4c0610208087a01c5caa812e02780f806002f016803b771b140c205f00fe942000e106f03441920c105e82dc15209fc441a502080c405fbb8d8a5a608f013c07c02000f803b771b14b4c11e02f00f804001f0076220d281040620118003fc1c80de068033c14408ed283901c20cf0580280123a50720304162091d2833c1820be04fe941ea0e407083781a00c105055408f81b807c02f01480940400110076941ea0e4070830417c0bc05b82b414009f04d00674a0e106082bc13ffa0eb05d82c015a08cddc6c52aa04780bc03e010007c032011ddc6c52aa04780bc04f01f008003e019e8071703f81bc05ffc0ee06002d81600af053027811dbb8d8a55408f017807c02000f807401ddc0e406082dc1600af052823ba01c5c0fe06f027f4038b955015e0a905382100bc04901f00dc04001f008c001fc0f907203601920b805b02a4111fc0f706382db771b140fe06102ff403901b00c90630222000fd070837817c0ba05c828013e099047e941fe0fd07a83041780bb05c82a813e0758002f81700ad0528280081b30d283e01ea0e4d284b81c80ba03700f806002f014803ae88694058028d28154058028,0x1890181217d51789172516c1165e15fa15bb157e153f152a145113ac131412bd123011b0112310bd1059101c0fb80f610ee10ea40e4e0dce0d680d360cb60c770bec0bad0b3a0ac70a880a2409cd0990095308ef086f07ca078d074406c4064406050595051504b2047303bf0341031202d3028a01ff0174011d00e0006200300000)))) else (if page < 20 then (if page < 18 then (0x1ac034a0ce06603201740b604001fc0ea06e032017807c00eddc5a60d284780fe03e010007c01d69822009002800c005e02d0106b103f817c0a801fba01a5088027812005001800b4041a50bf02000fe07503701900bc03e01d80df4a0ee072033c19a0b005782a012202e0135f82d01660af04fe942c00fe068833c10007e03a81900c205e02800835885c410007f03701840a003e01074038b85c025c0f004001b80a003001780b401dd00e2e6c52aa05380dc06d02f014009e00ee2e17007f03c01a209104001f80dc05001800b6b01560a104802375885f82c008003f81b80c205001f008358858410007f037015007c02000f803aa014e0a10480226f808003f81f40d806102d80f34a0cf05f027c123ac40fe06102f8152d3050018008003f80dc06002d01065e0d285001800ba04001fc0600280106b102d01580a96982c008003081780a004d024808358869410007f03701840a805002680f804001f0076940aa03a01b6b104001fc0dc06102a014009e03e010003b771b140b4056d283901a00c1048823b4a0e4067830417c0afd283801580a80305f810007f03e81b80b603e00ff803941c20be04081ff4a10007e83e41ca0e105f01034a0e503f80fc03f7009704b02500fe07803b81c80e105f027c10207e01fca02000fe07a83c01c80e105f02dc13e07e014ecc2e00fe07803901c20be04f82040fc029d983f81e00ec072038417c0bc05c82dc13e08103f4b82580fe07803b81c80e105f027c10207e01f80a36412e08003f81e00e105f02a413e07e01f80ef641a505d02ced306cc34a12c08003f41c80e106e030417c0bd05b827c06002d0150047a01c5c34a14e09701b80a004f01f00c005e00ecbc1a507203841820be054827c074036d600f006702400a3d0434a0ec07083041780b904601f00f1a507603841820bc05c82a011807c03c00a3a086941c20c105e82a40f8078d2838417c09f04762207802b806202fc441a5032f703901bc0d0067829411d0007c838419c0a004e82400e2051d283f41f20ec07083041780b90466702b803e00fd283f41c80e106082f8161a5077039017c0af048e941c20be057827f4a0e406802c015e0a0048eee36296980dc05e01f00bc052025010007c02200ee806c50d283900dc05e01f00c005e02d010007c01da507e83841bc0d0060e9416c0ae017007c038017,0x1ae11a2019ad194719081895180a177f1743169e162b15911504146a142e13ae132e12f2128e12511212119f111f10ed107a0fd30fa30f160ee40e9a0e500e130daf0d660d020cc50c130b7b0af00a4b09a6090e08de07f6075c06dc069d061d0592052c04ef04b0048b043503c40353032402cd0283024601ef014800a100570000) else (if page < 19 then (0x34a10007c830417c0b305802834a0fd06082f41720b3d283e41820bd05c82cf1186cc07e02f00fe220d28396000ff07c83b81bc0be05a02ce50068024810406e0300148098023d00e2e6c52aa05c029c0f003701a80bc05002780c001dbb8d8a554035813c096047e820ff07e03c01c80e106082f415c09f040e941fe0b304f824411dbb834a0ce037014007c030017808003ffe0f00670304120051d284001fe0f507203841820be05d82dc15ba508003841bc0be05e82d814009f04e823fa083fc1f80f007403901c20be05c02dc1520a6040e230d980e806d0007803a01c80e106f03601a20ce0630280120088c441a5088027812005001800a0041b30d2844012005001d00d806002000769429c11e03701780a805002780f804001f0075d109703c01c80a801b80c005e01f0076cc34a10007f83e41c80c1056827f4a0ff072030415c090007eb132f869429c0ce06603200dc05400f803b4a0e4070033817406e030014006002f014808003e00ef0072033815c06fd283fc19e0c104feb1030817c0a801fd625d00d285801ea09e04001d40c20500106942000ff07202f815c09e007c001fe0e406782f814408ed625d00d2858013c08003e81840a0020d283fc1820be04f823bfc1e00e4070830417c0a804fe2207800c4023888aa81a5088014006002f01000475896982c008003c81840bc05402800834a11e05b013c07c02c014008003e00ed283fc17609f048eb12aa04780bc05401f00dc04001f0074001fe0f907703901bc0be05d828b4a11005b02400a0036018008001d5f812004f007eb12aa04780bc05401f00ec04001f00769419c09e048013c02200fd625a60b002000c2054028013409202000fe942800c005d02d810007501f00c0058020bf05a60d2850018008001f00dc060020bf01a50a003001740b604000f8060020ba01a50a082d813c09002800f8060020c705b02a014fb30d283f01ea0e4f807b831c16da508003fc1dc0e4059827eaa047816c05e01f00ec04001f00769419c0ae04f003f4a17e067030417e09f04001fc0dc06402f003ed404400a004d01800a40400110076b12d303f41c20dd02a007c0378883661a507202b80dc05001f00c0052020008803b2f1884b4c14006002fc15e08001800a4041c80de068033c15e0a5d283801820bf03e01e00c002e,0x1a861a2219d8198e194f192a18c6185517a1174816bb167115f115a8151d149213eb13b9131412a11223118b110b109a10430fb60f040ec80e8b0e4c0dbf0d5b0d040c840c3a0bd70ba50b320ab20a3409f7097709060895086307e3078c06ff067405f4057404f404c5048804590402038f035202ba024701e1013a00ad00640000) else (0xd602deb02ec13608bd605d827c137ac09f04e826f841ba0d604efe83841ba0d6dd06b026fec1ba0d6fa06f03701ac0ca04d6b82e813809b0456b033c19608beb06b0334197be0d6065f5035c19c0cc065f003741ae0cc04e7e03741ae0cc04e7d83ac1ac0bbff07e83ec1adf80fb075035c175fc0fb075035c175fc0fc07d83a81aff60d6065fd837c1adfe0fb06b02eff41f60d605dfe83ec1d60d6b002000c205e02a8143c01820a80407f83c01dc0e106f030417c0b30587803901820ad04801bc0c97441e00e407083040de064f007002781217e43661a5072038418203f00fda609403e41e80f0070830417c0bb05b02b413e03801800a404db307a83c01c80e106082f81780add904b82500fe07803901c20c105f02b413e07e03700fc060029b4c0f507803901c20c105f02ec16e0ad04fe230d981fc07e01fd2833813c090027803ee20f007202b813c090037014007c029d282b813c090017803f4a0ff072038419e0c105f69425c06e01f00ec06e03001780a001da509703f81c80ba05702400fc06e01f00c0053f00f007783a41c80a8b4c0900308087f81e009003f01878b9b14cbc1b30d285f81f80f804001fc0dc05e01f7410d986942fc0fc07c02000fe06e02f00fb2f83f0198071036f002b813c07f03000ff661a505702780fe03fcbc6210d981fc07e01fc441a5057013c01fa50bf053810007f03701900bc054028013c07c00ed3a0ce03f817c0a9ac41fc072030817c0a997834a12e072030417e06e01800bc05200ef00107f83f41f60f7077038417c0b4059e232aa06cc23c05e02a00f804001f0074b81e00e503700f806002f00fe941fe0f90708340141d08d625540a703940dc05e02a014009e00e,0x13a8139313641335130612d712a812861264121b11df11b01181115f112310e710ab107c104d10110fd50f990f770f550f260ef70ec80e7e0e4f0ddf0d890d300d010c9b0bcd0b5c0a900a0309c4097a08fc08b2085b07dd074506fc06ca068e05e7055a051b04d20488043c03fd0358031902cd0240022b01bb013b00d7008d0000))) else (if page < 21 then (0x6cc1fc0ba05b01fa000ff07e83d81dc0eb06f7883a81d20e40700364144098d625540a701b80bc054028013c09200ef1077037819e0c90510238109d08e2e0e503881bc05f0007f83e81dc0dd05f74238185f82e00e404001fc0f207103701780a004d02480f80610007f83901a00cf05f028bb81c80de068033c14408e0427f83c41c80e105f02d01660a2d2827803dd08e0655409702d014a08403700f806002f016803b4a0f107202bc13c084020808758850410007f03701840a003e0106941e20e407082bc122084ee074839c1be0d006783301600af0476941e20e4068033c1920b0057828412208ef107703a01a00cf06683241600a204702100e1a5078839019e0be057828810900078839019e0cd0580288108070e847032d303900dc06402800f805e029010004401d0007a83c41dc0e406803041680a505102100e1a507e83e01e20e407083401820ad0510280109a508003901820be05982c01440a00425d10d281974a100072030417c0b00548280109d08e065d10d2839c1c80840357a83c41dc0e406803041680b00568288108070e8470307201fc0de064017c041ea0f10720304169fa0e106f036019a0c10506942000ff07c03d01e20e9073039017c0b005101036610007f83e01dc0eb073037c17c0bb8003fc1f80f807883a41cc0e405f02e81680b305802941440700204001fe0ee07583901bc0be05a02cc145a507f83c41c80cf06082f8145a508003fc1f20ee072030416e0b00516941fe0f107703a41ce0e406883041600af05682a3a11c0c1c807f037819009f74434a0410188046000f107703901c20cd0580288108070c4409e00f7883b81bc0cf0668324144084b4c0b5be05e02dc1440a004f82741340910427e03ec1da0d705d78039012208003700a6fd8696d300d6aa008e9e0d703d01780b805b025006afe0d703d01780b805b025006a3e0d703d01780b805b025006b771b141ae05ad620d702d0153660ff07c03b81cc0de06b02f81770007f83d81dc0d605f6b83381960abd7066032c1570007d83841ac0d00506b032c137ac0bb04e826fec1ac09b,0x180f17d2177b17181698163515e9159f14d1147a141713b4139112ea1286121311bc113f10b4101d0fb90f480ea10e090d710cf30cce0c5d0bf70b600b070abd0a6709c20944086b07ed0789070b0666060d05ce0550052b04c804b0043303f703ae0396037e03660302029e023a020801d60165011b00ec00bd0073005100220000) else (if page < 22 then (0x622057028805d88815c0a2017008b8103801ae0cc0510176000ff07e03d81dc0ea06f035f1106942000f107703b01b80d006683201800ae0484001fe0ee06f035c1820b7c400a2d380cc0510133641a5072df82f416c0b4059e220a0030010003e01d80c0052020ad60b4051008aaa04b80dc03e01800bc03601700762205102400219e0be05b82d01440a004f82134a05101d00db4e19ccb4c11007f039019e0cc05082100fc05101800a40400110076c50d283f81c005f00fe941c007f02f807f641a507f03c41c20d0067830017e08fe060fe07201c80de064017e5e0d283c41c80cf05780e806dbb43641a507f0380102041d284001ea0f106802440ea04e020e941e20e4068033815c09104001fc0c805e02701040410107883b81da0df068033c1600ad0540294142091d625a608f01780a803e010007c01dfe0f707a83c41da0e406682d0145b20d283f8102061020eed0d906942000d006702b812206e030017808203e01480834a0f1072034013e091d283c41c80d006702b812200fe8470307201bc0c804f017f03311155034a0e406002000dc06402f00f806002f010007c01dc5c1fc0e405a02b8144072037819009e022fe057010407e01fce610007883901a00b405782940e004c02474107a82040fe075020c001ea0e4070834016809f04278834019a0c405802b41440a0048823c109b30640120074036d9833009803a01b6222d306942800c004001f407c0300106220d280c405e011d9869425c0e403700f805e029008803b660fe03f00e806de20e4068033c14a09f0476941e20e4068028012208ec441a507882dc13e04f007e220d283c413e07f02080ff4a0cf06082cc13f0007f83c41c80b7051027f5896982c008003081780a805002680835896982c010107881c80c20540280134092020f1072037819e0a50510244109b30670138074036c440c001a00700310007f037017807c03d01d80cc06002f0076222bf8288068022f1072037819e0cd05102381095501476a016a055d6255408f02e816c05e02a00f804001f00765e31086cc1740b6,0x17cf179d175e171216ae160715b015981566154315071494146213ef13bd135a132a124f120311c6114810ef108910300fbf0f0d0e680df50d850d3b0c7a0c300bcc0b730aa50a1809dc094f0903089f081507d8079b071b06dc065e062105cb0574051b04c20485042e03ae031402b10274023501ab016c010900f100cc003f0000) else (0x1bb8d8a65e31115f834a10007f03e81e20ee07203701820be05d02d81680ac053029414408403081600a003701a008003e01d8002f81780b004c81031106941e20e405f007c01fa508003fc1f00f507883b81c00be05b0274081ac4b5057f02c815003e01b00bc400a004d01780b40400110077030d986942fc0fc07c039010007f032017807c02fd986941fc0f8070032015c0a204f02400bc02e0107883b81d80e406f833c1680ac054829414209104702100e10107883b41c80cf05a02b01520a50510284122084d2839415c02ee846b12aa05380dc06402a014009e01f0076942000ff07b83b81c80d705f02ce000f107703b01c00ce06602c0120070d385a60d285801980c804001840bc0500106942000e406082f81760b0048e942000ee07202440c2051027e220d283fc17e0a20188088023fe0fd07b03c41dc0de06b65f07003300ba056,0xa4108b00866080d0775070f06ab0604055f04a103fc03cc033f02ce025001c3015f00fb0095003f0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1428 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<4235 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i else 0x4000000000200000000000000000000000004000000000000004000000000000000000000000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020000000000000000000000000000000000000000144024010100000024450106400000010000000020101000000900001a0000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4236 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4236 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4236 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4236 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4236 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4236 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4236 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4236 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4236 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4236 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4236 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4236 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4236 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4236 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4236 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<4236 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<4236 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<4236 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<4236 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<4236 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<4236 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<4236 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 20, refAt (1408+i.val)<4236 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1428) : refAt i<4236 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_11 : i<704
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
    · by_cases he5_8 : i<512
      · by_cases he5_6 : i<384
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
      · by_cases he8_9 : i<576
        · have h := seedPg8 ⟨i-512,by omega⟩
          rw [show 512+(i-512)=i by omega] at h
          exact h
        · by_cases he9_10 : i<640
          · have h := seedPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := seedPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
  · by_cases he11_17 : i<1088
    · by_cases he11_14 : i<896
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
    · by_cases he17_20 : i<1280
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<4236, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1428) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4236, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1428
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbd84bb802f6009e00bd82d2802f6106600bd81b0802f609be00bd81c5802f6074a00bd81dd802f6161200bd8431802f6149600bd8370802f607da00bd8365802f6017a01dd81338077607ce01dd81218149a03b3033100ecc0cbc03b3041100ecc186403b3011d00ecc04bc0e41004f81b08013e0776004f81dc8013e09be004f82068013e0c2e004f83138013e0a82004f820c8013e0ac2004f820b8013e0bf6004f82f98013e09d2004f82f48013e0bc2004f83088013e080a004f85798013e0bde004f82fc8013e0b82004f83018013e0fb2004f8027807660fbe01d9842380766113a05da8027c1f64009f03610027c0d4c009f03b90027c1034009f06170027c189c009f05410027c1064009f05610027c105c009f05fb0027c17cc009f03bb0027c13a4009f0a8b0027c16fc009f098b0027c150c009f01d90027c2b94009f08db0027c0ffc009f055b002740766131601d982a180766016601d9805780766154a01d982dc8076607da01d981f380766165e01d983ec8076606a601d9855c80766081a01d9830b807660c4e01d982a080766083201d982b080766082e01d982fd807660be601d9841f8076606c201d981dd80766077201d9826f8076609d201d982f4807660bc201d9830880766151601d982df80766113201d984bb80766080a01d98579807660bde01d982fc807660b8201d9830180766074a01d9828d8076610b601d9802780766028e01d981b3807660a0201d9829e807660a5e01d98571807660f2601d983d48076614ee01d9854480766081601d985698076607e201d984778076601da01d980f380766091a01d980f28076613f601d982938076609ca01d9857d80766051a01d98243807660e2a01d9838080766023a01d981818104201db098b0076c14f401db052f0076c29dc01db0ae30076c1acc01db03410076c077401db01d10076c076401db06050076c149c01db060b0076c139401db05bd0076c045401db043f0076c124c01db04970076c001401db09eb0076c1bf401db062b0076c27bc01db06350076c1e6c01db034b0076c096c01db035b03734013e07b6004f80598013e015e004f85528013e0bba004f85978013e0fb2004f81b08013e0776004f81dc8013e09be004f82068013e0c2e004f83138013e0a82004f820c8013e0ac2004f820b8013e0bf6004f82f98013e09d2004f82f48013e0bc2004f83088013e080a004f85798013e0bde004f82fc8013e0b82004f83018013e12ee004f844c8013e0c2a004f84358013e074a004f81ff8013e1576004f8027803b6158600ed8596803b610ae00ed83bf803b6056200ed815a803b6029e00ed81b8803b6081600ed856982c2a009f03ff0027c1774009f00b30027c02bc009f0aa50027c16dc009f03ed0027c0f9c009f0b2f0027c1f64009f03610027c1034009f06170027c189c009f05410027c1064009f05610027c105c009f05fb0027c17cc009f083f0027c0eec009f03b90027c137c009f04e90027c17a4009f05e10027c1844009f0a8b0027c16fc009f04050027c2bcc009f05ef0027c17e4009f05c10027c180c009f09770027c2264009f06150027c21ac009f03a50027c171c009f085b0027c03f4009f02fd0027c14c4009f05170027c167c009f0ab30027c0acc009f02af0027c0fc4009f03f50027c1ecc009f04450027c1814009f09fb0027c1104009f00d90027c1de4009f07490027c0744009f01d90027c03b4009f060b0027c16f4009f07db0027c0014009f004f03154111601fa0445807c811160a820445820c811161426044580ee8111601d60445822481116088a045b835a8116e0e92045b80f28116e0b76045b80078116e0c5e045b806d8116e0e32045b822d81f6a05fb05b9017ec16dc05fb0405017ec0eec05fb0af3017ec17bc05fb05f9017ec170405fb0603017ec103405fb0617017ec189c05fb0541017ec106405fb040b017ec2b4c05fb085d017ec218405fb0411017ec0bf40825059f82068167e0c2e059f83138167e0a82059f820c8167e0ac2059f820b8167e0bf6059f82f98167e0772059f81dd8167e09d2059f85458167e0b8e059f85548167e080a059f85798167e0bde059f82fc8167e0b82059f83018167e12ee059f844c8167e0c2a059f83038167e0c4a059f826f8167e0bd2059f82f08167e0c22059f84c58167e070e059f81968167e0666059f82cf82cc60c320b3182d282cc60b6e0b31859882cce01660b33805782a92166305410598c1064166305610598c105c166305fb0598c17cc166309770598c0e24166307e50598c2aac166307f70598c035410a10b2f805982cbe015e0ae08596c0ffc165b040d0596c185c165b06270596c1504165b04190596c1584165b04170596c17ec165b05f30596c25dc165b04050596c0eec165b0af30596c17bc165b05f90596c1704165b03b90596c2b0c165b02b70596c0ac4165b02b50596c102c165b03f50596c0fc4165b07b30596c04d4165b0139046442cae07b60b2b820282cae07760b2b857982cae0bde0b2b82fc82cae0b820b2b830182cae081a0b2b830b82cae0c4e0b2b82a082cae08320b2b82b082cae082e0b2b82fd82cae0be60b2b84bb82cae11320b2b830a82cae09be0b2b81dc82cae056e0b2b815882cae05560b2b815a82cae08160b2b81fa82cae07fe0b2b81f882cae15760b2b83a182cae020a0b2b83d982cae026a0b2b809c8232216530aa90594c216c1653007703aa42c9e06860b2781c582c9e09360b2781c482c9e085a0b27826f82c9e09d20b2782b082c9e082e0b2782fd82c9e0be60b2782f482c9e0bc20b27830882c9e0ace0b27823382c9e096a0b2784c582c9e0b4a0b2782a182c9e14a60b2781b482c9e0eda0b27859282c9e04d20b27813182c9e063e0b27819282c9e06460b27836582c9e05f20b27852582c9e03fa0b27859382ca60a4a0a688593c0e24164f042d0593c13a4164f038b0593c126c164f05610593c105c164f05fb0593c17cc164f0a8b0593c119c164f04df0593c2c9c1315) (ReplayFast.packedGroup 3 0x1dd82a38077610ae01dd84638077606e201dd81b480776017a01dd81c38077603b201dd844d80776144201dd83fb8077611ce01dd80b98077602ea01dd83a5807760e8e01dd84b7807760fb601dd822c8077601c601dd83a88077600c6051480ecc0e1c03b3040d00ecc185c03b3062700ecc150403b3041900ecc158403b3041700ecc17ec03b305f300ecc25dc03b303a500ecc0eec03b3054700ecc231c03b3036900ecc101403b30af300ecc17bc03b305f900ecc170403b3060300ecc226403b3061500ecc181c03b3062500ecc2cb403b302b100ecc0ad403b3014f00ecc0fd403b301d901f8402f6081a00bd830b802f60c4e00bd82a0802f6083200bd82b0802f6082e00bd82fd802f60be6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1dd82b080776082e01dd82fd807760be601dd81dd8077609d201dd8545807760b7e01dd81b080776009e01dd82d280776106201dd81ff807760ab601dd826f8077612ee01dd844c80776080a01dd8579807760bde01dd82fc807760b8201dd8301807760c2a01dd81a980776157601dd81a4807760bd201dd82f0807760c2201dd81d280776134a) (ReplayFast.packedGroup 0 0x1dd81dc80776081a01dd830b807760c4e01dd82a0807760832))))
def a0 : List (Nat × Nat) := [(39,0x34a0fe03f010407e02f), (94,0xd284001fc0a004881f807e02f), (118,0x6ee3629698aa8111077033c17c0bb05b82d014409f04d02100c205f024808002200e), (236,0x1a508083f81e20ce060827c12207e03701840bc00e), (238,0xd283f813e07e03080fc05e021), (382,0x6c834a0fe07001f80a004f02080c0040011), (719,0x6942020fe07082400fc06e02780bc04000e), (1427,0x3771b1434a10007f03f41ea0ee05f02d813206102c010006e020), (1428,0xc441a502800f805e02a013008002200e), (1429,0x6941fc0f106882b812207e01f00a804c00e), (1430,0x34a14e07f03c419c09f04881f80dc00e), (1431,0x1a5028810407e02f)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5ef0028c17e400a305c10028c180c00a3040d0028c185c00a306270028c150400a304190028c158400a304170028c17ec00a305f30028c25dc00a308990028c185400a3086b0028c0ee400a304df0028c13a400a305e90028c178400a306110028c262c00a307d30028c169400a309a30028c176c00a307ef0028c20a400a303db0028c1f4400a30a8b0028c171c00a305bf0028c146c00a309390028c05c400a308b50028c014400ab0753002ac26a400ab034f00b7401460716005181c3801460776005181dc8014609be00518206801460c2e00518313801460a820051820c801460ac20051820b801460bf6005182f98014609d2005182f4801460bc200518308801461316005183e9801460692005184bb80146069a00518365801461012005182db801460fde005182028014615e6005182f7801460bf2005182e0801460c06005184d1801460bb60051844e80146114a0051844c801460c2a00518435801460b4a005184148014607b6005183e8801461516005182e3801460b7e0051828d801460a620051849c801460712005181d28014600da005184dc801460696005180288015600960055802a8079600be01e581f3807960b7a01e5828a807960ece01e583d580796136e01e581228079608d601e58007807960c1a01e58456807960a3e01e5835a807960d5a01e5857880796148201e5824f827e202e303bb00b8c0ee402e304df00b8c103402e3061700b8c189c02e3054100b8c106402e3056100b8c105c02e305fb00b8c17cc02e304e900b8c17a402e305e100b8c184402e3098b00b8c1f4c02e305a500b8c0e1c02e303a500b8c101402e30af300b8c17bc02e305f900b8c170402e3060300b8c268c02e305db00b8c1fbc02e3054b00b8c229402e303ff00b8c25dc02e3089900b8c185402e3086b00b8c20a402e303db00b8c1f4402e3053100b8c0d2402e30a8b00b8c171c02e3093900b8c0e2c02e303c900b8c1fdc02e30a4b00b8c1dbc02e3085100b8c07fc02e3020300b8c01b402e3005100b8c0f9c02e308a700b8c210402e308af00b8c1b8c02e3029b00b8c1a9c02e3015100b8c104402e3080700b8c06d402e3015700b8c104c02e3016d00b8c09ac02e3037900b8c056402e3052700b8c1a4c02e3061f00b8c0aec1399015181c78054609be01518160805460572015182938054613f201518135805460ef20151848b80546047a06a08036c103400db06170036c189c00db05410036c106400db05610036c105c00db05fb0036c17cc00db03b90036c0eec00db04e90036c2a2c00db05c70036c24e400db04df0036c17a400db05e10036c184400db098b0036c1f4c00db07ef0036c101400db0af30036c17bc00db05f90036c170400db06030036c268c00db05db0036c169400db08290036c197400db01030036c0e1c00db03a50036c0d8400db054b0036c0ffc00db09770036c226400db06150036c21ac00db03db0036c1f4400db05bf0036c146c00db03490036c0e2c00db03890036c1d4400db034f0036c01b402a303ed00a8c05bc02a303c900a8c1fdc02a30a4b00a8c229c02a3053f00a8c01c402a301ff00a8c080402a3035900a8c1f6c02a3016d00a8c054402e3015700b8c17fc02e3041100b8c0a3c1029016f81dd805be0772016f826f805be081a016f830b805be0c4e016f82a0805be0832016f82b0805be082e016f82fd805be0be6016f8274805be0bd2016f82f0805be0c22016f84c5805be0fa6016f82d2805be070e016f81d2805be080a016f8579805be0bde016f82fc805be0b82016f8301805be1346016f82ed805be0fde016f82a5805be113a016f8298805be0692016f84bb805be0716016f81c4805be069a016f845a805be0d96016f82db805be0b72016f8404805be04be016f84db805be0efa016f82c0805be03ca016f80f4805be13f6016f80f1805be09ca016f8293805be08de016f8234805be0916016f8126805be0e02016f84ae805be097206708081c0d84020703870081c1014020703bb0081c2bcc020705ef0081c17e4020705c10081c180c0207040d0081c185c020706270081c1504020704190081c1584020704170081c17ec020705f30081c25dc020708990081c18540207086b0081c1694020708290081c0f6c020707d10081c14c40207098b0081c0d24020703b90081c137c020704e90081c17a4020705e10081c18440207038b0081c05bc020701710081c22c40207034d0081c1b2c020708090081c26e40207035b0081c0e3c020708790081c087c0207021b0081c22cc020709bb0081c0f9c02070a810081c0124020709bd0081c10440207067b0081c06d40207047f0081c104c020706b50081c09740d2d010184458040610620101832e80406081a0101830b804060c4e010182a0804060832010182b080406082e010182fd804060be6010184bb804061296010181ff8040607b60101849c804060772010181dd8040609d201018545804060b7e010182028040615e6010182f7804060bf2010182e0804060c060101844c804060c2a010180b5804060202010383a58040e0e8e010384b78040e12e2010383ed8040e02e60103822c8040e01c6010383a88040e085205148080c222c020303db0080c1034020306170080c189c020305410080c1064020305610080c105c020305fb0080c17cc020309390080c0ee4020303bb0080c13a402030a8b0080c16fc020309770080c0e24020304050080c2bcc020305ef0080c17e4020305c10080c180c020300fd0080c0414020301750080c04040207010300f3c22e403cf085100f3c1d3403cf07f700f3c012c03cf005500f3c145403cf07ad03b3405ae10d6016b8301805ae0a82016b820c805ae0ac2016b820b805ae0bf6016b82f9805ae12ee016b844c805ae0c2a016b84e4805ae069a016b83fb805ae03ce016b80b580a3611d6028d8082823a203cf054100f3c106403cf017300f3c05d403cf074b00f3c1d1c03cf096f00f3c1f6c03cf045900f3c038c03cf075100f3c018c0a29) (ReplayFast.packedGroup 3 0x6d830f801b613d205588028c0eec00a303b90028c137c00a3040d0028c185c00a306270028c150400a304190028c158400a304170028c17ec00a305f30028c13a400a305e90028c178400a306110028c262c00a307d30028c169400a304050028c2bcc00a305ef0028c17e400a305c10028c180c00a309a30028c176c00a307ef0028c20a400a3065d0028c229400a303ff0028c25dc00a308990028c185400a3086b0028c0f6c00a307d10028c2a2c00a305c70028c16fc00a3051b0028c24e400a300550028c014400db01750036c040c1151005582a0801560832005582b080156082e005582fd801560be6005584bb8015606c2005584c68015610a207f68028c101400a303bb0028c2bcc00a3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6d830b801b60c4e006d82a0801b60832006d82b0801b6082e006d82fd801b60be6006d84bb801b61132006d830a801b610d6006d81ed801b60fa2006d84c5801b60692006d826f801b6074a006d8208801b60a3e006d80ab801b604d6006d818f801b6064a006d8191801b602da006d8293801b60d4e006d80ae801b602b2006d815d801b615e2) (ReplayFast.packedGroup 1 0x1b6070e006d8202801b60776006d8579801b60bde006d82fc801b60b82006d8301801b6081a))))
def a1 : List (Nat × Nat) := [(40,0xd284b81fc0f0067024010207e), (42,0x1d00dda1a5097030417e06e02780c005e00e), (54,0x34a17007f03e01ea0f0070837819c0c105e82b815408103f014006002d), (128,0xd283f81e00e106082f813e07e02f014002200e), (168,0x6cc34a10007c83a01c80e106c830417c0bd05c02dc13e084), (181,0xe806c52aa06941e00c104001b80bc05002780c005e00e), (183,0xd285c01fc0f006702f81760aa04802040fc029)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15785258055e0406015780788055e03fe015781608055e0aca015781008055e0ae6015781a18055e0eda015784198055e069a015783eb8055e06fe015782dc8055e02ae015d8298805761062015d82a58057603a2015d84098257202af098b00abc21ac02af038900abc113c02af043b00abc1f2c02af04e900abc29a402af07ef00abc200c02af007100abc06a402af076300abc0ecc02af00390325403c60b7200f182db803c615de00f1826f803c6071600f18233803c60a4600f1827c803c6070e00f1824d803c60a3e00f181c1803c6111e00f18419803c60eda00f180788055e069a015782828055e0ede015780fc8055e03fe015781318055e04d60157818f8055e064a015781918055e115a015782938055e0686015780ab8057602ba01778298805de10620177844e805de0a9601778353805de051e0177815d805de0902017782d5805de0dc60177835a805de08ea01778502805de0b2a0177819d81b6202bb098b00aec21ac02bb038900aec113c02bb043b00aec1f2c02bb04e900aec29a402bb07ef00aec200c02bb007100aec06b402bb03b100aec1d8c02bb003903254055e0a520157842c8055e0d32015783538055e097e0157824f8055e090201578377819ba01e304df0078c0e2c01e304670078c2bbc01e305b70078c147c01e3088f0078c1db401e3098b0078c126c01e305710078c20cc01e303550078c0e2401e305b90078c113c01e3043b0078c148c01e304f90078c0e1c01e304e90078c1b2c01e303510078c271401e308090078c057401e301570078c14a401e309ad0078c259c01e3093b0078c254401e308590078c20bc01e30a690078c1fbc01e309a70078c178401e308030078c17a401e305ed0078c17cc01e305fb0078c105c01e305d30078c1f3c01e300f100bbc19ec02ef05cf00bbc122c02ef048900bbc255402ef095d00bbc041402ef036303a5403c60be600f182fd803c6082e00f182b0803c6083200f182dc803c6087600f18577803c6135a00f182e9803c60f9e00f181c5803c6093600f18447803c60ae200f18419803c612a200f1826f803c608ce00f183b6803c612ce00f1810e803c6043e00f18134803c609f200f18291803c6101200f181c4803c6089e00f184e2803c606aa00f182db803c60f9600f18311803c6048600f184b2803c60a4e00f182fa803c6058a00f18060803c60d3600f1834f803c6100a00f18500803c6062a00f18082803c6142200f18310803c601e2074680aec0e2c02bb0aef00aec137c02bb05b700aec147c02bb088f00aec126c02bb06cb00aec087402bb021500aec087c02bb026900aec0e1c02bb04f900aec119c02bb052300aec202402bb083300aec1db402bb038900aec16e402bb044f00aec271402bb035100aec262c02bb086b00aec15c402bb035500aec0e0c02bb04e900aec173402bb042d00aec1f2c02bb087b00aec06b402bb054100aec0ec402bb08a100aec0f6402bb076300aec106402bb017900aec05dc02bb056100aec105c02bb05fb00aec17cc02bb0a8b00aec17a402bb05bf00aec178402bb051b00aec184402bb07ef00aec057403cb035900f2c26dc03cb024300f2c17c403cb08ad00f2c149c03cb060b00f2c030c03cb07a300f2c1aac03cb034700f2c0b1403cb082b00f2c028c03cb076100f2c1a7c03cb034500f2c0e040e7d015d844e805760a62015d826f805760b6e015d8577805760a3e015d82dc805760716015d81c4805760efa015d833d80576101a015d8245805760d0e015d818e81a9a02af038b00abc2bbc02af04df00abc16dc02af051f00abc223c02af049b00abc1b2c02af021500abc0e1c02af04f900abc119c02af052300abc202402af076d00abc262c02af083300abc1f2c02af04e900abc185c02af03c900abc189c02af054100abc106402af056100abc105c02af05fb00abc17cc02af05e900abc178402af07ef00abc14c402af083100abc227402af005100abc01ec02af017300abc22dc02af016f00abc20340cf50071826f801c6081a0071830b801c60c4e007182a0801c60832007182b0801c6082e007182fd801c60be600718274801c60bd2007182f0801c61316007183f7801c60776007181dc801c60c22007183e9801c60b4a00718418801c600a2007180b9801c600fa00718452801c6070e007181d2801c6080a00718579801c60bde007182fc801c60b8200718301801c61346007182ed801c60a96007184bb801c611320071830a801c610d600718414801c607b6007183e8801c6069200718545801c60b8e0071849c801c60716007181c4801c606a2007182b4801c60d9600718036801c60ede007180b8801c60822007180da801c602ae00718209801c602da00718131801c602ba007180388079614fe01e5857880796053608aa80b8c0e2c02e30a4b00b8c080c02e301ff00b8c227402e3053100b8c137c02e3015900b8c245c02e306bf00b8c054402e302c100b8c258c0a4d015981bf805660706087e8036c0f2400db038b0036c0e9400db03bb0036c0ee400db04df0036c103400db06170036c189c00db05410036c106400db05610036c105c00db05fb0036c17cc00db04e90036c17a400db05e10036c184400db098b0036c1f4c00db05a50036c0e1c00db09770036c0d2400db0a4b0036c080400db02030036c07fc00db01f90036c1dbc00db05050036c1fdc00db07ef0036c20c400db08a50036c101400db0af30036c17bc00db05f90036c170400db06030036c268c00db05db0036c152c00db05310036c2a2c00db05c70036c24e400db05b70036c01b402b3035d00acc098402b3026300acc229c02b3052700acc147c02b3035900acc0b0402b3056500acc204c12b9006d82db801b6113a006d8418801b6070e006d8414801b607b6006d8298801b61316006d81a4801b607da006d8030801b60206006d80368056608ee06cc8081c22b4020705b70081c2274020705310081c137c020707d70081c1bc4020704990081c258c020706a70081c0c2c0dcd) (ReplayFast.packedGroup 3 0x15d84e1805760bd2015d82f6805760be6015d82fa805760bf6015d80608057600c2015d820b805760ea6015d82b0805760146015d8082805760832015d82a0805760f82015d843d80576032a015d8038805760e82015d8294805761306015d83f68057612ce015d801a805760062015d8353805760ba6015d83a58057611a6015d81478057601b205d080abc137c02af038b00abc119c02af0aef00abc0e1c02af052300abc292c02af076d00abc20cc02af020100abc080c02af01ff00abc03c402af049b00abc0b0402af057300abc159402af04a900abc055c02bb052900aec260c02bb07ed00aec0bfc02bb095d00aec11c40cc9015781c38055e0716015782338055e15de0157826f8055e0a46))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x15781c58055e08ce015782918055e09f2015781c38055e085a0157824d8055e15d2015782748055e069a015782828055e1496015783b78055e03f2015780ff8055e06aa015784198055e0ae2015783b68055e06be015784358055e1316015780ab805760a4e015d8130805760932015d80818057614d2015d83f78057610e2015d82f0805761006) (ReplayFast.packedGroup 1 0x55e01e2015783eb8055e0712015782dc8055e089e0157821d8055e0b6e015785778055e09be))))
def a2 : List (Nat × Nat) := [(54,0x3641a50b803f81e00be04802040fc028), (56,0xd283f81e00be04802040fc02d), (120,0x6c834a0f8070830417c081), (129,0x1b20d284001f20e105f02f41740b8056029814009f), (171,0x6c834a0e106082f8152081), (172,0xd284001fa0f9070830417a0a9), (184,0x1b30d284001f20e4070830417c0bd054828013e084)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7b826f801ee0716007b8233801ee0936007b81c3801ee007a007b81c7801ee0a46007b8527801ee0eda007b84c5801ee10d6007b8419801ee0092007b810d801ee0d96007b81a6801ee00f6015783f78055e0a62015784188055e0a96015783538055e05360157824c8055e0dc6015782938055e0eea015780e98055e13ea015780788055e0a820157820c8055e0ac20157820b8055e0bf6015782f98055e0fee015780388055e035a015780d48103a01e307c10078c06d40f7d007b8435801ee09d2007b826f801ee0bc2007b8401801ee0bd2007b8038801ee0be6007b80d6801ee0bf6007b83df801ee082e007b82a0801ee083205608024c00f40093038f0024c137c0093038b0024c119c009305230024c13e4009303870024c126c0093097f0024c012400f708bd003dc01ec01e306cb0078c05640edd007b826f801ee0716007b8233801ee0a46007b827c801ee1012007b8134801ee043e007b810e8224a0093003d0024c0e3c009303870024c137c0093038b0024c119c009305230024c25fc0093049b0024c012400f7021b003dc0a2400f7004d003dc245c00f706cb003dc080c0d7d004d825a80136096206be8024c00f40093038f0024c0e1c009304df0024c0e2c009304670024c148c0093097f0024c13e4009303890024c10b40093049b0024c2ba4009307cb0024c1a0c0093076f0024c09140093024d0024c149c009300490026c1b2c009b05b50026c15fc009b057b0026c12ac009b09770026c12d4009b04b10026c16fc009b05f30026c1a3c009b05fb0026c19b4009b04170026c1294009b04f10026c12a4009b05610026c2844009b06a70026c0da4009b04190026c0a6c009b04910026c1504009b07790026c189c009b0a690026c185c009b08bf0026c22ec009b08f90026c08c4009b02270026c0acc009b02a70026c1fbc009b08710026c15f4009b05d30026c261c009b01670026c03fc0a6d004981c58012608ce0049826f801260a460049827c80126070e0049834180126049a0049829380126007a004981c780126048a004982d98012612fe004981a88012609fe004981118012604560049811480126042a0049848b8012610d600498024801360d1e004d8026801ee112a007b8078801ee0a62007b80f1801ee0d4e007b8386827da009b038f0026c137c009b038b0026c119c009b05230026c25fc009b022b0026c262c009b086b0026c08a4009b02230026c13fc009b03510026c0d54009b04e90026c20c4009b05330026c29a4009b07ef0026c1a9c009b07cd0026c1784009b0a4d0026c200c009b09c30026c0a6c009b03690026c0a8c009b05e90026c26fc009b05f30026c26c4009b099d0026c1744009b015500b64012607160049801e80126071e004981c38012609be00498233801260a46004984bf80126042a004981158012609fe0049827c801260d0600498126801260a4e00498122801260b66004983b78012606ee00498024801360a66004d8353801360f9a004d84fb801360922004d8151801360dea004d836780136095e09d68024c00f40093038f0024c0e1c009304df0024c0e2c009304670024c148c0093097f0024c08ac0093086b0024c13fc009309170024c0854009302290024c088c009303510024c13e4009306830024c0934009305270024c0914009305b30024c0d6c0093076f0024c0d54009304e90024c17340093049b0024c0e240093042d0024c252c009308950024c03c4009305310024c22740093054b0024c078c009306a70024c0cf4009307790024c0a6c009309f70024c076c009300490026c1844009b05df0026c1f0c009b05bf0026c171c009b05bd0026c055c009b05f30026c17dc009b0afd0026c15ac009b004d003dc26f400f7007b00aec014402bb00c905534055e10d6015782fd8055e133a015782fe8055e082e015782e98055e02da015785088055e02e6015780ba8055e01d6015780288055e132207468024c21ac009304e90024c137c009305e10024c200c009305e90024c17b4009305f30024c173c0093099d0024c012402af016d00abc05cc02af005100abc03240e9900f184a5803c6131600f18435803c6007a00f18274803c609be00f18534803c60fde00f182f0803c6100600f182f4803c6137e00f182f9803c6136200f182fd803c602de00f1820b803c6035200f182b0803c60f8200f182a081062007b04df001ec0e2c007b0467001ec148c007b04f9001ec0e1c007b0389001ec10b4007b049b001ec287c007b05e5001ec184c007b07cb001ec188c007b0ae9001ec13a4007b0aef001ec16dc007b05b9001ec10ec007b044f001ec03c4007b07d7001ec055c007b06cb001ec2024007b0877001ec0a24007b0245001ec0934007b0313001ec0c44007b030d001ec0d54007b0833001ec15c4007b076d001ec0854007b077d001ec149c007b086b001ec262c007b09c5001ec0d1c007b015d001ec05dc007b0533001ec14c4007b0895001ec29a4007b07ef001ec243c007b05e1001ec17a4007b05ed001ec17cc007b05cf001ec17ec007b0955001ec105c007b05d3001ec0414007b0b11001ec16fc007b05c9001ec00f409e9017781c5805de08ce0177826f805de0a4e0177824d805de0d96017781a8805de0a4601778417805de0d4e017781b4805de0536017784fb805de0922017782c0805de02ee017980bc80656113a019583bc8065608d6019582538065612ba0195819b81b4a02f3098b00bcc13a402f304df00bcc29a402f307ef00bcc243c02f3086f00bcc178402f305e900bcc17b402f305f300bcc173c02f305fb00bcc17f402f3095500bcc105c02f305d300bcc041402f30a1100bcc03ac0e8d017781b4805de131601778435805de09d20177826f805de106201778151805de14d2017783f7805de0bc201778401805de0bd2017782f6805de0be6017782ba805de133a017782e8805de1362017780aa805b202bb052900aec1adc02bb06a700aec1a6402bb09f700aec124402bb04d100aec160413b5) (ReplayFast.packedGroup 4 0x9ec25dc027b05f3009ec17ec027b0417009ec1584027b0419009ec106c027b038b009ec126c027b0389009ec10b4027b04ff009ec07ac027b057f009ec1844027b05b5009ec16fc027b057b009ec12cc027b04b5009ec0e3c027b04df009ec119c027b0523009ec13e4027b07cb009ec188c027b067f009ec1a0c027b0697009ec13bc027b0231009ec089c027b0381009ec27c4027b036f009ec055c027b0b13009ec2844027b0a69009ec1fbc027b09af009ec2664027b013d00b2c242402cb098700b2c066c02cb0a1500b2c1d1402cb045f00b2c05940ac5007b8024801ee007a007b81c7801ee09be007b81c5801ee08ce007b8291801ee09f2007b81c3801ee0936007b83e5801ee149e007b8419801ee0eda007b8403801ee10d6007b84c5801ee00f6016f8341805be0ede016f8365805be043e016f80b7805d60be6017582fd805d6082e017582b0805d60832017582a0805d60c4e017583df805d6035a061680b7c0e1c02df04df00b7c13a402df05cd00b7c17bc02df05f900b7c0e2c02df049b00b7c0e2402df042d00b7c1f2c02df089900b7c17a402df05e100b7c184402df07ef00b7c1f0c02df053100b7c170402df06a700b7c180c02df061500b7c181c02df062500b7c055c02bb015d00b7c06b402df01b50209405760822015d80d48182202af089d00abc14c402af038b00abc119c02af04df00abc1a5c02af02c500abc27d402af052700abc074c02af080d00abc09740d69))
def a3 : List (Nat × Nat) := [(30,0x3641a5070830417c081), (36,0xd283f81f20e106c030417c081), (38,0x2000f907283601700a5), (61,0xd283f81c80e106c030417c081), (120,0x74107e03e0102071), (158,0xd986942000fd07883941c20c105f02f00fe076), (174,0xed20fe07e03e0102071)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5183f7801461276005183b7801460a0a00518489801460a960051849e801460fd60051829480146051e00518163801460dc60051815d801460902005183bc8014604a6005185008014610d205b28024c00f4009304df0024c0e2c009304670024c148c009304f90024c0e1c009307cb0024c13a4009300610024c19fc0093076f0024c01ec009308330024c1db40093098b0024c012400a306170028c0f2400a306270028c150400a304190028c158400a304170028c17ec00a305f30028c17a400a305e10028c1fbc00a308310028c22d400a3017300284012607160049827c8012609be00498233801260a46004981c38012600c20049833f801260ede0049824d8012600f60049836580126043a0049810f801260eda004984c58012610d60049801e80126137600498419801260092013d8341804f60916013d8293804f609d2013d80d4804f6035a013d8451804f60a82013d820c804f60ac2013d820b804f60bf6013d82f9804f60bd2013d82f0804f60fde013d82a5804f6058e013d8277804f60d36013d8207804f6057209f8803dc0e2c00f70467003dc137c00f70049003dc148c00f704f9003dc0e1c00f70061003dc1a0c00f7048b003dc149c00f7067f003dc0d5400f7076f003dc00f400f7038f003dc126c00f70389003dc10b400f707cb003dc25dc00f704ff003dc12cc00f704b1003dc17cc00f705b5003dc15fc00f7057b003dc17ec00f705bf003dc184400f70417003dc182c00f70561003dc106400f70541003dc189c00f70617003dc22fc00f70543003dc08c400f70227003dc171c00f70b13003dc01ec027b07bf009ec0614027b01a7009ec04f40f81007b82fd801ee057e007b815c801ee048a007b82e8801ee13ee007b82d9801ee000a007b8501801ee0d36007b819d801ee00f60157834e8055e05f601578299819da00f7051b003dc105c00f70369003dc0a9c00f70767003dc174c00f70991003dc03f400f70167053c40186007a006181c78018609be006181c58018608ce0061829180186070e0061824d801860f9600618030801ee0512007b84bd801ee12fa007b8527801ee10f2007b8439801ee0f8a007b84bb801ee0be6007b82fd801ee082e007b82b0801ee0832007b82a0801ee0c4e007b83df801ee034e06168030c012400c3003d0030c0e3c00c304df0030c0e2c00c304670030c148c00c304f90030c0e1c00c304e90030c173400c305ef0030c17e400c3049b0030c0e2400c3042d0030c1e0c00c308090030c0d5400c3007b0030c20cc00c305710030c1db400c306cb0030c21ac00c3098b0030c0d3400c301570030c150400c304190030c158400c304170030c17ec00c305f30030c226400c30a8b0030c17a400c30ae50030c2bf400c307f70030c16fc00c305e10030c146c00c300710030c184400c307ef0030c06b400c301a90030c1f0c00c308310030c152c00c301710030c103c00c305c10030c175400c302c70030c098c00c306030030c16cc00c305f10030c185400c300c30030c018402cb084500b2c01f41155015783e58055e0c4e0157830b8055e035a015780d48227a00f704f9003dc012400f704df003dc0e2c00f70467003dc0e1c00f70783003dc0d5400f70523003dc202400f7003d003dc126c00f70389003dc10b400f707cb003dc12b400f70977003dc07ac00f704b5003dc12cc00f704b1003dc17cc00f705b5003dc15fc00f7057b003dc17ec00f705bf003dc184400f70417003dc158400f70419003dc150400f70627003dc185c00f708bf003dc150c00f70231003dc089c00f705c7003dc2c4c00f7051b003dc055c00f70a69003dc1fbc00f70999003dc23e400f70987003dc00dc00f7019b003dc059400f707c1003dc14d400f70263003dc1a4c00f7007b00b7c276402df0a0700b7c059c02df02a702e9405960bf60165820b805960ac20165820c805960a82016581c380596034e016580c9805960f7e0165815f805960d42016582e88059606fa016583d0805960e8a016581b48059606f602fa80abc0e2c02af038700abc13e402af04df00abc119c02af052300abc202402af038900abc07ac02af05b500abc012402af078300abc1f2c02af097700abc17cc02af05fb00abc105c02af056100abc106402af054100abc189c02af061700abc22fc02af023100abc171c02af05bf00abc089c02af0b1300abc146c02af057b00abc12c402af04b500abc12ac02af003d00abc0e3c02af062300abc20c402af054b00abc174c02af099100abc0da402af02c700abc059c02af098100abc068402af007b00abc1f1402af01a700abc1efc02af02c100abc0ae402af06a100abc149c02af09f900abc19b402af023d03bc401ee12ee007b82f9801ee0bf6007b820b801ee0ac2007b820c801ee0a82007b81c5801ee0966007b825a801ee09f2007b81c3801ee117a007b8131801ee0d26007b83df801ee0bea007b81c0801ee030a007b806181d120093003d0024c0e3c009304df0024c0e2c009304670024c148c009304f90024c0e1c009307cb0024c0e2400930049003dc01ec02af04ad00abc25dc02af04ff00abc07ac02af04b500abc12cc02af05f300abc16d402af057f00abc17ec02af05bf00abc105c02af056100abc106402af054100abc189c02af07bf00abc185c02af018500abc069c02af08bf00abc1f0402af013d00abc0d7c02af097d00abc098c02af026b00abc1b8402af05b300abc17d402af052700abc0d5402af023100abc089c02af05c700abc2c4c02af051b00abc059402af09f500abc055c02df01d700b7c1fbc02df053100b7c227402df06b500b7c11d413d901658353805960d26016584ec8274a02af038b00abc126c02af038900abc10b402af04ff00abc07ac02af057f00abc184402af060d00abc119c02af04df00abc149c02af097700abc17cc02af05fb00abc105c02af057b00abc0dbc02af02c300abc27d402af056d00abc284402af01d700abc005402af002d00abc1aa402af063b00abc0cdc0e65) (ReplayFast.packedGroup 3 0x5182f480146149e00518419801460eda005182f0801461316005183f780146127a005182a5801461276005183b78014602e200518028801860a4e0061824c80186091e006184b1801860d4e006183bc801861082006182508199a00a3038b0028c126c00a304670028c137c00a305230028c25dc00a30a4f0028c1db400a3098b0028c20cc00a304e90028c17a400a305e10028c1fbc00a3093b0028c080400a302030028c07fc00a309130028c152c00a307eb0028c14a400a300510030c1aa400c3095d0030c073c00c301d30030c13040cc9005181c58014609be00518233801460a460051827c801460936005184bb80146149e005183b6801461316005184198014609d2005182f4801460bc2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5410030c14a400c3038f0030c148c00c304f90030c126c00c30a4f0030c1db400c3093b0030c244c00c305050030c1dbc00c3096d0030c1fc400c3026b0030c210400c305270030c1b8c00c302c30030c290400c308690030c0aec13b90051829480146071e0051826f80146071600518233801460a460051827c801460936005182748014612ee) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3870030c137c00c3038b0030c119c00c3054b0030c012400c3093d0030c252400c308290030c00f400c300510030c17cc00c305fb0030c105c00c305610030c106400c3) (ReplayFast.packedGroup 0 0xc3))))))
def a4 : List (Nat × Nat) := [(36,0x34a0fe070830417c081), (40,0x31106cc34a10007f83841820be), (48,0xd283901c20c105f027c120081)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x358294800d609be003581c5800d608ce00358291800d60ff6003582f9800d60bf60035820b800d60ac20035820c800d60a820035820d800d60f9600358311800d606aa00358112800d6106600358116800d6045200358118800d61626003582da800d60af600358435800d612f20035853a800d60b7e003584c2800d60b2600358082800d6129e00358154800d6130600358441803c2000303870000c00f4000300490000c0144000305f30000c17ec000304170000c1584000304190000c15040003038f0000c137c0003038b0000c119c000305230000c13e40003049b0000c018400030001001ac00d400fb0a4f003ec1db400fb007d006dc1dbc01b701f9006dc07fc01b70203006dc098401b7026b006dc25840b65007d8030801f614d2007d81c3801f6007a007d8024801f60002007d801a801f609be007d81c5801f608ce007d824d801f6071e007d8291801f6149e007d83b6801f61316007d83f7801f60bc2007d84df801f610d6007d81aa801f60fd6007d84b3801f60ae2007d84a5801f600a2007d82f9801f60bf6007d820b801f60ac2007d820c801f60a82007d8294801f6143e007d8365801f60bce007d810f801f60436007d84dd801f61362007d8031801f60f82007d8078801f602c2007d84c1801f602da007d81bb801f602aa007d8383801f60ba2007d84fb801f6051e06a68031c0b1409dd0035823c800d60a52003581c7800d609be003581c5800d608ce00358291800d609f2003581c4800d6095a003580f5800d6096a00358259800d60962003580b7800d60fde003584c5800d60a860035800d800d60cfe00358370800d612fe00358178800d604c20035824c800d604d60035833d800d6056600358353800d6046e00358333800d613b60698800dc11e400370529000dc0e3c003704df000dc0e2c00370467000dc148c003704f9000dc00d40037001b0031c098400c704990031c16cc00c706a70031c1c1400c7028f0031c199c00c702e7057a4006e08f2001b83418006e0cf6001b800d8018e058a04ee801ac14a4006b04df001ac260c006b02e704ba4006e0a52001b81c78006e09c2001b811b8006e0e1e001b834c8006e05ce001b82c181a72000300610000c0e1c0003003d0000c0124000300510000c17cc000305fb0000c105c000305610000c1064000305410000c14a40003038f0000c137c0003038b0000c119c000305230000c13e4000305270000c00040037067f000dc1a0c0037076f000dc090c0037048b000dc0934003705b3000dc1a9c003706a5000dc0a6c0037000d000dc12ac0037016f000dc1fbc0037098b000dc0b9c00370a0f000dc1c2413c1000d81c3800360716000d824d8003608ce000d826f800360eda000d836580036100e000d843580036043e000d807880036062e06968000c0e2c000304670000c137c000305270000c018400030a690000c0e1c0003003d0000c0124000300510000c17cc000305fb0000c105c000305610000c1064000305410000c14a40003038f0000c148c0003049b0000c287c000304e90000c0d7c000301570000c21ac0003098b0000c1fbc000305e10000c29340003016f0000c1fac00030a4f0000c15c4000309510000c26fc000309670000c0d540003021b0000c17b4000306cb0000c178c000302030000c0804000300390000c0004001b08590006c25d401e1000182fd800060ba60001820b800060ac20001820c8000609be000181c58000608ce0001829180006070e000183e5800060c46000181bd8000614ce00018082800061622000182188000608660001821a800060872000181d68000601b60001801a800060002000d82e8800360f1e000d8147800360eea000d80b98003608e2000d826080036094e06648000c01f4000300e90000c0e240003042d0000c00340003072f0000c1cc40003001b0000c000400c701690031c161c00c7006303a7400360716000d8233800360712000d82168003601f6000d806e800360b7a000d82c38003608ca000d8006803d600c60630806dc17ec01b70417006dc158401b70419006dc1f2c01b70623006dc0e2c01b70467006dc0e2401b7042d006dc137c01b7074b006dc1d1c01b70363006dc05cc01b705d1006dc152401b700db007ac161c01eb00f503c2405ce071601738233805ce09be017383c7805ce051e080e801cc0e240073042d001cc0e2c0073049b001cc287c007305e5001cc184c007304df001cc2ba4007305bf001cc1724007300390307405be0716016f81c4805be09fe016f80f5815fa02af0a6900abc014402af05f300abc17ec02af041700abc158402af041900abc0e3c02af07cb00abc188c02af038900abc10b402af038b00abc126c02af04df00abc2ba402af046700abc150c02af0a6b00abc13fc02af01eb00abc12cc02af04b100abc16d402af057f00abc15ec02af057700abc16fc02af05c700abc1fbc02af087100abc2c4c02af097900abc01ec02af037b00abc0b7c02af05d300abc1f3c02af098700abc01e402af082d00abc0ef402af00810533401ee0a52007b8387801ee0dee007b84c4801ee04aa06f08030c012400c305290030c00f400c3038f0030c137c00c3038b0030c119c00c305230030c13e400c303870030c0e2400c308290030c252400c3093d0030c152c00c30061003dc12ac00f704ad003dc13fc00f701eb003dc01ec02af013d00abc0b9c02af070f00abc1bdc02af097500abc262402af015700b7c149c02df016500b7c1a0c02df02550378405960716016582338059609be0165811b8059608fe016582d98059604ba077880abc137c02af047900abc055c02cb068300b2c08dc0cf5015781c58055e08ce0157826f8055e091e015784b18055e047a0778809ec137c027b038b009ec119c027b0523009ec13e4027b067f009ec1b84027b097d009ec04f402af048f00abc258c02af023503bc404f60716013d8233804f609be013d8293804f60de2013d823f804f604a60778803dc14a400f706c3003dc1b94138d) (ReplayFast.packedGroup 3 0xa690030c26cc00c30b110030c03fc00c309870030c26d400c309790030c185c00c305770589400d612ee003582f9800d60bf60035820b800d60ac20035820c800d60a820035827f800d60002003581c5800d60712003580f5800d611860035827c800d6070e0035833f800d60dc2003584bf800d612fa003583df800d6036e07c48000c13e4000303870000c0e2c0003049b0000c119c000304df0000c148c0003003d0000c0e3c000300490000c0144000305f30000c17ec000304170000c1584000304190000c150400030001001ac00d400c3067f0030c293c00c306e10030c25fc00c304b30030c12c400c3097d0030c03c400c3086b0030c0adc05e100358427800d614d2003581c3800d60ff2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x38b0030c119c00c304df0030c0e2400c303750030c25dc00c304ff0030c07ac00c304b30030c12c400c305f30030c16d400c3057b0030c230c00c302f90030c0bc400c305fb0030c16fc00c3037b0030c0a7c00c303690030c105c00c305d30030c158400c307e30030c106400c305410030c189c00c300350030c0d2400c305250030c148400c3) (ReplayFast.packedGroup 0 0xc3038f0030c150c00c300010030c0e1c00c307cb0030c188c00c3))))
def a5 : List (Nat × Nat) := [(0,0x1a5070830417c081), (6,0x3a086cc34a0ff07c03901820bc05d82c4150081), (13,0x3661a508003fc1e80f107603a81c20c105f02c415009d), (26,0xd283941820be05982c0140081), (28,0xaaa1a504e024004201f), (48,0xd986941e20e506082f8160081), (49,0x4001fa0f4076038417809d), (61,0x4001fe0f1077038417c0bd05a02cc15809c), (158,0x6942000e106f030417c0b305802b013e08f), (178,0x1a507d83dc1c20be05c82cc13e099), (183,0x174434a0e5), (185,0x34a10007403901c20de0648318140088)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa4f00aac13e402ab04df00aac125402ab028b00aac149c02ab078300aac120c02ab015500abc0b3c02af04eb00abc159402af06af00abc245c02af023b00abc098c0b65015581c58055609360155823380556070e015581c78055600c2015585278055609be0155824a805560a4e0155823e805560906015581458055606be01558022805560a0a015581a6805560f9601558313805560a4a01558534805560a42015581a4805560a86015580008055609f201558274805560b9a015582f7805560bf2015581c480556085a015583df80556020a0155830b8055615b6015580d780556034e015582ec805560802015581e680556075e01558204805560ac2015582e08055604c60155820b805560c06015582d98055607d6015582fd805560bb601558062805560be6015582f4805561646015582f0805560c2201558306805561076015580098055600520155803c805560c72015581b780556008e0155857f8055609fa0155840d80556118a015580f6805560f4a015582af805560ef60155835d8055605d2015582d5805560d8a0155832a8055611ca05948023c0e24008f042d0023c13a4008f038b0023c126c008f0a8b0023c16fc008f004700aac1f2c02ab062300aac119c02ab04df00aac2b5c02ab0aa9053340416100e0105828280416071e010582a18041607160105824d8041609be0105828180416020a015582d9805560de2015580aa8055e0d72015783588055e0642015780fe80be202ab038b00aac126c02ab030700aac08ec02ab0a3f03574041607160105824d804160a06010581c78041609c20105812a804160d7201058587804160cde0105816580416098a06ae8022c0e2c008b049b0022c119c008b03870022c0e3c008b00610022c293c008b05430022c0004008b04f90022c137c008b06cb0022c0114020b05030082c036c020b00fb0082c1254020b028b0082c09a4020b025f0082c0884020b05270082c16cc020b02f90082c11f4020b0a3b0082c12e4020b04bd0358403ee071600fb8233803ee09be00fb8592803ee0d0200fb8293803ee092600fb824b803d201b7038b006dc126c01b70503006dc0e3c01b707eb006dc119c01b704df006dc293c01b70521006dc150c01b700db007dc03a401f7055d007dc0be401f702f3007dc245c01f702ff007dc0b7401f7068f007dc283401f702bd0362403d6071600f5824d803d60a0600f5826f803d60d9600f581c7803d6100e00f5833d803d609c200f5811b803d60d7200f58506803d600fa00f58511803d613b600f5826c81b6a00fb02db0277401160716004580308011609be0045824d801160d960045803e801160f96004583138011608ce004581c380116071e004585278011600020045827c801160c2e00458022803d60f7e00f58403803d6034e00f58204803d604d200f5816d803d609de00f58592803d6092e05268022c0e2c008b049b0022c119c008b03870022c0e3c008b00610022c293c008b03490022c137c008b05250022c29a4008b00010022c1b2c008b007d0022c1764008b05610022c105c008b05fb0022c17cc008b0b230022c0e24008b042d0022c13a4008b05e90022c1784008b06110022c1734008b07cb0022c189c008b06170022c265c008b05ef0022c17e4008b04010022c1704008b0add0022c20ec008b019b0022c180c008b05db0022c0f14008b0045007ac13e401eb00e9007ac245c01eb07c1007ac064c01eb00f5007dc0a2c01f7025f007dc085c01f70783007dc16cc01f706a3007dc0df401f7023b007dc1d1401f7037b007dc2b5c01f706bb057f403d6071600f5824d803d608ce00f58527803d601d200f581a4803d609be00f58292803d614d200f582ec803d60ac200f5820b803d60bf600f582f9803d6164600f581c4803d6085a00f58274803d60bd200f582f0803d60c2200f582e6803d60bde00f582fc803d6080200f582e0803d615ba00f5841d803d6033600f58301803d60bb600f58022803d60a4200f581d7803d609f200f583e5803d6164a00f58340803d60a4e00f58305803d606b600f58122803d6092600f58246803d6000600f581f1803d60b6600f5800e803d60c6600f581b6803d601ea00fb836d803ee0dea00fb816b803ee0a1600fb84eb803ee059200fb8302803ee0d1e00fb80c1803ee097e00fb8262803ee0e8a00fb835d803ee15ae0afc807ac0e2c01eb049b007ac0e2401eb042d007ac137c01eb04e9007ac158401eb0417007ac17ec01eb05f3007ac17a401eb05e1007ac184401eb0045007ac1f2c01eb0623007ac083401eb0207007ac188401eb0afd007ac058c110d00e9827c803a6071600e98233803a609be00e98134803a605b600e98592803a60d0200e98293803a6048a00e98249803a6092e00e982d9803a60db600e9812d81a7a00fb07cb003ec189c00fb038b003ec126c00fb0467003ec0e1c00fb038f003ec018400fb0a4f003ec13e400fb04df003ec01f401d306170074c06bc01d301ab0074c1efc01d307c10074c09a401d302db0074c2c9401d306810074c149c01d302450074c124c01d304970074c16cc01d306db0074c096c0d3d007d8030801f6071e007d82a1801f6070e007d81c5801f60936007d8233801f60a06007d803e803a60b1e00e98179803a60f8200e9806d803a6036e07be803ec0e2c00fb049b003ec119c00fb0387003ec0e3c00fb0061003ec293c00fb04f9003ec137c00fb007d0074c0ba401d300db0074c1efc01d308070074c06dc01d307c10074c09a401d304ef0074c2c9401d3049702934036e071600db824d8036e0a0600db827c8036e09be00db851a8036e059200db82d98036e09da00db812f8036e063200db83408036e061e06b8803ec0e2c00fb049b003ec018400fb0503003ec0e3c00fb0387003ec1fac00fb0467003ec137c00fb0a4f003ec148400fb0543003ec000400fb055d003ec0be400fb02db003ec0a7400fb0917003ec1f0400fb06c5003ec06dc00fb07bf003ec0bfc00fb068f003ec0af41419) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x80700abc16cc02af015700b0c1f0402c301a700b0c185c02c3050300b0c0be402c302f300b0c0a7402c306bd00b0c12bc02c30a3d051c4055e09be015782d98055e070e015782748055e0b9a015782f78055e0bf2015781c58055e0936015781c48055e085a0157834a8055e07020157818b8055e04b60157830b8055e15b6015780d78055e030a015782ec8055e0802015781e68055e075e015781f18055e0ac2015782e08055e01960157820b8055e0c06015782fd8055e0bb6015782f98055e0bd2015785918055e0bc2015783088055e10760157803c8055e0336015780238055e0e8a0157857f8055e06f606ba80aac011402ab038b00aac126c02ab046700aac0e1c02ab038f00aac018402ab) (ReplayFast.packedGroup 2 0x22c137c008b038b0022c119c008b049b0022c0e1c008b038f0022c0184008b0a4f0022c1494008b0a690022c1484008b03490022c150c008b00010022c13e4008b07cb0022c189c008b004500aac141402ab015500abc2c9402af068100abc149c02af024b00abc090402af01fb00abc081402af049700abc1efc02af))))
def a6 : List (Nat × Nat) := [(34,0x3a086cc34a0f106082f8160081), (35,0x1c0cc441a509703f81c803e01780b402200e), (62,0x4001fa0f407883701780ad), (109,0xd986942000ff07c83c41c80e006082f81600ad), (116,0x6942000fd07c83c41820be05982c015a0a1), (122,0x6cc34a10007f83e01e20e406e02f81780b905802a013008c), (125,0x1b30d284001fe0f8078839017c0bc05802a0142040), (130,0xd986942000ff07c03c41c80be05e82e01600a904e0258110040)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4e10001c097c000705f70001c2c94000706810001c031c0007060b0001c0d6c0007083b0001c000c028b001d00a2c00dc028b063300a2c051410b500e182b080386082e00e182fd803860be600e182b580386071600e1826f80386093600e183658038609d200e182e6803860bde00e182fc80386071200e18216803860bd200e182f0803860c2200e183e1803860b8200e18545803860b7e00e1823380386071e00e18527803860a4a00e1853480386164600e182908038615ca00e181a48038609f200e1827e803860f3a00e18462803860baa00e180b48038609c200e1812f80386040e00e182fb80386164a00e18340803860d7600e18293803860c1600e1833d8038606b600e181a58038608da00e1824680386000600e1800e8038601d200e1806d803860b7a00e18345803860dea00e1848b80386095e00e1816480386098a00e184eb803860d1e00e183028038606da00e18070818da02d308c500b4c0e2c02d3049b00b4c119c02d304df00b4c1e7402d304fd00b4c158402d3041700b4c17ec02d305f300b4c15ac02d306cb00b4c0e3c02d30a4f00b4c149402d30a6900b4c13a402d305cd00b4c17bc02d305f900b4c0e2402d3042d00b4c17a402d305e100b4c184402d307c300b4c170402d3084300b4c2a2c02d305bf00b4c2c8c02d3052100b4c2b9402d3034900b4c150c02d304f900b4c16cc02d305f100b4c058c02d30b2500b4c1a0402d3060b00b4c0d6c02d3024500b4c08cc02d3023700b4c08d402d3000300b4c03ec02d306bb00b4c1c4c02d3066100b4c082402d3021900b4c082c02d3046f00b4c16ec02d302f900b4c29ec02d3050f00b4c00bc02d3070100b4c17fc02d3060500b4c047c02d3001f00b4c18cc09cd016381c58058e09360163827e8058e09be016383658058e08ce016381c78058e149e016382a18058e09f2016381458058e04d20163810b8058e0442016383c18058e122e0163835d8058e05f20163817a8058e0476016380fa8058e05220163835181b420287004500a1c15040287000100a1c137c028704e900a1c1734028705ef00a1c17e40287038b00a1c126c0287038900a1c10b40287041900a1c15840287041700a1c17ec028705f300a1c17a4028705e100a1c1844028707c300a1c17040287060300a1c176c02870a8b00a1c16fc0287006100a1c119c0287038700a1c0e3c02870a4f00a1c149402870a6900a1c2c8c0287052100a1c2b940287034900a1c150c028704f900a1c0d340287050500a1c1fdc0287001700a1c0d7c0287049500a1c0a2c0287052700a1c18340287048300a1c11f40287001300a1c03e4028704e100a1c1bc4028705f100a1c00a40287014300b1c2bfc02c704fd00b1c206c02c708c500b1c07b402c7071300b1c1e9402c7055f00b1c175402c7077b00b1c162c02c706b100b1c1aec02c7046500b1c0b2c02c702e900b1c16ac02c706c500b1c041402c7034f00b1c195402c708e500b1c16ec02c7066900b1c165402c70a1300b1c0dbc02c700f3031f4050e07160143824d8050e0712014382168050e09be014382748050e0ac20143820b8050e0bf6014382f98050e0bd2014382f08050e0c22014383068050e0052014382e68050e0bde014382fc8050e0f86014382e08050e1086014380608050e15520143841d8050e006e0143831c8050e0286085a807cc0e2c01f3049b007cc119c01f3038f007cc293c01f304df007cc125401f30527007cc11f401f30483007cc13e401f3028b007cc1e0c01f3035f007cc158401f30417007cc17ec01f305f3007cc0d3401f307f7007cc149401f30a69007cc13a401f305cd007cc17bc01f305f9007cc0e2401f3042d007cc17a401f305e1007cc184401f307c3007cc170401f30843007cc2c8c01f30521007cc2b9401f30349007cc16cc01f305f7007cc098c01f30253007cc095401f30161007cc245c01f304eb007cc041401f300f900b1c0b4402c707a700b1c17fc02c70b1900b1c044c02c700c700b1c2aa402c7083b00b1c00dc11ed00f98534803e602c200f982b0803e6082e00f982fd803e60be600f981a6803e60fee00f981c5803e6093600f981c4803e6085a00f9826f803e609d200f982f4803e60bc200f98308803e60c1a00f98009803e60a0a00f982e6803e60bde00f982fc803e60f8600f982e0803e6108600f98545803e60b7e00f98591803e60a8600f98233803e60d5e00f9817c803e605e600f9814e803e606d200f9832d803e60d7a00f98578803e6099a00f98098803e601f20163857f8058e118a016380f78058e0cc2016382de8058e13de016380118058e1426016380158058e0c7204e6807cc031c01f30b1d007cc00dc1075001782a08005e0832001782b08005e082e001782fd8005e0be6001781a68005e0fee001782828005e11320017826f8005e09d2001782e68005e0bde001782fc8005e07160017824d8005e0712001782168005e0bd2001782f08005e0c22001783e18005e0b82001783018005e0c2a001782ed8005e08ce001781c78005e149e001782908005e15ca001782928005e14d2001781a48005e0a860017827c8005e164a001783408005e0a4e001781258005e0482001780fd8005e040a0017824b8005e091a001784038005e0b66001782fb8005e02c20017817c8005e05e6001780ab8005e06f20017816a8005e05b2001781b48005e0d2a0017830f8005e15e2001784e78005e04b60017800b803e6142600f9857d803e60d7600f98077803e60e3200f9857e803e601f201638554823ea02c3056100b0c105c02c305fb00b0c17cc02c304df00b0c13a402c305cd00b0c17bc02c305f900b0c0e2c02c3049b00b0c0e2402c3042d00b0c0dec02c3050100b0c13f402c305d500b0c2bf402c3010d00b0c031c02c30aa904b44055e05f2015781798055e053a0157835e8055e099e0157826581bd202ab038f00aac150c02ab038b00aac126c02ab04df00aac140c02ab02f900aac0bcc02ab029d00aac1af402ab04af00aac28f41471) (ReplayFast.packedGroup 3 0x381a48000e0a4a000382908000e14d2000380228000e0a820003820c8000e0ac20003820b8000e0bf6000382f98000e1132000382f48000e15ca000385918000e0bc2000383088000e0f86000382e08000e0c06000382ed8000e0c2a000384218000e0286000383658000e0ad6000380708000e15fa000380428000e0006014582f88051601820145841d8051610960145844380516006e014582ea8051610420145842d80516146e0145852b82b7a000700850001c137c000704e90001c1734000705ef0001c17e40007038b0001c126c000703890001c10b4000705610001c105c000705fb0001c17cc000705e90001c1784000706110001c1f0c000705c10001c210c000704f90001c0e1c0007))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x42d0022c137c008b04e90022c17a4008b05e10022c1844008b00850022c150c008b04670022c210c008b08870022c20ec008b037b0022c00dc008b0a530022c0da410b5000382a18000e0002000381c38000e09be000382748000e0b9a000382f78000e0bf2000381c58000e0936000382338000e0712000382168000e071e000380308000e149e) (ReplayFast.packedGroup 0 0x22c0e2c008b049b0022c0e24008b))))
def a7 : List (Nat × Nat) := [(1,0x6cc34a0f106082f8160081), (11,0x3a006cc34a10007883901c00c105f02f01600a9), (34,0x6ee362988834a10007a83c41c80c103080f805e029010007c02200e), (112,0x6ee0d986942000f107203801820be05802bc150061), (124,0xddc1b30d284001e20e4070030417c0bd05b02c0152061), (170,0x1b30d284001fe0fc07c03c41d00e405f02ec1600ac), (171,0x10007e03c41dc0e807202f81780bb05802b0134070), (176,0xddc1a507883bc1c806101b808003e011), (177,0xd986942000f1072030417c0bd05b82c015e0a8)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x30005c2bbc001704df0005c126c001706cb0005c119c001705b70005c150c001703870005c140c00170a530005c0da400170a370005c0e24001705b90005c113c0017043b0005c0004001707cb0005c188c0017042d0005c2ba4001703490005c1494001705210005c29a4001709430005c05dc001700330005c002c00b30ae5002cc0ea400b305c9002cc0ebc00b303a7002cc0eac00b305f3002cc030400b3013b002cc17ec00b30417002cc158400b30927002cc106400b300ff002cc2afc1621003381c5800ce15de0033826f800ce093600338365800ce06a2003381c4800ce0b7200338227800ce0876003383e5800ce0c4600338216800ce143e003382f3800ce0ad6003381e2800ce077e003381e0800ce078600338308800ce0be60033809d800ce0182003382ef800ce0bf6003382df800ce082e003382b0800ce15960033820c800ce01fe0033855f81ff2001700030005c0e1c001700010005c2bbc001705b70005c16e40017038b0005c137c0017049b0005c1b2c001701770005c22b4001704670005c1494001709430005c29a400170a370005c0e240017044f0005c10ec0017000b0019c00dc006700590019c17ec006704170019c174c006707cf0019405de071601778233805de09be01778290805de0936017782a1805de0a0601778529805de146e0177827c805de07120177812f805de164a01778293805de091a017780ba805de055a01778586805de05b60177810c805de0a3e017782c0805de146a017781c8816c202eb049300bac16ac02eb06c500bac0a7402eb0177017c4016607160059824d801660712005982168016609be00598274801660be6005982f4801660bc2005983088016615fa00598233801660a4a00598534801660692005982e6801660bde005982fc801660b8200598000801660be2005980a0801660182005982ec80166107a03f88005c2bbc001704df0005c0e2c001704670005c1494001709430005c0d240017049b0005c16dc001705430005c140c00170a530005c0da4001703890005c10b400170a1f0005c1794001706130005c002c00b3085b002cc05b40be5000b85778002e09be000b81c58002e08ce000b82928002e1286000b85348002e0a42000b81a48002e0936000b83658002e0b6e000b82a18002e0a06000b85298002e06d2000b851b8002e0712000b82dc8002e089e000b821d8002e09f2000b82168002e09d2000b80428002e0012000b80298002e0aa2000b857f8002e07ae000b82f68002e07aa000b839b8002e0b7e000b82f98002e0bc2000b809d8002e0676000b80ba8002e0bf6000b83088002e0b56000b83628002e0ba2000b820b8002e053a000b817c8002e02ee000b82938002e0c1a000b85928002e00160059812f801660b760059828a80166115a005982328016601ba0059802c805e60c52003280bbc125402ef049700bbc1a4402ef06db00bbc165402ef031100bbc282c02ef09d500bbc1a7c0a3d017581c5805d60936017581c4805d6085a0175826f805d609d2017582f6805d60bc201758308805d60676017582a8805d60b7e01758233805d60a4a01758290805d6146e0175832f805d60a86017582c8805d60a0601758156805d6052201758586805d607a6017582ae805d605b60175810c805d605ae0175800a805d6001e0175828f805d60c1a017582dd805d605fe01758246805d60dfa017584f28283202db036900b6c1cd402db090b00b6c001c02db05fd00b6c0ab40ba1016980d7805a6035607d4802cc0d0400b3038b002cc137c00b3049b002cc1b2c00b30467002cc149400b30a69002cc0e2400b3042d002cc2ba400b30521002cc21c400b30349002cc150c00b30a1f002cc179400b30613002cc164400b30369002cc031400b305cf002cc008c00b30145002cc001c00b3005900b4c174402d3090b00b4c0ab40bf90145839b805160e6a01458042805160aa201458440805160b7e0145800581452018b04df0062c0e2c018b049b0062c150c018b06cb0062c119c018b05910062c140c018b0a350062c147c018b02db0062c0be4018b02910062c1b44018b04b90062c12f40d59003383e5800ce0ac20033820c800ce0a8200338313800ce07160033826f800ce093600338365800ce08ce00338292800ce14d2003381c4800ce085a00338574800ce0a4200338438800ce0692003382a1800ce143e003382f2800ce0c26003380a2800ce0bea0033800f800ce018a00338019805a6017e0169830b805a609ce016982e7805a60a06016982c8805a606820169851a805a60a3e0169816d805a605f201698148805a60da20169825c805a6097a06ac800fc1cec003f072d000fc249c003f0029000fc00c4003f05bf000fc234c003f001f027a405160ac20145820c8051609be014581c58051608ce014582928051614d2014581c480516085a0145824d8051615d2014582908051610e2014581a4805160f96014583118051609d201458545805160bd20145857e805160b7e014582f080516010a0145830880516159601458063805160aea014580608051615c20145851b8051607d20145842480516157e0145807e82c42028304df00a0c0e2c0283046700a0c149402830a6900a0c0e240283042d00a0c126c02830ae900a0c14840283087100a0c0d24028304e900a0c1734028305ef00a0c17e4028305c100a0c0e1c028307cb00a0c188c028305f300a0c17c4028305e900a0c2b9402830afd00a0c15ac028300c100a0c17840283061100a0c01140283041900a0c050c0283014100a2c2954028b0abf00a2c2b5c028b0a3700a2c1754028b09470565405060a86014181c38050609be01418274805060b9a014182f7805060bf2014181c5805060936014182338050606d2014180868050602820145852980516159601458280817520287008500a1c0e240287042d00a1c13a40287038b00a1c126c02870a8b00a1c16fc0287054300a1c119c028704df00a1c00dc0287082d00a1c216c0287037b00a1c0da414a5) (ReplayFast.packedGroup 3 0x338577800ce149600338290800ce09360033851b800ce0a06003382db800ce0a860033827c800ce090a00338243800ce09060033823e800ce164a00338019801660a3e005981318016606460059818f8016610b2005984568016605f20059835c801660596005980fe80166094a00598377819ba0067038b0019c126c006704670019c137c006705430019c140c00670a530019c0b3c00670a350019c1594006702f90019c1abc006702ff0019c2b24006706570019c1b140067047304074002e0006000b82db8002e15de000b827c8002e070e000b81c58002e0936000b82338002e09be000b83658002e00160033833f800ce0dc200338133800ce04d200338293800ce049a051e8005c0e2c0017))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4f90005c0e1c0017038b0005c126c001704670005c137c001705030005c002c00b30033002cc149c00b30691002cc092c00b302410590400ce071600338233800ce09be) (ReplayFast.packedGroup 0 0x598409801660cd60059824f8203a001700030005c16dc00170aef0005c00040017))))
def a8 : List (Nat × Nat) := [(5,0xd283fc1e20c105f02c015c081), (15,0xd625a808f01780a803e01d808003e00e), (25,0xd906942000ff07883801820be05802b8152099), (44,0x7f03e01ee0e8072032416c088), (98,0x1a508003fc1ea0f1072030417c0b705902c0150096), (160,0x197834a0f507883901820be05d02b81500a104081900c2054), (161,0xc441a508f84001ea0f1072030407c02f014808002200e), (162,0x1a508802d815c050014808003e0170088038010006), (180,0xe820f504081fc0ea061), (182,0xcbe5a808803c41a2030014808002200e), (186,0x2000f507883b81c80e006883381900be05a02c015a0a104e82400e0040), (187,0x34a10007f83d41e20e4070030417c0bb05802b4142075)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x12583a3804960c2e012584b7804960c4e061e8040c150c0103038b0040c126c010304170040c17ec010305f30040c2b940103056b0040c12d4010304df0040c1b2c010300010040c13e4010303870040c13a4010305cd0040c17bc010305f90040c119c010303890040c10b4010302670040c097c010302210040c149c010302f90040c090c0103037b0040c1404010304fd0040c2024010305d50040c2bf4010303490040c1494010301410040c26cc010300850040c253414d1007181c5801c60936007181c4801c6085a0071826f801c609d2007183e5801c6000200718060801c60ac20071820b801c60bf6007182f9801c60bd2007182f0801c60c22007182e6801c60bde007182fc801c60876007182e0801c6096a0071827c801c6070e00718233801c6069a00718120801c60fee00718063801c615ca00718038802060eda0081800180206149600818340802060f060081834880206069200818292802060a4e008185348020609060081823e8020615ba00818591802060196008183578020603e2008180f68020603e6008182728020615fa00818276802060102012580798049606d20125847d80496006e0125841d804960aea012581318049604220125828f804960aca0125811d804960606012584ef8049613fa06888079c137c01e7038b0079c119c01e704b50079c1db401e705430079c126c01e70a530079c132405e100cb81208032e071600cb825a8032e09be00cb81678032e03fa00cb828f8032e0dde00cb8131822b2018f04f90063c0e2c018f04670063c137c018f05210063c08b40dc10013826f8004e09d2001382e68004e0f96001380008004e0182001382b08004e082e001382fd8004e0bee001382f98004e069a001383fb8004e07160013824d8004e0712001382168004e0bd2001382f08004e0c22001385458004e0b7e001382f78004e0bf20013821d8004e0b820013825a8004e09f2001381c38004e08ce001385728004e00e2001382a18004e0eda001380098031e149600c783488031e14a600c781a48031e0a4a00c783068031e06f600c782808031e09fa00c785348031e10de00c784878031e15fa00c780408031e018e00cb83fa8032e00f2081c8038c0e2c00e3049b0038c0e2400e3042d0038c137c00e304e90038c1f2c00e300c10038c158400e304170038c17ec00e305f30038c17a400e305e10038c184400e305cd0038c17bc00e305f90038c10ec00e305c10038c180c00e3086b0038c262c00e300710065c26940197087b0065c15040bb5001381b48004e07160013824d8004e0f96001380008004e0182001382b08004e082e001382fd8004e0be6001385728004e09be001382748004e0b9a001382fb8004e069a001383fb8004e0712001382168004e0bd2001382f08004e0c22001385458004e0b7e001382f78004e0bf20013821d8004e0b820013825a8004e09f2001381c38004e08ce001383b68004e1496001383488004e0692001382928004e0a4e001383068004e14d2001380098032e15ba00cb85918032e030a00cb857f8032e0f3a00cb84628032e0baa00cb8065803ce103a00f380c9803ce006e00f3807f803ce01e607368065c0e2c019704b50065c126c019707cb0065c0004019700c10065c1584019704170065c17ec019705f30065c137c019704e90065c1734019705ef0065c17e40197043b0065c1704019703890065c10b401970a8b0065c16fc019705e90065c1784019706110065c0d34019707f70065c17dc01970ae50065c0da4019704670065c0e1c0197076d0065c292c019703490065c13e4019706910065c1834019705250065c29a401970add0065c2c8c019701850065c2bfc019708c50065c13f4019705270065c120c019707830065c150c0197044f0065c180c019706150065c181c019706250065c02fc019700cb0092c0fb4024b040b0092c0494032b07a700cac2054032b02f900cac0a740d8900f381c4803ce085a00f38274803ce071600f3824d803ce0ac200f3820b803ce0bf600f382f9803ce151600f382df803ce09be00f382e6803ce0bde00f38233803ce0e9600f383a3803ce083a00f382de803ce0a2a00f38236803ce01e6019583bd8065611920195806c817fa032704df00c9c13a4032705cd00c9c17bc032705f900c9c1f2c0327000100c9c03040327056100c9c0e2c032704b500c9c2314032705d500c9c10ec032705c100c9c119c0327038700c9c1db403270a4b00c9c149403270a6900c9c2b74032704f900c9c1a440327052700c9c120c0327034900c9c180c0327038900c9c113c0327062300c9c064c032b05db00cac28c40815019381c48064e089e019381c58064e096a0193826f8064e09d2019382e68064e0bde019382fc8064e0876019382e08064e0c060193830a8064e0326019580b4820620327038b00c9c12d40327049b00c9c13f40327046700c9c137c0327038700c9c1a440327052700c9c1e0c032704e900c9c17340327056100c9c105c032705fb00c9c17dc0327038900c9c10b4032705f300c9c2a2c032705bf00c9c1f2c0327060700c9c18940327061700c9c189c0327012500c9c0b3c0327081500c9c1abc0327081701f84049609be01258274804960b9a012582b080496082e012582fd804960bee012581c580496096a012581c3804960a3e0125830d80496024a0b2680c2c0204030b00c700c2c23ec030b0037040e405e60ac20179820b805e60bf6017982f9805e607160179824d805e608ce0179826f805e60712017980f5805e6045e01798525805e60a4201798572805e6085a0179857e805e6155201798292805e614d201798574805e610e201798274805e60bd2017982f0805e60c2201798545805e60b7e017981a6805e60fee017981a4805e60a860179827c805e60b9a017981a3805e60d2201798120805e60bee01798063805e60ace0179841d805e60f760179801b805e606f60179842d805e606d20a528060c1064018305d90060c1504018306270060c05a40c2d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x38b0025c126c009705610025c105c009705fb0025c17cc00970ae50025c15ac009704df0025c13a4009705cd0025c17bc009702910025c17fc009700070025c0b94009702e90025c0ddc009703690025c150c009704b50025c1b2c009703890025c10b4009705e90025c1784009706110025c2a2c009705bf0025c13e4009704670025c19fc00970b250025c1a04009703490025c1494009705270025c0d6c009702450025c29a4009704930025c125c009701750025c147c009706d10025c2b7400970b230025c1b6c00970a590025c1a7c009704b90025c12f400970afd0025c0214009709370025c00dc0097005f0025c20ec009707690025c15d40097004b0066c096c019b09cf0066c16f4019b01df0356402060a86008181c5802060936008183e580206000200818060802060ac20081820b802060bf6008182f98020615ca00818038802060ad60081825a8020609be00818365802060712008182168020609d2008182f4802060bc200818308802061516008182df80206089e008182e6802060bde008182fc802060876008182e0802060c060081830a8020609f2008181c38020608ce00818040803360cfe00cd8592803360d0200cd81a4803360a4a00cd829380336048a00cd853480336092600cd828f8033615ba00cd85918033605b600cd817c803360db600cd81bd803360a0200cd827e8033609aa00cd82ea8033615fa00cd804280336126e00cd84438033601fa00cd8066804960e96) (ReplayFast.packedGroup 0 0x97))))
def a9 : List (Nat × Nat) := [(9,0x6941fc0f506082f81700b60548240102075), (37,0x6ee36286942000fe07a83c41d20e0068830417c0bc05b82c0150090), (56,0x1a507f03d41820be05b82a4102075), (64,0x1a507f03d41e20e806082f816e0b004802040ea050), (96,0x1bbc1fc0f507002040ea072), (99,0x6942000c105f02e0152091), (101,0x6c834a0f507883a41820be05e82dc152096), (121,0xd284001ea0f107583a01a00c1), (188,0x3771b1434a10007a83c41820be05702a413a05e)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14184f981a7a024b053b0092c0e2c024b04f90092c2024024b00bf0092c24f4024b04b50092c119c024b04df0092c254c024b07d70092c219c024b030d0092c0934024b06990092c149c024b04d10092c160c024b09db0092c27e40d3500bf81c5802fe096a00bf824d802fe09be00bf842c802fe0d6e00bf81868147a002703870009c0204002703490009c262c002703870009c020400270013005fc0e2c017f04b5005fc0004017f049b005fc119c017f04df005fc150c017f0503005fc002c017f0a53005fc1e74017f00bf0092c15dc024b00cd0092c1414024b0a330092c13b4024b020b0092c1aec024b034b0092c11b40d1500cd81c580336096a00cd824d8033608ce00cd826f803360a8600cd82818033614a600cd804080336017e00cd82bb80336052200cd82d580336146e00cd803880336161a00cd836580336010a00cd81678033603fa00cd83d3803360a3e00cd835d803360caa00cd81928033611ca05948040c0e2c010304b50040c126c010304670040c137c01030a4b0040c02040d9500bf81c5802fe093600bf8233802fe09be00bf825a802fe0a8600bf8281802fe14a600bf8038802fe146e00bf814e802fe0d8a00bf8174802fe09f200bf805f803360a0a00cd816d80336043200cd8110803360a3e00cd835d803360d0200cd818980336123200cd846f8203a017f038b005fc126c017f04b5005fc140c017f04df005fc1b2c017f0085005fc1254017f0323005fc1bc4017f051f005fc21941259008581c58021609360085825a802160a060085827c8021608ce0085826f80216164a00858340802160a4e0085812582c82002703870009c01c40027038b0009c12d4002700010009c137c002704e90009c1734002705ef0009c17e40027049b0009c119c002707cb0009c0e24002700850009c1b2c00270a4b0009c0d24002705250009c262c00270a690009c150c002700030009c16e40027043b0009c03040027077d0009c004c017f05c1005fc1214017f028b005fc092c017f01fb005fc2b74017f0527005fc147c017f0179005fc1234017f04fd005fc1e74017f06bb005fc1434017f0477005fc0d3c017f031b005fc0b54017f06e9036440216070e008580388021607160085825a8021600020085827c8021609be00858274802160b9a008582f7802160bf20085824d8021608ce008581c480216085a008583e58021606a200858282802160102008581a4802160a4a008584c58021614d2008582a1802160006008582dc80216087600858060802160efa008582e0802160ac20085856e80216082e008582fd802160be6008582fb80216010a00bf8545802fe15ca00bf83fb802fe164600bf8592802fe0d0200bf82df802fe0a4e00bf833d802fe091a00bf8188802fe062600bf8066802fe14a600bf817c802fe043200bf82c0802fe0be200bf805f804961222012580a18049615fe01258462804960d76012580ba8049612320125846f8203a019b038b0066c126c019b03890066c10b4019b04df0066c13a4019b05610066c105c019b05fb0066c17cc019b05e90066c1784019b06110066c29a4019b0add0066c262c019b037b0066c13f4019b01610066c2bf4019b040b0066c266c110d00858040802160692008584c58021607160085825a802160be60085826f8021608ce008582928021614d200858591802160a86008581a8802160fee00858282802160936008580388021615ca008581c480216085a00858274802161516008582df802160b9a008582fb8021604be0085810b802160442008582f880216017e008584888021602860085857f8021609fa008583ce802160d760085817c8021606960085823680216097a068a8040c0e2c010304b50040c13e4010304670040c137c0103067f0040c1b84010302670040c09a4010305270040c09340a3d007181c5801c6096a0071827c801c6093600718233801c609be00718290801c610c600718370801c6149600718365801c604ce00718134801c60a4e007181268147a0097038b0025c12d4009704f90025c0e1c0097049b0025c119c009704df0025c01c4009706cb0025c012c010305210040c218c010308330040c1b84010302670040c090c0a4d004b81c58012e0936004b81c48012e085a004b826f8012e09d2004b83e58012e0002004b80608012e0ac2004b820b8012e0bf6004b82f98012e0bd2004b82f08012e0c22004b82e68012e0bde004b82fc8012e0876004b82e08012e0c06004b825a8012e08ce004b8025802060eda00818435802061316008184d2802060bb6008182058020610f605408025c0e2c009704b50025c137c0097049b0025c01c4009706cb0025c0e240097042d0025c13a4009707cb0025c0004009700c10025c1584009704170025c17ec009705f30025c17a4009705e10025c18440097004b0040c262c010303490040c26940103087502054012e0716004b824d8012e0f96004b80008012e0182004b82b08012e082e004b82fd8012e0be6004b85728012e096a004b826f8012e00e2004b83658012e070e004b82748012e0b9a004b82f78012e0bf2004b82338012e0a86004b80018012e009600818529802060a02008182ea80206010a008180408033605e200cd80848033605ba0af08042c0e2c010b04b50042c13e4010b049b0042c119c010b04df0042c12dc010b02e30042c13b4010b04d50042c017c010b067f0042c2c94010b06db0042c124c0a4d005f81c58017e096a005f827c8017e08ce005f826f8017e04ce005f81348017e04be005f82938017e0a3e005f84568017e0486005f81848017e0dd6005f823e82022009700030025c0e2c009704b50025c137c0097049b0025c01c4009706cb0025c13a4009705cd0025c17bc009705f90025c10ec009705c10025c1f2c009700010025c0304009704f90025c0e1c009704670025c0da4009700810025c012c00bf0267002fc09a400bf025f002fc149c00bf051f002fc22b400bf0243002fc0c2400bf06eb002fc11f41011) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x38b00b0c13e40fe5014381c58050e09360143825a8050e09be0143828f8050e10b2014382818050e10d6014382848050e100e014382338050e0f2e014383f48050e09f2014380408050e0fe6014383b78050e03f2014381008050e115a014381358050e064a0143818f8050e0a4e0143834c8050e097e014382768050e09a6014380a08050e13de014383378050e03d206ee80a0c074c0283049f0354404960a760125849e8049609be012581c58049608ce0125825a804960eda012584c58049606920125827c804960a0a0125810f80496042a0125810d80496043a0125840480496024a0141828f805060cf60141828e8050610160141823c8050608fe0141835a8050608ea014184f68050613ba) (ReplayFast.packedGroup 2 0xc7826f8031e071600c7825a8031e0a3e00c781c18031e0a3a00c781c38031e093600c7842c8031e0a0600c784358031e131600c780a18031e14d200c78063805e60b4a0179801f800ea018f03870063c0004018f00c704e0400ee0712003b8227800ee0876003b83e5800ee09d2003b80dd800ee00760179832581d8a02c3))))
def a10 : List (Nat × Nat) := [(9,0x6941ea0c105f02d8160081), (29,0x1a504081f00ea071020808403e018), (37,0xd283f81ea0c105f02dc102075), (47,0x3641a508003d41d20c105f02f416e0ad), (56,0x6942000f506082f8160091), (64,0x6942000f506082f81600a0), (66,0xd284001fe0f507883801820be05e02d81600a9), (95,0xd284001fe0f5077037817c0b9), (99,0x34a0ff07c03d41bc0be05c02a4140081), (102,0xd284001fe0f507883801820be05b02c015e0ac), (146,0x34a10007f83d41820be05b02c415a09f), (160,0x3dc1ae0b8050027c132088), (161,0x6942000ff07c03d41bc0be05c02a414009f), (176,0x6941fe0fd06082ec1520a0)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1a183e5806860c4601a181c580686093601a18233806860f1e01a182ce8068606e201a18299806860e5201a182ea80686021201a185788068605ba01a1817880686096e01a18166806860c3a01a180bd81efa032b038b00cac25dc032b04df00cac126c032b06cb00cac262c032b02dd00cac0ab4032b038900cac10b4032b04e900cac2a2c032b05bf00cac15ac032b051900cac20b4032b0aa900cac0cfc032b089900cac1734032b05ef00cac17e4032b05e900cac1784032b061100cac1f0c032b05c100cac180c032b061500cac150c032b046700cac1f2c032b0a2900cac0dc4032b053300cac221c032b073b00cac1cb4032b041900cac1764032b0ae700cac1504032b019d00cac189c032b061700cac06540343076d00d0c0bd403430a4700d0c0e1c0343033100d0c0cbc034309a102db406560b4a019580d981f92025b038b0096c126c025b03890096c10b4025b04df0096c13a4025b05e90096c1784025b06110096c1f0c025b0a8b0096c16fc025b08990096c25dc025b07cb0096c1584025b04190096c1504025b0ad70096c189c025b082d0096c185c025b08f905654043e09be010f82748043e0b9a010f82f78043e0716010f824d8043e15e2010f8087817fa01ff02a7007fc220c01ff032d007fc0e2c01ff0977007fc240c01ff049b007fc119c01ff0a93007fc140401ff0a29007fc0b6401ff02c3057b4019614d2006582a0801960832006582d28019607160065824d801960ac20065820b801960bf6006582f98019615ca0065841c8019601fe006581c480196085a00658274801961516006582df8019608ce0065826f8019606860065829380196058a006581328019613160065834f8019605b60065816a801960d96006581a6801960c3e006584ad80196006e006584128019610de00658153801960f92006582468019600ca012d82808225a00cb02a70032c2b6400cb038b0032c137c00cb049b0032c1b2c00cb034d0032c1fdc00cb04670032c0e2400cb042d0032c296400cb0afd0032c0194025b06f50096c11dc0d8d00ff81c4803fe085a00ff8274803fe071600ff824d803fe0ac200ff820b803fe0bf600ff82f9803fe151600ff82df803fe15ca00ff826f803fe0b9a00ff82f7803fe0bf200ff8574803fe06e200ff8299803fe10da00ff82ea803fe10b600ff801b8208a01bb0627006ec2ad40c2d00a581a780296071600a5824d8029609da00a5826f802960d9600a581658029603e600a582338029609ca00a58363802960eee00a582cd8029608d206ae8051c0e2c0147049b0051c119c014704df0051c140c014703170051c09f4014708590051c1ae401470a730051c0c1c014704a50051c13b4014709e70051c0b54014706fb0051c1a7c014702110051c0834014702650051c0944014704e50051c1b2c014705270051c07c4014701d50051c091c0ddd007f81ae801fe0716007f824d801fe096a007f8281801fe14d2007f82d2801fe0f96007f8311801fe08ce007f826f801fe0ac2007f820c801fe0bb2007f8294801fe10b2007f8346801fe06b2007f811f801fe0e16007f8581801fe14fa007f81c0801fe063a007f81b5801fe1422007f8276801fe0c42007f8018801fe00fe00a381a38028e0a4e00a3815d8028e03ae00a384268028e0d4e00a382638028e090a06ec803fc0e2400ff042d003fc0e2c00ff049b003fc137c00ff0ae9003fc21c400ff0a1f003fc179400ff0613003fc13a400ff0567003fc13d400ff0649003fc191c00ff0611003fc171c00ff06ab003fc178400ff0a2f003fc17b400ff0069003fc1cf400ff00a1003fc028c00ff0739003fc1d5400ff0423036e401ae0716006b824d801ae096a006b8281801ae070a006b82a1801ae0b4a006b81c4801ae09be006b828e801ae089e006b821d801ae0a3e006b8216801ae143e006b82f2801ae0c26006b8574801ae08ce006b83e5801ae09d2006b83bb801ae0b1e006b81b4801ae00fe006b80c2801ae0be6006b82fd801ae082e006b82b0801ae0bb2006b8294801ae0f22006b8516801ae054e006b8159801ae10b2006b82fa801ae0bfa006b8436801ae0ba6006b82e8801ae050a006b83e7801ae0b9e006b800f801ae01fe006b84a7801ae0326006b8075801ae0ed6006b822a801ae01ba006b8008801ae0062006b8328801ae0c9a006b827a801ae00d600a5819c802960b8e00a58007818b2002309ff0008c0e240023042d0008c1f2c002303470008c0294002300290008c04b4002306390008c28540023001100cac117409ed019383e78064e1422019384698064e01b20193801281902030b038b00c2c12d4030b04df00c2c147c030b05a500c2c126c030b050300c2c01fc030b054300c2c119c030b077700c2c163c030b036900c2c0e24030b042d00c2c13a4030b0a8b00c2c17a4030b0ae500c2c2a3c030b083900c2c16fc030b034700c2c1464030b052700c2c216c030b003700c2c033c030b075700c2c0294030b00ab00c2c10ac030b05cb00c2c1e1c030b073900c2c1414030b02db00c2c0dc4030b034100c2c0be4030b085900c2c0a44030b06d100c2c0a04030b04bb00c2c12e4030b03eb00c2c2c0c030b02bb03cc401fe0716007f824d801fe06c2007f8058801fe016a007f842c801fe0a52007f81f5801fe10aa03e2801fc0e2c007f04b5001fc201c007f0ac7001fc137c007f04e9001fc1734007f05ef001fc17e4007f051d001fc10ec007f05c1001fc180c007f0ad3001fc147c007f0383001fc00fc00ff0387003fc0e2400ff044f003fc185400ff049b003fc119c00ff042d003fc1f2c00ff0513003fc0adc00ff0771003fc298400ff0ad1003fc168400ff079f003fc20d400ff0ab9003fc2aec00ff0371003fc0cf400ff0ac5003fc05e400ff0ab5003fc06c400ff03d9003fc0f1c00ff0505003fc0f3c00ff007f0442405e61572017983e5805e60c2e017981ed805e6079201798313805e60a0a017981e8805e600fe0884801fc21ac007f098b001fc00fc0075) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5bf00cac1464032b056b00cac04b4032b041700cac17ec032b097700cac262c032b050100ca406a6071201a98216806a609d201a981c5806a6093601a98545806a60b7e01a9828c806a60ad601a98096806a6082e01a982fd806a612ee01a984c5806a609be01a982e6806a60bde01a982fc806a6021a01a98089806a6022201a982ea806a60bfe01a98578806a60a02019480d0c105c0343097700d0c150c034304df00d0c13a4034305cd00d0c17bc034305f900d0c0e2c0343049b00d0c119c0343052300d0c0ccc034301a100d4c17fc0353010f00d4c042c03530a5702ea4068606d201a182a080686082e01a1844c8068612ee01a182a18068609be01a18274806860b9a01a182f7806860bf2) (ReplayFast.packedGroup 2 0xd3c137c034f038b00d3c119c034f052300d3c126c034f07bf00d3c2944034f01a703e0406b6071201ad8216806b609d201ad81c5806b6093601ad8545806b60b7e01ad844c806b612ee01ad84c5806b6070e01ad819982af2032b038900cac10b4032b04e900cac0e2c032b049b00cac2a2c032b))))
def a11 : List (Nat × Nat) := [(8,0x69423e06f03301900bc05b026812808203b010007c03a006), (31,0x1a507f03e01ea091040810404001f), (50,0x1d00e2e6c50d906942000fe07e83e81c80e106002ec13c09002800f8040019), (53,0xd284001fe0f807a83c41800af04801d80c005801c008003e018), (63,0x1ac434a10007f83f41ea0f106002c815c09e04801900c005401f00ec040018), (81,0xd284001fe0fd07883901760b7), (82,0x6941e20ee075039017c0b805b82b015608a), (110,0x1d041fc0f504081d40e4041), (127,0x31106941fa0f1070837819e0cd), (135,0xd381a506603200a2011), (150,0x1ac4c441a507f00f805e029010007c02200e), (188,0x6c50d283f81c80ae03f01b80bc041014008003e00e), (194,0x188834a10007f83e01ea0f106002bc12006001c008003e018), (201,0xd6211f03b01680b0054027812406e01f), (202,0x6220d283f819e0cd06482a00dc03e017808003e011), (208,0x3819ac0c441a50bf03c41c20c105802b410007f037014407c011), (211,0x1d0434a0f807883901c20d006082b410207f), (212,0x31106941fc0a803701840a203e017808003e011), (214,0x70331106942020e1037017807c030017808003e00e)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa8b0003c16fc000f08990003c1f2c000f06230003c17ec000f001d0003c29a4000f027f0003c0a0c000f0aa30003c17c4000f05f70003c2a04000f03690003c0a84000f02a50003c025c000f05b90003c2b4c000f08490003c2bc4000f05ff0003c2484000f00070018c034c006300d70018c065c006307170018c0cec006304250018c0054006305bb0018c145400630a8f0018c1834006301e10018c0824006306fd0018c107c006304210018c0d0c006302950018c27ac006307b70018c1c44006309730018c19e40063036b0018c0db4006301230018c047c0063037d0018c0ddc006304070018c1764006305db0018c102c006305650018c0cac006308c90018c1884006304090018c06440063012b0018c056c006300a703ac400760bf6001d82d2800761072001d81c58007612ee001d826f800760936001d81a6800760d96001d84c58007609fa001d8233800760aa6001d80848007614b2001d81b0800760eee001d82a18007609d2001d82e6800760bde001d82fc800760712001d8216800760bd2001d82f0800760c22001d83e1800760b82001d8545800760b7e001d828c800760052001d842d8007606d2001d800780076070e001d84828007601a2001d841d800760bb2001d8088800760226001d8578800760bfe001d852d800760a1e001d8105800760526001d82cc800760daa001d848c81442001f03690007c137c001f038b0007c119c001f07770007c126c001f04fd0007c150c001f0a570007c1674021d000982fd800260342000981c58002612ee0009826f800260936000981a6800260d96000984c58002609fa00098233800260aa6000980848002614b2000981b0800260eee000981a9800260a8600098274800260b9a000982f7800260bf2000981c480026085a000982f4800260bc200098308800260f86000982e0800260c0600098545800260b7e0009844c800260f9600098311800261036000982b7800260cb200098136800260bee0009853480026071e000982f8800260a3200098014800260b6e0009848880026148e000981b48002605420009815280026109200098578800260bfe0009802b800260012000f839b8003e0676000f800a8003e001e001d82b3800760c1a001d82dd800760686001d800e800c604ce00318104800c60c660031836d800c602460031808d800c6023e0031816b800c60bb2003182ed800c6081600318480800c60c4200318302800c6119200318095800c6031a00318018803be01de0a1480d0c0e2c0343049b00d0c25dc0343098b00d0c119c03430a5900d0c0d840343055300d0c137c0343077700d0c13f40343038900d0c10b4034304e900d0c2a2c034305bf00d0c17340343003700d0c0684035b081b00d6c15bc035b026d00d6c29a4035b05f100d6c1464035b0029048840686019e01a1801b80686071601a184c58068612ee01a1824d8068609fa01a18233806860aa601a180848068614b201a181b08068609be01a18274806860b9a01a182f7806860bf201a181c480686085a01a182f4806860bc201a18308806860f8601a182e0806860c0601a18545806860b7e01a183e5806860b4a01a1841c80686120a01a1856980686071e01a184788068614d201a1828c80686005201a1841d80686083201a182ec806860a8201a180d9806860c2e0626807ec169401fb0839007ec1f2c01fb0541007ec189c01fb0617007ec0e2c01fb049b007ec0e2401fb042d007ec137c01fb04e9007ec17a401fb05e1007ec184401fb07c3007ec2a2c01fb05bf007ec25dc01fb098b007ec173401fb05ef007ec17e401fb0467007ec146401fb085b007ec00dc01fb0077007ec033c01fb00fd00d0c23f40343002700d0c2bfc034304fd00d0c00a403430acb00d0c255c0343041700d0c1754034305fb00d0c29640343055300d0c0424034305d900d0c06cc034309050085c0e2c0217049b0085c0e240217042d0085c137c021704e90085c17a4021705e10085c1844021709770085c262c021707f70085c235c021708d50085c0d7415a901098153804260a6608968014c137c005304e90014c1734005305ef0014c17e40053038b0014c126c005303890014c10b4005305e90014c1784005306110014c1f0c005305c10014c25dc005303710014c21bc00530add0014c0a9c1205002781c58009e0936002781c48009e085a0027826f8009e09d2002782f48009e0bc2002783088009e1132002784bb8009e0f96002783118009e14aa0027802381fda004707cb0011c1504004706270011c185c00470aa90011c0d4c004703890011c10b4004704e90011c0e2c0047049b0011c2a2c004705bf0011c1464004704df0011c1734004705ef0011c17e4004705e90011c1784004706110011c1f0c004705c10011c25dc0047098b0011c150c004704670011c1db4004700230013c21bc004f0add0013c23e4004f05010013c0a9c004f03330013c105c004f0a530013c1674004f0a2d0013c16dc004f010f0013c24dc004f09070013c01dc004f004703fb4008e1552002381a98008e0712002382168008e09d2002381c58008e0936002385458008e0b7e0023828c8008e067e0023826f8008e0bd2002382f08008e0c22002384bb8008e0212002383fb8008e008e002383dd8008e00f20023803b8008e0ace0023839d8008e0e5a0023842d8008e0052002380138008e15c20023801181452021304df0084c0e2c021304670084c25dc0213098b0084c1db4021307cb0084c1504021306270084c185c02130aa90084c0e240213042d0084c13a40213049b0084c2a2c021305bf0084c1464021305cd0084c17bc021305f90084c17a4021305e10084c1844021307c30084c1704021308990084c150c021306230084c0d340213012d0084c221c02130a550084c1f84021306cb0084c105c021303690084c06a40213019d0084c1764021301a10084c06b4021301a70084c1dcc021305330084c17540213010b0084c0424036305ff00d8c2bc4036302cd00d8c0b7405e1) (ReplayFast.packedGroup 3 0x1d826f8007609d2001d82f4800760bc2001d8308800760f86001d82e6800760bde001d81438007604fe001d82b7800760506001d8478800761546001d84c7800760c2e001d82d280076071e001d81b4800760542001d8152800760366001d841c800760b6e001d82dc80076123a001d80a680076126a001d854b800760e3a001d8391800760faa001d830080076022a001d80948234a000f05a50003c20e4000f038b0003c25dc000f04df0003c126c000f034d0003c1b2c000f05690003c262c000f04fd0003c119c000f05530003c0424000f0a590003c0d84000f04e90003c1734000f05ef0003c17e4000f03890003c10b4000f05e90003c1784000f06110003c1f0c000f05c10003c180c000f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x49b0018c25dc0063098b0018c119c00630a590018c0e240063042d0018c137c006304e90018c17a4006305e10018c1844006305cd0018c24140215001d83e5800760ac2001d820c800760a82001d8313800760716001d84c58007612ee001d824d8007609fa001d8233800760aa6001d8084800760bb2001d852c8007606c2001d81c480076085a) (ReplayFast.packedGroup 0 0x18c0e2c0063))))
def a12 : List (Nat × Nat) := [(3,0x1a70c441a508803f819e0c005780a4040011), (4,0xd386220d283f819e0c105780a4040011), (7,0x69c0d284001e20e406782bc0a2011), (14,0x358988834a0cf057827c040011), (17,0x1c0cc441a507f03040dc03e017808003e011), (19,0x381988834a12e07f01b80a003e017808002200e), (20,0x188834a0fe07882bc0be01f), (24,0x1978c441a50a0033c1800af04001fc060020), (126,0x1c0cc441a507f03000dc05001f008003e011), (132,0x3c41dc0e4070833c14a08e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x285003ac14ac00eb02e1003ac01d401af02f9006bc0b6c01af0219006bc0b5c01af050b006bc1b5401af04c5006bc246401af06f9006bc2be401af09d5037f401d612820075813a801d60b8a0075826f801d60b6e00758295801d6106e00758152801d6054200758170801d600ea00d7825c8035e097a00d781648035e097600d7837c8035e0daa00d7828f8035e0dfe00d785048277200eb0941003ac0a1400eb052b003ac13b400eb06d1003ac082c00eb0309003ac1b5400eb06f9003ac246400eb04d7037f400be093a0672800cc137c0033038b000cc126c00330467000cc296400330673000cc0e3c003305b7000cc165c00330553000cc13f40033052b000cc29dc00330a89000cc0a0400330285000cc1ddc00330543000cc1b2c003300190017c0be4005f02cb0017c0b3c005f01fd0017c13b4005f051f0017c1b54005f0a7d0017c1954005f0915037f400660a560019827e800660032002f8276800be0d7a002f8381800be0636002f832a800be0df2002f826181bfa0033052b000cc133c003304cd000cc132c003306d5000cc1bfc003306f9000cc07bc0a9d000581c5800160936000584bb800161316000582338001614b2000581c480016085a000580698001600120005815580016000a0019858282b920013038b0004c126c001304670004c150c001304df0004c1ddc00130a570004c154c001304fd0004c225c001302f50004c0bcc00130a5f0004c13b40013050b0004c133c001306cb0004c07f40da9000583e5800161316000580698001600320005830b800160c4e000582a0800160832000582b080016082e000581c58001612ee0005824d8001609fa00058233800160aa600058084800160816000582a18001609be000583bb8001614ae000581fa8001614b2000581b0800160712000582168001609d2000582f4800160bc200058308800161516000582df8001606d20005815580016054a000585728001607e20005841c800160b4a0005840d800160ade00058136800160012000581f38001614d2000581f6800160fee00058014800160a32000584888001600ea0005803980016006e000583da800160e6e0005828a80016000a002f80178035e0ace00d781a38035e026206388069c0e2c01a7049b0069c25dc01a704670069c296401a7006f0069c169401a708390069c2b9401a702ab0069c0e2c01a7049b0069c25dc01a704670069c296401a7006f0069c169401a708390069c2b9401a705530069c137c01a707770069c13f401a703530069c150c01a703890069c225c01a708890069c297401a700a10069c0d4401a705050069c1fdc01a70acd0069c014c01a702f70069c0b4c01a706d10069c23cc14bd00a182a180286071600a1824d8028608ce00a1826f802860d9600a1858a82c5a00df04df0037c196400df0a430037c0e3c0b6d001981c580066093600198233800660aa6001984c58006609be001984bb800660eee0019827e800660a860019852b800660032006f844b801be05ea006f8179801be14be006f8276801be0a16006f8267801be0d96006f80fe81b520033038b000cc126c00330977000cc262c00330467000cc296400330361000cc154c003304df000cc1ddc003304fd000cc0e240033042d000cc13a4003305e9000cc178400330611000cc1f0c00330a8b000cc16fc003302ab000cc2b9400330839000cc16940033081b000cc15bc0033026d000cc29a400330519000cc00a4003300190037c105c00df00570037c00dc1505001984c58006607160019824d80066055600198572800661072001982d2800660ade00198534800660052001981c480066085a00198274800661516001982df800660a32001984bb8006608ce0019852c8006604da001982a98006609be001983bb8006609fa0019840d80066054a001981b4800660212001981b08006606a6001982e6800660bde001982fc800660bd2001982f0800660c22001983e1800660b8200198301800661132001983e5800660c46001982fd8006615e2001982ff800660012001982fb800660be2001982b5800660fee00198488800660a0a0019800c801be00de00a180398028601ce00a1801b80286014200d383da8034e0e6e00d382de8034e0a2a00d3819b8034e000a00d382328034e03de00d380178034e0ace00d383058034e0daa00d383a08034e0c5a00d381a38034e0c7200d381248034e0d9200d380c88034e031a00d3807b8034e026200d383578034e095e00d382ec8034e0bb600d384808034e06ee00d3830e8034e119200d3806f8034e02320730802bc0e2c00af098b002bc25dc00af049b002bc13f400af0467002bc154c00af0109002bc296400af0361002bc150c00af0389002bc10b400af04df002bc13a400af05e9002bc178400af0611002bc1f0c00af0a8b002bc16fc00af07cb002bc158400af0419002bc176400af0541002bc189c00af001d002bc29a400af0519002bc251c00af0acb002bc052400af00570069c2c1401a708390069c185c01a705a50069c196401a7038f0069c16dc01a705b90069c290c01a701690069c251401a7036905294015e0712005782168015e09d2005781c58015e0936005785458015e0b7e0057800e8015e14d20057828c8015e09be005782f48015e0bc2005783088015e0f86005784c58015e12ee0057827e8015e08ce005782a98015e0212005782b08015e0bb2005784a38015e14b2005781b08015e1596005780688015e0f960057820c8015e0a82005783138015e0eee005782a18015e0b9a005782f78015e10b6005781b48015e0222005780898015e112e0057855b8015e0a560057830b8015e00ae00d382e88034e0bfa00d3852d8034e05a200d382878034e0a8a00d381058034e052600d382cc8034e0daa00d3848c8144200af0387002bc0e2c00af049b002bc119c00af0553002bc25dc00af098b002bc296400af04df002bc1ddc00af04fd002bc13a400af05cd002bc00c400af081b002bc09b400af0a43002bc2a040b6d) (ReplayFast.packedGroup 3 0x1981408006604ea001981438006606d20019815580066054e0019815080066054a001982d2800660032007581c5801d60bba007582e2801d6071a007581c7801d61502007582c4801d6085e00758339801d60bf6007581ab801d60a9a0075820b801d60bd600758545801d6145600758572801d60ac2007582f2801d60b7e00758020801d60a32007582ec801d60c26007580df801d6150a007584a3801d61506007580a4801d60e460075838e801d6022a0b00800cc250400330275000cc119c0033002f000cc0e3c003305c5000cc137c00330019003ac1ddc00eb0941003ac09d400eb002f003ac0e3c00eb05c5003ac141400eb0941003ac09d400eb002f003ac0e3c00eb05c5003ac150c00eb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xdf827d8037e072e00df81b48037e054e00df81508037e054a00df81d08037e06fa00df81cf8037e073600df81cc8037e013600df80978037e02a600df808e8037e0a0e00df80c381c5201af0673003ac28e400eb06f7003ac163400eb06b7003ac13b400eb05b3003ac0c1413a100198579800660a56001984a080066106e001981b080066050a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4181c980106072a004181c5801060bba0041806b80106071e004182e2801060b860041813a80106008200df842c8037e0b1a00df85378037e0fda00df835b8037e0746) (ReplayFast.packedGroup 0 0x1982958006605c20019800c801060aa6004180e480106038e004182338010608f6))))))
def a13 : List (Nat × Nat) := [(2,0xc441a506782bc062020), (4,0x6942000f1072034019e0af), (12,0x4001fe0f1072033c15e0a2), (23,0xff05f82cc15e0a5), (43,0x358988834a11006782bc040011), (55,0x6942020f1072030417e0af), (58,0x10007f83b81c80de05f02d01660a2), (80,0x6942020f107703901be0cf056028412208e), (105,0x188834a101078833c15e031), (107,0x10007f83b81c80de05a02cc15e0a2)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7782df801de12ee00778554801de126e0077803b8044e100a09aa8054c1f2c0153038b0054c126c015303890054c10b4015304df0054c13a4015305e90054c1784015306110054c1f0c0153098f0054c105c015303710054c262c015305430054c1734015305ef0054c17e4015305c10054c2a2c015305bf0054c25dc015304670054c14040153053d0054c2a4c01530a570054c1e54015302a50054c2b9401530af10054c0da4015305ff0054c2aa4015309370054c051c015300270054c1064015308110054c104c0153012f0054c1c540153043d0054c047c015308c90054c159c015304490054c0d1c015300a90089c00540c75002781c48009e085a002782748009e07160027824d8009e1516002782df8009e15520027849b8009e00ee0027828d8009e1132002784bb8009e0f960027856b8009a022304130088c185c0223085f0088c04a4022306270088c232402230541020c4042e06d2010b84c58042e0a86010b81c58042e0936010b81c48042e085a010b826f8042e09d2010b82f48042e0bc2010b83088042e1516010b82df8042e1132010b84bb8042e0f96010b83118042e08ce010b82978042e1526010b852b8042e054a010b85728042e0a36010b85548042e10b6010b80a38042e0332010b85858042e11de010b820b8042e11c6010b82b08042e148a0418807bc293c01ef0081007bc0e3c0b6d00b381c5802ce093600b381c4802ce085a00b384c5802ce12ee00b381b0802ce01ce00b3857e802ce09d200b38545802ce0b7e00b38233802ce09be00b3828f802ce0b6e00b3807b802ce0b4a00b38057802ce153a00b38027802ce165e00b3841f802ce0166010b843e8042e0a76010b842b8042e15ca010b828d8042e019e010b842d8042e1522010b80a38042e0a7a010b83918042e1512010b809782ab201ef04df007bc25dc01ef051f007bc16dc01ef038f007bc0e2c01ef049b007bc0e2401ef042d007bc262c01ef0361007bc039c01ef0afd007bc119c01ef076d007bc149401ef0a9b007bc293c01ef0329007bc03dc021703ff0085c030c021700c90548403de131600f781c5803de093600f78233803de06c200f784bb803de09be00f7828f803de0b6e00f781c7803de0eda00f78292803de149e00f78194803de153600f781c4803de085a00f78073803de15fa00f7844c803de09d200f782e6803de0bde00f782fc803de0bd200f782f0803de0c2200f783e1803de0b8200f78301803de0c2a00f783e5803de132a00f7855d803de01de00f78572803de158600f780ec803de06d200f78158803de056a00f78061803de019200f78556803de155e00f78468803de029e07b28077c2aa4019d00e781c58039e093600e782338039e09be00e7829c81e72019f04df0067c13a4019f05cd0067c17bc019f05f90067c0e2c019f049b0067c0e24019f042d0067c17a4019f05e10067c1844019f07c30067c1704019f033f0067c2a2c019f09290067c0434019f085b0067c051c019f071d0067c1c8c019f00b10067c1504019f04190067c2174019f08610207402c60f7e00b183e0802c6024200b180998159a0083010d0020c0cfc0083038d0020c1f2c008304e90020c0d9c00830a690020c24940083013b0020c0104016300cf0058c15e4016300b10073c20e401cf08cd0073c1b5c01cf087d0073c256401cf01470073c1c7401cf07e70073c045c0c9d00cf81c48033e085a00cf850f8033e0bca00cf83098033e09f200cf82748033e15e600cf80468033e082e00cf82fd8033e0be600cf82fb8033e0bd200cf841c8033e09c200cf82f08033e10b600cf82f88033e0c2200cf806781f1a011b033f0046c13a4011b05610046c1064011b05410046c1f04011b008d0073c257c01cf05e90073c20e401cf05e10073c256401cf0147049f4023614d2008d827c80236014e008d805a802360eba008d83af8023600ba008d851780236011a00e784008039e127e00e780a48007a016b014d005ac0344016b09cb000f4010614d20041827c8010606b20041805a80106008200e7804d8039e139600e7838e8039e022e00e78073803be0be600ef82fd803be082e00ef82b0803be11a600ef820c803be0fce00ef83e08150201cf033f0073c13e401cf04e90073c17a401cf08390073c178401cf091b03b24037e07fa00df80de80fe2012f04df004bc13a4012f05cd004bc17bc012f05f9004bc06f4012f07bf004bc1504012f0419004bc1584012f0417004bc17ec012f05f3004bc100c012f0839004bc212c0b81008f81c58023e0936008f827e8023e09be008f83eb8023e071e008f806b8023e0ce6008f82d98023e062e008f835c8023e05fe008f81808023e09da008f84f38023e05aa008f810781bea006f038b001bc119c006f049b001bc137c006f079d001bc14e4006f0a65001bc29a4006f033d001bc13f4006f088d001bc1ddc006f04e9001bc1734006f0389001bc10b4006f03e1001bc17dc006f03e3001bc173c006f03df001bc17ec006f05e9001bc20e4006f013b001bc0434006f0417001bc1784006f092b001bc1584006f0611001bc00dc011f04190047c2b2c011f05410047c02ec011f00b10047c0f9c011f03dd0047c023c012f0097006fc06f401bf01b9006fc1efc01bf07c1006fc1f7401bf0317006fc1ae401bf02ff006fc0c0401bf04ed006fc279c01bf02d5006fc083c0df5009782fd8025e082e009782b08025e0832009782a08025e07160097824d8025e0712009782168025e0c22009782a18025e0e460097849f8025e152e0097849a8025e06de009783e08025e0bfa009783df8025e05b20097818b8025e05f20097835c8025e061206928047c137c011f04e90047c173c011f05e90047c1784011f05cd0047c17dc011f05fb0047c105c011f03870047c0c9c011f093f01f240106029a004180a4801060b4a0041805a801060082008f83b28023e0f7a008f804b8023e0136008f849980ff2008308390020c023c0083008d0020c17cc008309330020c174c0bf5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5f90010c0e2c0043049b0010c0e240043042d0010c17a4004305e10010c1844004307c30010c1704004305610010c17540043011b0010c105c0043098b0010c25dc00430ac30010c0ac4004302b50010c0da400430af10010c17fc004301190010c053c004300eb0010c0dac004301150010c03640043071b0010c214c004301310010c104c004305670010c060c004300210321403ae029e00eb808d803ae119200eb8302803ae024e00eb80758048e0e360123808f8048e0ace012380168048e1432012380c88048e031e0412808dc04d402370139046440466071201198216804660f96011983d980466027e0b2c8089c20141355007781c4801de085a00778274801de07160077824d801de1516) (ReplayFast.packedGroup 2 0x1d704df0075c0e2c01d704670075c149401d7076d0075c126c01d702770075c0ca401ed002d81c5800b608ce002d826f800b60372002d82d2800b60eda002d813b8002a002b0115000ac047c002b08c9000ac159c002b0347000ac0054005b002d031d40366082600d983e082082004304df0010c13a4004305cd0010c17bc0043))))
def a14 : List (Nat × Nat) := [(10,0x6ee362969822206102e016409a04901e00ec040011), (16,0x1bb8c441a507f03f019c09f04882040dc06101d80dc04000e), (19,0x70331106941fc05001f00bc040011), (22,0x1a507f83c41c80ae04f82040fa061), (27,0xd285801e20e4070033817c0b6057810406c011), (32,0x3661a507e03e01680a204f02000f20610278104040011), (59,0x311069417406e02800f8076037017808002200e), (70,0x6b12d406cc34a0fc05a027810006102f014008203e01b008002200e), (71,0x1a508003fc1fa0f9078839016c0af), (75,0x34a0f8040818409e04101f008003e011), (84,0x31106942000fe07e033c1600a004f82000c205f01f00ec05e020), (88,0x1d04b4c0fc07c01840ba059), (89,0xc441a507e03e013e080030817807e020), (90,0x35896a028208003081780a003e01d808003e00e), (103,0x188834a0fc07c02000c205e02780c0040011), (108,0xe2e0fe07e01f00de02f), (111,0x1f00e0067020409c041), (115,0x34a0f107202f815e09f), (117,0x34a0ff078839018209f), (119,0x188834a0fc07c02000c205e02780bc040011), (123,0x1a508003901820be0580288140084), (133,0x188834a10007f034419e0b004f82000ea06102f00f805e020), (136,0xd8a5a60b003f81f808003f01c80c205d02c814009e020), (137,0x69425c0e405d01b807c03b01b80c005e00e), (141,0x6ee36281840be04f)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8782ef8021e0b7e008785438021e0f86008784c58021e01d6008781ff8021e131e008780438022604e20089833a8022604de008981ef80226071e008981f4802260b6e008982dc8022602d20089847a80226034608d08043c25dc010f098b0043c03dc010f01190043c0cc4010f011d03df4020e144e0083850e8020e0b9a008382f78020e0bf2008382ea8020e0ac20083820c8020e0a82008381b48020e14c6008384768020e0b0a008382fd8020e0be6008382ef8020e0b7e008385438020e0f86008381c28020e1316008380458020e15ca008381588020e056a008385788020e0bfe0083854b8020e0296008380d18020e11c2008385158020e0106008784bb8021e11320087804e8021e0b4a008780868021e0662008781978021e1486008784cf816da01070a270041c0e74010705a30041c262c010701cd0041c2874010705e90041c1774010702ef0041c04e4010700890041c020c010f0087009dc1694027705c3009dc172c0277056b009dc0e3c02770675009dc1b840277067f009dc0924027702670293404e60bba01398394804e606fa01398393804e6144e0139850e804e60b9a013982f7804e60bf2013982ea804e60ac20139820c804e60a820139820d804e607f601398311804e6073a013981b4804e60bbe013982df804e61316013983a6804e60ea60139822b804e608c2013982b1804e614e2013983df804e602760139809c804fe0786013f827981f82027705c5009dc1d7c02770765009dc0e3402770a8d009dc02441521013983a9804e6069e013983a6804e6069601398176804e605d601398177804e6039a013982ef804e60b7e01398513804e6049601398350804e60dbe01398357804e60aae01398533804e6039601398296804e60b960139813481b6a01170a270045c2874011705cd0045c17bc011705f90045c1754011705610045c1064011705850045c0da4011705fb0045c17cc011705df0045c16fc011707c30045c0e140117098b0045c0d4c011700270045c17740117008b009cc1ebc02730a97009cc238c027303f3009cc0664027302ad009cc1e840bfd013382c2804ce06d201338513804ce143a013382e6804ce0bde013382ef804ce0b7e01338543804ce1436013383e1804ce131601338158804ce056a01338578804ce0bfe01338468804ce029e013380d1804ce0f660133823181c9a015705d30055c059c0265009d827c802760bbe009d82df802760b0a009d82a080276070a009d81a9802761316009d826f8027609d2009d82e6802760f96009d856b802760266009d82fd802761616009d82f9802760296009d82f480276107e009d848f802761556009d83af802760eca009d82fb802760f82009d809a80276121e009d80558027615d6009d804e804e60f7e013983eb804e6153e0a908055c137c0157038b0055c119c015705a30055c0d7c015705f30055c13e40157049b0055c1fdc015708d50055c02ac0273027b009cc1834027301e30512404d60f9601358311804d6071601358233804d609be01358533804d60fc207f68099c177c026705bf0099c1f0c026704170099c174c0267055b04654048e029a012385318048e082e0b0a8086c04ac021b07cb0086c25dc021b08990086c2b5c021b098b0086c04cc021b038b0086c126c021b04670086c137c021b076d0086c1494021b00f70086c09c4021b06750086c09bc021b01230086c0e3c021b05b90086c04d4021b0ac30086c2b94021b0aa90086c009c021b010d009cc0fa4027303df009cc044c0273019d047a404d60f96013584bb804d611320135856b804d61316013581c5804d60936013581c4804d6085a0135826f804d609d2013582f4804d60bc201358308804d60f86013581b4804d6004e01358465804d615ca013581f4804d60ba6013581ef804d605620135815a804d61616013580d1823d20267038b0099c126c026704670099c137c026703610099c02e4026705a50099c1db402670525007b404ae1316012b84bb804ae0716012b824d804ae08ce012b8280804ae0a5e012b829e804ae14da012b8549804ae06d2012b8572804ae004e012b81b0804ae0172012b8418816920247098b0091c25dc024704df0091c19d40247038f0091c16dc02470a430091c16e40247038b0091c126c024703890091c10b4024702730091c2bf40247026f0091c09c4024703610091c03ac024704670091c1db4024705430091c13a4024705cd0091c17bc024705f90091c049c024701230095c0dec025701670095c294c0257010b02ea4049e0712012782168049e09d2012781c58049e0936012785458049e0b7e012784bb8049e09be012782e68049e0bde012782fc8049e08ce0127828d8049e0ab6012785728049e0baa0127829782a4a024708990091c137c024704e90091c1734024704170091c17ec024705f70091c17c4024708f50091c06740247098b0091c25dc0247038b0091c126c024701130091c2aa402470ae50091c2b0c024702b10091c0ad40247010b047f4046612ee011984c58046601d60119826f80466071601198233804660a4a011983b68046606a60119844c8046609d2011982e6804660bde011982fc804660936011981c480466085a011982f4804660bc201198308804660f86011982e0804660c060119830a804660f96011984188046601ee011981c380466066201198197804661486011982db8046601de011982c2804660e3a0119805980466029e011980d18046616360119820c804660ac2011982ea80466132a0119855d8264a01df098b0077c0e2c01df04670077c137c01df09770077c1db401df05250077c126c01df00f70077c0cbc01df03310077c0e1c01df08310077c03ac01df03530077c226401df04e90077c173401df05ef0077c17e401df03890077c10b401df05e90077c178401df06110077c1f0c01df05c10077c180c01df06150077c1f2c01df06170077c0ffc01df06270077c265401df0abb0077c150401df04190077c046c01df01d90077c03bc15c9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x98b004ec0edc013b05d3004ec17ec013b05f3004ec25dc013b0503004ec1694013b03b5004ec13a4013b04df004ec17a4013b05e1004ec1844013b0af1004ec2bcc013b05ef004ec17e4013b05d5004ec1584013b0419004ec1504013b03f7004ec0e74013b033d004ec243c013b05a3004ec14ec013b096b004ec1e34013b0931004ec0e3c013b091d004ec0fa4013b05b7004ec16e4013b014d004ec065c013b0597004ec2a5c013b008b004ec0dfc013b07d7004ec1f54013b012f004ec029c013b0715004ec10f4013b011f004ec175c013b08d3004ec159c013b0301004ec2be4013b0449004ec1ffc013b0347004ec18f4013b06f9004ec132c013b04d9004ec057c013b06f3004ec0cec013b06db02e54022e0a76008b84c58022e076e008b82e98022e0bf6008b82f98022e12ee008b82818022e076a008b82748022e09be008b82f48022e0bc2008b83088022e15e2008b85798022e0bde008b82fc8022e0baa008b82b08022e0832008b82a08022e07ee008b83df8022e0a3e008b808e8022e0e2a008b82718022e06de008b80988022e1422008b82b38022e0c1a008b85818022e13ba008b83378022e13f2008b81a18022e095e008b83c58022e13de008b82328198a011305610044c1064011301b30044c298c0139008782e98021e0bf6008782f98021e1132008784bb8021e144e0087850e8021e0b9a008782f78021e0bf2008782ea8021e0ac20087820c8021e0a82008781fd8021e073a) (ReplayFast.packedGroup 0 0x13b))))
def a15 : List (Nat × Nat) := [(65,0x69c2d3034419c08003f81b80c204e01f00bc04000e), (67,0x2d3069419c0c1058028013e06e030814009c04d02480f805e020), (68,0x6b12d306941c80ce066032012207f03701900c205002080f805e020), (69,0x1a50b003fc1f00f5067033016c0a004f82381000610280138092020), (78,0x1a507f83381980c005802b8122080030814009c04901f00c004000f), (85,0xd3a5a606702000fe06102800f805e020), (119,0x6220d2830417c09f03f018405e020), (134,0xe066220d284001fc0c104f82000fe06102f00bc04000e), (145,0x5a60d285041980c804001fc0dc06102f014007c020), (147,0x1ac0c441a5078827c05e00f), (149,0x70331106941fc0cf04f81fc05e020), (153,0x69c2d3034419c09104001fc0dc06102780f804000e), (154,0x3819888aa81a509703900dc06401f00c005e00e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x25002ec1c9400bb0711002ec117400bb005d004cc026c013300990057c1884015f07f70057c15ac015f07bf0057c182c015f04af0057c1e14015f02cf0057c0704015f01ef0057c1154015f06650057c1904015f036d0057c0454015f080f01f7402460ba6009182fd80246076e00918579802460be2009181c7802460be6009184bb80246076a009182748024609be009182f4802460bc20091830880246108e009184c58024603660091827c8024614d20091805d8024615220091806880246123e0091841f8024615fe0091827e80246111a0091812b80246049e009181098024604b2009181ce8024609b6009180cd80246029200918270802460716009183b880246071a009182a18024607ee009182f7802460bf2009182ea8024611b2009181b980246070a009182b0802460832009182a08024613fe00918048802be012600af8392802be09da00af8223802be031600af8391802be0e3e00af83e0802be06d200af8072802be05aa00af8550802be05ee00af81f7802be0f1200af824b802be0a8a00af84f1802be038a0826804fc13e4013f03b7004fc0ed4013f05d3004fc17ec013f05f3004fc13a4013f04df004fc17a4013f05e1004fc1844013f0af3004fc17bc013f05f9004fc1754013f05ad004fc1054013f03f7004fc2b94013f086d004fc20e4013f0acb004fc0344123d009185348024606f6009184c58024609f2009181db80246076a009182e9802460bf6009182f98024609d20091826f802460bd2009182f0802460c220091844c8024612ee00918579802460bde009182fc802460baa009182b0802460832009181fd802460c46009182d680246082a009181fb8024608a6009180488027e0c3a009f80498027e15ca009f84368027e1072009f85658027e01a207648049c12bc012704df0049c0e2c012705d30049c17ec012705f30049c25dc0127039d0049c1ddc012703b70049c136c0127081f0049c1c0c012701f70049c1b2c012704e50049c070c012706fd0049c1b6c012702dd04f240226076e008981da802260ba6008982fd802260be6008982748022609be008982f4802260bc2008983088022615e6008982f7802260bf2008982ea8022607ee0089846c80226152e008980d1802260292008981b0802260e4e00898394802260112009381c68024e071e009384788024e14d20093804f8024e1522009380c18024e012600af8469802be0896072a804fc2364013f07b1004fc027c015f08d30057c110c0e55008981fb80226076e00898579802260bde008982fc802260baa0089846c80226076a008982e9802260bf6008982f98022609d20089826f802260bd2008982f0802260c220089854b802260346008981b0802260e5200898393802260ac20089820c802260a82008982db802260b72008980438022607d2008983d880226031a008984698022602fa07d48043c16e4010f05b70043c0d84010f03b70043c2bcc010f05ef0043c17e4010f05d50043c1584010f04190043c1504010f03f70043c09e4010f027f0043c0f7c010f0a690043c05fc010f01830043c1f54010f08c104694020e076e008382e98020e15e2008381fb8020e15e6008382f78020e0bf2008382ea8020e11b2008381c28020e076a008382fd8020e0be6008382748020e09be008382f48020e0bc2008383088020e1132008384bb8020e0ac20083820c8020e07f6008384c58020e06a60083856b8020e0106008780448021e03660087815a82b3a010705d30041c17ec010705f30041c25dc0107098b0041c0e740107038b0041c137c010707710041c0edc010705a50041c1484010700830043c0d84010f00c30043c0324010f00f70043c2a44010f0a4302db4020e1316008381db8020e073a008385798020e0bde008382fc8020e0baa008382b08020e0832008382a08020e0ba6008382fd8020e0be6008384bb8020e013a0083826f8020e0b4a008382908020e07f6008381c28020e11320083856b8020e06a6008381da8020e09d2008382f48020e0bc2008383088020e0716008383b88020e0106008785608021e121e0087815a8021e010e05fe8041c0fec010705d30041c17ec010705f30041c25dc010703850041c2264010703b70041c2bcc010705ef0041c17e4010705d50041c1584010704190041c2b5c010703b50041c13a4010704df0041c17a4010705e10041c1844010703f70041c262c010700830057c233c015f0ac305154029e121a090e804ec137c013b05a5004ec1484013b038b004ec1dc4013b0387004ec06bc013b01ab004ec03dc013b07bf004ec1f04013b07d7004ec0e3c013b07b9004ec1a14013b0269004ec09ac013b0aed004ec1b2c013b0527004ec08e4013b02cf004ec07040d5d007981db801e6076a007982e9801e60bf6007982f9801e609d20079826f801e60bd2007982f0801e60c220079844c801e612ee00798579801e60bde007982ff801e60bf2007982ea801e60ac2007982ec801e60b4a0079803c8027607fe0089805c8022200f305d3003cc17ec00f305f3003cc169400f3083f003cc0edc00f303b5003cc13a400f304df003cc17a400f305e1003cc184400f30899003cc25dc00f30af3003cc17bc00f305f9003cc175400f30561003cc176400f30419003cc150400f305ad003cc16fc00f303f7003cc262c00f30353003cc140c00f300a7003cc027400f30387003cc06e400f300df003cc1f0400f307d7003cc0e3c00f30913003cc29a400f3090f003cc251c00f30135003cc01e4159500a782f98029e015e00a7805b8029e0be200a78498828aa013b05d3004ec17ec013b05f3004ec1694013b083f004ec0edc013b03b5004ec13a4013b04df004ec17a4013b05e1004ec1844013b0899004ec25dc013b0af1004ec2bcc013b05ef004ec17e4013b05d5004ec1584013b0419004ec16b4013b05bf004ec0fec013b03f7004ec262c013b0353004ec0274014f01350053c052c014f00d50053c248c014f0a950053c247c014f0a2b0053c2a640bed) (ReplayFast.packedGroup 3 0x25841f8009615fe0025827e80096111a0025810980096049e0025812b80096004a005d8394801760306005d80c0801760bae005d804981872004b05d30012c17ec004b05f30012c25dc004b04df0012c0edc004b03b50012c13a4004b05e90012c1784004b06110012c211c004b098b0012c0e74004b038b0012c1dc4004b03850012c06cc004b04f90012c29a4004b00bb0012c2a44004b00d10012c247c004b083f0012c2bfc004b04fd0012c2bcc004b05f10012c1384004b04db0012c207c004b034b0012c066c004b00950012c0fdc004b05ef0012c17e4004b05d50012c2364004b08990012c1584004b04190012c1504004b03fb0012c188c004b00910012c234c004b0a110012c060c004b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2582f88009609c2002585488009614d20025805d80096071e002581da800960be6002582748009609be002582f4800960bc20025830880096108e002584c58009603660025827c8009607ee002582f7800960bf2002582ea8009611b2002581c2800961132002584bb800960ac20025820c8009607f6002583118009601a2002580cd80096123e) (ReplayFast.packedGroup 0 0x2582e9800960bf6002581db8009615e6))))
def a16 : List (Nat × Nat) := [(18,0x6cc34a11f067027812207f030813808203a), (60,0x1a507003381980c806002c012206e028013805e020), (65,0x34a0ce06602440fe061028013805e020), (67,0xd906942fc0ce05f82ec15e08003f81dc0dc04e), (68,0xd2833817e0af04001fc0dc061028013809a020), (78,0x1d0434a0f1072028812208404081fc0c2040), (79,0x69419c090040017809c04101f00dc04001f), (83,0xd285f819c0c105f82b810007f03701900bc00f)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x5d0049c25dc012704ff0049c07ac012705f30049c15ec012705fb0049c263c082d005d81b9801760716005d824d8017608ce005d81b8801760b0a005d856d801760a02005d8534801760a7a08968021c0e240087042d0021c1f2c008706530021c234c008708990021c105c008705fb02f9400ae06d2002b81c5800ae0936002b8276800ae0316002b8094800ae0706002b809b800ae13fe002b8219800ae0336002b80d1800ae0366002b8021800ae00ba002b84c5800ae0e3e002b8072800ae005600948039c113c00e7044d03ad400ae067a002b81b6800ae0866002b81c5800ae0936002b8233800ae0712002b8216800ae09d2002b8280800ae14da002b8251800ae0a22002b81b2800ae0526002b814a800ae142e002b82d4800ae09ca002b8213800ae00560073819a801ce0b7600738326801ce0b7e00738090801ce0b5e007383df801ce059a04dc802ec066c00bb0433002ec04dc00bb0043002ec06cc00bb07c1002ec068c00bb07e7002ec04a400bb071f002ec025400bb098b002ec069400bb04f9002ec0e1400bb04df002ec0e2c00bb049b002ec0e2400bb042d002ec2ba400bb005d0039c041c00e700730049c22440127086d0049c13f40125009581c480256085a009581c58025609360095850f802560bca0095830980256003e00958396802560e760095857080256163e009582df824ba012704df0049c0e2c012704670049c1dc4012703690049c150c012703730049c2c1c012702f70049c0b4c0cf9007380d9801ce06f2007382aa801ce0a160073846e801ce015a03ca802ec06cc00bb07c1002ec068c00bb0043002ec1f9c00bb0369002ec262c00bb0543002ec04dc00bb0433002ec067c00bb019b002ec0dcc00bb04f9002ec0e1400bb04df002ec0e2c00bb049b002ec0e2400bb042d002ec2ba400bb04e9002ec174c00bb05fb002ec17cc00bb05e9002ec178400bb0611002ec2b2c00bb005d0039c2aac00e708910039c21b400e703550039c13f400e702f50039c01cc012702d3033e4017612ee005d8276801760176005d8423801761316005d80d98017609f2005d82748017609be005d82f4801760712005d816a801760f82005d804880176033e005d80d28017600ba0aaa8048c062c012308c10048c114c0e49007382e9801ce0bf6007382f9801ce12ee0073826f801ce076e007381da801ce09d2007382f4801ce0bc200738308801ce108e007384c5801ce073a007381c5801ce0ee2007382a1801ce0366007381fb801ce15e6007382f7801ce0bf2007382ea801ce11b2007382b0801ce0832007382a0801ce05ee0073817c801ce06d200738158801ce056a00738578801ce0106007382ff801ce16160073857f801ce030e007380d1801ce111a00738044801ce08a200738229801ce0e4a007380c5801ce0322007383e0801ce0be200738195801ce04f2007383df801ce07be0073808e81e0200bb0379002ec0b5400bb050b002ec1f0400bb05cb002ec01cc11b9) (ReplayFast.packedGroup 3 0x76d004dc150c01370369004dc126c013705d1004dc0b340137059d004dc0bc4013704fd004dc1404013704c9004dc1b04013705d3004dc1304013704bf004dc041c013704dd004dc1594013705fd004dc0a5c0137024b004dc0a64013702dd02d340266086a0099821b81c7a012b07cb004ac188c012b038b004ac126c012b0467004ac0e24012b042d004ac13a4012b04df004ac1ca4012b0727004ac062c012b018d004ac0624012b0ae1004ac0604012b0183004ac010c012b07c3004ac1844012b05e1004ac2934012b05e9004ac17cc012b05fb004ac105c012b0561004ac1064012b0a49030e4024e06da0093808b8024e0f7e0093819881a3a00bb0385002ec1f2c00bb038b002ec0e2400bb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x17b0322402de071200b78216802de071600b7824d802de143e00b782f2802de0c2600b78534802de136600b7800f802de125e0ae08057c0e2c015f049b0057c119c015f04df0057c196414b100ad826f802b6071600ad8233802b60eda00ad824d802b60a4200ad85588231a01370331004dc03940137036d004dc137c0137038b004dc119c0137) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2710029c039c00a700f70029c0e9c00a703310029c1e8c00a707bf0029c014c00b7005b0033c1d0c00cf00690033c019c01730a49005cc14540173061d005cc038c0173) (ReplayFast.packedGroup 0 0xa7))))))
def a17 : List (Nat × Nat) := [(21,0x1d04d621a50bf83981c807f03e819c0c205b028810407c01f), (33,0x34a06a03301680ac054), (41,0x3a11d04e065d12aa06942fe12e07883901820b7058028814009f04802100fe06e032013c07c03b014809402000e), (46,0x34a0f106801fc0c205f), (57,0x5f010007d03d01940b8025), (72,0x17e04001fc0fa06702f016c07c01f), (73,0x74107b03d01e20e806081840b2057), (74,0x34a17e07202000fe07d03701780a203e), (76,0x2c008003081780aa020), (77,0x1a74cbe1a507f03e41e20e406081840b2051), (86,0x1a507883901a00cd062030415a091), (87,0x6941e20e406783041660af), (91,0x6b12aa069423c0ce04f02400bc054028813c07c020)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1434 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1434 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1434 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1434 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1434 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1434 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1434 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1434 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1434 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1434 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1434 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1434 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1434 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1434 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1434 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1434 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1434 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1434 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1434 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1434 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1434 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1434 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1434 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1434 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1434 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1434 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1434 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1434 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1434 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1434 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1434 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1434 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1434 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1434 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1434 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1434 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1434 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1434 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1434 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1434 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1434 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1434 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1434 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1434 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1434 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1434 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1434 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1434 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1434 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1434 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1434 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1434 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1434 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1434 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1434 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1434 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1434 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1434 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1434 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1434 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1434 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1434 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1434 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1434 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1434 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1434 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1434 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 38, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1434 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<4326) : outRef i%2≠0 → outRef i/2<1434 ∧ newAt (outRef i/2)=i := by
  by_cases he0_34 : i<2176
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
    · by_cases he17_25 : i<1600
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
            · have h := routePg24 ⟨i-1536,by omega⟩
              rw [show 1536+(i-1536)=i by omega] at h
              exact h
      · by_cases he25_29 : i<1856
        · by_cases he25_27 : i<1728
          · by_cases he25_26 : i<1664
            · have h := routePg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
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
  · by_cases he34_51 : i<3264
    · by_cases he34_42 : i<2688
      · by_cases he34_38 : i<2432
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
            · have h := routePg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
        · by_cases he38_40 : i<2560
          · by_cases he38_39 : i<2496
            · have h := routePg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
            · have h := routePg39 ⟨i-2496,by omega⟩
              rw [show 2496+(i-2496)=i by omega] at h
              exact h
          · by_cases he40_41 : i<2624
            · have h := routePg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
            · have h := routePg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
      · by_cases he42_46 : i<2944
        · by_cases he42_44 : i<2816
          · by_cases he42_43 : i<2752
            · have h := routePg42 ⟨i-2688,by omega⟩
              rw [show 2688+(i-2688)=i by omega] at h
              exact h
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
    · by_cases he51_59 : i<3776
      · by_cases he51_55 : i<3520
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
            · have h := routePg54 ⟨i-3456,by omega⟩
              rw [show 3456+(i-3456)=i by omega] at h
              exact h
        · by_cases he55_57 : i<3648
          · by_cases he55_56 : i<3584
            · have h := routePg55 ⟨i-3520,by omega⟩
              rw [show 3520+(i-3520)=i by omega] at h
              exact h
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
      · by_cases he59_63 : i<4032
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<4326 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<4326 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<4326 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<4326 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<4326 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<4326 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<4326 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<4326 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<4326 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<4326 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<4326 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<4326 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<4326 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<4326 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<4326 → wantedMask (newAt (896+i.val))=get4 s18 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<4326 → wantedMask (newAt (960+i.val))=get4 s18 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<4326 → wantedMask (newAt (1024+i.val))=get4 s18 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<4326 → wantedMask (newAt (1088+i.val))=get4 s18 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<4326 → wantedMask (newAt (1152+i.val))=get4 s18 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<4326 → wantedMask (newAt (1216+i.val))=get4 s18 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<4326 → wantedMask (newAt (1280+i.val))=get4 s18 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<4326 → wantedMask (newAt (1344+i.val))=get4 s18 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 26, newAt (1408+i.val)<4326 → wantedMask (newAt (1408+i.val))=get4 s18 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1434) : newAt i<4326 → wantedMask (newAt i)=get4 s18 i := by
  by_cases he0_11 : i<704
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
    · by_cases he5_8 : i<512
      · by_cases he5_6 : i<384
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
      · by_cases he8_9 : i<576
        · have h := newPg8 ⟨i-512,by omega⟩
          rw [show 512+(i-512)=i by omega] at h
          exact h
        · by_cases he9_10 : i<640
          · have h := newPg9 ⟨i-576,by omega⟩
            rw [show 576+(i-576)=i by omega] at h
            exact h
          · have h := newPg10 ⟨i-640,by omega⟩
            rw [show 640+(i-640)=i by omega] at h
            exact h
  · by_cases he11_17 : i<1088
    · by_cases he11_14 : i<896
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
    · by_cases he17_20 : i<1280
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
