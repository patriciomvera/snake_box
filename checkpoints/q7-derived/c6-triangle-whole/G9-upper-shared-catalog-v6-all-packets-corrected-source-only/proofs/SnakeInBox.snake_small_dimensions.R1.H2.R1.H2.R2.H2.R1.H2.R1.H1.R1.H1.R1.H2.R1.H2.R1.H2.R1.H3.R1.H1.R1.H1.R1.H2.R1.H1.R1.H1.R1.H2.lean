import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0xc1830b193430a19083084150692162d041051c55b051855a05145571854107184410441005e5154c0ba154854a163807101c058615783850b243cf0b403810f2d03f1098344109c2520ec010003f80fc0d2033f019033d018825804ec13c04e013703980e503900b602c40af02b8045 else 0x229109f4169048212c11204448892214884411883301e4078213407521148444205076415d04542287c410e04411a6c434111069d10d474d10fc699112c6a210d8751110069a1e2c4431a7074c0f483d619583d51e203d4194478c1bc86181bbc38e17ac3881d2438a17a47521bb9061) else (if page < 3 then 0x27610c042f50a21dc8774255c9cc255875d1d7894c27090bc42d90b142ad0a1421907b41286ca1aa08e01aa48e2238c65b196866119648b217bc5ee17d088021fc87e26f10b542c10aa428105b41248d7117894725743de0f648af256c8ad0e5c39221f094421e03280c9c32121cc324 else (if page < 4 then 0x2e84e0c3824ba0381ce062d6cb5a2d60e2e2d5ce2d15c4cf931c8bd23504bd033f8b502d3ccf133c0b4d2e34c0c2f08bbf2eecb982e74b932cd8b332cc0b2f2020809286c98e287099243150c443090bf42e50a4426d089417d0c142f90b81e887a52780968277c79125807901e50962 else 0x372cd963ab4d913648d953c2cd9d3cd0d9f3d1cd713a4cd6f35a8f2f35b8e8f3540e75352cedf3538e733c7ce5c3498d253c14d2a3964d0538f0cff3b60d033b0ccd13950cc23a2cea2331ce4f3a1ce343860c163858c153854e112f74bdc39c4bdb39b8bd939b0bd839ace102e88e0e))) else (if page < 8 then (if page < 6 then 0x40c0f4a40b50373cf4f3e40acf233fe10253c94ff740910363c40f123c50f153fb90202858a142844ec63f5cec43f64fd53b14fda40bcebc3a58e9a3f14e613980e653ea0e63406cd3134d0d32336ccda3e84cde3374fbc3f1cf9f3e78fb93ee0fc63ef4fbb3eb0fa02d80b5f3de8f1d else (if page < 7 then 0xa9c2a60a942a20a7829c3b2c6e438105492a54a8429e4a6f29b49f027849ce270c99c25e096e256094d24248e9224488221547d21ea47951dd475f1b806bf199461e17e459a14184720f7c3c10e643590cb828605440c301ecf683da4f6c3da8f6d3dbcf6b3db900b3dc10333dc5034 else 0xe403860e100b502d010b040c0f903d00e8038c058013404601090e143810dc436ca702980982260497f24dc93624c48bf22e0894224886621807811dfc77d1de47421d0473f1cec7331ca46821a0468019e467419c866f19b866919a063218b0623187c5cb17145ac0ac82b10ab02a9)) else (if page < 9 then 0x407d01a3890e23388901d404d010342cd0a3e4cd093f90df535c8c1235a0d663040d463514d433488b9c33d4cf42e64cf23464bde2f50bcd2f28bc92f04bbe2d4cb512d28b472d10b122ce488f2748854214c9c015b43bd22343bf0ef83572520356250c93414843d00f381410eb4140 else (if page < 10 then 0x3c650dd27f02740a3468e2ba8ac12be4a3909850e207d8ac636a4ac536a0da73f290042b84ae52be0ad73bac17d091873c2b980293768ddd3938df337c0e98377082d0db8f411d3cdf2396c12e1c4807a0634c322a58c511328f0a3be0ac339f0fb539ecfb440a902638fce423904f96 else 0x435c6661bf85d04350638434d0cf261c98824848c6231c86e000070018e82c30b1092c43300320358a4d40d4e443b30f7904fc8002b44ace2bd09f43ba09fa3ba82ff1970bfe0b843983788b781f449720930d36391468b24ec45010bca0d233c4392db4ee53758a1f174c5d60dbc05b)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x3a182f93a74d993b40f003c04f023f80d163460d152cace9f3cb4b26246c913243400a0d883600060601181860315f857c0cec339047411b047808b023008f28f0a3b28f49a0274499e26e8a612a049a7147851d0f243ca0df437e438c942437886f22890d9436872a1d1c7864360785 else (if page < 13 then 0x33b4c652ee4e6730ccf56356cd3c38a0c9a32787f61fe054d2e08bf91b94b642cb4c5931480a33e60c9f3004dd3182cc9d3a1413404ccca03d84f1838a8e833154e263d64f553390c3433a4b7933a0b6c3710f173c6cf422fccf573d14ffa1fac58134e0e661fec7ff1fe50073d80d11 else 0x434c45362856e348cae02c00adc127ca651fe87ef2c0422e002029801f8799253c7640d686671be84a412bc49e1b0479a25c049d07cc12508c48411f0423008d083007d039c066c07d021009d06381911ee87bd133c8eb13584ce045c07f1330a981d8cf5830d4d352df0b3a3c38c57)) else (if page < 15 then 0x3b8ca2826cc1e723505e206a44f4081c9b8297464613e103a0cac4f3293c4f5139480f1adc4f1116ca4623384f713e493e29dca691db817705607e005e01570ad81ef23004be078c1e20fe4dd4173015906001560b282bf2ad8b022ab838c2ba0a7e2c78b0529b065e1f98a082c74ad3 else (if page < 16 then 0x23f8458285c60e0664ea83c18cd30bc82f1131418237a0cb03aa8ccc39f8cb20b6817113acc4e31ecd8c06f831a3340da1365cce52df4efe3094c223090c37308c8dc25d012104683f02fb8b8631f8a531fc100e1a986a30bf85a60294303086c79723f05a80a645b236b05b10a58505 else 0x10dc87a0b887c3268c3f312dc65f132079832bc92a247ca59296c3fd0f185b519f471c0700b8e24fcc303328eb016a4986114c78d3b747e80fbc6de1c88c48316c9b21148663104c5b423f49ec332cca523546d7364c43c0a80316098c5aa1c78daf36a867516e8470099c1ff0590e27))) else (if page < 20 then (if page < 18 then 0x1cacb6b06ecd8e0a209ee054c462134828a134c5ab16ccc470fa4ee70c70c280ba8b8710844c710881b20a041dd1f282821f206d5120848a169c4aa113c7c9403cdd12fbcd9b11f028b217ce1a32dc2d234745ae071c1cc191026b169459d191c645192096f132474b192c6551340c3f else (if page < 19 then 0x2ec8be52f8cbe73ec4fa9357cfe33ca8f283ec8fdf3f88f3a178c7b217e09a620388ea2a1ca88326045908e84550a0027508d87ac140c99525e47cf1eac4540a1026029ec22b19dc99924ac9282a186881bc44db315827c070823936c0edc0b6c43b4064ece0c0884a19ec27631e8997 else 0x2ae4d281f18de01040afa08606941ab04ee12c84f61ed8afb27e431327d8238194c21d26c42372bc89cf27dcee62a647af18206581f8cb6a1ff4de437788de0c649fb2b346623ca45f54318d3d0e9c3a425649262d04e803d44f503558bd33510d57258cd483508d783554fdb3f74d3e)) else (if page < 21 then 0x1fa82690f342871a341d10ba01793cd8a0111581941eb84d110909401a245082bf489d405c1a4068c51c0b04ae31c68471282829f06a881b059ca03070c44732d06a7143844e2158aec1c5471607284a711843141c7cc421c74c291f14d9a362472112b84c232a07180da450b2aec232 else (if page < 22 then 0xbd4ea90c74dd7377ceb10bdc2e40b748162eccf0936b4d833634a8f39f4db63948ccf2948e8e3d9cceb28e8b7e2a38d2429507d833a81b52a4499a391c99b394ca0439fc7e71ff0e8a3a48dc72a30a9335a4a8d2dc10183564d1e31fcf4e2884a942b90d82062c4dd1a946a10bbc6a0 else 0x10e612cc7b425ccda6236c2201318af112e4d94)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x10989e026581d107481ec05704ab07350c63a8d0c6073d0c60cc86cb206471e19d08c643190c64318e110bc83343cf02ac431845b092823a04c81bd325097532181ce0608675192c17616b0e9208e08ec328c2b312d04c60fac2471f384ad43181cc0b841f6131d0c608d000107ac7cf else 0x23290c643190c64318e9b07610c643190c643190c6431880743184dc43190c60ab50c643190c643190c643190c643190c643190c643190c6431866b43190c613890c643190c643190c6431842b43190c643190c643190c64318b5e35dc2f00648bb64318c2f43190c643190c607404fc) else (if page < 3 then 0x43190c643190c643190c643190c643181be43181c043190c643190c643190c643190c643190c61f510c609390c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c64318c8743190c643190c643190c643190c6 else (if page < 4 then 0x43190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c635a0d7543190c643190c605790c643187150ba50c64318d6a1f98be043190c643190c643190c607d02b443190c643190c629d50c643190c643190c643190c643190c6 else 0x43190c635cd0c643190c6188d0c6431844243190c643190c643190c643190c6431845043190c643190c64318998431845843190c643190c643190c6205c17f431822743190c61a94c2c35ecd9643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c6))) else (if page < 8 then (if page < 6 then 0x43190c643190c643190c643190c643190c643190c643190c643190c643190c643190c61fe90c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c6 else (if page < 7 then 0x43190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c6 else 0x43190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c6)) else (if page < 9 then 0x43190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c6 else (if page < 10 then 0x43190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c6 else 0x43190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c6)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x43190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c6 else (if page < 13 then 0x43190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c6 else 0x43190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c6)) else (if page < 15 then 0x43190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c6 else (if page < 16 then 0x43190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c6 else 0x43190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c6))) else (if page < 20 then (if page < 18 then 0x43190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c6 else (if page < 19 then 0x43190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c6 else 0x43190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c6)) else (if page < 21 then 0x43190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c6 else (if page < 22 then 0x43190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c643190c6 else 0x43190c643190c643190c643190c643190c643190c6)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then (0x104062029008f101880b4023c4082031016c101880b4023c406202f016e202f01680465e11f8203f01880bff01780ac04f2d088fa02d0128037680c405a025c405a025006fa0310168096d015809401b880b4056025fc07602f015f602f015802f580bc05a02bbc05a02b005ca422304072031014e901880a404b880a404a009e4062029012e20290138097f01b80bc04fb80bc04e007dc052027003ee02f014809e940ca02d012e1020808403384042019008e1020808403b8404201d008c1010807c0330404201f00ec7c2230407e02100ffe01f00d805ef80fc04201ffc04201f007fe03b00f806ed807c03600bb601d00d802fe01d00d802ff01b807c02f5c06e01900bd700c805c00f5c03e01900bfc032017003fe02f00f803f1016804401b3405a011006cd00e804401b6807402200d9a011006802ed0088034017d008803401724052019004c9014804401324032011004d2019008802648044012007,0xb010ad30aa50a770a490a1b09ee09d809aa097d0967093a090c08df08b208850858082b07fe07d007a3078d075f0731070406d706aa067d0650062305f605c70599056b053d050f04e104b3049d046f0442041403e703ba038c035e0332030502d702a9027b024f022201f501c70199016c013e011100e500b70089005b002e0000) else (0x61028813c09b4f0a0d3c23f4f088ef027812c08fac09e04b005db027812c017ac0b604f025eb02781340976c09e04d025d24223a4092047022e7027811c00f5c09e047003e702b813c08f3c092047003e7027812408f5c09e049023d0425f41096d0423f41088cfc2670207f02080fff80fc05e01ffe03f01b807ff80fc06e02ffc06e02f00fff01f80ec03ffc07e03b017fe03b017807ff80fc076037fc07603700ffe03b01b80bff810407e01ffe04101f80be080fc05e01ffe04101f80de080fc06e01f8203f01b80bff810407e03b8203f01d807e080fc07602f8203f01d80dfe80f405a01dfa04101e8077e810407a02dfa03d01d8077e810407a03b8203d01d8076080f407602dfe07b01f80efd80fc076033fc076033015fe03d01d80cfc8104072019f204101c80a6080e4052019f204101c80de080e406e0198203901b80a7f81dc07e037ee03f01b80ce62125,0xa8b0a5d0a470a310a1b09ed09bf099109630935090708f108c3089508670839080b07dd07af07990783076d07570741071206e406b60688065b062d05ff05d205a40577054a051c04ee04c0049204640436040803da03ac037e0350032202f402c60298026a023c020e01e001b301860158012a00fc00ce00a00072004400160000)) else (if page < 3 then (0x1fc0fa07b035de42e3790b0de4283e40ea06901cc081e40ea0398103c81d40b30207903a81a7c81dc0ea059fe07703380dff81e40ee037fe07903b815ff81e40ee067b88586e214fb88536e2149b88506e212fb884b6e2111b803c010007103701b00a0030de06702780bff81bc0ce04fde06b02780bff81bc0d604ffe071037813fe81b409a02de206d02680b7e81c40da02dda06b02680b7e81b40d604df206902480a7881a4092029f207103480a7c81c40d2049f20690338127881a40ce049f2071034819ec214fb08536c2149b08506c211fb08447f817c0ae04fc205f027807ff81840be057fe06102f816fe81840ba01dc205d0268077e81840ba04dfa06102e816f081740b604df206102c806708164092019f206102c8127c81840b2057c205902b81278814409e011c205102780468813c092011c205102781268813c09a011,0xa2109f309dd09c709b109830954092508f608c8089a086c083e081007fa07e407ce07b807a2078c0776076006fc06ce06a006720644061605e805ba058c055e0530050204d404a60478044a041c03ee03d803c203ac03960380036a033c030e02e002b202840256022801fa01cc019e01700142011400e600b8008a005c002e0000) else (if page < 4 then (0x5882a414a089b905882a414bd20a90538296a414e0a5044dc82a414e0a5b1054829c14bce0b7053821f9c15e0a7043db82a414e087e705782a414f5e0a9053821edc15e0a9053f282a414a025df04f826c12f3e09b04b823eec13e09b045dd827c13a09b9f04e826c117ae0b704f825f5c13e097043db827c12e087d704f826412f6e09f04c825e7c132097043e8824411a089d1066824411b9a0ad046822eb413a08d045ce824411a08bd10648244113920a904c8226a4132091044e482a4112087a904c822410f52091044821e64122089043c081e40c20418103e81840830207d03c81c6040fe071030c081fc0f20718103f81f40c37f0bedfc2f37f0b8dfc2c37f0a7dfc2837f09ddfc25f7f08fdf42e37d0b0df429ff40ea05d01efd03a81b407b0207d03a81b7e81ec0ea05dfa07b03a81b7f81ec0b603bfe07b035816fe81ec0b603bfe07d03d80eff81f40f605b,0xa8b0a5c0a2d09fe09cf09a009710942091308e408b508860857082807f907ca079b076c073d070e06df06b006810652062305f405c5059605670538050904da04ab047c044d041e03ef03c0039103620333030402d502bf02a90293027d02670251023b0225020f01f901e301cd019f01710142011400e600b8008a005c002e0000) else (0x6082f41720a1ff05f82bc13ffe0bf05b82befc16e0af04fdf82ec15e09fc105f82bc13ffe0c105f82df0417e0b704fff830417e0bbc105f82ec13f0107e830417bfa0c105e8277f41820bd056fe82f417609dbd05d82b413bfa0c105e82ef0417a0bb04ee082f41760adfb05d82cc137f60bb05982aeec1660ab04dfd82f41760b3bd05d82cc1377a0bb05982ae020f906082e7e41820b9054e082e4152099b905b82a4133f20c105c82df041720b704ce082e416e0a9f705b82cc12fee0b7059829edc1660a704bfb82e416e0b3b905b82cc12f010788304163e20c10588247c41820b1054e082c4152091f106082c415be20c105882bf041620af048e082c415e0a9c105882bc15bde0af055829fb417a0ad052de82b414a08ded05882b414b620ad0528236f41620ad052d882b41560a5eb05d82ac117d60af055822fac1760af055dd82bc15608beb05d82b4157760ad055822fac15e0ad055d782b415608bbb05782b4157d20b90548296e41520a5044f482c41520a5,0xbc30b940b650b360b070ad80aa90a7a0a4b0a1c09ed09bd098e095f0930090108d208a308740845081607e707b80789075a072a06fb06cc069d066e063f061005e105b205830554052504f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 8 then (if page < 6 then (0x3fc1f60f7077fe83d41da0bdfd07d83d41db0107e83ec1ebfe0fb07582effc1fa0fb05dff83f41f60ebf907a83a41730107c83d41b30107c83d41d3f20f707a82e7e41ee0f506cfc83dc1ea0e98083e41ee0f5f7073835c16ffe0f706b82dffc1ee0e705bff83e41ee0b7ff07c83dc1affe0f907b839e000f107703b01d00d00384001e20ee07603a01600708003c41d80e806802c00e10107883441630107883a41a3e20ed06882c6020f10768347c41da0e9068f883bc1a20b18083c41de0d18083fc1e20efff07883bc15fe20ed06682b7f41e20ed056fe83c41da0cdf90748324153e20e906482a7e41e20e9054fc83c41d20c9f1074839c153f20f1074839fe41b20c904cfc83841b2099e106c835c133e20d10648247841a20c9048f883841a20c9f10688334123c20d10668247c41c20d1066f883841a20cff1068833c193c20d10678327c41a20cf066f0834419e0cdef06f834419fe20ed0688337841ba0d1066f6834419a0cbe106c8344193ae0cf063821f9c1920c7043e883341920c580830417a0b9,0xc420c130be40bb50b850b560b270af80ac90a990a690a3a0a0b09dc09ac097d094e091f08f008c10892083b07e4078d075d072d06fe06ce069f06700640061005e105b205830554052504f604c704980469043a040b03dc03ad037e034f032002f102c2029302640235020601d701a80179014a011b00ec00bd008e005f00300000) else (if page < 7 then (0xce0480138021980900260043201200480085d0240074010ae04800b8021580900160043660b2d980cb4a0a4d2809202081ff03ffe81f7ec0f7f2079ef037f681b7a40d3ce067e1030ef817f740bbb2059d702be881473c09f9604bc9024e3811efc07f7a03dbb01ddc80e6dc06f62031af017d680b6ac05752029a7013d080867c03f3a01d9b00dcc80665c02f220118f007c68036240130e0078083c41c20c18083e41c20c18083e41e20c18083f41c20c18083f41e20c18083f41f20c18083fc1c20c18083fc1e20c18083fc1e20e18083fc1f20c18083fc1f20f18083fc1fa0c18083fc1fa0f1,0x740071106e206b3068406550626061005fa05e405ce05b805a3058e05790564054f053a0525051004fb04e604d104bc04a70492047d04680453043e0429041403ff03ea03d503c003ab03960381036c03570342032d0318030302ee02d902c402af029a028502700240021001e001b001800150012000f000c00090006000300000) else (0xb203900cd9010806790108066100c80272017004cb015802e5806c0172c01e00bd803c017b006802fc01a00b9c01e0078e009003dc012007f004801f8b1c0f811bbf621ac7581a77f81f807e03e7f03e00fc078fe07001f80c1f80e003e0183e01c00780307f01f80abf807c02af001800abfc0ce03f013b8019c0600277003300c004cce0660138099fc0c803f0123801900600247f02e80fc03af805d01e0075c00ba03000eb3817404e01d7f02d80fc036fc05b01f006df00b603c00db8016c06001b6702d809c036ba05b00e806dfc0ae03f00bbf015c07c0177c02b80f002ee0057018005d5c0550176702b809c02ecc057013005d900ae02400bae815c03a0175b02b806c02efe05601f8059c00ac03000b2e815803a0165702b005c02cfe05401f8051c00a803000a2b815002e0147f02400fc010fc04801f0021c00900300042400aa010,0xa400a1f09fe09de09be099f097e095d093c091d08fe08e008c0089f08800862084a0832081a080207d307a407750746071706f506d306b106820653062405f505c6059705680539050a04db04ac047d044e041f03f003c1039203630334030502e302b402850256022701f801c9019a016b013c010d00de00af0080005100220000))) else (if page < 9 then (0x1ee0ef073f783a41cfea0e5052f6839414bd20e5052f5839fac1cbce0e5f706b825f7c1ae097df06b831f641ae097df06c835e94147ba0bd04ede827411bba0a104ede828413b4209d046ee82741377a09d04dd08274137b20a104cd08264113b209904bdc826412f32097044d0826412f3a099cb055822eac13608bcb047822eac11e08b9b047822eac11a08b9b046822f1c12e087a704b821f1c11e087a7047821e5c11e087a5042c5821f781ac097bc0da06bee067023ef033811fb81bc0cfd40ca025b604b00dfb02d812ef816c037740b601bbe05700bf702f815ec815c02f7c0b2057ea055940477404201df404201d8403a00dba01d00df403600d,0x7f107cf07ad078b076907470732071d070806e606c406a20680065e06490627060505e305c1059f057d055b0539051704f504d304b1048f046d04580436041403f203d003ae038c036a03480326030402e202c002ab0296027502540233021201f101d001af018e016d014c012b010a00e900c800b400a1008000600040001f0000) else (if page < 10 then (0x8003e41ec0e806c02e3771ac6000fd07883b81c80d00580288108070aa804f017803f0015006802100f0070030010afe0ae0174001c20d006082f816809f04251027c12208f0426941e20e906482b0144084d283c40e355009e01f007f40381cb80d604f01800bc05a02600767828813e08f0427f837c13f5e0a204f823c109c20df04fef833c13ffe0df067ff83841bf6809c04c0213041680a104f8213841820b40508213041680a10488213f01f00f507202d34a11005b014006c030010004401d55003e011007e9416c06a03300db841680a104f8212aa002800dde0e406782bc145fe0ef07202bc145a505682a7fc1e20ef072028bc41de0e4067828b4a0e5056f883bc1c80af051694182041b5057f00e0062000fd07a03b01b80bcd980ec06fd40e6072028a000f907a03c41b00b8054d3019806c02a8140019a501ad380dc05e028013c0940078f017804001f00d005801d7c0a004f826812c08ea204502181097c0b005782a814c08eb002000c205b02c0140041b305d82df4a0b5af051024411e084fb07582afec1d60cbef07582afbc1d60cbfb07783afbc1da0ebe7063829fdc1ce0a7ef073829fbc1ce0c7,0xd8c0d420d2a0cac0c7a0c180bf30b8f0b530afc0ad90aa70a8f0a2b09ef09cd0991096f094d092b090908da089e0862082607ea07790747070a06ce06a9066d0631060e05d2059605730537051404e204980475044603ef03a5038f033802e102980269022001c901a6019001540132011000ee00cc00aa00880066004400220000) else (0x3391886fc82d015c0340176222fc82d00697e8ba20a80145fa2e9dfa2e882b00597e0ba3698affc08dda0e00306ef07001835883580ac054d6069b067013b4e833809d97c190048c460b601b62005a00d2fc02b00595a8aaa09000857e0480043621a6c0a95f8aab55010c0840035540450210015b20d281d3641a507a57f0d282b0151740b605a02cf901900c5fe06602b00fc011006e00103401900be05a02c015e0a204f8244109680a104f82441090007a83901c20de06802d0140084f507883b81c80e106f03401680b005102801080708083d41e20e407082d2000f107703901a00cd05802881080708083fc1ea0f107202d2d30184042011b803c010007103701a00a002dec06e03341940c40465a6010807c023c20be05e02dc16809f04d02301080198003fc1dc0e406f02f816e0a2f907882dc1600a905302230016c0ae03f80ff380fe06102fd54027804401f7c0bc05d82c815409aba21a505602a34a0ae05602a005da505602a00ab88c36604101f807ed3018404201fff07883b01d00c105781c380120071028813ff817403f017807fe41c20b8050026412c0888083d41c80e106082d34a0e406082c415e0a2fe0700300102071c440a801469405a029b4c01c00c5200d0058028012401e007,0xe9e0e860e470e150de30dcb0d990d810d690d370d120ce00cae0c890c640c3f0c1a0bf50bc30b9e0b790b610b2f0afd0ada0ab70a850a560a3409eb09d60959091d08ac080807be074006f606c40660061705e50568050404ae04720443041103c803960359032902ea02b80262022601ea0194014a010000c4009f007c00570000))))) else (if page < 17 then (if page < 14 then (if page < 12 then (0x3f01e00ed0750390159580610160084023fc0ef072833815d820bf05a02cc13ffe0c105f82d0167f00f7073035816dfc0f7073035816dfc0f807b835816dfc0f807b83981adf00d906b0320131f00e006c8358131c00d906b0320131cc0d6067031c10dfc0f0077833815dfc0fc07d83a8175cc0b6057029c10d7503901680ac0549981c80b405602a43c0e405a02b0152a00d004401c00c002800d3302a00d003801890815006801c00c48404400a00353c1d407a03701b00d604a0155fc1d407a03701b00d604a0155c41d407a03701b00d604a0155fc1cc07603701a00ce0460135c41cc07603701a00ce0460135fc1ac07602f01600ae04600b5841ac07602f01600ae04600b50413805c01e008003a01a00644413805c01e008003a01a00658413805c01e008003a01a00644413005801c008003201600447c13005801c008003201600458413005801c008003201600476a3a081cbb41cfc0e5d0c0e5d08e060ea07201a80c9d00e2e0ea03574238183981c806603274038b83980cdda41fc0f803f01e3b583f80fdc58dda0e40325d22d48288045740b4e0a20115a82bf827003969813801cb5057f04c0062d30260031cf8e2fbb8d8a0d602b6ec362e9c339832009197c19804cd3865fd34673c420ba05b00e806d978c420b601b62305d00eb2f188f2f188417403a,0xf660f1d0ee10ea50e690e2d0df10db50d790d3d0d010cc50c890c4d0c110bd50b990b5c0b1f0ae20a8d0a500a1309e3097f091b08b7085307ef078b072706c3065f05fb0597053304cf04aa0485046d042103ef03a303710332030d02db02a902770245022001ee01c901b1017f01670135011000f800e000a1006f004a00320000) else (if page < 13 then (0xf606f03601ae0c604b77037819e0ca063023b2815409a0470230117f40ee07603ac1940aade050027c1340960474001fe0fa077037817df80bd05d02d015809cfa05f02f01760b204d7b02f81700b7059029bc01620ae05602a0121e00d10670330190090be05e02e01600a002040017c0b805802800812403200d0058028012f403601920c60620223b01780b005682a81193203900e806c034019d8028012208e04602231814c096047022010fdc0be05802bc15408eee05802bc1540a60476402a01300900448023c01c00d10670330191e00e00688338190090ec06e034019a0ca0467202d01580a8052828ba81740ac0558228055c00d10670330190090fc07803b41c80cc0566602b013809004680333015809c0468228019e00e006883381980908083f81f80f00700302000f907a03a01b00b8f607703a01ce0c60537e03b41d40e406602b3b817c0b0057829811ddc0be05802bc1540a68003fc1f40f607702fa000ff07b03b81bc0bede05f028013e09a04b6f02f813e09a04b023bd817c0b805b829812dd00b805802a414c088f605f02dc1640a604b6c02e014009904b0222000e106f03701b00a0f907b03d01d00d805c4001f20f607a03a01710007e83e81d80dc05e6e02f014009d04d0232000ff07d03d81bc0be8003f41f40f407602f2000fd07d03d01d80dc8002f81700b004e81039816c0a8053821804df40be05d82c815409afa05f02f01760b205540017c0bc05c02800810005f02f01700b002040017c0bc05802800810107f03f01f00f00704041fc0f80780380181f00b905b02d0150098,0x1254120b11c21179113010e7109d1054100b0fc20f790f300ee70e9d0e530e0a0dc10d770d2e0ce50c9c0c530c0a0bc10b780b2f0ae60a9d0a540a0b09c20979093008e6089c0853080a07c10778072e06e4069b0652060905c00577052e04e4049b0451040703be0374032a02e00296024d020401bb0171012700dd009300490000) else (0x5380dc05e028013c08c00b8003fc1dc0b7059827c11d0007f83b81c80bb051027fd416c0b405982940ea025f106482e01600a905302678417c0b404f826812c084f107202d01620af0528213901680b10578294122084a003000fa03e01c00c00410007c839c1b00b705481e2000ff07c82f016e0a002040017c0bc0548294140040f107203041680b105282129c05e028013c09404600743809c02e00f003c01400698010006202e01600a00211002800c002200e0060022f808003e81d00d805c01e5e010007903b01d00d0058bc02000f2076034016007120030010004201e00e00627c07e02000fc0740360175d00f807803a81c80c8034a0030010003e01e00c004140060020007c03c01c0082800c004000f007003001050018008001f00f0070030be02000fa07a03601700797e04001fc0f4076037017a800c001f00f00700300104b80dc03001780a804c00e9601b007803001680a80194e03701780a004f023003a9c06e02f014009e04a0235f810007f03d01d80dc03ea701b80bc04f025011801d4e03701780a004f025003a9806c02e014009a04a0224b80dc03e01780a804c00e9d01e807c03c01d80a80351e02f00f804001f00d003a20050010004401c00c0044400a0030010004401c008a401a00b005002481180111e02f008003e01a00b003a3c05e01f008003e0160075f810007f03b01b80bc03ebf02000fe07a037017807d6004001840bc05c0280082c008003081780b805802858010006102f01700b0020b002000c205e02c01400411002800c0040011007003220050018008002200c00458010006102e01600a0020ee05f02c015e0a60430212f008003c81d00d005801c7f83d81e20ee07082fb6417c0a004f825811dee0d705f028013e09aef07382e01600a90446082a413e091046021ffc1f40f906f030416fe20e705782a815208e,0x1557150014a9145213fc13a6135012fa12a4124d11f6119f114810f2109b10440fed0f960f3f0ee80e910e3a0de30d8c0d350cde0c870c300bd90b820b2b0ad40a7d0a2609cf0978092108ca0873081c07c5076e071706c00669061205bb0564050d04b6045f040803b1035a030302ac025601ff01b6016d012400db009200490000))) else (if page < 15 then (0x34a10007f839019e0c1059f8030015c08f038e941ca0a8035019b58858029c08003701840a8050027808001dac40c205f02a013f8185c01ea0f007202000ea0710370140060029afe1a50a0030010006e02f00f806002f014808003e00eb505550480104043d08e0655409703900dc06401f00c005e02900774038b81a80cdd042020e103e01e38185c01e008003c81c40dc05001800b6bf869413c041010ec834a0fd07cf003380e2051008e941c00900208087a083d40f807803ada60480104043a505d024008203a010ff03d410207503881078b83f80e407103780bf4a09e0480104043ac40be054027807f4a0738003841bc0b405002100e2051027e941c009e0208086e8069413c041010da602af4107e01f3a083e00f174434a0b60540104073698aa811002800c005a020008803ad305e02200f804001e40ec06102800e006202901280800360110074001fa0f907b039017c0b705a02c014a0a204201e008180090028013407c03b01c00b40400110075002200c0040014008203e018006402200ee806683241820b405802a414409104200429c0ce03901b80bc05402781340920220076941dc0cf05f02d01440a004f821009ddac2c010107f83c40c205002681240410007f03701840b605002780f804000e8003f81b80c2057028013c07c02000777034019e0be051027c11c084027007bc41dc0e905f02ec1600af0548294145dc0e806082dc1600af054823c108028b4c554088014006002000d804401d698aa81100280124060020008803aaa04400a0030016808003201100755408802400c204f01800b4032011d006482d01600a2050024411c010d283c41c80be05a02bc14408e0427702f81700b705902c015e0a60426941bc0be051028013e08e0425e010007903b01a00c203700cf883b81c20cf05a028813e084ff07883901c20be05d82880fdbc0d6050027c134098047021bfc1dc0e807382dc1600af0427d03d417c0bb05b82680fa079e8470305a029410806a03300b6000d905f02e01680b00420102000f107703341920b005101c2f816c0a004f826813008e0436941c20be051027c122084,0x186e181717db179e171116d216381584154514ab1479143a13ba137b134b130f12d212931261121711ce11821145110610f0107f104210030feb0fc60fa10f550ee20e070d550ccb0c400bb60b2b0aad0a2d09b0093308b6083907bc074906d6066305f00580050f049f043b03d70374031102ae024b01e80182011e00ba00570000) else (if page < 16 then (0xce06602400e2051fe06002e807e01ff00386941f60ee07202f81740b705802bc15802a8003e81e40d006102f015c0a0038010007c03400ed284001fe0fc07c83901be0c105f02ec16c0afd284001f20f6072030417c0bd05d82df4a100072030417c0bc048eee362869410007d030814009e0300100047771b1434a08003c81840a004f0180080023bb8d8a16004001840b00500278083110694220050018008002200e8003fc1fa0ee072037817c0a2d2837817c09f048e942000ff07202f81760b7057e941fe0e405f02bc123a507f83901be0c105b82c015e0acd283fc18209f048eee36286940c204f01f00c004001f008da60880140060029010004401d6980c2041010f7039017c0b005782a414a08ed283841b20be05e82d813e09d047e942000e106f03441920c105e82dc15209fddc6c52d3047809e03e010007c01d88834a04101880474a0e406082c4123a5067830417c09fd283841820af04fe941c80e106082f81760b805b82a413e0968003f81f20e406c03241700b60548223f81ee0c705b7f03c01c80c105782a413e0910476082f817a0b6054828013e09d04c024411da507202ec16e0af054827c1340910476941ee0be050027c12c08ed282f816e0a904f826412208eddc6c503f817c09fbb8d8a07f030817e8209c02f816c07803b01000740193808003081780b805001e008003a01a0066940fc04001f80e806c03300f7803b01c80e006703341940c80480233a01c80d80648318111fe0f007203841820a804f823f4a0ff07e83d41820bc05d82e415409f03ac0017c0b80568294140040d986941f00f50725a70d282e813c03f017ecc1c009e03000fc05fa504f0184042011ba21a501600a33813c08e0280110060014009aa812c036019c07e03c01800bc05a027008ecc2f812e07802000fa07103701540a002f016803af808003e81b00be05b01e6941fe0ce060827c120071028e220d280b0051a504800b0050010b803e01e008003e81c40dc05001800a34a0ff07e830416c0b30548282e00f807802b010007d03881b80a00300145a804f02400c20210085d00d28278120021,0x1844180817cc17b7172c168815f01572151b148e1401138e132812c41287122311d91168112b10ab104510130fb00f3f0eb40e410e020dc50d880d4b0cc00c420c130ba30b190a9b0a4409e009a1096208f1086708030786073d06da064f05f805bb056f052504e804b6045403c7032202cb0267023501f8017a0116008b003f0000) else (0x1b307f01f807e02f00feee36296980c205d02c8127771b1434a0c004001840a004f01f00c0050020008e9417c0ae04881fc09c04101ff8039015c07f0378193661a5072033c1820be03f80fc03dac42fc16004001fc0dc06102800f804197c1f80f007203801b80d106703281900ac04881a405bac4b5057f0b002000fa06102f01500a0020be02000fe07d03601840b603cd2833c17c09f048eb103f81840be054d6205a02b0153a086941820be05802a414007c03c74108083040f8078f006702f8152061028807b4a07c03a81900c205a02c8150039a503201840ba05901d00e406c028c105e82b80fe07b03580bb4a05501d00db4a17f04001840bc05001f008003e00ed2839017c0bb05c02dc1600af0530238113bb8d8a05a02b6941c80d0060824411da5072033c17c0af048e941c80cf06082f815fc5c2e01010780304122080037014006002d0146941c00ac05401834a0e503f80fc03fb209704001fc0f007082f815209f03f00fc077b20d282e8167a505f02ec16e0b0054827c122040f007082f815c03100f7802b8120031cbc1a507203841820be054827c074036d2838417c09f0476941dc0e405f02c015e08ec441a5032ecc15c07f01f807f8183c01d40e403680b777069418009004001fc060028010007f1103c015c031014670320120071028f8039019c07f037e941dc0e405f02bc123fc0f007203801820be05802bc14009f048eb103f817c0a804fba20f002080c74a0e105f02bc13ffc0f007783901c20ce06082f80fc03100fecc12003a01b0042e00f0066032015808003c81b80a0030008e941c00ce030007c01f7007e03e01e00cc04001b80a003001680a3660fc03e00e806da5080030417c0b305802b4141a5080030417c0b305802a4141a505701680ac02ecbc1a505d010407a028d283f819c05f00fd6a067024003e00fd600f0067033019008003701780a0030014003a3e0c0040014007c030014809404001100777837c19c0cb05f02c015e0a6,0x16bd1673161a1573150f14c6145513d513211294123011f311b41182110f10d0107a10090f980f420f120e940e090dd70d8d0d430cf90c5f0c220be50b4d0b1d0aac0a630a3409b40977092008fb08be087207f207b30777073b06f10667062805f605b9052f04f20467041d0392035502f1028d0250020401c7018800ee00630000)))) else (if page < 20 then (if page < 18 then (0x31186cc0740368003c01d00e407083781b00d106703181400900446b10d2853823c06e02a014009e03e010007c01db30d284001fe0f9072030415a09fd283fc1c80c1057024001fe00e406702b80dfac4aa811e07f830417e09002f008003e0100076b1030817c0a801fd625d00d285801ea09e04001d40c20500106942000ff07202f815c09e007eb12e806942c009e04001f40c20500106c82e00f005702000dc05001800b8051c5c2e010107f83c01820800370140060028d283fc1820be04f823b4a0e406082f815c04e017007a020ff07a83901820b4c440f001880474a0ff05f027c12208ec445540d284400a003001780800230107c83d41c80c906302235896982c00f504001d40c2054028008003fac4b4c16004001e40c205e02a0140041ac4b4c16004001f40c2054028008003fac4aa811e02f015007c037010007c01d5a815c090027803f4a11005b027812005002080fc06002c010003b2f069416c09e02080febf024009e00fb6057027808203ff00480104063a50a003001740b604001d407c03001600834a14006002e816c08001f00c005a020bf01a501600a2fc06942800c005d02d810003e0180083661a5057010407e01fba057027808203fd986941f80f50727e03ec1c00dd050f803b01c00dc06883381940900466942000ff077039016609fe8214007a830010007b03a80f806002901069419c0ae04f003f39833819007f02f8123901bc0d006782bc14ba5072034015e0a0048cb00d803b01800b405401d008e941ea0e4070834019a0c9054827c133c0c29e0f004001fc0dc05e02800f8060028d6214f04001fc0dc05401f008003e00eddc5a60d284780fe03e010007c01db20b803c01a209104001b80c005001800b6d304b0220090036014009a04901d80c005a020007e941ca02c01469415c02e01600a3a01c5c2e00f004001e40dc05001800b74e05c01e00d104882000dc06002800c005b97c2e00f0070837814008003e01b80a0030016e230d285f81820bf04f82000fe06e032017b2f96982c00d104882000c205e02a0140041a50bf02000fe07503701900bc03e01d80df8186c82e00f004001b80a0030016df010007f03e81b00c204d01d80b74a16007f034419e08003f01d40c806102f0140041a505f02e41660ab053828013e08e,0x1a461a14196f18d51864180d17d1173716f8166b160715871509147c143213ce1384135213081295123e11b1113110b110310ff20f5a0f0e0edc0ea00e710de60d680d360cb60c6c0c300bf30bb70b470af00a630a2609da0991094708e3086507d8075806e5065a05b30583054604c60439039f0312028501fa0187011600710000) else (if page < 19 then (0x6b82e813809b0456b033c19608bd6066832c117d60d6065822f7c1ac0cbea06b83381980cbfc06e835c19809cff07e83ec1adfc0fc07d835c175fc0fb075035c175f60d6065fd837c1adfe0fb075835bfc1f60d605df030b804041e00e407082000dc05001800a7a11a742e20e406702000fe06e03201500a003ef00720380150080014f0307f03c01c806f0327f03c01c80e006701bc0836004001840bc0550287802a013c080f006082a0101e00e004f0242fc86cc34a0e4070830407e01fe8469d0b8839019c08003f81b80c8054028013c01d88c36607f01f807f4a0ce04f024009e00fd282b813c090017803fa11ac42e20e404001fc0dc06402f01500a004f00774235885f829c0e404001fc0dc06402f01500a004f01f5a60480184043fc0f004801f80c3fc0f0072030412207e03781900c1b30d282b813c07f01fe942e20e4067027810007f03701900bc054028013c07d978c421b303f80fc03f88834a0ae027803fc00c204f00f803ff81e00e004f01fb4a17e0a702000fe06e03201780a805002780f801d4e07f03c01c80ce04f02440fc06e03000bae803c013c061d3a0ce03f817c0a9ac41fc072030817c0a9fe0f0072030415009104078038015c09e0175f010007d036017007e03b019f80083660ff07703a81cc0cf05a02c015e0ac054023aaa053029006c03401700b0050026812401f88caa81b308f01780a803e010007c01dd08d625540a703940dc05e02a014009e00ed284001f20c105f02cc1600a0d283f41820bd05c82ced315502c205e02800f806002000f80471186cc07e02f00fe220d28396000ff07c83b81bc0be05a02ce50068024810406e0300148098023bb8d8a554035813c096047d282b80ca02ead40ce04800bc01fa508003841bc0be05e82d814009f04e823fa083fc1e00e4060827c102061,0x14f714bb148c145d142e140c13d013941365132912ed12cb12a9127a124b11be112410db108f10390fef0fc00f910f620efc0e550e160dcc0d820cdb0c270bf50bb90b490aff0a4d0a0109c20986094a08a5081a07e807a9075d070706cb0667065205ba052d04ad042003bc037202f202b3028e022a01b90160013000f100660000) else (0x3c41dc0de067832414408e0424001fe0f9074035c152099c461b303f810407ffe0f1072038417c0b4059828b4a09e00f6941ea0f107202f81760b705782b4144084e847032aa04b81680a504201b807c03001780b401d74434a04101880bfa11c0cba21a507202100de04f017e941e20e40578278108041010f4235885f81c808003f81b80c806102a014009e03e0106941a20cf04f0104043d08d625d10d285f81c808404001fc0fa06e02f015007da5078839019e0be057828810900078839019e0cd0580288108070ba21a501880bc0230007a83c41dc0e406803041680a505102100e1ac4aa814e03701ac0bc054028013c01dd08e0617f07202d014a08403f81b80cc064027813407602de846b12aa05381680a504201b80bc054028013c05a00eba21a5032eb12aa05380dc06702f01500a004f0076942000e406082f81600a90500213a11c0cba21a5073839010806a8003d41e20ee07203401680b005482881080708083d41e20e406082d34a0e406682c015e0a20500244110084e846b10be839010007f03701900a805002780fb4a0f507803a01c80c105f02c015e0a9051024411008401565f07803901c00d1067030417c0b405802bc1580a9052828812208904201a408002def07403901820be05c02d01640b005782b01520a205002341100840207f03c01c80c105b82bc15208e0446942000ff07c03d01e20e9073039017c0b005101034a0ff078839019e0c105f028b4a10007f83e41dc0e406082dc1600a2e8470307201fc0de064027dd10d281040620118003c41dc0e407083341600a204201c2f81780b7051028013e09d04d0244109f80cc03881b405bf80fb076835c175e00e404882000dc029bf61a5fa07083781ac0cd065026afe0d703d01780b805b025006ac20d703d01780b805b025006b771b141ae05ad620d702d0153b81d40de06b833c11c087fc07d03781ac0ca05e82e81680ac8003fc1ec0ee06b02fa000ff07883ac1bc0d605f6f8358137ac09f04d822f5817609d04dfd8358137ac05bd605d827c137ac09f04e826ff41ba0d604eee8358137be0dd06b7d83741adf40de06e035819409a,0x1882181f17c8178917261703167815d11592151f14bb140713bd130912a5123411f5115d10dd101c0f680f430ec30e520dec0d540d0a0c8c0bf20b330a24093f08cf082a07c6074806ef06b0063205b50579053d04f404dc0486042203be038c035a03040294024a01f301d101a201730151013c010d00de00af008d006b00490000))) else (if page < 21 then (0x8002f81780b004c81031106941e20e405f007c01fac4b5057f0b003d410007503081780a002000ee9d0d283c41c80be04f826812c090007e941ca0ae017742358955029c06e03201500a004f00f803b4a11005702780a004101880b8040011b4c1a508802b813c05001800b80400110074001fa0fa07a03701820bb8003c41dc0ec07003381980b004801c34a10107f83c41c80ae01f807f58955034a14e03701900bc054028013c03801800774235885f829c0e404001fc0c805e02a014009e03ed385a60d285801980c804001840bc0500105a60b0033014408003e81840bc050010007f2f838019805d02b622057028805d88815c0a2017008b1106942000f507883b81a00c105102134e033014404cd906941cbac410007203701840a805002780f804402000f803ac208003901b80c205e02a014009e03e011008003e00ead60b4051008b110288120010cf05f02dc1680a2050027c109a502880e806db1434a0fe070017c03f0007c83d41e20ee06802d01600a50387f82fc12003a01b00435896981ea0c004001d40bc05402080f8060029010007c01dbb43641a507f0380102041b4c11f060020007c03001680940400110074001ea0f107703401680a504881c358969823c05e02a00f804001f0076230d285f81c808003f81e40dc06402f015007c01fd283c41c80d004f8247a11c0c1c806f032013c05fc5c1fc0e405a02b8144072037819009e022fe057010407e01fce610007883901a00b405782940e004c0244001ea0e4070834016809f0426cc19004801d00db660cc02600e806d698aa811e02f016c07c02000f803b11169834a14006002000fa03e018008266072030817c0a801fc441a501880bc023b307f01f8074036f1072034019e0a504f823b660e003000e806da507883901a009f048823b1106941e209f03f810407fa5067830416609f8003fc1e20e405b828813f0007f83b81c80a204f80e806dac434a16004001840bc05002680e806c020d625a60b002000c205e02a014009a020d005a02c01520a204f8247660ce02700e806d88818003400e00631115fc1440340117883901bc0cf066828811c084d625540a701b80bc054028013c09200e,0x190c18c2186917cf174f171f169216141587153014b2144e13a71300127311e611a71175113610b6108410610fba0f080ed60ea40e410e110dc50d470cfe0c3d0be40b570ae60a7309cc09820929089c086007d3076f073206f50682060205b80579053c04e604a9045203f903bc03650301027401f4019e0161012200e300800000) else (if page < 22 then (0x3661a507e03e01680a204f02000f20610278104040011d284001fe0fd07c83c41c80b6057e942c00f1072038019c0be05b02bc082036008c001fe0ee07203781680b3057828a000ff07703901bc0be05a02cc145a508083c41c80c105f82bf58988834a0cf057827c040011d386220d284401fc0cf06002bc052020008f0331106941fc0c0037014007c02000f8047a083f81ea08103a81c8083a507883b81d40e405f02e016e0ac055822b4a10007f83f41e20e405d82df4a0ff07e83041760a90506942000ff07c03d41bc0be05c02a414009fd284001fe0f506082f816c0b1056827f4a0f506082f816c0b0040e942000ff07a83c41c00c105f02d81600af0566942000f506082f81600a0d284001fe0f507883801820be05e02d81600a9d284001ea0c105f02c0123a507f03d41820be05b82040ebb20d284001ea0e906082f817a0b7056e942000f507883ac1d00d0060ec834a0f507883a41820be05e82dc152096dde0fe07a83801020750397f03e01ee0e8072032416c088d283fc1e20c105f02c015c081d906942000ff07883801820be05802b8152099d284001fe0f507883901c00c105f02ec1600ad05081d6000f507883b81c80e006883381900be05a02c015a0a104e82400e0040d284001fe0f507883901820be05b82c81600a804b6b12d404780bc05401f00ec04001f0076cc34a0f106082f8160081ddc1b30d284001e20e4070030417c0b005782a00c3b30d284001e20e406082f817a0b705802bc151bb83661a508003c41c80e006082f817a0b605802a40c3d003661a508003c41c80e006082f81780b0054c001f80f107703a01c80be05e02ec1600ac04d01c3661a508003fc1f80f807883a01c80be05d82c0159b30d284001fe0f8078839017c0bd05c02c015209c04b0220081b30d284001fe0f8078839017c0bc05802a0142040d986942000ff07c83c41c80e006082f81600ad8003f41e80f106e02f015ba508003f41f20f106082f81660b005682874a0e506082f81660b005002074a0e106082f8103b30d284001fe0f407883b01d40e106082f81620a804ef410d986941fe0f807203041780bb05882a0103a508003a01c80e106f032418c0a00445d10d28396000ff07883b81c20be05e82d01660ac04e6941f60f707082f81720b304f82674a10007083781820be05982c015809f047e220d986942000ff070830417dd041f80f804081c7641a5070830417c081d986942000f907203841820be05e82a414009f0426c834a10007c838417c0bd05d02e01580a6050027f4a0fe07803841820be04f81f80bc050008803b4a0fe04f81f80c203f01780874a10007f028012207e01f80bf4a0fe03f010407e02fd906941fc0e003f014009e0410180080023a5028810407e02f,0x1f721ec01e4f1db71d461cd51c7e1c181b8b1afe1aa51a1a19b6195f18d4185617ff176717101678162115bd153f14db145013f713941330129811e61100105b0fdb0f840edd0e450d910cf70c520bad0ae10a3c09a4094d08c2085e0821076f06d50657063205a7053604ab0445040603bc0317027201da0176011200c8003d0000) else (0x1d08e827033119744aa81a50bf84b81e20e406082c01440a004f824010807f037019009e03e01d80d8052025008003b58955034a11e067027812005e02a014409e03e0106942fc0e404001fc0fa06e02f014407da507883400fe06102fe941fe0f1072030413fbb8d8a06102f813f4a12e07202e80dc03e01d80dc06002f0076c52d305801fc0fc04001f80e406102e81640a004f0106942000e406082f81600a205002131106941f80f804f82000c205e01f80834a0f107202f815e09f,0x5e9047203cb034d030302b9027a01ef013b00ca004a0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1419 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<4326 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank) i else 0x600000000000000080000000000000000000000000000000000000000000000000000000800000000000000000002000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000800000000000000000004000000000000002001000000002000100058001001080004010000080004840022000014000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4327 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4327 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4327 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4327 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4327 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4327 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4327 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4327 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4327 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4327 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4327 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4327 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4327 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4327 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4327 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<4327 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<4327 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<4327 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<4327 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<4327 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<4327 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<4327 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 11, refAt (1408+i.val)<4327 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1419) : refAt i<4327 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<4327, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1419) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4327, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1419
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1698560805a611a2016982c2805a615d20562807ac125c01eb036f007ac10b401eb06f3007ac119401eb0afd007ac09ec01eb02dd007ac18cc01eb02f3007ac12b401eb02af038640396092e00e581b780396085a00e583798039608ca00e580da80396036e00e583a3803960e8a00e5857e8039604f600e5816e803960c6600e5817980396095a00e5815781c320093034d0024c252c009309f70024c0d64009305450024c1d84009303810024c1ddc0093036f0024c11940093036d0024c102c0093055b0024c15c4009305a10024c275c00930a4f0024c160c009304970024c29440093055d0024c13f4009303df0024c13a4009304ed0024c1d44009305b30024c012401cb01b50072c06dc01cb07470072c1d1401cb07650072c246c01cb00fb0072c29d401cb034f0072c03fc01cb01030072c163c01cb05650072c0aec01cb02b3016b4017606de005d823280176149e005d81a280176016e005d8056801760166005d81bb801760b0a005d83f18158a0093034d0024c252c009309f70024c0d64009305450024c1d84009303810024c1ddc0093036f0024c119400930a4f0024c160c009304970024c0db40093040b0024c29440093055d0024c156c009304fd0024c0f7c009304ed0024c129c009305610024c15fc009307510024c16cc0093042d0024c29540093034f0024c03fc009301030024c2c4c0093058f0024c28bc009300730024c035c009305390024c0ddc0093033b0024c1dcc009309f303c54008606de0021823280086149e002182c18008601fe002182c780086069e002181a4800860702002183a88008609d2002182db8008609da0021824b80086094e002182b0800860afe00218216800860dce002180108012613ee00498022801260e0a004985178012605a6004981b080126097a004981bb801260576004982d380126019e004981c280126035a0b108022c1d44008b04e90022c16dc008b05b30022c125c008b036b0022c0c2c008b03150022c2734008b05a70022c1d14008b054f0022c26e4008b094d051c4008606de0021823280086149e002182c18008601fe002182c780086069e002183a88008609d2002182db8008607c2002181b68008608160021824b80086161a002180b6800860b4e002185198008606ee002180108011606d60045818880116070a0045858880116018a004580658292a004304970010c0dbc0043042d0010c1354004306e70010c119400430a4f0010c13b400430b050010c0b4c0043088d0010c0aec004301ad01c24007e020e001f84908007e069e001f807f8007e0206001f80b68007e06ee001f83a88007e0b66001f827e8007e07be001f81b78007e08ca001f81b68007e0816001f82ad8007e0ae2001f82d08007e13ae001f84dc8007e008a001f81bd8007e092e001f85288007e0aba001f81be8007e149e001f82168007e09aa001f83738007e09da001f84d58007e033a001f800f80086160a002182fc8008604e2002181368008606e6002182b1800860b0a002182a78008600ba00218584800860aea002182778008600d2002180308008605a600218569800860d660021815d800860b620021802480086070a002180bf80086098a0021807a8173a003f01a3000fc067c003f01ab000fc0674003f01a5000fc041c003f0921000fc0d3c003f00ff000fc040c003f016d000fc0ddc003f0751000fc16cc003f04fd000fc0f7c003f036f000fc1194003f036d000fc102c003f055b000fc15c4003f05a1000fc275c003f09b9000fc13a4003f0045000fc0dec003f0497000fc2944003f055d000fc0e04003f0b0f000fc0d64003f09ab000fc15dc003f05a3000fc10b4003f036b000fc0c54003f0311000fc009c003f0745000fc0e14003f064d000fc15d4003f04ef000fc27cc003f0065000fc01a4003f0061000fc21b4003f0867000fc2684003f0169000fc0434003f069b000fc0474003f059f000fc12cc003f0447000fc17ac003f00e5000fc171c003f06b9000fc007c0043002100dfc1314037f0a4b00dfc0fcc037f0183035840396068e00e58072806fe0f5201bf80df8155202db04ed00b6c125c02db04a700b6c158402db057f00b6c0dbc02db0b0100b6c2bd4145d0045827680116092e00458253801160ac2004582bf8011606de004582328011606da004582058011614a20045821680116064200458467801160e360045857a828ba004f01070013c0cdc004f078b0013c03fc004f037d0013c0afc004f04bf0013c0674004f01a90013c1d44004f05b30013c13f4004f03df0013c0dbc004f04650013c0db4004f040b0013c156c004f05710013c1684004f09d70013c26e4004f04e90013c125c004f0a510013c1574004f0a4f0013c0e04004f01030013c10b4004f04d50013c1b9c004f04b50013c0d3c004f0b0f0013c26ac004f05770013c168c004f0b150013c0cf4004f005d0013c1614004f025d0013c09b4004f06690013c2c04004f0b050013c0cfc004f024f0013c1804004f03770013c0c44004f07450013c111c004f00450013c1dbc004f03850013c05ac004f059f0013c1acc004f00530013c1b64004f011d0013c0cd4004f010d0013c1984004f08670013c15ac004f01cb0013c0604004f05530013c0fd4004f002704d340176066e005d83c58017606fa005d815f80176033a005d83a8801760b66005d81b78017608ca005d81b6801760816005d82ad801760ae2005d82d08017613ae005d84dc80176092e005d8528801760aba005d8216801760dce005d827680176094e005d82b0801760afe005d8257801760a9e005d84e68017613be005d85178017605a6005d81bb8017606ba005d823e80176008a005d82d6801760d66005d80b68017600ba05cb82e582c5e01ce04c4858ac0674162b0751058ac16cc162b036f058ac1194162b036d058ac102c162b055b058ac15c4162b05a1058ac275c162b09b9058ac13a4162b0497058ac2944162b055d058ac293c162b042d058ac1354162b06e7058ac2c541495) (ReplayFast.packedGroup 3 0x49700cec2944033b055d00cec13f4033b03df00cec0d34033b04ed00cec26ac033b057700cec168c033b075100cec16cc033b042d00cec27dc033b094b00cec0174033b004900cec28d4033b037700cec1bcc033b00ff00cec21bc033b012900cec2b04033b08d100cec1614033b056300cec29140fc500ff8232803fe085a00ff81a7803fe01fe019d829c8163a02db049700b6c0dbc02db042d00b6c1bcc02db035900b6c160c02db04fd00b6c0f7c02db04e900b6c13b402db046500b6c13ec02db034f00b6c03d402db074500b6c05a402db012900b6c1a7c02db069900b6c043c02db010d00b6c159402db07050530405a606da01698205805a606de01698232805a61356016982bb805a60b46))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6fb006dc284c01b70585006dc158c01b7009f006dc02a401b7019f006dc0ddc01b708cf006dc28d401b709f1006dc1b4401b700db05844067e04fa0b0080cec06d4033b035900cec1d84033b04b500cec0dbc033b046500cec12f4033b038100cec1ddc033b036d00cec102c033b055b00cec15c4033b05a100cec275c033b0a4f00cec160c033b) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x40b006dc156c01b70571006dc168401b709d7006dc293c01b704fd006dc0f7c01b70497006dc294401b70751006dc16cc01b704b5006dc1d8401b701b5006dc067401b7) (ReplayFast.packedGroup 0 0x6dc0dbc01b70465006dc12f401b70359006dc0db401b7))))))
def a0 : List (Nat × Nat) := [(15,0x6b10d285fc1c80c104f82400fe061028813c07c020), (16,0x1c0c34a17e07883a01c80c906082400c806102f014409e010), (19,0x35886942fe0f1072030415a09f04802000fe061028813c07c00e), (34,0x70331186942fc101078839018206402f015009e01f), (36,0xd621a508003c41dc0e4060027812006e030813c07c010), (46,0x1a508003fc1c809002080fc03e010), (109,0x35886942000ff078839012007d030813c082010), (114,0x1d0434a10007f83c41dc0e405782040c2041), (122,0x1a508003fc1fa0f907883b81c80af), (127,0x197c2000f107703901600a503801840a204f), (180,0x358988caa81a508f04001fe0fd07883900bc05401f008003e00e), (182,0x1ac4c465540d284001fe0fd07883b81c80af04001840bc05401f008003e00e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x24981ed809260b1a024982c180926121e0249853e8092606de024982328092606da0249820580926092e02498253809260af6024982b9809260b4202498216809260682024984fa809261496024981d4809260d3202498510806fa04770751011dc169c047705b7011dc13a4047703df011dc13f4047703db011dc163404770583011dc243c04770345011dc0cb40477036f011dc11940477042d011dc125c047704b5011dc02b4047700b3011dc232c04770033011dc28c4047707fd011dc292c04770a1f011dc2484047704b7011dc279404770827011dc1c6c0477054f011dc13b4047703c9011dc293c047709f5011dc1f340477064d011dc2a0c047701e9011dc1ca4047709cf011dc0a7404770635011dc1a44047702d5011dc084c0477043f011dc10cc047704ad011dc18e404770aeb011dc18ec047702fb011dc0924047702e3011dc08ec056704d70159c264c0ce1027b825e81bea04e7036f0139c125c04e704650139c193404e703370139c0dcc04e7054b0139c0d0404e703450139c10b404e7036d0139c102c04e704a70139c0cb404e70273013dc09ec056705190159c02cc056708bb0159c00cc05670a050159c141c05670a7d0159c0ed405670a4b0159c1f84056709e50159c156c0567007f0159c2334056709f90159c049c15f5027b8139809ee06de027b824b809ee08ca027b8326809ee068a027b8216809ee0a8a027b853f809ee0c12027b8303809ee0c02027b8269809ee155a027b843f809ba04e7032d0139c0dbc04e704970139c119404e7064d0139c0dcc04e7054b0139c0d0404e703450139c1d4404e705b30139c129c04e705610139c10b404e700bb0139c20cc04e709390139c253404e700cd0139c151404e70a7f0139c182404e706070139c279404e7058d0139c20d404e7057b0139c29f404e703ad0139c292c04e70abf0139c180404e7032f0139c134c04e703db0139c15cc04e70aa90139c0ebc04e704fd0139c0ecc04e703df0139c26e4033d027181a2809c6092e027181b7809c6085a02718490809c60dce0271855f809c608ca02718582809c6096a0271853f809c609ae0271822f809c60c120271826a809c613ee02718269809c60ea2027182d9809c6094e027182b0809c6067a0271824c809c6048602718123809c60c9a027183d0809c6155e02718555809c60a2202718136809c604de02718419809c61272027184a6809c6018e027184f2809c60b1a0271841a809c60af60271853e809c6077202718525809c6076e027181ed809c60ae60271855e809c6033e027184dc80f7a04df04970137c0dbc04df042d0137c1b9c04df04650137c2c1404df04d30137c1d4404df05a70137c0f5404df03a90137c16dc04df0abd0137c13a407bd026d8409809b6018e03d88053c00ac014f00c30053c02fc014f00c70053c0d04014f04970053c0dbc014f042d0053c2484014f06e70053c0d14014f04650053c029c04db03710136c0dcc04db00970136c025404db054b0136c072c04db064d0136c2aec04db026701d34072e092e01cb81b98072e0a9601cb81b78072e085a01cb84908072e0dce01cb855f8072e08ca01cb85828072e08ba01cb826b8072e08a201cb82248072e064e01cb813f8072e068601cb82688072e09a601cb825a8072e09da01cb82538072e0ac201cb82bf8072e0b1601cb81b68072e081601cb83a88072e066601cb825f8072e0ce601cb80e5809b60f42026d8558809b60b4e026d81c3809b60752026d81e7809b607aa026d81ca809b607ae026d82db809b6096e026d84f2809b60e36026d80f4809b60ab2026d8274809b609f6026d83fc809b61012026d81e4809b60e4e026d8348809b60c56026d837b809b607be026d81a7809b60592026d8158809b60636026d82f7809b60782026d83f6809b60c2a026d84d1809b6021e026d8033809b606aa026d834c809b60f5e026d84d2809b601e605d880e5c125c0397036f00e5c10b4039706e700e5c12d40397046500e5c0d8c0397073d00e5c08fc0a5100a781b78029e085a00a7824b8029e0dce00a782328029e160a00a7822e8029e09ae00a782248029e09a600a782768029e0a9e00a784218029e014e01cb825f8072e0ce601cb817e8072e0396026d825b809b605aa026d8568809b615be03b480e5c2b24075100a781b78029e085a00a7824b8029e0dce00a782328029e160a00a7822e8029e09ae00a782248029e0c9a00a781338029e076600a7856180f620143036f0050c10b4014304970050c0cac014304d70050c0474014305bf0050c0d0c014300a10053c0294014f00a700e5c29fc0397054500e5c1e34039709cd00e5c23fc0a9d01bf82b8806fe0aae01bf8094806fe024e01bf8355806fe0d2e01bf8392806fe094601bf81fb806fe07ca01bf8281806fe001604c480dbc244c036f057102ab406b60f3601ad81b7806b608ca01ad81b6806b6081601ad8253806b6092e01ad82be806b60ae601ad82d0806b611d601ad8093806b614e60a7080cfc27dc033f075100cfc16cc033f036f00cfc1194033f036d00cfc102c033f05a100cfc23ac033f057100cfc1d24033f013100cfc155c14e90073827e801ce07be007381b6801ce0816007381b7801ce08ca007384d5801ce0aee007382d1801ce0ea2007382d9801ce092e007381a2801ce04e6007382fb801ce04de007382b1801ce06e6007382c2801ce0aa200738206801ce083e00738560801ce146a007380398067e01f6019f85848067e14ea019f84f08067e0aae019f82d0815c2033b049700cec0dbc033b046500cec0db4033b040b00cec2944033b08cf00cec13f4033b03df00cec12f4033b04ed00cec26ac033b057700cec168c033b075100cec16cc033b042d00cec0e04033b0a4f00cec156c033b055d00cec036c033b037700cec1ddc033b058300cec15c4033b054500cec1684033b06e700cec2c34033b09d700cec27bc033b00ff00cec27dc033b078300cec29d4033b013100cec03ec033b086f00cec23cc1595) (ReplayFast.packedGroup 3 0x32d000ec125c003b036f000ec10b4003b023b000ec1514003b0607000ec134c003b07f1000ec254c003b0a7d000ec129c003b0561000ec15fc003b058b000ec0f3c003b0559000ec2924003b03d5000ec29fc003b04d7000ec116c003b045f000ec1194003b0a4f000ec0cbc003b0609000ec0cfc003b036d000ec102c003b057b000ec15cc003b05a1000ec1664003b0271000ec090c003b0247000ec153c003b0551000ec1934003b038d000ec0f5c003b04cf000ec2b5c003b0003000ec044c003b02bd000ec1874003b0661000ec124c003b0249000ec0ef4003b096d000ec00ac003b0595000ec0074056705bb025140926067a024983a8809260b4e024982db8092609d2024981ef8092609fa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4b5011dc0dbc0477042d011dc125c04770a7f011dc1824047704d7011dc093404770455011dc133c047702fb03384081e096a020781b78081e085a0207824b8081e04ba02078103808ee14fe023b8290808ee08aa04d6800ec1d44003b05a7000ec16dc003b04e9000ec0f7c003b04fd000ec0f6c003b058d000ec160c003b090f000ec0d14003b) (ReplayFast.packedGroup 0 0x11dc2b740477))))
def a1 : List (Nat × Nat) := [(14,0x1a508003f81780b705801f807e01f), (57,0x1ac4c461a507f83901820bf02f014009e02f010007c02200e), (80,0x34a161078839017c0b003e818406c028010007403400c), (83,0x34a100072030417a07c01f80ec04001f), (206,0x35886942000ff078839015c09003e818409e010), (207,0x6b12e8069413c08003e81b80c8061028013c04000e), (214,0x358869415c09e04001f40c205002080b802200e), (219,0x5a60b081780a003e018008003e011), (223,0x5a60b081780a0030010007c02200e), (229,0xd986942000e406082f817a0ba05481f80f402e015008003e01a), (259,0x34a10006082f81760b205802bc15a0a1), (285,0xd284001ea0ed072030417c0bc05d82c81600a9), (310,0x6cc1fc0fc03e00fc06c01f), (311,0x6cc34a10007f03c41c80c105f02a00fc02e), (312,0x1b30d284001c80c105e02dc07e020), (313,0x6cc34a10007883901780b605802a007e01f), (317,0x4001fe0f107202ec14409f)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd382a28034e06de00d381b68034e09da00d380698072e097201cb80f38072e08f201cb823b8072e108e01cb828a8072e072a01cb828280e3201a703450069c151401a7022d0069c2afc01a704ed0069c0cb401a703730069c125c01a7036f0069c119401a7036d0069c102c01a70a510069c1d4401a705b30069c129c01a705610069c10b401a704b70069c213401a70b050069c209c01a708070069c0cbc01a704d30069c034c0397080900e5c072c04770939011dc2534047700c7011dc03340477058d011dc20d40477057b011dc281404770859011dc292c04770a09011dc286c047703db011dc15cc04770557011dc13f4047705a1011dc0f7c047704e9011dc26e404770a75011dc067c04770131011dc1d1c047708d5011dc283404770745011dc163c04770aa9011dc0aec0477064d011dc0ad405a901cb824b8072e06de01cb82168072e045a01cb81a28072e08ca01cb85828072e09a601cb819c8072e0ea201cb81378072e0b4e01cb81268072e0b6e01cb813f82ada01a7036f0069c10b401a705450069c08b401a703450069c119401a70b050069c0cbc01a703690069c08ec01a702c90069c09fc04e10019815f800660a8a001981968006606e2001981a280066092e00198253800660ac2001981b78006608ca001982168006606da00198205800660ea2001981248006604e6001980698006601860019848880066003201cb842c8072e149601cb832f8072e121e01cb82bd8072e152a01cb82b98072e143601cb82d08072e125a01cb828b8072e144601cb83738072e097a01cb811d8072e160a01cb85658072e137601cb824c8072e09a201cb81dd8072e0b0201cb81bc8072e0b1a01cb85108072e07b601cb80df8235201a702bf0069c09cc01a702490069c151401a7032d0069c0dcc01a703710069c0d1401a707510069c16cc01a7036f0069c119401a7042d0069c0db401a7040b0069c129c01a704970069c29dc01a70a5f0069c241c01a703a10069c15f401a703970069c034c039708ed00e5c1dfc0397058300e5c15cc0397049900e5c00ac0397009700e5c02540397009300e5c0e7c0397058d00e5c1684039703db00e5c13f40397075300e5c0f7c039702e300e5c13b4039706e700e5c12f4039709f900e5c2c1403970acb00e5c26ec039703a300e5c0cbc039707a100e5c0e94039700ff00e5c09c4039700a700e5c23540397045d00e5c072c05e7019f0179c065c05e7059d0179c193405e7011d0179c088c05e706c90179c0b5405e704270179c26fc05e7047502d840b8e092e02e3825380b8e0afa02e382b980b8e14ee02e381b780b8e08ca02e3821680b8e124202e3849280b8e065e02e383c080b8e154a02e3858280b8e046209268139c092404e705450139c0cb404e703450139c0dbc04e704650139c10b404e704a70139c125c04e7033d0139c032404e70a770139c15f404e705730139c08ec04e709210139c249404e7032f0139c1e0404e70aa50139c2c1404e702310493408ee06e6023b824b808ee0a96023b82a2808ee068a023b81b7808ee08ca023b8216808ee0dce023b84fc808ee160a023b816b808ee04fe023b8139808ee15b6023a816bc0dbc05af042d016bc151405af0465016bc125c05af06e7016bc2c1405af0613016bc1c1c05af0609016bc135c05af0261016bc097405af0449016bc114405af08b7016bc193405af04ab055840b26068a02c9824b80b2606de02c9823280b2606e602c9815f80b260cce02c9819780b26124202c9825e80b2615ee02c9821680b260c2602c9826b80b2608a202c9822480b260c1202c982a280b2606e202c9819c80b26059202d7806980b5e067a02d782a580b5e04c202d7812e80b5e0fea02d7855881932059303390164c2484059302bf0164c1514059303730164c0dc4059303450164c125c059303410164c00ac059300970164c02540593054b0164c072c157500d383a88034e094e00d3836a8034e01a6065e815fc0cb4057f0373015fc0d14057f0497015fc129c057f0561015fc0dbc057f0465015fc10b4057f036d015fc102c057f00ad015fc1464057f00b3015fc00cc057f08bb015fc0964057f090f015fc15ec057f0a05015fc2164057f0a4b015fc2484057f04b7015fc1f84057f09e5015fc2be4057f09f9015fc15cc057f0a7d015fc156c057f0357015fc286c057f05a1015fc1f34057f01bf015fc2bec057f0499015fc1604057f058d015fc0f6c057f04fd015fc0f7c057f04e9015fc0394057f08eb015fc2354057f0747015fc03d40e8902b384fd8285a049b03450126c2c04049b09f70126c0dbc049b04650126c12dc049b08270126c1d44049b04a70126c125c049b05a70126c16dc049b04e90126c0f7c049b04fd0126c0f6c049b058d0126c160c049b057b0126c15cc049b07810126c0964049b06090126c184c0499025980568096601660a1e8126c1d44049b05a70126c16dc049b04e90126c0f7c049b04bf0126c0d14049b036f0126c10b4049b04970126c1514049b06670126c134c049b03d50126c2ae4049b033d0126c1264049b0a1f0126c19cc049b036700534092610660249843f80ea204770497011dc0dbc0477042d011dc1b9c04770345011dc119404770b05011dc1354047709f7011dc134c0477054f011dc12fc047704ed011dc12d404770751011dc29fc04770609011dc2adc047704d7011dc0934047701f7011dc0814047705b7011dc117c04770455011dc08ec04930ab50124c2acc049304b70124c20cc0b4d023b81b9808ee068a023b8537808ee05ea023b812c808ee0b4e023b8419808ee096e06348103c243c040f036f0103c1194040f04b70103c209c040f042d0103c2794040f04970103c1b9c040f04ed0103c12d4040f036d0103c153c040f05510103c2734040f0add0103c296c040f06f90103c134c040f0207011dc193404770729011dc0b540477028f011dc19240477023b0124c11740493027f0124c0984049304d70124c1c1c049304cf0124c11440f85) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x23b82c6808ee07b6023b827e808ee07be023b8274808ee0b6e023b82d3808ee0582023b8271808ee0dfa023b8486808ee0c62023b833a808ee0a96023b82fa808ee08de023b812d818b201a704b50069c0dbc01a7042d0069c119401a704e10069c207c01a707510069c129c01a707610069c237401a705a70069c0f5401a705b70069c00f401a700410069c13a401a70a070069c0f7c01a705830069c13f401a703db02c640066003200d38069808ee017602be800cc20cc003100d382a28034e065a00d381a28034e06de00d382328034e085a00d38069808ee1242023b8197808ee0396023b828582c120397036f00e5c0db4039704b900e5c079c03970a9d00e5c255c0397092d00e5c2a941091) (ReplayFast.packedGroup 2 0x49b00190126c27dc049b03450126c207c049b03730126c0dc4049b07510126c129c049b023b0126c02bc049b00b50126c0acc049b08590126c286c049b065f0126c2484049b003d0126c01040bad023b81b7808ee085a023b8232808ee09c2023b83a8808ee092e023b8069808ee1242023b8580808ee08e2023b8487808ee0b06))))
def a2 : List (Nat × Nat) := [(12,0x1b30d2840007e01f), (105,0x69417c0af04f81f8082021), (229,0x34a0f0072830417c09e), (259,0xc441b20d283f81e20c105f02ec16c0af), (285,0xd2840017c0b3057827c0fc041), (292,0x1b307f02b807e01f), (294,0x3661a508002bc08203f), (300,0x3660fe03f010407e01f), (363,0x3661a508003fc1e20e405f02ec170040), (369,0x1a508003fc1e00c105f02b813c02e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d5004bc1194012f0619004bc11fc012f04ad004bc1234012f026f004bc025c04830ae70120c09040f0d0097845b8025a04df02e10137c1a2404df025302a54025e092e009781b78025e085a0097826a8025e06e6009784ce8025e09320097812f8025e04a6009782fa8025e09ae009783178025e089e063c802fc0dbc00bf0345002fc0dcc00bf0019002fc27dc00bf0227002fc151400bf022b002fc087c00bf0201002fc07f400bf0497002fc10b400bf04d5002fc1ba400bf036d002fc079c00bf0465002fc102c00bf0751002fc129c00bf024d002fc168400bf0573002fc15ec00bf057d002fc160c00bf058d002fc0f6c00bf04fd002fc0f7c00bf04e9002fc16dc00bf022f002fc169c00bf04e3002fc22c400bf005f004bc0cf4012f054b004bc1e1c012f025f004bc0954012f0253004bc22dc012f04d7004bc1864012f062f004bc1a24012f044f004bc11fc012f063d02fa4017e0a8a005f800c8017e13ee005f81b78017e06da005f810f8017e03ce005f824b8017e094e005f82328017e0816005f81a28017e06e6005f81138017e0456005f81268017e0b42005f82b98017e0af6005f82c18017e0b1a005f81ed8017e09fa005f81ef8017e09d2005f81198017e0ea2005f82db8017e0afa005f81178017e0b4e005f84808017e09c6005f850a8017e0ace005f81998017e0f32005f84eb8017e10c2005f81ac8017e0ff6005f82168017e09aa005f83748017e0686005f847a8017e03fa005f80fa8017e0462005f825f8017e0676005f81b88017e0b66005f83d68017e0ac6005f81a08017e00be0097804b809be0482026f8256809be0b62026f8418809be05be026f80aa809be0c56026f830c809be02b2026f82e6809be03b6026f8360809be0696026f8077809be12e2026f84c1809be063e026f82c7809be0bfe026f84598193a04b707fb012dc1e4c0799024181b78090606da024180f38090611620241827180906097e0241824b80906085a0241826a809060916024182468090609120241830c809060d06024181208096e05c2025b85728096e0c5e025b84ce8096e130e0614811ac1d44046b05b3011ac0dbc046b042d011ac125c046b077704ec408be018a022f8065823fa043f0345010fc0dcc043f0019010fc27dc043f0227010fc1514043f022b010fc0dbc043f0465010fc10b4043f036d010fc102c043f09ab010fc129c043f0497010fc087c045f022f011ac1684046b0573011ac2a74046b0579011ac15ec046b06e7011ac1f2c046b095f011ac160c046b07fb011ac1634046b03db011ac13f4046b03df011ac15b4046b04e9011ac2404046b01b104a0408be068a022f81b9808be0032022f84fb808be044e022f82a2808be0456022f850a808be092e022f81b7808be085a022f826a808be094e022f82b0808be0afe022f82c5808be0ae2022f83a4808be0aae022f82ac808be0b26022f8117808d6049a02358487808d614ee023582c1808d60b1a023582b3808d609f2023580a7808d6046a025b83fd8096e12aa025b80d88096e0fba0a868126c0dbc049b042d0126c125c049b06e70126c1f2c049b09430490408be043e022f81a2808be06e6022f800c808be13ee022f8113808be0a8a022f8115808be092e022f81b7808be085a022f826a808be094e022f82b0808be0ea2022f81d1808be0ada022f8424808be0ade022f80a9808be09fa022f825c808be0f46022f8274808be11f2022f81ed808be048e022f82db808be0b4e022f82c6808be01960586810fc0d14043f0373010fc0064043f09f7010fc089c043f0545010fc08ac043f036f010fc10b4043f0751010fc125c043f0aa5010fc2554043f06e7010fc243c043f0a77010fc160c043f058d010fc0f6c043f04fd010fc0f7c043f04e9010fc16dc043f01af010fc169c043f00c5010fc032c11fd01af81b7806be092e01af8216806be0a8a01af8552806be12aa01af8373806be08f601af8239806be09e601af8166806be058e01af8117806be09be01af826a806be06e601af8346806be0cea01af8551806be09ae01af854d806be1532060a80a9c125c02a7036f00a9c10b402a7054500a9c135402a7037300a9c1d4402a7084900a9c0e2c02a703d100a9c15bc02a704b900a9c08bc02a707a300a9c086c02a7021f00a9c257c02a704e900a9c1e8402a707fb00a9c06bc02a70a9300a9c16dc02a705a700a9c12c402a7061700a9c138c02a70aa100a9c260c02a7054b00a9c076c02a7024500a9c18bc02a70459026b4053e0ae2014f82ad8053e0aae014f83a48053e0676014f83a88053e0b66014f81b78053e085a014f824b8053e1286014f84908053e0dce014f84878053e14ee014f82c18053e0b1a014f81ed8053e0ace014f83bb8053e020e014f811c8053e01f2014f848c8053e029e015380a981dea04730571011cc155c047307d9011cc1d04112d022b850a808ae092e022b81b7808ae085a022b826a808ae0ea2022b82d9808ae08ca022b81b6808ae0816022b8582808ae101e022b848b808ae1022022b8553808ae121e022b823c808ae08ee022b854e808ae14ee022b828d808ae0a9a022b84aa808ae0b06022b82d0808ae0aae022b8276808ae05a6022b82c6808ae05aa022b81a7808ae07b6022b82b3808ae06c2022b82fd808ae09fa022b827c808ae09c6022b8472808ae0fba022b81ef808ae152e022b82ad808ae09d2022b8424808ae0a6a022b83a2808ae0eee022b846a808ae026209188113c0064044f09f70113c0dcc044f03450113c0dbc044f04650113c10b4044f036d0113c102c044f04970113c207c044f04e10113c0934044f05450113c1354044f02290113c089c0457051f0115c2124045705a10115c08ac04730607011cc199c04730917011cc24540473022d011cc135c04730673011cc1134047302530250408b6088e022d822b808b60c02022d811c812820457022d0115c08ac04b7094304904089e044e08108114c0dbc0453042d0114c0db4045301e70114c08a413a5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1e700d9c23d40367020100d9c07f4036701ff00d9c07d40367023100d9c12fc0367033b00d9c0dc40367046500d9c0da4036704e300d9c22c40367078f00d9c025c0367048b00d9c0bfc0367025500d9c12b40367054b00d9c12040367033d00d9c18ac036707ad00d9c074c036701db00d9c0254036704d700d9c25c40367096b00d9c260c0367046100d9c22dc036705ff00d9c187c036701b30120c17ac048305ed0120c1f4409e501b383fd806ce0c4601b383d4806ce070601b381c9806ce07a601b381e8806ce0f5601b380a2806ce03660241840c80906078a024180ac80906002a06c0804bc0dcc012f036f004bc0db4012f01e7004bc22c4012f04e3004bc12fc012f0497004bc10b4012f) (ReplayFast.packedGroup 2 0x24181b780906085a0241824b809060bd6024182f6809060fa204f280d9c017c0367034500d9c0dcc0367001900d9c27dc0367022700d9c15140367022b00d9c087c0367023300d9c1fec0367036f00d9c125c0367042d00d9c1354036706e900d9c0d0c03670a1500d9c0db40367))))
def a3 : List (Nat × Nat) := [(47,0x3661a5080018408003f), (75,0xd986942000ff07d03a01820be05e82e015209f), (167,0xb4c1a506703041620ae05402400c200e), (169,0x37686cc34a10007c038017c0b1054027c0c0040), (215,0x3661a508003fc1c20be05882a013e040), (217,0x3661a508003fc08003f), (271,0x3661a508002a008003f), (275,0x1b30d2840015e03f), (276,0x6942000c105f02bc1520a0), (277,0xd284001820be05982c015c09f), (278,0x3e017c0bd05c82d01660a8050027c13a08e), (279,0x6230d981fc07e02f), (282,0x1ac4aa81a50a701b80c2054028013c05a00e), (284,0x5a60d284401ca050018008002200e), (288,0x1a508003e01bc0d906b030417c0bd05b82a413e098), (294,0xb4c1a50720304162061), (301,0xd985f025c0fc07802000dc05502800bc05a00e)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d81b6801760816005d85288017609b6005d82718017609b2005d84fb8017612a6005d83aa80176015a005d805980176100e005d802e802a6149600a98054802de0fc600b782b1802de15f600b783e6802de024e04cc8054c0dbc015304650054c1304015304970054c129c015305610054c1614015305810054c0ee40153057b0054c1f340153058d0054c15cc015307e90054c0f6c015301270054c13f4015308ef0054c0f7c015300e502744017e00be00a981b6802a6003200a982a8802a6083e00a98206802a60a9e00a9852b802a6068a00a983a8802a60b6600a981b7802a608ca00a98216802a6094e00a9824b802a614be00a982be802a609ea00a982c1802a60ae600a982ab802a60b1a00a981ed802a609fa00a981ef802a6015200b781ab802de09b600b78271802de09b200b78456802de073e00b784fb802de117200b78463802de0e9600b78492802de074600b78056802de016600b78276802de097a00b78574802de149600b78267802de074e00b7816e802de036a00b780d6802de11d600b78319802de133600b782ad802de026200b7817b802de08d600b784d0802de147a00b78256802de0b6200b78078802de054e00b78157802de0c7600b78372802de073600b780f9802de01c205548054c125c0153005f0054c129c0153057d0054c15cc015300190054c295c015303450054c0dbc015304650054c02a4016f08c7005bc1d2c016f052b005bc12f4124100a981b7802a608ca00a981b6802a6081600a9824b802a600be00a98253802a60afa00a982b9802a60b4200a9800c802a614ae00a981a2802a60fca00a983ae802a6124200a98509802a604f600a981cb802a601520398802fc12d400bf0019002fc295c00bf0345002fc0dbc00bf0465002fc0ce400bf00b7002fc02ac00bf00b1002fc27dc00bf0a11002fc138c00bf04bd002fc1f9400bf07fb002fc248400bf077d002fc20e40ec1001981a28006606de001982328006606da0019820580066094e0019824b8006606e60019800c8017e13ee005f81138017e00be021f80d98087e09c6021f83f28087e043e02318055808c601620231847f808c6121e023182bd808c61162023182b9808c6097a023182d0808c60eba0920810fc0dbc043f0465010fc0db4043f040b010fc129c043f0497010fc29dc043f057d010fc22c4043f0573010fc12f4043f05a1010fc1d74124101b381b7806ce08ca01b38092806ce14be01b384fd80ea2024b00b905424017e044e005f800c8017e13ee005f802f804960366012580b08049609be012480b0c0e8c02c303d500b0c031402c300cb050d40496092e012581b780496085a0125800c8049613ee012582a28049609aa0125823280496068a0125838b8049606420125811380496043e0125819980496097e012580d98049604d20125812a8049606e6012581158049604660125850a804960bca0125802f804961242012583fd804960dd2012581a18049606da012580f38049611ea012581008049603fe01258118804960676012582538049609e60125855280496151e012581a78049604820125833580496153e01258144804960fa2012581a380496086601258311804960a960125848180496093e012581308049604a20125826b8049612e601258220804960c8e0125819380496131e012582f3804960cf2012581ad80496102a012584d88049602c2012580ad804960332012580ac8049602c60125836080496024a02718202809c604b6027182ea81b5a04d3038f0134c1e3404d3022f01ca405860ff60161847a80586092e01618253805860ac2016182bf805860b16016183a88058606de016181b68058600860161840a805861362016180318058602c2026980b1809a60952026982ac809a60b26026982d2809a6024a0269802d809a60b5e02698264809a60b6e026980658169a024b03a90092c0e7c024b080d0092c04940d7d024181a280906092e024181b780906085a0241800c8090613ee024182a28090609e60241826a8090608ca0241838b80906043e024183748090606e602418146809060c4602418120809a60a96026983e9809a604a60269826b809a6089e062e8120c125c0483036f0120c10b4048300190120c27dc048305450120c1354048303450120c13cc0483028d0120c188c0483036d0120c087c048301e70120c1ba404830a8f0120c12fc048304990120c09a4048306730120c111c048304570120c090404e304690317409a606de026981b6809a6044e0269810f809a6097e026980d9809a6093202698139809a600860269819e809a6092e02698216809a60032026984fb809a60a8a0269826a809a6068a02698279809a6051a02698311809a603ce02698374809a6151e026983d0809a6069e02698552809a608ca0269838b809a606420269812a809a600be026981b9809a6045602698119809a61242026983fd809a606860269850a809a611ea02698118809a60676026981b8809a60ea2026982d9809a6094e026982b0809a604d20271830a809c609ae027181af809c6051602718154809c602aa027184d4809c602b20271821e809c6093e0271818d809c604e202b3804a80ace077a02b3842c80ace0b0202b381db80ace129e058c8139c0e3c04e703910139c03140729027181b7809c6085a0271824b809c609ae02718193809c606da02718205809c608ca027184d5809c60aee027182d1809c60d8202718202809c60b3e0271836b809c60ab6027180068174a04ab01b3012ac017c04ab0545012ac0d1404ab0373012ac006404ab09f7012ac089c04ab022b012ac087c04ab0231012ac08cc04ab036f012ac125c04ab042d012ac135404ab06e9012ac0db404ab01e7012ac12fc04ab0a15012ac095404e3054b0138c09bc04e304f30138c137c04e30a8f0138c1f4404e3066b0138c0a3404e306230138c09c404e702690139c135c04e701d30139c0aa404e70991037a409c60ce6027184b7809c6088e05ec8137c0e8c04df03b90137c031407a9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5a08054c0174015304b50054c00640153054f0054c295c015303450054c0dbc015304650054c10b4015304970054c209c0153005f0054c27dc015307550054c02ec015300b30054c1ff4015309210054c0ed4015304ed0054c1bcc0153001d0054c27d40153064d0054c07a4015307290054c18d4015302d50054c273c015302130054c0bf40153028f031c4017e103e005f85808017e0ec20920802ec006400bb054f002ec295c00bb0345002ec0dbc00bb0465002ec125c00bb005f002ec130400bb005d0054c1f9c015306310054c19d4015304cf0054c0b64015302db0054c259c0959005d800c8017614ae005d81a28017600be005d83f0801760aa2005d82a780176092e005d81b78017608ca) (ReplayFast.packedGroup 2 0x3c606de00f18216803c608ca00f18270803c603be07ba8070c0dbc01c304650070c0db401c3040b0070c26ac01c3038b0070c15e401c305a103eb402de06de00b78232802de06da00b78205802de094e00b7824b802de0ac600b781d7802de0af600b783eb802de0ae6))))
def a4 : List (Nat × Nat) := [(12,0xd9869420003f), (46,0x1a508003fc08203f), (47,0x6941c80be057827c120041), (84,0x34a10007702bc08203f), (91,0x34a0e005b010406c021), (112,0x34a0e00540104050021), (120,0x1a507202ec16e0af054827c13a091), (146,0x1a507f010407e02f), (176,0x3660fe07002b80c003f), (217,0x3661a507f02b808203f), (308,0xd986941fc0ae05600fc058028), (311,0x1fc0e005d02b80c003f), (313,0x1fc0ba05702b007e02c)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd18253803460ac200d182328034606da00d18205803460b0600d182c3803460b0200d1852e803460e3600d1825b8034613ea00d1832680346066600d1839481c9a0153040d0054c13f4015308d702b6401760032005d852b8017606da005d82a880176083e005d824b80176094e005d82b0801760afe005d82c580176081a005d82ac801760b26005d82d2801760a9e005d81a28017606de005d823280176085a005d8205801760ea2005d825a8017600ba00a98092802a6015200d1852f803460afa00d1827a80346146200d181d4803460b0600d182b9803460aae00d184fb80346015e00d1805a8034601a200f38293803ce0b1a00f382d0803ce073200f38525803ce035a00f381bb803ce0eba00f38490803ce001600f38199803ce112a00f3803c803ce011a00f381d1803ce107200f3826f803ce098e00f3829f803ce054600f3814e803ce064200f38272803ce073600f381ce803ce0e8200f381cf803ce125600f3807c803ce146607348046c0ccc011b08950046c0ddc011b036f0046c1194011b0a5f0046c160c011b058d0046c0f6c011b0a4b0046c0e64011b036d0046c102c011b04970046c129c011b057d0046c15cc011b05a10046c13d4011b05510046c107c011b040d0046c153c011b0a570046c21a4011b008d0079c166401e705030079c074c01e700110079c064c01e701270079c03cc036b069f00dac21740d31019384908064e0aae019381b78064e085a0193834b8064e0d2a019381908064e11920193853c8064e063a019381f18064e0ace019384c68064e0aaa019380f78064e050e065a8046c2484011b03770046c1194011b0a5f0046c160c011b058d0046c0f6c011b04f50046c155c011b042d0046c02340327071f00c9c1c840327056700c9c0c84032704bb00c9c137403270a0300c9c27fc0327039d00c9c0e6c0327001500c9c00140d29008d80938023601e6008d81ff81a620017036f0005c11940017036d0005c102c001704970005c129c0017057d0005c15cc001705a10005c1d74001703770005c297c001705830005c1634001703db0005c0ea4001704f50005c12d4001705510005c10340017054f0005c295c0017051d0005c0e240017007f0005c002c011b04470046c098c011b01df0046c1664011b008d00c9c000c0327019300dac06d4037303a300dcc21a401e501b581b7806d608ca01b58216806d6092e01b5841c806d60dea01b58296806d6085e01b580e48127a0327092100c9c155c0327036f00c9c10b4032707d900c9c1a540327032100c9c232403270a7900c9c0c7c032703eb00c9c159c032701db00c9c154c0327020d00c9c25f40cf500f3827e803ce07be00f38274803ce081a00f38093803ce01aa00f3846a803ce0d3e00f38366803ce0326075e8005c2484001703770005c0dbc001704650005c297c001705830005c1634001703db0005c13f4001703df0005c13a40017036d0005c102c001704970005c129c0017057d0005c15cc001705a10005c0ea4001705510005c10340017054f0005c295c0017042d0005c135c0017059d0005c074c0017000b0079c1bd401e70a790079c0e8c01e707d90079c21a401e701270079c235401e7069f0079c04740ebd000b81b78002e085a000b824b8002e09ae000b80e98002e08ca000b81b68002e0816000b82538002e0afa000b82b98002e0b42000b82ce8002e1242000b81bb8002e14be000b82c18002e0b1a000b81ed8002e09ea000b82ab8002e0752000b82a88002e081a000b852b8002e0652000b84c68002e03c2000b81a88002e1342000b824f8002e0aa6000b8005803ce01e601b5825d806d6149a01b58272806d609ba01b58143806d6140601b584cf806d60e2601b58228806d608a601b5833e806d60cfe01b58530806d6041e01b581d1806d60cb601b58248806d6047e01b58434806d60c1a01b581a181eba01e703770079c0dbc01e704650079c0db401e7040b0079c125c01e704a70079c15f401e705730079c168401e70a5f0079c160c01e7058d0079c0ea401e70a570079c154401e7041f0079c158401e7057f0079c162c01e7040d0079c156401e705930079c169401e70a510079c1d4401e7039f0079c24ac01e708cf0079c28cc01e700f300dac1f64036b00f9035b406b606de01ad8232806b600ba01ad8092806b6015201ad852f806b60b0601ad82c6806b607b601ad827e806b607be01ad81d4806b6016a01ad8057806b6149601ad81cc806b606da01ad8205806b6092e01ad8253806b60afa01ad82b9806b60b4201ad825a806b60a4e01ad8068806b6146201ad84fb806b609ea01ad82ab806b6003201ad852b806b60aa201ad820f806b60ac201ad82bf806b60b1601ad8206806b60ab201ad82c9806b60b4a01ad82a7806b6068a01ad83a8806b60b6601ad8216806b610d601ad8380806b60fca01ad843c806b609e201ad82a0806b6125601ad81d1806b6146601ad83eb806b6124201ad850c806b6054e01ad8445806b6073601ad8098806b6035a01b5828e806d6036a01b9826b806e603a601b98250806e6132e01b980f0806e608d601b9824f806e60aa601b980dc8084e0dfe0213832d8084e01be021380f9816b2036b046500dac10b4036b026300dac077c136501ad824b806b606de01ad8216806b60a8201ad8232806b609e201ad83f2806b60e0201ad83db806b609ae01ad80ef806b6094201ad84d9806b608da01ad80eb806b604ca01ad8230806b612d201ad84bb806b60bd201ad824f806b6099e01ad81d3806b60e1601ad833d806b60dda01ad810b812b20153005d0054c12d4015300190054c15440153054f0054c295c015303450054c0dbc015304650054c10b4015304a70054c125c015300a900d6c0d84035b04b700d6c1fec035b092100d6c1d64035b003300d6c27dc035b081f00d6c1384035b005f00d6c034c035b09ad00d6c02bc035b00b500d6c02dc035b00e100d6c1edc035b04d700d6c0cac035b00f100d6c1614035b03b900d6c0104140d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x9f70000c2924000304ed0000c0db40003041f0000c16cc000305710000c155c0003055b0000c132c000300a90000c049c000301310000c06fc000300f30000c159c000304bb0000c2794000309e30000c277c000303990000c0e5c0003039d0000c0a640003039b0000c003c000303330000c090c000308950000c184c000300170000c01940003059d0000c1ab40003011b0000c0004003707af000dc00940989000f80938003e0ae2000f82ab8003e0996000f82a28003e06da000f828e8003e0712000f812e8003e00a2000f80278003e14fe000f83568003e0b32000f80078006e0222001b82628006e003605b88079c13f401e703df0079c26e414e900d1824b8034606de00d18216803460dce) (ReplayFast.packedGroup 2 0xc125c0003036f0000c10b4000305450000c1194000309210000c1b9c00030b050000c134c000300d10000c1634000303db0000c13f40003056d0000c1d44000303690000c2b3c00030a4b0000c129c000305610000c15fc0003058b0000c1034000305590000c13540003))))
def a5 : List (Nat × Nat) := [(0,0xb4c1a508003d41c80be04801fc0ea04001d00d805c020), (5,0x3641a507f02f81760b705702a013e090040014008202e), (46,0xd2840008203f), (70,0x1b20d2830017c0b705702a413e09004001fc0c203a01b00c005c020), (84,0xd625a60b003d41c008003a814004001f), (104,0xcbc1a507a83c41c80c105f00e806c02e), (121,0x3a11ac4aa814e07201fc0c8054028013c03e00e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x49700dcc0dbc0373042d00dcc151403730a5700dcc1194037306e700dcc2c14037304d300dcc15440373054f00dcc06e40393045d00e4c135c03930ac900e4c11240393064d00e4c2b1c0393084300e4c2b0c075501b9824b806e606de01b98216806e60a8a01b98232806e60dce01b98582806e609a601b98253806e60ac201b980da806e615b601b982c4806e6158e064c80dac0dbc036b042d00dac125c036b054500dac1b9c036b0a7f00dac135c036b060900dac1194036b04ed00dac12f4036b09df00dac26f4036b0b0500dac134c036b024300dac091c036b064d00dac133c036b0ac500dac0af4036b07050536404460672011180008044600ba011182a2804460032011182a8804460a9e0111852b80446068a011181b78044608ca0111821680446092e011181978044615ba0111837380446022201b58336806d612aa01b583d1806d6043201b5810e806d6043601b58552806d612a601b580c9806d609c601b58472806d615c601b58375806d6048a01b58267806d609ae01b583d2806d6108601b580d6806d60c5e01b580ee806d6131601b5824f806d605c201b582188189a035b01e300d6c076c035b0989030d4064e128203d48088c125c0223036f0088c10b4022300190088c295c0223005d0088c1514022303450088c153c0223032f0088c2b74022306e70088c0ce4022300010088c1544022306e90088c064c022305710088c250c0223055b0088c14bc022309f70088c1f24022308f50088c06d40223011100d6406d60f9201b581b7806d60a9e01b5856e806d6040201b580fe806d603fe01b580fa806d6097e01b5824b806d6085a01b5852b806d60dce01b58232806d609c601b58472806d615ca01b580d8806d6075e01b58481806d609e601b58546806d609ae01b5837d806d613fa01b58155806d60a1e01b5847e806d603a201b582408179a035b033300d6c0d14035b001900d6c0174035b054500d6c0dbc035b06e900d6c06b4036b078d00dac1f24036b054f00dac2b74036b01fd00dac07d4036b04bf00dac125c036b042d00dac295c036b06e700dac1fec036b033b00dac0db4036b055100dac107c036b04a700dac1584036b057f00dac162c036b040d00dac1564036b059300dac1694036b075100dac169c036b03d500dac0f24036b05b700dac137c036b074f00dac13a4036b03df00dac13f4036b03db00dac1634036b083b00dac0d04036b084500dac2a34036b015b00dac224c07ad01b182a7806c615ba01b181b7806c603fa01b180fa806c600a201b1827182b92035b054f00d6c2b74035b036f00d6c07f4035b01f500d6c1d44035b058300d6c158c035b058d00d6c0f6c035b04fd00d6c0f7c035b056d00d6c13a4035b04df00d6c16dc035b05a700d6c014415c9019381a28064e0032019382a78064e00ba019382a28064e15ba019381b78064e03fa019380fa8064e0dd20193852b8064e08ca019381b68064e0816019383a88064e094e0193824b8064e0b42019382b98064e0af6019382c18064e0ac6019382c68064e07b60193827e8064e07be019382748064e0b6e019382d38064e00a2019382678064e15ce019383cf8064e09c60ae48028c295c00a302dd0028c1fcc00a3084303374000600ba000182a28000606da0001800c800060aa20001820f800060a9e0001852b80006068a0001824b8000606de000182328000608160001852880006085a00018253800060002005181978014615ba0051819d801460a1600518373801460ff60051843b80146001e005184fb801460f920051800d80146018a0051806580146120a005185258014600a2019381268064e0362019382d08064e12aa019382b98064e0666019382bd8064e004a07988028c292c00a305450028c1f2400a30a570028c0dbc00a304650028c153c00a30add0028c142c00a3036d0028c154400a3041f0028c125c00a3042d0028c1b9c00a308770028c0cec00a303690028c129c00a301110028c255400a304bf0028c1ba400a301fd0028c01440327057b00c9c16140327056300c9c00940327025f00c9c0e4c032704d700c9c074c0f89011185528044615ae03ae8028c151400a307c90028c295c00a3036f0028c119400a3054f0028c2b7400a3050b0028c0db400a305510028c107c00a304970028c10b400a306e70028c21dc00a3033b0028c103400a303330028c1ba400a301ff0028c07f400a308bf0028c044400a3058d0028c0f6c00a3092b0028c13f400a3005100c9c2a940ad90111824b80446094e011182b08044606de01118216804460b0e011182c08044604c20111812f80446099e0111826b804460fe6011180e98044605d206248028c292c00a307c90028c0db400a305510028c107c00a3040d0028c295c00a307510028c16cc00a304fd0028c0f7c00a3056d0028c221c00a3083b0028c251c00a3056702c64009606d2002581b6800960aa20025820f80096081a002582a78009614ae002583a8800960b66002582c1800960ac6002582c68009615ae002581ed800961256002582b380096128e0025827e80096110e03de800dc27dc003707c9000dc295c0037036d000dc15440037041f000dc21dc003707fb000dc103400370497000dc0dbc00370465000dc102c00370a51000dc1d44003705b3000dc129c003708e3000dc297c0037057d000dc0ddc003708cf000dc160c00370573000dc04240037058d000dc1684003703db000dc24ac00370943000dc0e8c00370a91000dc255400370947000dc0ccc11d1000f82538003e092e000f81968003e019e000f83c08003e0afa05728000c0174000305450000c0064000305510000c153c00030a570000c0d140003036f0000c11940003042d0000c0db40003040b0000c129c000304970000c2484000306e70000c2c14000304d50000c27dc000300cf0000c031c000300cd0000c0004001f05a10007c15cc001f057b0007c15f4001f05850007c158c001f071b0007c12dc001f09f50007c1934001f03330007c1ca40e4d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x7582a2801d6092e00758253801d60ac2007582bf801d60b160075800c801d60aa200758206801d60ab2007581b6801d6083e007582a7801d614ae007581a2801d606de00758232801d6085a007583a8801d6022200758490801d60dce00758582801d609aa00758269801d613ee007584a4801d6018600758525801d60372007582d3801d6070e007581da801d607aa00758288801d61492007582db801d6003a0075856b801d604c20075812e801d609d20075813f801d6099e007581ec801d60c9a007581ca801d607be00758383801d606c60075815a801d600ea01c9827e807260fde01c983768072607b601c982b480726095a01c982c68072615a601c982c180726110601c9809381fa20373) (ReplayFast.packedGroup 2 0x61c125c0187036f0061c10b401870a570061c15140187054f0061c135401870add0061c1b9c018707c90061c064c018703bd0061c20e4018704f30061c137c01870a910061c2554018706e90061c07fc018701fd0061c0804018709030061c0984018704d70061c133c018702ab0061c13fc018707c1047e401d6067200758000801d600ba))))
def a6 : List (Nat × Nat) := [(0,0x1a508002400fe03f), (7,0x69415c09003f80fc04201f), (13,0xd906941e00c105f02b812007f01800b804201e), (18,0xc461b20d283c019c0c105f01fc0dc05001b00c005a00e), (40,0x6c834a10007f83e41820be05e82e016e0a6), (58,0x34a10004800fc06c02f), (97,0x6c834a10007f02f816c09f04801f808003a), (201,0xfe078038012007e), (214,0xfd05e02dc14009f04e825c11e08c), (216,0x6c834a10007f830417c0bd05b82a414009f), (218,0x6942000ff07a83c41c80be05e02dc120040), (220,0x6c834a10007f83c417c0ae0480100074036)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x758000801d614ae007582a7801d611c2007583a8801d609fa007581ef801d609d2007582db801d60b4e00758065801d60afa007582b9801d60b42007581b5801d6139a007584aa801d606660075844a801d6010a007582a8801d6068a0075800e801d6096a00758286801d6004a00758420801d60df2007583e4801d60ada00758196801d610c200758206801d612520075820f801d612ba007582b0801d60afe007582c5801d60ab2007582c9801d60b4a00758490801d60ff600758425801d602fa007580ac801d6034e00758363801d606ca0075802e801d61342007584c6801d60ce200758307801d6068600758135801d604be0075819a801d6074e007582ce801d6028a0075820281b0200bb036f002ec119400bb036d002ec102c00bb0497002ec129c00bb0001002ec295c00bb054f002ec238400bb0751002ec13a400bb05b7002ec169c00bb00cb002ec15f400bb0573002ec168400bb036b002ec273400bb0955002ec0ccc00bb0895002ec021400bb001d002ec248400bb032f002ec1fec00bb04b5002ec0d1400bb05b3002ec10b400bb0181002ec061c00bb03a7002ec219400bb0709002ec09ac00bb0133002ec1c5400bb0669002ec092c0b31002584fb80096019e09248007c0004001f0a570007c125c001f054f0007c2384001f07510007c160c001f058d0007c0f6c001f04fd0007c0f7c001f04e90007c16dc001f05a70007c0db4001f05510007c107c001f09cd0007c2574001f050d0007c15b4001f036b0007c2554001f03330007c2484001f03450007c0dbc001f04650007c102c001f0a510007c20f4001f09530007c250c001f000f0012c1f24004b05a10012c006c004b08610012c2414004b07990012c032c0049001d80008007606d6001d852b80076092e001d82a780076139a001d84aa80076097e001d8199800761242001d81b6800760aa2001d820f8007611c2001d828680076068a001d81b78007608ca001d82058007614a2001d819d800760a16001d83e58007612a6001d80c980076065a001d83e48007610ee001d800d80076120a001d8062800760196001d8525800760032001d80128007606ea001d82fe80e4a00330497000cc129c00330561000cc15fc0033058b000cc15440033040d000cc156400330593000cc248400330751000cc16cc0033036f000cc11940033042d000cc0db40033040b000cc15ec00330a05000cc1e3400330573000cc155c003305a1000cc250c0033056d000cc0f1c0033056f000cc1ed400330887000cc058c003301a7000cc1afc003306b7000cc242400330709000cc1094003300e3000cc1b1c0033041b042940006068a0001800c8000614ae000182a78000600ba000182a2800060002001d83e582b620003005d0000c1514000300190000c153c00030a570000c0d140003036f0000c11940003042d0000c1d44000304970000c0004003b0075000ec02f4003b05a7000ec0ea4003b05b7000ec142c003b04e9000ec2c14003b03df000ec0cbc003b04d5000ec13f4003b0921000ec27dc003b03db000ec12dc003b058d000ec02fc003b033d000ec0074014f00d10053c1174014f00c30053c0d04014f00a70064c0d9c0ce500c381b78030e085a00c3852b8030e08ca00c385828030e065e00c384908030e09da00c382a78030e15aa00c3811180b52017f0751005fc0004017f0345005fc0064017f005d005fc01d4017f00bd005fc169c017f05b7005fc13a4017f03df005fc13f4017f03db005fc1634017f0583005fc125c017f036f005fc10b4017f0545005fc295c017f0465005fc0ea4017f050b005fc2c14017f04d5005fc27dc017f032f005fc2484017f03b5005fc081c017f00bf01de402f60a8a00bd82a8802f60a9e00bd852b802f606de00bd8232802f6085a00bd824b802f6017a00c381978030e09a600c384908030e09da00c383738030e097a00c380618032614fe00c9830480326036a00c9856d803260c0200c98326803260eca00c981758032605e200c98563803260c6600c984cd80326135e02d48061c0dbc018704650061c295c0187032f0061c2484018704bd0061c125c0187042d0061c1b9c018704d30061c153c0187045d0061c09fc018704d70061c03240187064d0061c2b24018700c300e9c1f7c03a70af900e9c07a40e3100c981b78032608ca00c9819780326124200c984de80326097a00c9824b80326085a00c983738032609da00c982698032604ce00c9811080326044600c982678032614da00c9816a803260e0a00c981578032605ce00c982a480326095a00c9831980326092200c9845a814c2018704970061c0dbc0187042d0061c295c018706e70061c153c018704bf0061c2b7c159100bd82a2802f60a9e00bd852b802f606de00bd8232802f6085a00bd81b6802f6081600bd8253802f6092e00bd856e802f60a1600bd8373802f60afa00bd8171802f6124200bd82b9802f611ca00bd82d0802f6128600bd81d1802f60f4e00bd8374802f603620110803ac000400eb005d003ac151400eb0019003ac154400eb054f003ac295c00eb0345003ac0dbc00eb0465003ac10b400eb036d003ac102c00eb04a7003ac125c00eb0075005ec0cf4017b00c9005ec02f4018706f90061c27dc018704d50061c2b74018700c300e9c138c03a70ae300e9c193403a706e900e9c07f403a7020100e9c2b9403a7011100e9c072403a7058500e9c0ee403a7057b00e9c093403a7057302d04072611ca01c9827180726092e01c981b780726085a01c9826a8072608ca01c9812f8072609ae01c984fe80726131a01c984b2807260c5e01c983078072603a201c9821f8127a022304970088c0dbc0223042d0088c1354022304e30088c153c02230add0088c295c022304650088c2b8c0223064d0088c07f402230ae50088c0804022301ff0088c07d4022308e50088c1b9c022307c90088c13cc02230a8d0088c240c022306fb0088c135c022302ab0088c143c022309fd0088c23f4022301d10088c12040bcd) (ReplayFast.packedGroup 3 0xa783078029e04d600a7812f8029e10b600a784388029e0b6200a780e28029e0e6e00a7810b8029e0c86065c802ec000400bb0a57002ec125c00bb054f002ec238400bb0751002ec13f400bb03df002ec13a400bb05b7002ec169c00bb0085002ec032c00bb09cd002ec143400bb0025002ec154400bb040d002ec15b400bb0929002ec0db400bb041f002ec257400bb0921002ec0cbc00bb036b002ec0d1400bb05b3002ec0dbc00bb0465002ec10b400bb017d002ec069c00bb06c7002ec0d9400bb005d0053c2684014f098d0053c1284014f06710053c183c014f025f0053c216c014f04d70053c16c4014f01d10053c085c093d007581b7801d608ca007581b6801d608160075824b801d6094e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa781a28029e003a00a7825a8029e0a1a00a784708029e0ea200a782c68029e07b600a7827e8029e07be00a782748029e0b6e00a782d38029e004a00a784208029e0df200a782328029e141600a782168029e09e200a783f28029e0f9200a781918029e097e00a784908029e065e00a7820f8029e0b6600a784c68029e12ee00a784c28029e0ce2) (ReplayFast.packedGroup 1 0xa781b28029e06ba00a780008029e06d600a7852b8029e092e00a782a78029e139a00a784aa8029e066600a7844a8029e0aa200a781b68029e06de))))
def a7 : List (Nat × Nat) := [(0,0x69420003f), (7,0x188c3641a506082b812003f), (12,0xc441b20d283c01c00ce04802000fe06e02800c005000e), (14,0x1b20d2830416203f), (18,0x6941e00e005702780fe03f), (46,0x1ac43641a50b883041760b2057023807e037), (58,0xd621b20d283041760ae04880fc06e030), (83,0x65f0d906941ac0c105d82b812207b03480fc05c00c), (94,0xd906942000ff05f024008002e), (136,0x6c834a10007f83841820be05e82d813e090), (228,0xd284001fe0f9074030417c0bd05d82c815209f)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15b0012c0664004b01630012c1e4c004b02350012c155c004b055d0012c00ec004b003f02594007600ea0160800cc0dbc0033036d000cc079c00330465000cc10b4003304e1000cc2394003307bf00c94003e0002000f81a28003e092e000f852b8003e0a9e000f84e68003e0a1a000f84708003e1242000f81978003e003a000f8007800660032002580c980096104a0932800cc003c0033001d000cc00040033036b000cc295c00330497000cc153c003309cd000cc2554003308e1000cc143400330345000cc0dbc00330465000cc10b4003304a7000cc0064004b09f70012c254c004b00cd0012c1254004b0025002ec0174014f05630053c0ebc014f057b0053c15cc12590025800c8009613ee002580638009600020025824b8009614ae002582a7800960a1a002584e680096094e002580128029e077200a782bd8029e0ae6092c800cc000400330a57000cc125c0033054f000cc273400330345000cc003c0033084d000cc20a40033001d000cc0dac00330955000cc0ccc00330921000cc0cbc003307fb000cc23840033050d000cc0dbc00330465000cc0db40033040b000cc129c00330825000cc029c00330025000cc15ec00330a05000cc293c00330573000cc1d8c003308df000cc168400330019005fc250c017f08c901e34029e06de00a782168029e08ca00a780078029e09c200a7800e8029e000200a781b58029e14ae00a7824b8029e0a9e00a784e68029e12aa00a784708029e0a1a00a782a88029e068a00a781b68029e00ba00a7837c8029e014e00bf8140802fe049e00bf8125802fe0c0a00bf826b802fe05f200bf80ef819c2014f05510053c153c014f036d0053c125c014f036f0053c0d14014f0a570053c0004014f09cd0053c2384014f036b0053c2554014f001d0053c003c014f042d0053c1194014f04e10053c0174014f06f90053c2484014f032f0053c1c5c014f07d50053c12fc014f04b50053c19a4014f026b0053c097c014f04cf0053c135c014f02ef0053c0bb4014f00a7005fc07e4017f01eb005fc07b4017f0225005fc1894017f09c3005fc127c017f04ad005fc0754017f01e5005fc25e40cf500a782328029e085a00a7824e8029e0c5200a781088029e037a049e802ec090c00bb01e9002ec215413810025800780096003a002580008009614ae0025824b800960a9e002584e6800961242002581978009606d6002584aa80096096a002581a2800961086002582c2800960182002582b1800960486002580f4800960cd2002583378009604d6002581728133a001f001d0007c0004001f0a570007c125c001f054f0007c2734001f09210007c0cbc001f036b0007c2554001f08e10007c1434001f04b50007c0d14001f036f0007c1194001f042d0007c0174001f03410007c210c001f026f0007c01d4001f00250007c0304001f00c50007c297c001f03970007c003c014f02430053c13c4014f06690053c1edc014f026b0053c135c014f04cf0053c1184014f02e50053c1974014f01f90337401d6124200758499801d6151203a8802ec000400bb0a57002ec125c00bb054f002ec273400bb0921002ec238400bb050d002ec0dbc00bb0465002ec0db400bb040b002ec017400eb0a5d003ac01d4014f09330053c2a2407a90075852b801d606da007582a8801d6083e0075824b801d6094e007582b0801d60afe007582c5801d6081a007582ac801d60b26007582d2801d60002007582a7801d6139a007583fd801d611c2007583a8801d606de00758232801d608160075802e801d614ba007583ab801d606d6007584aa801d6066600758416801d60a1a007581a2801d614a200758012801d60196007583e4801d614960075803a8029e120a0018803ac0dbc00eb0465003ac0db400eb040b003ac017400eb0a5d003ac032c00eb0a4b003ac0d1400eb0001003ac295c00eb0497003ac153c00eb09cd003ac143400eb0025003ac1f2400eb0551003ac107c00eb04a7003ac158400eb057f003ac162c00eb040d003ac156400eb0593003ac169400eb07fb003ac238400eb0751003ac1d5c00eb036b003ac255400eb0333003ac20b400eb078d003ac007400eb04b5003ac16cc00eb084b003ac01d4014f08410053c1604014f03b70053c1634014f093704a7401d606da007582a8801d6083e00758206801d614ae007583a8801d60b660075824b801d6094e007582b0801d60b0e007581d6801d60b1a0075849b8253a00bb001d002ec000400bb036b002ec295c00bb0497002ec153c00bb09cd002ec255400bb0333002ec248400bb07fb002ec0db400bb0551002ec107c00bb040d002ec238400bb050d002ec12d400bb0345002ec0dbc00bb0465002ec10b400bb040b002ec1d4400bb04a7002ec160c00bb0585002ec163400bb03db002ec13f400bb03df002ec15b400bb04e9002ec257400bb0929002ec16dc00bb05a7002ec003c00bb0025002ec0cb400bb07c9002ec1f9400bb04f1002ec210400bb0861002ec1be400bb0563002ec032c00bb0085002ec15f400bb0895002ec15cc00bb05a1002ec01d400bb0067002ec01a400bb0065002ec0174014f05330053c029c017f06c7005fc06ac017f00bf0061c26840187098d0061c25a4018706710061c09ac0187025f0061c0e9c0187059d0061c10240d9100bf8000802fe14ae00bf824b802fe0a9e00bf84e6802fe0a1a00bf8012802fe003a00bf8490802fe065e00bf81b5802fe12aa00bf825a802fe068a00bf81b7802fe085a00bf84c7802fe10da00bf8236802fe074e00bf8250802fe04d600bf80ef802fe0cd200bf81258135a014f00010053c0dac014f0a570053c125c014f054f0053c2734014f09550053c0ccc014f08950053c2384014f07510053c1634014f03db0053c13f4014f03df0053c13a4014f05b70053c169c014f001d0053c2484014f032f0053c1fec014f05510053c1034014f03450053c16cc014f036f0053c10b4014f00a7005fc2684017f0181005fc061c017f0865005fc04cc0e11) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3b81b8800ee0002003b81b5800ee0ea2003b82d9800ee085a003b818f800ee00c6003b8006800ee002a003b8035800ee0d86003b82a9800ee14b2003b8025800ee0f2a003b8220800ee1436003b82d6800ee1246003b823a800ee06aa003b82ff800ee1166064e8012c20f4004b036f0012c0db4004b036b0012c2554004b01e70012c23dc004b03030012c23d4004b03330012c2484004b07fb0012c102c004b04650012c26ac004b05770012c168c004b04970012c2944004b04a70012c250c004b05a10012c15cc004b09d70012c1e64004b057b0012c15f4004b05830012c1634004b03db0012c159c004b03dd0012c13f4004b05930012c0f7c004b05a50012c13a4004b08e70012c1d1c004b) (ReplayFast.packedGroup 2 0x3b81b6800ee0816003b8253800ee06de003b8232800ee0ada003b827e800ee07b6003b82c6800ee0b06003b8502800ee0aae003b824b800ee0ac2003b82bf800ee0b16003b81e5800ee0ab2003b82c9800ee0ade003b83fd800ee0726003b81e9800ee028a003b8021800ee0706))))
def a8 : List (Nat × Nat) := [(7,0xd9069418203f), (12,0x1a507803801820be05782a413e07e), (14,0xd986941fc0f007002b80fc03f), (18,0x6cc34a10107f83c019c0c105702400c2050), (29,0xd986942f812e09603f01e00e4070033815809004781b80c003f01800bc01c00d)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1781248005e0ab2001782db8005e0b26001785248005e09d2001781ef8005e09fa001781ed8005e0b1a001782c18005e121e0017841a8005e0af6001785028005e14fa001784268005e0e360017825b8005e0b4a001782b98005e0aae001781e48005e092a001782d08005e0f02001781c38005e020e001783f68005e003a001780938005e02620017800c8005e0076001783268005e072a001781998005e002e002383568008e004600298015800a600620029850f800a6077a0029819e800a60e520029801f800a60dca002981a3800a60846002981f3800a60b5600298262800a603da0029831d800a60052004b84d1817c2007f04e9001fc0f7c007f0429001fc03dc007f076d001fc1084007f041d001fc268c007f0853001fc04340b89002380948008e068a002383538008e0046003f81fb800fe01420502801dc065c00770129001dc049c0077017b001dc0dbc00770465001dc0db40077040b001dc125c007704a7001dc1d44007705a7001dc16dc007704e9001dc0f7c007704fd001dc0f6c0077058d001dc160c0077057b001dc15cc007705a1001dc243c00770561001dc15fc0077058b001dc0f3c00770559001dc164c00770835001dc169400770249001dc0f64007703d7001dc0dc400770001001dc0dac00770337001dc1e3400770053001dc013c0077003f001dc1a9c007707f7001dc008c00770595001dc214c00770a1f001dc061400770117001dc0d040077003b0025c248c0097096f0025c0d2c009704290025c0d7c009705af0025c082c0cf1003f8027800fe07ae003f81b8800fe0056003f839f800fe01060a1e801dc1fdc00770595001dc214c0077011704d2400660ea2001980008006606d6001981888006606160019818c8006607aa0019824b80066094e001982b0800660afe001982c580066079e001982ac80066001a001984fb800661492001981a280066001e00198124800660b4e001982db8006609d2001981ef8006609fa001981ed800660b1a001982c180066121e00198426800660792001981b78006608ca001981b6800660816001982bd800660ae6001982d080066085a0019838d80066092a001983c080066070e0019808380066003a0019809880066140a001982ab800660b260019841a800660b4a0019825b8006614fa0019811b800660d6e0019835f8006612120019800c800ee0b5e003b83b6800ee0abe003b8105800ee01ce003b831a800ee08620554800cc000400330319000cc0c2c003303d5000cc0d140033000f000cc0034003309f7000cc092400330751000cc169c003305b7000cc13a4003303df000cc13f4003303db000cc163400330583000cc243c0033084d000cc0f240033036f000cc10b400330465000cc125c0033071b000cc125400330387000cc041c00330a7d000cc129c00330561000cc15fc0033058b000cc0f3c00330559000cc29240033036b000cc0c440033036d000cc102c0033057b000cc15cc003305a1000cc1e040033001d000cc04c4003306bf000cc1adc00330129000cc049c00330315000cc0f5c003307ed000cc281400330557000cc164c00330835000cc1694003304b7000cc08dc00330337000cc141400330017000cc193400330019001dc1c9c007703b5001dc008c007706ad001dc128c007703f3001dc0f9c0989001d834f80076160e0698800cc0adc003302b1000cc0f04003305ab000cc037c0033010f000cc1afc00330131034c400360002000d81b580036068a000d824b80036094e000d82b0800360afe000d82c5800360ea2000d83e480036001a0019818a8006606220019818c800660616001981e7800660b4e001981e48006607aa001982ac800660b6e001982748006607be0019827e800661616001981ed800660b1a001982c180066121e001985818006616020019854480ea2001b03450006c1f24001b032d0006c003c001b03710006c0004001b036b0006c125c001b04a70006c1584001b057f0006c162c001b036f0006c1194001b036d0006c102c001b0a510006c10b4001b07510006c1fec001b09550006c0ccc001b04bf0006c079c001b00190006c0c34001b07010006c1f1c001b04df0006c0c4c001b03170006c20fc001b03cf0006c169c001b03c90006c09a4001b03a90006c2414001b03870006c23d4001b03d90006c0f5c001b05590006c16dc001b01090006c010c001b07890006c0514001b05930006c13a4001b0a8b0006c056c001b01990006c0564001b05a50006c0f7c001b04fd0006c0f6c001b058d0006c160c001b057b0006c2814001b05730006c155c001b05a10006c0074001b0a1f0006c0d04001b00950006c024c001b09230006c1b0c001b08a50006c1b04001b07910006c0d54001b07950006c1674001b000d001dc151c007709a3001dc16ac00770553001dc25ec0077098b001dc26040077047502f14007602b6001d80ab800760212001d8025800760106001d83618007609ce001d80318007600b2001d82d7800760eda001d836f80076098a001d823a800760266001d81f3817220033036f000cc0db400330001000cc0dac00330955000cc079c003304bf000cc0ccc00330921000cc1fec00330345000cc1f240033032d000cc003c00330371000cc12d400330497000cc129c00330561000cc15fc0033058b000cc1d44003305b3000cc11940033042d000cc102c00330019000ec23d4003b001d001dc1f7400770303001dc0c1c0077078f001dc2394007708f7001dc20f400770025001dc0e8c00770383001dc15b4007703c7001dc0e4c007703cb001dc0f4c007703d1001dc13f400770043001dc156400770789001dc0514007703db001dc164c00770157001dc056c00770199001dc05640077058d001dc15bc00770583001dc15ec00770573001dc16840077003b001fc1b7c007f03f9001fc140c007f0407001fc1024007f06c1001fc248c007f006f001fc016c007f0059001fc1eb4007f05b1001fc1c24007f0797001fc020c007f0475001fc04cc0b91) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1e7000bc0ccc002f0921000bc0cbc002f07fb000bc0034002f000f000bc0d14002f0751000bc16cc002f0497000bc129c002f0561000bc0cb4002f0833000bc24e4002f094d000bc031c002f00cd000bc00b4002f084d000bc1634002f0835000bc15ec002f078d000bc2164002f0a09000bc20a4002f03db000bc15cc002f094f000bc13f4002f092d000bc1e04002f0533000bc0f7c002f056d000bc229c002f02a5000bc13a4002f0317000bc28ac002f013903a240036001e000d80008003606d6000d81a2800360ea2000d81b78003606da000d80068005e13ee0017800b800661242001980e58006612aa0019819780066005e001980168006606660019825f800660032002382d38008e0492002384998008e072a002382db8008e06b2002384a88008e0086002382748008e0ae6002381ef8008e0f020023827e8008e104e002384538008e109a0023814f8008e054a0023849f8008e103a002381a78201200330345000cc003400330017000cc072c003309f7000cc003c00330001000cc129c00330497000cc0c3400330953000cc1f8400330925000cc1e7400330911000cc24b40033057b02b94005e001a001784fb8005e001e001780008005e06d6001781a28005e092e001782538005e0ac2001782bf8005e0b16001781b78005e08ca001782168005e06da001782058005e0ea20017818a8005e06220017811b8005e0632001781858005e07ae001781ec8005e079e001782d38005e07aa) (ReplayFast.packedGroup 0 0xbc0dbc002f036d000bc0004002f036b000bc2554002f))))
def a9 : List (Nat × Nat) := [(6,0xd283040fc03f), (11,0x34a0f0060814007e01f), (14,0x6c52d305801fc0fc04001f80e406102f014009e020)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1390025c1ea40ac9004382b38010e02ca004384ac8253a00770017001dc27dc0077036f001dc11940077042d001dc24840077032f001dc0d1400770031001dc138400770717001dc0d5c0077036d001dc00040077036b001dc2554007701e7001dc142c007707d5001dc00a40077000d001dc0da400770825001dc003c00770875001dc20a400770333001dc125c007704a7001dc15840077057f001dc162c00770751001dc16cc0077040b001dc20d40077057b001dc28140077078d001dc293c00770573001dc155c007708df001dc168400770749001dc250c00770559001dc15b4007703c7001dc164c007708c9001dc15bc0077002f001dc058c007706b7001dc1afc00770909001dc16c400770709001dc123c007700e7001dc1274007701eb02aa400c6001a00318007800c6092e00318253800c60ac2003181b7800c608ca003181b6800c6081600318018800ee0b1a003b82c1800ee14ba003b8062800ee0196003b82c0800ee093205868018c00340063002d0018c0dbc0063036d0018c003c006303690018c00040063036b0018c2554006303330018c12fc006302690018c010c006301e70018c0d14006300170018c21d4006308290018c1d44006305b30018c0f6c006305670018c13f4006303df0018c00c400770583001dc20b400770937001dc253c005d003181ed800c609fa003181ef800c609d2003181a2800c606de003181b6800c60002003181b5800c612aa003180f3800c6001a00318007800c6002e0031843a800c60ace00318016800c606d200318199800c6097e00318134800c60052003180b0800c613ee00318490800c6065e003183fd800c6096a0031824b800c608ca00318205800c614a200318216800c6007600318190800c6126e00318467800c60e2e00318428800c6045e003183e5800c609ea003182ab800c60096003180be800c602be003180cc800c60062004f81b18013e049e004f81878013e10c6004f83348013e028a004f81a18013e10da004f84068013e1342004f84bb8013e130a004f802780166038a0059815c801660cba0059818f800fa0063036f0018c11940063036d0018c102c006304970018c129c0063000f0018c00340063022f0018c15f4006305730018c1684006304e90018c0da4006303450018c00040063036b0018c2554006301e70018c005c006308750018c1794006300290018c0584006309f70018c24840063032f0018c12d4006306050018c1d14006303670018c09ac00630031002cc19a400b3024b002cc090c00b30599002cc158c00b30085038a4013e0ca6004f82b28013e10e2004f80e68013e0216004f83428013e0a0205548025c0dbc0097036d0025c00040097036b0025c2554009701e70025c1f2c009708510025c005c009709f70025c11940097042d0025c24840097032f0025c0d14009707170025c003c0097000d0025c0da4009703330025c12fc009702690025c010c009708750025c1794009700290025c20a4009707fb0025c12d4009707510025c16cc009704970025c14cc0097002f0025c0d74009700310025c019c009703670025c18140097024f0025c19a40097003f0025c194c009705490025c1594009701cd0025c04d40097065d0025c16b4009701c10025c11d4009704d70025c17fc009707bd0025c118c009704570025c14c4009704a10025c076c12ed003f825a800fe06de003f81b6800fe03ce003f83e5800fe0cd2003f8191800fe10a2003f825f800fe08ca003f8216800fe092e003f80e2800fe0e6e003f832e800fe0c52003f8230800fe0c86003f826b800fe0856003f83db800fe055a003f82f0800fe090e07a8801dc0f6c007704fd001dc0f7c00770345001dc0dbc0077036d001dc00040077036b001dc2554007701e7001dc00340077000f001dc005c00770875001dc159c0077002d001dc0da400770333001dc12fc00770269001dc010c00770029001dc058400770525001dc179400770829001dc27dc00770921001dc0cbc007707fb001dc0dcc007704b5001dc1d44007705b3001dc11940077042d001dc125c0077094f001dc14cc0077035d001dc00bc0077033b001dc20f400770077001dc01a400770065001dc1f94007704f1001dc282c007704f5001dc155c007709d9001dc065400770031001dc0d9c0077086d001dc1814007708b7001dc26840077024f001dc25dc00770997001dc261400770669001dc21c4007704a1001dc07140077065d001dc18a400770461001dc10d40077023d001dc135c007705e1001dc0ab4007704850310400c606ba00318274800c606de003181b6800c6001e00318006800c606d200318000800c606d6003184aa800c606660031825f800c604d200318021800c603ce00318490800c6065e003183fd800c606e60031825a800c6068a003183a8800c60b6600318216800c6092e003181d3800c610ca00318135800c6061e00318099800c6027200318334800c60b5a003182b2800c6049600318121800c60406003180fb800c6159a0031826b800c60a960031831d800c603be0031814281c0a005f04e90017c1fec005f036b0017c0554005f07690017c051410c5002d81d0800b6018a002d8065821620053000d0014c0dbc0053036d0014c00040053036b0014c2554005301e70014c0d140053000f0014c005c005308750014c20a4005309f70014c12fc005303330014c0da4005307510014c16cc005308390014c1f1c005304df0014c0c4c005303170014c20fc005303210014c09a4005300430014c008c005300290016c1634005b002b0016c056c005b01990016c253c005b025b01d0400ae1242002b8197800ae0ff6002b83c28223a005307c70014c0dbc0053036d0014c079c0053000d0014c0d14005304650014c102c005305830014c2974005300c50014c032c1075002384fb8008e0f8e002381a28008e06de002381b68008e03ce002380068008e001e0023843a8008e0ace002381cf8008e0b1a002380628008e0196083a800cc208c128d) (ReplayFast.packedGroup 3 0x4f81ef8013e005e004f80308013e0096004f824f8013e0ace004f824b8013e14a2004f803e8013e0aba004f81c08013e046a004f80348013e0faa004f82568013e0b62004f82418013e093a004f84008013e0422004f82218013e0876004f82a58013e0b0a004f82508013e0486004f804c8013e03b6004f83348013e0ba2004f84c28013e04d6004f80778013e0bfe004f82c78013e1166064e8025c0d740097058d0025c0f6c009704fd0025c0f7c009704e90025c10b4009704650025c1384009707d50025c10ac009701eb0025c12740097048f0025c192c009704ad0025c0944009702570025c1204009706690025c12840097024f0025c092c009702030025c0764009707450025c17ac0097))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4f825f8013e06da004f80f38013e002e004f84fb8013e0052004f80188013e0a16004f801d8013e0b06004f80068013e10ea004f84148013e0666004f82058013e06d2004f84128013e0b1a004f81ed8013e09fa004f82b68013e1286004f82d08013e0f32004f83a88013e0b66004f82708013e0e2e004f81ab8013e13ae004f80218013e0a66) (ReplayFast.packedGroup 1 0x13e06de004f82168013e08ca004f81a28013e0002004f825a8013e001e004f81b98013e0ff6004f81b58013e12aa004f84908013e065e))))
def a10 : List (Nat × Nat) := [(12,0x3a11ac42e20e404001fc0dc06402a014009e00e), (17,0x6941c20c1054813807e01e), (20,0x34a0f007083040a003f), (21,0x65f0b803e01e00e106f02b010006e02800c005a028), (22,0x1a505701fc0aa03f), (23,0x7030b804041e00c1037014006002d), (24,0x34a0f006082b80a003f), (29,0xc441a507803040a003f), (31,0x34a0f907403241820be05c02b81520a004f824411c00c), (33,0x74234e85c41c80ce04001fc0dc06403081780a000e), (37,0x197c2020e4070030417c0b305802bc1580a9052828013e08703881a408002a), (39,0x6941e00ea060814007e00e)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7510025c16cc009704970025c129c009705610025c0dbc009704650025c0db40097040b0025c012c009f004f002cc27dc00b30939002cc253400b300c7002cc033400b30847002cc163400b30835002cc15ec00b30a05002cc29f400b30a4f002cc216400b30a1b002cc09b400b3084d002cc0f6c00b30567002cc15cc00b30557002cc1e6c00b300f3002cc168400b3013104694013e0096004f80118013e0002004f800b8013e0632004f818a8013e001a004f81b58013e068a004f83a88013e0b66004f81b78013e08ca004f82168013e06da004f82058013e092e004f826a8013e0f92004f85808013e09c2004f838b8013e121e004f825c8013e03ce004f854e8013e06ae004f82c18013e0a36004f82a68013e1092004f82d08013e0b1a004f82ab8013e0ab6004f84a18013e07b6004f82b38013e0a46004f827e8013e07be004f82748013e0e8a004f846a8013e0262004f848c8013e02a2004f80a681dea009700010025c005c009702370025c0c440097000d0025c003c009703730025c12d4009703450025c0dbc009704650025c10b4009704970025c1344009704950025c1c6c009704b90025c211c009709f70025c00ec009702c50025c18dc009706590025c2204009706690025c0944009706730025c152c009704570025c08f40941003b81b7800ee085a003b8232800ee092a003b8191800ee092e003b838e8150a004700010011c005c004703190011c08dc0047000d0011c0d140047036f0011c11940047042d0011c125c0047036d0011c0d3c00470023001dc27dc007704d5001dc1f240077003b0025c2c04009704e10025c243c009704b90025c079c009705830025c1534009708490025c1634009705670025c041c009701030025c156c0097071d02b2400ee068a003b8006800ee0046003b84fb800ee0f92003b801d8012e069e004b80008012e002e004b818c8012e06d2004b80078012e02c2004b853b8012e146e0030801dc0314007700cb0525400c6073e0031808380dda004700c70011c03341495001780078005e0002001781b58005e068a001781b78005e06da001784908005e12aa001781978005e03ce0017800b8008e069e002380188008e0046003b840f800ee114e003b84fb800ee0f02003b84a8815ca004700310011c005c004700010011c0dac004709550011c1fec0047000d0011c0da40047000f0011c0d140047036f0011c11940047042d0011c09240047093d0011c008c00770701001dc042400770a4f001dc08bc06ed0031800b800c606de003181b6800c60002003181b5800c612aa003180f3800c6124200318197800c60ff600318006800c606d200318007800c6068a00318014800c60492003180b0800c610ea08608014c0d3c0053084d0014c229c005307630014c144c06fd001781b78005e06da001780008005e06d6001784aa8005e03ce0017825f8005e0666001784908005e065e001780068005e06d2001780078005e06e60017825a8005e068a001782058005e08ca001784d58005e0aee001782d18005e085a0017824b8005e002e002984fb800a610ea00298014800c60062003b8285800ee09c2003b8412800ee0faa003b838b800ee06ae003b801d8012e0b06004b82c68012e07b6004b82b38012e09fa004b81ef8012e0ada004b82748012e1286004b82d08012e0f32004b80278012e1192004b802c8012e095a004b84188012e0906004b823f8012e093a004b84008012e066a004b80258016e0a96005b82c28016e0c96005b81218016e1382005b83158016e0876005b83348016e0896005b80ed8016e04d6005b82cd8016e130a005b83a38016e0bfe005b81fe8016e1166005b83278016e0b1e005b808c8016e110a005b80cb81a720097036f0025c10b4009704650025c005c009709f70025c00c4009704e10025c0db4009700010025c0dac009709550025c079c0097050b0025c0d14009707d50025c0164009704ad0025c120c0097049d0025c0cd4009700290025c0034009703690025c24840097032f0025c20940097000f0025c21d40097003b0025c160c0097058d0025c159c0097004f0025c2324009703330025c102c009703db0025c13f40097056d0025c250c009705a10025c1e64009703df0025c13a4009708290025c12fc009707fb0025c0dcc009704b50025c26ac009705770025c168c009703410025c0944009702110025c23fc009706690025c127c009700850025c093c0097024b0025c012c00b70745002dc166c00b70533002dc05f40e29005981b78016606da005980008016606d6005984aa8016603ce005982328016600620059828580166068a0059821680166002e005984fb8016609c2005983ea8016600520059849080166065e005980068016606d2005980078016606e60059825a80166092e0059823a80166091e0059824e8016603d2005980fb8016603f6005980f5801660a96005983348016604a60059813580166094200598381801660c0a0059845b8016603aa00598227801660be606208027c0004009f036b0027c2554009f03330027c0dbc009f04650027c0db4009f040b0027c079c009f00170027c27dc009f03450027c00c4009f050b0027c00a4009f000d0027c0da4009f09210027c0cbc009f08250027c00ec009f05830027c1634009f03db0027c13f4009f056d0027c250c009f05a10027c1e64009f09d70027c0f7c009f04e90027c003c009f08750027c159c009f042d0027c1384009f07170027c0d5c009f07d50027c20a4009f04bf0027c1fec009f03730027c12d4009f04970027c2944009f07510027c16cc009f00430027c14cc009f002f0027c0d74009f007d0027c01a4009f00610027c0194009f03810027c1574009f02350027c0654009f004b0027c013c00b30475002cc123c00b305ad002cc127400b30135002cc04cc00b301e9002cc07e400b301f7002cc159400b30863002cc1d1400b3054b002cc19a400b3086d002cc094c00b309a1002cc1c0c00b305e7002cc0ab40f51) (ReplayFast.packedGroup 3 0x943002dc235400b70131002dc0e7c00b70a77002cc125c00b304a7002cc158400b3057f002cc162c00b30559002cc164c00b305a5002cc13f400b303df002cc0dbc00b30465002cc0db400b3040b002cc294400b30751002cc16cc00b308cf002cc28cc00b309dd002cc275400b305b1002cc11d40b59004f80068013e068a004f80078013e0096004f849e8013e0f92004f81b48013e0002004f800b8013e0632004f80b08013e0a4a004f81888013e062a004f81b58013e06de004f82328013e06da004f82058013e094e004f824b8013e0af6004f85818013e0ae6004f82d08250a009700230025c0004009700170025c0c64009703110025c0034009703690025c003c0097036b0025c0d140097))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf0027c012c009f093d0027c1f24009f03690027c0004009f00170027c0c64009f01610027c1494009f002d0027c008c009f03150027c0dac009f036f0027c1194009f036d0027c102c009f04a70027c125c009f004f002dc160c00b7022f002dc163400b70907002dc15f400b704f5002dc0e9400b703db002dc15cc00b70557002dc168400b7) (ReplayFast.packedGroup 0 0x9f000d0027c0d14009f))))
def a11 : List (Nat × Nat) := [(11,0xd283c018203f), (17,0xd283040a203f), (20,0x1a507203801820be05782800e2051), (24,0x19c0ae04801840a202e), (29,0xd2834017c0b0057828013e091), (37,0xd2830415e03f), (39,0xd2830412003f), (44,0x6b12aa069429c0fe07202b812006402f01500a004f)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb10001c2a04000700710001c2164000708ff0001c206c00070a1b0001c204c0007065f0001c15ec00070a050001c2c0c000705730001c155c000705a10001c236c000701270001c03540007005d0001c00440007078d0001c023c000706cd0001c02940007059d0001c140c000704470001c000c00c701130031c16f400c7049b0031c10540bb90011806a80046024e001181b78004608ca001181b68004608160011824b80046094e001182bd800460ae6001182d080046001a001182a2800460002001181b5800460ea200118051800460d9a00118048800460b320011850380046088e001180088018e023a006382e08018e0d260063820c8018e081e05dc802ec0ec400bb049901dd4012e0002004b80058012e068a004b82718012e0fca004b80078012e1242004b81808012e0586004b81828012e0612004b81968012e001a004b82a28012e06d6004b81b78012e08ca004b82168012e06da004b82058012e0ea2004b82538012e092e004b852f8012e0afa004b827a8012e06ee004b81d18012e074a004b81d38012e0b06004b82b98012e0aae004b82c68012e0b42004b81ed8012e09fa004b81ef8012e09d2004b82db8012e0096005d81a68017609ca005d8501801760e56005d84ff801760b1e005d81a7801760aca005d808c801760e62005d80878017602f6005d8093801760256005d809680176025e005d80cb80176009e005d844a8017600f2005d80a4801760146005d801680176123a005d836e8017602ee06cc8027c1514009f007f0027c023c009f013f0027c1c8c009f06cd0027c1a3c009f0191048e4012e06de004b82328012e14be004b82c18012e0b1a004b81ed8012e06da004b82058012e092e004b82538012e0afa004b82b98012e0b42004b827a8012e0aae004b80008012e0016004b84908012e060a004b81d28012e0612004b81d18012e06ee004b81d08012e001a004b82a28012e06d6004b85288012e073e004b80188012e119e004b83bb8012e11aa004b80938012e005a004b845f8012e00fe07d88016c01e40e81000b8005800b6001a002d82a2800b6024a03a88007c0034001f05450007c00cc001f09f70007c002c001f03450007c0dbc001f04650007c0db4001f040b0007c129c001f04970007c1d74001f07610007c1684001f08390007c15cc001f057b0007c15f4001f00ab0007c2a14001f05850007c1c44001f077d03fd4002e001a000b82a28002e0002000b81a28002e06de000b82328002e085a000b81b68002e0816000b82538002e092e000b81b48002e0176000b805c8002e0366000b84fb8002e14ee000b852f8002e0afa000b82a78002e0b06000b82b98002e0b1a000b82d08002e07b6000b827e8002e0016000f82b68003e0a76000f83808003e0eba09208005c0dbc001704650005c0db40017040b0005c125c001704a70005c0034001705450005c02e40017057d0005c15cc001705a10005c297c001705830005c29dc001700bb0005c27dc001703450005c1f5c001709210005c002c001f0a370007c008c001f02a70007c163c001f05650007c003c10f1000b81b78002e08ca000b81b68002e0816000b824b8002e094e000b80068002e0a8a000b805c8002e0afa000b82b98002e0b42000b83eb8002e015e000b805a8002e1496000b81cc8002e0176000b84fb8002e06d2000b80d98002e0a4e000b80008002e06d6000b81a28002e06ee000b8005800b60666002d8046800b600f208948011c0a84146d000f824b8003e0ea2000f81b68003e0816000f81b78003e08ca000f80068003e0a8a000f805c8003e120e000f853b8003e094e000f82b08003e0afe000f82c58003e005a000f82ac8003e0b26000f82d28003e06d2000f85198003e0afa000f82b98003e0b42000f83eb8003e1242000f852f8003e0b06000f82c68003e07b6000f84948003e09fa000f81ef8003e09ea000f82ab8003e015e000f805a8003e1496000f81cc8003e0176000f84fb8003e0a4e000f80008003e06d6000f81a28003e0b66000f82168003e141e000f80988003e00b2000f82a08003e0fca000f82788003e146e000f81628003e0596000f81678003e001e002382568008e0b62002380778008e094a0023835e8008e0aaa002381a38008e03e6002380eb8008e0f72063a8007c13f4001f03df0007c1d44001f05b30007c0dbc001f042d0007c11d4001f05ad0007c037c001f06ff0007c1af4001f05530007c0d2c001f00ed0007c085c001f09a10007c25a40cf1000d800780036001a002380258008e0046004f84878013e045e0a768011c0d140047000d0011c003c0047004b0011c24f4004707c90011c01bc0047058d0011c159c004703db0011c019c004705570011c018c0047004f0011c0da4004700010011c005c004703190011c0584004705250011c00b400470023002ec0c4400bb0315002ec0dac00bb0751002ec16cc00bb0a37002ec0a8400bb02a7002e401be0096006f8006801be001e006f824b801be094e006f82b0801be06de006f8232801be06da006f8205801be0b06006f852e801be018a006f8065801be0b02006f824c8161a00bb04fd002ec0f7c00bb04e9002ec1d1c00bb0745002ec017400df006f003ac0e7400eb039b003ac046400eb010f034e401be018a006f8065801be1456006f8514801be021e006f808c81a7200cf004b0033c003400cf000f0033c0dbc00cf04650033c0db400cf040b0033c129c00cf0a050033c08bc09e9006380258018e001a006380078018e106a006381178241a00bb0131002ec13f400bb03df002ec26e400bb005b002ec031400bb00cb002ec13e400bb0a0105154016e09fa005b81ef8016e1372005b80d28016e0262005b80978016e025a005b80bd8016e073a005b81cd8016e0232005b80878016e1402005b802d801760b62005d823a801760b5a005d80b380176026e005d8363801760db6005d80c58247200b70131002dc04bc00b7012d002dc050400b700ef002dc247400b706bd002dc03a40d69) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x11824b800460ace001183958004605a2091e8007c1194001f042d0007c0d3c001f01070007c1cac0acd000b84908002e0b1a000b81ed8002e08ca000b82168002e11aa000b824d8002e0eee000b80878002e0ace000b84ff815920007000d0001c1514000700030005c243c00170a570005c29dc001700ab0005c02c411fd000380058000e001a000382a28000e0002000380018003e13ee000f80198003e14d609208001c002c0007000d0001c1514000700010001c0dac000703450001c0dbc000704650001c0db40007040b0001c1d44000704a70001c125c000704e30001c1f940007000f0001c2484000703090001c0c14000705370001c0c040007054f0001c0dc40007004b0001c02ac0007) (ReplayFast.packedGroup 2 0x460006001181a280046001a001182a280046121e0011852b8004613f60011828c8004613ee00118069800461242001183a8800460b06001182c68004607b60011827e8004607be00118274800460b6e001182d3800460582001181b780046085a001182328004609c2001181b68004603ce0011825c8004608e600118238800460002))))
def a12 : List (Nat × Nat) := [(1,0x69415c03f), (5,0xcbe5a60b003b81bc0a504702000f206102d81500a0020), (6,0x69418203f), (7,0xd3a0ee05f029413e08e030814403c011), (8,0xd2839409c03f), (17,0x34a0f1072033413e091), (22,0x5a62aa04400a0041016808002200e), (39,0x1698aa81780a6052028011006002000fa07902e01600a004d02480a4040011), (45,0x1d08d625540b083901980c805702000fe07d03c81900c205e02a014009e02e), (46,0x1b307c01e0074036)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4182b0801060afe004182c5801060082004b82b48012e09fa004b84788012e07be004b80088012e01ca04e88020c125c0083054f0020c295c008305370020c0dbc0083042d0020c27b4008309f70020c1194008304b70020c15440083040d0020c00040083036d0020c102c00830a510020c048c008300410025c293c0097055d0025c160c0097058d0025c0f6c009704fd0025c036c009703df0025c0e14009704e90025c039402d9004184fb8010602460041824b801060a9e0041852b801060a6e004181b780106085a004184f68010608ca0041825b80106094e004182b0801060afe004182c5801060aa200418206801060ab20041800080106020e004180198010601ca004182748010607be0041827e801060fb6004181ed801060f9a004182c68160a006704b50019c27dc0067036d0019c15440067041f0019c1034006700010019c0dbc006704650019c102c006704a70019c125c006700410019c0f6c0067058d0019c160c0067057b0019c2814006707cd0019c1fa4006705730019c155c006700330025c00d4009700d50025c168400970a270025c1a7c009706990025c1abc00970a250025c100c10bd0041825a8010613ee004182a880106081a004180008010606da0041800680106136e00418019801060d3e0041834c80106007a0041801a8010601ae00418401801060d2e004183688010600d60798801ec1a94007b06af001ec1044007b04170433400ce096a00338000800ce06da00338205800ce094e00338093800ce025200338095800ce0d560033834b800ce0e7200338352800ce0d5e003381f2800ce0802003381f681762001b09f70006c1544001b040d0006c153c001b00010006c0dbc001b04650006c0db4001b040b0006c1684001b08ef0006c04a41475000384fb8000e092e000382538000e0ac2000382bf8000e0b16000382a88000e081a000382ac8000e0b26000383a88000e1012000385208000e0006000d800880036001a003382d3800ce070e003382db800ce020e00338274800ce1506003381ef800ce0f9a0033827e800ce0b06003381ed81632002304b50008c15440023040d0008c153c002300010008c125c002304a70008c15840023057f0008c162c0023036f0008c11940023036d0008c102c002305670008c0dfc002305690008c1634002305830008c15ec002307cd0008c15cc002305a10008c290c00230a3b0008c28fc0f19000d84fb800361012000d81b6800360aa2000d820f80036081a000d82a78003614ae000d800080036092e000d81b78003608ca000d82058003614a2000d83a8800360b66000d821680036001a00118527800460ab6001182ae800460b06001182b8800460b1a001182d08004607b60011827e8004607be001182748004613720011852a800461626001180cd800461472001184f381d7a001b04b50006c125c001b04a70006c1584001b057f0006c162c001b05510006c1034001b05590006c0004001b01070006c215c001b000d0008c0f7c002304fd0008c1f6c002303db0008c1f340023058d02c140036020e000d81b6800360aa2000d820f80036081a000d852b800360002000d83a8800360b66000d84dc8003613d6000d85778003607b6000d82c68160a000704970001c129c000705610001c15fc0007058b0001c15440007040d0001c1564000705930001c2904000708090001c12d40007036d0001c107c0007054f0001c295c000700010001c1d44000705b30001c0dbc000704650001c102c0007056d0001c0f1c000703830001c15bc000703d50001c13f4000709b90001c13a4000703db0001c1634000705830001c15ec000707cd0001c15cc0007082f0001c16840007089d0001c035c0007019b0001c22bc0d410001824b80006068a000180008000e001a000382a28000e000600118008800ce007a00338020800ce0a9e003380198012e1602004b829b8012e0a76004b84fb8012e017603d48019c0104006700110019c000c0067000d0019c1514006700010019c0d14006709210019c00cc009709f70025c017c0097081f0025c1f840097063f0025c1d940c050041801e80106000600418006801060a8a004181a2801060082004b84908012e0066004b84fb8012e01a6004b840f8012e015e004b805a8286a0083003d0020c0044008300030020c0034008305450020c0004008303450020c2c04008309f70020c02ec008300ad0020c02cc008302590020c0c241435003d8008800f60006003d8006800f60a8a003d8000800f606d6003d81a2800f606de003d8232800f6085a003d824b800f606b2003d801e801061602004184f2801060e36004184fb801060e9a0041824a80106017600418056801060166004180208012e143e004b840d8012e1412004b81828012e0602004b857f801720083000d0020c1514008300030020c0d14008300110020c00f400830b010020c27dc008300ad0020c02cc00830a4b0020c02ec0083036f0020c10b4008304650020c125c0083071b0020c1254008303590020c1d34008309e50020c00040083054f0020c14dc008303870020c0f24008307fd0020c0ed400830a830020c27d40083007901ca400f606b2003d8008800f60006003d8006800f60a8a003d8000800f6068a003d8253800f61242003d83b0800f60e9a003d801e801060082004b83f08012e01a6004b85038012e0c7e004b83018012e13f607648008c000c0023000d0008c1514002300010008c0dac002303450008c0dbc002304650008c10b40023036d0008c102c002307510008c243c00230a570008c12e4002301e70008c2a74002305830008c27ec002305190008c146c0023054d0008c16840023058d0008c27dc002305570008c0f6c002300d30008c207c002304e10008c13f4002309210008c2124002303df0008c13a4002305b70008c169c002302c10008c2374002303050008c156c002307450008c003c002300110025c2324009707770025c2354009701270025c00b4009702390025c01fc112d) (ReplayFast.packedGroup 3 0x4b82a78012e0a76004b81b78012e08ca004b826c8012e0d1a004b83f38012e099e004b816c8012e05b6004b84cc812b20083036f0020c10b400830a570020c27b4008309f70020c13b4008304970020c129c008305610020c15fc0083058b0020c15440083040d0020c15640083054f0020c0004008304650020c0db40083040b0020c000c008305370020c01040097056d0025c0f1c009703830025c13f4009703db0025c1634009705830025c15ec009707cd0025c15cc009705a10025c1f3c009700350025c1fa40097034f0025c041400970101051740106092e004182a78010614ae0041829b8010606de004182168010613da004184fb8010608ca0041825b801060aa20041820680106094e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x58b001ac1544006b040d001ac1564006b036d001ac107c006b0a57001ac0004006b0751001ac16cc006b036f001ac1194006b040b001ac1634006b0a59001ac160c006b057b001ac293c006b0573001ac0404006b07cd001ac1684006b07e9001ac00d400c707cf0031c0f7c00c704e90031c16dc00c70aef0031c26e40b4d004b824b8012e14ae) (ReplayFast.packedGroup 0 0x1ac12d4006b0497001ac129c006b0561001ac15fc006b))))
def a13 : List (Nat × Nat) := [(0,0x34a03f), (1,0x3641a507f038019c09e048010404000e), (6,0x1ac4ba01b20d2827810006102f014004000e), (8,0x6c834a0ce04802000bc04e020808003e00e), (25,0x6c834a09e04001840bc050020808002200e), (26,0x1a703641a507f033012004f020808003e00e), (30,0xd6211e02f01740b205401f008003e00e), (32,0x3641a5078838019c0af04f024008200e), (37,0x6c834a0ff07883b81c20be)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x71001bc209c006f0361001bc26b4006f036f001bc10b4006f0497001bc1bc4006f084f001bc1194006f0495001bc0d3c006f0921001bc0cbc006f07fb001bc153c006f036d001bc00dc007303db001cc163400730583001cc1e3400730507001cc0cdc007300390046c2244011b05330046c01ec011b00610046c0d74011b05450046c271c011b050d0046c0714011b01f90046c080c011b01bb0046c073c011b06530046c1524011b049d0046c19a4011b049f0046c123c011b026b0046c1114011b05ff0046c14c4011b01c10046c118c09ad0039852b800e6104e003981b0800e6109e003983f0800e6010a003981b5800e600e20039819c800e606da003982a8800e6083e00398206800e60002003980b1800e6034e00398498800e607aa0039840f824ba006f0a57001bc0214006f036b001bc01c4006f0827001bc0d84006f09ad001bc2484006f054f001bc125c006f04fd001bc15b4006f050d001bc207c006f0545001bc27dc006f0767001bc1d2c006f0037001cc00e4011b05570046c2084011b009303cc4021600e20085849080216065e008583fd802160aa2008582a78021614ae0085825380216011a008582a280216010a009581ac80256103e009584fb802560ece009583a5802560eaa0095801b802560072009582ab802561042009583f080256114e0095842780256104e00958503802560eb2009584048025606c2009582c180256135a009582c6802560f32009581ed802560ace009582758024e069e009381b68024e0aa20093820f8024e081a0093844d8024e02c60a688042c0234010b05450042c01c4010b09210042c0cbc010b07fb0042c295c010b036f0042c1194010b042d0042c0214012704e10049c1c5c012707610049c138c012705090049c229c011f036f0047c1194011f042d0047c01c4011f09210047c0cbc011f04e10047c1c5c011f04e30047c295c011f07610047c209c011f02910047c295c011f00710047c2484011f07610047c209c011f036f0047c10b4011f04970047c1bc4011f04650047c1384011f032f0047c1544011f054f0047c0db4011f095b0047c26b4011f00e10047c023c012706f90049c024c012b0475004ac123c012b049d004ac07e4012b01fb004ac07ac012b065d004ac272c012b049f004ac10e4012b0653004ac1c0c012b04a1004ac0754012b044f004ac179c0f510093825f8024e104e009381b78024e085a0093824b8024e0de2009382328024e09c20093838b8024e095a009382418024e09020093824e8024e066a009380488024e093e009383258024e03760093832d8024e0cba009384e58024e03b2009380f28024e063e009383218024e12d200938230819c20123042b0048c110c0123043b0048c1c0c012301c1032e4023e097e008f852b8023e104e008f81b78023e085a008f824b8023e0de2008f82328023e09c2008f80388023e1242008f81978023e03d2008f83db8023e093a008f826b8023e066a008f82478023e01e2008f82568023e1086008f83258023e08fe008f80e38023e0cde008f810181972011b00710046c2484011b032f0046c153c011b0a570046c0dbc011b04650046c142c15b90085849080216065e008581b78021608ca0085821680216092e008584a9802160e9a0085837880216160a05448038c0ce400e305510038c153c00e30a570038c0dbc00e304650038c10b400e304970038c13b400e306f30038c2c0400e309e50038c1c6c00e304b70038c27dc00e303210038c125400e300710042c1514010b09cd0042c277c010b00bd0042c2c14010b034f0042c2024010b032f0042c134c010b00750042c020c010b0ad705704020e06de008382328020e06da008382058020e092e008382538020e00ee008381ed8020e0b1a008382c18020e0af6008382b98020e0b42008382b08020e0afe008382c58020e0aa2008382068020e0ab2008382c98020e083e0083852b8020e0002008383a88020e0b660083803c8020e0f9e008380948020e01f6008380cd8020e00fe008382b78020e07aa008384dc824c200ff036f003fc119400ff036d003fc102c00ff0497003fc129c00ff058d003fc160c00ff057b003fc15cc00ff05a1003fc13b400ff0561003fc15fc00ff058b003fc103400ff0559003fc107c00ff07eb003fc1a7c00ff087d003fc164400ff0705003fc296400ff0a63003fc046c00ff0115042f401e606da007982a8801e6083e00798206801e614ae00798000801e60ea2007982d9801e6081600798253801e607be007982b6801e609d20079842b801e60b6e007982d3801e6137200798529801e60e5a00798397801e60d4600798350801e60d320079834f801e60bbe007980b7801e6031a06d2803bc154400ef054f003bc1d4400ef04fd003bc0f7c00ef0acf003bc13a400ef0067003bc169c0b6d007584fb801d61012007582a8801d60a9e0075824b801d6094e007582b0801d60afe007582c5801d60ea2007582b3801d60ad2007581e3801d60b1a0075827e801d60b0600758567801d60af6007582b98003200e3036f0038c10b400e304650038c295c00e304970038c1c6c00e304950038c0c8400e30b010038c27dc00e304b70038c279400e306f30038c13b400e305510038c153c00e304a70038c158400e3057f0038c162c00e307510038c27b400e300410038c14ec00e309b50038c012c00e308090038c01ac00e3034f0038c01bc00e305690038c004400e304fd0038c2bb400e304e901ef401be0aa2006f82a7801be0ea2006f801a801be07b6006f827e801be07be006f8274801be0b6e006f8576801be00ce05a68035c13b400d7054f0035c295c00d7036f0035c119400d7042d0035c125c00d704fb0035c291c099d006782a88019e081a006780008019e0ea2006782d98019e06da0067820f8019e14ae0067827e8019e07be006784dc8019e113e006785338019e033608fa8031c13b400c704970031c129c00c705610031c15fc00c7036f0031c0d3c00c701050031c0404145d) (ReplayFast.packedGroup 3 0x71001cc209c00730361001cc26b400730323001cc248400730339001cc0db400730551001cc107c0073036f001cc11940073040b001cc129c00730039003dc1e6400f70665003dc168400f70081003dc1f5c0dc1003981ac800e614ae00398413800e606c2003981b7800e6085a0039824b800e60de200398427800e60fc2003981a7800e6010a003981b5800e600e200398490800e6065e003983fd800e606da003982a8800e6083e00398206800e60a9e00398000800e608ca00398253800e6066e0039803d800e600c200398326800e60a8a00398412800e6125a00398499800e60ae60039849d800e60af600398299800e60b06003981ae800e6138a09c6801bc295c006f0085001bc0dac006f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x7b0040c15cc010307990040c15ec010305830040c1634010303db0040c13f4010303df0040c13a4010308870040c16dc0103096102d3401ee06b2007b81b7801ee085a007b824b801ee0de2007b83f0801ee1242007b8197801ee08ca007b81b6801ee0816007b82d0801ee125a007b83eb801ee104a0544801cc295c00730085001cc0dac0073) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x361001bc26b4006f084f001bc1f84006f034f001bc0db4006f0551001bc107c006f040d001bc0004006f0751001bc16cc006f04a7001bc125c006f0037001cc00e40103) (ReplayFast.packedGroup 0 0x1bc295c006f0085001bc0dac006f0071001bc209c006f))))))
def a14 : List (Nat × Nat) := [(27,0x1b20d2834417c0af048817809e00e), (49,0xd284001e20e4057814409e011), (51,0x1ac43641a504001fc0bc050027808003e00e), (53,0x6c834a10007883b81a00b0), (55,0xd906941fc0cc04801780a004f020808003e00e), (56,0x1b20d283c417c0af), (58,0x3641a507f038019c09e028013804000e), (59,0x1ac43641a507f03800bc050027808003e00e), (60,0x37786c834a0fe07002000bc050027808003e00e), (61,0x2e806941e00e405f02bc122061), (63,0x3771a7034a16008003c41dc0b004001d40c205e028013c04001f), (65,0x6c834a10007f03c41dc0e005802000bc050027808003e00e), (66,0x1b20d2840017c0af), (71,0x1b20d283801a20be057827c100041), (72,0x17c0b605802ac1520a004f824411c08b), (73,0x6b12aa06c834a0f0068824410006e030017809e030016807003000e)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x718365801c6111200718045801c60ed6007180a2801c60306007183c8801c60d76007182098219a00c300290030c09f400c307510030c125c00c304a70030c15cc00c3057b0030c160c00c3058d0030c0f6c00c304fd0030c0f7c00c304e90030c16dc00c305a70030c0db400c305510030c107c00c30a570030c257400c302790030c158c00c302750030c151400c3054f0030c1fec00c307590030c248400c3040d0030c000400c309ab0030c15e400c307430030c01c400c309630030c05f400c3015d0030c069c00c30061003ec1b2c00fb0889003ec027c00fb076b003ec05ac00fb06d9003ec1aec00fb040f003ec062410cd00718014801c604ea007182a2801c604f2007183a1801c604fa007183a8801c6092e00718253801c60ae6007182bd801c60b06007182c6801c607b60071827e801c607be00718274801c60b6e007182d3801c60ac60071826f801c606b2007182a8801c60a9e007183ac801c6065a007181b6801c6083e00718206801c614ae00718000801c606de007181a7801c61152007182b3801c6125600718084801c61112007180d4801c6034200718030801c60d960071804e801c6013e0071827b801c60ed6007181fe801c602d606d8801bc125c006f04a7001bc0dbc006f0465001bc0db4006f040b001bc1514006f0921001bc1d74006f05a1001bc15cc006f057b001bc160c006f058d001bc0f6c006f04fd001bc0f7c006f08c5001bc0ccc006f00370038c1e6400e3034f044340186092e00618253801860ae6006182bd801860b06006182c68018607b60061827e8018607be00618274801860a8a00618000801861356006182bc801860e860061809d801860d960061804f81daa006f0497001bc129c006f036f001bc1194006f036d001bc102c006f0545001bc2484006f075d001bc1684006f0573001bc15ec006f0583001bc1634006f0567001bc0f6c006f04fd001bc0f7c006f0761001bc2314006f07fb001bc153c006f0a57001bc0004006f09ab001bc15dc006f05a3001bc0ccc006f0799001bc026c006f0887001bc1b2c006f07ff001bc20ac006f0109001bc0fec006f08a3001bc166c0ab5002981b6800a60aa20029820f800a6081a002982a7800a614ae00298000800a6092e002981b7800a608ca00298205800a614a2002983a8800a60b6600298216800a6094e00298038800a60ff600298490800a6065e00298042800a606d60029801b800a6114e00298047800a6103e00298270800a600be0029838b800a60a8a002981ab800a609c60029826e800a60a16002980148018612aa006180c98018601020061841b8018606660061825f8018602960061804a801861286006182d0801860ae6006183cc801860af6006182c1801860b1a006181ed8018612c20061827e801861392006182998018607be0061827480186005e0061803e8018600d2006180308028600ca00a182ae80286014200a380fc8028e040600a3824e8028e100200a383348028e091e00a381358028e0b6200a383a38028e0bfe00a384f38028e02fe00a380d18028e0b9e00a383648028e13ba00a381f88028e01de00a381aa8028e0aa600a381be8028e0876064e8050c0234014304e90050c0d74014300990050c0dec014301350050c04e4014305ad0050c1d140143024f03434026611b2009983d4802660d160099823380266089e05ea8046c1374011b04810046c11ac011b09970046c179c011b04370250400de010a003781b5800de00e200378490800de065e003783fd800de06da003782a8800de083e00378206800de0a9e0037852b800de0002003783a8800de0b66003781b7800de08ca00378216800de081600378253800de092e003781a7800de006e008d804680266069a0099804780266103e009982708026600be0099838b802660c8200998328802660a8a009981ab8026609c600998141802660a16009984aa8026603260099841b8026606660099825f8026602960099804a802661286009982d0802660ae6009983cc802660af6009982c1802660b1a009984b0802660a66009981ae8026601420099804c8028e090200a382358028e132e00a382f38028e086e04a08050c0dac014305450050c2554014304bf0050c0dbc014304650050c142c014308370050c24840143008d0050c0d34014306510050c0cbc0143042d0050c125c014301f90050c080c014301c30050c1274014308010050c19a4014304d70050c123c0143026b0050c1184014304630050c17fc11650099846c802660cc6009983458026608ce00998227817aa012b07fb004ac052c012b0497004ac129c012b0561004ac15fc012b058b004ac1544012b040d004ac1564012b0593004ac0db4012b041f004ac0004012b036f004ac1194012b040b004ac15b4012b056f004ac0e0c012b0393004ac13f4012b007d004ac0f6c012b08a1004ac221c012b058d004ac069c012b0583004ac24c4012b0a0504644023e1242008f82a78023e14ae008f824b8023e12a6008f83aa8023e0a1a05448046c0cbc011b036f0046c1194011b042d0046c125c011b00810046c2134011b04c30046c1514011b073304f44020606de008182328020606da0081820580206094e0081824b802060ace008182c6802060b06008182bd802060ae6008182d0802060f02008184a180206103e03c6801bc0214006f0071001bc2484006f054f001bc295c006f04a7001bc125c006f084f001bc0234006f00370040c159c0103058d0040c160c0103057b0040c15cc0103092d0040c1d2c010303c70040c14340a8900378046800de14ae003783f0800de109e0037801c800de010a00378038800de010200368046c0dbc011b042d0046c125c011b0a570046c1bc4011b07e10046c0214011b036b0046c01c4011b09210046c0cbc011b081f0046c023c011b082502a2402061242008182a78020614ae0081824b8020613ee0081849a8020609d60081840b802060aae00818286802060ece0544801cc0d5c00730809001cc1f9413ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x61844381e62006f0029001bc09f4006f0751001bc125c006f04a7001bc0dbc006f0465001bc0db4006f040b001bc09d4006f0545001bc2484006f075d001bc1684006f0573001bc15ec006f0583001bc1634006f03db001bc13f4006f03df001bc13a4006f05b7001bc169c006f0551001bc107c006f0a57001bc2574006f0279001bc158c006f0761001bc137c006f0277001bc1d6c006f054f001bc1fec006f0759001bc2314006f040d001bc0004006f0061001bc0ccc006f0799001bc01c4006f0887001bc0d3c006f08a9001bc24ac006f0037003ec06841111007182a2801c601360071827e801c607be00718274801c606da0071820f801c6081a00718000801c602ba007180cc801c6034e) (ReplayFast.packedGroup 2 0xe304fd0038c0f7c00e304e90038c151400e3040d0038c026c00e301470038c1b2c00e3008b0038c1d7c00e301830038c1e4400e306bb0038c104c10cd0061824b80186094e006182b9801860af6006182c1801860b1a006181ed8018609fa006181ef801860ff6006182a8801860a9e0061852b801860eea))))
def a15 : List (Nat × Nat) := [(20,0xd9069417c0af), (27,0x6c834a10107802bc13e090), (28,0x34a0fe06702f812205f), (48,0x5d10d906942e00f004001b80a0030), (56,0xd6217e0be05001ea0c004001fc0ea071037017c09a03e01d80dc06002d), (64,0x69419c0be057824009c021), (70,0x3bc1be0c705f028013e08e), (76,0x10107a83a01c80e006f832418c0be050027c11c088)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x36f0051c119401470a4f0051c1f34014704970051c129c0147057b0051c0db40147040b0051c15cc014705a10051c1d74014708bd0051c0684014705510051c107c01470a570051c028c014b034f0052c041c014b0a1d0052c2c3c014b03b70052c2224075900a382828028e034200a3806a8028e025600a382a28028e06de00a382328028e06da00a382058028e092e00a382538028e0af600a382b98028e0b4200a383ae8028e149e00a383e68028e140a00a381968028e0aa200a382068028e14ae00a380008028e0ac200a382bf8028e0b1600a383a88028e0fd200a384398028e119200a381ed8028e0ad200a382c68028e143a00a3814a8028e053200a384058028e14b200a385328028e0b2200a3800a8028e024200a3808f8028e0d2a00a382ed8028e07c600a380028028e0dc600a382cc8028e140e00a381f78028e088e00a3808d8170a014305050050c0004014305450050c0dbc014304650050c293c014307cd0050c125c014304a70050c15ec0143036d0050c102c014305730050c16840143075d0050c22f4014301a10050c0364014300d50050c05e4014305610050c15fc0143058b0050c15440143040d0050c1564014305930050c107c0143054f0050c295c014307510050c16cc0143042d0050c13f4014303db0050c1634014305810050c202c014305870050c2224014307b50050c1ecc014305690050c15bc01430a1d0050c0a54014302990050c13a40143034f0050c0f14014303bf0050c1fa4014300150050c2264014306950050c0524014301430050c00140143075f0050c1c24014305990050c281c0143008b0050c05ac014301370050c111c014307b10050c1b640143040f04294026e0a0a009b819b8026e01aa009b82a28026e06de009b82328026e06da009b82058026e092e009b82538026e0af6009b82b98026e0b42009b83ae8026e149e009b83e68026e140a009b82ab8026e0ac2009b82bf8026e0b16009b82a88026e081a009b82ac8026e14ae009b80008026e0ea2009b82d38026e077a009b82db8026e013600a182748028607be00a1827e8028607b600a180478028607aa00a1804a802860ad200a1850e80286052a00a1814c80286069e00a1852c802860a8e00a182c8802860fd200a1834a8028607c600a1800280286098a00a182cc80286140e00a181f780286088e00a1808d8170a012b0107043d4023e06de008f82328023e149e008f81b68023e0816008f82538023e140a008f82768023e0a9e008f852b8023e092e008f82b08023e0afe008f82c58023e085a008f82638023e0e26008f826f8023e0a7a008f82b48023e069e008f846481fa2002700290009c09dc002702790009c0004002702750009c15140027036f0009c119400270a4f0009c1f34002704970009c129c0027057b0009c0db40027040b0009c15cc002705a10009c1d74002708bd0009c035400270a050009c00dc0027027d0009c15840027057f0009c162c002705510009c1034002705590009c164c0027054f0009c295c002707510009c1e34002700130047c169c011f05b70047c13a4011f03df0047c13f4011f03db0047c2bc4011f05690047c2324011f07d90047c041c011f00630047c14ec0add001383c68004e00520013813b8004e04f2001380008004e04ea001382a28004e06de001382328004e149e001383e68004e092e001382538004e0af6001381b68004e0816001382b98004e0b42001383ae8004e117a001380d08004e01aa001385028004e006e0013813e8004e0ac2001382bf8004e0b16001382a88004e081a001382ac8004e083e001382a78004e14ae001380098023e07b6008f82c68023e15e2008f82c08023e0b0e008f82b48023e1112008f84648023e0a4a008f83da8023e0fb2008f82b68023e0a7600628009c1e34002703330009c125c002704a70009c15ec0027055f0009c00a4002702770009c09e4002700010009c09d4002705450009c1f34002708bd0009c0684002700fd0009c03540027036f0009c11940027036d0009c102c002705730009c168400270a050009c155c00270a570009c12dc0027042d0009c1bcc002704ed0009c1384002705510009c107c0027040d0009c153c002705610009c15fc002704fd0009c2bcc002700850009c1634002705810009c161c002708890009c0d5c002708690009c208c0027056d0009c131c0027053b0009c26d40027053d0009c0f0c0027034f0009c0a8c002707e90009c22ac002700070009c1a540027031f0009c0fac002700130047c154c011f04c50047c1674011f042b0047c0824011f01dd0047c0fa4011f04470047c195c011f070f0047c19ec011f06110047c11d412e90085827e8021606da008582a880216083e00858206802160a9e0085852b802160002008583a8802160b660085824b802160ace0085849580216128a008580838021600c60085829d815b200fb036d003ec154400fb041f003ec103400fb0a57003ec000400fb0751003ec0dbc00fb0583003ec161400fb0563003ec163400fb03db003ec13f400fb03df003ec13a400fb05b7003ec169c00fb0889003ec0d5c00fb0869003ec24ac00fb056d003ec0a6c115100718000801c6118208c2801bc00a4006f0275001bc1514006f0279001bc09dc006f027d001bc0db4006f0551001bc107c006f040d001bc153c006f0a57001bc0004006f0751001bc16cc006f036f001bc1194006f042d001bc102c006f04a7001bc125c006f07fb001bc2484006f08c5001bc1d64006f075b001bc1d84006f075d001bc1684006f0573001bc15ec006f0583001bc158c006f058d001bc0f6c006f04fd001bc0f7c006f04e9001bc2574006f05b7001bc169c006f00370038c28b400e3034f0038c018400e3017d0038c057400e301990038c069c00e309610038c222400e302970038c0a4c00e305650038c163c00e30071003ec1e6400fb0087003ec04f400fb06cb003ec027c00fb075f003ec05ac00fb06d9003ec1aec00fb040f003ec062410cd) (ReplayFast.packedGroup 3 0x36d0002c102c000b057b0002c2814000b0a4f0002c15cc000b05570002c1f34000b05a10002c1d74000b08bd0002c05e4000b00d50002c0364000b00fd0002c0684000b00130002c0cdc000b064d0002c026c000b00a30002c0284000b04c70002c14ec000b09b50002c1c4c000b04df0002c023c000b053d0002c0214000b04fd0002c0d3c000b02a30002c1634000b0a590002c0f7c000b07e90002c1644000b05810002c161c000b00150002c13a4000b08990002c1a54000b035f0002c0524000b031d0002c0f8c000b00050052c0b54014b075f0052c1554014b05990052c0d74014b02050052c022c014b016b0052c0744014b06250052c0d4c0db100a182b680282014700010051c15140147))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1382d08004e0a8a001384d58004e0aee001382d18004e136e001382918004e0ee200708002c295c000b036f0002c1194000b00370002c12dc000b04970002c10b4000b06f30002c13b4000b00290002c09d4000b05450002c09e4000b02770002c09f4000b04e10002c0ce4000b05510002c153c000b00010002c129c000b05610002c15fc000b) (ReplayFast.packedGroup 0 0x1381b78004e08ca001381b68004e0816001384648004e0ae2))))
def a16 : List (Nat × Nat) := [(2,0x31106c834a0af04f824010006e), (9,0x6942800c005d02d812008003a813c02200f), (27,0x3641a507802bc13e090), (56,0x1a50a003001740b604001d4060020), (62,0x188c3641a50bf03f81e20ba05b02bc10006e), (74,0x3771b1434a0c0040018409e03e01800a0040011)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1584d5800560aee001582d1800560ae2001582d080056002a004d825980136013a004d83678013600aa004d8045801360f32004d83af8013600d2004d80c180136023a06c8800ac1514002b0551000ac153c002b0001000ac0db4002b0089000ac1b3c002b0065000ac027c002b0799000ac1d7c002b0053000ac05ac002b0113036c4004e09fa001381ef8004e09d2001382068004e0ef20013834c8004e1192001384378004e14f6001383af8004e022604b28004c00a40013027d0004c1d44001300050004c160c0013058d0004c0f6c001304fd0004c0f7c001304e90004c16dc001305a70004c09dc001302790004c00dc0013007d0004c068c001301a10004c158c001305850004c295c0013036f0004c1194001304b70004c125c0013042d0004c1bcc001304ed0004c09d4001305450004c1384001305510004c10340013054f0004c0db40013040b0004c26ac001305770004c168c00130a510004c131c0013053b0004c26d4001307130004c137c0013053d0004c163c001305670004c24ac0013034f0004c0a8c001305650004c1cd4001308c90004c15c4001305a10004c004c0013055d0004c00540013078b0004c0dd4001303330004c021c0013004d0004c166c001300090042c1954010b008f0042c1554010b03e900424023e09fa008f81ef8023e06de008f82168023e08ca008f82708023e06da008f82a88023e083e008f82068023e14ae008f83a88023e0b66008f82158023e0aa6008f837f8023e068e008f806f8023e01ba008f82d68023e0ad6008f80f88023e03b2065a8026c0ccc009b036f0026c1194009b036d0026c102c009b05710026c1684009b04fd0026c0f7c009b00290026c09d4009b05450026c09e4009b02770026c10b4009b04e10026c1544009b040d0026c295c009b00010026c26ac009b05770026c168c009b04470026c167c009b009d0026c1b2c009b004d0047c0214011f042b0047c0744011f05530047c19dc011f06ff0047c25fc011f00dd02b5402160ea2008582d98021606de0085823280216085a0085824f802160aaa0085810480216094a0085832b8021601de008584e881842002b0497000ac0dbc002b0465000ac0db4002b040b000ac2944002b0551000ac00a4002b0275000ac09dc002b0279000ac09f4002b0037000ac0014002b007d000ac0684002b0583000ac1634002b042d000ac295c002b04b7000ac1c4c002b0567000ac068c002b040d000ac1d44002b03db000ac13f4002b03df000ac13a4002b05b7000ac169c002b092b000ac13b4002b054f000ac14ec002b06f3000ac26d4002b058f000ac137c002b04c7000ac14f4002b02a3000ac1594002b0735000ac004c002b055d000ac0d3c002b0585000ac1384002b041f000ac16cc002b0337000ac276c002b035b000ac037c002b04ad000ac1bfc002b06bd000ac0d2c002b00ed000ac2684002b0553000ac10ac002b0215000ac2654002b070f000ac19ec002b0447000ac0c7c0c89) (ReplayFast.packedGroup 4 0x983b28002607b2000980c7800260dde0009819f80026011200098043800260b3200098503800260f1a0009828380026088e0009815580026114a0009815a800260c460009827f80026066a000984b9800260d0205f28003c1514000f036f0003c1194000f0a4f0003c1f34000f036d0003c102c000f04a70003c2814000f05570003c125c000f057b0003c15cc000f05a10003c1d74000f07230003c0354000f00570003c03ac000f00010003c10b4000f01750003c05c4000f01730003c1cec000f06c50003c1e34000f009d0003c0ccc000f00070004c242c0013059d0004c140c001306a90004c0cc4001300470004c111c001305bd0004c0d1c001305550004c195400130325032d40016006e000580148001604ea000582a28001604f20005813b8001604fa000581b780016085a000582328001609c2000582a880016081a000582a78001614ae000581b6800160816000584d5800160aee000582d1800160ea200058002800260b06000982c2800260ac60009803e800260b1a000980d480026034a000980d0800260356000980d18002607b60009827e8002607be00098274800260b6e000982d3800260012001383b08004e0ada001380388004e12520013800a8004e0ab6001384db8004e0b42001380268004e0026005385068014e0ace005382c78014e052a0a1c8026c0d3c009b01070026c28740acd001582a2800560aa2001582a7800560002001581b6800560816001581b78005608ca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x983898002609be0009827480026069e000981518002607be0009827e8002607b6000982b4800260b1a0009852c800260b22000982c1800260b02000982c3800260af60009850280026149e000982b9800260aae00098464800260f9a000982d0800260eba000983918002600da0009806a8002601f20009839a800260f6a00098003800260b52) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x58206800160ab2000582c9800160b4a000582cb800160b6a000582a78001600020005820580016000a000981b58002614820009857680026145a0009826380026136a) (ReplayFast.packedGroup 0 0x16083e00058253800160ac2000582bf800160b16))))))
def a17 : List (Nat × Nat) := [(2,0x6c834a0fe07883b81c80c005d02d81680b0057828813e09004702100ea07203801b8082025), (3,0x188834a0c8060024011c08103c81d40a004d02480ec06e00e), (10,0x1d04afe1b20d285f02f014006002000fe06101d80dc062020), (38,0x69d078839014a09f04701840a2011)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1420 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1420 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1420 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1420 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1420 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1420 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1420 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1420 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1420 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1420 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1420 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1420 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1420 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1420 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1420 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1420 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1420 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1420 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1420 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1420 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1420 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1420 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1420 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1420 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1420 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1420 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1420 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1420 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1420 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1420 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1420 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1420 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1420 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1420 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1420 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1420 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1420 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1420 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1420 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1420 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1420 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1420 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1420 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1420 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1420 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1420 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1420 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1420 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1420 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1420 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1420 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1420 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1420 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1420 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1420 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1420 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1420 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1420 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1420 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1420 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1420 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1420 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1420 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1420 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1420 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1420 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1420 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 6, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1420 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<4294) : outRef i%2≠0 → outRef i/2<1420 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<4294 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<4294 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<4294 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<4294 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<4294 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<4294 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<4294 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<4294 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<4294 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<4294 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<4294 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<4294 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<4294 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<4294 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<4294 → wantedMask (newAt (896+i.val))=get4 s18 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<4294 → wantedMask (newAt (960+i.val))=get4 s18 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<4294 → wantedMask (newAt (1024+i.val))=get4 s18 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<4294 → wantedMask (newAt (1088+i.val))=get4 s18 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<4294 → wantedMask (newAt (1152+i.val))=get4 s18 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<4294 → wantedMask (newAt (1216+i.val))=get4 s18 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<4294 → wantedMask (newAt (1280+i.val))=get4 s18 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<4294 → wantedMask (newAt (1344+i.val))=get4 s18 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 12, newAt (1408+i.val)<4294 → wantedMask (newAt (1408+i.val))=get4 s18 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1420) : newAt i<4294 → wantedMask (newAt i)=get4 s18 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
