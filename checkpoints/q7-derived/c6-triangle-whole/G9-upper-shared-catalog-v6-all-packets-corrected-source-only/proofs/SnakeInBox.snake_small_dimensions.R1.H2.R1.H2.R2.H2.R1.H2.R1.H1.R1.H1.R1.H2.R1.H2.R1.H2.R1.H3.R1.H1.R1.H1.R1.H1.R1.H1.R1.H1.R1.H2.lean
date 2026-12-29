import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0xcc456d1adc668141866519842ba15a82b90af82b70af0f373ca0f0408d45013c0c4d204ec4d1133810016700fd166059703e859602cc4cc13284c2130450313ec50413f806b13f406a13f04d513344c80ac032f0dec32c0de035703c805e04c020b01540ed04c812e036c0a90298042 else 0x1ffc38a1ff88a41ff433c1f4088d1f302d10b407ca0b502d31fe87c60b582d51f207c71fe07f71f10f7b3d20f0a1fec1081f741041f647d83c207cb3dc4f5201d00731e8479801c07971e58f4511804611194621188c6b2187c6250fa86b61bcc382176c37d1bc038119a859d15bc335) else (if page < 3 then 0x1bec8ab2454f8c3e24f4b1afc6c11b0c8931b006c21b108952400f7223b8f883e08f7d3ddcf6d3d90f5d3d28f3f3cc0f0c20dc6471914644195890518a863220b462b18d082f18b083020b05e217a88031784802200491015cc0011f5057215ec7d223e8f813df0f763d24f0b11f4386 else (if page < 4 then 0x33c8cf033bccee3508d4134acced2a98ceb2a94ce62a90ce53390a5d3420a591398c3d2fbcc3b2b60c3c2b58ad530e0ad430d8ad32fd0a522944be82a6ca902c34b0b2c24b082afcabe2a70a9a2a5ca9628cca3228c4f913e40f8e3e2cf853e00f4d3e34f8a3e106f61be06fa1bdc6f9 else 0x2f54e7d39f0b883a28e8039f8ae92ba0ae739ccae62b94e702b90e6e39b4e652990a633938e4d38fce223214c813238d833208c8a3244d853210dd73600dfc3608e0f3188c5d3584df8358cd4a36c4d4934d4c1b3748d322fd8dac3450da936a0daa2ee0bc134a4bbb3438cf633d0b16))) else (if page < 8 then (if page < 6 then 0x3b90ea8376cddd377cea93b80ef72510940250c942254895b3a64d8a3634d6a35bcd6935b8d6d3a18ee734e0d3734f0e6b34ecd3a3b6cebe31a8c653a10c693190e8331a0eb63a08eae30a0c2439a0c263a88e662f68bd42f4ce642f5cbd639fcbd13980e5f2f64bd83a2cbd23988e61 else (if page < 7 then 0x23bc8de22f48b322b08a1225885520d08051f947d61ea47361c3c6fc1b746c5196863b17b85a4160450f12084190e3036d0d0c3040b6825005180ba38bce3238c0e333b34e3138d0e363b38e373bd0e233b1cec63844ebf3b08eee3bb4ef83800e023810eba3804eb93aeceeb37b4eb2 else 0x203880d20247ec1fa07e61ed86e41a8060c180c5fe17f05b716bc548150854014f053a14c85311490611127c3c40f0c3c10f003be0eec3b70ed03b30eb83ad0e9839f0e6c3ca0e6027a09e427309c026f099425b0f204d8367c65e33884bf26c49a5266499725f892e24789162430901)) else (if page < 9 then 0x14347a723f88f913848e91f8436b229c7e0228c7a50c088911e9088f1e8c88c21fc78e21ec87922a889421e8878128049a0df037a04d83300cb80ac0bac3800ccc32a04040ee03b00e903840dd036006f0150051012803f03e40693eacfaa3e9496b23208c52208881220087e21f080f else (if page < 10 then 0x3b74ed53b48c4c3124e76312ceb839d4c4a3adce743ad4c033000c023a94c013a8cea13a90cd93358c632c4cc3a30e4b0e2a8cc183058bec2a74c5f3074c102b84ad92b5cacd2b10ac12af4a552928a4728e4a3728d0a302858a1428ec66f16805a316887e3244c5a1244490f142c50e else 0x27c89fe27a8dbb25bc21316b40262d7c84f0ea0cce32f09391904cc03308cd234a0d4d3350d6c330477f048c0670c6c88732ac6b438645c4334c68c01d4b31288c9b92ad4dc92d404512ad8dd6371c92538e09d83544e783ba8d5039dcee83470d1b3968d1a3b70eda33f0cff33f8cfd)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x27c4db924d09330acc5e52bfc22724c8936330c576301446a22e0d1f184888624f4a7336d8cbd1fcc125154831c015cde33e9c3c524d493a386823e0f2c9d9095455d33409dd1850dc82bc49d7280096208acfac30f8c0a07101f537e8c962768e8d3254c9427ccca525c0e9f3a38ec5 else (if page < 13 then 0xe5839712604970dd83770ca0329222c8702288fa81ec07c31fd4fa31fd8fa41aac6ee3e886ed3e845ef18546793e805f019e054d3e7854f1700f9d3e64f9a3bc494723348ce21b0816205c7c21ab067a0a30e2b1d788773e5c030032c9743bd4d1e3680e3d390c6822e54d241d749fa else 0x303cc5530cce7a2ae8abb2ae0c732860b6439b0d753148c54314cdf337c4df23accd7b3538b0f0c1848d12380090c543100078348162058d162858613c04f413c84ee0d3c34d0d4c3510d4834c0d2834b0d383500b902e80b9811104500840220037259096523848df23e09ad2394395)) else (if page < 15 then 0x2d60b51026ce5c0268d223978d212a14b022c00a6812f0cba1644b9635ccd5904a8d04355cb543404e213874be229f048529c8ca832b8de132b0af330ace1f3af074a31bcc6d13dc4f613e4c2c1d5475b1d5cd2338a8ec83020c0739ecd5a170cc88368cd7c1e307883734a252f98c0d else (if page < 16 then 0x1c882011e041c30d1836e1e00094025471b1c7872111588351154121047810d26ec2de19d8e202cd0d582ce4b2b29fca3d1d4cbe42d78b613928abc38e4a8734f8b323b10e1e30b4e89313cbdf2f80c3029b8a6a31c8c7035c0b942e5c7541d58c322bf8e3a00bcae30320af9299ca2e else 0x5889cb271028827448ae079cd5426808080cd85072728a860b0053d27489c527949f927309c2287ca070c98e0726f45e7160c09703bc9e6290410313889c62808a081d34a032684a3e1d3c60f07f009001e470022606cd1b2c67418f470122d41c107904e9070811b1fc01c507fc793))) else (if page < 20 then (if page < 18 then 0x18dc8c307c41f21af88f206d0823158447115881d807485ec23d85d326186262084807173469911d0efb11c063825c481f25d847211906351c5046f18b81e9101896e27f0bb217901bd11cc475267c88826889931b5461733cc7412674744078c16509fc1be020027e15247ab07509c1 else (if page < 19 then 0x1d401d7106021908848382eb022214fc63f2518d7d374cd8f2f3475a3324ba735f8d532ea4bc82f00bbc056846b321cbaf0a64bca323cb4d3290c863640b422d38a7020a83ac2a20ed007681d90ac8560146c2b61bf81c91d44bb02f3884e14741a11d3085021344813320db425448e3 else 0xe9cba621cc86a147c98037f858e06dc68d22381b1087c8891480b2f2f14d8414848cc16f45a614b474936bc65909b01f621509822d18b4f2cb484b264056624a8d912f18ca23ad03bd0e703aa2c303990b303a920905651944c8307445a72eb45d92f40e2d2420c313268c9c1d48c97)) else (if page < 21 then 0xe8c72824b47293578d0517b4ed12c10bcf22f01df1860af221d883e1bc47ac1eb4921310825321d023a159c7b50e50baa2d1cbae05ec29a2db0527160823d103443014682090b045cf1cdc6b0174851e17745283200b3d0a9c3bc23903b2090457d1cc8b4c2a5039d0e803a117a06ff else (if page < 22 then 0x246c7331e6c71309383af154c1f9237487521c47cf072066b1170b55091cb2c32b4b2e081079c3274bc336b83ee1878ed922fc73f2ca42401a5069109441a5361c92c324cbbf0948b490e68ca131ec24d36dcc9b20ccd5d3620b2a1718a891138ba506e05641c9017c2f1021620283ba else 0xfb015d4c7d081472c07801de15e0577100c56315a024a08fce1624801ca234471212008dc26c88d01498720)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x3eb09e13eb0fac3eb0fac0f28b941780fac0b38fac3eb01e239d42063a8092a24a4db43eb03b30600b3d0814ea300005d01700904380855d0548e012d283a227585ba26c45703a8857116ec1f1239854d117875d1d70dc70f84cc524ac08c0f209b20c6857518989fa0f1861e0efc3ba else 0x3eb0cc039b0fac3eb0fac3eb0c9e3eb0fac3eb0aba2bacfac39d0e6b3eb0fac313cfac3eb0fac3eb0fac3eb0fac3140fac3eb0fac3eb0fac0a70fac2124e0026ecfac3eb0fac3eb0fac3eb0ea437c8def121cfac3eb0fac3eb0df0154070e2460fac3eb0fac2098df120a88db3ab0fac) else (if page < 3 then 0x3eb0fac3eb0fac3eb08d91cc0fac3eb0fac3eb074f3eb0fac3eb0fac1ce8fac3eb0fac3eb02aa30c4e793eb0fac27b8fac3eb0fac3eb0abc32fc92f2128fac3480a733eb081f2cbc16c0c80fac3eb0abd3eb0fac1a04ae91210e6f3eb0fac2b9cfac3eb0fac3eb0fac3eb0fac3eb0fac else (if page < 4 then 0x3184fac3eb0e9e3eb0fac3eb0fac3eb0fac3eb05773eb0fac3eb05783eb0fac002c58526fce802b68c3a2b60e8130d821e30d0eb83198c472778e733a74e9f3eb0fac3eb0c302ae0a041754fac3eb0fac00c8fac2adcfac3eb0fac3eb0fac3eb0fac3eb0fac1c28fac3148fac37e8fac else 0x3eb0fac3eb0fac3eb0fac3eb03550d4034e2910c3c2288d532668fac33ccfac3eb0df93eb0fac3eb0fac386499e168c99d3eb0d4d3530fac2368fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0ca2048cd8c3eb0fac3eb0fac38609f43118fac3120c493eb08a03eb0b103eb0fac39c8c65))) else (if page < 8 then (if page < 6 then 0x3eb0fac3eb0fac3eb0fac3eb0d5c3eb0fac3eb0fac3eb0fac3eb0ead3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0c2f2c34fac3eb03530d443570d483560d5034f3eb08962198fac3eb034c3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac else (if page < 7 then 0x3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb09693eb07333eb0fac3eb0fac3eb0fac3eb0fac25acfac3eb0fac3eb0fac3eb0fac3eb0fac3e2cf8c3e34fac3eb0fac1a084b33eb04a312d0cd91d40fac3eb0fac else 0x3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac)) else (if page < 9 then 0x3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac else (if page < 10 then 0x3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac else 0x3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac else (if page < 13 then 0x3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac else 0x3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac)) else (if page < 15 then 0x3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac else (if page < 16 then 0x3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac else 0x3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac))) else (if page < 20 then (if page < 18 then 0x3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac else (if page < 19 then 0x3eb0fac1018fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac else 0x3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac)) else (if page < 21 then 0x3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac else (if page < 22 then 0x3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac else 0xfac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac3eb0fac)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then (0x3901b80a403304072037014ff03b80fc06fdc07e037019fe037019809ff01c80dc0676603701a80cf880c4052011e204101880a6080c4052011820310168047101780a4023880bc05a0119784b65e129978446f015809c01ff80bc056027968447680c405a025c405a025006fa0310168097101680ac04bac07602b005eb01d80bc057d80bc05600bd603b01680af580bc05a02bbc05a02b005f602f01680af480a404a009d20390148097480c4052025d202901380979014809c04bf80dc05e027c405e029013e701b80bc04f9c06e029013ee029013801f380bc052027bc052027003ee02f014809e940ca02d012d28194052025a501680a404b84082021008e102080840338408202100ec1010807c0330404201f00edb01d8074037d807403600bdc032017003d1010804401b0807c02200f9e02f007801e780bc01e00b9a02d00880366807402200d9a011006802e480a402200992019008802648044012007,0xb0e0ae10ab30a850a570a2a09fd09ce09a009720944091608e908bc08a60890087a084d0820080a07dc07af07820755072706f906cc069e06700643061605e805ba058c055e0531050404d704a9047b044e042003f303c6039703680339030b02dd02af02810253022501f801cb019d01700142011400e600b8008a005c002e0000) else (0x1f40c205d026fd02e816c03bf40ba05b026fd03081740b7840ba05b026e102c8124033e40c2059024f903081640af840b2057024f10288124023840a2049008f10308144093c40a204d008e10288134023c40c2051026f10288134093c40a204f008e1028813c023c40a204f024e1028813c093c40a204f026e1028813c09b4409e04d024d3c29b4f097d3c223c40da051026eb027812c017ac0b604f025cf026812c017ac09e04d025db027813409749088f10348144093470a2d1c2679c09e047003d7027811c00f9c0ae04f023e702b812408f3c092047003e7027812408f5c09e049023d0425f0407a039010c101f80e40430407e03d010ff01f80dc05ffc07e03b017ff01f80ec06ff80ec06e02ffe04101f80be080fc05e01ffe04101f80dff810407e03bfa03d01d8077e80f407602df407602d00efd02080f40770407a03b00efb01e80ec067e80ec06602bf204101c80a7c80e406e019,0xad50aa70a790a4b0a1d09ef09c1099309650937090908db08ad087f0851082307f507c70799076b073d070f06e106b3069d068706710643061505e705b9058b055d05470519050304ed04bf049104630435040703d903ab039503670339030b02dd02af02810254022601f801ca019c016e0140011300e500b70089005c002e0000)) else (if page < 3 then (0x7f03e81ec077fc0fa07b02dff03e81ec0d7790b8de42c379097f7033815c06ffc0ee05701bff03b819c06ffc0ee06702bf903b815c06fe40ee06701bff03c81dc06ffc0f207702bff03c81dc0cf750a2fa81e40ea065b88586e214fb88536e2149b88506e213bb884dee212fb884b6e2129b88446e00f004001c40dc06c0340142e00f004001c40dc06c03400c2e00f004001c40dc06c02800c2e00f004001c40dc06802800c3c40e206f018f881c40de069de06702780bff81bc0ce02ffe06f033813f781ac09e02ffe06f03580bff81bc0d604fe206f02780bff81c40de04fe206f033813f881b409a02dfa07103680b7e81c40da04dda06b02680b7e81b40d604de206d0358137e81c40da06be206902480a7c81c40d2029f207103481274819c092029e206903380a7881a40ce049f2071034819ec214fb08536c2149b084bec2111c205f02c80870817409a01d,0xa7b0a4d0a1f09f109db09c509af09810953092508f708c9089b086d083f081107fb07cc07b607a0078a0774075e07480732071c070606f006da0676061205ae054a051b04ec04be049004620434040603d803aa037c034e032002f202c402960268023a020c01de01b001820154012600f800ca00b4009e00880072005c002e0000) else (if page < 4 then (0x17a0b10568297b415a0ab052de82b41560a5b105682ac14bd60af05682aeec15e0ad055e082e41620a9e905c82a414b720a90528227a41620a9052d882a414a089e9054829c14b520a70528226e41520a7052d882a414e0a5e7057829c10fce0af054829ebc1520a7043f282b414a025df05f827c1377e09f04d825efc17609f04ded82ec13608bdb05d827c137b609f04d822eec13e09b045ed82ec13a09bbb04e826c117b609f04e826e7c13a09b045df82dc13e097d704f825c10f6e09f04b821f5c13e09904be882c4122089d10488234113a20cd04882373415a091046e6827412208dad04e824411b5a091046822e7412208d045e88324122089c90548244113920990488226a4132091044e48244112087a9048822410f32091044821efe17dbf85e6fe171bf8586fe14fbf8536fe12fbe85c6fa161be853fd81ac0b603bfe07b02d80eff81ec0d603bfa07b02d80efe81ec0d603b,0xac10a920a630a340a0509d609a709780949091a08eb08bc088d085e082f080007d107a207730744071506e606b706880659062a05fb05cc059d056e053f051004e104b204830454042503f603c703980369033a030b02dc02ad027e024f022001f101c201ac01960180016a0154013e0128011200fc00e600b8008a005c002e0000) else (0x34419e0cd048f8834419e0cde1068833c19b9e0cb063823fbc1be0d1067f883b41a20cde106e834419bd60db065822fac19e0cb045ed833c19608beb06d833c197d60cd065822f6c19a0cb045f5836c19a0cbcf066832c117d60cf066832f6c19e0cd065f883a41a20c9e7067831c10fae0cf063821f9c19e0c9063eb833c1920c7e5066832418b0107f830417ffe0bf057827efc16e0af04fff82fc17609fff05f82ec15f7e0bb057827efc1760b704fff830417e09fff06082fc15f820bf057827ffc1820bf05be082fc16e0afff06082fc177820bf05d82be020fd06082f7f41820bd04ee082f415a09dc105e82d415bfa0c105e82ef0417a0bb056df82ec1660abfb05e82ec1677a0bb05982afe41820b9054e082e4152099f906082e416f820b905b82a6dc1660a704bfb82fc16e0b3bf05b82cc14fee0b905b82cefc1720b7059df82ec16e0b3c105882a4123820b10578247041620af054d882bc15a091ef05782ac14fda0bd0568297b41620ad052d882b414a08d,0xbc20b930b640b350b060ad70aa80a790a4a0a1b09ec09bd098e095f0930090108d208a308740845081607e707b807890759072a06fb06cc069d066e063f061005e105b205830554052504f604c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000)))) else (if page < 8 then (if page < 6 then (0x7c83dc1ea0e9ff07b839c1aff20f706b82dfe41ee0e705bff83e41ee0b7ff07c83dc1affe0f907b839e020fd07c83d6000f107703b01d00b00387883b81d80e806802c00e10007883b81d80d005801c2000f107703a01a00b00387883441620718083c41a2071f107683a41a3fe0ef06782bfc41de0eb057f883b419a0adfd07883b415bda0eb06682b7f41da0eb056f883b41d60adf107683ac19bfa0f107683afe41d20c9054f883a41920a9f907883a4153f20f10748327e41d20e7054f883a41ce0a9f907883a41cf0107e83841bbfa0e106e8277841ba0cd04efe83841ba0cdfd06e836c13bba0db0668277f41ba0db066f083741b609dfd07083741b7c20dd06d8336020f90708367e41c20d904cf08364192099f90708364193c20d906b8267e41c20d906bf083641ae0c9f10708344123e20d10648247841a20c9048f883841a20c9f10688334123c20d10668247c41c20d1066e88334192091f10688334193c20d10668327c41a20cf048f0834419e091f1070834419fa20cf0648247c41a20cf064f0834419e0c9,0xc630c340c050bd60ba70b780b490b1a0aea0a930a3d09e6098f09600930090108d208a308740845081607e707b80789075a072b06fc06cd069e066f0640061105e105b205830554052504f604c704980469043a040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 7 then (0xe5032f081877c0bfba05ddb02dec81675c0afa2051cf027e681372c09792049c7023df80fef407b7603bb901cdb80dec40635e02fad016d580aea40534e027a1010cf807e7403b3601b9900ccb805e440231e00f8d006c48026020f90708306020f90788306020fd0708306020fd0788306020fd07c8386020ff0708306020ff0788306020ff07c8306020ff07c8386020ff07e8306020ff07e83c7fc1ee0df05fff83ec1ee0df8083fc1de0dffd07a837417bfa0f50768376020fd07a8376020fd07a83b7f41f60f5076c041fa0fb07afd83ac1b60bbff07d836c177fe0fb07582effc1f60eb06dfe83ec1b60bbfd07d83ac1b7fe0fd07d836ffc1fa0fb075fc83d41d20b98083e41ea0d9,0x85c08470832081d080807f307de07c907b4079f078a07750760074b07360721070c06f706e206cd06b806a3068e06790664064f063a0625061005fb05e605d105bc05a7059205620532050204d204a204720442041203e203b203820353032402f402c5029602660236020701d701a80179014a011b00ec00bd008e005f00300000) else (0xfc06701f009df00ce03c013b8019c0600277e03300f804ce006601800999c0cc0270133801900600247002e80c003ae005b018006dfc0ae03f00bb8015c06001757015405d9c0ae02700bbe01580780166402b009002cfe05401f8051c00a803000a2a00aa028ce0540138051900a802400a2e815003a0145b02a006c028ae05400b80515c0a30175700b8047fc09e03f007bf013c07c00f7c02780f001e9e039807b8013c06000f4f015403d9c09e027007b3013c04c00f64027809001eba04f00e803d6c09e01b007ab813c02e00f56027805801ea804f00a003d4609e00f4f008c03df809003e0043e0120078008480154021980900260043201200480085402400500109e04800780213c08500f7a82cc14a0750198097660b2d980cb4a0a4d28093fc0fffa07dfb03dfc81e7dc0efde06fed036f581afa40d3ce067,0x9f009c1099209630934090508d608a708780849081a07eb07c9079a076b073c070d06de06bc068d065e062f060005d105af058d055e052f050004de04af048d045e042f040003d103a203730344031502f302d102a202730251022201f301c401950173012a011400fe00e800d200bd00a80093007e00690054003f002a00150000))) else (if page < 9 then (0xde067013ef033811fb81bc0cfbc0d2067ea065012eb032fb02d812ef816c037ec0be05bbe05b025df02e816fb815c08f7c0ae017ee05f02bdf02b811fb81640af640ae047be05902bf502ad5022dd02ad902af302df302bdb02ad702ae6023940477404201df404201d8403a00db202100cf202100cc2019004c201900bea01dd4033d00ccb015802e5803c0175803c017b007802e58034017b006802fc01a00b8e027003ce00f003dc01e0078e009003f802400f1802e3003f16381f02377eb034eff01f80e7fc0e003f0183e01c00780307f01f80abf807c02afc01e00abcc0abc006002aff03380fc04e,0x75c073b071a06f906d806b706a3068206610640061f05fe05dd05bc059b057a055905380517050304ef04db04c704b3049f048b0477046404510430041003f003cf03af038f036f035c03490337031602f502d502b60295027602580237021701f801d701b901a60193017b0163014b012900fa00cb00a9008700650051002f0000) else (if page < 10 then (0xeb073f583979c1cbf60db04ded832c137f60db065ef836c137f60df06def836c197ba0db04dfd83741b7ba0db065ef83741b7ee0d704beb831c12fbe0d704bfb837c1afb20d704bfb83641afbe0d906bed835ecc1474a0a3dd05e8276f413a08ddd04e826ef413a09b9d04d823764132089d90508266e4142099d904c825e6412e089b504eda826674133960ab045e5826c1175609b045d5823c1175608d045cd82341171e08d045e3825c10f8e08f043d3823c10f8e089043d3822410f2e089043c7822410f8a085a5042c5821f980cf5812c057ec0d602bde06b015ef035812fd81bc0d7b40d602bf606d035ef03681af3811c04fdc0ce027,0x7cc07b707a2078d076b07490727070506e306c1069f067d065b0639061705f505d305b1058f056d054b05360521050c04ea04c804a6048404620440041e03fc03da03b803a3038e037903570335031302f102cf02ad028b026902470225020301e101bf019d01880173015e014a0129010800e700c600a500840063004200210000) else (0x16809c04c0213841820b40508213041680a10488213f01f00f507202d3e01ea0e405a01d2aa00bc02200fe106d82b013208102080b2aa002800dc20d0067832818c08ee006703300e2051a904f01bc09e02f00f7883a81d20c90517883b41cc0ad0514001fa0f107703901a00b005482880e17007802000fe071035814009a030ef072033c15e0a2ff077839015e0a2ff077839019e0a2d282b4153b40cc06582affc1e20ef072028b4a0e5056f883bc1c80af051694182041a601ec0d805b028013c09a00ca701b80bc050027812403e007b5057f00e0062bf8156000fb070836c1a00a0d980ec06f0007f83c41d60de06d82fbf81f80f807803a81cc02cea0730390145a501ad380dc05e028013c094007be050027c1340960476b02d813009704351022810c084da04f027013608ab5057f05adf02c015e0aa053023ac0080030816c0b00500106d02e813809b0456cc1760b7d282d7a11c5c1d40e603f81c40dfd00d8068032418c0c4af051024411e084ef07582afbc1d60cbfb07783afb41d60abed075832fec1da0ebf7073829fbc1ce0a7ef073831fa41ce0a7f7074839fbc1d20e7e50628297d41ca0a5ed0728297a41ca0a5,0xdb50d860d4a0d0e0cd20c960c640c0e0be90ba00b640b1b0adf0aa30a2509b40978093c090008dd08ae0872084f081307f0078c072806f606de06940671061a05c40595057f052804df04a304740438041303ca03730337031402fe02a5025c022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000))))) else (if page < 17 then (if page < 14 then (if page < 12 then (0x70837419a0b404f825c1090107f83d41c80e105a4001e20ee072034019a0b005102100e10007883b81a00c90580288108070b4c0610108046e00f004001c40dc06802800b7b01b80cd065031011955005e01f007ff83d41e20e406802d01600ad05102100e1fe0fd07883901a00b005102100e10007f83b81c80de05f02dc1457007802000e206e0360140053a504e0262781200610208087380fe06102fdd10d282b0151a505702b015002ed282b0150055ff07883b01d00c105781c3e41c20b8050026412c0888083d41c80e106082d34a0e406082c415e0a2d2839419804cd006602c01580a004e024411008400669405a029b4c01c00c5200d0058028012401e0078003e41ec0e806c02e3771ac67810201e8003f41e20ee07203401600a204201c2000f107703a01cc0c105682880e10007f83d81dc0db05f55402780bc01fa5072827803d9e0a2048823c109800a803401080780380180085c010007103701b009a04901800a7c41da0e6066828b3c15e0a20478212bf82b805d88c3660b5d006082bc1440a004882328813e09104782134a0f107483241580a20426941e2071aa804f00f803fa01c0e000e106d834014009bd903e01800b905a02b41312e035813c06002f016809801d4e03881840bc04f02300bc01db307f83e01dc0e606f036c17c0bbff06f827ebc14409f0478213841be0cfe106f827f7c19e09f8003841bc0db06803041680980424001c20de0668324141f80f507202d00e9b40d6ff06f833ffc1c20df,0x114f10f910af10310fc00f8e0f2a0ee10eaf0e250db50d510ced0cca0c8e0c5f0c2d0bf00bc00b6a0b140aca0a800a5009d309b0098b093408ea08d208b0083207c107770745071506d90677060605ca058e0569054404ee04b2045b0438040603ee03a4034d02e90285021401f201b601940172015000df00950059004400220000) else (if page < 13 then (0x5a9051027804401eba00a204f008803d748b520a20115d02d382880456a0afe09c00e5a604e0072d415fc130018b4c09800c6ee36283580adac41b405a02a6ee36283680b5bb0d8b9cc1980c802601234e19cc190048cbe0cc02669c32fe9c3398330099a68ce7978c420b601b62305d00eb2f188f2f188417403ace4621bf20b405700d005d888bf20ae0175fb05a00d31117ef1102d015c0340176222fc82d00697e8ba20a80145fa2e9df805400a2fd174415802cbf05d1b5056bb4c57fd203c348070e046ed07001837783800c1ac41ac05602a6b034d833809da7419c04ecbe0c802462305b00db1002d00695f8120010d90690181b20d20103621a6c0a95f8aab55010c0840035540450210015b20d281d3641a507a57f0d282b0151740b605a02cf901900c5e40660316cc076035f006002c415c090f007483901c20d906b82a3000810007a83901c20de06802d0140084,0xaa30a640a2509f309c1098f096a0938091308e108af087d0865082607f407cf07b70785076d073b071606fe06cc06b406750643061e060605c705950563054b052604f404dc04c404ac04960480044e042903f703c503a0037b03560331030c02e902c602a1028902570225020201df01ad017e015c013a011800dc008600710000) else (0x1f00e006c8358131f80e006e8368139b40ba04f0270137f80e006e8368199d40da066032c115d40da067032c115b40ce066032c115fc0e006f833813d900a804c022410d9c0ae04f024011fd40da0670330197fc0f0077833815dc00dd06d0330139f80e006e8330139f80dd06d0330139fc0fc07d8368175f80fb0750368175fc0fb0750368175fc0fc07d83a81b5820bf05a02cc15fb40ce06582af6813c09b046f203501980c805401a0088038018a381c80d4066032008a9607203501980c8022a8034011007003000a0035d40a803400e00627a05401a00700314b011002800dd40da03d01b80d806b02f01700b604a015006a9e0ea03d01b80d806b02500aafe0ea03d01b80d806b02500aae20ea03d01b80d806b02500aa5e0ea03d01b80d806b02500aa9e0e603b01b80d0067023009afe0e603b01b80d0067023009ae20e603b01b80d0067023009a5e0e603b01b80d0067023009a9e0da03d01780b805b025006a760da03d01780b805b025006afe0da03d01780b805b025006ae20da03d01780b805b025006afa0da03d01780b805b025006a5e0da03d01780b805b025006a220da03d01780b805b025006a3e0da03d01780b805b025006a9a0da03d01780b805b025006ac20da03d01780b805b025006a9e0d603b01780b0057023005afe0d603b01780b0057023005ae20d603b01780b0057023005a2209c02e00f004001d00d0032c209c02e00f004001d00d00322209802c00e004001900b0022c209802c00e004001900b00225e086023009802c00e004001fb51d040e5d0c0e5d08e060ea07201a80c9d08e060e607201980c9d00e2e0e603376b07f01fb8b1bb41c8064ba45a7051027804401e,0x1379133d130112c51289124d121111d51199115d112110e510a9106d10310ff50fb90f7d0f410f050ec90e9a0e6b0dfc0db20d680d130cd60c990c690bd20b6e0b0a0aa60a4209de097a091608b2084e07ea0786072206be065a05f60592052e04ca04660402039e033a02d60272020e01aa0185016d012100d500a3007e004c0000))) else (if page < 15 then (0x3b817c0b005782a811ddc0b005782a814c08ec805402601200890047803801a20ce0660323201500900448218011f00e907303901900a8f807803a41cc0e40647803a41cc0e406402a3a01b00d00648310111d80dc068033419408cec06e034019a0c404668028012208e0460222d01580a80528288049c80b405602a014a0a2ea05d02b015608a01570034419c0cc0640243c01de0ea073033815df80f007683901980accc056027012008d0067b03b81d00e7063029bf01da0ea0720330159dc0be05802bc14c08eee05f02c015e0aa0534001fe0fa07b03b817d0007f83d81dc0de05f7b02f81700b7053025ba01700b005482981113205900d80680330116c02e014009904b0223841bc0dc06c03401410007083781b80d80507c83d81e80e806c02e2000e106f03701a00a0dc05e028013a09a0467d02f01760b2055026a000ff07d03d81bc0be8003f41f40f40760372000be05c02c013a040fe06002fc16c0ae04f6002fc1740b6057027b9816c0a8053821804d6c0ae054029c10c026e605b02b81500a70137d02f81760b2055026a000bc05c02c01400408002f81780b80580102000be05e02c0140040f807803a41c80c80544041fc0fc07c03c01810107f03f01f00f00707c02e416c0b40540263001720b605a02a0131f80f007683a81c80ccfc07803b41d40e40564041ca0e106080b30417e0b4059827ffc1820bf05a02cffc17e0b405982be880c4032013008b440620190090045f807b83981ac0b6d605b027812e086d605b0278130097f806c8358190098,0x11ce1185113c10f310aa106110180fcf0f860f3d0ef40eab0e620e190dd00d870d3e0cf50cac0c630c1a0bd10b880b3f0af50aab0a620a1909cf0986093d08f308aa0860081707ce0784073a06f006a7065e061505cc0583053a04f004a6045c041303c9037f033602ed02a4025b021e01e201a6016a012d00f000b40078003c0000) else (if page < 16 then (0x5f810007f03d01d80dc03ea701b80bc050027812801d4c03601700a004d02501125c06e01f00bc0540260074e80f403e01d80c805401a9e01f007a03a01a00b00394803401600a004902301129006802c01400920440045200d0058028012408c008bf02000fe076037017807d7e04001fc0f406e02f00fafc08003f81e80ec05e01f58010006102f01700a0020b002000c205e02e01600a16004001840bc05802800829806c02e014009a04a0065300d8050026812808800c8801400600200088038019dc0be05802bc14c0860424d80ec03e01c00dc04c016ba03d00f80750390190069fe0f607883b81c20bed905f028013e0960477803bc1da0e406602b37816e0a004f826811de20c9054828012208eef07382e01600a90446802c0140091046021e000bc05b82c0140040f606f03601ae0c604b6f034019e0ca063023bb81bc0cf065031811ddc0de068033c1940c6ca055026811c08c045f403601a00c90630313a01b00d00648318111f40ee07603ac1940aade050027c1340960474001fe0fa07b03b81bd0007f83e81dc0de05f7d02f81780bb055026bf81e00ef075039819df80bd05d02d015809cbe05c02dc1640a604b7b02e016e0b2053025be817c0bc05d82c8135a00b0050024411c088d0058028012208c0447f030017e0ba05b027bf81800bf05d02b813dfc0c005f82e816c0aef005882b81580a804878034419c0cc0640242f81780b805802800810005f02e01600a00207d03781b80db065026bb01a00cd0650310119d80dc06803341940c4a301980ac04e023801bb81bc0d006783181174a035016809804b0057602f01600ad0550232c014009104702301118c0a604b0238110087,0x136b131412bd1266120f11b81161110a10b3105c10050fae0f570f000ea90e520dfb0da40d4d0cf70ca00c490c000bb70b6e0b250adc0a930a4a0a0009b7096e092508dc0893084a080107b8076f072506db06920649060005b7056e052504dc0493044a040103b8036f032602dd0293024a020101b8016e012500db009200490000) else (0x5a62aa04400a0049018008002200ed2838416e0b4057828813e08e0427203401680b0052828012208e0426803241680b0051028012208e0086941e20e405f02d015e0a20470213f01d80dd06d03301600ad0550172aa04b80dc06701f00c005e02d0077e03e81bc0db06502f41740b40567f83f41e20eb06d832c1760b303e4001dc0e1068033c14008e030013af008003c81d80d006101b8066f008003c81a00b0037019809fb81a00cf051028013e08e0427883a81ca0d0066832418c088a603300e205c026812805a011ec06202d0150071028813c051dc0de068033c1920a20470213b81bc0cf064828812208e0426f02f816e0b4051027c1220848003841bc0d006482d0140084ff07082dc1680a204f8238109fe0b705a028813e0910470213781ac0a004f826813008e0437f83b81d00e705b82c015e084f906b8304140099048821c0310007f83f41ec0eb06f03701799a0b4051028012208d0448213a11c0c1680a504201a80cc02d9701c40ce03e01b80c005e02aa401e40d0057028013c092008a601b00b8050026803c017a507082f814409f0488213b81d40de06d033c11c087a701b80bc0500278118017ea0b605a02cc14a075012f082dc16809f04d0238109e20e405a02c415e0a50427c83841bc0d006082d01090005f02f01520a50500103c41c80c105a02c414a084ff07e83d01c20db05e01f33c1920a604b024411c0878003fc16e0b00548280081dc0c105d82bc15a08e0175380bc050027812808c00e9401a007003001480980111002800c002200e0060022f808003e81d00d805c01e5e010007903b01d00d0058bc02000f207603a01600717804001e40ec06802c00e2e807c03c01d40e406401a50018008001f00f0070030be02000fa07a03601700797e04001fc0f4076037017a5c03e01800bc0540260074b80dc03e01800bc05400e9701b807c03001780a804d2e03700c005e02a013003a5806c01e00c005a02a00676038419a0c404e82440992e03700f806002f013003a9c06e02f014009e0460075380dc05e028013c094046,0x17b3174016cf165f15ef157e150e149b142b13bb134a12e61282121f11bc115810f51092102f0fcc0f680f050ea20e3f0ddc0d790d150cb20c4c0be80b840b2d0ad60a800a2909d3097d092708d1087a082407ce0778072106cb0674061d05c6056f051804c1046a041303bc0365030e02b70260020901b2015b010500ae00570000)))) else (if page < 20 then (if page < 18 then (0x1a506702a00e206f017f410d284001fe0e4070827c0f80780306b12aa05380dc06b02f01500a004f01f00c005e00eaa814e09701b80d605002780f806002f00774232f83901c20a003f81ec0ee071032014409e037d2839415006a0336b109782000dc06102a014009e0200076b1030817c0a804fe0617007a83c01c808003a81c40dc05001800a6d41554120041010f030b803c01c808003e81c40dc05001800a7a11c0caa812e07201b80c803e01800bc05200eaa81b309702b00dc03e01800bc0580290077030d281fc0e206f016f4038b81a80cdc0c2e00f004001fc0fa07b03b81c40dc030016f4108083840f8078fe04f010407e02fd284001c20de04881c40a204fd284001bc0d006702440f80600277030b803c010007903881b80a0030016f0033816c07102880dabf869413c041010ec834a0fd07ce941c00900208087f819c07103780be020fd07a8390168074d284001bc0a004801c40a204fe820f503e01e00eb698120041010e9417409002080e8043c5c1fc07203881bc05fac42fc08003f81d80dc05402780fb4a09e0480104043d00e2e06f02780bf81955034a12e04201c40dc03e01800bc05a00ed6205f02a013c03fa5039c001fa0e106f03401680a00424001fa0e106f0334140091e847030d282100e206f02780b71184b81fe0bf037019006002f016808801da50700278082021ba01a504f0104043a507e02b015007cb4c055e820fc03e74107c01e2e8869416c0a802080e6aa04b815c08003f81c40dc06102f013c07603301800be000fc07883b01d20e106f03681b00ca06202c415a0a58003fc1fa0fa07c83c41dc0b4058028810807e03e0103f41f20dc06d83641820bc05c82d01660a203e4001fe0fa07c83841b20be05a028810807e0206701b80a004f025011807c03001780a801d5806c02680f807802f01680a804c0110077403341920c105a02c01520a204882100214e06701c80dc05e02a013c09a049011003ad3155022006102800c00520110070023901a00b405782941400910470210021dc0e806082dc1600af054823c1080288003841bc0d005a028010804c02455409701b807c03b01800bc05200ebe05b82bc15a0a5048823811a084,0x192d18e3186317bc172f1688164b15cb158c14f214b31426138c12ff12b3128111e711a8116c1108109710170fce0f8f0f5f0f220ee60e9c0e380df90dc70d7d0d310cbe0c810c420ba80b690b530aef0a980a3209a50968092908ec08d408af088a083e078a06d80626058f04f7046d03e3035902ce024e01d1015400e300700000) else (if page < 19 then (0x3e41c20c105f02c01520a002069425c0e403701680ac03e01800bc05200ed283f819c05f00fe94174054027810407a01f00c003f4a0ce05400a003e00fce04801c40aa051d283bc1c80df05f02f41760af0540280123a506702b005801f007e702a012007102880a3c010007f03c81b80ce05e02800f8061e0070d284001fe0fc07c83901be0c105f02ec16c0afd284001f20f6072030417c0bd05d82df4a10007f83f01f20ee072037c1820be05d02dc161a508003901820be05e02474a10007f83f41f20e405f02dc1600408003fc1fa0ee072037817c0a2d2837817c09f048e942000ff07202f81760b7057e941fe0e406f830416e0b005782b34a0ff060827c123a507f83901820af048e941fe0e405f02c015e091d283fc1c80be05782b412369822005001800a40400110075a60308104043a507f83901c20af04fe941c80e106782c0140091b4c1a507202e80dc05002480f805e02900e80474a0e406082c4123a5067830417c09fee07202f81600af056829411da507a83901c20de0680304141a5070830415e09fd283d41c80e106082f81700b0d283841660af04f823bb81c80c105b82c015e0a50477f03c01c80c105c02dc15e0a90470223771b140fe05f027e940fc04001f80e806c03300f7403901b00c90630223661a507c03d41c9b30d284b81c806e01f00c005e02900769425c0e405d01b807c03001780a401da504f0184042011b803d41e00e406402000ea0710370140060029ba21a501600a2aa04b00d806701f80f006002f016809c0237c04001f40d805f02d80f2aa069429c06e03201780a805002780b005000e8003fc1820bb05802b4140040d284001c20de0648280123a508003fc1c20cd06082474e86941fe0ce06082440e2051c441a501600a31195503661a509701c40dc03001780b403e00eff07e83041760a90528280081a741c00ce03881474a0ff07083381820910388146e8069413c090010c001fe0f9072033c17c0a2d284001fe0e40678304167e00c0057023c0e3d08e060e403f81c40de064,0x176216ff1674163715c6157c154014b5146b142213a5139012f8127a11d5117e1100109c105f0ffb0f8a0f4d0f030eac0e550def0dbd0d730d1c0c820c450c080ba50b410b040aa00a5609f30976093708d3088a084d07cf07510714067c064a05bd056604cc0468041103ba035403220288022501e60182014300ec009500590000) else (0x1a5072033c1820be017007b4a0cf05f027c123ac40fe06102f81535881680ac054b803c01c80c105f02a412208003c01b80a003001680a3a086941820be05802a414007c03c6cc34a0fd07d03b01b80c105ddc40dc06c03581740b602ad6217f04001b80c2054028013c04000ed28154074036cbe0ef07403901ac0ce06082c015209103081640afac410007f03701840a805002780f804000eb4056027808803e00fddc6c502d015b8185c01e00c806082f81600ac054824410006e02800c005a028d283901a00c1048823b4a0e406782f815e091d2839019e0c105f02bf8b85c02020f0060824410006e02800c005a028d283801580a80304001fc0f007283841bc0d005000b2e00fd07803941c20cf06082f810006e01800b2e010007f03c01ca0e1067824410006e01800a2000ee05f02cc15e0a50500244081b20d282e8167e00ae04800c74a0e4070830417c0ae056827c12007f01f8043c01c80e106f03381820ae054024010007f028813c07c0300076b00780338120051e821a5070830417a0a903e01e34a0e105f027c11ddc0e406f034019e0a50477703901c20cf052824411d9c0c804801c40a3d0434a0fd070830417a0a903c7030b804041e00e407082000fe07c03d81dc0dc030014f8039019c07f037e941fa0e4070830417c0b0d283b81c80be0578247f81f80f007083781b80d70680300141fc0fc07d83bc1b5fc0f007083781a00c005f02f01540a004f01fc0fa07b02f807af012807803841bc0d006002f814009e04481fc0f8030014807ae00f0072033c13c08804001e40dc064028813406001ed283b01c80e106e036c19e0cd0488237c01c80e106082f816009e03f81b80a004f026812406202800f5d107800c4023fc0f007203841980c105f02bc15208e03f81b80bc05002480c003dac40fe05f02a013ee00f007203801a209104001fc0dc06001800a6e883c0082031d2838417c0af04ff803381980c805402000fa06e03401780a00280076cc15803a01b00b34a0e406802c015e0a0048f030bf03e01e008003f81f40dc06901f00dc05ba5072038419e0c1048e941fa0e106f0340183f00c805401c40d3f40e106f036c19a0ca04d6942000c105f02cc1600ad0506941f20e106082f81600ad0507e83841820be05802b4140040d284001820be05982c01520a0,0x1a7d1a2619e919aa197818c6185317ef1798171816e8164115b4156c153a146c142213d8138e12f412b7124611ae111610a5107510460fae0ee30ea40e3e0e010dab0d550d190cb30bff0bc30b6c0b220aa50a69099e08d2082007a206d706a505cd058e04f604c4048703e303a6034f02b5026b022101e5018f012b00c700640000))) else (if page < 21 then (0x78033813c06f016807ad815c09e02080fee883c01c80ae037dd02b813c04101ff603a81b40cc06582f01600adc705b02a014f7e41e00ae03780b7661a507e03d41c9bc0d7067831c14a0a004f823811ba5072034019e0c1048e941fc0ce04f01fc0bf88c2fc1700a703c01dc0e1056824410007f037017809e03e01800a401dc0caa81a509d04b81fc0ee07603901bc0ce06002fc1740ae055028013e08e03f81f40dc06402700c005fa507603901c20d0067833412208cd620dd05e02ec1640aa03f81f40f6054fe07803b01c80e0068033c17e0ba057027c12208c0300147a11c0cddc6c50bf039010007f03701900bc03e01de5f0d283901a00cf04f8244098048d381a5072034019e09f0488130091fc0f007203841a00cf05f82b815009f04881bbf41d80e1068033c19a0c405d02b4137a506702b813c00fd283f819c09e03f817c0a99c0c802400bc01fb20b803c01c80d104882000fe06e01800a739833819007f02f81234a160070033019009e04001fc0a002000f6941c80d0067833419209f048e941c20d006783341920bf04f823b4a0e406802bc140091f007083381820b005702a413c091037014407c030016807801d2c03600ec06002d0150074023e00c0048823f81853c1e008003f81b80bc05001f00c005188c1ea0f006703301900ba05b02000fe07503701b00a003e01680ab4a09e02780bc01fac40fe05f02a007ee8069422009e048014006002d0106941ca02c01465f0d285381c20d104881fc0dc05400753019807102f816c09a02d008e5f0b803c01c20de05002000f806e02800c005b88cb4c0c105802800fe07b03b81840ba05402681034a17e04001fc0ea06e032017807c03b01bf030d905c01e0080037014006002de2e161078030417e0b0054824410007f03701780a003001680a2f808003f81f40d806102680ec05bc0c2fc17007802000fe06e02f014007c0300145f82d01660af04fe9417c0b905982ac14e0a004f823b589698aa808003701840a805002780c005a020008f030d2839013c07f03d81dc0c805b00f78039015c07f0378193661a5072033c1820be03f80fc03da505b027809e036007e5f07803bc1c80d806882440d2029cbc0fe07803901c00be05782a012207f01ff783b41c80be05802bc15a0a504754029c142090044eb10b083c01de0e407003041600af054827812208003f81e40dc06c02a014009e02d015007b2f85841fc0f0077839019c0c105c02c015e0ac04f02440fe07d03601840a805001e00b403d97c2f814e07803901c00d1067032015809e04882000fe07d03601a40bc05702800f005a01ecbe0fc07803901c00dc06883381940c805602440d202dbe02000fe07d03601840b603c,0x1ee31e9a1e5e1e1f1de31d801d511d121cd51c651c1b1bd11ae91999192818a817ea174316d0165d15c61549150c14b5147913ee13a2131712b3124211f8112d10c9109a100d0f320ef50eb60e430e130d930d2f0c950bee0b630af00a2209b1091708db086a07c3074306fa0689063f05cc053f04cf0493036a0241011800640000) else (if page < 22 then (0xcbe0fc06601c40dbb30d282b813c07f01feb10bf02000fe06e03581780a804f025811fa11ac42e20e404001fc0dc06402f01500a004f01f6220d282b809e00fd621a50b8839013c08003f81b80c805e02a014009e03e00f5c01fc0f0072024410007e03700c005c029d285f829c08003f81b80c805e02a014009e03e0075d007802780c3a7419c07f02f81535883f80e406102f81535883d40fe07b03a81840b2049a783c010006e02800f806002f01600a001d7c04001f40d805c01f80ec067e0020d983fc1dc0ea073033c1680b005782b015008eaa814c0a401b00d005c02c014009a049007f7037819e0cd052824411da507f83e41c20d00506942000e106f033c1600ac048823ba11ac4aa814e07281b80bc054028013c01dac4aa806702a013c096047d284001f20c105f02cc1600a0d284001f20c105f02cc15e091d283f41820bd05c82cf1186cc07e02f00ff8039406202fc441a5072f803901c00ae0378183a086942000ff077039017c0b003e01e0081a507f82cc13e09104756a067024005e00fc461b301d00dba0988c34a10007f83901c20c105f02a4074036d283fc1c80c1057024001fac4cbe1a50a703381980c8037015003e00ed283fc1c80cf06082bfc01c80ce05701bf4a0ff067830413fa507f83f41c80c105f02b4123a508003fc1c80be057027801f0007f839019e0be051023bc015c09e01880a003da507f83901c20c105f02c0141fe0f007203841820be054027f4a0ff06082b809e00f8083fc1ea0e406082d34a0ff07203841820be05802b41417441e00e4037813f4a10007f83f41d80e406082dc15e0add283fc1c80e106082bf4a0ff05f027c12208ee0612e07801b407c03701800bc05b0107c83d41c80c906302235896982c008003c81840bc05402800834a0ff05d827c123ac42c014e07002000dc054028013c04000ee0617008083fc1e00e404001b80a0030014e941fe0e405b8278122060024010407fa50a703fc1c80e106703301900be05d82dc13c07c037014009e01e0076941fe0e405b82bc123a5067027812004f008803ff019c0cc03881b409d9c09e04801c40a201e,0x1864182517db174e16a7166815a7151c14771445140613ba135412c91265125011b8112b10d5108b101a0f8d0f340ed00e6c0e220de30db40d8f0d460cb90c6f0c300bfe0b640b0d0a800a3609fa09bd095908f5089e085507f1078e074406fa0689064a05cc0582053804c5046e03ee03b1032402970219013300e9009200490000) else (0x38b9bb8d8a69b339988434a0fe07803901c20de067030417c0b405702b414409f04802000e206e03681a40a003401800a404a0220075c41e00e406082a010006e02a01400536981ea0f007203841820be05d82dc15a09fe8469d0b8839019c08003f81b80c8054028013c01de00e4070830417c0ad04f81fc09c03fd285c41c80ce05702000fe06e02a014007c030014803b4a12e072033815c06e02700f80600290077803901c00c105402000dc054014f803901820a804f02000dc054014e230d981fc07e01fe0617007803901c20c105f02b410006e02800c0053c0c2e00ff07803901c20c105f02b412008003700c0053a5067027812004f007e9415c09e04800bc01fa507f83901c20cf06082fbc01c80c105f82a010006ed284b80dc03e01d80dc06002f014003bc01c80c105402000dc061e846b10bf05381c808003f81b80c805e02a014009e03eb4c0900308087c013c090030f803901820a80488203f81e00e406082fc0de064030eb107802a010007f03701940bc05002780bc051d043661a50bf03f01f008003f81b80bc03e,0xc8e0ae30a6509d8093108b40802077707070697065805b104fd04b30469041203bc033e02e80234020201d3018a0127008d0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1433 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<4016 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank) i else 0x8000000000400000000020000000000800000000080000000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000000000000000000000000000000000000004001001240004002401060048001000100026200000100000011022400004000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4017 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4017 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4017 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4017 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4017 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4017 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4017 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4017 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4017 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4017 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4017 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4017 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4017 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4017 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4017 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<4017 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<4017 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<4017 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<4017 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<4017 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<4017 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<4017 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 25, refAt (1408+i.val)<4017 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1433) : refAt i<4017 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<4017, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1433) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4017, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1433
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x21b820b8086e072e021b82828086e0c26021b81cd8086e0732021b82aa8086e0c22021b830d8086e09a6021b81ca8086e0892021b82f08086e0cf2021b82ee8086e09fa021b827d8086e15c6021b84b58086e0d1a021b82938086e13b2021b85858086e15de021b84ab8086e0e22021b83428086e15d6021b84a18086e0a4a021b83158086e121a021b83d68086e0436022582ef80896048602258565808960b7a0225856b80896019e0225851e80896113a0225805082afa04370637010dc149c04370711010dc0e5c04370499010dc134c043705a9010dc154404370ae3010dc0d3c0437020d010dc1dfc04370755010dc0d5404370a1d010dc1e5404370225010dc183c04370763010dc086c074704b3029c4090e0c6e024381cb8090e072a024380128090e12d60243827e8090e09f6024385648090e0cae024383308090e0826024382e38090e082a0243820b8090e116a024383468090e0a4a024382828090e0c26024381cc8090e0aaa024383088090e0c36024382ee8090e0bbe024385658090e0b7a0243856b8090e019e0243844e8090e11ce024380508265200230ae30008c18dc002305270008c14f40023064d0008c0e5c002304d30008c0e54002304490008c1d9400230b070008c0044048701750121c11dc048700270121c1854048706450121c0e8c0487039b0121c19e4048709090121c1c44048705f70121c250c048703df0121c24f4156901758571805d612d60175831b805d60a4e0175829e805d60c4a01758329805d60cba017581cb805d609a6017581ca805d608920175845a805d602ea0243811f8090e0cf2024384848090e114a0243849e8090e0c3a0243855a8090e142e024383348090e1566024381f68090e11820682811fc25ac047f0637011fc22d4047f068d011fc14f4047f0527011fc18f4047f0a7b011fc191c047f0a9b011fc195c047f0661011fc104c047f05c7011fc1054047f05a1011fc2404047f06850347405d607120175831b805d6072e01758269805d6093201758038805d602ea023f84a1808fe156a023f82ea808fe0b26094080bac090c02eb023f00bac2c14158d00718571801c60c6e0071829e801c60a4e00718484801c616120071831e801c60c6200718323801c60b8e0071832b801c6082606608008c2c1c002306370008c149c002303970008c134c002307650008c0d5c00230ae30008c25ac0023053d0008c1934002303950008c112400230b0f0008c2c4c002300110038c244c00e303dd0038c191400e303df0038c195c00e306790038c242400e306610038c18e400e309430038c270c00e30aa70038c266400e304130038c186c00e303db0038c25bc00e303410038c0f8400e309cd0038c0f4c00e3099f0038c2c0c00e3091d0038c2b9c00e3009f0038c028400e303d70038c0f5400e30abf0038c2cb40c250011858980046161e00118583800460c6e0011829380046072e00118269800460eca001184b580046116a0011834680046072a00118224800460a7a001180138004607ce001182a480046114a001181d48004608060011830d800460cf200118038800460c7a00118323800460cae00118330800460826001182e380046082a00118008805d60786017584a1805d6138601758553805d61332017584ba805d6068201758205805d607d20175858e805d6029e01758474805d6013e01758050827b2002306370008c149c0023053d0008c0e5c002304d30008c0e54002304490008c2294002306790008c18f4002306470008c195c002306610008c104c002305c70008c10540023096b0008c0ea4002300710008c116c002306150008c1154002300270008c2b8c002308b50008c1a34002304990008c004402eb097b00bac17a402eb0b1d00bac2c6c02eb037100bac25d402eb040b00bac277402eb059100bac0fa402eb098d00bac20d402eb092b00bac102402eb040700bac05d4103f0119040fc207c1307014504c1c058c1307011d04c1c1a24130704ff0345425ee116a097b8293825ee0a7a097b8323825ee0cae097b8330825ee0826097b82e3825ee082a097b82d0825ee0d1e097b8566825ee163e097b8328825ee1536068482f4c06640bd3014f02f4c18dc0bd3052702f4c14f40bd3039702f4c134c0bd3039502f4c11240bd308a502f4c19e40bd3063d02f4c191c0bd3065702f4c19840bd3041302f4c171c0bd3041502f4c16840bd3054902f4c186c0bd3045b02f4c18540bd3002702f4c15440bd30ae302f4c0d3c0bd308b502f4c1a340bd308e902f4c19440bd305d502f4c2a6c0bd309dd02f4c26140bd3098302f4c102c0bd3097b058040f9e0c6e03e781cb80f9e072a03e7801380f9e162603e7858380f9e0a4e03e7826980f9e0eca03e7857180f9e069e03e784b580f9e116a03e7834680f9e093203e7859080f9e128603e7859180f9e138603e7855380f9e133203e782c780f9e068203e784e680f9e0bd203e781b880f9e138e03e784c680f9e106a03e7849f80f9e0b8e03e7830980f9e082a03e782d080f9e0d1e03e7845080f9e114603e7834280f9e023203e784e580f9e139203e7859280f9e07ce0b2980a782ca603220b2980a282ca616020b29808e82ca60d160b29827f82ca60d120b29801782ca602c60b2983ff82ca60d6a0b29823782ca608c609f884e5c18dc1397099904e5c25ac139709cb0594c037c16510b25859082c9616260b25859182c96154e0b25831b82c96116a0b2584a182c96160e0b2582f482c96138e0b2582e382c96082a0b2582d082c960d1e0b25834282c9613320b2584e682c9613860b2581a082c960b1e0b2584e482c920bd30b0702f4c18dc0bd30b2102f4c2c4c0bd30b2302f4c26640bd309cd02f4c270c0bd3034102f4c163c0bd30aa702f4c250c0bd3039702f4c0e540bd3002702f4c149c0bd3053d02f4c18940bd3065302f4c19740bd3061d02f4c19a40bd3068302f4c134c0bd3076502f4c25ac0bd3044902f4c2cbc0bd305e90598c2c74166301410598c10541661) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x21b0112c0044044b06370112c0e5c044b03950112c0094044b07130112c16ec044b05550112c1784044b0ae30112c2424044b0ac90112c195c044b06610112c104c044b05050112c184c044b039b0112c1844044b061b0112c1774044b04fd0112c13ec044b05510112c0d3c044b096b0112c149c044b02250121c177c048706d90121c0834048709d10121c2b44048707230121c1e4c048703e50121c2b3c048701190121c1504048705810121c245c048702e10121c246404870aff0121c242c048709710121c2ae40487015b00a3408960c6e022581cb80896072a02258012808960e2602258564808960cae0225833080896082602258282808960c26022581cd808960aaa0225857180896069e022584b5808960a4e0225856580896159a022582f88089611ce0225806780896029e022581128090e0e1e024382c08090e122e0243848c8090e0ba6024381f18090e1572024382da8090e13aa0afe8112c18dc044b08b50112c2b24044b06570112c1984044b04130112c171c044b04150112c1684044b068f0112c0e5c044b05070112c1404044b05550112c140c044b0ae30112c0d3c044b096b0112c1a34044b06850112c28dc044b0a310112c275c044b05910112c18ac044b0ad70112c035c044b00db0112c174c044b03e30112c201c044b05e70112c0aa4044b01a703b74086e0c6e021b845a8086e0022021b85648086e0cae021b83308086e0826021b82e38086e082a021b82d08086e0d1e) (ReplayFast.packedGroup 0 0x44b))))
def a0 : List (Nat × Nat) := [(8,0xf00720304150080), (56,0x78038013c090), (186,0x3c01c80c105682400de064), (269,0xf00700304150080), (274,0x3c01820a804f02000dc029), (287,0x17441e00e407083040de064), (1213,0x2fc86cc34a0e4070830407e01f)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3c3010dc0da40437011b010dc036c04370613010dc0504043705fd010dc063c0437015b010dc180404370295010dc0efc04370a89010dc04940437088d010dc0e440437091f010dc15e40437066d010dc0bdc04370311039c408360cc2020d831b80836072e020d81ca8083603b6020d8097808360c56020d8209808360b8e020d820a808360b42020d857180836069e020d84b5808360932020d82938083600c6020d80a780836041a021b81b88086e01b6021b843d8086e15b6021b83148086e0402021b84508086e0ed2021b808c8086e0106021b819e8086e0346021b84128086e005a06188106c1604041b06610106c104c041b05c70106c1054041b0ae30106c0d3c041b096b0106c18dc041b01410106c2a34041b011b0106c24640c51012f8269804be0aba09be8008c2b8c0023034f0008c25ac002306370008c22d40023068d0008c0e5c002304d30008c1264002305270008c0044025f04fb0097c13f4025f05550097c1414025f0ac90097c1844025f05dd0097c184c025f06570097c186c025f039b0097c1984025f04130097c171c025f04150097c1684025f068f0097c086c025f012f0106c1c44041b093d0106c163c041b09430106c270c041b08410106c177c041b07990106c2734041b062b0106c1d7c041b03410106c188c041b08ff0106c037c041b020d0113c0894044f06850113c2bb4044f0ad70113c056c044f01430113c049c14590225831b808960aa20225857180896069e02258293808960662022583d8808960e9e02258391808960f260225811380896042a060e8106c18dc041b03970106c1414041b06130106c0e6c041b04fd0106c13ec041b05510106c2b8c041b034f0106c149c041b07130106c2b4c041b07230106c1e4c041b0acf0106c1504041b07b10106c1d3c041b02270106c08540c1d012f831b804be0022012f8564804be0cae012f8330804be0826012f82e3804be082a012f81cb804be0a0a012f8309804be0aaa012f82f0804be09fa012f827d804be15c6012f84b5804be116a012f8346804be09a6012f824c804be0a4e012f8484804be025e020d8320808361466020d8112808360712020d84728083614e6020d84578083607c2020d829080836041a0243857080f6a044b012f0112c0044044b06370112c16ec044b05550112c1784044b0ae30112c2424044b021b0112c22d4044b0ac90112c195c044b06610112c104c044b05c70112c1054044b05a10112c1a3c044b03970112c1414044b06130112c0e6c044b06110112c186c044b05dd0112c141c044b05030112c13f4044b04fb0112c1544044b034f0112c25ac044b068d0112c149c044b02250121c090c055305df0154c0aa405c306850170c28dc05c30b1f0170c0b840747062b01d1c1eb40747097701d1c2184074709d101d1c2b5c0747033701d1c0cec07470195058040b860c6e02e1800880b86159202e182dd80b86072e02e1828280b860c2602e1845a80b860cae02e1833080b86082602e182e380b86082a02e182d080b860d1e02e1815480b860d0a02e1858f80b860aaa02e182ee80b86146e02e182f080b8615c602e1848480b86048602e182ef80b86041a02e1826980b86093202e1829080b86025e02e1851980b86068602e1810d80b86069e02e184b580b860a4e02e1814480b860b2202e182d580b860f4602e1843c80b86131a02e1841a80b86109602e181ec80b86160202e184c580b860ba602e180cc80b8601c205f48154c18dc055300110154c1554055305e10154c2b8c055309090154c090c055305df0154c0834055303970154c134c055304990154c1484055302250154c04bc055305bb0154c086c05530ac90154c195c055306610154c104c055305050154c184c0553039b0154c1774055305510154c0d3c0553096b0154c1604055303310154c245c055309190154c2b44055307230154c1e4c05530ad90154c262c05530acf0154c18ac0553090b0154c25dc055308a70154c22dc132d0243831b8090e0022024380978090e1466024382dd8090e0aaa024382f08090e15c6024384848090e04360243845a8090e15920243832b8090e0cc2024382098090e0b8e0243820a8090e0b42024383478090e0c220243830d8090e072e024382828090e0c26024382ee8090e0a0e024382818090e12d6024382938090e1596024385668090e0be2024384888090e029e024380c88090e048602a9834280aa6146e02a983f680aa6144202a983f580aa610c202a9847080aa607b602a9845380aa6066e09d28121c18dc048700110121c04bc04870a330121c25ac048705bb0121c1554048706110121c186c048705f10121c2b2c04870ac90121c0e5c048705050121c184c048709110121c053c048705e10121c2b8c048709090121c086c0487034f0121c1604048703310121c245c048709190121c174c048703d90121c04a4048700e100a1408960c6e0225800880896025e02258519808960b76022582aa808960bc2022585718089612120225810d80896116a02258564808960cae02258330808960826022582e380896082a022582d0808960d1e022581cb808960a0a0225830980896073602258308808960c36022582ee808960a0e022582818089612d6022582938089606ca0225836c808960e1e022582ef808960d0a02258565808960be20225848880896146e022580a7808960322022583f6808961442022583f58089610c2022584708089607b60225845380896066e09d28097c18dc025f00110097c1554025f05e10097c2b8c025f09090097c086c025f037d0097c22d4025f0ac90097c195c025f06610097c104c025f05c70097c1054025f05a10097c1a3c025f04170097c0e5c025f05050097c184c025f039b0097c13f4025f04fb0097c1544025f034f0097c25ac025f068d0097c134c025f04990097c149c025f03950097c0094025f07130097c0894025f03890097c1494025f06850097c1c3c025f09d10097c177c025f08ff0097c04bc048705b90121c0a2410d9) (ReplayFast.packedGroup 4 0x6810051c06640147014b0051c063c014701790051c0d3c014708ab0051c0a24014704990051c16440147079d0051c1ccc014705290051c184c014706010051c0d74014703610051c27b4014702110051c2524014702010051c1da40147033d0051c080c01470a650051c07e4014701ff0051c26fc014705a10051c25ac014700a30106c0e44041b02c10106c0bc4041b08df0106c1d14041b01190106c020c041b03750106c131c041b08250106c206c041b059d0106c0d44041b038b0106c1194041b07a70106c13740c5d00a3831b8028e116a00a382938028e0a7a00a385718028e0c0600a384548028e0c7a00a383238028e0cae00a383308028e082600a382e38028e082a00a382d08028e0d1e00a383428028e115600a381a78028e12d600a3838f8028e114600a3857f8028e055a00a383a28028e06f200a385318028e0ffe00a3840a8028e08ca00a382228028e0c5e00a3833a8028e09ae00a382668028e135e073a804bc18dc012f0527004bc2b8c012f08a9004bc18f4012f053d004bc1944012f0397004bc0e54012f01db004bc29ec012f0647004bc195c012f0661004bc104c012f05c7004bc1054012f0027004bc234c012f061b004bc22ac012f037d004bc266c012f08bd004bc0d3c012f096b004bc22d4012f068d004bc1264012f0449004bc1604012f012f004bc18ac012f0a55004bc0834012f08e9004bc0d94012f0a79004bc29f4012f00970051c028c04370a8b010dc14a40437))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5270051c14f40147064d0051c190c014703950051c112401470ae30051c180c014708d30051c186c014708a90051c18f4014706510051c009c014708b50051c1a34014706470051c195c014706610051c104c014705c70051c1054014701db0051c29ec014708bd0051c28fc014700970051c23740147099b0051c053c014708e90051c17c40147) (ReplayFast.packedGroup 0 0x51c18dc014703970051c134c0147))))
def a1 : List (Nat × Nat) := [(8,0x780304150080), (75,0xff07802b815a09e0470200082029), (81,0x5c41e00cf06002fc15c0ad04f02000be029), (151,0x3fc1c80e1067829412208e), (274,0xff07803b81c20de06082f81660b0)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa38062815c20067096b0019c0044006706030019c2b8c006706370019c22a40067099b0019c0e5c006703950019c1784006701db0019c149c0067053d0019c18f4006706470019c195c006706610019c22ac006708bd0019c0d3c0067064d0019c1914006700970019c2914006702890019c18ac00670a9f0019c0dc40067029b0019c18a40067011b0019c05040067015b0019c052c006701550019c055c006701790019c0a54006704130019c171c006704150019c1684006703430019c0df4006704d30019c25440067055f0019c2a1c006703650019c09240067070d0019c189c0067089f0019c19640067039b0019c205c006706130019c1854006704450019c022c0067045b0019c231c0067038d0019c1c84006700330051c16dc01470979055c400ce12d60033808d800ce0c6e003381cb800ce072a00338013800ce15c60033845a800ce0d1a0033821e800ce088200338412800ce1036003383f7800ce06a2003380198028e071600a381b38028e0eb20688804bc18dc012f08b5004bc149c012f053d004bc2b8c012f0603004bc22a4012f063d004bc191c012f0657004bc1984012f0413004bc171c012f0415004bc1684012f068f004bc0e5c012f0395004bc076c012f0027004bc234c012f061b004bc22f4012f0a3f004bc266c012f08ab004bc1a34012f0a7b004bc1944012f00970051c1a14014708dd0051c028c041b062b0106c2954041b06e90106c29ac041b08e90106c033c041b014f0106c064414d100a383018028e0c6e00a385718028e117a00a3851f8028e012e00a382938028e115200a3831e8028e0a7a00a383288028e072e00a381ca8028e03b600a3853d8028e0c8e00a3832b8028e0cc200a382098028e0b8e00a3820a8028e0b4200a380138028e133600a384558028e069e00a384b58028e116a00a383468028e129200a381448028e0b2200a384df8028e03fe00a380fc8028e040600a381008028e14ca00a383b48028e0c1600a383318028e0146020d81068084601c202118065808460c520211848c808460422021b80a28086e0706021b808c8086e0226021b84508086e0d12021b81568086e04ae05228108c18dc042303970108c1264042305270108c180c04230ae30108c22f4042301a70108c15fc0423034b0108c234c0423061b0108c068c042306190108c00b4042308ab0108c0d3c042309190108c0cf4042308dd0108c22d40423053d0108c22a40423063d0108c191c042306570108c1984042304130108c171c042304150108c16840423068f0108c1a14042303950108c009c042303430108c0df40423099b0108c25ac0423068d0108c05e40423014f0108c052c042308e90108c17c4042303c30108c26ac042305b70108c0e440423043f0108c1c7c042308250108c0ab4042303830108c044c042305230108c143c0d11020d831b808360a4e020d829e8083615c6020d8301808361152020d831e808360c8e020d832b808360cc6020d8330808360826020d82e380836082a020d82d0808361336020d845580836069e020d84b580836072e020d824c80836041a021180a18084602820211857f8084602320211845980846066608a08106c180c041b08dd0106c18dc041b08b50106c149c041b053d0106c2b8c041b08a90106c18f4041b06470106c195c041b06610106c104c041b05c70106c1054041b05a10106c1a3c041b06850106c0e5c041b03950106c009c041b08d30106c186c041b099b0106c22ac041b034f0106c1a34041b01790106c0564041b014f0106c063c041b014b0106c0664041b08e90106c17c4041b09ab0106c0e44041b01c90106c1d14041b073f0106c0ab40e3d01c984b580726024a01c981e1807260c6e01c9845a807260a4e01c9829e8072615c601c9830180726115201c9831e807260c8e01c9832b807260cc201c98209807260b8e01c9820a807260b4201c98347807260d0a01c98469807260c3601c981cb80726093201c981bc80726108601c9830b807260392020d83f5808360fda020d81c7808361432020d80bf808360cda020d81dd8083609da07ae80e4c0e440393063700e4c0e5c039304d300e4c149c0393053d00e4c19340393064300e4c0e540393044900e4c1a04039303c300e4c22d403930ae300e4c180c039308a900e4c18f40393064700e4c195c0393066100e4c104c039305c700e4c1054039305a100e4c1a3c0393068500e4c22ac0393034f00e4c26b4039307ff00e4c20540393046500e4c11140393008b00e4c18bc0393067500e4c0eec039304d700e4c0724041b09af03d74028e0c6e00a382938028e0a7a00a385718028e0c0600a384548028e0c7a00a383238028e0cae00a381cb8028e072a00a380ed8028e069e00a3845e8028e115600a384a48028e040600a381448028e040200a385328028e0cc600a383058028e0b2200a3851f8028e012e00a3853d8028e0cc200a382098028e0b8e00a3820a8028e0b4200a380138028e133600a384b58028e116a00a383468028e093200a383ce8028e0e6600a382948028e0c2600a3830a8028e0c0200a380518083611de020d8070808360196020d831480836028a020d81c1808360232020d8089808361142020d834480836055a020d812b8148a01470ae30051c0d3c014706370051c0e5c014703950051c076c014706030051c22ac014708bd0051c0a24014704990051c149c014705910051c28fc014700970051c1e74014707330051c14a4014706130051c18040147035d0051c0d84014709ed0051c0844014709490051c07e4014701ff0051c22a40147063d0051c14f4014706510051c2374014708b50051c191c014706570051c1984014704130051c171c014704150051c16840147068f0051c1a1401470a7b0051c009c014708d30051c186c0147099b0051c1a340147014f0051c0664014708e90051c17c4014700a30106c1fac041b07ed0106c0e3c041b0a190106c1cec041b09f90106c19b4041b01650106c13b4041b08a10106c0ab40e89) (ReplayFast.packedGroup 3 0x4990019c0e54006704490019c22a4006708ab0019c22f4006708d30019c18f40067099b0019c1914006705e10019c28fc0067061b0019c191c006700270019c076c006706570019c1984006704130019c171c006704150019c16840067068f0019c025c00670a450019c0824006703710019c0a6c006702950019c0a24006706290019c198c0067062b0019c046c00670a9f0019c05040067014b0019c056c006701990019c00cc014b06850052c29ac014b00a30052c2cac014b0b0d0052c168c014b03650052c024c014b00950052c0294041b03bb0106c284c041b01f50106c2204041b052f0106c1e0c041b03510106c0cf4104900a382268028e089e00a381e18028e13ce00a382a68028e0ffa))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x97829e8025e0a4e0097831e8025e113e009783238025e0ca20097840b8025e0cae009783138025e1252009782228025e0c52009780158025e0236009784128025e101a0097821e8025e083a0097821781b32006700110019c180c00670ae30019c0d3c0067096b0019c18dc006708b50019c1a34006705270019c14f40067064d0019c0e5c0067) (ReplayFast.packedGroup 0 0x9784b58025e0022009783018025e00de009785718025e0c6e009781ca8025e0892))))
def a2 : List (Nat × Nat) := [(25,0x7802a013c080), (75,0x2e8850025c12807803901900ba05b02b8150080037015007c029), (81,0x155029c09e03701780aa0500278134092022), (228,0xbf05f02980fe07803bc1c80de06e83401800be05e02a813c08003e81b80c805002680f803c00f)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2118334808460c66021182d080846119e021180198084613fa021181b2808460b1a021181cb80846093202118269808460b52021184b58084600de021181ca80846004e021183b280846069e0211845a808460d1a021181088086e10f6021b81018086e0402021b83b48086e067a021b810d8089e0b9a0227833a8089e087e022780e28089e099a022780e38089e104a0227829a8089e0b0a022781a88089e005e022784168089e04b2022783448089e0c1a022783e18089e09fe022783b581bda04370637010dc2b8c04370603010dc233c04370397010dc134c04370499010dc0d2c043701db010dc179c043703f7010dc069c0437019f010dc183404370535010dc12d40f1d021181a4808460022021183018084615c6021184a6808460c6e02118293808460a7a02118312808460ca60211832e80846114a0211830e808460cd202118319808460b420211831880846119e021180198084613fa021181b28084606de021184b58084600de021181ca8084608920211813f80846050a021181fb8084607e6021180ed808460b9a0211833a80846087a0211822080846087e021180e380846104a021182e5808460fde021183358084600be021180178084608c602118237808460fee021183c5808460172074880edc18dc03b7061500edc184c03b7096b00edc180c03b7006f00edc2b8c03b7044700edc111403b7081700edc020c03b708c700edc049403b7017f040a406be0c6e01af8571806be002201af8301806be119e01af8019806be13fa01af8006806be12d601af8037806be072e01af81ca806be004e01af8293806be09a601af83b2806be06ae01af8224806be0a7a01af8326806be0c8601af833d806be0c7a01af8323806be0ca201af832b806be0cc201af8209806be0b8e01af8318806be004201af800f806be0a9601af830d806be014a01af822a806be08ae01af822c806be08b601af830a806be073601af80d78076e06e201db80718076e01d20a5c80d7c18dc035f039700d7c0e54035f002700d7c22d4035f068d00d7c195c035f066100d7c104c035f05c700d7c1054035f014f00d7c25ac035f060300d7c01bc035f09fd00d7c0d94035f08e900d7c055c035f015900d7c1264035f04d300d7c16a4035f01db00d7c1e6c035f062700d7c0754035f022900d7c00ac035f080d00d7c10bc035f061700d7c06bc042307bd0108c0dac042302630108c09bc042306630108c1a2c0423048903fd4076e0b1a01db831b8076e13fa01db81cb8076e093201db82698076e0b5201db85718076e069e01db84b58076e038601db83e78076e042e01db81068076e0c5201db808d8076a041b06370106c0e5c041b04990106c134c041b05a90106c2b8c041b034f0106c149c041b02850106c20b4041b087b0106c14d4041b02010106c0714041b07690106c069c0bcd01db83f88076e0fe601db82e58076e067a01db81b38076e0f0206188052c22d4014b05270052c14f4014b063d0052c191c014b06570052c1984014b04130052c171c014b04150052c1684014b068f0052c1a14014b01990052c0554014b03650052c180c014b03950052c1124014b0aeb0052c1b24014b07eb0052c1fb4014b000f0052c1964014b02450052c227c014b06270052c205c014b016f0052c1fd4014b017b03694003e072a000f82248003e116a000f829e8003e030e000f80c28003e13f2000f80b681b4a001b06370006c0e5c001b04990006c134c001b00330006c2b8c001b00110006c180c001b08cf0006c16a4001b096b0006c01bc001b03950006c009c001b05270006c1d94001b034f0006c14f4001b06250006c194c001b065d0006c22d4001b068d0006c1124001b0a990006c2b0c001b0a910006c2154001b03650006c093c001b039b0006c184c001b06150006c116c001b061d0006c19a4001b00a50006c0034001f000f00edc0dc403b7090d00edc15b403b708d500edc198403b701b500edc01f403b7065700edc195403b7076900edc191c03b7064900edc0cf403b7063d00edc00ac03b7067900edc18e403b7094d00edc186c03b7063300edc0fec03b705bd00edc168403b708e900edc018c03b700a900edc209403b7081700edc046403b7008b04634003e0c6e000f82938003e0a7a000f83128003e0ca6000f832e8003e08b6000f830e8003e0cd2000f84b58003e00de000f81cb8003e072a000f80138003e15c6000f82248003e116a000f80a18003e0282000f84778003e0232000f80898003e0c66000f80108003e003e000f83658003e0da6000f808e82062001b00a50006c00cc001b06370006c2b8c001b00110006c180c001b08cf0006c0e5c001b04990006c134c001b05a90006c2a64001b024f0006c0d94001b0a910006c25ac001b006f0006c0e54001b04490006c053c001b000d0007c19e4001f06390007c2534001f061b0007c0fc4001f03eb0007c0fec001f05bd04414003602aa000d80a780036014a000d831b800360066000d8571800360022000d830180036119e000d81cb800360932000d8269800360b52000d8561800360736000d830a8003608b6000d854c80036049e000d81b2800360a4e000d842a800361522000d84b58003600de000d81ca800360892000d829e800360c7a000d844f800360c8e000d832880036102e000d832b800361252000d8222800360cc2000d8209800360c56000d82e380036001a000f80078076e0c6201db801081b32014b06370052c00cc014b0ae30052c0044014b06030052c233c014b03970052c1264014b04d30052c16a4014b0ac30052c0e6c014b06150052c116c014b06130052c2a64014b024f0052c0d94014b05270052c2154014b0a910052c1654014b096b0052c01bc014b034f0052c0e54014b04490052c1574014b08670052c2174014b03710052c2494014b014f0052c0554014b014b0052c025c014b06790052c2534014b03ef0052c0fac014b03f30052c01f4014b002b0052c046c014b08170052c2094014b04450052c10f40b99) (ReplayFast.packedGroup 4 0x18f0042c0554010b01570042c0564010b058d0042c0dbc010b04990042c16a4010b07650042c0d3c010b079b0042c0fc4010b035d0042c070c010b07cf0042c297c010b02110042c0e64010b039b0042c0864010b02130042c085c010b020d0042c1834010b03f30042c046c010b021b0042c205c010b04450042c021c010b0085005dc173401770675005dc1ffc0177080d005dc10f401770441005dc0714017701c7005dc11940177002d005dc00bc017707f1005dc1fbc01770617005dc19ac0177078b005dc109c01770431005dc11ac017700bb0114c1b440453070b0113c047c0fc1021b84b58086e07e6021b808d8086e0736021b81cc8086e0c6e021b81cb8086e072a021b80138086e116a021b83468086e00de021b84748086e0a4e021b80418086e0076021b82068086e101a021b82178086e009e021b82b88086e0d16021b82e58086e09fe021b81ba8086e0ee2021b83a08086e0b92021b85388086e073a08ca8108c0044042306030108c2b8c0423094d0108c0fc4042306370108c149c0423053d0108c1894042306530108c1974042308a50108c1874042306690108c18cc042305a10108c233c042300330108c27f4042303650108c25ac0423006f0108c0e54042306130108c1854042309cf0108c084404370119010dc0104043708c7010dc022c102d02118008808460c060211857180846129a0211831b808460a4e0211829e808460c4a02118329808460cba02118452808460c3a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1af0042c19e4010b06390042c186c010b00110042c180c010b0ae30042c2534010b03eb0042c053c010b096b0042c01bc010b08cf0042c00cc010b09fd0042c0d94010b05270042c14f4010b06250042c194c010b065d0042c2294010b061d0042c19a4010b06330042c23a4010b000d0042c103c010b06310042c0664010b01530042c052c010b) (ReplayFast.packedGroup 1 0x10b06370042c0e5c010b03950042c009c010b08b50042c1a34010b04d30042c1124010b))))
def a3 : List (Nat × Nat) := [(6,0x7f83c01c80e005402000dc029), (7,0xd621a503f81ec0ee06402a00ec038018), (66,0xb883c01c80e006782e815c0a804001b80a0029), (82,0x5d10d285c41fc0c005f82a013e08003701900c205401800b0038018), (215,0x17442e20f0072038019e0ae05402000dc029), (237,0x7410d905f02800f006002000fe04d01f00ec05201d), (275,0xa601c40d605c028013409400c)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d30010c1d94004303570010c00cc0043034d0010c14f4004306250010c194c0043065d0010c277c0043027f0010c0a14004300870010c0d940043024d0010c091c00430a1f0010c05e4004301550010c063c0043039b0010c184c004306150010c116c0043061d0010c19a40043001f0010c103c004303f70010c0fcc004303ef0010c0fc4004306330010c046c0043007d0010c1684004308170010c076c0043008b0010c16dc004308c70010c110400430167040d4007e12d6001f80088007e0c06001f80378007e0c6e001f81cb8007e072a001f80138007e0066001f85718007e09a6001f82248007e129a001f80108007e003e00998052819e2010b000d0042c18dc010b03970042c1264010b04d30042c00cc010b0ae30042c0044010b06030042c233c010b05a90042c25ac010b006f0042c0e54010b00270042c149c010b07650042c0d3c010b053d0042c1894010b06530042c1974010b08b50042c1a34010b04490042c0214013306e9004cc038c01330063004cc0644013300e9004cc0dc40133090d004cc15b40133087b004cc1984013301b5004cc07fc013301f9004cc195c01330769004cc191c01330649004cc0cf40133063d004cc19e401330639004cc22940133094d004cc186c0133061d004cc18c4013303fb004cc103c013305bd004cc19a4013300db004cc0264035f093300d7c18cc035f066500d7c1fac035f07ed00d7c297c035f01a300d7c069c035f038f00d7c0e2c035f03f100d7c14d4035f061900d7c19c4035f01cd00d7c1ef4035f002d00d7c10ec035f043f00d7c1ebc035f026900d7c2094035f069100d7c0914035f053f00d7c0e0c035f036700d7c1cb40eb100e98071803a6032200e980a7803a6019e00e984b5803a600de00e9831b803a6072e00e981ca803a6004e00e98293803a60a7a00e98312803a60ca600e9832e803a6028600e980a0803a6022600e98074806be080601af8318806be07d601af81fd806be081e01af830e806be0b8e01af804c806be126601af8209806be15e201af8330806be0cae0af68074c2b8c01d306370074c22d401d3068d0074c0e5c01d304d30074c0e5401d304490074c14f401d305270074c253401d306790074c18f401d306470074c194401d306570074c198401d304130074c171c01d304150074c168401d306890074c1a3c01d304ff0074c1a1401d3068b0074c026401d305e30074c121c0fd500e384b58038e00de00e3831b8038e072e00e381ca8038e004e00e382938038e0a7a00e383128038e0ca600e3832e8038e116a00e383468038e09a600e382248038e01c600e98201803a60c6200e981f5803a607f600e98207803a60c3a00e982e3803a6013200e98334803a6082600e98319803a60cc200e9832b803a60c8e00e9857b803a60c7a00e98474803a60cf200e9831c8186a01c7096b0071c01bc01c706370071c0e5c01c703950071c009c01c70ae30071c134c01c704490071c149c01c7053d0071c193401c706430071c19ec01c708b50071c1a3401c7094d0071c008401c7001f0071c19e401c7054b0071c18f401c7061b0071c191c01c706510071c195c01c706610071c104c01c7062b0071c171c01c705bd0071c105401c705a10071c23a401c7068f0071c02640d0900858006802160c6e008581cb80216093200858269802160066008585718021600220085830180216119e008582d4802160a4e008583b280216069e008581ca8021608920085829e8021613fa008582c680216010a00e380438038e06e200e3843d8038e10ce00e380fc8038e040600e381008038e0ed200e3805d8038e0cae00e383238038e0c7a00e3833c8038e129a00e385308038e03aa00e383da8038e097e00e3824f8038e10a600e3829a8038e0dde00e3826e8038e09c600e383de8038e149200e381378038e0c1600e3829f8038e0a120522805dc0dc40177096b005dc18dc01770661005dc104c017705c7005dc18c4017700e3005dc03a414b9008780068021e0c6e008785718021e0022008783018021e119e008784b58021e00de008781cb8021e072a008780138021e0066008782938021e0a7a008783128021e0ca60087832e8021e116a008783468021e09a6008782248021e0286008780a08021e0236008780898021e010e00bb832b802ee0c8e00bb831e802ee0cf200bb8452802ee129a00bb830e802ee0c6200bb8207802ee0cd200bb82e3802ee133a00bb8319802ee082600bb852d802ee0d1200bb808f802ee09fe068a8043c25ac010f06370043c22d4010f068d0043c1984010f06290043c104c010f02850043c171c010f0a5d0043c1054010f011f0043c1a24010f04ff0345402160c6e008585718021600220085830180216119e008580198021613fa008581b280216001a008581cb80216093200858269802160b52008584b58021600de008581ca80216004e00858293802160eca008581a7802160a7a00858312802160ca60085832e80216116a00858346802160892008580a78021602aa008580a58021602a2008580d7802160cf20085831c80216114a008584a6802160c360085830e8021607d600858207802160cd2008583198021611d20085804380216010a00bb81b8802ee10f600bb8101802ee04020a608043c0044010f06030043c2b8c010f094d0043c18c4010f06370043c149c010f053d0043c1894010f06530043c1974010f08a50043c1874010f06390043c186c010f08cf0043c00cc010f09fd0043c0d94010f058d0043c0e5c010f04990043c134c010f05a90043c25ac010f006f0043c0d3c010f01d50043c0914010f07b50043c0fbc010f03450043c01f4010f002b0043c1f64010f08170043c2034010f038b0043c059c010f01710043c0d8c010f04450043c0d54010f042f0043c1034010f066f0043c1734010f06750043c185c010f04d70043c1374010f01bd0043c10f4010f01b10043c1cf4010f07bd0043c1c64010f08250043c098c010f03830043c1be4010f07410043c0c6c0b91) (ReplayFast.packedGroup 3 0xa45000fc0dc4003f0527000fc0e5c003f04d3000fc1d94003f0209000fc1264003f0033000fc16a4003f0395000fc009c003f0357000fc0044003f0603000fc22d4003f068d000fc1124003f053d000fc2534003f0679000fc18f4003f0647000fc195c003f0661000fc104c003f062b000fc171c003f0415000fc1684003f068f000fc1a14003f05e3000fc021c003f001f0049c2be40127095d0049c26cc01270093004ac025401330a0d004cc196401330627004cc07d401330973004cc22040f090087822a8021e08ae07e48010c18dc00430ae30010c0044004306030010c233c0043034f0010c021400430a450010c0dc40043000d0010c0d0c0043096b0010c01bc004305270010c0e5c0043))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9383b28024e15c6009380088024e0c06009384678024e04120093824c8024e0066009382d48024e069e0093845a8024e0d1a009383f68024e14be009381f88024e048e009380fa8024e12ba009384d98024e0a5e009384b98024e141a009382888024e0f0a009383448024e1102009380b780fba003f015d000fc18dc003f0ae3000fc0d3c003f) (ReplayFast.packedGroup 1 0x24e0c6e009382938024e0a7a009383128024e0ca60093832e8024e08060093830e8024e0cd2009383198024e0c62009381cb8024e09a6))))
def a4 : List (Nat × Nat) := [(15,0xb883f81e00e406702bc15009104001b80c2029), (16,0x7803901c00cf05402000dc029), (66,0x7803901c00ae05402000dc029), (67,0x2c008003081780aa050), (73,0x17e07803901c00af05402000fe06e03201800bc03e), (93,0x32f83c01c80e0067827c122051)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa58037802960c6e00a581cb80296072a00a580138029615c600a5845a802960d1a00a581a580296088a00a582f380296102e00a5804180296007600a581fe80296101a00a5815580296009e00a583a0802960d1600a5827f81dc200bf096b002fc046c00bf0349002fc229400bf0153002fc052c00bf018f002fc055400bf0157002fc004400bf0603002fc01bc00bf0033002fc0d3400bf0ae3002fc18dc00bf0395002fc112400bf053d002fc273c00bf01db002fc16dc00bf0675002fc10f400bf0441002fc10fc00bf01c7002fc209400bf07ef002fc172c00bf0585002fc19b400bf002f002fc017c014b03730052c061c014b078b0052c1fdc014b00b903a440266029e009981cb80266072a0099801380266116a00998346802660c560099804a80266089a00998227802660a920099830d8026607d2009782de825f2012b062b004ac104c012b0199004ac056c012b0aed05864024e05120a588018c00cc0063000d0018c163c0063096b0018c0044006306030018c01bc00630ae30018c0d3c006306370018c0e5c006304d30018c0e54006304490018c149c0063053d0018c1934006306430018c19ec0063063b0018c12640063094b0018c240c006309c30018c215c006303650018c092c0063060f0018c0e6c006306130018c1854006305fd0018c116c006306010018c0dc4006300310049c2314012706790049c18f4012706470049c1944012706570049c1984012704130049c171c012704150049c23bc0127014f0049c05540127014b0049c24a4012700970049c0a04158100318571800c6069e00318006800c60c6e00318019800c6072e00318269800c6093200318293800c60022003184b5800c6129600318481800c610ae003184e1800c6049600318307800c6073600318309800c60b1e003182fe800c60c02003181b8800c60c2a003181b2800c60c0600318037800c60a7a00318312800c60ca60031832e800c6025e0031848c800c6124a003180a7800c600620093820a8024e0b8e009382098024e0c5a009383308024e0cae009383248024e15ee09288018c18dc006303970018c134c006303950018c11240063000d0018c2b8c0063034f0018c00cc0063058f0018c149c006304990018c00440063096b0018c252c006309030018c215c006309c30018c092c0063060f0018c0e6c006306130018c17f4006309190018c0d94006306150018c1804006303710018c180c0063006f0018c24940063014b0018c053c0063045b0018c0554006300970018c19e4006306390018c186c0063012f0018c0d0c0063037d0018c009c0063034d0018c22d40063068d0018c14f4006306250018c00c4012706570049c196c012706490049c01f4012708e90049c00ac012708170049c2944012704450049c046c012705b70049c10f410490031831b800c6072e00318269800c6072a00318224800c6001a00318571800c6069e00318019800c60b1e00318293800c6093200318008800c612d6003184a5800c612060031842b800c6138600318125800c60c1e003181cd800c60c26003182fe800c61232003181b2800c60c2a00318300800c606e200318301800c600de00318492800c60296003180a7800c608b6003180aa800c6012e0031833c800c60c720031830d800c602a6003180ab800c602f200318097800c6004e0031845a800c60d1a0031829e800c60cc200318315800c60062009383248024e15ee08e88018c25ac006306370018c003400630ae30018c0d3c006300330018c163c006305270018c0e5c006304d30018c1264006300110018c252c006309030018c215c006309c30018c092c0063060f0018c0e6c006306130018c17f4006309190018c18a40063011b0018c04bc006306610018c18ac006304130018c1684006306390018c186c006303430018c1804006303710018c18540063045b0018c0d940063037d0018c180c0063006f0018c0e54006300270018c1d940063034d0018c22d40063068d0018c14f4006306590018c189c0063007d0018c205c006303630018c11140063008b0018c16dc006306750018c23f4006308a30018c10f4006304410018c06c4006308450018c206c006302bf0018c2094006309f90018c0e2c0063073d0018c00c4012708690049c2134012703490049c15c40127068b0049c06240127005103fb400360c6e000d81cb80036072a000d8013800360066000d8008800360c06000d8571800360a4e000d829e800360c4a000d8329800360cba000d8269800360892000d846780036001a009381c48024e003e009384d98024e143e009381278024e07360093830a8024e08b60093830e8024e0cd2009380428024e082a009383198024e0b8e009384a68024e08260093833c8024e0cc20093831e8024e0cae06468042c25ac010b06370042c22d4010b068d0042c1684010b09010042c1a140d1d00218571800860c6e002181cb8008609a6002181ca800860892002184db80086081e0021820080086129a0021854f819e2003f0ae3000fc18dc003f0397000fc134c003f0395000fc1124003f0a7b000fc2b1c003f067904a6400360c6e000d81cb800360932000d8269800360066000d8571800360022000d830180036119e000d82d48003612d6000d8037800360a4e000d83b280036069e000d81ca800360892000d829e80036001a001f80428007e06b2001f85228007e0412001f81b88007e003e00218579800860282002184ce80086149e0021808d80086129a002181cd800860cf20021850f800860c7a002184d9800860c8e0021832b800860c5200218508800860356002183e9800860982002183c1800860362057e800fc0084003f0085000fc0034003f0637000fc2b8c003f0011000fc180c003f08cf000fc0e5c003f0395000fc009c003f0527000fc14f4003f0625000fc194c003f065d000fc0664003f001f0049c100c012706310049c0fec0127040f0049c1874012705c70049c24cc012704130049c198401270093004ac0d94141d) (ReplayFast.packedGroup 3 0x5f832f8017e00be00a581cc80296073600a5810980296042e00a5810c80296017200a581a580296088a00a580528038e0bce00e3840b8038e14e200e384968038e073a00e384658038e007600e381558038e0bb200e384068038e0e8600e380dd8038e037200e381aa8038e063e00e3818e81e120173096b005cc046c017308a5005cc052c01730157005cc163c0173037d005cc18dc01730397005cc0e5401730027005cc0d3401730ae3005cc22d40173068d005cc14f4017305b7005cc19d40173043d005cc11040173043f005cc071c01730825005cc1fbc01730585005cc00bc01730367005cc1a24017307c5005cc18140eb100a580aa80296029e00a580068029612d600a58008802960c06))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5f832e8017e0c5a005f81cb8017e09a6005f81ca8017e0892005f832b8017e0c8e005f831e8017e0cf2005f80188017e116a005f82d08017e0d1e005f83428017e02aa005f80a78017e0686005f81b28017e001a005f82c78017e06fa005f84b58017e0022005f83018017e00de005f83b28017e15c6005f81a78017e0536005f814a8017e0cca) (ReplayFast.packedGroup 1 0x5f80198017e0386005f81ae8017e0cc2005f831b8017e0a4e005f829e8017e0c4a005f832a8017e0ca6))))
def a5 : List (Nat × Nat) := [(6,0x1e00e407002a0100029), (15,0x1e00e407002b80de041), (16,0x3f81e00e407003380de041), (24,0x3fc1e00e405402000dc029), (47,0x70334e05c41e00ee072034419c0bf05d02dc15009b04882000dc05002700bc05200f), (66,0xe060fe07803900de064), (73,0x3f81e00e4070833c17e0ae054027c12206e), (74,0x3a11a742e20e406702000fe06e03201500a003e), (75,0x2aa069425c0e403701680ac04f01f00c005e029), (76,0x69d0d285c41c80ce05702000fe06e02800f8060029), (92,0x38196982e20f607803b81c80e1054029813e09b04b014009203001780a4038010)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4183b4801060b1e004184b5801060c6e004181cb8010609a60041824c801060a4e004180208010e0346004380d38010e0a6a004382bf8010e038a004383da8010e10a60043839e8010e09c60043826e8010e057e0043815e8010e0c16004385418010e0f76004381c1805120083062b0020c2b8c0083034f0020c0dc4008307690020c163c0083096b0020c18dc008305270020c14f4008306250020c194c008303970020c134c008304990020c1834008306650020c0384008303f50020c201c0083078f0020c1dac008305e70020c17fc0083019f0020c1ed4008304b5029a400f60c6e003d81cb800f609a6003d81ca800f60892003d8293800f60a7a003d8019800f60eca003d84b5800f60022003d8301800f600de003d8006800f61206003d8018800f61386003d8049800f6005e003d802f800f60cae003d8323800f60c7a003d833c800f60c72003d830d800f6114a003d8324800f60686003d81b2800f60b1e003d81be800f6069a003d8571800f6069e003d8312800f60ca6003d832e800f60932003d80a0800f60706003d808d800f60086003d8020800f6007a0099804c80296082a00a582e380296082600a58316802960cca00a5857b80296053600a584028029610f600a580548029603fe00a5810080296102e00a583b480296088a00a580d180296034e00a582db802960cea00a5829a802960c3200a5821d80296038a00a58348802960f6a00a58429802960e7a00a581b38029609ba00a5815e802960c1607ba804cc25ac01330141004cc044c0133011b004cc046401330637004cc0e5c01330395004cc009c01330ae3004cc0d3c01330527004cc14f401330625004cc194c013308b5004cc1a34013305a1004cc23ac01330689004cc1a3c013308a3004cc237c013304ff004cc1a14013308b1004cc24640133068b004cc158c0ccd005f82c78017e15c6005f81a78017e0c6e005f81cb8017e0932005f82938017e00be009981b88026610f6009980ff8026604020099804c81da200bf0661002fc104c00bf05c7002fc105400bf05a1002fc2b8c00bf034f002fc25ac00bf0637002fc050400bf08eb002fc046400bf011b002fc237c00bf09190314400be0062002f8019800be001a002f831b800be0022002f84b5800be1206002f84e1800be0126002f81b2800be0c06002f8037800be0a4e002f829e800be0c4a002f8329800be0cba002f80a7800be005e005f820a8017e0b8e005f82098017e0c5a005f83308017e0cae005f83248017e15ee005f84028017e1252005f80158017e048a065a8017c054c005f01510017c052c005f014f0017c00c4005f00330017c0034005f06370017c0044005f096b0017c240c005f09c30017c024c005f06e90017c0d94005f058f0017c180c005f006f0017c0e5c005f03950017c009c005f05270017c134c005f07650017c2b8c005f034f0017c22d4005f068d0017c14f4005f06250017c1264005f04490017c1684005f068f0017c1a14005f005f0017c0dc4005f087b0017c07fc005f01f90017c080c005f02010017c1da4005f033d0017c0264005f06570017c191c005f06490017c18f4005f06790017c18e4005f061b0017c23a4005f0af70017c00bc014b0a670052c0754014b02450052c1ed4014b065b0052c0d14014b04bf0052c127c014b05370052c01f4014b002b0052c1f64014b072d0052c1394014b04e30052c2094014b016f0052c0e0c014b07590344400be067a002f82d0800be0296002f80bc800be0066002f8006800be0b1e002f81be800be12d6002f8008800be0c06002f8037800be0c6e002f81cb800be072a002f8013800be15c6002f81a7800be116a002f8346800be0932002f81ff800be11b2002f846f800be0666002f8160800be0232002f8041800be0e8a002f8412800be06ea002f81a8800be005a002f801780296103600a5830c802960d1200a581c580296034600a58251802960e420758804cc2b8c0133034f004cc25ac01330637004cc0e5c013304d3004cc126401330527004cc19840133062b004cc035c013300db004cc198c01330629004cc068c013301a7004cc14d40133057f004cc0714013302bd039e4017e0062005f831b8017e116a005f82d08017e0d1e005f83428017e02a2005f80aa8017e029e005f80198017e001a005f80088017e12d6005f84818017e1386005f80498017e06ca005f82c78017e0c06005f80378017e072e005f81ca8017e004e005f82938017e09a6005f83b28017e15c6005f81a78017e0a7a005f83128017e0ca6005f832e8017e0d1a005f824c8017e0892005f804c8017e0cc2005f832b8017e0c8e005f83248017e0c7a005f833c8017e0c72005f84528017e0c36005f85938017e15ee005f83168017e00be00a580ea80296048a00a583da802960cb600a581a28029600fa00a58015802960fb200a5840b80296101a00a580b78029602e200a581b180296088a00a581aa80296085e00a58344802960c5e00a5833a802960c2e00a5827f8029609ae00a580d8802960e7a00a583de80296057a06ea802fc18dc00bf096b002fc004400bf0603002fc01bc00bf000d002fc00cc00bf0903002fc270c00bf0365002fc00c400bf0093002fc22d400bf05a1002fc1a3c00bf0685002fc026400bf0661002fc195c00bf0397002fc134c00bf0395002fc112400bf0527002fc14f400bf0647002fc18f400bf0679002fc229400bf0b27002fc2bdc00bf0639002fc186c00bf0649002fc054c00bf014b002fc055400bf014f002fc05e400bf06e9002fc0d0c00bf058f002fc0df400bf0027002fc1d9400bf0ae3002fc0d3c00bf0625002fc194c00bf0499002fc1e6c00bf01c3002fc20e400bf005f0052c21ec014b01f90052c080c014b02010052c299c014b07690052c0ffc014b08d90052c0cf4014b08df0052c0b04014b01190052c020c014b07450052c205c014b08250052c0dd4014b04450052c0d44014b002d0052c206c014b06190052c0e2c014b01a30052c02e40cc9) (ReplayFast.packedGroup 4 0x5b06370016c0034005b00330016c0044005b096b0016c240c005b09c30016c00c4005b058f0016c180c005b006f0016c149c005b03970016c134c005b07650016c2b8c005b034f0016c14f4005b06250016c194c005b04990016c0e54005b04490016c024c005b002f0016c017c005b06570016c191c005b06490016c18f4005b06790016c00f4005b03710016c21ec005b01ff0016c080c005b02010016c1da4005b00410016c2bdc005b08db0016c035c005b00db0016c00b4008704150021c171c008704130021c197c008706650021c068c008701a70021c14d40087057f0021c0714008702bd039e400b615c6002d81a7800b60ed2002d819e800b60c72002d830d800b6114a002d831b800b61386002d81b2800b60b1e002d81cb800b6072a002d8013800b6116a002d8346800b609a6002d824c800b60a4e002d82d0800b60d1e002d8342800b611d2002d8031800b60322002d8021800b60346002d80d3800b60a6a002d830c800b60afe002d8338800b6038a002d801680266087e009983da8026610a60099839e80266104a009982718026609ba0099815e802660706009983058148a008706370021c149c0087053d0021c1894008706530021c1834008706650021c2934008706670021c104c008707eb0021c1fb40087078f0021c1dac008709b90021c13a40087017d03364010615c6004181a78010606e2))
def a6 : List (Nat × Nat) := [(22,0x78039015c0a804882000dc029)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x58480dec13a40b0901bb827381612037304eb02c2406c60f22058480d7c135c0a55019f826b814ca030f04d7037e4054e09ae06fa80a8c135c0df10141826b81bda024b04d7037a4047604da0584808cc09940b09011381338161201f7025f02c2403a609ae06f28073c09c40b0900e382778161201c304d703754036e09ae06e68065c135c0dc500b98189816120153030702c24029e09ae06e08052c135c0dbd0099826b81b72010704d7036d4018e09ea0584802fc13c40b09004d8186816120087031102c2400f6061605848017c0c240b09002d8018800b60066002d8006800b60b1e002d84b5800b60022002d8301800b600de002d831b800b6072e002d81ca800b6004e002d8571800b6069e002d8269800b60892002d8293800b60a7a002d8326800b60c86002d833d800b60c76002d845a800b60d1a002d8481800b61386002d81b2800b6005a002f8462800be11da002f833c800be0c7a002f8323800be0ca2002f832b800be0cc2002f8209800be0b8e002f820a800be0b42002f8347800be0d0a002f8017800f61582003d8315800f611d2003d80a7800f60322003d801e8010e0086004d84ba801361192004d857680136117e004d83f58013611ee004d84dc801360c4e004d80bf80136048a08c28021c1984008704130021c171c008704150021c18dc008703970021c0e54008700270021c2b8c0087034f0021c25ac008708b50021c1a34008701410021c0104008701130021c1624008706890021c198c008704ff0021c158c0d15003d84b5800f6137a003d8314800f6023601408017c18dc005f05270017c14f4005f03970017c134c005f03950017c1124005f00110017c180c005f0ae30017c00b4005f08c50017c19e4005f063d0017c191c005f06570017c1984005f04130017c171c005f04150017c0034005f00330017c25ac005f09030017c270c005f058f0017c01bc005f00270017c1d94005f034f0017c22d4005f068d0017c1264005f002f001ec00f4008702810021c216400870a470021c182c008706630021c0104008700cb0021c0514008703830021c0464008701130021c1a24008702570021c148c008700e70021c0a9c0755004182d08010612d6004180a08010611d60041808c8237a007b0661001ec104c007b05c7001ec1054007b0637001ec270c007b058f001ec0e5c007b0395001ec009c007b0ae3001ec0d3c007b096b001ec22d4007b068d001ec134c007b0499001ec1834007b0629001ec046c007b0141001ec0514007b0371001ec03b4007b00e1001ec0e1c007b0867001ec198c007b003b001ec098c007b051d001ec097c007b0535001ec1a2c007b0585001ec0474007b01c1001ec0eb4007b07b5001ec075414ad003b82c7800ee15c6003b81a7800ee0c6e003b81cb800ee0ade003b83c6800ee0f1e003b8157800ee14de05848017c00c4005f06370017c22d4005f05270017c14f4005f03970017c134c005f03950017c1124005f00110017c180c005f0ae30017c00b4005f08c50017c19e4005f063d0017c191c005f06570017c1984005f04130017c171c005f04150017c1684005f068f0017c1a14005f06510017c181c005f064d0017c190c005f067b0017c23b4005f000d0017c00cc005f096b0017c240c005f09c30017c0d94005f058f0017c01bc005f00270017c1d94005f034f0017c1a34005f04990017c053c005f01550017c063c005f014b0017c0544005f08e90017c15d4005f06230017c0ea4005f002f001dc0a0400770859001dc291c007703a7001dc00ec007b0839001ec1ed4007b0627001ec227c007b0345001ec00ac007b07d9001ec059c007b016f001ec05c4007b080d001ec0eac007b08df001ec1a24007b062f001ec27e4007b0355001ec0a9c007b0333001ec03ec007b04ff001ec135c007b0745001ec1c5c10e9003b8019800ee0b1e003b8571800ee069e003b831b800ee072e003b824c800ee0a4e003b842c800ee0cae003b8330800ee0826003b82e3800ee082a003b82d0800ee06ca003b84b5800ee0022003b8301800ee00de003b8269800ee072a003b8224800ee0a7a003b8326800ee0c86003b833d800ee03aa003b832c800ee0076003d840b800f6088a003d833b800f6099a003d80e3800f60e8a003d8150816120077037d001dc00cc0077034d001dc004400770603001dc2b8c0077096b001dc18dc0077053d001dc029c0077043f001dc020c007705b7001dc237c00770447001dc04940077017f040a400be0752002f831b800be0a4e002f829e800be072e002f8269800be072a002f8224800be0022002f8301800be15c6002f8462800be0cf2002f831e800be0c8e002f8019800be1386002f81b2800be06fa002f84b5800be00de002f81a6800be0932002f81d2800be0236002f8017800ee1072003b8313800ee113e003b8015800ee102e003b8412800ee088a003b821e816da005f096b0017c0e94005f011b0017c188c005f06370017c149c005f053d0017c0e5c005f04d30017c0e54005f04490017c0044005f06030017c2b8c005f08c50017c19e4005f063d0017c191c005f00330017c270c005f03650017c01bc005f064d0017c190c005f067b0017c1264005f01d50017c075c005f06590017c00bc0077003b001ec12e4007b01c5001ec071c007b0673001ec14d4007b0585001ec10f4007b043f001ec0964007b0825001ec0d440f01003b8311800ee12d6003b8301800ee00de003b8571800ee069e003b831b800ee072e003b8269800ee072a003b8224800ee0a4e003b829e800ee0c9a003b8321800ee0cf6003b82f3800ee0cee003b8222800ee102e003b81af800ee0106003b82ec80eaa005f06370017c0e5c005f04d30017c0e54005f04490017c149c005f053d0017c1934005f06430017c19ec005f0ae30017c0044005f06030017c23b4005f096b0017c01bc005f04990017c0cf4005f07770017c1dec005f04970017c12e4005f06170017c19dc005f004d0017c1114005f080d0017c00ec102d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x2b1826b81aaa055f04d7035040ab609ae06a48154c135c0cd502a7826b819b2054304d70362409c609ae06ac8137c135c0d51026d826b81a9a04d704d7041f409a60b3e05848133c135c10e9026584388161204c7089702c24097e09ae089a812cc165c0b09024f82df81612049b082f02c24092e0ae605848124c21bc0b090245826b81b5a048704d702ac408a60a8e0584810dc150c0b09021982c581612042f04f702c24084e09e6058480e7c073c0b0901cb80e581612042304f902c24083606ee05848104c135c0da901d380e98161203a301d102c24071e038e05848101c09ac0b09020181598161203ff02b702c2407e60562058480eac0abc0b0901cd815a81612038702b902c24070609da) (ReplayFast.packedGroup 2 0x30d822580c360732030d822480c36072a061e8185c10640617041b02b840c2609aa030981cd80c2609a6030981cb81882060f04d50183c0e6c060f04d30183c0e5c0c3d02f1826b829da05c304d704d740b0613120584815fc269c0b0902b9826b81aca056f04d7035840ad609ae06ae8159c135c0d45))))
def a7 : List (Nat × Nat) := [(22,0x3c01c80ae05402000dc029), (23,0x7e83ec1d60d6), (29,0x1e00ec070834019e0cd065031013e08e), (30,0x7e83ec1ac0bb), (32,0x1c0c2e010107803901c20800370140060029), (33,0x7f83ec1ac0bb), (38,0x7f83ec1d60d6), (47,0x3ec1be0d6), (49,0x3ec1ac0cb), (65,0xfe07e03ec1d40d7), (76,0xfe07d83a81ae0ba), (82,0xfc07d83a81ae0ba), (83,0xfe07e03ec1ae0ba), (84,0x7f83f41f60d6), (92,0x7d83ac1ac0bb), (101,0xfc06e835c19809c), (109,0xe006e835c19809c), (112,0xea06b83381980cb), (113,0x37c1ac0cb), (115,0x75835819608b), (116,0xd7067033019608a), (125,0x6b033c19a0cb), (137,0x6b033419608b), (140,0x75835819a0cb), (142,0x6b033c19608b), (146,0xea06b833819608a), (160,0xea06b833019608a), (168,0xfc07003741ae0cc), (169,0xd705d027813809b), (195,0xfc07003741ae09c), (207,0xd704f027013608a), (215,0xd705d027013608a), (216,0x1f40de06e035819409a), (220,0x3ec1ba0d6), (221,0x37c1ba0d6), (222,0x3741ac0cb), (224,0x3741ac09b), (225,0x7e83741ac09d), (227,0x6b027c13a09b), (229,0x6b02ec13a09b), (230,0x7e83741ac0cd), (231,0x6b027c13608b), (232,0x6b02ec13e09b), (233,0x6b02ec13608b), (234,0x7083741ac0cd), (252,0x7e83841ba0d6), (255,0x6e835819a09d), (256,0x7083741ac09d), (257,0x75835819e0cb), (260,0x6b827813608d), (262,0x1ac05b), (264,0x3ec1ac09b), (265,0x37c1ac09b), (267,0x35819609b), (268,0x10007083781ac0d006082d0130084), (269,0x4001fe0f107583781ac0be), (276,0x2000fb07083581a00a0), (289,0x6b83301960ab), (290,0x6b83381960ab), (292,0xff07e83c41d60d606582ec16607c), (293,0x3841ac0ac04c820408202c), (294,0x3fc1fa0f4070835817807c), (295,0x2000ff07b03b81ac0be), (300,0x1b307f83e01dc0e606f035817c0bb), (303,0x2000fc07883b01d20e106f03601ae0ca06202c415a0a5), (305,0x7e83e41b80d906b03041780b905a02cc14407c), (306,0xfc07d03781ac0ca05e82e81680ac), (307,0xfc07603741ae0cc05802b415405c), (308,0x2000e106b034014009b), (309,0x3b81d40de06b833c11c087), (310,0x88835c0f405e02e016c09401a), (311,0x97835c0f405e02e016c09401a), (312,0xb8835c0f405e02e016c09401a), (336,0x75035c0f406e03601ac0bc05c02d812805401a), (339,0x358835c0b4054), (340,0x3771b141ae05a), (342,0x8f835c0f405e02e016c09401a), (343,0xb0835c0f405e02e016c09401a), (344,0xbe835c0f405e02e016c09401a), (345,0xa6835c0f405e02e016c09401a), (346,0xbf835c0f405e02e016c09401a), (347,0x9d835c0f405e02e016c09401a), (348,0xa7835c0f405e02e016c09401a), (351,0x34a0ec07203841b80d6067833412208d), (352,0x3e81c20de06b033419409a), (368,0xfe07e03ec1de0d7), (376,0x7603a81ae0cc06582f01600ad), (387,0x146040), (388,0x1800a3), (389,0xaa8023), (390,0x80023)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7381d7801ce0762007381a7801ce1616007382f2801ce105600738340801ce0c3e007381dc801ce0c86007381cc801ce0736007380398076e0c9601db82d681932017f036b005fc0db4017f07ef005fc0424017f00bf00edc1f9403b7082300edc0de403b7033f00edc10ac03b705f300edc1e1c03b7060d00edc0dfc0d9d003f82e2800fe075e003f81d8800fe072a003f818e800fe124e003f8321800fe0fc6003f8340800fe020a003f8084800fe0c72003f830d800fe10fe003f80ed800fe000a003f801f81fba03b7052700edc0ec403b703af00edc19f403b7063d00edc14f403b7064700edc195c03b7066100edc104c03b705c700edc105403b7039700edc0e7c03b705bb00edc20dc03b705a500edc0e5403b7038900edc0f1c03b7068d00edc0ecc03b7092300edc156c03b7006b00edc00a403b7084900edc180c03b7068b00edc0e0403b7013700edc0f3403b7004d00edc0cbc03b705db00edc090403b707b100edc1d4403b702cb00edc25640e0d01d981b880766076201d981d7807660cfa01d9814980766051a01d9831b80766077a01d982dd80766015601d9854f8200a03af022f00ebc08c403af057f00ebc15ec03af01a503d04068e0a4601a383dc8068e093601a380d181862004705af0011c188c004703cf0011c0f4400470b0b0011c008c03af067900ebc187c03af063d00ebc193c03af011f00ebc16b40ca101c5819381cda035b028300d6c217c035b01bf00d6c1e24035b07bf00d6c06b4038b053500e2c0984038b00fb00e2c136c038b04a500e2c1274038b056900e2c1d64038b0865029f406fe050601bf8253806fe04f201bf812a806fe04ae01bf829a806fe0b6601bf8258806fe095601bf83b6806fe0f1e01bf80dc806fe04a601bf83db814fa035b028300d6c217c035b078900d6c1efc035b053500d6c0984035b049d00d6c15a40f7101558035828d2029705b9042e40076097a001d825d800760cea001d821a819c20037001b000ec00740b99011f81cd8047e0732011f83048047e00e60abe808dc19240237064f008dc0c4c0237063d033c40096004a07668045c0dbc0117040b0045c0f84011706850045c1044011703ed0045c18740117068f0045c2334011708bb0045c04d40117013b0045c19a4011706350045c23d4011703950045c0e5c011700270341401f6097a007d842d801f60b52007d829c801f609c2007d80df801f60376007d829a801f6035a073c8037c04a400df012701fc401460c6e005181cb801460a4e0051830780146073600518309801460a0a0051824c8014615c6005181a780146061200518301801460972005182648014600a2006f829a801be038a006f845e801be0e62006f8455801be0686006f8444801be0f06006f814d81bba00a306370028c149c00a303970028c0c2400a3060f0028c0e6c00a306130028c141400a307650028c132c00a304c90028c1e1400a30ae30028c0d3c00a306030028c014400df006f003ec1df400fb0731003ec075c00fb01d9003ec071c00fb007d0045c15e4011702f50045c0224011707b30045c0cac011703010045c233c011707c50045c128c0f050089828a8029200fb0319003ec0c5c00fb02d7003ec1ecc00fb02fd029f401be099a006f8264801be0c6e006f81cb801be0a0a006f8571801be069e006f8293801be06a2006f8250801be0f06006f8467801be117a006f82c0801be1296006f82fe801be038e006f8395801be0e86006f817e801be0546006f83d9801be062e05788028c18dc00a305270028c0e5c00a303090028c183c00a3039b0028c184c00a305050028c1d9400a304cb0028c132400a307850028c133400a30ae30028c0d3c00a306030028c1e6c00a3079f0028c1df400a301d90028c071c00a304a10028c29d400a301e10028c1e0c00a3053f0028c233c00a302d70028c145c00a302d90028c15e400a309b10028c1f0400a302a30028c1e5c00a30a9503a1400c60c6e003181cb800c6072a00318013800c6063600318329800c60cba003181a9800c600660031824c800c609a600318016800c60b2600318006800c61272003181cd800c60c2a0031822d800c60c3a00318334800c60d0600318309800c6133200318123800c606ca003184b5800c6002200318301800c600de00318293800c610fa00318224800c615c6003181a7800c60a7a003181a1800c61112003181b8800c605120031814a800c6053600318492800c602ae003180aa800c6029600318018801460b420051820a801460b8e00518209801460c5a00518330801460cbe00518332801460cae0051832d801460caa0051808d801460c8e0051803e801460c7a0051840b801460cf200518044801460c72005182e6801460c360051821e80146088200518412801460fde0051824180146084a00518055801460d0e00518471801460ae2005184f28014609fe0051808f801460186005180288022e031206be8018c25ac006306370018c0d4c006300330018c0e5c006304990018c134c0063002d0018c164c0063000d0018c24e40063039b0018c184c00630ae30018c0d3c006305270018c0d0c006308890018c0dc4006306150018c0044006306030018c01bc0063029b0018c24940063018f0018c0554006301790018c0a54006302890018c116c006309990018c091c006303650018c21f40063037d0018c0d34006300310045c0c6c011706530045c22d40117068d0045c0e54011700270045c14f40117068f0045c1a14011700950045c19840117065f0045c19940117065b0045c1954011701db0045c046c0117007d0045c16dc011708170045c11040117008b01aec231c06bb0167040d40d26092a034981cc80d26116a062081a2c1254068b039901a2c22d40c3d0333822980cce080a03338228827e2063f031d018fc190c063f0395018fc1124063f0397018fc134c0cf5031d829380c760a7a064c818dc149c0637053d031240c4e08720313821b817320623044b0188c0e64062304490188c0e540c41) (ReplayFast.packedGroup 4 0xdb03890036c16ec00db05270036c0e7c00db03970036c171400db03530036c00cc00db08310036c169400db03b10036c0ebc00db067d0036c178400db03950036c009c00db00730036c195c00db06610036c104c00db05c70036c105400db03c70036c1a3400db02e90036c0bac00db05670036c0b5400db01fd0036c143400db068b0036c04c400db01350036c0f3400db03b70036c09040ea5006b8036801ae00d60922809ec0a4c0bf5012d831c804b60c36012d8293804b6072e012d81a1804b606b6012d8418804b610fe012d845e8180a025703b10095c0ebc0257067f0095c18e4025705310095c152c025706810095c10e40257064d0321402fe068600bf8039802fe075e00bf81d8802fe161600bf82f2802fe124e00bf8340802fe0c3e00bf8321802fe023e00bf82d68193200e703b10039c0ebc00e7067d0039c18f400e7064b0039c190c00e706810039c0c4c00e7001d0323400fe0686003f81b9800fe041a003f81b6800fe06e2003f82e2800fe078e003f81d7800fe03b2003f81e2800fe00e2003f8147800fe04ea003f81de800fe01de003f8055800fe1006003f8413800fe091a003f801f801ce0c6a00738173801ce05ca0073809f801ce027a00738096801ce0256007381e6801ce017e00738002801ce0002007381d9801ce00e601e183f18078603b601e1808280786085607dc80edc1b1c0f0d))
def a8 : List (Nat × Nat) := [(13,0x2d3010404201f), (14,0xb4c0b5), (17,0x3480ae048018405c021), (18,0x2d01580a8052828805a029), (24,0x1e00e404882000dc029), (31,0x5381a20cd05782780bc057027807802200e), (40,0x7803b81800bf05d02d81600aa054027413608e), (53,0x5d10d28104062011), (54,0x1a5080034018209e037813c05201e), (55,0xfc06601c40da02d), (57,0x188813c01e), (62,0x17c0bc05b828814009f04e8268122084), (68,0xfc07d83b41ae0ba), (69,0x1a6c1fc0ae05401f80de04f), (95,0x9e030808403c011), (141,0xc440b4057028805c022), (143,0x188c366035), (149,0x2bf827803c018), (150,0x2d306942200f107202c413c084028012402200e), (158,0x2000f107703901c20cd0580288108070), (165,0x3b81bc0cf0648288122084), (170,0xba01a5088027812005002080b4040011), (209,0x2aa03a01b00d00648318122006), (214,0x7883b81bc0cf0668324144084), (223,0xf1077033c19a0c9063828811e084), (226,0x3fc1fa0fa07a03c41d80dc), (235,0xd006082f41600ad0548244118084), (237,0x1a80b404c0258088014006), (392,0x180023), (393,0xb4c035), (397,0xc401a5), (398,0xbf61a5), (399,0xb521a5), (409,0xd62073), (418,0xe6040), (420,0x180073)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ba80c1c14a40307030f00c1c1d44030704df0383405ce0a7e017382ab805ce01fa01738307805ce02d2017383a8805ce09be0173810a805ce01c601738392805ce0e6a017383d5805ce0ace017380fd81eda02d3005f00b4c145402d3032300b4c138402d302eb00b4c097402d3077500b4c07c402d301e903a6403f60f6200fd82f5803f6061e060e800cc0cbc00330557000cc149c00330583000cc241400330907000cc257c0033039b000cc15e40c25000981db80026070600098197800260b760009829380026073e000981cb800261062000981d8800260aae000982d280026075e0009818e800260c8600098340800260c720009830d80026072a00098039800260cae00098330800260826000982e380026082a000982d080026078e00098346800260cfa000981b280026047a0009811c800260e1e000981dc800260776000981cd800260c260009830a8002608ee0009834480026006a000980048006606a60019816580066059a00198491800661142001982bc80066077a001980228006602d2001982b28006606e20019800c803f6078200fd8145803f6050e00fd8311803f6157600fd81e2803f6017e00fd8033803f610fe00fd80308204200330aa5000cc04ec003300ad000cc1ad40ff1000981db80026047a000981dc800260b76000981e3800260d1a00098039800260cae00098330800260826000982e380026082a000981ca800260a4e000983878002607360009830a8002608ee0009834480026006a00098309800260472000981dd8002607060009819780026073e000981cb800261062000981d8800260aae000982d2800260a7e000982d080026075e0009833e800260786000981d9800260bc2000982f78002606e20009812e80026077a000983ba80026071a000981818002605fe00098463800260012001983d98006606f6001982c18006607820019852a8006600da001980568006610060019835d8006602e6001984fc800660c5e001980c180062001305270004c1c3c0013039b0004c184c001300730004c195c001306610004c104c001305c70004c1054001305a10004c18540013038d0004c231c001303b10004c16ec0013039f0004c0e5c001308310004c1694001305ef0004c0dc4001302390004c0eec001303b70004c0ebc0013031d0004c190c001306810004c18e40013061b0004c1714001303c30004c0e3c0013004d0004c0a9c001300190004c0f040013028b0004c09f4001302870004c188c00130abb0004c0efc001303c50004c02fc001300690004c03fc0013087f0004c0414001307e70004c14b4001304710004c03d4001305cd0004c0d2c001300910004c00240d3100198293800660e1e001981cd800660c2600198039800660cae00198330800660826001982e380066082a001982d0800660c2a001981c680066118e001981d8800660b76001981cf80066072e00198418800660b4a001982f78006606e2001981ca8006608ee0019811c8006606ca001981db80066065e001981d780066063a00198321800660d020019831c800660c36001981e3800660d1a001982e28006607860019803680066154a0019800c803f6069e00fd82bd803f60afa00fd8311803f6078a00fd8034803f611e608e8800cc01b400330073000cc195c00330661000cc104c003303c3000cc0a9c00330371000cc0eec003305bb000cc149c0033039f000cc0e5c00330831000cc1544003303b1000cc0ebc0033031d000cc190c00330681000cc18e40033061b000cc1c9c00330231000cc179c00330675000cc0d1c00330947000cc03f40033001900f0c0e8403c3029700f0c0a7c03c3084f00f0c0efc03c303c500f0c186403c300c100f0c23c403c302b9029d40766076201d982dd807660aae01d9829f8076603b201e183a78078605ea021a80ecc16ec03b3007300ecc195c03b3066100ecc104c03b305c700ecc105403b305a100ecc0e3403b30ac500ecc0e0c03b303b100ecc14fc03b305c500ecc0f0c03b3037b00ecc160403b3080300ecc0f1403b3010d00ecc1aec03b3038b00ecc05cc03b3075100ecc27e403b3030f00ecc03e403b303bb00ecc1f9c03b3054500ecc0d3c03b3061300ecc0c0c0f25013f82a8804fe047a013f82f5804fe12c2013f810f804fe05ee013f84b2804fe12ce0724809ac0e34026b0551009ac14fc026b0397009ac0904026b01f7009ac2504026b0ac5009ac1d4c026b0391009ac0d44026b04a5009ac1cbc026b05eb009ac256c12c9006d82dd801b60a4e006d81cf801b6072e006d82e2801b606a6006d8019801b61062006d82d2801b60762006d81d7801b60cfa006d82f0801b6072a006d8013801b60aa2006d8039801b60cae006d8330801b60826006d82e3801b6082a006d82d0801b6078e006d8346801b60712006d8098801b6079a006d8197801b600da0135809a804fe0a7e013f82e0804fe0d12013f812e804fe0276013f823f804fe0eea013f81db804fe071a013f8120804fe03ee013f8562804fe1282013f83a9804fe0722013f8252804fe0e5e013f82f5804fe12b60964809ac1714026b0353009ac00cc026b03c7009ac1a34026b0073009ac195c026b0661009ac104c026b05c7009ac1054026b05bb009ac0e54026b0397009ac009c026b0131009ac0f34026b032f009ac01b4026b0389009ac0dbc026b0527009ac0e7c026b0831009ac1694026b03b1009ac0ebc026b067d009ac1784026b0551009ac13fc026b068b009ac04d4027f03b7009fc2a6c027f0241009fc2554027f0137009fc0bbc027f0851009fc09d4027f0205009fc07f4027f0761009fc1c8c027f0753009fc282c027f0a75009fc144c027f092f009fc093c027f04d903a7404de04820137827f804de065e013782a8804de0a4e013781cb804de05c601378286804de058601378285804de0ea601378127804de0ea2013780fa804de03f601378052804de0e4601378392804de153a0137826181c6a02630131009bc04dc027f068b009fc13fc0d11) (ReplayFast.packedGroup 3 0x3c1009dc0cbc02770aaf009dc0edc02770527009dc0e7c02770397009dc20c402770557009dc169402770551009dc0ebc0277031d009dc190c02770681009dc01cc02770657009dc198402770413009dc171c02770415009dc1684027703c7009dc1a34027705c5009dc0f0c027708a1009dc05a402770577009dc15e40277015f009dc170c027709b5009dc257c02770689009dc0dc40277025d009dc0f140277037b009dc04ec03c303bd00f0c1dd403c300ad00f0c07c403c3080300f0c1e4c03c3010d00f0c0d3c1525016982ab805a60b4a0169829f805a60a4e016981cb805a60c26016981cd805a601fa016980c1805a60c1e016980b9805a602d201e18168807860ea201e1839b8078609be))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x982e380026082a000981e3800260d1a000981d7800260cfa000981db800260012013b8557804ee0032013b81e0804ee0276015f81648057e0596015f809f8057e077a015f81d98057e0bc2015f81dc8057e004e015f80158057e00da015f82b38057e0d12015f81758057e015a015f81b880762027703b1009dc16ec02770009009dc00640277) (ReplayFast.packedGroup 1 0x26065e000982dd800260a4e000981cf80026072e00098418800260762000982ab800260b4a000982a880026072a00098039800260cae00098330800260826))))
def a9 : List (Nat × Nat) := [(4,0x1a507f83c41d20e606082b813c01e), (12,0xd283fc1e20e4067830417c0a2), (54,0x69418209e037813c05201e), (126,0x2000ff07703ac1c80de05f02d01660a2), (152,0x1d08e060e403f81bc0c804f), (154,0xe821a508003fc1f20ee07303901820b005782b41500a2), (155,0x1a507f83c41dc0e907383901a20c105802bc15a0a8), (159,0x34a10007f83e41dc0e406082dc1600a2), (180,0x1a508003fc1f00f407883a41cc0e405f02c0144040), (185,0x10007f83f01f00f107483981c80be05d02d01660b005282880e0040), (193,0x36610007f83e01dc0eb073037c17c0bb)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15f81cf8057e06e2015f85368057e0c46015f80388057e0026015f82c88057e0276015f841a8057e131a015f83098057e1142015f81e58057e024e015f80a28057e021e015f84c88057e1092015f855f8057e0092015f804782022026b05c5009ac00cc026b0353009ac2aac026b03b7009ac01cc026b0657009ac1984026b0413009ac171c026b0415009ac0e54026b0397009ac0ec4026b03af009ac19f4026b0923009ac00a4026b05bb009ac041c026b0085009ac0f34026b0365009ac25ac026b031d009ac190c026b0681009ac18e4026b061b009ac0f1c026b068d009ac0f0c026b039f009ac0f04026b0a55009ac294c026b08b9009ac033c026b0191009ac2c34026b090d009ac2a04026b020f05214041e06ca010781d88041e075e0107833e8041e0b8a010780198041e06a6010784918041e12d6010782dd8041e0a4e010780398041e0cae010783308041e0826010782e38041e082a010781288041e047a010781208041e0472010783878041e07720107853d8041e1556010781dd8041e0736010783098041e020e013580a7804d6144e0135809d804d60b06013582c082432020f03b70083c0ec4020f03af0083c19f4020f05c50083c00cc020f03530083c248c020f00450083c2aac020f05bb0083c29ec020f03950083c0e5c020f00290083c25ac020f031d0083c190c020f06810083c18e4020f061b0083c01cc020f06570083c1984020f04130083c171c020f04150083c0f1c020f068d0083c0e7c020f0b110083c2034020f08470083c2954020f0b170083c0d44020f04230083c1a24020f055d0083c083c020f06190083c041c026b025b009ac0bcc026b02c703ac4041e00e60107832b8041e0cc2010782098041e0b8e0107820a8041e0b42010784508041e0b8a010780198041e06a6010785558041e0762010781d78041e0cfa010784918041e15c6010781a78041e0b760107853d8041e12d6010781db8041e0aa20107818e8041e0c86010783408041e0c720107830d8041e0a4e010781cb8041e073e010784158041e07720107801a8041e06ca0107811c8041e0e1e010781dd8041e0736010780228041e0c2601078083804d602760135846b804d602b2013580a7804d6162201358406804d6152e013581a0804d614aa0135858b804d606a201358211804d615ba013582b8804d60c32013581df804d61086013580d0804d6088e0135809a8057e068e05cc809dc2b8c0277034f009dc25ac02770371009dc24fc02770071009dc29b41219013581db804d60762013581d7804d60cfa013582e2804d60066013581a9804d6124601358022804d60772013581ca804d6072e01358014804d61556013582dd804d614f6013584b5804d6063a01358321804d60d020135831c804d60c3601358293804d600e60135832b804d60cc201358209804d60b8e0135820a804d6078e01358346804d6073e01358588804d6101a01358423804d606820135852a804d6084601358424804d60d120135830c804d6070a0135812d804d604d60135838181e02020f03950083c0e5c020f03b10083c0ebc020f067d0083c1714020f00330083c0d4c020f09230083c00a4020f0aab0083c16ec020f0a7b0083c25ac020f03b70083c01cc020f06570083c1984020f04130083c171c020f04150083c160c020f05810083c2954020f090d0083c22b4020f014f046b400d60aa200358293800d60f2600358391800d6130200358110800d60736003582bf800d60c2600358119815e2001303b10004c16ec0013053f0004c0e140013031d0004c149c001303970004c01cc001306570004c1984001304130004c171c001304150004c0f1c0013068d0004c0ebc0013067d0004c0e7c001305a50004c155c001308310004c0cbc00130009001ac0ba4006b02ef001ac1704006b0371001ac0b44006b0517001ac1454006b0519001ac18fc006b0765001ac173c006b0849001ac04d4006b03b7001ac00d4020f05790083c184c020f039b0083c1c3c020f00fd0083c04ec020f01830083c08740c1d003581db800d60796003581d8800d60b76003582ab800d60b4a00358197800d60a4e003581cf800d6072e00358418800d605d200358177800d604ea003581df800d60eca003581d7800d60cfa0035818e800d60c7e003581c3800d606e2003582a8800d60c8600358340800d60c7200358111800d6027e003581dc800d6006a0107809d8041e06ca0107811c8041e0776010780228041e011e010780838057e0f66015f817a8057e04ca015f83938057e0af6015f83118057e157608908083c0d94020f03b70083c1714020f037b0083c160c020f03250083c1604020f03c10083c2954020f05c90083c0f14020f056b0083c0dd4020f00ff0083c1fe4020f010703f2404ee065e013b82dd804ee0a4e013b81cf804ee072e013b8418804ee0762013b82ab804ee0aa2013b81d7804ee063a013b8321804ee0d02013b831c804ee0c36013b8039804ee0cae013b8330804ee0826013b82e2804ee0786013b800c804ee0f62013b83c9804ee0782013b82c0804ee069e013b82bd804ee0ad6013b81e2804ee0c46013b80338286a026b0551009ac149c026b0397009ac0904026b077f009ac1ec4026b0751009ac1d4c026b0887009ac137c026b01e5009ac1c1c026b0725009ac1cd4026b096903d540026065e000982dd800260a4e000981cf80026072e00098418800260762000982ab800260b4a000982a8800260a7e000981d780026063a00098321800260d020009831c8002600e60009832b800260cc200098209800260b8e0009820a800260b420009833e800260b8a000981e18002600120135854d804d60482013584ee804d612aa013581e2804d6078201358311804d6163201358585804d611e20135806e804d6026a013b8450804ee02d2013b8549804ee0af2013b8086804ee0b86013b84af804ee060a013b812e804ee0ec2013b83a8804ee007e013b826f818ba026b032f009ac155c026b02cb009ac04d40bc1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x1358209804d60b8e0135820a804d6072a013581cb804d60762013581d7804d60cfa013582e2804d60066013581a9804d6124601358014804d60b7601358083804d6010a013581e6804d606ca01358571804d6069e013584b5804d60aa20135818e804d60c8601358340804d60c720135830d804d6082e013581e3804d60786013581cf804d6076e01358555804d6026a015f80af80766117201d9858b80766041e01d984a48076614da01d981e28076606e201d9813f8076615d601d9851280766077e01d9809480766028601d980cc807660fda01d983f580766143201d985158076613f201d9823081f9202bf05c500afc00cc02bf035300afc2aac02bf007300afc195c02bf066100afc104c02bf05c700afc105402bf039500afc0e5c02bf03b100afc0ebc02bf067d00afc248c02bf002900afc16ec02bf010700afc021402bf03cd00afc0d9402bf0ae300afc0d3c02bf096b00afc0f0c02bf014f00afc064402bf015f00ecc050c03b30a2100ecc049c03b3037b00ecc27ec03b30a2d01e24057e0322015f80a78057e00ca015f809a8057e0b8a015f80198057e06a6015f85558057e076e015f80398057e0cae015f83308057e0826015f82e38057e082a015f81ca8057e072e015f81d88057e075e015f833e8057e1246015f80148057e0b76015f80838057e010a015f81e68057e06ca015f85718057e12d6015f818e8057e0c86015f83408057e0c72015f82938057e0b42015f81e38057e0d1a) (ReplayFast.packedGroup 0 0x4d600e60135832b804d60cc2))))
def a10 : List (Nat × Nat) := [(4,0x6941fe0f1073030413c01e), (26,0x34a10007c03901820be05802a4140084), (131,0x6941fe0f006082fc13c01e), (154,0x6941e00c105f82b813c01e), (157,0x69d0d283d41e00e406f030413c051)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x44100cdc055c0fdd019381b88064e0762019381d78064e0cfa019384d18064e0742019381ad8064e0b8a019380198064e06a60193814a8064e0536019381df8064e134a03bc80b0c171402c3003300b0c0d4c02c30aab00b0c041c02c305bb00b0c0d6c02c303b100b0c0ebc02c3067d00b0c268c02c303a100b0c254c02c303cd00b0c01cc02c3065700b0c198402c3041300b0c0f0c02c309dd00b0c0f0402c3099f00b0c2b8c02c3034f00b0c264c02c3037100b0c0e5402c3039700b0c248c02c3002900b0c25ac02c3055100b0c171c02c3041500b0c168402c30af500b0c17d402c3016100c9c25fc0327029b00c9c22840327011701de405860786016182e280586078e016183468058600e60161832b805860cc201618209805860b76016181ca80586072e016181d880586075e0161833e805860066016181a98058612460161801480586020e016185558058613ba016181e08058606b6016184d1805860742016184a980586079a0161857180586069e016184c98058606e2016180c58058612d6016184cf8058615ea016182fa805860706016184d980586073e016182908058600aa016180298058600ae0161802c805860ab6016182a8805860a7a01618293805860b8e0161820a805860b42016180d5805860f060161809a80586036e016181dc80586077e016183bc805860c16016180ec8058606d201618309805860736016184c0805860336016180ce8058613ea016183eb8058602ce016180878058602c20193845f8064e1092019383848064e032601dd806181f7a033b03c500cec0f34033b007300cec195c033b066100cec104c033b03c300cec0f04033b099f00cec1714033b003300cec0e44033b00ff00cec2804033b071d00cec0a9c033b09f900cec088c033b09eb00cec281c0fc9019b81ad8066e020e019b85718066e069e019b82e28066e0066019b81d88066e073e019b82dd8066e06a6019b85558066e075e019b833e8066e1246019b81ca8066e00a6019b84d18066e0742019b84b58066e1326019b81b88066e00e6019b832b8066e0cc2019b82098066e12a6019b81e68066e0786019b84ee8066e0782019b84cf8066e072e019b80148066e15ea019b82fa8066e0706019b82938066e0aa2019b82ad8066e0356019b80ec8066e0c26019b81cd8066e1302019b82908066e0f06019b80db8066e077e019b809a8066e0772019b81e28066e078e019b83468066e0316019b802a8066e00b2019b818e8066e0c86019b83408066e0336019d81e58067601fe082080c5c267c0317018b00cec06741619019b81a78066e0aa2019b82e38066e082a019b82d08066e0722019b811a8066e13ea019b83ca8066e02ce019b81af8066e0442019b845f8066e0ce2019b80cd807760882081c80ecc2b8c03b3034f00ecc149c03b301d900eec185403bb058700eec232c03bb098101cd406ae0a4201ab8571806ae069e01ab80d580776034201dd80d28077603ce01dd80f7807760a6a01dd82bf807760a5e01dd83c9807760f2a01dd825b80776046a01dd82688280a03b309b300ecc254c03b3052100ecc156c03b30ae300ecc0d3c03b3055100ecc149c03b3039700ecc0e5403b3078300ecc04d403b3083b00ecc057c03b3022300ecc079403b3022100ecc15e403b3003500ecc14bc03b3057f00ecc08cc03b3031500ecc147c03b304af00ecc132403b307a503b14057e0f26015f83a58057e0f2a015f83e58057e040e015f80ee8057e046a015f82678057e0a7e015f829a8057e0f56015f828d8057e095a0728809ac08741269010781ca8041e072e010781d88041e075e0107833e8041e0b8a010780198041e06a6010784918041e0052010785718041e069e010784b58041e0b76010782938041e00e60107832b8041e0cc2010782098041e0b8e0107820a8041e0b42010781e38041e0786010781b28041e020e013581e6804d6010a0135809a8057e046e015f836c8057e0baa015f811d8057e0776015f81cd8057e0772015f83098057e0c2a015f80ec8057e02be01f584d1807d600b201f58029807d600aa01f581d0807d6132601f580f0807d6078a01f58575807d6145201f580ce807d6033201f582fa807d603ea01fb8142807ee04fe01fb81de807ee077e01fb808b807ee144608c680fac25ac03eb03b100fac0ebc03eb067d00fac171403eb003300fac0d4c03eb092300fac066403eb05f500fac065403eb019d00fac0f1403eb055b00fac16ec03eb007300fac195c03eb066100fac104c03eb05c700fac105403eb05a100fac0f1c03eb068d00fac0f0c03eb039f00fac0f0403eb01e900fac0efc03eb029100fac0ef403eb011700fac231c03eb0a0500fac280413f101e980ce807a60a4e01e981cb807a60b4201e98511807a6118e01e98087807a6109201e981c2807a6030a01e9806181b0203c30ae300f0c0d3c03c3094900f0c0a5403c3029b051d407660a4e01d9809a807660db201d981cd807660c2601d982dd80766076201d982ea8076615c601d981a78076612d601d98039807660cae01d983308076606e201d9809d80766132601d98038807660b220a8080afc185402bf061300afc0e5402bf039700afc0ec402bf03af00afc19f402bf05c500afc00cc02bf035300afc248c02bf002900afc2b8c02bf034f00afc25ac02bf031d00afc190c02bf068100afc18e402bf05bb00afc149c02bf007300afc195c02bf066100afc104c02bf05c700afc105402bf05a100afc0f1c02bf068d00afc0f0c02bf039f00afc289c02bf017900afc056402bf015700afc066402bf009500afc28a402bf056100afc16c402bf037b00afc27ec02bf09c100afc0f1402bf094900afc0a0402bf027b00afc188c02bf03bd00afc0efc02bf0a2f00afc27e402bf046500afc117402bf046300afc1ffc02bf017f00afc061402bf03cb00afc231c02bf068b00afc212402bf08d100afc045c02bf04ff00afc1adc02bf07ef00afc206c02bf077300afc0d4402bf033d00afc0d7c0e95) (ReplayFast.packedGroup 4 0xf705c5003dc00cc00f70353003dc2aac00f70107003dc16ec00f7035b003dc0ec400f703af003dc19f400f709a3003dc0e8400f70953003dc0f3400f70161003dc0e7c00f70521003dc066c00f701a9003dc04d400f703b9003dc01ec01e30ae30078c0d3c01e309930078c0a4401e303bf0078c277401e303c10078c064c01e303c50078c01cc01e306570078c198401e304130078c0f0c01e3099f0078c0dc401e309b30078c248c01e303950078c015c01e300590078c25ac01e3031d0078c190c01e306810078c171c01e304150078c168401e301470078c05e401e3015d0078c056401e301990078c204c01e3054f0078c0a9c01e309f90078c068401e307e50078c03c403bb09eb00eec0b3c079101a181a780686088e01a1807f806860b9a01a18435827d2033705bb00cdc041c0337035b00cdc2b8c0337034f00cdc17140337003300cdc0d4c03370aab00cdc0ec4033703af00cdc19f4033709a300cdc0e840337099300cdc2774033703c100cdc254c033703cd00cdc064c0337037100cdc0e7c0337052100cdc248c0337039500cdc01640337055b00cdc25ac0337055100cdc0c740337064300cdc1a040337063900cdc186c0337052700cdc0e5c0337007300cdc195c033703bd00cdc1de4033701b700cdc1e0c0337033d00cdc0684033701a500cdc06ac0337061900cdc19c40337014700cdc02bc0337))
def a11 : List (Nat × Nat) := [(61,0xd283c018209e03701a006201e), (131,0x34a0f006082fc13c01e), (154,0xfe07803901820b705782a411c088), (175,0x1de0e8072030417c0b805a02c81600af05602a41440a00468220108040), (176,0xd283c018209e03700f806201e), (197,0x3a11ac42fa0e404001fc0dc06402a014009e03e), (201,0x7803901c20d106082f813c07f037013c06201e), (205,0xd283c01900c104f01b806201e), (206,0x2f810107f03c01de0e8072038019c0c105802bc15809e04881f40d805002680f005a01e), (213,0x65f07803901c00d1067030417c0b405802bc1580a9052828812208904201a408002d), (236,0x6941ea0f007403901820be05802bc1520a2048822010802a), (240,0x31186941ea0f007203841a20ba05b02c012208003f81d40dc06c02800f805a02a), (244,0x1d08e061a50bf83d410808003f81d40e206e03601a40c204f02680ec05a02a)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x103852a8040e165608d6803bc027400ef0059003bc0efc00ef05c5003bc00cc00ef03b1003bc0ebc00ef031d003bc190c00ef0681003bc2b8c00ef0441003bc19c400ef0221003bc173400ef0443003bc111400ef0447003bc0dd400ef0055003bc041c00ef0395003bc0e5c00ef067d003bc0d4c00ef0923003bc00a400ef034f003bc25ac00ef0639003bc186c00ef05bb003bc149c00ef0073003bc195c00ef0661003bc104c00ef05c7003bc105400ef03c7003bc1a3400ef03c3003bc0e7c00ef0127003bc050c00ef018f003bc053400ef015b003bc205400ef0809003bc0e3c00ef0491003bc01ec00ef068b003bc212400ef0361003bc13fc00ef0103003bc0a9c00ef09f9003bc046400ef0461003bc117c00ef007700a3c082c028f014700b0c251402c303b700b0c164402c30b1700b0c200c0781014780ea8051e073e014781608051e0e8a014780e98051e04f60147830b8051e107a03c08081c16ec0207017d0081c11cc020703cd0081c2a6c020703310081c2c5402070aaf0081c1ff40781009d802c80276077e009d8571802760882009d81ba8027600aa009d81d880276075e009d833e802760b8a009d80198027606a6009d849180276069e009d84b58027600e6009d832b802760cc2009d8209802760786009d81bd802760206009d822e80276078a009d84fc8027601e2009d81e580276024e009d804e8050a01e303370078c0aec0e85009d80a680276031e009d8571802760762009d81d780276063a009d8321802760d02009d82e6802760886009d822280276020e009d833e802760b8a009d80198027606a6009d849180276069e009d82a880276072e009d848f802761012009d81e58027600f6009d819b80276045a0832802cc2b8c00b303b1002cc0ebc00b3031d002cc190c00b30681002cc110400b305cd002cc110c00b30447002cc015400b3067d002cc171400b30033002cc0d4c00b30923002cc25ac00b30073002cc195c00b30661002cc104c00b303c3002cc04a400b30143002cc056400b307e1002cc0164013b045d004ec11b413f100598571801660882005981d880166075e0059833e801660b8a005980198016606a60059849180166063a00598321801660d02005982e680166088a0059802a8016612d600598094801660886005980a180166029a005984048016606da005980c780166088e005980ac801660fc2005981aa80166073e0059831c801660c3600598219801660c2e005981ca80166072e0059801480166078e005983468016600e60059832b801660cc200598209801660b8e0059820a801660b7600598249801660d160059802c80276078a009d803d8027606c2009d827f802760a4e009d8424802760ae2009d80ad802760292009d8305802760ce2009d81108027606ea009d804e803c6128a00f18105803c603d600f180f6803c60c4600f181db803c60aea00f18411803c6000200f1820f803c6077a00f18401803c60ede00f1814080f02013b0055004ec041c013b0ae3004ec0d3c013b05c5004ec00cc013b0551004ec16ec013b0073004ec195c013b0661004ec104c013b05c7004ec1054013b05a1004ec25fc013b0aa9004ec24ec013b08a1004ec0f34013b0613004ec25b4013b0163004ec2854013b0077004ec02dc0781007b82e2801ee0066007b81d8801ee075e007b818e801ee0c86007b8340801ee0ce2007b8110801ee0b9a007b81a5801ee020e007b833e801ee06a6007b8491801ee0ab6007b8571801ee069e007b82a8801ee0b76007b8293801ee0776007b8022801ee076e007b82ea801ee0f2a007b84da81eaa00ef0055003bc041c00ef0ae3003bc0d3c00ef05c5003bc00cc00ef096b003bc154400ef05bb003bc01cc00ef0657003bc198400ef0413003bc171c00ef0415003bc168400ef097f003bc2aa400ef093b003bc228400ef03cd003bc184c00ef096d003bc043c00ef0399003bc2afc00ef0077035b4016606d6005982e2801660066005981d880166075e0059818e801660c8600598340801660ce2005981108016615c6005982e68016608860059822280166088e005981a580166020e005982ad80166069e005982a8801660b76005982938016600e60059832b801660cc200598209801660786005981cf8016606fa0059858480166041e005980d2801660f26005983ca801660ba20059811a801660f56005981e5801660eba0059837280166102a005981c78016608e6005983db80166054e005980e9801660362005981908016604ee06f0802ac041c00ab03b1002ac0ebc00ab067d002ac171400ab0033002ac0d4c00ab0923002ac156c00ab0ae3002ac0d3c00ab031d002ac190c00ab0681002ac16ec00ab0395002ac01cc00ab0657002ac198400ab0413002ac0f0c00ab039f002ac0d6c00ab09a3002ac2aac00ab0053002ac0e8400ab09dd002ac148400ab0953002ac264c00ab09b3002ac0f0400ab03cd002ac0dc400ab099f002ac058400ab0193002ac0f1400ab019b002ac0a4400ab01a9002ac0efc00ab07d1002ac04d400ab03b9002ac027400ab03bb002ac01ec00ab0383002ac076400ab0613002ac015400b300590078c1f9401e303750078c110401e3092f0078c19c401e302210078c1d1c01e304e30078c12a40e0900598039801660cae00598330801660826005981e18016606f20059807f8016601ee005981e580166054e0059801e827ca00ab035b002ac041c00ab0ae3002ac0d3c00ab05c5002ac00cc00ab03b1002ac0e7c00ab05bb002ac0d4c00ab0aab002ac0ebc00ab067d002ac248c00ab0395002ac014c00ab09a3002ac0e8400ab019b002ac06a400ab007b002ac0e0c00ab01d9002ac184c00ab039b002ac260400ab0993002ac0a4400ab03bf002ac277400ab03c1002ac254c00ab03cd002ac064c00ab0371002ac26cc00ab0055002cc016401e3055b0078c01cc01e306570078c198401e304130078c171c01e304150078c168401e303c30078c063401e30a090078c067413e9) (ReplayFast.packedGroup 4 0x23c0154008f01070023c0ec4008f03af0023c19f4008f05c50023c00cc008f03530023c248c008f0ae30023c0d3c008f096b0023c1544008f031d0023c190c008f06810023c16ec008f05270023c0e5c008f00730023c195c008f06610023c104c008f05c70023c1054008f04170023c0f1c008f068d0023c0e7c008f04410023c1734008f06710023c111c008f04450023c110c008f02210023c0164008f03bf0023c0274008f00770023c0f14008f00710023c083c008f01a50023c1e4c008f07950023c276c008f02350023c063c008f014d0023c056c008f03cb0023c049c008f08150023c2024008f04910023c2124008f00b70023c011c0207027f0536402de0a4200b784c9802de036e07828023c0f04008f03b10023c0ebc008f067d0023c1714008f00330023c0d4c008f09230023c25ac008f031d0023c190c008f06810023c18e4008f061b0023c0edc008f0a550023c011c016f0599005bc02dc0ae10077802c801de077e007781ba801de00aa00778083801de072a007781cb801de0762007781d7801de0cfa007782e2801de0066007781a9801de124600778014801de15c6007781a7801de12d6007782a8801de0b7600778039801de0cae00778330801de0826007782e3801de082a007782d0801de078e00778346801de07860077803b8040e0796010384da8040e066e010380788040e0416010384198040e0b02010382c88040e1376010381e68040e0782))
def a12 : List (Nat × Nat) := [(35,0xd283c018209e03701640a001e), (42,0x6941e00c104f01b806201e), (61,0x1a507803841820ba04f00ac03c018), (91,0x34a0e406682c015e0a20500244110084), (120,0x3f41c20de06c03341820a0)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x798340801e60c720079830d801e60b7600798293801e6072e00798039801e60cae00798330801e60826007982e3801e6082a007981e3801e60d1a007981e1801e6073e007981e5801e60af2007983d5801e6024e00798309801e609720079815e801e61242007981cc801e60e8600798424801e615ca00798380801e613e202a6801cc0cc40073014f001cc0e5400730397001cc00a400730551001cc149c00730657001cc198400730413001cc171c00730415001cc168400730361001cc243c00730abd001cc15e400730039003cc184c00f3059b003cc0e6400f3068b003cc212400f30079003dc13fc00f700ad035b401de00b200778023801de00aa00778083801de0762007781d7801de0cfa007782e2801de0066007781a9801de124600778571801de069e007784b5801de0aa20077818e801de0c8600778340801de0c720077830d801de0b7600778293801de072e00778039801de0cae00778330801de0826007782e3801de082a007781cf801de13ba007784ff801de162a0077858b801de1172007781e6801de013e0077850a801de077600778309801de0bae007782bc801de045a0832803ac0ec400eb03af003ac0c7400eb0643003ac1a0400eb0639003ac016400eb0623003ac19f400eb05c5003ac00cc00eb0353003ac248c00eb03bf003ac002c00eb096b003ac04a400eb014d003ac052400eb0159003ac011c00eb0055003ac0e5400eb0397003ac00a400eb055b003ac2b8c00eb061b003ac16ec00eb0073003ac195c00eb0661003ac104c00eb03c7003ac1a3400eb03c3003ac0e7c00eb03c1003ac2a1400eb0823003ac2cac00eb043d003ac0f3400eb05cd003ac2a6c00eb034b003ac111c00eb0445003ac1bb400eb075b003ac218c00eb0809003ac0dac00eb00c1003ac031400eb0355003ac01ec00eb02a7003ac185c00eb01d303de40166008e0059802a80166020e005981ca80166072e005981d880166075e0059833e801660b8a005980198016606a6005984918016600520059857180166069e005984b5801660aa2005982dd801660a4e00598039801660cae00598330801660826005982e380166082a005982d080166078e0059834680166078600598107801661292005984bf801661552005984da80166078200598450801660af2005981e68016611ae005983098016614a60059804a8016616560059857e801660682005984c980166052a0059814d80166134203bc8023c0154008f01070023c0ec4008f03af0023c19f4008f05c50023c00cc008f03530023c248c008f096b0023c16ec008f00730023c195c008f06610023c104c008f05c70023c1054008f00710023c011c00b308d704fb4011e00b2004781df8011e0786004781e28011e00e60047832b8011e0cc2004782098011e00ea004781e08011e11e2004780388011e008e007781d8801de075e0077833e801de0b8a00778019801de06a600778491801de15c60077818e801de0c8600778340801de0c720077830d801de0a4e007781cb801de0b8e0077820a801de078e00778346801de073e007780ae801de02ae007780ad801de0fca00778223801de0cea007782e6801de03660077821e801de00ee009d81e58027601f2009d84fc80276013a00b38401802ce0ffa00b3805a802ce0166010382b88040e01920848804ec0f04013b05c5004ec00cc013b0071004ec083c013b0ae3004ec0f14013b0927004ec041c013b03b1004ec0ebc013b067d004ec0d4c013b0923004ec156c013b034f004ec1544013b05bb004ec149c013b0397004ec01cc013b0657004ec0e7c013b0341004ec2954013b0889004ec1e0c013b0291004ec06ac013b03bd004ec02ac0fdd007781d8801de075e0077818e801de0c8600778340801de15c6007781e1801de078a00778039801de0cae00778330801de08260077803a801de078200778478801de008e007782e2801de02ba007783f2801de088e0077833a801de00b2007781df801de006600778038801de041e00778083801de072a007781cb801de0cfa007781a9801de124600778014801de069e007782a8801de0b76007781e3801de0d1a007781cf801de046600778419801de0f2a00778194801de03de007781e6801de016e0077852a82caa00b303c3002cc0f1400b30073002cc195c00b30661002cc104c00b30075002cc0f0400b308f1002cc171400b30033002cc01c400b3020f002cc011c00b30055002cc041c00b303b1002cc0ebc00b3067d002cc0d4c00b30923002cc2b8c00b3034f002cc25ac00b30551002cc0c7400b30643002cc1a0400b305bb002cc0e5c00b305c7002cc105400b305a1002cc04a400b30143002cc05e400b3015d002cc055c00b307e5002cc111c00b300ff002cc03dc00b30059003bc19d400ef05cd003bc0f2c00ef09f5003bc0a9c00ef09f9003bc0ef400ef04b9003bc10ec00ef0233003bc0e3400ef01a9003bc1bfc00ef0833003bc1e5400ef0329003bc07c400ef03cd003bc24bc00ef0165003bc0d9c0d35007582e2801d6006600758038801d6041e007581e2801d6008e0075802a801d6020e007581d8801d6075e0075833e801d606a600758491801d60ab600758571801d612d6007582a8801d6063a00758321801d60d020075831c801d60c36007582dd801d60a4e00758039801d60cae00758330801d60826007582e3801d6082a007582d0801d6078e007581e1801d6073e007584ff801d614da007582dc801d604fe00758142801d6077e007581de801d613c600758094801d602f2007580ae801d602b2007580ab801d6029e007580c7801d600b2007583f2801d615d6007584fd801d6155a00758194801d6065a00758551801d6079600758450801d60c260075808b801d607320075856f801d6117200758572801d612620075803a801de00f2081a802cc0d3c00b305c7002cc105400b305a1002cc111c00b300ff002cc03dc00b305cd002cc27d400b309f9002cc10fc00b3043d002cc045c00b3081b002cc11a40fdd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5c7001cc1054007303c7001cc1a34007303c3001cc0e7c0073038d001cc01dc007303c1001cc2a1400730075001cc2cac007303cd001cc2aa400730a9b001cc160400730331001cc07cc007301e3001cc0edc00730833001cc1624007308b9001cc0ef400730117001cc00e400f303bb003cc011400f3009b003cc202c00f303b9003cc01e400f702bb003dc08cc00f700f1003dc179c00f70675003dc0a9400f704c1003dc290400f700a9003dc1ea400f70387003dc273c00f7092d039b401e60762007981d7801e60cfa007982e2801e60066007981a9801e61246007981dd801e6008a007981b1801e615c6007981a7801e60b12007980a6801e6031e007982ad801e612d60079818e801e60c86) (ReplayFast.packedGroup 2 0x1cc05340073014f001cc0ec4007303af001cc0c7400730643001cc1a0400730639001cc016400730623001cc011c00730055001cc041c00730395001cc0e5c0073067d001cc171400730033001cc0d4c00730923001cc00a400730ae3001cc0d3c0073096b001cc15440073061b001cc16ec00730073001cc195c00730661001cc104c0073))))
def a13 : List (Nat × Nat) := [(28,0x1a50b883c018209e03c81b80a001e), (35,0xd283c01c00c104f01b80a001e), (44,0xd283c018209e04881b80a001e), (58,0x34a17107803381980c104f01b80a001e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb82458002e090a000b80c68002e032e000b85118002e0fd2000b80b38231a0003047d0000c11ec000304790000c0f1c000303c30000c01cc000306570000c1984000304130000c0e4c000303c50000c2bac000303bf0000c0ef4000303b10000c0ebc0003031d0000c190c000306810000c18e40003061b0000c171c000304150000c1684000305c50000c188c00030b0b0000c292c0003000b0000c05dc000301090000c065c000307e90000c05fc00030ae90000c231c000307ef0000c21ac00030001000bc1734002f0571000bc0d2c002f0101000bc0234002f0017034b4017605d2005d82e18017605960578802cc0ce400b3033502bc401560b760055829380156073e005581cb80156002600558418801560b4a005581d880156075e0055818e801560c8600558340801560c72005581b88015614da005583118015601d60055807280156077a005581df80156059a0055816980bb2008f05270023c0e5c008f01330023c04e4109100398009800e60b7600398293800e6072e00398039800e60cae00398330800e60826003982e3800e6082a003981e3800e60d1a003981cf800e607620039800c800e613fe003981e6800e602660039809c82122002705bb0009c0ec4002703af0009c19f4002705c50009c00cc002703530009c248c002701070009c004c00730a7b001cc277414fd001384b58004e0b76001380398004e0cae001383308004e0072001381b88004e0026004780388011e14da090c8009c00e4002700550009c041c002703b10009c0ebc0027067d0009c1714002700330009c0d4c002709230009c25ac0027031d0009c190c002706810009c18e40027061b0009c16ec002700730009c195c002706610009c104c002705c70009c10540027039f0009c004c008f014f0023c011c00b309dd002cc27fc00b30b15002cc164400b3098f002cc2c5c00b308b9002cc0f3400b3013b002cc2bf40c25004780098011e029e0047801c8011e008e005981b88016600aa00598083801660762005981d7801660cfa005982e2801660066005981a98016612460059857180166069e005984b580166063a00598321801660d020059831c801660c36005982dd801660a4e00598039801660cae00598330801660826005982e380166082a005981cf8016615020059810780166122a005984c980166136a005981e680166076e0059852a801660af20059845c8016615fa06128009c00e4002700550009c0ec4002703af0009c19f4002705c50009c00cc002703530009c248c0027096b0009c149c0027039f0009c0164002703370009c0f2c002701270009c0514002703830009c02f4002703bd0009c004c00bb03c1002ec2a0400bb00df002ec035c00bb020f002ec223c077d001381e38004e0d1a001380398004e0cae001383308004e0826001382e38004e082a001381cf8004e0a4e001381d88004e075e0013833e8004e0b8a001380198004e06a6001384918004e072e001382d08004e0072001380238004e1142001384b58004e00aa0013802c8004e066e001381e58004e024e001380a28004e021e001384248004e0662001381e68004e0b76001382eb8004e0c26001380838004e15c60013818e8004e0c86001383408004e0c720013830d8004e13ba001384ff8004e131e0013850a8004e162e001380248004e0c460013845c8004e0026005d8032801760322005d8404801761322005d804782afa00b30073002cc195c00b30661002cc104c00b305c7002cc105400b305a1002cc00e400b30047002cc228400b30371002cc015400b30107002cc0e5400b30397002cc0ec400b303af002cc19f400b305c5002cc00cc00b30353002cc248c00b30029002cc2b8c00b3034f002cc25ac00b3031d002cc190c00b30681002cc18e400b305bb002cc149c00b3039f002cc00d400b30945002cc07ac00b30623002cc2a0400b309a9002cc03b400b3059104424011e06e2004780838011e15c6004781a78011e0b8a004780198011e12d6004782a88011e0b76004782938011e073e004784bf8011e106a004784a28011e0b220a80801cc015400730107001cc0ec4007303af001cc19f4007305c5001cc00cc00730353001cc248c00730ae3001cc0d3c0073096b001cc154400730397001cc01cc00730657001cc198400730413001cc171c00730415001cc168400730047001cc00e400b30143002cc235c00b30127002cc237c00b309c50419400e60762003981d7800e6063a00398321800e60d020039831c800e600b200398311800e6008e0039802a800e6020e003981ca800e6072e0039833e800e60b8a00398019800e606a600398491800e6005200398571800e6069e003984b5800e60aa20039830d800e60b7600398293800e600e60039832b800e60cc200398209800e60b8e0039820a800e60b42003981e3800e60d1a003981e1800e6073e003980a7800e6029a0039801c801760792005d819d8017612fe005d8419801760416005d81b180176138a005d81db80176024e005d858b801761172005d803a80176162a005d82c880176079a005d841a801760142005d804f8017604f6005d8140801760772005d81dd80176077e005d81de8017612ce005d8005801760716005d817c8017605f6005d8404801760d12005d83178017600ba00778088801de016206b6803ac016400eb05c5003ac00cc00eb0107003ac2b8c00eb034f003ac154400eb0047003ac00e400eb03c9003ac25fc00eb020b003ac0edc00eb0b17003ac01cc00eb0657003ac198400eb0413003ac171c00eb0415003ac168400eb0397003ac0cec00eb0833003ac26ec00eb0395003ac0ec400eb03af003ac19f400eb0353003ac248c00eb0029003ac156c00eb05bb003ac149c00eb03c7003ac1a3400eb03c3003ac0e7c00eb03c1003ac01d400ef0b2b003bc0f3400ef0581003bc2b6c00ef0589003bc09cc00ef060d003bc1d0c00ef02ab003bc225400ef02a3003bc15fc00ef004d003bc018c00ef04cf003bc1c540be5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x31d0000c190c000306810000c18e40003061b0000c0e54000300730000c195c000306610000c104c000305c70000c1054000305a10000c0f1c0003068d0000c1714000303c30000c0d5c000300290000c1d94000300390000c0004000703cd0001c09440007023d0001c0904000702390001c1c3c000705830001c0024000703b90001c0edc000703bb0001c0e6c000704ff0001c0b14000700450001c184c000706150001c1a2c000702e90001c0bbc000704850001c0dc40007028b0001c0a1c000702830001c09f4000707570001c0c5c000706230001c2c5c000703c50001c0ef4000703910001c1ecc000700bf0001c019c000708c70001c0bf40007087f0001c03cc0007062f0001c04140007005b0001c2a4c00070a410001c119c000706750001c1734000704b90001c020400070003034a400060072000181b280006072e00018293800060b76000181d88000606ae000183b2800060712000181cf80006002600018418800060b4a000181d780006063a00018321800060d020001831c8000600e60001832b800060cc200018209800060b8e0001820a800060b42000181e3800060d1a000182e2800060786000181c980006008e000181db80006046e0001836c800060476000181dd800060736000181dc800060c260001830a8000600b20001802e8000605060001813e80006077e000181458000606e200018143800060c46000180008002e078a000b805f8002e1092000b85758002e1496) (ReplayFast.packedGroup 1 0x303890000c16ec000305270000c0e7c000303970000c004c000308310000c1694000303b10000c0ebc0003))))
def a14 : List (Nat × Nat) := [(0,0x69419e0c104f01bc05a01e), (9,0x1a5078030413c01e), (35,0x3a11c0c34a08403f81bc05e02d), (42,0x34a0ee075833c1820a904f01840a201e), (44,0x2020f507883901820b4), (46,0x8003d41e20ee07203401680b00548288108070)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x581df8001600d2000580028001e0186000784498001e1046000780578001e000e05708036c0ed400db05bb0036c149c00db039f0036c0e5c00db00130036c20c400db006d003ac15f41541006d81da801b60762006d81d7801b60cfa006d8491801b606e2006d81cf801b6078e006d8346801b600e6006d832b801b60cc2006d8209801b60b8e006d820a801b60b76006d8009801b60012006d8022801b60006006d852a801b6076e006d827f801b6065e006d81e0801b60002006d8293801b6072e006d8418801b60aa2006d818e801b60c86006d8340801b60b8a006d81e1801b6078a006d8478801b600ca006d814b801b60af6006d814e801b61562006d81df801b61236006d81de801b60796006d8061801b60776006d8446801b60242006d80c0801b6009e06c28032c18e400cb06230032c2c2c00cb00690032c253c00cb01050032c0334151d004581c08011609fe0045829380116072e004581ca801160d160045842480116004e09228001c004c000700090001c13fc0007032f0001c0f04000700010001c16ec000705270001c0e7c000703970001c20c4000705a50001c1544000703b10001c0ebc0007031d0001c190c000706810001c0e54000700730001c195c000706610001c104c000705c70001c1054000703c70001c1a340007067d0001c1714000703c30001c2a6c000709550001c0904000703c50001c21dc0007005b0001c000c008b00450032c248c00cb002703454016e09fe005b82ab8016e0bda005b81748016e05d6005b82fd8016e0a1a005b83ab8016e03fa07528022c16ec008b0a9b0022c0f14008b03c10022c0ec4008b03af0022c0c74008b06430022c1a04008b06390022c2554008b06230022c0374008b03c30022c01cc008b06570022c1984008b04130022c23c4008b0b0b0022c0e7c008b05270022c004c008b02410022c21dc008b0b190022c0024008b032f0022c155c008b00010022c0e5c008b08310022c1694008b05510022c0e54008b067d0022c1714008b00030022c248c008b03b50022c0d4c008b01370022c0bbc008b02750022c0b6c008b03bf0022c0f2c008b00ff0022c030c008b07e70022c04340ff90003831c8000e0c460003806e8000e1616000381208000e09fe000381978000e0aae000384188000e0c36000381ab8000e1436000383b28000e00a6000381628000e03be000381778000e0fb6000383a98000e04ea000383ab8000e092e000382538000e093a000383b08000e12be000383b18000e0eb2000384978000e121e0003826f8000e05e60003826281bfa000305bb0000c149c0003039f0000c0e5c000300130000c20c4000305a50000c1544000303950000c01cc000306570000c1984000304130000c171c000304150000c0f1c0003068d0000c0ec4000303af0000c19f4000303890000c0004000703c10001c01b4000703b30001c248c0007055b0001c15ac000700290001c0edc000701310001c0f3400070a9b0001c25540007032f0001c0024000702410001c13fc000702c50001c077c000708770001c1a2c000702e90001c0bbc000707db0001c1d4c0007048f0001c09d4000707570001c125c000704a70001c1274000707610001c257c000707630001c1d640007092f0001c243c000704df0001c0bcc000704c5037f400060712000182dd800060a4e000181cf80006072e00018009800061062000182d280006072a00018039800060cae00018330800060826000182e380006082a000181e3800060d1a000181d880006075e0001833e800060002000384918000e076a000380138000e00060045800b801160c26004581cd8011600720045800580116079a0045819782412007305bb001cc149c007303b7001cc1b6413fd0017802c8005e05d2001781758005e0b86001782b38005e058605788005c04cc001701390005c1a2c001704ff03444000e0762000381d78000e0cfa000380008000e1246000380098000e063a000383218000e0d020003831c8000e0c36000382938000e00e60003832b8000e0cc2000382098000e0b8a000381e38000e0786000381b88000e0516000381438000e05060003813e8000e0c46000381e28000e077a000381df8000e017e000380028000e0006000b81e68002e15d6000b85258002e020a000b800a8002e0016001781cd8005e0db2001781db8005e162e001780348222a002b03b1000ac0ebc002b031d000ac190c002b0681000ac18e4002b0623000ac186c002b05bb000ac2774002b09ff000ac2c5c002b006904454002e0c2a000b83098002e032e000b80848002e072a000b81cb8002e004e000b81d88002e075e000b818e8002e0c86000b83408002e0b76000b80398002e0cae000b83308002e0826000b82e38002e082a000b81e38002e0d1a000b82e28002e06ca000b800a8002e0d12000b827f8002e0d16000b80998002e0016001781db8005e047603b8800ac0454002b047d000ac11ec002b07ef000ac2ba40fd1000b81b28002e032e000b80c68002e0216000b831c8002e0c36000b80398002e0cae000b83308002e0826000b82e38002e082a000b82d08002e0b8a000b81e18002e0916000b80998002e090a000b82468002e0fd2000b81db8002e02ce000b80b88002e046e000b84638002e13f2000b83178002e0776000b807f8002e1402000b81578002e0fc2000b80488002e0852000b833a8002e0b9a000b82b88002e0972000b800a8002e00fe000b807a81a4a000700130001c0a1c000703c50001c0ec4000703af0001c0c74000706430001c1a04000706390001c0a2c000706230001c02fc000702830001c0ef4000703710001c0e54000703970001c19f4000700010001c248c000700270001c186c000705bb0001c01cc000706570001c1984000704130001c171c000704150001c0f1c0007068d0001c002400070ab70001c006400070abb0001c13fc000703b70001c0d940007023d0001c1a2c000700690001c0ee40007048f0001c21fc0007002b0001c01841021) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x23d0002c08e4000b03b90002c0eec000b002b0002c013c000b07f90002c033c000b00050003c0f14000f08f10003c0194000f07fd0003c0a5c000f00c301df400160002000580368001606ca000580018001614aa000581db800160762000581d7800160cfa0005849180016047a000581dc800160056000581cf80016078e000583468001600e60005832b800160cc200058209800160b8e0005820a800160b760005800980016001200058022800160472000581dd80016009e000583fc8001600c2000581b880016065e000582ab8001607820005829380016072e00058418800160b4a0005818e800160c8600058340800160c720005830d80016053e0005814c80016027a0005831180016077a) (ReplayFast.packedGroup 2 0xb03710002c0e7c000b03b10002c0ebc000b067d0002c0f1c000b068d0002c01cc000b06570002c1984000b04130002c171c000b04150002c16ec000b00130002c0024000b00450002c000c000b0a550002c0edc000b03c10002c0004000b031d0002c190c000b06810002c1714000b03c30002c248c000b006d0002c0d94000b))))
def a15 : List (Nat × Nat) := [(0,0x1a506082780de01e), (1,0x6941fe0ce06082bc13c01e), (2,0xd283fc1a20ce060827805801e), (5,0x1d08e060e403f81bc0c802f), (10,0xd2844019e0c105f027812006102800a403c008), (11,0x7a83c41dc0e406803041680b00568288108070), (28,0x69419e0c1059827805c01e), (34,0x3a11c0cba21a5073839010806a), (45,0x10007f83c41ce0e406802f81600af0528288108070), (50,0x6b12d3038012008003701840a805002780bc05200e)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x49830d80126072a00498039801260cae00498330801260826004982e380126082a004982d080126078e00498346801260cfa004982e280126132600498311801261632004985858012601ba004984f48012613de004981b2801260092005781d98015e0bc2005780138015e002e005783098015e0736005784c38015e0672005784508015e1526005780868015e0ffa005784018015e009e0057857d8015e008a06888024c27a4009303650024c27bc009305270024c0e5c009308310024c18e40093061b0024c171c009304150024c1684009303530024c0024009309230024c0ce4009308a10024c2a4c0093010d0024c1ff4009308030024c013c00930afb04244001e078a000781e08001e0002000782dd8001e0a4e000781cf8001e072e000780098001e1062000781d88001e075e0007818e8001e0c86000783408001e00e60007832b8001e0cc2000782098001e0cfa000782e28001e0786000780028001e0686000782bd8001e13c2000780038012601aa0049806c80126077e004981de80126006e004983b2801260b4e088e801bc15ec006f02dd001bc06d4006f07a1001bc1f24006f01a7001bc14d4006f057f001bc12c4006f023103c24001e06b2000780018001e0726000781e18001e14a6000781e08001e0002000782dd8001e0a4e000781cf8001e072e000780098001e1062000782a88001e0762000781d78001e0cfa00078003800de06a6003782f0800de006e0049857e80126013e00498050801260c26004981dd8012607720049802c80126045607c6801bc0e54006f0397001bc009c006f03b1001bc0ebc006f031d001bc190c006f0681001bc18e4006f061b001bc16f4006f05bb001bc01cc006f0657001bc1984006f0413001bc171c006f0415001bc0f1c006f068d001bc19f4006f05c5001bc0f0c006f039f001bc014c006f0689001bc0114006f0049001bc00dc00af08e9002bc033c11f5005381d88014e075e0053818e8014e0c86005383408014e0c720053830d8014e0b76005380398014e0cae005383308014e0826005382e38014e082a005382e28014e0786005380278014e032a005383f68014e0fd60053850c8014e02da09f88027c1ff4009f0ad50401401260b7a004980248013e0ffa004f82498013a009300cf0024c0654009307f90024c12440fd5000780018001e0726000781e18001e14a6000781e08001e0002000782dd8001e0a4e000781cf8001e072e000780098001e1062000782a88001e0762000781d78001e063a000783218001e0d020007831c8001e0c36000781ca8001e00e60007832b8001e0cc2000782098001e0b8e0007820a8001e078e000783468001e0cfa000782e28001e0766000784918001e00520007800380126006a00498029801260092005784248015e009e005780ca8015e0fda005783f58015e1432005780bd8015e030a005784fc8015e0796005781dd8015e02e20057819a8015e045a005783e380ee2009f05bd0027c2bc4009f07fd0027c200c009f01910027c0324009f07f90027c10940ae1004982de801260092004f83fe8013e15aa08028024c033c009301950024c1fe40093048103f6400d60b7a003582e3800d6082a00358015800d6161a00358067800d6101e00358439800d6009208488015c16f4005701910015c0654005708730015c23e41091000982a880026006a0009811181e4a000f03590003c16ec000f05270003c0e7c000f03970003c004c000f08310003c1544000f03650003c2bf4000f00a10003c184c000f03b90003c0164000f021d03c9400160c720005830d800160b7a000583118001616160005806e8001600ca000584918001600ce0a1a8001c0f04000700010001c16ec000705270001c0e7c000703970001c004c000708310001c1694000703b10001c0ebc0007031d0001c190c000706810001c01cc000706570001c1984000704130001c1714000703c30001c0f34000705570001c0cbc000700090001c13fc000700030002c0edc000b0a550002c0014000f05ed0003c17e4000f02e90003c0bac000f05fb0003c0ef4000f02c50003c0b0c000f050b0003c1d5c000f02050003c0efc000f03b30003c15e4000f00d30003c184c000f039b0003c1c3c000f07d50003c258c000f006501e240016073e000581d880016075e0005833e80016078e000583468001600e60005832b800160cc200058209800160b8e0005820a800160b760005800980016079a0005800480016008a000580018001614aa000581db8001609fe00058197800160aae000581e08001600020005829380016072e00058418800160b4a000582a880016063a00058321800160d020005831c800160786000581b880016000a000781ab8001e0b9e000780248001e0eca000781628001e05de000781c38001e04ea000783ab8001e077e000780618001e000e002b81e2800ae053e002b82be800ae0532002b84da800ae0c46002b8415800ae121e002b81de800ae06ca002b8033800ae0772002b81dd800ae1622002b8449800ae019e002b835e800ae0156002b83fe800ae08de09f88003c0e7c000f03b10003c0ebc000f067d0003c0f1c000f068d0003c01cc000f06570003c1984000f04130003c171c000f04150003c16ec000f00130003c0f34000f00090003c0114000f05570003c0cbc000f05a50003c149c000f03970003c20c4000f03570003c1d94000f02c50003c0bbc000f02750003c0efc000f00c30003c13fc000f07570003c0e44000f03870003c0124000f03710003c11d4000f00010003c1544000f031d0003c190c000f06810003c0e54000f05a10003c1714000f03c30003c23c4000f07fd0003c0434000f00d10003c033c000f06c30003c0e3c000f08990003c2284000f0a930003c0d3c000f0b0b0003c00d4000f082b0003c243c000f029d0003c22b4000f03b90003c0eec000f03bd0003c015c000f01890003c03cc000f07e10003c0a9c000f09f90003c111c000f00ab0003c05ac000f05cd0003c10ec0d3d) (ReplayFast.packedGroup 3 0x4b814f8012e161a004b81dd8012e0772004b81de8012e077e004b81e28012e0092004b80b78012e015a004b841e8012e1002004b82b88012e0182004b82108012e054e004b84fc8012e01de069c8024c1a24009308490024c13fc009300c30024c06140093004b0024c048c0d81002982e3800a6082a002983fe800a6100600298027800a6109200298064800a6018e002982b8800a6016a09f88013c0e5c004f03950013c009c0053002904914001e0026000782dd8001e07620007800380126076e004982a980126078a00498001801260726004981e18012614a6004981e08012600020049829380126073e004981cb801261062004982d280126075e0049818e801260c8600498340801260c72))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4b818e8012e0c86004b83408012e0c72004b830d8012e0b76004b82938012e072e004b80398012e0cae004b83308012e0826004b82e38012e082a004b81e38012e0d1a004b82e28012e073e004b81d98012e1246004b80148012e0682004b852a8012e1632004b843b8012e0af6004b84f08012e06ca004b811b8012e0476004b83e68012e052e) (ReplayFast.packedGroup 1 0x12e0006004b81c98012e0786004b85298012e0782004b80008012e0026004b81d88012e075e004b833e8012e004e))))
def a16 : List (Nat × Nat) := [(1,0x34a0ce06082780fc01e), (2,0x3589744b4c1a5070024010006e030815009e02f), (3,0xd283801a00ce060828013c01e), (4,0x1a508003901820be05802a4140084), (19,0x174434a065), (20,0xe846b12aa05381680a504201b80bc054028013c05a00e), (21,0xe847032aa05fc1680a504201b80a004f01f00c005e02d), (26,0x1d08d6255407202d014a08404001fc0dc06402f01500a004f01f00c005e02d), (27,0x78834019a0c906082d01600ad051024411e084), (36,0x1d08e0617f07202d014a08403f81b80cc064027813407602d), (37,0xd2853819c0c104f014005001e), (39,0xd625540a701b80ce05e02a014009e00e), (41,0xd282780fe06e03381900bc05002780f803c00e)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x4b83468012e0b8a004b81cf8012e00ae004b83448012e008a004b80308012e0682004b852a8012e1472004b80258019e10ee006781b282c3200c307fd0030c200c00c300c90030c031c00c305710030c02d413f1004b80098012e0b76004b81d88012e076e004b82a98012e073e004b81d78012e0cfa004b81e38012e0d1a004b80398012e0cae004b83308012e0826004b82e38012e082a004b80138012e00ae004b83448012e008a004b80258018606a6006182f0801860006006181c9801860786006185298018607820061800080186063a00618321801860d020061831c801860c36006181a0801861632006184148018613c2006181dd80186052e0061814f80186053a006180c280186077e006181e280186077a00618061801860a7600618400801860ae20061805580186085a006184fc801860c5e0061807b80ad200af03b1002bc0ebc00af067d002bc012c00af0353002bc178400af0003002bc0e4c00af03c3002bc294c00af03c1002bc000400af05bb002bc149c00af039f002bc0e5c00af0013002bc20c400af0027002bc0c7400af0643002bc1a0400af0639002bc186c00af0073002bc195c00af0661002bc104c00af03c7002bc1a3400af05c5002bc0e0400af004f002bc14fc00af0341002bc295400af0b19002bc0b7c00af01f7002bc21dc00af09e1002bc24dc00af077d002bc0d9400af029d002bc0ee400af0351002bc2c3400af03bd002bc05bc00af0115002bc02b40d71) (ReplayFast.packedGroup 0 0x12e00e6004b832b8012e0cc2004b82098012e0b8e004b820a8012e078e))
def a17 : List (Nat × Nat) := [(37,0x1744aa81a50a703c41c80ce06082d014409e03f81b80c805e02a014009e01e), (48,0xd625540a701b80d605e02a014009e00e)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1433 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1433 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1433 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1433 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1433 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1433 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1433 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1433 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1433 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1433 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1433 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1433 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1433 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1433 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1433 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1433 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1433 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1433 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1433 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1433 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1433 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1433 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1433 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1433 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1433 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1433 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1433 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1433 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1433 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1433 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1433 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1433 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1433 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1433 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1433 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1433 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1433 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1433 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1433 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1433 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1433 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1433 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1433 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1433 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1433 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1433 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1433 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1433 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1433 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1433 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1433 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1433 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1433 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1433 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1433 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1433 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1433 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1433 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1433 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1433 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1433 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1433 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 44, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1433 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<4012) : outRef i%2≠0 → outRef i/2<1433 ∧ newAt (outRef i/2)=i := by
  by_cases he0_31 : i<1984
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
    · by_cases he15_23 : i<1472
      · by_cases he15_19 : i<1216
        · by_cases he15_17 : i<1088
          · by_cases he15_16 : i<1024
            · have h := routePg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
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
            · have h := routePg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
      · by_cases he23_27 : i<1728
        · by_cases he23_25 : i<1600
          · by_cases he23_24 : i<1536
            · have h := routePg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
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
            · have h := routePg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
  · by_cases he31_47 : i<3008
    · by_cases he31_39 : i<2496
      · by_cases he31_35 : i<2240
        · by_cases he31_33 : i<2112
          · by_cases he31_32 : i<2048
            · have h := routePg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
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
            · have h := routePg46 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
    · by_cases he47_55 : i<3520
      · by_cases he47_51 : i<3264
        · by_cases he47_49 : i<3136
          · by_cases he47_48 : i<3072
            · have h := routePg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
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
            · have h := routePg54 ⟨i-3456,by omega⟩
              rw [show 3456+(i-3456)=i by omega] at h
              exact h
      · by_cases he55_59 : i<3776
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<4012 → wantedMask (newAt (0+i.val))=get4 s18 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<4012 → wantedMask (newAt (64+i.val))=get4 s18 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<4012 → wantedMask (newAt (128+i.val))=get4 s18 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<4012 → wantedMask (newAt (192+i.val))=get4 s18 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<4012 → wantedMask (newAt (256+i.val))=get4 s18 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<4012 → wantedMask (newAt (320+i.val))=get4 s18 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<4012 → wantedMask (newAt (384+i.val))=get4 s18 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<4012 → wantedMask (newAt (448+i.val))=get4 s18 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<4012 → wantedMask (newAt (512+i.val))=get4 s18 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<4012 → wantedMask (newAt (576+i.val))=get4 s18 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<4012 → wantedMask (newAt (640+i.val))=get4 s18 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<4012 → wantedMask (newAt (704+i.val))=get4 s18 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<4012 → wantedMask (newAt (768+i.val))=get4 s18 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<4012 → wantedMask (newAt (832+i.val))=get4 s18 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<4012 → wantedMask (newAt (896+i.val))=get4 s18 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<4012 → wantedMask (newAt (960+i.val))=get4 s18 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<4012 → wantedMask (newAt (1024+i.val))=get4 s18 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<4012 → wantedMask (newAt (1088+i.val))=get4 s18 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<4012 → wantedMask (newAt (1152+i.val))=get4 s18 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<4012 → wantedMask (newAt (1216+i.val))=get4 s18 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<4012 → wantedMask (newAt (1280+i.val))=get4 s18 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<4012 → wantedMask (newAt (1344+i.val))=get4 s18 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 25, newAt (1408+i.val)<4012 → wantedMask (newAt (1408+i.val))=get4 s18 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1433) : newAt i<4012 → wantedMask (newAt i)=get4 s18 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
