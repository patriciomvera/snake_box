import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
  | (i, v) :: t => (get4 s i == mkLits (if v >>> 832 == 0 then 64 else 128) v) && fits4 s t

def carry4 (depth : Nat) (s : Store4) : List (Nat × Nat) → Store4
  | [] => s
  | (i, v) :: t => put4 depth (carry4 depth s t) i (mkLits (if v >>> 832 == 0 then 64 else 128) v)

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
    simp only [beq_iff_eq]
    rw [← ok.1]
    exact r i

end ReplayFast


namespace C6NextNew
open Replay ReplayFast
def refAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 24 then (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x17d9d197451cc01574017006001a015c05415945621578558155c04d73b9cd60ef80c003040c2031020303740cc0b382980a4c06a01ac06c0b3c2ae02502950a4028f0a242880a1dd0272fc01272f819b0594003001019c0628185061017305c417005a0167059803600d007c01e802f else (if page < 2 then 0x67419925e1d8a7475cc425fc074260497302a096e25b40a725b1d897529cc30071d1673088dd23783bc1b943860e1482b214038475c9d3073c1cd90995d7174bdcd8083dd5d7521d1b7455d0674b9cef735c6e803e00fa0418101157c5547469cc101b463a028860217f409c026c5f7 else 0x17505d018a898a262462977d1dab7679cf4737451b24dc52b1484587320057d7799d8c73144ee13c0c7c31d5df37749daa7675cf37370269256c26b09c026f0b402cd0b302b426082b30b14b3a7671d7474c9cf2736ddc276d1d8b7581d4c7479d09076dda9766dcf1736811824c4122)) else (if page < 4 then 0x731cf1e2ef8baf2eb8f1c2eecbba2150e0a3824bad3ad8bb737fddb7763881e7891e0677d9dd575e1d3673d9cdf2cd1de77635cc61dd4a801c1470439e87721dc4a7d29f07031d00a50293c6fe351c73f2938dfe1d7475c1c00dfa1d6ca6a1cf1e0577d5d9f73d5cde382cdf71734960 else (if page < 5 then 0x483920d4831e63792de2677e1dd77685d7a74e1cf873851c3469119f04d909404e413d050414647101b246951a17641cc901d8077447510377a5d8f732002101910c601890b6017d0b042b9e4a78cde25781ddf77759dac7681d7974ddcf7738087121c8c1d21ec87821d48df2371de8 else 0x12a8472468c471468848f1239282462046d46184a112812ff11bd1961231278460dea37a2de657935dfa76b9da374e9cfa738d2fc43c027309d027c09e43030c0521c7a29e647931e277825df97761dad7689d3973e5ce2086421c08c021e089128142f825877a9d917329220484d212))) else (if page < 9 then (if page < 7 then 0x51ec7ec47087b247047df1eb91ae4f787de4f751ad1fa07b01f9d43846e47dc4f553d47b15e8d799de4f78e1dfc73f1ce550d50f517a05de179112e44953937a91e8c7999e4e78a5dfb7691cfb73905324270534150c53614f054016613e0764dccc13cd3864e153847649ccb12ad35e else (if page < 8 then 0x74f9cfd739c8a34d1c8a622d88b322b88aa23c48f251d1dc0733d4f74c2d4f52199317218131651094414c294a34c41dec7655cce530081f4a452904a8c8344a893e84f9d28f4a813e4527d29f7b3dec67ac1ea67a39e687771d7f74f5ce64801deb7651d55733547a1a387b41ecc7ed else 0x2b00b124770abf56d4b0f4768b0c2c39ef27a45e6b78e9e0f77f9ddf7609d402589ef17b21ea87a41e6a78b1e0e7779d8174fdce824edeeb7b95ed87b05eba7a71e8579e5e577919ded7731dc175b1d58745dd107b7ded07b1deb17a9de8f79a5e5078e5e2b7835dfd7775daf7695d80)) else (if page < 10 then 0x73a8c3a4d24c4f30fcc4c311936456d95ae4d89efb77bdd977565cd15800b592f90c034cacbe32fe93232f84bfe4c94c024ca4be257f8c004c9defa7af124e7bcdee07b25eb27aa5e9279b1e5178ede2d7841dff7781d837505ce92cd5ef977b9d967445cd056e09eb2778ac12c511dd else (if page < 11 then 0x3758e2a5164e2938ed45838a144e5aace39515d59c514defc77c1d987348d9736e53ff3658db74ff8d9536ad3f35a24db64ff558f36cd3fa59c1f107bd5ed27b2de6e794de3d78bdde27615d4331a9f097c0df007bd1ee17b29eb37aa9e9379b5e5278b9e007785db07699d847509cfe else 0x7a55e707955e0276a1d457401cec3b60ee73b794d05331efe7961df27669d18735171b3aacea852bd4a85c68ec352b5f147c45f0a7c11f017bd9ee27b4decc7ad1eab7a51e6f7951e3e78c1e127805de376c5da773fdceb51ace67398ce613978e8652115b97bf5df17665d5b734cdd5)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0xc5d8be0c598bb62e83126029809602015961158445f318020091eff735556940190294025659406155d4081565594500b557d022559d02755a96565be5f1b7c59f0c7c15ef87b8ded57ad9ead79c5e567851e0376c9d0173b54e63c28f093c1d4f953f9f157c49f0b7c09ef77b35eac else (if page < 14 then 0x63688241ac86b31ad46bf1ae081b206881061499196535912644594b19b581819c066f653066a605181365219476049917151454717145c464745be5f6c5c3170991816f57d95f605c164519135f5d82a0d2834b0d343620d504de62fd8c00a082830c6d8c30c54314603d80d6030318 else 0x68a8e496a21a27642cd153498d1b3458d18372da846a04ce4338cce23381a836a09a6762d8b7d2e3cb7e2e0cb7f3044c1963358c8632da506885a202cdd83127f4a1627fca05682da1d5fd4964272181f273981e271d81c272da1a606da1924f08bb24209076654901637d8de65a9969)) else (if page < 16 then 0x671d9c26719aee3c50f133c44f4f3d48f4c698dab23d55a663d45ab36988eae6b0ce6e39b4e6a39b0e9c3a80e9865d4ea63a6d97b3a7da3d65d197868e99726a5997768e4ea565e8e9e68f19733a91aaf65e5a3b6a5197668e1a936ac1aad378cdef3794de73799955656595868a195a else (if page < 17 then 0x6d2d89e497d26949852636c75b7d62352044815b866dfdb6b60d1177458d164459916a45a51fc6d898646c6db186c5db496d158626c4db126c450f96099b5044f182545058246d218236d11b436c650a2428d0a55fa9b2243957e943a97e86c697e76c59b1566f8f823e68f8f3e2cf84 else 0x6579b545199b536fa1be464393d14f0d3cc4f113c54f1d406503992d503592c502140764c192a64bdbd76f3137f4e013a86f39bcd63d136d4dd58ee63b5b634de18f163c1b9463adb5e6d758f363b1b606d7d8ef6e45b906d712f44b992e74bb12ea4ce18d86349b5163558d4633db4c))) else (if page < 21 then (if page < 19 then 0x542dbb070015145435bb15441c016eb54ba52d199e53859a066714d9668999d667dbe6526d470523d48b524d980526549265fdb6a660d49065f5b676609be36d99985524597e6da59846ff5b686605be06d95bdf7009bfb651542e509142a5095428509945d5195961659d9606d5d462 else (if page < 20 then 0x57d95f557d160e5849616583da685861bb469a5a6f6ed96115855a6a586da706eddbb371396196ed5c6c5745c56569d5a656855c1571da42570d5c669055cc691db706db1a406db959166fd54f54e9549550d54054f557355bd57055e99d26eed57267559d153bd4ee53b550e54459b6 else 0x7091c237275c1b6b71c185cb1ade7069c6f72156f65bcd6f25bb56ef5bb9c0e72456a55a916b66ae1aba6af1c065ad5ab76ae5c035afdabd701dabb701567c5a556996a79bea5a516986a75be96a8dbed6a71aa26fb169c6a85beb59b1a73591163e590964058fda7d69f1c5571d95f7)) else (if page < 22 then 0x60d415c7c79f207c95f2b7cb5f2f7cc5f367ce9f3b7cf1f3d7d01f435e697985e7d7a06be9afb6bf9c365ea5aff70ddb0171edafd5ea9b0070e1b0270e9c7c6c0dc7d72517845e0977f5df577c6bbdaf36bd1c775e41af25e4daf570c579570cdaf870d1c925d3d74a5d217495d6d75d else (if page < 23 then 0x72416a772196845935c7557edc5256a5c355545c2d53c5c1d52f1c0851cdbfa50d1bde4f4dbcb4e09bb84d49ba74bddb8f6df120a45e9b4143fdb1042a1af93e75aed3c5ce706ab0df36a48d316a00c736974b9668c8a1c686096b67048c065a06ce65185f2643c54a636436a62e4286 else 0xcfc33e0cf433c0cec33a0ce43360da032f0ca03270c983250c903670c883200d9831c07f16c907ed62007e81f907dc1f607d41f445c820107c42001b201e607fc36107912c14afd2bd4ad52ad474d1cf47391b1463918c1bd0656162c29772b579e72b178672797537271716724d6f8))))) else (if page < 36 then (if page < 30 then (if page < 27 then (if page < 25 then 0x2479174247508c24b891c3e4891b37b0d242e30a121a7469c1a6c69a1a646981a546931a486911b3068c1a1068019fc67c19e46cb19d576d5cd450e5b2850d589850c549850b50885094eec5084bbc50649b050545cd9044228513140cf76343cb8b284190124b05121b244f80d04340 else (if page < 26 then 0x3760dd33744dd0373cdce3410d0133fccfd33eccf833d4cee33b4ceb34b800033a0ce62da8b692da0b672d7cb5e2d74b5c2d60b572e50b552d50b4e27b89ed27b09ea27a49e8278c9e22784a1927749db27609d35dbd73924a56d524a1627249954a248942c24853cf24812f0247d26e else 0x4edd3b34ec13ae4b792dd4b712db4b652d54b4d2534945250493d24d4929249491d15845591554551152454114e45291485e0d0885d410865bd1085591907e552d07450b50704f4106b4bc505949c904f45d90443dccf723db8f6c3da4f623d84f5c3d60f573e6cf563780ddf3778ddb)) else (if page < 28 then 0x7dce0277dca0267dda02524f5f6a8091f69808df688089f6b80848bf808201f807a01d7d69f598071f58806df5b80685f17d5a0197d560187d5e0171525f4e7d360167d3e0150a15f4b7d3201408f5f47056d7305b216c2587d61e587551b5469518545d41a506541850594144ee53b8 else (if page < 29 then 0x7e9a0453ba9fa08111f9f810df9e8109f9d8105f9c810203f39be03e7e4a03d7e4603c7e4203b7e3e03a80e4c727e39f8d80e1f8c80ddf8b80d9f8a80d5f8980d0c517e0e0337e0a0327e060317e020307dfe02f7e1202e2ce1f7a7de602d7de202c7dde02b80aa02925a9f757dd2028 else 0x8195fd18191fd0818dfcf818a0614d45fc88181fc7817dfc68179fc58175fc481712087f0205b7efe05a7efa0597ef6058815e05643f9fbc8155fbb8151fba814dfb98149fb88146050429dfb0813dfaf8139fae8135fad8131fac812e04a3c59fab7eaa0497ea60487ea20477e9e046))) else (if page < 33 then (if page < 31 then 0x7ffa0867ff60857ff20847fed5e37fda0837fd60827fd2081820207f56a207e81f607c81ee07a7fb20797fae0787faa07781da07553c1fe981d1fe881cdfe781c9fe681c607052edfe17f8206f7f7e06e7f7a06d7f7606c51ca06b7f5e06a7f5a0697f560687f5206781993817f4dfd2 else (if page < 32 then 0x7d9609f7d9209e7d8e09d827084d7d81f5f826df5e826a09920a1f5d8261f5c825e0961b35f547d4e0957d4a09413d5f51824df50824a0910da5f497d220907d2a08f0785f457d1a08e01e5f44008d79d803e08d5c5600c823208b5a9a00a822a0098225683800a088800608780015fa else 0x8301fa382fdfa282f9fa182f4eaf7e6a0bc7e660bb7e620ba7e5e0b982e0df27e5a0b77e560b67e520b57e4e0b482ccd2f7e220b27e1e0b17e1a0b07e160af82b8b9582b60ac82ae0aa82a5f7e82a1f7d829df7c8299f7b82960a42869f717dc20a37dbe0a27dba0a17db60a02449f66)) else (if page < 34 then 0x838a0e1574dff38381ff2837d5927fc5ff083755847fb60dc836d5507f920da836549c7f6e0d8835d4337f660d67f620d583513d27f360d37f320d283452f67f2a0d07f260cd83312757f0a0cb7f060ca83251797eda0c87ed60c67ed20c540f1fb38311fb2830dfb1830a0c13e71fa4 else (if page < 35 then 0x72c1cb1727dca083e1ca1722a0f7722dc7e716a0f6716dc3c83d5c3d83d1c266fb9bef83ce0f26fc1b7183c5b726cba0f083bdb2d6c120ee6c15aa46a959d7675a0ed83b19d8661e0eb662193664d60ea83a59345e160e85d4a0e75bde007839966d80160e580120e45931ff9838dff8 else 0x84fa19384de13584cda4867759de662e215863a13284c218a84ba12c84a998c64ee21486ea15e857218484a6126848e213866213c84ea18384a2125848a212862612d84ae182849e124848593a63da21186da15a856217c848211e8472210863613184be17b847e11d846d8f572b9caf)))) else (if page < 42 then (if page < 39 then (if page < 37 then 0x854e1506e81b7588721c585aa16786ae14f853614b6dd9b346ccdb32886e1bb857e15d869614a851e144886a1b085561528692149851a14388661aa853a14c868e14885161426cc5ace6b3e218867614184fe19984f613b84e5aa869262178712169859a19484e213684d22168672140 else (if page < 38 then 0x340b3017402c72e1cb9729a222875617985de1d185d617385c5ca77256221875217885da1cc85c216e85b1c96717a220872e16f85b61c685ae1688595c5f887e1d085d21728702164858a16070a5bf46fd5bc66f1db9f887a1bf858e16186ca157855215188761b7856e15986c6156 else 0x28e4b9d0fc8b9b287d5ef318c2140980ef5094c956093c951317c25131589482d242502d109462d28b3c2ce4957016494124609130ac42b00a68851213c60615854b13b2086920f81d53aec86521684fe13d8261093004609181f3024c087021008000fc03c00e108d24b451102f8067)) else (if page < 40 then 0x6085819605d810603980b601580360017fc5f917de5f517cf5f357ca5ebd82260698115f08cc1336ccda4e9567533652b94ad15e64add5da26f9596564d5e1567d590244507f41e507641d522d4e6d4a148a949e41a104a410503d354ceed20c0d513accc8f323440d315c40b28ec3d2 else (if page < 41 then 0x6665ad86959a8d6b698ea69e18e968dd8e768d9a6063a1a5f68cd89c62cda1762a5a1369f98ab69d9a0e696d8aa6835a52693d7e55f8da0c5f89a0a68059ff6311951630591f629599666518a664718776b6d90666dd9af64019a1666189163fd99264098fe63f58a75f4d8a25f4588f else 0x24e8f013dfca1e284563b21bc4a92e2812949cda8e6a45bdd6a41a8f6f6dc827201b9e6e6dc476e75c716e71c6b6961a5a6e39b8d71b5a2d68c1b597131c4a6851b2c6ca9c4367d9a076c3da066c39c6e7141c4d6811c447101bda705db8a7055b896f61c136c2db0a6c25b08666d997))) else (if page < 45 then (if page < 43 then 0x67a422c2e043574c3c27d0d14343348489461bc0f208998365da914c60ec6ab5ee86ad1aa902627f06ee1490e5058886de0025fe368083630d6cb8d34f012c620529800316f55aa962e3c1968b383cdf454a8f7a0740d9c804a011803a0088019ffa804e010803600b800dfff7fddfe2 else (if page < 44 then 0x3949f6c3de57b2227d3d94b817f93e596e4050d15c52c81d2243519e4d1431f60e80085b717bf21b8b791ac586e22000f345b182c2dc4c34009d16d4f357be00943b7225c8a05fccd0653a01da2c4488f60e088167943480d617f234308ab45bd4b6592d83707519ec50a577808e40d6 else 0xd90fe7117ce2b6231090423d08e03b40ef60ad64a0d8162358a9a715fe09f727c835639dce7658c9171457d83c27e17bd0ed4b975d4558262d411162646be5fc423430a4a06281ca0145d4e3a0ee40d349c488749dc0e52fa57f724bcf7714943553e1d6e121e4b9a307812e04bc337)) else (if page < 47 then (if page < 46 then 0x1e6906a41486e04ed92670e6011241311fe1a8cec75f811ff4158d4833a96e70cc494e0ca8e5d3b3c35e306d04e0f103f64da905104c104900a105e426109242455470438f9030719a37e6dfc37f2dfce7f69fdc7fb9fb77d85f677f95fa556c478b2075f627fbc1d1282116e1ac16cf else 0x1a2d06030b8e511e70c2341c43301a250431db479e0cb035d415445d428190941b96214198fa049b506758d8211642088b49689d730b108242042714191417044c1141a0c38d30b4c2f0dad07c41f46da421d0723b3835241b068a418435f08406dd3b890774170ce934686ef0e24c22) else (if page < 48 then 0x3b079d416d53c1aa06a71a98a8b147505330a8c2b41e813e41b46881a182180cb904541ec132050079b412d04d11806d5008802a1b646db04086fb04547771de02c7627d524229d03f1b706d8410055b417c1880d416283e8906254c032d415c68741cd0460e650630e5d08b4819048 else 0x88c964859244460e090785eec88c21f8445222868541bc3810e50fa1006c40939d508034489dc282c9d90ca48260e48f9e0e4549d8339629085d0690cace641179042419443d))))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 24 then (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x5c544b00d00162f20037696c04b3e004420d1c44f137c87621dc07b039c0662ef8be96699ba34e99478596569711383b451dc0c503000c30fb9084011530f71143b34394431141003309c0009005014319e10e400099b305785bc22d4c0716ec52544542c74cc8098024c11703c8075 else (if page < 2 then 0x6bac912440c2670edc01945dddd02df92361298d99034cf6309a0275013400e0a24035006044b0460bdc766014a138866f77543760d3034b0bd005d03942d40b4c354017c03f4411a6400c427300ac0e8019d5dd61fc19512d5569054d30d11200170e6cb33112932306580f903e0e73 else 0x8d2cf425cac44543ac79b0bac34f0b5c0eb01aa34b0dad0fd8d2c71f1fdc8160a40277006845b30b43673b882ea207c34e0b580ea01a436a2ca82881abcee30310dac2ff85ac1144d9a3dd17560b482e80b9c0e4018028f0a382760a3428c0a2c28a26ac34d0b540e901a0dea7700443)) else (if page < 4 then 0x710e2016591711344608d2e34b8d2cbbc8d2e34b66fe34b21049ac09e4aae34e0d370b90d3634d4d3453c0061039829109b801b0be427f12a5c571fd4bea12d15f2733928c6584fc1438d6e5765c4dc34391351ff0f4b67006512210bdb0d643580bb02d803b006b42c4bd81cf234b else (if page < 5 then 0x4d1a34b8d2d34534ece6a0bb93340b684a843dc0ee01b4469554c68613a130b1a1cb1c0c44bbd071045642e037c09ec01e673c0d4667d75c0a4c27a0074011034867a032935e01f14814da0d3a8d2e34b8d2c2ed8d2c3500b6487855f40ed01b0509283234b0dfdc36209196d0e1c292 else 0x1201a15646588a623941b212883d203c80e38e95f0136c4996d944b805c8e6236a0e8932f448434f42f00d482dc0e340f001bc8298d2e34b2bce34b8d2c6a44cd53471a8e34b34f0af10c14e8a6b443510b6c2a603bc06e2fb634b209444902f1b700e297220a5027c007e23600e800a))) else (if page < 9 then (if page < 7 then 0x5d095de2370e4a12e8c042504bd9437c3758d2d3ab0de04d2797234b6a412315045c593ee44588d2cd3f1d502f20b7c0716970b288d2c04302ae34b6a48c1c12e4d716c6cd3e8d2c2f10b740f101c0486276469d6eb8f82236dbad113169809f80218d2c670467965b09f402039d848d else (if page < 8 then 0x17e40f301c80588d2c15164f88428d2e34b6b54e49530804e0090152122092a3ac8f6d116848549654098d2d88705d029622a002362213aa11b426d416634b5f8da95678234b09bd70e1fb234b53b94ed53b14eb53a94e953a14e75398aff018c2950a04bc400894152f7523a06d190d else 0x55604ae12d8ad06c55bab530234b8d2cb3c2cecb3a2ce4b383548b372cd8b350b8cafe2bf4afc2becafa2be4af82bdcaf62bd4b3d0194abf2af8abd2af0abb2ae8ab92ae09ad2adc29a2ad404c2accab100c8ab053be34b607634b8d2dba88d2cd40667a34b396c2f38d2c3530b78b03)) else (if page < 10 then 0x1cda1255688ee119418161ed8860d7c36614acac10a602833d34026071531a8d2c848709959a0319a948d2d06f20ec0c855bd53d35f153f7748ac05515cfa3544ec43540d4f3538d4d3530d32352cd4a35242e53520d4735180623514aad0a5c28255380257084402716047134894c3 else (if page < 11 then 0x1a244976cbce7c1ce234b8d2e34b1fcd0ae19f94088d2cac20a6428400a01ba5820f536c216d58d2e34b8d2e34b060ca0d12915468d2c82e004cec73b0cec23b04ec0009cebf3af8ebd3af0ebb34ccd552cfcb0058254f3129449d2d59a1324acd416c8c2f74c6c3560b81b2d111c0f4 else 0x19a414b350cd440bd99b103d80f71d786ab1ab476005b1cf9741dce82b1003600a9ab38d2c0cb46d445e6bd40426abcec50580d532cf8b018d2d4f109999383eb83710b1a34b35087368d2c3680bd403c0d542e103d407400bd0548d2e34b8d2cbc20d6a34b2b0c29b0a140cf00a5aa6)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0xdc8c1250740ce773c2878d2e34b8d2cdc76608c1105ac3738d2def576982698d2c1d03718dc52b149d41915b4760d067489d1968205d833644132a60c8b1176c9da776cd965738c8020e5c36d41c5d4742bdce67525d4a01d8e68121cb262c95333643dcdf6438ec635519b089c224b else (if page < 14 then 0x280ca5e8d2e34b2c1634b8d2e24c1d28a612c1234b8d2e34b3978e6662a066a8d2c7354ec234b8d2e34b2cd1e858d2e34b50696251ab075f8928a0a516a34b8d2e34b01ea34b5e5a24907bc3226a318dd8d2d8dc6378c1479ae2838d2d19111d2012304d76c0dd0dc811114356ee9151 else 0x5fea34b0da634b8d2e34b8d2cb2c8d2cb488d2e34b397234b8d2e34b8d2e34b8d2e34b8d2e34b397e34b8d2cd5b37a01a2399543b71562526e50b2b5b7e34b377cb478d2e34b356a251117e34b032634b0c2a34b356634b89415ef8d2cd58011224f2814a602c1e24e2810a5f2c1a24d)) else (if page < 16 then 0x434d10b4650a4b3b491c450ba34b0e188868d2e34b502a259464d0db48fa34b516634b3a850dd3a822583a7ced1895ce5a3a78ed036f6256070d0de3e2234b39648083a74ecf8954e582ff234b3a712518d2e2542d2a34b2d2523f35717598d2e34b00ee34b8d2e34b8d2e34b894d0ee else (if page < 17 then 0x2ed11cc4d5a260472da7057a8bde666c8044d5634b897c9004d5225e8d2e34b8d2e34b8d2d42b8d2d10f8d2e34b8d2d3af8d2d1978d2e34b8d2e25d435942d8d2e34b712234b443a34b897234b51090d54435407465a25b8d2e34b8d2e34b8d2d0d444311951fe56cc896852130b80d0 else 0x8d2da368d2e26a201d69d89a634b4eee2688d2d3ba53f634b204a34b5d4a34b504a34b8d2e34b8d2e26750a93a94ee634b8d2e34b899a34b4ea1ddd4ee14fc89954fb89914fa473e26347393588d2e2622074a4746b11cd4d5e34b8985731058941c8d2d8078d2d1ab8d2de76118d458))) else (if page < 21 then (if page < 19 then 0x8d2e34b8d2d84289cd841285627245262718d2d7b38d2d7b2601a26f5e9d7b1601634b8d2d9c489ba34b39917a65ec18045ebd80359ad66a8d2e26d59597df59a4f876db234b5a7e26c59556688d2cbe10df569e8d2e26b8d2e34b8d2db078d2e34b0dc109370880085950475599cbeb else (if page < 20 then 0x1000418d2ca128d2e34b4cbc0548d2e34b41ca34b8d2e34b70a1dce8d2ddd870940e38d2d44c201634b8d2da04683634b50800de68d62770d6e34b8d2da0368d19748d2e34b8d2e34b0e85954654627665cd950654d972285e275511d94f62059716538da98d2c35d60f98438d2e34b else 0x8d2c8218d2e34b8d2e34b8d2e34b201a34b8d2c9e52b2227e27449e489f49d06a0a34b8d2e34b8d2e34b8d2dae82b1a27c1f9d8a721609b889ec66e492e34b0e2234b8d2e34b1f9885726de27a36c49b62f0634b8d2e27938ec02c8d2c43e10f634b8d2c6468d2e34b6b3634b5536278)) else (if page < 22 then 0x8d2cf4a480634b8d2e34b8d2cfa041b036e8d2e34b8d2e34b8d2d63b8d2e34b8a18e023e7d44f41ae2858d2e34b41aa2846b622828d2e34b8a06280501627f43a634b11a8739274d0f0279a34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2d7498d2e34b3e38f8f8d2e34b244c864 else (if page < 23 then 0x8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8a2234b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2cfa141b634b8d2e34b8d2e34b8a1e34b8d2e34b else 0x8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2c0898d2e34b8d2e34b8d2e34b8d2c47803456ce0e056db8d2c46c8a3234b5c6db17111a34b8d2d14845592628a2d14709c9155498628a4519154498228955314308d2e34b8d2e34b3e8a34b8d2e34b8d2d06e))))) else (if page < 36 then (if page < 30 then (if page < 27 then (if page < 25 then 0x8d2e34b8d2e34b8d2d05e8d2d2118d2e34b8d2e34b12091b346d046111bc38007c51d743a0de911f80b702e0de78d2d710504c0b90df90e76b3234b8d2e34b8d2e34b8d2c450364e34b8d2d0da8d2d0d96e7ce618d2d0d88d2e34b455e34b50dc0c7099480a11da34b0230d638d2e34b else (if page < 26 then 0x1fca34b0d704398a4234b8d2e34b8d2e34b8d2d14a8d2e34b8d2e34b1d853008d2d3058d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e28e8d2e34b8d2e34b8d2e34b8d2e34b8d2d43450fe34b4bfe34b4c1228d8d2c3898d2e34b8d2e34b8d2e34b04d073b37ea34b659234b20d4481 else 0x8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2d6008d2e34b8d2e34b8d2e34b8d2e34b8d2d3018d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2d3068d2e34b8d2e34b)) else (if page < 28 then 0x7c3df112b1c9d27c949b97bd02a1674d1584c2176b58098ad62b97b45f817e25be9574666229e665d9f563998f463dcd5d63cd8f664fd8e58a6d7e12c222995be576a655629868396f88a59573580629455ca34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b else (if page < 29 then 0x7c49f1d7c99f327891f337cd1ec07b05e867a59e977a65e9a787de2578bde3078c5ca678cde3476e9ce7752ddbb7591d66759dce07401d0e7435d0c73a5cfb7421d117449d137279cb5729dcb972e9cbb72f5cbe82e209f828209381a204d813a03180cdff77fc5ff87c31f6e7dc1f24 else 0x4c1e2954c0d21245917de779a0cf83460d282e60bf83020c2830e0aa82ae0ad82ba0b081b207381ca0b181b607681de07880ca03980e203480ee03c7ff5ffe80020017f39fcd7f41fd17c69f967e75fa47e95fa67ea5faa7eadf077c35f6f7dc5f757dd9f787de5f1c7c41f2e7cb5f2c))) else (if page < 33 then (if page < 31 then 0x8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2caee8d2ddc843a965e5d797fc5fec3830e083840dedacf2bac3850ddc37a381d59365a40bb02f40cc0335302 else (if page < 32 then 0x8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b else 0x8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b)) else (if page < 34 then 0x8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b else (if page < 35 then 0x8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b else 0x8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b)))) else (if page < 42 then (if page < 39 then (if page < 37 then 0x8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b else (if page < 38 then 0x8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b else 0x8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b)) else (if page < 40 then 0x8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2d75b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b else (if page < 41 then 0x8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2c6888d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b else 0x8d2e34b490234b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b234234b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b))) else (if page < 45 then (if page < 43 then 0x8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2d9a98d2e34b8d2c03d8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b50c46938d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b else (if page < 44 then 0x8d2e34b8d2e34b4c9634b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2d33f8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2d4248d2e34b515234b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b5e3e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b else 0x8d2e34b8d2e34b8d2e34b8d2e34b5da634b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b57d234b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2d5dc8d2e34b8d2d4258d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b)) else (if page < 47 then (if page < 46 then 0x8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b28aa34b8d2e34b8d2d75d8d2e34b8d2e34b8d2e34b3e0634b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b else 0x8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b3a4a34b8d2e34b8d2e34b8d2e34b8d2e34b8d2c0dd8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2d5f58d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2d8ab8d2e34b) else (if page < 48 then 0x8d2e34b8d2e34b8d2e34b8d2cdae8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2c7718d2e34b39d634b8d2e34b8d2e34b8d2e34b8d2d1b18d2d6e28d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2d6e18d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b else 0x234b50c9b631a4234b8d2e34b8d2c49c8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2cb5f8d2e34b512634b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b8d2e34b))))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 24 then (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then (0x3700f806402f15087c5421b15081d902a806402b1404a00d003801800a80480091404a015003801800a80480091404a015006801c00a80480092a05500a8016a80d402a0059502a807402b5406a01d00aca81540320159501a806402b5406a01900aea01900a80162210788841708144042011880140060020008803801800888024006002000880380180088802400a002000880380180088802400a003000880380180088802400a0030010004401c00c8802400a0030010004401c0088802400a00300100044018008de04f017803e4411e011007d1027804401f0e04700b803c010007802800d0e047013803c010007802800d0e047013805c01e007802800d1e04f017803e780bc03e00f9e02f007801e3c09e011007c780bc02200f9e02f008803e3c03e011007cf00f804401f7807c02200f8684261a10386023009801c008003401400484840f4812405200984032011004c2011002800c004001200600242011004800c00400120060024481240520098902480640131202900c8026480a4032009890248044013120290088026480a40220098900c804401324032011004d2019008802648044012005c8044012005c804401200783021808c02600b003801000782021008802400a0030010005,0xe920e650e4f0e390e230df50d910d2d0cc90c9a0c6c0c3d0c0f0be00bb10b830b560b400b2a0afc0a980a3409d0096c090808a40840081207e307b5075106ed0689065a062c05fe05cf05a005720543051504e804d204bc04580442041403e70383031f02f002c1029202640235020601d801a9017b014e012000f400c800640000) else (if page < 2 then (0x2a40d2029004e901c80a401352069014809e4e11b93843e4e103fc06e02f013c9814c06601b00b804e0220035380dc05e027a701b80a404fb80a404e007a701780a404f9c05e029013de029013801f701780a404f2508dc9422b25081c9014806401a00a004a02200248421b21081c08184082021a1030810404384082021008e1020808403384042019008c101080640238408202100ee1020808403f0807c0320118f84663e1118f841e3e1058f02780bc03e010007c02c00e8e84663a1118e84163809c02e00f004001d00a0032361178d84563610f8d8436361098c8446321078c8417081640420198c026007002000c80580280088c02600b003800c80580280088c02600b0038010006402c0088c02600b003801000640280089902c806402b6404201900ac5c21f17081c5812c03600f006002e0120034b815c06e017ae03700b801e5c0ae01900bd701b806402f5c032017003ee01900b801eb807c032017,0xb120ae30ab50a860a700a5a0a440a1709b309840955092808f908cb089e0871085b0845082f07cb07b5079f07700741071306e506b70689065b062d060005ea05d405be05a80544052e05180502049e04880472045c04460430041a040403ee03c0035c02f802940230020101d301bd01a70143011400e600b70089005b002e0000) else (0x13605b01d807c03801b80c802d3605b01d807c03801b809802ddc06e03300bdb80dc066027ee037019809ff01b80cc02f35096cd423f3508ecd420f35082cd016803c01c00d406402400a4d016807401e00e006a0320124d016807401e00e006a03200a4d016807401e00e006a02400a5a81d406a015b503a80d4067d406a03300accc2573308dccc2073205901c807403401980880253205901c807403601980880256603b01a80cfb01b80d40672f096cbc2532f08fcbc23b2f083cbc20b2e05700f806002f015009801d2e05701b807c03001780a804d2e05701b806002f015009801d2e05701b807c03001780a801d2e05701b807c030017809801d5e06f017803ebc07e02f007ef01f80bc01fbc05e027007ef01f80bc04ff80bc04e00fde02f015803f780fc05e02b9684765a1199684465a107968416561279584865611b95845e5611595843e561099502a80d403a01700ac04400a94847e5211d94841e521059402a007003001480980480089402a00d003801800a404c0249402a00d003801800a4048008,0xc490be50b810b530b240af60ac90ab30a9d0a870a710a5b09f70993092f08cb089c086d083f0829081307fd07990735070606d906c306ad06970681066b065505f1058d052904c504610432040303d503a70379034c031e02f002da02c402ae02980282026c02560240022a021401fe01e80184016e01580142012c00c800640000))) else (if page < 4 then (0x9f840f0417e04101fdf81fc07e02fbf01f80dc05ffc07e037017df81fc08203fbf02080fc05ffc08203f017c101f80bc03f7e04101f80dff810407e0378203f01b80bff810407e03b8203f01d80be080fc0760379e84867a11b9e02f00f804001e80e806801c9d84d67612f9d84b6761299d8466761119d841e761059d02e80f403e01e00ec06402a9c84ae7211b9c840ee40f203900cdc81e4072029b901c80a4033e407202900cdc81e4082039b902080e4033e408203900cdc8104072029f204101c80a6080e4052019f203901a8066e4072035014f901c80d4053c80d4052019f204101c80d6080e406a0198203901a80a6e40f203901bdc80e406e019f203901b8067901b80a4033e408203901bc101c80dc03304072037014f203701a80666e12f9b84b66e11d9b841e6e105fe07701f80de080fc0720379b02d807c03801b80c804c0169b02d80ec03e01c00dc064026,0xa9c0a860a570a2809f909cb099c096d093f091108e208b408860858082a07fc07e607d0076c07560740072a071406fe06e806d206bc06580642062c061605e705b80589055b052c04fd04cf04a004720444041603e703b9038c035e0330030202d302a402760249021b01ed01bf0192017c01660150013a012400f600c800640000) else (if page < 5 then (0x19604f026812f5813c09a04bb604f026812e92141a484ee92135a484b692129a4847692119a4844692107a48417c81a40b2049e20690288127081640a2049a401a00b00500248118088008a403200d0058028012408c044a403200b00500248118088008a403200d00500248118088008a403200d00580248118088008a403200d00580280124088008c90348164093a40b2049004e481a40a2049c902c81440934708dd1c20746063019809c048023810800d4606301980ac048023810800d9c0ae04f023e3813c092047a284ae8a11ba2840e880c4032015009804502100131409a045002e2815409a045aa04d0228017140aa049022d5024811400b8a04d0248116a8134092045a084ee82137a084d68212fa084b682129a0847e8211da0846682111a0841e82105a0020008203e01e00e0060020a0030008203e01e00e0060020a0030010004101f00f0070030a0030010004101f00f0060020a0030010004101f00e0060020a0030010004101e00e0060020c104081040438204101f80867e12b,0xc150be60bb80b8a0b740b5e0b480b320b1c0b060af00ada0ac40aae0a800a520a2409c0095c08f80894083007cc079d076f0740071106fb06e50681061d05ef05c005aa0594057e051a04eb04bc048e045f0431040203d403be03a80392037c03660350033a0324030e02f802e202cc0268020401a0013c00d80074004500160000) else (0x3881840a2011e20510248047440c2051024e10288124023c40c2051024f10288134023840a204d008f1030814409ba2051026812688134092011c205102681278814409e011c20510278047881840a204fa204f02480470814409e049a204f02680470814409e04da204f02681269e14da785269e141a784ee9e12da7847e9e11da784469e107a784170817c0a204fa703380dc05e028013c094046a703380bc050027812808c00ea703380dc050027812808c00ea703380dc05e028013c09400ea703380dc05e028013c08c00ecf037813c01fbc0be04f007ef02f813c0974d0a4d342834d09dd3426b4d097d3425b4d094d3423f4d08ed342234d083d3420b4c03601700a004d02501100194c06601b00a004d02501100194c06601b00b805002681280194c06601b00b804d02501100194c06601b00b805002681100199a05d0288136e8134096045a204d02580369612ba5846e96103cf065813c0979605b026812f5816c09a04b,0xb4a0b1c0aee0abf0a910a630a350a0709d909aa097c094e092008f208c408960868083a080c07de07c807b2079c07860770075a0744072e0718070206d40670060c05a8054404e004b104830455043f0429041303fd03e703d103bb03a5038f03790363034d02e90285022101bd0159012a00fc00ce00b800a2008c005d002e0000)))) else (if page < 9 then (if page < 7 then (0xd903c81840b3e40c205900cec81840b2049c20590248067c81840b2049f205902a8066c8154092019f205902a8127640c205902ae102c8154033e40c205902ae102c8154093e40b205700cd902b8124033840b205700cf903081640af840b2057024d902b8154033e40b205702ae102c815c0ab570aad5c293570a0d5c2775709bd5c25b57083d5c20b840be05902bd581ac07602f01600ae0520235581ac07602f01600ae05200b5581ac07602c015c0a404600b5581ac07602f01600ae04600b6b81dc0ae047ee057029811fb817c0ae053aa8536aa149aa8506aa13baa84d6aa12daa8476aa107aa8416a807402e01600aa0520220052a80d403a01700b00550290112a80d402e01600aa0520220052a80d403a01700b00550290052a80d403a01600aa0520220052a80d403a01700aa0520220052a80d403a01700b00550220053a815408a015d503a81640ab5308dd4c2075206901c80b40540298108025a605702a814f9815c0aa053b605702a814ea211ba8840f440c2051008e881c40c2051,0xc180be90bbb0b8c0b5e0b300b020ad40aa60a770a490a1b09ed09bf099109630935090708d908ab087d08670851083b0825080f07f907e307cd079f073b06d70673060f05e005b20584056e05580542052c0516050004ea04d404be045a03f60392032e02ca0266020201d401a5018f0179011500e600b8008a0074005e002f0000) else (if page < 8 then (0x58422361083d8420b6004001840bc05c02c01400416007002000c205e02e01600a16007001840bc05c02c01400416007002000c205e02e01600416007002000c205e02e01400416007002000c205e02c01400416007002000c205c02c0140041840ba059010e102f8164043840be05d02cd7c24b5f081f0837c0c205ffe05f02b813f7c0fe06102fff030817c03fbe06102f813f0817c09e01ffe06102f813f7c0c205f02bff030817c0af840be057027ff030817c0b7840be05b027d742575d08dd742070207d0308176b80dc03001740b40540260073740ba055026fd02e815409bba06102e81370817409a01dfa06102e8137740c205d02afd03081740ab840ba055026fd02e816c09bf40ba05b02afd03081740b7840ba05b026d6c2af5b0aad6c29f5b0a6d6c2935b0a0d6c2535b08cd6c2235b082d681b407a02f01700b60520255642575908dd6422b59081c081e40c2059ac03600f005902b0150090018d902c8124033e40b204900cec81840b2019,0xb970b810b6b0b550af10a8d0a2909c5096108fd0899086b083d080f07f907e307b407860757072906fa06cc069e066f0641061305e505b705a1058b0575054604e204b304850456042803fa03cb039d036f0341031302e502b702a1028b0275025f02490233021d020701f101db01770161014b0135011f00f0008c005d002f0000) else (0x790348124053d207103480a7a40e2069024f10348124053d207903881a7c81c40d2029f20710348127c81a40ca029f206903380a6ce161b38526ce141b384dece12fb384b6ce129b38466ce111b303980ec06e034019c08c026b28586ca155b28536ca149b28506ca135b284beca129b28466ca111b28416c80e403a01b00d00650220092c615fb18576c6159b1854ec6151b1852ec6147b18516c613db184e6c612bb1849ec6125b1845ec6115b18436c6109b0856ec2157b08556c214fb08536c2149b08506c213bb084dec2135b084bec212db084a6c211fb08476c2119,0x6f706c9069a066b063d060e05e005b2058405560540052a051404fe04e804d204bc04a60490042c0416040003ea03d403be03a80392037c03660350033a02d602c002aa0294027e02680252023c0226021001fa01e401ce01b801a2018c01760160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000))) else (if page < 10 then (0xb88416e008003881b80d806802800c2e00f004001c40dc06c0340142e00f004001c40dc06c03400c2e00f003881b80d806802800c2e00f004001c40dc06c02800c2e00f004001c40d806802800c3c40e2069028f882040e2069f103881bc0d3c40de069028dbc2c76f095dbc2376f08adbc207e20ef03881bedc0ee03801bc0d406602700bbbc0de04f017f781fc0de02fef03f81bc09ffc0de04f017ff037819c05ffc0de067027ef035813c05ffc0de06b017ff03781ac09fde07103780bfbc0e206f027f1037813c05fde07f03881bff81c40de02ffe071037813eda163b68546d80ec03e01c00da06a0320132d6161b5856ed6155b5853ed614db58526d6141b584eed6137b584d6d612fb584b6d6129b58466d6111b58416d40ea03d01b80d806b02500aad2163b484aed211bb48426d2103f107481c40d36807401e00e006903301900516807401c00d20660320120051d206902480a7a40f2069014f481e40d2049,0xb280b120aae0a4a09e60982091e08ba088b085c082d07ff07e907d307bd07a70791076206fe06cf06a006710643061505e705b9058b055d052e04ff04d104a2047404460430041a03b603a0038a0374035e03480332031c030602f002da02c402ae02980282026c025601f201dc01c601b0019a0184015500f1008d005e002f0000) else (if page < 11 then (0x5d81ec07e03b81c80cc05601b7b81dc0ae037f703f81dc0affc0ee05701bfb81e40ee037f703c81dc0afe40ee05701bf903b819c0afee07f03c81dff81e40ee037fe07903b815ff81e40ee067f2077039815eea163ba84aeea11bba840fd40ea05501afa81f40ea035f503e81d40abf40ea05501afa81e40ea035f503c81d40abe40ea05501af903a819406be40ea06502afa81f40f2075fa07903a80d7e81e40ea055fa07903a8197c81d40e6035f20750398157e81e40ea073b985c6e6161b9855ee6155b98506e613bb984dee6135b984a6e6119b98446e40f203d01d80e807302900cae216bb8859ee2165b88586e215bb88556e214fb88536e2149b88506e213bb884d6e212db884a6e211fb88476e2119b88446e2107,0x8c708630834080507d707a80779074b071d06ee06c00692066406360620060a05f405de05af05800551052304f404c504970469043b040c03de03b003820354032602f802e202cc02b602a0028a0274025e02480232021c020601a2018c01760160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000) else (0x2fa149be8506fa13bbe84b6fa11dbe8446fa107be8416f808003e81e80e806c02e00f2f80fc04001f40f407403600f2f80fc04001f40e806c02e00f3f40fa07b02efd03d81d40bb7b0b1dec27b7b095dec2377b086dec207fa0fb03e81eef40fa03f01f00f607202d00eaf40fa03e01ec0e406a02d00ebec0fe07b02dff03d81ac0b7f607f03e81eff81f40f603bfe07d03d816ef2173bc85c6f216bbc859ef2165bc8586f215bbc855ef2155bc853ef214dbc8526f2141bc84eef2137bc84d6f212fbc84b6f2129bc847ef211dbc841ef2105bc03e010007903b01d00d0058bc03e010007903b01d00d0038bc03e010007903b01d00b0038bc03e010007903b01a00b0038bc03e010007903a01a00b0038f206902c80e7c81dc0ea059f207703a81a6ee163bb84aeee11bbb8456ee103bb03d80f007703901980ac036,0x9e609d009ba09a4098e09780962094c093608d2086e080a07db07ad07970781076b0755073f072906fa06960632060305d505a60578054a0534051e050804f204dc04c604b0049a0484046e04580442042c0416040003ea03d403be03a80392037c0366035002ec0288022401c0015c012e010000d200bc00a60090007a00640000))))) else (if page < 18 then (if page < 15 then (if page < 13 then (0x2bc12208f007e782bc12208f9f048823c01f9e09f048823ebc13e091047c8823c10e00fcf048823c10f5e091047821e7c12208f043e402a01300900448210011920990488226a4132091044e48264112085c904c822410f880a404a02301100850026042c781081c04102079030c081e40c20418082040fa0418103e81840830104081f40e30207d0388106040fa071030c081f40f20418103e81e40c30207d03c81c6040fe061020c081fc0e20618103f81e40830207f03c8186040fe07d020c081fc0fa0618103f81f40e30207f03e81e6fe179bf85cefe16bbf859efe161bf856efe157bf853efe14dbf8506fe13bbf84befe12dbf847efe107bf8416fc0fe04001fc0f4076037017afc0fe04001fc0f407602f00fafc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fbf81ec0de05ffe07b03b817efa173be85c6fa16bbe8596fa161be8556fa14d,0xa720a430a1409e509b609870958092908fa08cb08750846081707e807b90763074d0737070706d806a806790649061a05eb05bc058d055e052f050004d104a204730444041503e603d003ba03a4038e03780362034c03360320030a02f402de02c802b2029c0286022201be015a00f600c8009a0084006e00580042002c00160000) else (if page < 14 then (0xa104e8264123b80bc050027412808c00e5c028013209604a0220031b00a004c825812808800c6c02e013209604a0220031b00b8050026412c08800c6c02e014009904a0220031b20a104c8066e414209900cd08264112019b90508264113b20b904c82576417209904bec826412e095b904c825c12b720b704c825f5c12e08700beb82dc12e087d704c825c02f6e09904b805f5c16e09904bcc825c10e017d704c825c10f6e09904b821f5c13e09904bdb827c1320979f04c825c10f720b504c82575013809804a8248108014d405a027012a09204200535413a09500ada827412a015d505a827412b3a09504280575413a095042ea826412a015b504c825402baa0b504c82566412a08500aea826412a085b504c825410b3a09904a80575413a09904ada82741320959d04c825410ba00b0050024411c08c04458028012208e0460220021a00a004882381180880086802c012208e0460220021a00b0050024411c08c0086802c0140091046022002142091044804744162091047e8833c12208fce057024011e08a043003b3815c09e047822810c00ecf057823c01f9e0af04f823f3c11e087007d7823c10e00fcf057823c10f9e09f047821ebc13e08f043e7824411e00f,0xe300e010dab0d550cff0ca90c530bfd0bce0b9f0b700b410b120ae30ab40a850a560a2709f809c9099a096b093c090d08de08af08800851082207cc07760747071806e906ba068b065c062d05fe05cf05a005710542051304e404b5045f040903b3035d030702b102820253022401ce01780149011a00eb00bc008d005e002f0000) else (0x2fc1720b7053dc82dc166037f705c82dc167720b7059829fd01780b805a82c8148094bc05c02d41640a404a00d3d01780b805a82c8148034f405e02e016a0b204a00d3d01780b50590290128034f405e02e016a0a404a00d3d41720b501afa82e416a0b3b905b82d4167e60b705980ceec16e0b3019f982d4166033b705a82cc067e60b705a82ceec16e0b5059ff83bc17e0afee05f02c015e0aa053023af81600af055029811c02eee05f02c015e0aa05300bbb81600af055029811c02eee05f02c015e0aa04700bbb817c0b0057829811c02eef057823c05fde0bf05780bfbc17e0af047df82bc14e08fef05782ac11fde0bf05782afbc15e0ab053df82bc1560a7ea05d02b81560a204500aba01700b00548298148088b805802a414c0a404400a3a01700b00548298148028e805802a414c0a404400a3a01700b00548290110028e905c82a414b720b7054829f9816c0ae054029c144086e605702a014e0a2043009abc14e087013f382bc14e087b7057829c04f6e0af053821ea414e087013db82a414e087af054829c04fce0af054829ebc1520a7043db82bc1520a7e405a02a014a0a20420093801800a104f0260120020e10508274043820a104e8087841820a104ed08274122021e10508274123820a104e82478414209d04ce0828413a099,0xf1a0eeb0ebc0e8d0e5e0e080db20d5c0d060cb00c5a0c2b0bfc0bcd0b9e0b6f0b400b110ae20ab30a840a2e09d80982092c08d608800851082207f307c4079507660737070806b2065c060605b0055a050404d504a6045003fa03cb039c036d033e030f02e002b102820253022401ce01780149011a00eb00bc008d005e002f0000))) else (if page < 16 then (0x2020c105c8287041720b1050e082fc1720a18083fc1820bffe06002fc1740b604f00fbf81800bf05d02b813c03efe05f82e816c0ae04f00fbfc17e0af01fff82fc16e03fbf05b82bc07ffe0bf05b82bffc17e0bb05bff830417e03fff06082fc15f820bf05b80fffc1820bf05be082fc16e0affa05f02f01760b205500ea020f906082e7e01800b905b02d0150038f806002e416c0b404c00e3e01720b605a02a0130038f806002e416c0a804c00e3e417209901cfc82e4152039b90548264073f20b90548267e41820b901ce082e4132039f906082e4133820b905480e7e41820b9054e082e4152099f905c82d4133f20b905a82a6e416a0a904cfc83041720b5c105c82d4133820b905a82a7e41720b701cfc82e416e099b905b82a4073f20b905b82a6e416e0a904ce082e416e039f906082e416f820b905b8267041720b7054fc82e416e0b5b905b82d4133720b705a82a7041720b705afc83dc1720b7c105f82e416f7c0b805b82c814c09601b7b02f81700b7059029806dec0b805b82c814c09601b7b02f81700b7053025806dec0be05b82c814c09601b5f82dc14e097f705b82cc12f7e0b7059825efc16e0b3053df82e416e097,0xdbe0d8e0d5f0d300d000caa0c540bfe0bcf0ba00b710b420b130ae40ab50a860a570a2809d209a2094c08f608a0084a081b07ec07bd078e075f0730070106d206a306740645061605e705b80589055a052b04fc04cd049e046f0440041103e203b303840355032602f702c80299024301ed0197014100eb00bc008d005e002f0000) else (if page < 17 then (0xdf067832c18fd80dc06803341940c404676034019a0ca0620230099d80dc068033419408c02676037019a0ca0620230099d80dc068033418808c0266e83341960c5d10678334197d40da06703301960c20457503681980cb0610228095d40da067032c18408a02575836c19e0cbeb0678334197f20e906c8327a01b00d00648318188088e806c03401920c60620123601a00c90630310110048e8068032418c0c40440123a01b00c90630310110048e806c03401920c60440123a01b00d00648310110048e906c8324093d20d90688327641920c5044f483641920c5e9068832418bb20d10648317a41b20c9063ec83441920c7c90638314113d20c90638317641920c7062e8832418e0c5e6067032018e0c2043011b5c19e0c7043f3835c19e0c7c9063821c08fce0c9063821f5c1920c7023eb832418e087e706b832418f9e0c9063821f9c19e0c9063eb833c1920c7d906a832418bc80cc06403141840840227203501900c50610210089c80d406603141840840226a833418a085e506a833418b920c50428117941920c5042ea832418a045d5064831410bca0d50648317341920c5042f283341920c5d5066832418b0006082f81780b805802830417c0bc05c02c014004080030417c0bc05c02c00810006082f81780b80500102000c105f02f01600a00204001820bc05c02c0140040,0xf940f650f0f0eb90e630e0d0db70d880d590d030cad0c570c280bf90bca0b740b1e0ac80a720a1c09c609700941091208e308b408850856082707f807c9079a076b073c06e606b706880659062a05fb05cc059d056e053f051004e1048b043503df03b003810352032302f402c5029602670238020901b2015c010500ae00570000) else (0x35c1a60c704bfb835c1a60c7df06b834c0afbe0d7069831ff41ea0dd06afc83d41b20d5f406e03601aa0d20620253d01b80d806a8348188054dc06c03541a40c404a0153d01b80d806a8348128054f406c03541a40c404a0153d01b80d50690310128054f406e03601aa0c404a01535418a09502afa835418a055f506a831412bba0d50628157741aa0c504aec835412a055d506982540abea0d50698257541a60c504aee83541a6095f7079835c1a7b20d706a834fc81b40d40698308124052f206d03581a60c2049014b5c1aa0d3029f9835c1aa0d3db06b83541a7e20e1068824744192091028f88344192051f10688324123c20d10648247c41c20d1064f8834419a051f10688334123c20d10668247c41c20d1066e88334192091f10688334193c20d10668327c41a20cf048e8833c192091f1068833c193c20d106783274419e0cd048f8834419e0cde1068833c19ba20cf0668327b81bc0d0067832818c04ede068033c1940c6047013bb81a00cf065031811c04eee06f034019e0ca047013bb81bc0d0067831811c04edf067823c09fde0df067823fbc19e0c7047f7837c19e0c7ef067832c11fbe0cf065823f3c1960c7047f7833c1960c7,0xde20db30d840d550d260cf70cc80c720c1c0bc60b700b1a0ac40a6e0a3f0a1009e109b209830954092508f608c708980869083a07e4078e075f0730070106d206a306740645061605e705b80589055a052b04fc04cd049e046f0440041103e203b303840355032602d0027a022401ce01780149011a00eb00bc008d005e002f0000)))) else (if page < 21 then (if page < 19 then (0x1be0d7067817ffc1be0db067ff837c1b60d7ff070837c0bfc20df067817ffc1c20df067f0837c1ae05fff070837c1afc20df06b833ff01c00dd06d035019805ce006e83681a80cc04e0173f41ba0cd04efe83741aa05dfd06e835413bba0d50668277841ba09d02efe83841ba09de106e833413bc20dd06a8277f41ba0db06afd03781b80db06903280b5f00e006c83581a809802c7c8364132059d906482640b3f20d90648167e41b20c904cfc83841b2059e106c83240b3c20d90648267e41c20d9064fc83641aa099d906a83240b3b20d50648267e41b20d5064f083641aa099f907083641abc20d906a8327e41b20d704cec835c192059d906b8324133f20d906b8327841b20d704cfc83841b20d7e106c835c193b20d706a8267e41b20d706aec835c1aa0c9e106c835c1abfe0f706f835f841be0d906bfb03781b00d7069031812dec0de06c035c1a40c602b6f03601ae0d206302580adec0de06c035c1a409602b7b03601ae0d206302580adec0de06c035c18c09602b7b03781ae0d206302580adae0c704b815fdc1ae0c702bfb835c18e097f706f835c12fbe0d7063825fdc1be0d7063eb834c18e057,0xd6d0d3e0d0f0ce00cb10c820c530c240bf50bc60b700b1a0aeb0abc0a8d0a5e0a2f0a0009d109a20973091d08c708980869083a080b07dc07ad077e074f072006f106c2069306640635060605d705a80579054a051b04ec04bd048e045f0430040103d203a3034d02f702a1024b01f5019f0149011a00eb00bc008d005e002f0000) else (if page < 20 then (0x3f81e00ef075033815c06efe07803bc1cc0ce05701bbf81de0ea073033815c06eef06782bc0dffe0ef05781bffc1de0cf037f7839c15e06fef073833c15ffe0ef07381bffc1de0e7067f783ac19e0afff07783ac15ffe0ef075833fc41de0af037f883bc19e06ff1077833c15ffe0f107781bffc1e20ef057ff83c41de0cff1077839c19ffe0f1077839fc41de0eb037f883bc1d60cfff07883bc1d7f40ee07603ac1940aa0354041f20f1074fc03c01d20e607203200d1f00f007483981c80a80347c03a41cc0e406402a00d1d20c905481a7e41d20c9034fc83a41920a9f107482a40d3e20e906481a7c41d20c9054fc83c41d2069f907883a4153f20f10748327c41d20e5064f4839c1920a9f1074839c193ec0ee074039c18c0a60334001c20de06e03601a00a08003841bc0dc06c03400c1c20de06e03601a00a00304001c20de06e03601400608003841bc0dc06802800c10007083781b00d00500182000e106e03601a00a00304041c20a1030f08344142061e106c82840c30107083640c30107083641430107083641a3c20df0508186020e106f8287841be0d9050ff03801be0da06b03380bdfc0e006f83681ac09e02f7f03801be0da06702780bdfe0df067817ffc1be0d702fff837c1ae09f,0xe8a0e340dde0d880d590d2a0cfb0ccc0c9d0c6e0c3f0c100be10bb20b830b540b250af60ac70a980a690a3a0a0b09dc09ad0957092708d1087b082507f607c707980769073a070b06dc06ad067e064f062005f1059b054404ed0497044003e90392033b030b02dc02ad027d024d021d01ee01be018f013900e3008d005e002f0000) else (0x4041fa0f506efe83ec1ea0dd8083fc1fa0fbff07d83cc1b7fa0fb07582eff41f60eb06dfe83ec1e607bfd07d83cc177fa0fb079836ffc1fa0fb075ff83f41f60f38003e41ec0f407403600f10007c83d81e80e805c01e2000f907b03d01b00b803c7c83d81e80e806c02e00f10007c83d81d00d805c01e2000f907a03a01b00b803c7c83dc1d20d98083fc1f20f7fe07c03dc1e40e606b01dbf81f00f7079039816c076ff07b82dc0effe0f706b82dffc1ee0e705bff83dc1e60b7ff07b83cc1aff20f705b81dfe41ee0d705bfc83dc1ce0b7f907b839c1affe0f907b81dffc1f20f705bff83e41ee0d7f907b83cc16ff20f7079835fe01ea0f20720350168074fd07a82d40ebfa0f506a81d7f41ea0d505afe83d41ca0d5f907a82d40ebf20f506a81d7e41ea0d505afc83d41ca0d5fd07c83d416bfa0f907a8357d41e60d505afe83d41e60b5fd07a83cc1abf20f507981d7e41ea0f305afc83d41e60d5fa07b03d01e60d205901ca000f107703b01d00d00584001e20ee07603a0160070f107703b01d00d005801c2000f107703b01a00b00384001e20ee07403401600708003c41d80e806802c00e10107883a4163e20ef07482c6020f107783a6020ff07883bff81e00ef075039815c06e,0xe670e370e080dd80da90d7a0d4b0d1c0ced0cbe0c8f0c600c090bb20b5b0b050aae0a570a2809f809a2094c091d08ee08bf089008610832080307d407a507760747071806e906ba06640635060605d705a80579054a051b04ec04bd048e045f0430040103d203a30374031e02c70270021a01c3016c011500e500b6008600560000))) else (if page < 22 then (0x312088c48022000fe07e83f01f60fa07c03dc1e80f007783b81d80eb07503a41d00e707303941c80e307103801be0dc06d83681b20d706a034c1a00cc06583281900c70622000ff07f03f01f60fa07c03dc1e80f007783b81d80eb07503a41d00e707303941c80e307103801be0dc06d83681b20d706a034c1a00cc06583281900c70622000ff07f03f41f80fb07d03e01e80f007783b81d80eb07503a41d00e707303941c80e307103801be0dc06d83681b20d706a034c1a00cc06583281900c70622000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07503a41d00e707303941c80e307103801be0dc06d83681b20d706a034c1a00cc06583281900c70622000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d00e707303941c80e307103801be0dc06d83681b20d706a034c1a00cc06583281900c70622000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807303941c80e307103801be0dc06d83681b20d706a034c1a00cc06583281900c70622000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807383981c80e307103801be0dc06d83681b20d706a034c1a00cc06583281900c70622000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807383981ca0e407183881c00dc06d83681b20d706a034c1a00cc06583281900c70622000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807383981ca0e407183881c00df06e036c1b40d706a034c1a00cc06583281900c70622000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807383981ca0e407183881c00df06e036c1b40d906a034c1a00cc06583281900c70622000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807383981ca0e407183881c00df06e036c1b40d906b834c1a00cc06583281900c70622000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807383981ca0e407183881c00df06e036c1b40d906b83501a00cc06583281900c70622000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807383981ca0e407183881c00df06e036c1b40d906b83501a60d0066032c1900c70622000ff07f03f41f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807383981ca0e407183881c00df06e036c1b40d906b83501a60d0066032c1940c8063a020fe07e03e01c00c00404041fc0f807803801800808083841820818083c41820818083c41c20c18083e41c20c18083e41e20c18083e41e20e18083f41e20818083f41e20c18083f41e20e18083f41f20c18083f41f20f18083fc1c20c18083fc1e20818083fc1e20c18083fc1e20e18083fc1f20c18083fc1f20e18083fc1f20f18083fc1fa0c18083fc1fa0f18083fc1fa0f98003fc1f40f607703780fd0007f83e81ec0ee05f01fa000ff07d03d81bc0be03f4001fe0f6077037817c07eff07d03d81dc0de05f01fbfc1de0df05fff83dc1de0bfff07d83bc17ffe0fb07b83be020ff06f81fe020ff06f82fe020ff07781fe020ff07782fe020ff077837e020ff07b81fe020ff07b837e020ff07d82fe020ff07d837e020ff07d83de000fd07d03d01d80bc03e4001fa0fa076037017807cfd07d03d01d80dc05e01f2000fd07a03b01b80bc03e7e83d41ba07d8083f41ba07d,0x2662264c2636243e2246204e1e561c5e1a66186e1676147e1286108e0e960c9e0aa60a4f09f809c8099809680938090808d808a808780848081807e807b807880758072806f806c8069806680638060805b1055a050304ac0456042703f803c9039a036a033a030a02da02aa027a024a021a01ea01ba0163010c00b6005f00300000) else (if page < 23 then (0xfb83dbee076fa83d3ea074f881c3de0eef781bbd20e8f481a3c20e0f08183be0deef817bba0dcee8173b20d8ec8163ae0d6eb815baa0d4ea8153a60d2e9814ba20d0e881439e0cee7813b9a0cce5832b9604ae481238e0c6e3811b8a0c4e28113820c0e081037e0bedf80fb72038db82db6e036da82d36a034d982cb66032d782bb5e02ed482a352028d3829b4e026d0828342020cc826332018cb825b2e016ca82532a014c8824322010c7823b1e00e,0x580056a0554053e0528051204fc04e604d004ba04a4048e04780462044c04360420040a03f403de03c803b2039c03860370035a0344032e0318030202ec02d602c002aa0294027e02680252023c0226021001fa01e401ce01b801a2018c01760160014a0134011e010800f200dc00c600b0009a0084006e00580042002c00160000) else (0xf804801e0021e00900380043801200600086b02400ac010d404801500219c09002700433012004c008640240090010c3048004240086010c004801000216c09001b0042d012003400857024005c010a804800a00214609000848008c0213009000c00424c120010900098043f00f800bf804581e3e00f000bf004581c3c00e000be0030002f580ac00bd402a002f3809c00bcc026002f20116048c3005c3005d1802e601160189800c002e4c0172008b008480040017fa0f706681f40ee04dfd07883340fa071026fc83c419a0790388137f41d20cd03e81a409be20e106681c40c204dfd07083240fa061024fa83841920750308127c41c20c90388184093c20d506481840aa049f106683240e204d024f0833419206102681272414e099024809c033fa0cd04b81f409a017c5060825408a04100af0824411e061008803e01080402080ff83fbfe07efe83f3fa07cfd83ebf607afc83e3f2078,0xad40aa50a760a470a1809e909ba098b095c093a091808e908ba088b085c082d080b07e907ba0798077607540732071006ee06cc06aa0688066606440622060005eb05d705c205a0057e05690547052504dc0493044a040103b8036f032602dd0294024b020201b90170012700de00c700b0009a0084006e00580042002c00160000)))))) else (if page < 36 then (if page < 30 then (if page < 27 then (if page < 25 then (0x19804c011e4028c09190048011d1810f0c0470c047800a30206001000476c0a301b5a028c0695c0a301754028c051fc09803f0063f013007c00c7c02600f0018f004c01c0031c009803000635813005600c6a02600a8018ce04c01380319809802600632013004800c6182600313004300c600260080018b604c00d80316809801a0062b813002e00c540260050018a304c006260046018fe04981fbf012607cfc03e004fe0126078f803c004fc0126070f0038004f80126060e0030004f58126056d602b004f50126054d402a004f3812604ece027004f3012604ccc026004f20126048c3049c9810f0c0270c027800930205a024c0695c09301754024c0514609393011d1804e601260189800c004ff812007e0087e02400f8010,0x8d908b708950873085e08490835081307f107cf07ad078b0769073a070b06dc06ad067e064f062005f105c205930571054f052004f104c2049304640442042003fe03dc03ba0398037603540332031002ee02cc02aa0288026602440222020001de01bc01a70192017d016901470125010300e100cc00b700a20080005e002f0000) else (if page < 26 then (0x1c00b603000db5016c05401b6602d8098036c805b012006d6c04301b6002d8080036fe05a01f8069f80b403e00d3e016807801a7802d00e0034e005a0180069ac0b402b00d35016805401a6702d009c034cc05a0130069900b402400d30c168034b402180d30016804001a5b02d006c034fe05701f805df80ae03e00bbe015c0780177802b80e002ee0057018005dac0ae02b00bb5015c0540176702b809c02ecc057013005d900ae02400bb0c15c02eae02180bb0015c0400175a02b806802efc05401f0051f00a803c00a3c01500700147002a00c0028d60540158051a80a802a00a33815004e0146602a0098028c80540120051860a801454010c051800a802000a2d81500360145702a005c028fe05181fbf014607cfc03e008fe0146078f803c008fc0146070f0038008f80146060e0030008f58146056d602b008f50146054d402a008f3814604ece027008f3014604c,0xa950a660a370a0809d909b709880959092a08fb08cc089d086e083f081007e107b20790076e073f071006e106b206830654062505f605c705980569053a051804f604c704980469043a040b03dc03ad037e034f032002f102cf02ad027e024f022001fe01dc01ba0198017601540132011000ee00cc00aa00880066004400220000) else (0x3e01a807802a7803500e0054e006a01800a9ac0d402b0153f819c07e0277e03380f804ef806701e009de00ce038013b8019c0600276b03380ac04ed4067015009dfc0cc03f0133f019807c0267c03300f004cf006601c0099c00cc0300133581980560266a03300a804cce0660138099fc0c803f0123f019007c0247c03200f0048f006401c0091c00c80300123581900560246a03200a8048ce0640138091980c80260123f818607efe03f010ff018607cfc03e010fe0186078f803c010fc0186070f0038010f80186060e0030010f58186056d602b010f50186054d402a010f3818604ece027010f3018604ccc026010f20186048c8024010ff818007e0207e03000f8040f806001e0081e00c00380103801800600206b03000ac040d406001500819c0c002701033018004c020640300090040c3060010300086040fe05b01f806df80b603e00dbe016c07801b7802d80e0036,0xaa20a730a440a1509e609b709880959092a08fb08cc089d086e083f081007e107b207830754072506f606c706980669063a060b05dc05ad057e055c053a051804f604d404b20490046e044c042a040803e603c403a20380035e033c031a02f802d602a702780249021a01eb01bc018d015e012f010000de00bc008d005e002f0000))) else (if page < 28 then (0xce864a225ce864f9c0c8c44b9c0c9736112e6c323890148024ca0626221ca062b930c44443930c4f24187888724188e44221c8861f1002800418a0c071217fe202fdc385f7800bac42f7f0ba442f7f0baefc173885efc174df4217be85cf0b025802d750b5442b750b5ee81698856e816adcc215b985a70a02500296b0b0441f6a0afc41f6a0b06d2107da42bf83811c00eb0055620daf841b5f0aae0c0460032aa104c100880047f03f00fc07cfe07c01f80f1f80f803e01e3f81e007e0387e03c00f8070f807801e00e1fc0e003f0183f01c007c0307c03800f0060f007001c00c1fc0d603f015bf01ac07c02b7c03580f0056f006b01c00adc00d6030015bf81a807e02a7e03500f8054,0x85c0838082107fd07e607cf07b80794077007590735071e06fa06e306cc06b50691067a0663064c0635061105ed05d605b2059b0584056d05490525050e04ea04d304bc04a50481045d04390422040b03f403d003ac0395037e035a0343031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (if page < 29 then (0x1d90e7447bd90e7e3c05e00f3a61c888e7a61c9f4838f11cf48391e8871a239e8871fd00e2c473d00e379e1c488e79e1c5f383898e0170038e486ffc80dec467c80df78e1bc88cf8e1bdf18377119f18379e286ea233e286efc40dd63205900cb7e1b488c77c1b388c77c1b4ef4365118ef4367de06c6231de06cbbb0d84463bb0d8f741af88c7741b0c600b00186d0353115ed0355d986a222bd986a7b20d3c457b20d47621a688af621a7ec034b115ec034dd78457af0d2e2a05500ab5419f889f5219e889f5219fea033b113ea033dd38672227d38677a60ce74a19bc4c0a601367c329112e78327112e78329,0x76d07490732070e06ea06d306af06980674065d0639062205fe05e705d005ac05950571055a0536051f04fb04e404c004a90492046e044a0426040f03eb03d403b003990375035e033a032302ff02db02c402a002890265024e022a021301ef01d801c101aa01860162013e0127010300ec00c800b1009a0083005f003b00170000) else (0x21010360f10244a307881707080e251838409834405128c1a203c18202ca00d002840c1fb892e060fe6050fd44970287ef0207e624b8103f580c3f1125c061f9c041f7892e020fc64a065012bf81f1891ff81f2fec3e1123fec3e3fd07be247fd07c3f90f7448ff90f7ff01eefdc3db91818c046f9079e245f907a3f10f3448bf10f3fe01e58917e01e6fbc3c9122fbc3cbf7078e245f70793ed0f1e440620113d01dd88ffd01def9c3b911ff9c3bbf3076e23ff30773e50ed447fe50edfc81d988ffc81daf8c3b38f817c03eef074e23dee874a23dee874fdc0e8c47bdc0e97b61d088f7b61d1f6839f11ef683a1,0x772075a0735071d06f806e006bb06a3068b06670642062a060505ed05c805b0058b0573054e0536051204ee04d704b3049c04780461043d0426040f03f803d403b003990375035e033a032302ff02e802c402ad02960272024e0237021301fc01d801c1019d01860162014b0134011000ec00c800b1008d00760052003b00170000)))) else (if page < 33 then (if page < 31 then (0x12b893226d95c49b958497136cac24ccaa24a89b655125e54124c4db3603b00d926890a269934487930483134c98242c9624089a64b120e4a12064911fe6807401a24311ce4211c64111be4011b63f11ae3911744bf1c88bf1c08b625f8e045d8dc45912fc6e22dc6c22cc6a22bcbc0de02f45e22489762f112e2e111c4bb17089316888a25d8b44478b044312ec58222c56221cb80dc02e44a21a89662410cc4b312086b11886225988c43388842f12cc44218c4221689662110be5806c01621b108e1a107c4a70d08430c883a25386441f86041b129c3020ec2e20c894e17106e16106652069014a1110344a3080816251,0x78d07680750072b071306ee06d606b1068d06680650062b061305ee05d605be05a60582056a0552053a0522050a04e504cd04a80490046b0453043b042303ff03da03c2039d0385036003480323030b02f302cf02aa0285026d02480230020b01f301ce01b60192017a0155013d0118010000db00c3009e0086006e004a00250000) else (if page < 32 then (0x5be2d4887edf16aede169c43f6f0b536e8b4a21fb745a7b705a587813c01eb5459510eda82c98876d41656d3164443b698b27690b230e0270039650afe219b28581b2457d10cd922bfd902bec3009800c5802b5884ebf15a44275f8ad75f0ace213af8569848124012ad4555108d6a2abd682a98846b41556b3154e100480042ab1504417550a7e20baa8541aa420baa453f82811400aa8052b103d3e103d3e295c0c08600352a102c080840025001000404fe27489ee7f13ae7a07d01ea7513544ef3a89af3a09ab3b03d80ed3589822759ac4c39a84bf13acd4260ce80f403a4c225689be6112be6012ac4df30095b2f895226f9b81dc06e,0x7c707a2078a0765074d0728071006f806d406af068a0672064d0635061d05f905d405bc0597057f05670543051e04f904e104bc04a40480045b0443041e040603ee03ca03a50380036803500338031402ef02d702bf029b0283025f023b021601fe01da01b5019d01850161013c012400ff00e700c3009e00860061004900240000) else (0x1938c77930c6e23bc98639c9463511de4a31be4831988ef2418d63a05d00eb1d189446f8e8c4f8e0c46237c70625c6c62111be36311e3430f88df1a188719187e3605b00db13184446b898c27890c1e235c48611c4460d11ae22307e2030588d71018370f182e3405a00d30917f445f848bff840bf622fc205fdc1c5f9117e0e2fde0c2fb88bf0617e70517de2e05700baff17aefe17a6fd179efc1796fb178ef517544537a8baf7a0ba6229bd05d5bcc5d1114de62e9de42e788a6f21746f1173e2805400a2eb1704447750b7e223ba85c1ba45bd111dd22dfdd02dd888ee816f6e716e4447738b77110288045700b5621f,0x78d077507500738071306fb06d606be069a0675065d0638062005fb05e305be05a6058e056a0545052d050804f004cb04b3048e0476045e043a041503fd03d803c0039b0383035e0346032e030a02f202da02c202aa0292026d02550230021801f301db01b6019e01860162013d0118010000db00c3009e00860061004900250000))) else (if page < 34 then (0x3a01cb79f1cae6a07501ab961c5c4cfcb0e33ca8e2a267e547179981cc066e30703132f1638089978a1c06640720193811bb44c3c08ddfc00ddb3003800c1bb8db225bddc6dbdd86d99681b405adb46c512beda363ed8362cac0d602b6c63588957631acf621abc4abb10d63b08d5f2a03500a9ac8d3a24fd6469fd6069b127eb034eeae34dc9c0ce02769e34489374f1a2f4e1a1c49ba70d13a68d0f260330099a28cea249d14677d10673124e8833ae86339c900c8024676330890f3b198f3a197c4879d0cc39c8cba243ce465f908184042cc464d120e62327e6032589073019372f1924483978c97970c93200300081938c7223b,0x7ae0796077e075a0735071d06f806e006bc06970672065a0636061105f905e105bd0598058005680544051f050704ef04cb04a6048e046904510439041503f003d803b3039b0383035f033a032202fd02e502cd02a90284026c0247022f021701f301ce01b6019101790154013c011800f300db00b6009e00790061004900250000) else (if page < 35 then (0x9a54cc8406ea15509a8080cd4a6141fb35299d07ecd4a696e915489a407ecd2a5f41eb34a99db9c54e26701eb730a984cc03c66652e20e99994c8dc82a413200e99a94a483866a5313710a884c4038669530b708a844c2037667527a0d59854b683566752fb30a97db7c53e25f01ab32296d064cc8a5c6dc14e0970064cbea5c418b2fa96d9714b6db629b12d80c59a94a483066a52d36d0a684b4030667527a0b5b5c52e257016b312941050cb4a5041433129499694a4da429212900a194949e8266525283680a404a002665f528209595d4a0825657527b28293db3c51e24f012b3f03f80fde48eff3e03f00f9df8ed73c03e00f1da8eaa273ed47579c81e4072eac741138f563a1f5439f89c7aa1d067007801c3a11cb44d7d08e5fd00e5626b,0x91008ea08b70891086b0852081f07f907e007ad077a0754073b070806e206c90696067d064a062405fe05e505cc05990573055a0527050104e804cf049c0476045d042a040403d103ab0385036c0353032002fa02e102ae028802620249023001fd01d901c1019d01850161013c0124010000db00c3009e00860062003d00250000) else (0x728b187d85aa3ec2c51e61628e30b1460a0f5072835418a00a9c4161c8286090f4872435218900a1c4961e8267d25e83e82d49f41624f20b127d25a83e92c41e49620e24b106080f407203501880099c7d6208257df5e7be7ad7df3d63ef1eb1f7df5a7befac3de7d61ee3eb0f7d75e7be7ad5df3d62ef1eb177d75a7bebac3de5d61ee2eb0f7d05e7be7ad41f3d620f1eb107d05a7be82c3de4161ee20b0f6078f3c71e34f1878095c796248247de5e73e72d79f3963cf1cb1e7de5a73ef2c39e7961ce3cb0e7d25e73e72d49f39624f1cb127d25a73e92c39e4961ce24b0e6070f3871c34e18700919a54b48406695312101,0x797077e0765074c0733071a06cc06a6065806320619060005e705ce05b5059c0583056a051c04f604dd04c404ab0492047904600447042e041503fc03e303ca03b10398037f0366034d0334031b030202e902d002b7029e0250022a021101f801df01c601ad0194017b016201490130011700fe00e500cc00b3009a004c00260000))))) else (if page < 42 then (if page < 39 then (if page < 37 then (0x73cb1d71e58eb0747ba39d1ae8c74066e48b1b4193f22f71f716c8fb8b2479c5923f22d71f91638f48b1c72458e30707b839c1ae0c70064e3eb1d418b8fac71062e3ab1c418befaf6df6d6befb6b1f79b58fbefad6df7d636f3eb1b71f58dbeeaf6df6d6bafb6b1d79b58ebeead6df75636f3ab1b71d58dbee2f6df6d6b8fb6b1c79b58e3ee2d6df71636f38b1b71c58db06c7b639b1ad8c6c062e2eb1441730607b03981ac0c6005cfb0bd77d75ac3ebac61e5d630fb0b577d858bbcc2c5dc6162ec171eb8e5c6ae317016b922c61054fc8bd47d45b23ea2c91e51648fc8b547e458a3d22c51c91628fb0bd47d45ac3ea2c61,0x797077e0765071706f106d806bf06a6068d0674065b0642062905db05b5058f056905500537051e050504ec04d304ba04a10488046f0456043d0424040b03f203d903c003a7038e0375035c0343032a031102c3029d024f0236021d020401eb01d201b901a001870139011300fa00e100c800af0096007d0064004b003200190000) else (if page < 38 then (0x102021008802400a00300121801e1801780172959421018543ea1d50da865404072a590a0fdfa97d2fd2b6a7e95953d4aca9fa96d2fd4b297aa594b952ca58523e91d48da465203f72a59220f9fa97d0fd0b6a7e85953d42ca9fa96d0fd4b287aa5943952ca18503e81d40da065003e72858e20e9fa17c8fc8b687e45943d22ca1fa16c8fd0b247a85923942c918483e41d20d9064803a7e95f0bf0ada5f85652f42b297e95b0bf4ac85ea5642e52b216108f8474236119080ddc6d61e83560f8f7c73e35f18f80d5c7561c83460f0f7873c35e18f00d1c856368337e15eebeead85f75642f3ab217e15aebf0ac75e8563ae42b1d7de5eebeead79f7563cf3ab1e7de5aebef2c75,0x83907e207ce07ba07aa07840736071006f706de06c506ac0693067a0661064805fa05d405bb05a2058905700557053e0525050c04be0498047f0466044d0434041b040203e903d00382036903500337031e030502ec02d302ba026c024601f801d20184015e0145012c011300fa00e100c800af0096007d0064004b003200190000) else (0x104062029e2031017e202f008c101880bf101780a7b40db620319601b00780300150090019b401bb407be8037680965006fa025da031c401be80c71012ed015d600df405758096ac057ac05e02bec05e02ba5012d2025002ea029012e6023940477c03e00ffc03e00ff805c01f7c04201ffc04201f8403e0178403a015db02ddd80ee7c03f3a01d8d016807401e00e00480156c0776c03fd807f3009d40271a00d9a01d006cd00680166804401b2c0173803c00f1c0120079c012007b802400f1401200594012005a802400b86043a3011c9804e1c00f0a005,0x6c506a40683066306420622060d05f805a1058d057905660552053f052c0518050504f204df04cb04b804a50492047d045c043c0427040703e703d403c103a00380036103400320030002e002cb02b602a1028c02350221020d01fa01e701d501c0019f017e015d01490129010800e800c900a8008800690054003f002a00150000))) else (if page < 40 then (0xc7053821f1c12e087a704b821f1c11e087a7047821e5c11e087c7044821e9c11208797044821e3c112087c505282171412a085c5046821714112085a5044821654112085c2051024811408604261821e8c10f2608787042f302980cfd81cc067dc0e6033ee073029fb03b81cfa81cc067f40da04dda065026fd03881b7681ac09bec0de06bd2067013f7034819f781a40cfd606be7033f28196c407203501980c804201173021eb021e7021e5021fb02d812fd816c0a7ec0ba05bba05b025df02e816e9810e5810e3810e2810fe80f406bf408203d8203d00ec101e80d6080f4077ec076033fc076033e2031008f102080c6080c4023c4062029c4052011,0x7f007ce07ac078a076807460724070206e006be069c067a06580636061405f205d005870572055d05480533051204f104d004af048e046d044c042b040a03e903c803a7038603650350033b032602cf02bb02a70293027f025e023d021c01fb01da01c601b2019e018a016901480127010600e500c400a400830062004100200000) else (if page < 41 then (0x30417a09dfd05e82efec1760abfb05d82cfec17e0bbf10588247c41820b1c10588247c41620a9b10548247041620a9f105882bec415e091c105882bec415e0a9ec05e02c01540a4046768237b414b4a08dbd052f682c6c411b7a0b1b1052f682aeac11b560a5b1055dd82bc157ca0a5042da829410bca0a9052d4829410b6a0a9052d9828e9c1477e09f047df827c12f3e097047ee827412b3a095046ee828413b7a0a104ed0827411b4209d04aed02e813c09c049022b6c177b6093db04fdd827e7c127b609dbb04ece822e741273e09db3049cb824e541279a09d046ce823410b3a091046c8823410b1e08b,0x7620740071e06fc06da06b80696067406520630060e05ec05ca05a805860564051b050604f104dc04c704b2049d04880473045e04490434041f03fd03db03b9039703750353033e0329030702e502c302a1027f025d023b021901f701ae01990184016f015a01450130011b010600f100dc00c700b2009d007b0059003700150000) else (0x13405a02540e805501e00e006a024bf03f810007f03b01b80c205701f4001fe0c105e02c015e0a00204a01820b9054028c13206801c00c005e029f106482c01460990144001e20e80708334160070a0030008203e01e00dc06a03001067027812008f045021809e011ee06d02f81600af05302781380920174a015006801c00a404c008dc06803341940c402679834c167f60f3059fd83cc1a7ee0f3059fa83cc167ea0f3069fd83d41e7ee0f5079fe83b419bda0e5066fe83b41cbe20ed066fe83c41dbda0eb066fe83b41d7d60cb055fd83ac157f60eb065f783ac197f60ef075f3831c14fee0e7053f7839c18fee0e9073f783a41cfca0c5052fa839418bd20e5062fa83a41cbe40ea07303901840a2f3051f9830fac147d60c3f3075f9839fac1cfca0a3eb072f38397ec1b60d3fb06f836f7c1b60cbfb06e836f741b60cbdd06d834f7c1ba0dbd3061e5830f1c1878a0c3fd05e8276f416a09d,0xadd0a6c09fb0997090c08c3086c07fb0798071b06c4067b06590637061505f305d105af058d056b05490527050504e304c1049f047d045b0439041703f503d303b1038f036d034b0329030702e502c302a102580243022e0219020401ef01da01c501b0019b018601640142012000fe00dc00ba00980083006e0059004400220000)))) else (if page < 45 then (if page < 43 then (0x3c81e20ef072030815e0a2a603300d805c02a814009a0490067702f815e0a604700bb401400910470220021cc0d6067031c18408602b813e9c0ef06381b80bc057028013c01d600af050026412208c0438042c015e0a004882301100870087c83541780b805a8290132034b003800fa07103081780a004d0107f83ec1e40e6072030814409e04e024811510048014009a03001000440117d06601b00b80500268110019840a204c824812208a044c001fe0f1075837817c09e04e024811407ef007403801b00ce06483181200880280123241840a204c8248114089d806b82e0140099048821c031ae0c2051026412e0920450213601ae0b8053828013208700c6c035c1700a004c823c10e018c1057828c0f8041e8058028c1100289a02d00e805501e00e006a02400cde416807401e00e006a02400a7f03e010007f03c81d80dc06802f016007c0388003c41d80d005f82c015e08f0385801c008003081540a004d0100066d010807402200f007002400a0030013761b0c4b7fe0fd05f02f01760a3e1067830416009104702300219e0c905802bc1400910440043fc1e20c1057828c05d7807c01fc0f2074034018406e0359402a00d003801a80c0052008ff07e83ec13c09c049022b901a80cc0628308108055026f203501980c804201100480140060024001fe0f907a03a01b00d703c5f02e014607f03c81de000f1076038419e0b005781c2f20fe04001fc0ec06e02f00fbf41ea0a303c81d6000c105e02bc14007f01f80def00f804001fc0f206802c00e006f0007c83841b80d006082640c10007c83041780b00548280081c80d4066032016808403a01100780380120056a02d013809504902100aa035f2627fefe27ded6279eae273e86271e5e26b9fe2819d627b9ae27798627595e26f93626d90e26986e259,0x14c6147013ff13b6136d130a1299123611d3117010ff107510110fad0f570ecc0e420dec0d890d260cc30c600c240be80b770b130a7c0a0b099a091e08f908b0084d07ea07a1073006cc067606130597053304ea0486042203e60382031102ad024901b3015001380120010800f000d800c000a80090007800600048003000180000) else (if page < 44 then (0x7c032010007903b01a00b00500248118088038ba45a9111c0017c0bc058028c140040cc04e024011a08a0425801c007d03881840ae0550280083c81ac0d4069830812405702af7037819e0ca044821c09dae0c9053026411c088043c001fe0c105e02e015e0408003fc1f20e706c0324170078a403200d00570280124088008e806c034019a0c9061028812408a04402180917c07e02000fa07a03a0173f81f40f6066032010807402200f007002400a8781c80d406603201080456007002000fa06102f01540a0049b0038010007d03081780b00550286c03081700b50578288140099049024411808a00c0043081520a204c8248114089ae055029810807402200f007002400a0030012000f907403601aa0b805a81e33c1920c7061028812408a0427803800fa07103081540a00490148083b818e0be057821c05db00d706a83341840b805a82881320920450220031ae0cd06483141840a204c825c12408af007002000fe07103601840b005002780c00411004801bc0be05002780c00400110047a83941a00c906302200919e0cd05802bc1400910460222f81600af055025c12208701778038010007f03881b00c205c02c014009e030d5066829012808c0440214009d00d806a834019a0c90440123e41b80d806a83341920b504c81531c1840a70510248114084cd064829012808c0440214009e00ae04802000e206c028013c06002f01300800236007001840b805702a814009e020b0038010007d030815c0aa05001066832418a0c20510248114086f405e02e016a09904280d3f81c00df069833813c05e8d01f40ba05501d007802400ad8068032418c08803881a40536007002000fa06102a8140092020c906102881240910450227c01c008003f81c40d806102e013c060020f907a83bc19e0c205a82bc145a00cf06102c01440a0049024411408800876828012208e04400430816a0a50510248114086f405c02d412808d01a5c41c008003081700b00500107403601ae0d00678324110048fb07003741a80cc04e0172000f107703a01a0070c2054828812409104502261e05a01d00780380120057c83d41d40e606102d4145ec0de06c035c19e0c904b015a000ff07d03d819e0be03f5301ca0c906281b00b8050026803220090028013c0960470180044018008,0x1a4f19b81993193c18f31882181f17c91773171c16b8165415bd156614d014791408139712e6129011fa1196113310b6106d0fc90f4c0eb50e370de10d7e0d1b0c840c210bbe0b4e0af80a9509f10980090f08ac08560800079c073906c8067205e8058504fb04b2045c041303af034c02f602ac025601ff01a9014600ef007e0000) else (0x1920ab050024411c010be03f00fa07903601700aa041a603300d805c0268124088011d605b025c12408f043015c06fd40ba05702ac14408a88808709010e0a021f8030012008003881a009204101c00a404001100460024010006d02801040700300100044011e20e1058028012208e0460223e41e20ee074038419e070c205782a414a0a205002641240910450043c41d80e806782c015e0910387883b01d00cf06482c015e0708003c41dc0ec074038419a0b0c605b829813208e044021fa01840b805782a41440920450220051d00b805802a414808701468033c15e0910460220021a80a503c8150082039e806a02e01600a403c8150082039fd07883a01a00c105801c3e41d00d006783341920c2051026412408a0247403601a00cf06683241840a20490228110048c906102a41440920450227a01840b805b82c01520a20490228110028c205b82a414e0a204902281091004801a40a0030014809404001194035015006802a00e006e03501800be000fd07d03d01b807cfd07a03a01ca0c405201937817c0a004f825811d2805401a006a0300148064011c20dc05e02741320940466c02d414009904b0220031840a9052828812408a04353019806c030816c0a004f0268032e00f003c81c40d80500248104061820b50548298110028f906482d41520a604400a3e41920b505802a41480880146c03401920c606202a4091bc0d806b834818c07903b80df801a20c004001840b805802080f0070020008c401c20d106480c00400110060023701a00ca062030c09940060020008203e01c0082c00e004001840b6058028013c09b1804c018409203800c8058022008ce057025c11e08a043013c05f8c0a604b0238110087f805401e40ec074034016007003001480980490006082d41600a004c81035016807d03a01840b005502200e006a02400a7883841400910460220021fa0f906082e01600a00207f83e41e80f107402e016e078e0066030010007103081700b004d022010407003001078038010007f03881b00c205c02c015c0a0030017d001900c0040012007c03c01c00c3e015008003c81d00d005801a80c00520089402a00f206801a80c0052008f106783201840c10510264090010,0x1965191c18b8185417f117a81791177a176316bf163515d2157c14f2148f142c13c8137212f5129f124912001190113a10a3100c0fb60f2c0ec90e580dda0d900d3a0cf10c8d0c370be10b8b0b1a0aa90a600a0a09a7095108ee085707e6079d074606d50664060105b8052104ca043303dd03870324027301cf015e00d400700000))) else (if page < 47 then (if page < 46 then (0x3f41b80d506202500c205902a010c033b80d506483101780b805202500fa07502a010e980c105082740fa06c02801340876007002000fa06102a8140040019f906e03541920c404a01d40a9e20dc06a833419208c026520190061028010c0320119003601700a004d02180c0040008fd06e03101840bc058029013a08c026010fb01b80cd06203081780b0052027411804c0256c035c14009904a022010e018d8826712103c81d40c204e8214077c20d505e028013a085ec075037019a0c4061027411804c0256082f013a09404601f40ba04d021c840c204e822408203901ade8274086034ff07c83d01d00d806b82e00f1820a104e810c0215004301a80968413a0600218042aa0f804001e40e806802c00e3f01a808003e81d00d805c02c01540a404401e6803081600a905102801240910460228021f80c004001fc0fa07403601040760380187883b01c20dc06202300980439601f409a03c01800a8048011ce06601b80d8050027813408602f008f883b01d00cf05802bc0e0051d406601d00b805802a814009a043a482a00f206801a80c0052008a803c81a4092043c4052027413208c0440214009540a403e41e80d406402f014809403881700b0055028010e980cc02e014009a04a022703021d3e021c001fe0f907083701ae0a003046013006102a80e006a02000c8023e41e20c105e02e0140040f806002000f207603a016008203e01e00e0061bb8b2624311182771388df3b89274589374f893f59895763895f77898731890ed20876dc087f6d896f1d88eee01520a604401e40e2069bc03e010007903b01d00aa04100ce4c2c9888c07401e00e5d42d4888c43fcb8e06267132fd81fc0f6072033019008403a01100780380120057402e01520a604400a3c41d00d806a83341920880246c035c1aa0c205c028814009904902281100188003e41ec0e80648304132078,0x15861509147214011390132d12d712801210118610ef108c10190fd00f530ee30e8b0e5c0df90dbd0d8e0d520cee0c570bcd0b430ae00a7c09ff099c092c08c8088c0829076a071306fb06e3067f060e05b8052104e204ca04b2049a0482046a0452043a0422040a03f203da03c2036c02fb02af027d024b01a7015e00fb00640000) else (0x6a827412a04300c6a03300fa07902b8140087e00df06702000fe0710360140086030bc03e016808003e81e40d005802180e2a80e106a02f014009d03e81d00b004300cc001a00c9060828013a08003e81e00e2060028010c078030fe03c81dc0ae043d006783241820a004e810c021c20c905c028013a0940218063841aa0d006783341780a004e8220090043f806a025410007d034010c0700198003701a00cf064828012a07d030010c033a00c1050027412a08c0218043401840b0051028012a0920488230114010c105002740e2051026810e000f105e02c014009d0300144098043008d501a807d03c81700b005502901138419a0bc0500274129f20c105e029012807d03a81540870007883b01a00cf05e02c015c0a405102741180708003c41aa0bc058028013a060028810f0413a07d030810c083e20d5066832413a04cc105002740e2061028810e000f907883341920b00387002000d806102e01600a004d025011004000cd506682f014009d04a70033010007d03081600a004301078835419a0c904e8230099d00c205c02c01520a2049022811004301b00a3c019008003881b00d0058028010c061820b904c81f40ea043b403e81e40ea043a703380bc050025011808600ea603300fa061028010e000f907b03a01b00d706a831812c09503c015a400fa06c030814009a0430180080011aa0bc050027412809003e81b00c205002180c0040008d806a830414009d04001f40f206c03081640a004301e0062020f006a833418208704001c40d806102e81640a004301c00d4060019008f8033810007f03881b00bc05002180c3c019c08003881b80d805e028013c0940460186402600c2058028010c07002000a00464411e08703881bc0879c0ae03881bc0870107803541820b8058028013a09404001f40e2061028010c0780300100066020f906081f8087780a004e82500fa06102e810f741aa09d04001f40e806c030814008603cf106682c01400910460220021820a004e81840b2055021fc83241700a004e8250086018d406601d00b8058028010f401920c205802881400920488230114010c804801840a0043018008003200ce006a02000fa079028010c040019be03e41ea0d504001f40d805c01e6482e016e0b004e81e40e2069021eb01840be04f021fa02f01700a904a010c069e80bc05c02d415209401a5f02680f907a835410007d036010c08203b0120067e41e00e906482000d805002180e006002400c80472604001fe0fc07803a81c80dc06a831017c09d04a02000fa07403601840be054028010c078030,0x1d731d371ce11c641be61b5b1a9c1a6019fd199a191018a0181517b2172816d2164715d6158d151d147813fa13b11368131212bb122411db116b1115107e10010fb80f7c0f180ece0e360db90d080c4a0b570ada0a4309c6097d0941084e081107ae072406c1066b060805b2052804b8044803d70367032b02d5027f01da01360000)) else (if page < 48 then (0x12808802a012006802800e006002901000440115407083501780a004e81f40f205802180669c0e106e03601a00ce05001fc0e2050027810ffc1c20dc06c0340140060d806382e0140099044021c031f20d805b82801320880438063601700b7050026411008700c4d013a09904a81f4086041014cd016807d02a80f007003501200533013a09904a81f40a004d021f8037c19c08003f81c40d804d02180c3c019c08003f81c40d8061028013c086030f907083601920a004e81f40da043a683200d005002481180880088003e41d00d804c81f40f007502a810fe41b00a9050027412804300c7c836014009d03881a409204300c5300fa06c02a814009a04a0220033401600a004e826411804300853019807d0308134092043ae03f81c40de043cc06402a00d806802e01600860380180022820c803401600920460220022a80e106a033414009d03e815c0860198003bc1d80e106e03601a00cd050027411804c021f783b01be0dc068033413a08c026010e980f106e035419a0c904601f40c2050025011002340060020008203c01800a4040019d506483081520a204e824812208f0460228110071037810c009aa0c905202741180880428012800f907083541920c004e820008604101e00c0040019a683e41e00e106482740fa0500218104040019a082600b00380100064028008a483c01d00c004802000e206c028012408604101e00c0050019cc04801b00a00430180080011e00c8060024010006c030814008604101e0067c019c0c004e82000fe06c028010c08203c00cc8823c08602e007f603701aa0d0066832819208cf907883841b80d805002440c160070837c10006102e01600a0020a703fc1c20df06701b80a004a023010ef814008003f01f20e806c030010007d03c01b00b80550218104040019a003e41920c004e82000fe04302080f006002000cd581ac07602f01600a4046021f0833414009d02a810c032015a603300fa055028010f4014008c024810c032009d0054828012208c0440042000f9078838419a0b005481c30413a07d0218107e41c20d4066032418209d04a01f40e005c028010e000f907083701a00c90500183c41c20c1050027412a08c0218042a809d04c82540fa04d021fc83841b80c105002741320940218062000cd05e02c014009d03801800875406a01f40f204d024810f301900790360140086019008c001b80d0066030414009d03e81e40d8060028010f3019006c02c0140086019008f7837c19609d021f7836819c0cb06102280953a09503c8164092043,0x1d151c7d1bf21b5a1b041aa11a3e19db1977190618a31826179c172c16c8164a15e71577150614a3144c14101386132212a411ff118210dd106c0fa10f3e0e8c0df40d900cc40c610bca0b330af70a940a3109c00942085c07b7075306f006a6065005fa0596055a04b6045203e2038b030e029d024601e3013e00db009f00490000) else (0x7c83a01a00cd064828013a09404601fc0c205f027012008603400e7f83e41e20e8068033c0e10007f83c41d00d006781c28013a07d0348140086041008fc83601ae0d4050027412a08803e810c082018008f483240e2069021e383081440970490228109c00d505e028013a09404001f40b00500218083501920a004e81f40b00500218104060020a004e81f40d20490218104023c00cc04001f40b0050024810c041520a004e82500c2059024810c0313209704381580874905002740fa058024810c08203900c00472014009d03e812408604100c80478414009d03e810c083b00d706a83341840bd0510280132094049023011408800c0012e00f004001f40d004902180c0023b00a004e82640f204302080e6a413a09903e81e40ea043f405e02d415209904a00d3a016e0b004e8264086028e806102dc1600a9051026412408a0147402c013a08803c810c08203901470828013a0790348124086010dc06a82f016a0a004e823003949060020008203c01c0064023e00c804001e40d8058028010c08340060020008203c01c0064023bb8c9a0da02d6b0344f883b81d80d006482a40e1f808003e81d00b8050026810c07800cdc06c035418809d03e81e40ea054021f8838414009d044010c0217807c03c41d20c904001e40e805801c53019806c028010c023f00e106e03601a00cf063028011008003a01c40c0055024010f601a00cf064827411007d03c81c40d2050021e4830013a08904001e40e20500218104078011,0x113f106710110fba0f570eb30e770e210d8a0d000c9d0c2d0bbd0b810af60a860a3d09720901089e084807f2079c071f06af064c05e90585051504b1047f046704110394031702c1024301f9012e00970000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<3112 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<8754 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i else 0x200010000012200000000012010100080000002800041080010000010000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<8755 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<8755 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<8755 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<8755 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<8755 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<8755 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<8755 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<8755 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<8755 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<8755 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<8755 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<8755 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<8755 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<8755 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<8755 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<8755 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<8755 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<8755 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<8755 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<8755 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<8755 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<8755 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<8755 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<8755 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<8755 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<8755 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<8755 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<8755 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<8755 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<8755 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val)<8755 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val)<8755 ∧ rawSeed (1984+i.val)=rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 64, refAt (2048+i.val)<8755 ∧ rawSeed (2048+i.val)=rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg33 : ∀ i : Fin 64, refAt (2112+i.val)<8755 ∧ rawSeed (2112+i.val)=rootMask (refAt (2112+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg34 : ∀ i : Fin 64, refAt (2176+i.val)<8755 ∧ rawSeed (2176+i.val)=rootMask (refAt (2176+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg35 : ∀ i : Fin 64, refAt (2240+i.val)<8755 ∧ rawSeed (2240+i.val)=rootMask (refAt (2240+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg36 : ∀ i : Fin 64, refAt (2304+i.val)<8755 ∧ rawSeed (2304+i.val)=rootMask (refAt (2304+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg37 : ∀ i : Fin 64, refAt (2368+i.val)<8755 ∧ rawSeed (2368+i.val)=rootMask (refAt (2368+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg38 : ∀ i : Fin 64, refAt (2432+i.val)<8755 ∧ rawSeed (2432+i.val)=rootMask (refAt (2432+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg39 : ∀ i : Fin 64, refAt (2496+i.val)<8755 ∧ rawSeed (2496+i.val)=rootMask (refAt (2496+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg40 : ∀ i : Fin 64, refAt (2560+i.val)<8755 ∧ rawSeed (2560+i.val)=rootMask (refAt (2560+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg41 : ∀ i : Fin 64, refAt (2624+i.val)<8755 ∧ rawSeed (2624+i.val)=rootMask (refAt (2624+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg42 : ∀ i : Fin 64, refAt (2688+i.val)<8755 ∧ rawSeed (2688+i.val)=rootMask (refAt (2688+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg43 : ∀ i : Fin 64, refAt (2752+i.val)<8755 ∧ rawSeed (2752+i.val)=rootMask (refAt (2752+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg44 : ∀ i : Fin 64, refAt (2816+i.val)<8755 ∧ rawSeed (2816+i.val)=rootMask (refAt (2816+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg45 : ∀ i : Fin 64, refAt (2880+i.val)<8755 ∧ rawSeed (2880+i.val)=rootMask (refAt (2880+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg46 : ∀ i : Fin 64, refAt (2944+i.val)<8755 ∧ rawSeed (2944+i.val)=rootMask (refAt (2944+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg47 : ∀ i : Fin 64, refAt (3008+i.val)<8755 ∧ rawSeed (3008+i.val)=rootMask (refAt (3008+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg48 : ∀ i : Fin 40, refAt (3072+i.val)<8755 ∧ rawSeed (3072+i.val)=rootMask (refAt (3072+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<3112) : refAt i<8755 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_24 : i<1536
  · by_cases he0_12 : i<768
    · by_cases he0_6 : i<384
      · by_cases he0_3 : i<192
        · by_cases he0_1 : i<64
          · have h := seedPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · by_cases he1_2 : i<128
            · have h := seedPg1 ⟨i-64,by omega⟩
              rw [show 64+(i-64)=i by omega] at h
              exact h
            · have h := seedPg2 ⟨i-128,by omega⟩
              rw [show 128+(i-128)=i by omega] at h
              exact h
        · by_cases he3_4 : i<256
          · have h := seedPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · by_cases he4_5 : i<320
            · have h := seedPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
            · have h := seedPg5 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
      · by_cases he6_9 : i<576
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
        · by_cases he9_10 : i<640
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
    · by_cases he12_18 : i<1152
      · by_cases he12_15 : i<960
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
      · by_cases he18_21 : i<1344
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
        · by_cases he21_22 : i<1408
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · by_cases he22_23 : i<1472
            · have h := seedPg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
            · have h := seedPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
  · by_cases he24_36 : i<2304
    · by_cases he24_30 : i<1920
      · by_cases he24_27 : i<1728
        · by_cases he24_25 : i<1600
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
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
          · by_cases he28_29 : i<1856
            · have h := seedPg28 ⟨i-1792,by omega⟩
              rw [show 1792+(i-1792)=i by omega] at h
              exact h
            · have h := seedPg29 ⟨i-1856,by omega⟩
              rw [show 1856+(i-1856)=i by omega] at h
              exact h
      · by_cases he30_33 : i<2112
        · by_cases he30_31 : i<1984
          · have h := seedPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · by_cases he31_32 : i<2048
            · have h := seedPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · have h := seedPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
        · by_cases he33_34 : i<2176
          · have h := seedPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
          · by_cases he34_35 : i<2240
            · have h := seedPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
            · have h := seedPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
    · by_cases he36_42 : i<2688
      · by_cases he36_39 : i<2496
        · by_cases he36_37 : i<2368
          · have h := seedPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
          · by_cases he37_38 : i<2432
            · have h := seedPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · have h := seedPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
        · by_cases he39_40 : i<2560
          · have h := seedPg39 ⟨i-2496,by omega⟩
            rw [show 2496+(i-2496)=i by omega] at h
            exact h
          · by_cases he40_41 : i<2624
            · have h := seedPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
            · have h := seedPg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
      · by_cases he42_45 : i<2880
        · by_cases he42_43 : i<2752
          · have h := seedPg42 ⟨i-2688,by omega⟩
            rw [show 2688+(i-2688)=i by omega] at h
            exact h
          · by_cases he43_44 : i<2816
            · have h := seedPg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
            · have h := seedPg44 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
        · by_cases he45_47 : i<3008
          · by_cases he45_46 : i<2944
            · have h := seedPg45 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
            · have h := seedPg46 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
          · by_cases he47_48 : i<3072
            · have h := seedPg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
            · have h := seedPg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h

theorem seedOk (f : Nat → Bool) (h : ∀ j<8755, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<3112) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<8755, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<3112
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd39017f85f4a3043139d09cc8514c2e76140904b185f2c2fa5181b849e826d42d0917d3869c85d4e278a04f2842ac31440d56171883d6c068c036601b100da833741a7a0c51035485c6206071831069a80344270a096900108195c2f3613950653821541a4203030a2985d4c1a7213c502798144c040e020b00c2833dc0f5a17c504e0834f4036e0c51049f860aa2ea71831069a821541a4203030a298329c01a2138504b48195c2f3613950984831e4282a14130a37826ec1282173b01588081c0416182100c2834f419ee07cf0b25425061a6a0d210a2984e742732140904b185a142dea09410ba6c4f24263603b70ba64514e05e602ff069285d4c1a710303842a83484194e1831069a80344270a14530c1f80bcc060602e7017f834941a7209bb0c274514e1a5a09690c18834d406d6036d01ac80dbc1a7a0d310c2385f8210ab0ca70c18834d401a21385017c8514c10aa0d2d01b4860fa10ab0ca70a29860c41a6a02f9006884e1412d20021032b85e6c272a139d09cc821540a2602b10c1685cec281209630be542156194e020701058061419ee07ad0be28215413820d3d00db860ac18a117c5865384c2425f60c790a0a8504c2c9616870a2a851440e3a17c509ef4514e30620d35017c80344270a0021032b85e6c272a139b09cc860cc18a21453010385ed41a5a06ab0c1c860d404b917b5869a85b7e273613990ad280da42bbb0415012e4514e18a20d3509cd84e64082602790ad2809741a5a06ab0c1c425a600421831069a8195c2f3613950984831e4282a1413017d82fb412d20ca70b268576c1a4218330628425a630620d3509ca85e6c0cae0021017d82fb401a213850984831e4282a141300098514c1a42155f0b268314403621817010f8085c0bfa163d00808337426d213670a408013405e60303017380bfc1a4a0d3904b481afc2ed609b50c27425a628120d390690860c41a6a00d109c284cbc2e961721037e834b4309e096904da859f41a79145389ca85e6c30620d35032b8008405f60bed000980344270a139b098484e6418f214150a0980be40a320c510aaf80964082a0279013a80acc2b4a02070bf885cec1a5a06bd80d185b7c2e950519817c84e6c2732037900d880f2e3036025e817dc4e6c26121399063c85054282615a30ab2856341a420c5106538033c06f2001700d884dfc2fa602068010c60c41a6a06570bcd84e542736130909cc831e4282a14130c1e82fb4280a03cb0690800842aca158d06288329c019e0379000b806c426fe047902428081c1a7202790a3a8096c05f602eb017081a741a4a0d2909f68534c27be0a110247c4f9404c70887043d400860d7a0d3d01e583484307a0bed0a02860c41a6a065709cd84e74004213c509c38098c08f2047b0653851b40d46069b034a834a40912048f066081314057e0519016c813d4116a173a8247c329c280a0d35032b85e6c272a1309097d831e4282a14130b2e819c40f9e07cb09ef83144287e00cf01bc8081c307604130b7c834b40d7615be8244c00fc2f690021835e834f407960d210c1e82fb4280a1831069a8195c2f36139509cd84e7427320d390a3a81a8c0d360695017d822d41a52173b06928105c056202b3016c80edc15060c510bf68008426fe0025012d80dec0de601b503d78081c041a0cf701f4807a42f6a02c08010c34f41a7209b909d684eac0912048f001042a0e019e0a8181bc80fb200430ca705f68501428ea069b045a8348405f6173b015983494273612fb097e84e6418a200210bf6860e404b506bd81e583484307a0bed0a02860c41a6a065709ca84c2418f214150a0984cbc06ee0473023f834e4194e14750ac681a6c05f608b50b9d8349430760337030084f24076e00cf0bc6831440d5618290b8f817ac290606fc81e5c60f417da14050984831e4282a14130ad1861241a7218450c1e82fb4280a0c79098485054282615a30c24834e4270e13c50c18834d40cae179b09ca859cc2ce216b707dd83f0c1fa60fdb0b5c843942cea139b09ce84cbc283206bd0460822bc114e173b06948145c056202d9027a81314198214670351819c40cfe13df016080f3c07ae03cb06988436421be10d30864842f4216210a5084c8422c2d1e0a81069e811d430420ca70106850fc03c60733038a833da15030bed0a02831e4261214150a098568c30920d3909c3824bc15020a83065381f3c2cb90a8385f68501426120c790a0a8504c034601b100da833742bba0c508540c60c41a6a173b0158834940cae179b09ca8081c041a00cf00f18314419ee17ed03d781bca0d7b183d05f68501418f213090a0a8504c2b461849069c84e1c30620d35032b85e6c272a069b03508514c28a2146d0a338329c19820479023a834f40d7a00cf06288253410ae085909fc84f7c0d4e08110b8c834940f5e01b50178833dc2e7601e904a7c0ac4041906bd8c18834d418f213090a0a8504c2b460d3d0c2c834b4076613870a028195c2f36139509cf84bec27320a8104a782534307e0c51017880b9403620d2506948081c0ce6033309ef80c840d7a15b68540c60c41a6a0d3d0c2c834b407661387032b85e6c272a1309063c850542826132f0a0c8215c10b213f909ef84fa4102206fd0692825b405e20a83054085cec14be02b100da8081a30b31309063c850542826093d0c2bc215c10b208150c2ac4fe427bd1849845e851d40d35183d8c18834d4270a00d10c1e83484309202f3018180b9c05fe0d25069c85024137a17470c27c34e41a520d210c18834d40cae179b09ca84e7c26121399063c8505428260d2d01d9861441a7a16510c268613c18a20d45003380db42f521853819980c8230a30d2d01d98195c2f36139509cf84e640a8e036b019180ccc040e01b700cc806cc18a20cf70653851bc3049184f869c834a41a421831069a8195c2f3613950984831e4282a14130b2883144309a0d450bd4834b41a6a14130a0a831e426120d2906908594418a2036d01d985024273e139909978104c066603f301918155c309d) (ReplayFast.packedGroup 3 0x519832b80084270a00d10bcd84e54060607ad01038144c305603330158860842bee0d3d04da85734115a093306968104c001616f9028c80b9c309d036f8c18834d40cae002109c2803442f361395018181eb4040e05130c1580ccc056218210afb834f4136a15cd0456824cc1a5a03b30209824bc06de0d310c1f80fcc079e02f90c27457de1a5a03b309cf84e6406d6175e8ae6c349405e6173a8499c60c41a6a0657001084e1401a2179b09ca80c0c0f5a02070289860ac05621821069680894082609690984831e4282a141309e280bfc2bee18070c1f856942df20d310456824cc06d60c51069e85fc4136a06f90ae68215a3057))
def a0 : List (Nat × Nat) := [(16,0x14009d03e81a4086041), (305,0xef076034019e0cd062023c11804c), (381,0x18009d0488224100068030810c08203c), (385,0x28013a07d0218104050011), (439,0x6c832414009d03e810c082011), (485,0x18008003401600a0049023011008203c01c0064022008), (580,0x91047813c08600f), (583,0x1de0ec068033c19a08f046022410a04c), (652,0x1c00c905002740fa0610218104032011), (862,0xd5066828013a0940218104072029), (982,0x32414009d0218104072029), (1066,0x7c83541920b80500274086018), (1184,0xf107403801aa0cd04e822010007d024010c040011), (1191,0xa6830010004101f00f0070030), (1204,0x14009d04481f4086041), (1344,0x16007002000c205c0280124040019), (1345,0x16007002000c205c0280124082019), (2601,0x35419209d0308144086011), (2790,0x2980cc03e8184086011), (2798,0xb083200d0058028012408c044), (2811,0x2a80d403e81e40c2043), (2927,0x38019008003e81a00c20550280124086020), (2982,0x38010007d03081600a004d0250110040011), (2985,0xb803c010007d03881a00a0030), (3034,0x1c00c804001f40d00550280124086020), (3042,0xe806a83241700b704e8220086028), (3049,0xb803c010007d0340140086030), (3085,0x3e41e20d50668324110048), (3088,0xb805301aa0c904e82000fa068030810c060011), (3093,0x17007802000fa068030810c060011), (3108,0x3c41920a00488230110010), (3112,0x3c41d00d404e81f40f20610218104060020), (3113,0xa083500b805802a8148088014), (3114,0x31c1840a2049023c114084), (3115,0x7403601aa0d006483081440920478228110048), (3116,0x1f20e806a834019209d0478220090043)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7ab0530859741436071f0a5f8515c198215b50a57821e4125708670694421fe2852142d098484e74282a14190431821d429d6087f0a67821aa0f57143d0b164196628261415063c84c24194e164d069c81c0c18a2098f055d835142f6e04c3025f813041982165d034781eac11220cf704148021c1a6103858010834d40e060c51038382fb4001a0d390329800cc270a070f0bcd84e54273613990c168144c0a2a1817012f806dc06e60d3d0be1834b205c70d39032984f1400660021069a81c0c18a2070705f681c3c2f36139509ce84e641a4a131b017a80a64056202658be08605c036e0d3c8019c00841a6a070705f684e140e060c510387850b42f36139509cd84e641a42000d0067800cc116214d301328193c0ca606590320834f41a8a15690653806c4125602e3069480e1413b609750c268283c13520485052e851a404ae0aab0660809e4041f01f30107424ae2ad20ca704588348417da139b09ce81cd4090a14f50ac78613428d209df069483304006a004f0165c0b2c057d073586538348417da139b09cc8096404e2026b0bff4099600420d35038781c1c17da1385069081c0c18a2000d0067800cc29a608b10a14850ac285a14270bcd84e542736130909cc831e40e6a026500d88081c04320217013c8510405da02e3043c834a410ce0385004c8026c04ae0485023f834f415a216690a7a85e1413b2145104d4824e412560d2d06988018c010e0cdd067b856242d8f079f03b640e161a6a036501c180e141a620d3d04b782b44135114418a69834d411620703062881c1c17da0d21000681c3c2852142d09cd84e64009a0259012d84c6c090a047f01c2821e41a7a0ad10411c26a42f0a158e8132c00840e1e070705f684e141a420703062880034019e14d30458850a42856142d0bcd84e542736130909cc831e4282a14170653851bc04ca02ed0171821e42d9a0d290433855a41a7a01b701c18081c0b620279012b826fc14160a110b638263c132a0abf0440827642cee0d450a30850f4287e1441066e8208c295e054902cb815bc0ad60d310b37c231c123115698a3782b442f3902658653851bc29a608b105f683484001a139b09cc81c5404b2025b04df80994141609f38568834f20e6b0bed069080034270a139b09cc80bf40e6a047900d88096412e70279010341cd61a420bed017e8534c1a6a08b1000684e142736139d09cc8329c28de0715012c8096c08e6047b027680d94070a0d3d069882b442cc209a904b7825cc2f0a0d290161821e405961568838ac329c28de14d3045882fb4270a0c790a0a8505c04f2026b0c0b80134036e01b900d28065c26360d3d066e833dc10f20ad104db850f42cc207350a30853140e2a16768019c00841a6a0703062881c1c17da0d21000681c3c2f360d390329800cc0d43047900d8859ba00670d210010834d40e0e0bed069c80bf40ca613c5038183144001a13850a158509c2f36139509cd84e64194e00330c0b806dc037201a5069e83374287a076d0515834b406e61743012d811ec2f79003386538348400420d35038382fb41a7202fd032984f140e1e1385038183144001a00cf0a1685e6c272a139b098484e6418f214150a098144c042e0225013c817f4305a04f50b1980134009e025b023d834f426ce131b01b28252c06e60d31069681a840f5a09f309ef84f94006604c50260834a41a8a089d04b785c16157609a884f9c34c427da13ef09f9827cc1a8a16d584b884e96147e091084f9c34e42f6e04c3025f81c66113a096f0448400ce1982146306968194c278a0021069a81c0c18a2070705f6850a42856142d0a1384e54182e0bbf098484e7418f2132f047385bb42dde0a2d0b87828a4143217050a278533c0bda14af09d281c6413e603c103a880f1c0066132c8350c4c2418f214150a09851442896143f09ef81a841982071704b4c33040d12075104fb8130c1a8907ad865381c1c17da14290a1384c2425f60c790a0a8504c2b7e13df0068833040d43003702648131409820d2906a282274107601b584ba8224201a31463038b81cca019f0bed069284f2405da17ba8010c5e6c272a1309097d831e4282a14130c18834d40cae002104b48034417da140500da861241a7213c509c380c0c115e069b03508515c28a2146d065381eb42daa00cf01038144c2fa604f9017885ca427be0811043a850c40cc516d580da8034417da09690a02860c41a6a06570010861241a7213870181822bc0d36146d065381eb428a206a109e284c2425f60c790a0a8504c18a207bd0b5f84f7c2e5213f5027c81be40a1e17f08b5fc20442d7d036f8696834f406d6036e83dec24fc129a09510696834f406df05470b6a857da06070d39069280bc42e7605170be9406d601a20bed0a02825a400421831069a8195c1a4201b5028c834e4270e03e901bc80dba036b03030690825a430620d35032b85e6c272a0d2501db85f6405d60417015882a0c30760c5101bd85fb4307206f30653806d40d7b137f010340c0e1a4200d105f68501412d200210c18834d40cae00cf018180dbc0a320d3909c380fa20a3314750b8e40fa61a420d3909e280bdc2e85036f862884c2425f60c790a0a8504c06f6035f01b4834c41a5a06ab0c1785d2a06071831069a8033c18a20d21006882fb4280a096900108195c2f36139509cd84e7427320d250bec80bac0a2e02b1015980b642fda025d01bd80ddc307203e90379834f4194e01b503d784dfc041a0cf70be9807a428ea0cc1035181a6c0d2a067f0b9e4034600421831069a8195c2f36139509cd84e64270a00d1018180dbc1a421833017c8004418a217b5012c834b404f202b303558081c0d7a15cc81b7c0c0c30620d35006884e1412d20021032b85e6c272a139f098484e6418f214150a0981eb4040e0513010f80894056203330c10834b40766182b0ae6822b42bee0d3d04da80dbc0a320c510bf885c642fc207bd066e84d240aae010101918004406b2175f842b821641a6208110499c20c427bd05198c18814641a69) (ReplayFast.packedGroup 3 0x783866e81e6c287a16930b2e81dd419820783050dc13241555087f8a098505418f21309065385934115601b700d28065c1a7a0cdd067b825141382162f038e857a20cb314130a0a831e42612003306538593405c60d39032984f1400420d350381831440e0e0bed0a148509c2f361395097d80034070a0473023d8094c0cb201b900d28065c2d0e0cdd067b850f40e3a15b709ef419661a6a0d3d04a28504c282a0c7909848329c2c9a08ab069c81c1c17da13850381831440e1e14290a15850b4284e0207028980864042e04f5004c8026c009a004f098d819641352087f040682044101e0d2d09ef8018c19ba07bb0a1e81db42c5e))
def a1 : List (Nat × Nat) := [(16,0xa004e81f4086041), (25,0x19009d03e8180086041), (103,0x6602400fa04902180c0040008), (104,0x3a015e0a9052022010e028), (218,0x7f83b81c20d0067831811c04e), (263,0x14006002fc08203c01c00c005e020), (306,0xa685001e00e1064830013a08003e814008604101e0080032011), (357,0x8883380dc050027812808c00e), (369,0x3c019809d03e8180086041), (385,0x78033010007d0340184086030), (439,0x7c035010007d0340184086038), (450,0xf004e81f40d00600280124086041), (500,0xf006402000fa0680308160086030), (652,0x3c419a0a00488230110010), (812,0xf004e81f40c0050024810c082028), (848,0x78030012008003881240820290100064022008), (862,0xa0030010004101e00e0052020), (906,0x5241e20e106e03341800bc04e8240118080028010c08203c0140080032008), (908,0x7703841ae0cf066831811c04e), (922,0x1900a804801a00a004301c00c0040008), (961,0x2000ff07b03a01bc0c205e02dc1520a204a024811408803f01e40e206f034810c068028), (981,0x3e41920b505802a4110028), (982,0x1d00e106b835419a0a40508274110071037810c05000f), (990,0xd9064826410007d0340184086038), (1041,0x8003c41d00e106e03601a00cb04e81c00c0043), (1087,0x1c20cd064827409004302080e4050019), (1173,0xeb066832c09c043), (1177,0x6b832418e0c20510248114084), (1204,0xb0055029810e071037810c05c00f), (1209,0xa4830010004101e00e0060020), (1273,0x10107883840f0043), (1293,0x10007f83d81bc0be03f01c40de02f), (2514,0x7f83e41bc0d806b831812c056), (2740,0x1f20f10708334152070), (2871,0x7b03cc1bc0d806b835418c056), (2911,0xcd064829013a099046022010a004), (2915,0x7c83d01780b705a8290128034), (2922,0x7f83e41c20d806b831812c056), (2946,0x7f83e41c20de06e03601a0060), (2991,0xe806c034019a0c9061028812408a0440158090043)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6550325818f41a7a0d4501c285ad4194e0d310008857ac0a2a0271019a813dc13d60c510b1e85f440d7e0cdc84f5c34241a6a152303e2822742bde17268459c342408e604790459834f213270d390690834d400ee0d090171820ac05fa13890385851fc2eba13c509cd84e64305a047d028a85e0404b20d3d0008822ce070a0ca68415c1c2c28fe175d0a0482fb411661766823ec34841a721389017e85d0a05c70d21069a801dc1a12070b0a3f834e4278a139b09cc834942ec602e3065384e0c08f2047d032a8192c1a7a04eb05f6851c4100207c503db8314419ba07ed800b81d262c7a065981388096209d70d2109cd84e64300e00110bf2411f61a420d39023c84e0c1a4a147f09cd84e74273217d30040814540a2e0bed012c85e8c2d761405000b834b42efe16e28171c34d400ee0d090385851fc1a720385069e8192c05c503858a3582b542a4102e3869c834d400ee0d090385834942ec60d2109e284e6c273a139902398020405c603830ba18097426c202b3014c40b8e1a12070b0a09831e4282a130905f68563428d61405034d8349428fe0c5103df85fb4100209930379402061a7213c509c48601c0a2e182c803bc00cc00420d35038382fb4270a0703062881c3c2852142d0a1385e6c272a139f09848504c28320d3909e28194c05c608ab032c806c4040e0513010c8087c0b62021701c2858bc08fa0475069e8251400ee02e90694802040572035d06968203411de08e7043082864105208ca815cc22ac128a15af09cf84c2418f214150a09850641a62096f041482184101a081109ef84fbc12220089848b828ec119900818010850b4006602e3069a822ac070a0d39032c81c1c17da1385032981c0c18a201b1038785e6c272a0207028980864043e05b1010b858bc08fa0475069e82514284e142909e2801dc05ea02e9069481fb4148a0d450ad7858ac09d606270005850ac26120c790a0a8504c265e14110a0b80264013602b9069880224010e0cf70040807c41056080d042282044101e0d2d09ef8018c27e20cdd03cf860bc1122089703a48219c140207f5052381e320e930cf70984831e413d6074904f881e34147a14ae8c17c263c12ee17c183098567e0af60a608415c34f426120c79043a82184299e14d70415852bc147a159f066e8018c1a5a15a9850c8239a2b3f0d3d0984831e40f3e00ad8ac48298a01030087067b802241a8a0d2904a282fb4270a139500d88081c06660217010f8002c11561309063c83304010200ad04f5827c400ae1367008281c8c1576080d0407834b4295e0063051e833740f3e0c7583ae81e3a157714eb0440c220410c107ed8ad784c2418f214150a0984fb427be13e50a758220c10c100818043833dc01020d45069482fb4270a139500d88081c0666021703138087c001608ab063a8305c177e13ad097e802b400ae1367008281c8c2af600f103f6803e4144e087504228224412ee061502e58173426590a278a278515c0ea100ad8043833dc010201b1060b82efc273e12fb097e84e64008200f70056801f4020a134d09a48337400e2079f03b6828ac0ab20a27019185b3c2b510a45855d81b7e12ea09a8815cc34d411560d3d04a2834a42b5e139f0984831e4282a14130a0c825bc105209a9043082aec101a08110407834b427be006309f681b7c19ba171d044b8531405720a010a5182914119a091a815cc34f426120c790acf827c4295e0a3b0531824440f3e17c0803bc34d41a720475069e8251408fa0bed09c28314403620207010b8087c043205130005822ac273e130909ce8505428261419027a80134009e1647098d80ae40136009f003b834b4101a08ef043a853ac11ce08610a6f8533c13f308cb0414821aa05730d35069c811d41a7a09450005806c4115613850bf08041402620cc10c1780ae40d1e09f9007b85c741a61182f8098833041a720d35069485edc098e003906a282aec1352097106988021c19ee1821839185fc60fd6157a8bf0c34e408ea0d3d04a2811f411561309063c850542826164d0b158569c10ae0d290bdb82044098a04c706a284f7c198215d1041881fac2fb30d310be0c021c19ed162f838382fb40e060c510005822ac1a7213c50387850b4284e17d3027c80ba41a52162f04a2858ac2c7a01010a768337426ce00570098833040d1e09f90b8e834c401ee009b01ae834b42f7b080d0bcec28ac11cd00f78694833040d1e0c7505df84eb425fa133f00438010419ee00f70b9ec1c8c01e1171d84b78593e105208908b17c34a417da000b0455834f42bd207830080853b40b26136701b38015c1a62013104b7820a41982068f0b16c27e411210385832c834e400420d35038382fb405fa047901c2419661a6a00330171822ac1a720653001081c1c17da13850381831440e1e142d0bcd84e5426120c790a0a8504c194e164d032c80bf405ea02e9043f834a4040e05b10199858ac1a7a15e9023b81e0c2b5e094903cd8165a2b5f1309063c850542826164e83cdc11dc28261415063c84c24194e164d045581c0c18a214290a1684e7c273209370494834b41a62031d02b98018c19ee0cdd03cd8592c2d261457038e856bc10e9162b8a098505418f213090b26822ac128a09c10b27457a611560d3d03c18164c1292036701ba834c41a5a08290adbc20342c55078382a3834b4126e080d0c064196628261415063c84c2400660ca70b26834d405c608ab069c8194c278a0021038382fb4270a0703062881c3c2f36139509cf84e640cb2087f01038144c0b6203330be9813d4138a078304a28215c10b2080d0408834b427be083109ff834c42c5e035d066e852fe00c6144182ab80c720f0708ab069e8297412920782852ec329c138a14130a0a831e42612164d0c018215c10b20d29040881314098e13df066084fe427fe14630068826362896075083c1c34f4194e09c50a098505418f213090b2681c0c18a2142b0a1384e7c2732099504c6824dc12520d2d06988151c0b2e031d02b5815cc0aea006306a281e0c19ed) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x517027a85f4c066e147f023a8329c28d608bb04f8827ac11460d29051ec1314097e0cc106a281f9414770ac50401427c61a5a03750bfe427ae28261415063c84c2405c60d39069a801dc1a1204f709c481c2c1a4a176309e28601c0a2e17d3023a8329c2c9a095b049b8600c2ff209a70bf5835121177070b062881efc2f26176e8040c34e41a6a0077068480b8c09ee13890385851fc116602fd0c16802040a2a051b04ae822ac2eba08bb069e8264e15aa1796845dc2574273e139b09cc81e0c2f02025f0006831440d5606ad018e834b209ef070b0984831e4282a141305f68501428e208bb0b8a40b8e1a6a0077068481c2c28fe0d3909e284e641a4202e304ae85d7410561389017e822cc1326) (ReplayFast.packedGroup 0 0x13d70d39069a801dc1a12070b069285d8c278a02e3027b84e24300e))))
def a2 : List (Nat × Nat) := [(59,0x1e009d03e8180086041), (64,0x3c013a08003e8180092043), (68,0xf907b83781b40d806b835018c0c204b02480ac052), (86,0x3e41ec0ea07403981b00c205c02d4144078), (123,0x2b813808602e013806402e00f), (348,0x1f20e8070833c19a0c904e8158090043), (369,0x1e00c804e81f40c0043), (450,0x3e41c20c105e02a4140040), (574,0x78032010006c0340160086011), (629,0x6603200d8068028010c052011), (635,0x1c20c90608274086010), (812,0x9483200d00500248118088008), (879,0x8003fc1c20dc06c034019e060), (932,0x6402a00d0050024811808803501800a4032008), (961,0xe106e033419209d03e81e40ea043), (973,0xaa03841b20cd064828413a07903b81d00e206902c0130086028), (1014,0x320150068028012408c04401a80c0052019), (1045,0x1c20cd0608274086010), (1088,0xef07403601a00cf0658324188048), (1113,0x7082f01400710348124086040), (1117,0x2a80e1064830415209d03e8134086018), (1222,0x3b81600af053029411c02e), (1225,0x7c83841b80d00648304140060), (1269,0x78033013a08003e81e40c0043), (1272,0x2a80e106a02f014009d03e81e4086019), (1276,0x7903a81b40d3065832418e0c204902280a404a), (1299,0x1dc0ed057829811c02e), (1309,0x7f83841820be05e02c0140040), (1310,0x1c20c105e02c0140071037813c086040), (1314,0x7f83e41c20dc06c034019e060), (1326,0x1b00d0066832413a07d03c81c40de0690280120086028), (1373,0x3bc1d00dc06c034019e0cd0648310098048), (1594,0x7b03cc1700b705a829812c036), (2592,0x15406a01f40b0055029011006a014), (2655,0x15406a01f40b0055029011006a019), (2767,0x10007c83a01b00b803f81e00ee057), (2772,0x7c83cc1b80d806a8310128054), (2775,0x1d00d8068033c19a0c904e8220090043), (2779,0x6c03541a00cd0648318152048), (2804,0xbc03e01c20dc06783341920a904e82000fa068024010c070019), (2837,0xf9070833c19a0c90548274090043), (2838,0x6f034019e0c605782380de04e), (2855,0x7703781ae0d0067832411c04e), (2958,0x7703841ae0d0067832411c04e), (2974,0x12605b82bc0cc036017009c044006), (3022,0x7c83701b00d506202d4128054), (3038,0xf906e03601aa0cd06482d4128054), (3040,0x2fc10007f03e41d00d805c02000fe07803701780ae03e), (3052,0xd605b010c032017), (3056,0x3c01c20cd064830015209d04001bc0d8069028012008604101e00a4032017), (3064,0x3fc1dc0b7057829811c02e), (3088,0x3fc1dc0b7057823805c027), (3095,0xbf03f81f20e8070837c1b00cf05c028410007f03c01b80ae03e)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x14eb04778239c299e0a1904fc404c600ee0d39004081c1c17da02ff038781c0c18a207ad000581c2c1a12138709ca8194403621817010b8013c1156164709e28144c09ea021f010c8104c08f2063d069e80b8c1386026501d980db407f2009b015b85f841a520105015c804c401ed07ad831e834f41a7213c5003b819440102070b038381c0c18a20d0909ca80b8c115609c3013282fb405fe138704cc8266c0e1e14290a168509c273e1309063c850542826141906538593410fe17c304068144c042e0857027a82e74001a0ba1043a8013c11de08e70a2e828640f5a08ca843fc504c282a0c790984834e4278a00770328802040e1607070381831441a12139501718329c2c9a063d069e822ac1386026505f680bfc133a099904cd81c3c1a5a03b301b682b5410fe162b042c8215c302e0d2904088104c27be03f9041885c2a15ab0d2d01d984e7c27320ba70b69834f40aae0ba5066e81eec14bd08ab831e834f41a7213c5003b819440102070b038381c0c18a20d0909ca80b8c04ca0bed017f84e1c0e1e139b09cc860ac0a2605150c0b85f0c03620d2d043f80db404bf000d012f418f61a7213c5003b819440102070b038381c0c18a20d0909ca80b8c04ca0bed017f84e1c1332099b00db8605c0a2616330be9813d408ea0a5c8171c34e417da02ff0bdc8342204cb0077069c802040e0e0bed017f81c2c1a12138709ca81c0c18a2070f0328834942b9a131b0158809942e250081869c84c2418f214150a09860c41a12147f0040813dc05c60d3d04a280e14194e063d045585d74148e047904e182b542dce16258406856f627be1523842b82e5627e60860856ac01dc30620d090040813dc1a7202e3069e8251428fe03850653818f41156175d052382e54019a0ad504ae826ac07c21751032884e7c27320d2d01d980db42f4a03f90a90c106c06410b958984831e4282a1413062881f142abe06a7037a8610c2b4d0a478653834e427120077032884e7c2732182b02858146c12f20c510005858f419ba06bf0360834b407660a3d81b680c8212f3139f09cc81aac0d5a0d2d01d985c6c0641063d8c188342428fe02e3069e80e14194e008104a2834e409ee1389003b85d44278a1309063c8505428260d250ae684c6c066e02a1052380334001616250bdd80164280a14710ad182e540d4902e3869c860c41a120081027b84e2428fe0077032880b8c2eba063d01c28329c08ea182b02858146c2bee06ab035f8314419ba000b0b01418f6010202e304ae81e0c30620d090a3f85d74115604f7003b834e426120c790a0a8504c0c7a0473023a811dc194e164d04bc857dc132f09370ade425e600ee183106848020405c60d39027b851fc2eba095d03c1818f408e60477023a8329c12f2037d0a35822ac27121751032884f140a3605b9027a82974125209970698820040f4207c3067b827ae0ae6059684bcc504c282a0c7909848593428fe175d045583144128e06a703df82164114717f709ef418f61a721389003b819443056051b02e3857dc0d5606bf06288337406fa031b80d78164a05c70d390c1883424010204f709c4801dc2ea2147f032884f1426120c790a0a8504c2b9a0303028b80cdc08ea04f50afb8329c126e146b0b26828f41a5208a30c014020630620d09003b834840102171b01bb80de41a5a0d3d06288256c0d5617908040c34e430620d090a3f83484116600770ba881944278a139b09cc811f404ba082b015985cea00ef0d39069a801dc1a12070b0171802040caa064b031e834f41a8a031b04ae822ac1325031b8684851fc1a6a070b0a7d8330409ee13c5069280c6c2ec608a30694813142d91031b8684834d40e160d2504a284f1409ee17630c0380cdc148e02d90a3f84e6c273a099304d0850c412b6097104bc825d41a5a0d31069480d7405861777051e851442eb500818171834d400ee0d09038580c6c12ba08ab04c9834f41a6a0077068481c2c05c6031b04ae822ac1326147f0bae8020409ee0d390984831e4282a141303c18548405d20d2904f5831442ed20ac506a28548c08ea04770653851ac2c9a176d0ad7827c41252094902dc834c40ad6059700ce81f0c2e1a0cf68a91c34e41a6a0077068481c2c05c60081018d825741156147f0bae8264c0f0604f70a9080ba41a5209eb062884e242a460ca70005806f42ed60937035f8269c19ba096f0b0280d9c1a611523869a801dc1a12070b017180c6c1156095d069c813dc2a4202e90694851fc2eba008104c981e0c13d60c510bb482b141a8a138909e284c2418f214150a09851ac2c9a176d0bb5827c4033a07c3028d833dc101204f903ef85f5a13d70d350984831e4282a141304a38557c0d5606a70696827ac27bd1521869a801dc1a12070b017180c6c12ba08ab04c9834e409ee138909e284c2418f214150a098548c08ea0ca70b26854842ff209a70c0185dec1a8915218a098505418f213090171834e41a6a0077068481c2c0636095d04558264c2a46047506538593428d613c5027b84e240102147f0bae81e0c2a420c51023b824dc1252094904f8834c40a3605b9027a828f41a5217690562835140ad604c102cb833040f86165c851ec28f41a1115eb89ce84e64263617dc8a91c34e41a6a0077068480b8c09ee13890be98171c0a36050f018d825740f06070b0a3f85d741156008109e28548418a209f1049b81afc0d8617f904d3833741a8a139700d785dec02c615e90b6c454861a6a0d390984831e4282a141304a38557c0d5606a70bfc8269c1a5a13df06a285dec13d7082d0c0240c6e1a720d35003b8342405c604f709c481c2c28fe13c5069285d8c300e05170be9813d413d60d3d056a8270c063608a3069481314097e0cc106a2853ee28ca14fa818dc34d41a1204f70a3f81c2c1a7a0385065383494278a17630c0380cdc128a0a47000582b542712139f09cc8267c2eea095b04b084e5c1a5a0cdd03db8200414be147102ac85eec2d8a0095018d4291e26120c790a0a8504c18a207c50aaf85e4c0de5) (ReplayFast.packedGroup 2 0x18188098c34e400ee02f700108034c270e0081032884f140606183b01bc8094418a206ff0bdd402061a720077032884f14273e130909ce850542826141900408509c285a1429038581c3c0e0e070304cd826641a120bed062884e54270e02ff013280b8c0c7a0d3d04558270c0f5a01b10005811e4302e0217002684c6c02620d2d04068218410ea))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x13c503288342404a20d3d069080bdc270e139509cd84e643056047d02898145406f6035f01038082c04b20d3103e880614002a06f7036b833da04a30d39069080bdc06ee) (ReplayFast.packedGroup 0 0x4cb))))
def a3 : List (Nat × Nat) := [(59,0xf004e81f40c0043), (64,0xf007082740fa043), (152,0x3c019809d03e8124086041), (296,0x7803201000790360184086041), (303,0x14803401600a00490230110032011), (306,0xf0064030013209403e81c40d00610218080030011), (369,0x1e00c8060024010006c030810c078019), (397,0x17807c02000f2074034016006a019), (1105,0x6c031c1840b805102801320920450220108018), (1212,0x154060828013a09904a81f40c2043), (1227,0x7403841aa0d00668324110048), (1269,0x17807c02000f207402c015c070037), (1310,0x15406a01840b80550290110032014), (1315,0x1e00c1054028013a09503e81a0086011), (1482,0x7403601a00c9062022410e048), (2685,0x4001fe0c105e02bc140040), (2704,0xb083500b805802a8148088014), (2705,0x3a01b00d0064831010e048), (2782,0x3a01b00d006483101840a20490228108048), (2805,0xa601f40d80550280134086011), (2834,0x7403601aa0d006683241840a20490228108048)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9c300dc850a4284e0d3909c381944278a12fb0129811e4194e165d0b4383304173615b506948226c09f2080d01fc8575410c504f9807e83424004206f100988094406b209c30441801dc01a60d3909c384e5401020651069682e842df20d45020985ea206b301b90098803f404a20d09003b8008401a614290a168509c1a72138709ca8194426120c790a0a8504c09f20d2d049e8203411ce0a2b066e80694040e051301ac413e603720131007e809441a12007700108034c2852142d069c84e1c272a0081032884f1426120c790a0a8504c0766036d047480bc405ee0301017f80b9417da15a3027c8081c10cb01b100d28288c19b904f985f6831e4261214150a098568c1a5216590660834e40a260413027c80fcc098204c906a28261429d2086501328204410860ba48132c21d429d60265042f453a617da0c79098485054282615a3069485964198204c90ad782acc1022084105d2c4f7c2e5208908559c21d429d60265042e41eee0f7617068511c329c1203146d03d5423a61a7206510aca85f4a110701b90098803f404a20d09003b8008401a614290a13834e4270e1395004081944261212fb063c850542826141100db8081c066615f7049e820341106047304e1811d4194e164d01fc8215c27be08af047481c42110701b90128801dc1a1200210069834e4270e13950328803f4036e02070199857dc101a0131049e8144c2852142d0984831e4282a141301acc60ac2fa60bed017880bdc060202e50ad1821d429d6085f06948099628ae0883034f406e6026200fd01288342400ee00210069834e4270e1395004081944278a139d09cc83494060603b701788270c2d760265020b80ac40c02156d0aa480fb4040e17a901a3834b4070201b906a2834c42e1e16dc8098c03f404a20d09003b8008401a614290a168509c1a72138709ca802040ca21309097d831e4282a14130a08834f4036e037d01038144c082605b10199857dc0262080d01ac811cc08ea047706538593407f213df047481c44071a03b7017880fb211d30477023981bbc0de216930467c4ffc10b5038d8457851b410ea085d0a2e80e1e27fe073281acc34f4004214290a15850b4284e0d3909c3801dc0ca2139f09848504c283217d302c980bc40602054902a58151c10ea0cdd04748603428ba08cf03b780c5629d208ca8098c3424270e065109cc83494076e160a807ec09441a12007700108034c2852142b0a168509c1a72138709ca802040ca213c5060b84e7c261212fb063c850542826132f0a0c831442abe06ff05f680bfc02620d3d04a6803f4144617d3027a8270c14ba0ba5023c82034173a0857042d834a4097e0d450ab78081c2b9a02170112817f42c8e03150b7b823bc11ce15bb050c83374119601630480801cc071a0386818ac34f40766031501ac85c3c0bd60d310559854c22adf0c510984831e4282a141303e88068c0dee0cdd0ab784ff42b3115cd840683144129a0bed068484e54182e0bbf097d8081c2c4e0413010b808940bfa03b301d580fbc2c8e16f70473856ec07ae0a25066e817b402ce016309c68558600e60ba7805784cb2174b0d0900108509c285202510098834f401fa0d3909c3801dc18a206ff05f680bfc0ca20a230be98270c14ba13c5027a8253418f213090a09850542abe00d309ca8020425f60d2d01d98574c173a0d290ab0812fc098e0d4505d080d641a620831051f84f7c2d7e1443066e8068c0aae02070209817f407e205eb02f780f64156605d982ec82ac217430d2d01d9834f41a12139509cf84e6407da0413020d8081c064607d102ac85f8c14b70a5b053142e7626120c790a0a8504c15ab089b0b284297618a2094d063c84c24282614150aaf84bec194e07cb0b4381bdc27f613df0a1f85afa144700fd06288094402620d3d04a6801dc1a720d09001081bfc17da02ff063c84c24282614150aaf8034c285a142709c384e540102065109cf850640a26051f01038082c0fa20185037b833dc0dae06d1069884f7c2b6208110696823bc11ce0a190465403f602620d3d003b834e41a120021062881bfc17da02ff0128831e4261214130a0a8557c01a6138709ca81944278a0d25018185cec2f76131b04e18145c056202a10028813d4040e020b009981f4401fa0cc102c8c5974194d0131803b834e41a120021062881bfc17da02ff0128831e4261214130a0a8557c01a614290a1384e1c272a0081032884f1425f601310132816442fa604f5023a811dc194e08ab049f8203407f20a5d042d84f7c1136083109ff834a41a62169301b080f3c037609f981f78266e082602068455c34b42bee03b301b582286083603ec82c8c01dc01020d0900108034c1a720c51037f82fb405fe02650128831e4261214130a0a8557c2852142709c384e540ca212fb02898146c040e15f700d9806640376093f0653833dc0dee03f90171c1b4427bd0265869c83424270e13950328834940606173b01db8105c056203ed02c88081a02630077069c8342400420c51037f82fb405fe0251063c84c24282614150aaf8034c285a142709c384e540102065109e284e7c283201310b198144c0a36051f0103857dc2b4a01a700dd824fc101a0cdd04778239c2b9e0a230465409461a12007700108034c2852142b0a13834e4270e1395004081944278a1309097d831e4282a1413069080bdc02620251069e8099405c6037901f4811ec08f20ca70a368563406f607ad01038144c04f204f50b7980fe427be1729034f822841a5204c502638330410ff00d1038b826320f5b0ca70984831e4282a141300cb806e42e890265869c84f1400ee06510684809441a7a0d2100988008401a6142b0a138020426120c790a0a8504c18a206ff05f68099408f6047906538576c0f961687031e834b406d2037a831ec31440f9614130a0a831e4261215db0a148509c25f60943037b84fec27be03f98a1f856fa06f70d21017b81944273e1399069680ecc2b4a0415020d80c8c0aae0559066e850f42d7902658628809941a71) (ReplayFast.packedGroup 2 0x6f1012982e741a5217b706a2813e4101a019701038144c082602170112813d4098a0cc102c885be4001616470add85bdc009e0cdd015b8058c012e03ee82c8c4c2418f214150a0981642032f01b100cb85f1419ed04f9869680db417410253807e8342400420081003b8034c2822071103788094418f213090a09850542abe06ef05f6804c406b2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8cb01fc824ca012f0131012880d641386088300dc803f41a12007700108034c285a1427069c84e1c272a0081032884f1426120c790a0a8504c28220bed038881bbc2abe) (ReplayFast.packedGroup 0 0x65e040e04130b7c834b4127a080d04778215c10c608e7023c82864194e))))
def a4 : List (Nat × Nat) := [(75,0x3c018009d04801f40a0043), (126,0x1e00c004e81f4086018), (152,0x1f00f006002740fa043), (203,0x3e41d00e006e03681a00cd06483081800a204a024811808a04402000fa07103481840a405002181040780380180080032004), (220,0x1e00cc06002740fa043), (296,0x1e00c806002740fa043), (306,0xdc06c034019e0cd064831012208c0440130090010), (369,0x6102dc14409904b8248114084), (394,0x3681ac0d306102cc124052), (428,0x1e00c004e81f40d0043), (445,0xf907003501900bc05482500fa0710308160086020), (451,0x74031c1600a9052022010e028), (454,0xe806e03341920c405482441180880438130090028), (508,0x6a8334152094046022010a004), (712,0x3a01700af04e8220086028), (748,0x10007f83f41ec0ee06f01f80fa07b), (798,0xf906a83341520a70508274086018), (982,0xe8058027411004302080e4050019), (989,0x3e41e80bc05a82a4128034), (1074,0x7c83241220880218104072019), (1087,0x1dc0e805802bc15208e044021c05c028), (1104,0xaa838010006102e01600a0020), (1109,0xe006a02000fa0790308140086020), (1127,0x7403601920c4053822010e048), (1140,0x3c01c007d03401840b8058028010c060020), (1152,0x3e41920b50548244110028), (1229,0xb0830010004101e00e0060020), (1276,0x70030010006102f01600a004101e00e0060020), (1297,0x3e41920b50488220086028), (1325,0x8083fc1f20f40740360170078), (1326,0x1f20e8066832413a094046010c050018), (1369,0xe806e034019e0cd064831012208c0440130090010), (1386,0x3e41d00cf06683241840a204c8248114048), (1491,0x4540b403a00f007002400a), (2736,0x2500b405401d007803801800a8048014004)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x590823ec351428221417023e4143e02620883023d803f4012e147f069c801dc0ca21309063c85054282603030be985d2c0a1e06bb035f81b0c27be0cdd09cb806bc0a92016309a684d24194e146b04e0824960f82165a8441c01dc06fa00fd004b802041a7206510984831e4282a1413069685c4407660547006685c5c17da14090457851c42e29047b8098803f4012e0081069c801dc0ca2139f09cd84c2425f60c790a0a8504c1a7a037d023d8509c2852070d045585d24101a08830239811d408ee07f90653833dc2c9a03f909ef8218c0fe603ef0698810740ae603448441c01dc1a7206510040804c41a7a037d004b811ec0e1a1749045581c142852142d0a13803f426120c790a0a8504c2fa608e902818142c0b8e03b3047a85934110508f585f68329c001601bd0bff4224e26ce01008441c03f4101a0077069e80df4012e147f069c81944261212fb063c85054282603f909ef8220c0b260549066e81ecc287a16fc8441c0674035e01bd067b8337410e3071d0b184218e101a07f3069880f3c1a520855844d820e6105a085c8308c4e6c2732025e823dc34f4026200fd004b834e400ee065109e284c2425f60c790a0a8504c08f60473023a811dc194e146b0b26818440ff20cf7041c8033417da1405034d81a8c115e173b028b85f1c09e90839869e8067400ee037d007e8025c28fe0081069c8194426120c790a0a8504c30821749035d81afc101a13df066e81fcc0a9206f083fcc11d4194e146b03d085c320fe7083103a2c248c10b506f1869e84e7c27360d3102b98021c0b2e06ef82dd80d02064b139f09cc80ecc2df2041b01924184600ee037d007e802041a720651069685c4407660547006685c5c17da140902bec22bc0d35047b803b804c41a7a037d004b851fc1a720651018185f4c0a3605c70afb85d2c0d7e0cdd01bdc06bc06af054902c9404c601fa0097069c801dc0ca213c509cf84e6c26120c790a0a8504c18a207010aaf804c41a7a094d03e281bd410aa1719069681aa40d4e097901d985c6c19ba13df028d80d5c0c06139702ab85fd40da606d50be9817ac19ee0d3101a08270c1592057d0b40404c601fa0c7909848504c282a155f004b81c0400ee17550a3f834e40ca20131018185f4c0a36035984bc85d2c2bed01318380851fc28221417023a811dc194e146b03df860941002080902c8833dc0ff20cc100fc81fca01fb0097069c84c2418f214150a098348402620473023d811e41a7a0ca703e0803f42712137d05f6833040267158d0b2e403f61a420d390098811e4194e00970239834f40f82047b003b803f406f202f70a3f802040ca2139f09cd80d64284e0705038682fb406f616f3020a80d5407de04fb009983514157a0a610520828fc0a270a4301eec33dc09f20d308099c01dc012e00fd069080de41a7201310239811ec08f20ca7069e81f04010203590a13851fc0e1a037b017b81c1417da16f301aa81944082a03ef027d851ac2e26136709ac84dac04ea0277013580034009e13c5028a813d407da16750b39859c42d6e0fbb07e183f4c1fb61343099785ae421ca141901d58436421be10d30864842f4216210a5084c8422c2d1e0133015b834a40bfe131b0129860ec2852142d0984831e4282a141302608130c07a2061101ee833041a62068f0289821c42be613df09f184f9411ce16ef034ac28b40bd90513869485ae421ca16750b39859c42d6e0fbb07e183f4c1fb616ad09d684c2418f214150a0982244112613f3041c8219c27be10f109f2856a42dd104fb869e84e7c27360925047a834c407a20d45055e8299c14820a43067b813e6010e03408099c329c26120c790a0a8504c282e059103988592c1982143d067b804cc19ba019300a78059c0bce01ca81acc025c1a420d390098811e4194e146b0239834f40f82047b003b85d5428fe1309063c85054282614110a0b8200410120abd06a280d642b1a05910b25811f6198203e980fd81fca06b3035906968025c1a720d210098811cc1a7a0479065381f0428d6147f003b85d5410020abd06a2811ec01fa02f7032884f1426120c790a0a8504c17da16f30006803340a2a026b0b9a8013c09ea06bb026084f7c198207170b2d8512c12d10359804b834e41a4201310239834f408f20ca703e0851ac28fe00770baa82004157a0d45007e80de405ee0081032884f1426120c790a0a8504c076615c106948094c17da14050ac680c062b3a02e5834a81a8a04a716f30066810542df10131803b8348401fa0379069c80bdc012e17550a3f81944278a139b098484e6418f214150a0980fa404ba047d09b984e0c26fa0515019a80acc17da0ca70660813ec2e7614050382856342b8a06a3069485ca4097e13df06a2853ec157a0d3d0afb81aec2e9500fd869c801dc1a4202f7004b85d5428fe0081032884f1426120c790a0a8504c18a20701007e834f40f8a02530098811ec08f217df06538250c12a609350a358576c2cba0d2d069882004198203b30b0485c8a04a707010a3f84c2418f214150a0984dcc2706138909be82024194e0bed06608576c280a16670128c1a8c03730745039b404c6012e0701069c801dc1a4202f70a3f8194407d203030be985c6c0a360d2d04bc85d2a01fb00970380834e400ee0d21017b851fc2736139901bb811cc04ba03350159825e42bee174b0b9d4025e01020d39003b81944273e130909cc831e4282a1413068484e54004213870a13850b42856142900698094401fa013100dc80d6413860097017880bdc060202ff017282fb41a5215a30b2c856bc15660865066080e04127a092f04088203c108202070696834c427be0413011380ccc07660673019080c8c07e6069f00318156407a203d30a28851b419ba0d45044881db40ede0ca704f68279c0f3e14af067b81d84032f01e900438060e01c60182804bc04c404a2035904e1806e401fa0d09003b8008401a614290a168509c1a72138709ca802040ca2139f098484bec18f214150a0985064012e15a3045782194032d) (ReplayFast.packedGroup 2 0x3f9042d856e42d250503803b834e40ca20081009880df4012e050f038685d241156070505f6850a4284e047b007e84c2425f60c790a0a8504c2fa605030285814540a3e08f5030880fbc2c9a09c101fc8218c27bd050f823d803f400ee00970baa851fc1a721309063c850542826050f04e1811d40ff20ca70a3581f0410020809055e811f42c9a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x145102be4140e08f60131007e8025c01020d39003b81944261212fb063c850542826037d02878509c2852070d045585d24127a080d0281811cc138604750653859340f82) (ReplayFast.packedGroup 0 0xa17139f09cc834b40766036d0b7c80c84064600cd003385d6c17da))))
def a5 : List (Nat × Nat) := [(75,0xf006002740fa043), (126,0xf006402740fa043), (152,0x3c013a07d028010c060018), (153,0x1d00c205c02bc1520a20490244114028), (193,0x13605b00f807003701900bc052016), (203,0x26c0b602b810407003701900bc052019), (220,0xbf05c02c015e0a9052023c110028), (296,0x5f82e01600af05482901400910460220050010), (297,0x1c00c804001f40c2055028010c032011), (370,0x68833c1600a00488230110010), (384,0x33c1840b005102801240910460228110010), (402,0x7002000fa07403081600aa0500218080032014), (427,0x17807c02000fa0790340160070035), (428,0x55019a0c105e028013a09903e81e40c2043), (445,0x17807c02000fa079034016006a019), (494,0x15606b02d80ec0580290118086019), (500,0x7f02fc1740b605702780fe02f), (573,0x3e01e009d03e8140086030), (574,0x1fc0bf05b02b813a043), (636,0x15606b01d80b0057029011806e019), (637,0xab03a01b20d506082e00f006102f8160086019), (641,0x3c013a07d03c8140086030), (645,0x2c015407c83801a80cd06483041780a0046022010007d0308140086019), (649,0x5581fe0f907b835816c0580290118086019), (702,0x6683241600a00488230110010), (776,0xa401a00b0050024810c032011), (842,0x2f80fc07c83d41aa08003e81e80d803c), (887,0xbc83580ec05802b814808c016), (888,0xf806b02000e805802180e006e019), (930,0x74035c1aa0c90630310110048), (1017,0x74035c1aa0c9062022010e048), (1052,0x74034019e0c9062022010e048), (1066,0x74033c19a0c9062022010e048), (1073,0x1d00d50668324110087030817c090043), (1080,0x30416e0b5054822010e028), (1097,0x9402a00d003801800a401a008), (1146,0x4a02200a804801e40d005002180c0040019), (1170,0x7c83a01820b0054829010e028)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfd00988504c282a0c79098480aa42c9a0ca7015b804ac101a00190a13850b4127a03b30473828ac19ba01a9004b81c1417da13490b8184e5c273e08ef050c8232c144a0a290b7b850a428fe16e30386802042ce616710b5b83eec1f860fd307ed859d4265e050b0a67852bc105e050f06a280f5407b60d290b478226c0b9a086102f6811e40c1617d28287c4c24056e047b007e804ac101a00190a13850b4127a007701d98239c14320a29063c852bc2d7210e50a0c80eac21b210df086984324217a10b108528426421160a2b066e84e5c144a16f702818025c1a72065109e282af42e0207fb0af640aa6056e00fd00958203408f6093d004b800640e0a0bed0386850a4285a14270098834e400ee065109e284c2418f2050f01bc80d8c06da16ff06988239c11de16f70515828a414320cdd09cb8145c0552134900d485c0c10ae085b044d823e4105e08fd0694852bc299e08770a628531c2fd2061186a282af41561051781db84c6c301d050f815b803f40256080d023d824f4012e0019038282fb40e1a14290a168509c02620081069c801dc0ca213c5098484bec18f214150a098143c0a3e03ff020b85f4c09ea16fb04e180aa40016047900278215c10b6089b06948572c098e04c5001c835141982146503f2857440e9e13df0a25856fa0a1f02b7007e804ac101a047b049e8025c0032070505f681c342852142d0a13804c428fe0081069c801dc0ca213c509cf84c2425f60c790a0a8504c283216f901f680fbc11ce08ef0b71828ac14320cdd046580aa4269201a90b818142c28ba15bf09ef8218c08f217d3028a818420a170d39098484e7410ee16e5043385314298e0d290ae580f641a8a0abd0282c28fc156102a9840682fb41a721309097d84e7418f214150a098329c28d609c103e080fe40e62168702c884f7c28ba0cc1038f821dc2dca15b50495404ae012e0019038282fb40e1a047b0098803f41a720077032884f141a4a03030b9d85eec263609c3028b80a840552000b00078014409ea0ca70a3581f040f56073102c883374269a0cc109cb804ac2d9502b7804b800640e0a0bed0386850a4285a14270281811ec026200fd003b85d5428fe0081069c81944278a139f098484e6418f214150a09834b40766036d0b7c823a42e92051f01ff8105c0836041d04e1813d42df6032101918018c0ab2175b066e8517428a2144b03db81eec28860ca709ef811e40016004f0261834a411360875015b8214427e2050f052f4130e1a7215a1026283514198203d3855e857ba056f139f09cd80adc07a60abd052f8299c125e0a430bd340f4e056e0d390a08850641a8a15c1026185cbc105a15af034582244125e0988815bc0adc1a52082d0ad781a2c125e0d3101e880f4c1a8a00a184fa8224200330503023d804c401fa00970a3f802041a720077032884f1426120c790a0a8504c0a1609c30050859342b46155f065382fb408f20019006685eec12d2093d0b9a820340d7606bf036184f7c19ba13f309f784e5c03520861044d834a40a0a03630698826142b42096d06a281814157a0a3f0b87829a2130b03630698834e407ce17310b9783514147e173884b6c34c41a7203f10ad080f64274a0d448282c03340132050502008029c09ea15c901f7425a600ee0131063c84c24282a1413007e802842b460bed006685934194e0019023d8025c2eaa147f0040834e40ca213c509cf84e641a5a03b301b685be40a3e03ff020d813d4009e032101918019c00c6175b066e85144289613e303db84f7c100213f10287c2af412d204c106a24028608f600fd02858270c02620077004b85d5428fe0081069c8194426120c790a0a8504c0a1e093d0457811e4014214090ba582034110606ab035d81afc0d86085b00668002c27be0cdd04188218c03520d3101b1802640ff3040101f740286012e00770baa811ec01fa050b04e1822bc0a1e01310040834e40ca213c50984831e4282a1413069285cec014203b7028b8105c0542142f035d813d427be07f900668261407e108af8a3f84c2418f214150a098329c28d607c10400820242c960591055e811f20ff30bed0a3885ca40d4500a1869c84f1400ee06510b9d8145c09ea02a1020b83494076e050f023d804c401fa00970baa851fc010208af005080fc412da0ca704c282fb4280a1471034d8229c1a5215a103fc426161a4a131b000585eec00b21471002480adc1a5208a70a0281a9212db047b0098801dc012e17550a3f834e40ca2146b03e0820042e4a1397066e824d6145607ba8457c34e4278a0077032885cec0a2e04f5069280edc0a1e047b0098803f4012e17550a3f80204308200cd05f68501428e2069b0453834a42b8207f982628351419820abd0a7d4143e08f60131007e8025c01020d39003b81944273e1399069680ecc06da050f0a048220c019a16f9020d80c8400ce0097023d834b402621399003b80ecc06da139f0040834e40ca200fd028785024110600cd0b7c8106c06420063066e81edc064613c5028f813d40a1609c30baa851fc26120c790a0a8504c265e06fd03fc8329c08f2175b0a288510c27be0801055e835142b8204c10261834a41982089b041681a1c10ba087384398225211070bed0a38815f20ff30131023d8143c00ee0d2d01b680ecc01fa00970baa851fc01020d39032884f14273e13990a3581f0410020abd06a2857041a52089b0bb8803342df2041b019080c8c00c60559028dc1eec19b9050f803b834b406da03b3004b85d5428fe0081069c81944273e13990997850642e7617170ba480cdc0aae0559006680c8419ba0bed003381edc2b2e1471037e8583c12d9050b823d804c401fa00970a3f802041a720077032884c2418f214150a0980c0c2fa60515028d8147c0a16164d0ad182fb4019a0a470b7c85d2c1a59050b8a04803f4012e147f0040834e400ee06510984831e4282a1413028585d2c101a06bb09ef8143c148e09c1030880de406c607f3069841846019a0611043180fba0a1f140905f6822bc2ecd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x13c50b39859c42d6e0fbb07e183f4c1fb616b90872859d4265e141901d980eac11ce16f7086c828ac144a10df066e8434c272e134900d484324217a10b10852842642116050b01f780ffc0802040d03028013c0136016702f684cfc271a168e8285c5ae421ca1419003b80eac21b210df086984324217a10b108528426421160d3909e28194408f6) (ReplayFast.packedGroup 1 0x10060e0a0bed00988003c056e012b0406811ec127a07010386850b4284e0081069c801dc0ca2))))
def a6 : List (Nat × Nat) := [(12,0x3c014009d03e8140086030), (80,0x7f83781a00cf06302380de04e), (149,0x3c019809d03e8140086030), (340,0x3c013a08803e8140086030), (347,0x3c01a809d03e8140086030), (489,0x3fc1f20c105e02e015e040), (512,0xf0064830414209d04481f40ba058028010c060029), (609,0x7c83c01c00c105e02e010006f03601840b804f0218100060020), (642,0x8003fc1f40f907703781ae07e), (651,0x1f808003e81d00c2050026810c078011), (653,0x3e41e80bc0548250086034), (776,0x7d03e41ec0ee06f03040fc043), (1020,0x8c838010006102f01600a0020), (1081,0xee06e834019e0cd063031411c04e), (1089,0x6683241820a00460220086010), (1111,0xf9074030414009d044010c080028), (1178,0x3e41aa0bc05a82a4128034)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1909ce84e64034e01b70103809e4056203330b7985f2c2bed01a7869e8004c1a120021004b8034c0cae14290a168509c272a001909ce84e6418a20703045580664040e041302d88089404f202b10be5834f411560c51000c859cc2ce216b707dd83f0c1fa60fdb0b5c843942cea139b098484bec27320c790a0a8504c265e1419069080ddc07da03ef012e8096c07560481023f8005421b20ca701fc8437c28de182909ef8434c304a05970864833dc217a056d02bb815cc21620d45069884294124e0983036984264122206f70845820ec27fe07b9069481ccc19ba03d709a68059c029e168e80ccc4c2425f60c790a0a8504c036601a700cc806ec194e0cdd067b851bc2bb6143d01fc806162c9207368095c4e742732174c8009c34240042009700698195c272a1309063c8505428260d250b9d80ac4066e0207025f834f400260bed038381bfc2e920c5101bc806c4034a0d21066e8568c1445001386848025c1a4a173b019b8008401a61395032b80ac4040e04bf069e80acc002606ff034c8314410ca16f28009c342400420097006984e540cae173b01588081c04160185067b83494066e04bf069e81ec4056613c9000c85eec0026012b04da85bca0027173b020b83494076e14270984831e4282a1413062881c0c2e9203f104a980d1c1a6206d7037b8576c00260ca6825fc195c0042142b0a1384e54036e01b30afb8069c03760c510653833740dfe18290a1e82fb40a2e031d851981db2012f0d090010850a4285a0019069a800cc0e1e07070381822e417da0c51004b80c74128a0ad104da8563c13521785025f8534c2ad208790bd98329c27920d2d000580ef42de104bf868480084285a0033069a80c74128a0019045c82b44135209b5004b8563c0e060c51038382fb40e1e139509cd84e741a4a013109e480b640256064106a28277c309a17ac818ec025c1a120021069a81c0c18a2070705f680064006608b90387850a4285a139509cf84c2427320c790a0a8504c1a7a064f00db8081c0562033300988534c0f06060509e4859b42dea16cd043c8002c001e0d2d04088329c06ea031d09ef826ec00c604bf066e418161a1200210a16834d400660d3d038382fb40e1e1395032781c0c18a201b7010380ac402620783000c8534c06660217010f80864012e08b90a14859cc2ce216b707dd83f0c1fa60fdb0b5c843942cea139f098484e6418f214150a0984cbc283206050b268003c11ea004d0027826f4263616f50b66821e41a5a085101ba80c8c013603ad099f8436421be10d30864842f4216210a5084c8422c2d1e08230305c3424157e0acb0b67835120beb130909ce85054283205f48302c0084285a0d3d038382fb40562013103c18006429a60333010b816c40e060c5100db8193c1172070f0a1484e7c2612139d09cc831e4282a14130a0c80aa42dea16cd043c834b410220375018e85a4427be05930031826f419ba047b025f8002c08fe004f0ad7817d61a52086b001a85314198205038a3482842097f14290a15831e4282a14170653851bc3022143d0a6280344091716770a30411ee1172130909ce850542832099504948563c1a6214c502b5821ac056f09db06a240aa617da02b100988085c2bd6131b069680134126e000d000585a1413760ca68098c349427921806804bc342400420d350381831440e0e0bed000c800cc1172070f0a14850b4272a1309063c85054282613c503298025c128a0ad104da826a4025614d30098860042c9a000f0653806c4040e0219010f8189c042e004d002784d9c26360101008285bd410f204ed023c834b42f0a16610a3483304006a00e30096834a419ee02b9052280d741a8a00990c178018c0353079f066e404c600320d0909ca800841a6a070f038381c0c18a213c50329800cc012e09b500958534c285a0945045c82b4413520bed0a14804c40552080d050a834b42f0a01a9043c40aa617da0d090a37851a4194e0cc100d88002c040e021f010b80134009e1367001a804041a5204790ad7406a61a12065309e282ebc175a15eb01de80ac40c0217aa8098c534c117216cd05cf8215a02570bed06848601c2f7602b100058003c040e00fd8653851bc0f59009786848194c278a0021069a81c0c18a2070705f680064006608b90387850a4285a1395069e806dc30020207010f816c4042e02b101998601c012e09370b7a82034173e085704de826ec11e900978010850b41a6a0033069e84f140e0e0bed0c0381e0c003214d3038183144036e0653045c850a4273e130909cc831e4282a1413069680dd42bd6031d0b488164c2d9a00630245811cc08ea0811066e8329c0f3613df0a1e851bc00ef0387042c400662736130909ce831e4282a1413069c84f1400ee0651004b851fc2eaa00fd00408006426be137309c184e2426fa0ca705f6833042c9a1405038281a8c2a7e0883033f834a41a4a173b01db80b640c0202bf025f8351429f607e5055e82adc10120d3d02f581ecc2e7d0081817f85b6c2ea10019807e8025c1a720077032884f1426120c790a0a8504c0262047b028180064284e142d038281c3417da02b7049e804ac101a02a90b268003c194e008101bc80d8c06da16ff06988239c2dee0a2b051483374272e134900d48145c2e06040103ed834a40c0a03e702f58182c0bea04f58ae4813d20fb7089b035dc20a410c10605838282fb42852142d0a3f834e42736130909ce834a42e5e03ff06a282af4147e0a6103fd81ff42dda144f0b968142e098e04c50261c1d3c1981040189f181c4a07ff14150a0884fb429e10081804b800640e0a0bed009880aa4001e02b7007e804ac101a047b049e81c342852142d0a13801dc2eaa147f0040834e40ca213c509cf84c24273a14130a0c8100407da16f1028f80ffc0c0a04f5002684dac2e1e08f304738142c10ee16e50a628531c294a08670465834a42b9604c306a281fec0fb6050f851f82aba0a17145d0a6c85d6c0bd504018a098505418f21309007e80aa42c9a0ca7004b810040031) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9b70b434069e003200130a69834240042009700698195c2852142d09ca84e6c2612139d09cc831e4282a14130a0c834f4034e0bed038381bfc28ea08b5045583144036e037d01038104c04f203ed01db85bd410ea087906908097404b6081f000d811cc090213df034f828440ce6178280d3c34f400260d0900108025c01a606570a14850b4272a) (ReplayFast.packedGroup 1 0x4170c51037f82fb40e0601a700098025c01a6065709ca80064273a139909e480edc2636012b0b7880a6c06d20015000880ac41a5a0ca7010381f3c0c7a))))
def a7 : List (Nat × Nat) := [(9,0x33018009d03e8140086030), (12,0x7802740fa043), (59,0x3a01b00d006482c01520a4044021c090028), (64,0x18209d03881840a2043), (75,0x30013a07d0300140086030), (126,0xf1074027411004302080e4050019), (149,0x1c008003e81840b0050026810c040011), (152,0x2980cc03e8140086011), (194,0x6102e016e0b005482901440920450220108028), (204,0x3c41aa0cd04e826412808c03c810c082039), (211,0x3e018009d03e8140086030), (212,0xf905c82dc086034), (261,0x30014209d03e814009a0490218104060018), (340,0x2820f1070832412008803e81b00a004d02180c0040019), (347,0xf1077833c0fc043), (398,0x7e83541780b805a8290128034), (511,0x33813a090047822409e011), (512,0x3901680a80528288112024), (573,0x7883a01c20d9065832414209d03c81dc0e0043), (581,0x1d80ea05e02e81600ae052028811808a), (609,0x3b817c0b0055023808602e), (634,0x2e01100780240100071036017c0a004f0180080022008), (641,0x3c41dc0ec074034015e070), (645,0x5f02c015408e03881bc09e043), (647,0x8003fc1f40f9077035c17c07e), (762,0x3c41d80e8068033819609d038010c02200f), (773,0x8083c41c20c004001f40e806c02180ec070030), (861,0x7403601ae0d00678324188048), (1005,0x7403601ae0cf0668324188048)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2a70bba813bc2c790095800c834d41172070b0a39851fc2f360ad704008200c0f2a0cf700cf834f4004a095d0bc78267c0f06064b0494825240de10025800c834d4117204f7056b81c2c28fe0d25009884f24066e178904ad827c2002b001d06288004c1a6a070b000c851cc28fe179b056b820042736139d09cc84cbc1a42002501c281edc194e0cdd000b8014c1a4a001509e48022404b61787015982fb42d76140504b085e540df90089862883484194e0017069a8252c06e60d2d04ad85b9c2f62066c8029c3484194e0017069a84e6c2732095d045885e3c133e08b304a58097404e2163c800ac00641a6a001303858602c2f36147f001280e1428e60ad7040081edc19ba001509cb8329c2692001d062883484002e080303ca833dc033e1309063c8505428260d25009884f24263602a7015680acc05421787008281d341296009501b980d9401c600ed00b1834b41a620cc102ad8256c2dce0a690bd88269427be090304838014c006306890b0c400961a420013069a81c2c003214730a3f85e6c15ae0801040181e5419ee001d06288067c26120c790a0a8504c1a7a0383001282fb41056181f0c05850142b1a0d25000d85e542dc613c90bea400961a420d3d01c1834d40e1600190a39851fc2f360ad704008200c0f2a0cf700cf84e6c27320023012d816cc066a02b304f8804c42eba178f035f811cc0c961778800ec004c1a6a070b000c851cc28fe179b056b820040f8a161503df85d041a7a0cdd09cb8005409ee08b904a382684133e095b04b08257412be177d0692804c41a6213c90300825c40bd6063b06a240056194e0d21000a80044003a180a800ac329c1a42047f09cd84e642d8602588009c0064273e130909cc831e4282a14130a08850641a1213950010850b428520097032b8034c002614d300d380054004a09b500188568c2abe164d05f681c44194e000b04cc82644133a01b1010380864042e0333002684c6c2dea16cd0696861441022084501d980db4064616b309ef8026c0ab20cdd09f78297c14d2079f067b8021c01120d308018c00640026002504568069c136a00150a69834240042009700698195c2852142d09ca84e7c26121399063c850542826003101038104c0432021f010b80ccc032a0707038182664133a00af05f68329c0016166d00268013c055213670b7a85b34020a0101069686144102203b301b680c8c2d6613df004d8156419ba0a5f03cf833dc01c600870660834c40a2e01a384188569a032b06570b7c834b4303616f5007ec0edc150500af8a37822b4136a14d30a14850b42612139d0a0a850641332099d0ab48598417520ba3043c856bc2f050025800a8069c00260d0900108025c01a606570a14850ac285a1395000c84e6c26121399063c8505428261411069080de4015e002503768006c04b602790103806c4194e158d038a81c42015f0d21068484e6c273209b904db80974194e02790be440096012e0015069080de4003200130a6983424004200d3032b850a4285a142709ca84e6c261212fb09ce84e6418f214150a0985064006202070209809e405aa16f3012d8097417da00250383851d4116a0ca70b7c82a0c0d3e0d2d01db80fe410f213df0339819d41a52086b015f8531409da0a108018c06c401f9001580d38004c1a120021004b8034c0cae14290a1384e5400321309097d831e4282a1413062881c0c002a09b50aaf8253414ba00af0696800c40826020703e88068c032a06f7066e833dc0da2019989ef82044288606628057c314418f213090a0985054002a155f00d38004c1a1200210a14850b40032181b010585bd200630019045684c2418f214150a09856942b62175e800ac342400420c51037f82fb4034e0013004b8034c0cae1395000c83484015e02070018809e42cda074d000a812fa015f0c5100108509c28560657006981c0c0dfe0bed001c8250c1a4214290a16800642d7210e50b3a859cc2ce216b707dd83f0c1fa60fdb0b5684e7c26120c790a0a8504c283207d100cc802bc2bb616e1000a8329c19ba0195051581dc419ee075d01af826e4139a17b50532823b4149208ca81afc3484273e139b09cc8298c2c1a0a490525835141a62035f01e88096c06d3035501a2402be284e14290628806640fa209430a1581bdc015e09b704e68329c03460195066e833dc1456077101a3c1e1c14c900af86288509c0fa20943037b850ac068e01a300ca8337419ee0a2b03b8801ce0f0e0a62801cc3484273e139b09cc834b4076615a501b4810540836025b0191800440aae0559028d8329a00630d2101058342400420c51037f82fb40e0601a700098025c01a606570a1384e5400320c1705df84ec4275a139b098484bec275e1399063c850542826132f01038104c043e0627010b8089404f205fd0ad2834b41286074d025f8576c0dd60015065381cd404b6004f023f811e42c8e035f0082834c400720a4905308298c15720ac70515828b42e1e0d45066e8059c02c603ab01f385b3c02f2007300578161409c6132d02c084d040062002f0309834a413c604dc83a6c34842736139904dc826dc04b200110653412fe034e0c51069083424012e065700108034c0e06139501038104c2b4a0d2d04a1809e4042e021f010581bfc17da00130a148509c2736139901a38004404b2025b0027811e42c8e035f0698812fc020a003901f8c1ebc03c706d7037b400e605aa04130684800840dfe0bed03818006429a600d3032b850a4285a0cf70071803b419821469028b8227c1a52003900188078c07e203d5031ec35140c0b0ab902fac2774142501e386948006419821469067b834242ce616710b5b83eec1f860fd307ed85ae421ca167509cd84e74265e14110a0b85064075603e7086c8437c21a610c9085e842c4214a1099084580b0c13ca168f050981d3403c60ab903fb4145e28d214d3043c8284413c205f4825fc314412861309097d831e4282a141303e580fe42ab606f681a3c3144194e063d014dc1f2c2d0d020b86848082c0041) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc51069080e0c00260d3503858006428e6147f0bcd82b5c1002080303ca833dc033e1309063c8505428260d2509e485e2c17da181f0c05850142b1a001b0bca85b8c2fa90015800e8314400260d3503858006428e6147f0bcd82b5c10020015027b822e40046009501c2825140f6e0993065385f9c19ba143104ad8258412ba180709cb85e64004a) (ReplayFast.packedGroup 1 0x47147f0bcd82b5c1002080303ca833dc003a0c5100cf84e6c27320d3d01c18008c12ba08b10bc78267c1346064b0239824742bfe057306984008e003a))))
def a8 : List (Nat × Nat) := [(9,0x18009d03e8140086030), (10,0x2740fa060028010c060021), (14,0x27413207d0300140086030), (17,0x1f00f107083201820b005002740fa0600280124086030), (24,0x31815e0a604b022010e00f), (28,0xf907003501900bc04a02000fa061028010c040011), (41,0x10007c83c419a0c805e02c01500a004e81800a004302000d4060019), (57,0xf907a03a01b00b805b82cc12e078), (68,0x7c83c41900bc054028013a09804481800b2043), (74,0xf8064830413a07d0300140086019), (126,0x2c00e004001f40c20500268124082019), (204,0x6683241840b5051025012408c045022010c004), (209,0xd806b834019208804381c40d2029), (241,0x6c035c1700b704c8250110018), (333,0x3e41d00a90530264110028), (419,0x10007c83d01b00b805b82cc12e078), (436,0xa483580ec05e02c015c0a4046), (504,0x7c83601ae0b704c8250110018), (762,0x8003fc1e20ec07402c015e070), (770,0x7f83e41e20ec07402c015e070), (798,0xf907883b01d00b005781f80e0043)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x19000d80d7c019a037d03268004c1a4a173b0ba480edc082e033700d5857da06bf1309063c8505428260bed0a02809b62b46184880d5c2b5c09ee08b9049b8256c135600cd0bd74069e117200cf84b8826aa007300130bcd851fc00320c510380803b400260c5103808005428fe0039006785c6c1a5a06ab0ba54033e034e0ca7001c834f418a2001501af8033c0d5606a90696833740a8e134900d5809b206bf0019000d822b429a60015069e81934002607010a39851fc0f8e174103da833742692026d0b9085d742e9615f701b78106c137a047f023a80fdc141601af0138c2b041a89026d866e84e640d5606ad0b09834b2034f0d3d000d831e4261214130a0a831442abe00130380800540f7e01a70b8d80d8406fe0d2d0b41834c2034f0015000d83144007200190456826ec002607010a39851fc2f3607bf040082b041a8a01a700d782b5c1a7a064d0067825e40d56041b0aef834b2035f0c7909848504c282a155f01ea80f441a520d310498856ba034f00190009831440e0214730a3f85e6c10020ac106a282b5c002a0d3d03268006c18f213090a09850542abe03770067825e40d5606a7020d834b427be15e101ea80f441a520d310414824c40da615590aab85862019f00190009831440e0214730a3f85e6c10020ac106a282b5c00720015069e8193400360c7909848504c282a155f0b9085d2c0de615f704988106c1a62004f81e880fda00730015069e8193400360c7909848504c282a0c510aaf8004c0e02147f0997834942e7613c90bf6816d4066e15f7049f81bcc0df207c70ba081ed40f460cdd067b84e5c2e3e1733037e8165c280e05730c1b84f7a00370015000c8004c28e6179b0a3f83484003614270a16850a40e160705038681c0417da0c510b798003406f21713028a8105404e2026b00678013c26de131b0a69806bc15a601a701aa809b40072065101e1818fc07ea0d4501af834a4113e019b84ed8283a007300130bcd851fc0032147300d782b4c002a001b038281c340e020c51069082fb4001a00cf0a13850b42852070b0b79809ac009e1713098d81454082a027109b78069c06aa026d04038329c29a6136b09ac809dc06f216730b3885adc1f760fc307e983f6c2d7210e50b3a84cbc282e141901f780fb40072134301af80eac1a5210d9044f8437c21a610c9085e842c4214a1099084585a3c033602d78242811e41415019b86538348417da000d0b1e81cd419ba019b0515833dc0ee207e103f181d7c1a8a05cd00e5409b6194e0ad30a6985c4c26ce0bed0b7980b5c04e20d210006851cc2736139d00df81e940e6a0105067b8121408f200e305098282c1982089f04f28277404d904dd81ea8351206ab0ad30a6985bcc082a0d2101bc851cc0f8209b701aa8194407860a0b01fa8227c06be0d2881aac26dc0f820ad30a6985bcc06aa0415069080de428e61309063c80fbc0072035f027d834a414be089f05148286410f20a150433812fe13b214ae80d3c2fb4001a004f006780de40c9a03ef00d382b4c29a6147303e0826dc06be0d29044f81204141602d9850a80aa609be04fc80d7c004c0036070505f6800540e1a0701062885c4c2636136b09b384dbc2de6026b069080034009e00cf02ff809d40b660271020a80de40e1616730b3885adc1f760fc307e983f6c2d7210e50b3a84cbc28320d3d032680fbc07da134301d58436421be10d30864842f4216210a5084c8422c2d1e019d00d3c329c08fe08f480cec34f40c9a00190a6981c0418a20379038282fb42852142d0a13851cc2f36147f063c85054282e02a9016c8201c034e035f06948227c10f2086702408164c033a01af067b833740fbe143d024541206090203e782398282a06bf003501ea833042bde0d44816cc1e840f8607b3067b83374057f014f0156c152402cd02a983ff82b04159a0d4502e6817b4034f054902a585c2200370d21000a80064002614730bcd851fc2736139d09cc8067c2e7614d300d38314406f2001b069e82b4c2d6207c903d281edc0f820cf7066e8329c26920017012d809c405ae163d00828121408f200e305098330413ba09e104f2809b61a8a025d86948014e07aa02c2800dc00541a4201a7062880de4003200130bcd8067c2e7614090a3f84e6c2732005305f681464116a001b0bb38096c2e9603350afb4014e002a064d06908069c18a2037900298004c28fe02530066834b43082020b836181afc2e5601af066e4069e002a0019000985e6c033e173b0a3f84e7c273200af019a825e42e42174b0696857dc2e360323069e85d042d61019f8690851cc28fe139b09ce84e64282a1411015980b64015e0c5101bc85bcc04b6025d05f68005c00361405065381a6c0d4609bf0454822bc1a520d3d0244811cc057e02c101ea8351413be0ac10509853ec28ba069100cac4fdc0e6500af8a3f802bc1a7a00ed83e285ac2015f0d210a39851fc2736130909cc831e4282a141301bb809740902047f0c128329c2bb607bf0400820240b220ac1023e4014e1a420015000c8004c28e6179b0a3f82b5c1002080303ca833dc00a6026d019a80acc2e76175d0415825e418a2019f01bc80034019a00990bd281b0c1a5900538690851fc273613990029834f4070a07c506538314406f20017012d4014e1a42139b09cc80ddc04ba181f023f85bcc003b0ca703df83142002b00190009851cc2f36147f069a81c2c15ae0801040181e5419ee001d06288067c002a04f7045c802541326038503db8256c12ba0ca7066e834b40262134909cb8018c0aae002381568058a002b0015000e8314400260d3503858006428e6147f0bcd82b5c1002139b09ce84e641a42002301c281edc194e0cdd000b8014c019e0d250a0284f24015e0089012d85e1c056617950b7185aea015f00150690800640026147f0bcd851cc1a6a070b056b8007418a2002301c2820040f6e0cdd00298329c002e00cf0a02834943016166b009884c6c012f00490012c0a8400b1002386908004c1a6a070b000c851cc0045) (ReplayFast.packedGroup 3 0x4df84a285f9c0032035f001c8004c28fe179b0b5881f04194e000b000a8033428e61309063c8505428260d250b9d85eec263602a10a028568c07eb166b01f0c012400b103c3801c8006c002a0013000c834f40c9a037d01e1850b42852070b038281c342e9208ab05f6804ac2de903c3869e80064002614730bcd851fc07860ad701f082002078703c30a048005400720019000d80d7c019a037d0326804ac2e8e08aa81f0c34f4007201c3000c8006c078608ad0a698005406fa064d0009851cc2f36147f056b825741006078303ca833dc0de2092904d58069c07c2096f06a2811f41a52056d0a938165c0c7205b7030985fec13ca0a0e81e1c00540072))
def a9 : List (Nat × Nat) := [(10,0x13a07d0300140086030), (13,0x19009d03e8140086030), (14,0xc105c810c050018), (17,0xa682d00e803c01c00d4048014), (18,0xa681400600200088038018008), (28,0x13a07d028010c060018), (39,0x16007002000fe06102e01600ae050), (41,0x14e06701fc0dc061028013c094046), (75,0x14d048823c0a00300100044018008), (87,0x5201e20c8060828013a0990308140086040), (103,0x8003fc1c20dc06c035c1a00a0), (118,0x3e41e20c105e0280132040), (202,0x7402c01520a4047822010e028), (205,0x8003fc1e20ec068033c160070), (206,0xbe05e02680f806683041520a104e81f40d806102f813009204301e00ec04800f), (207,0x29a0f1064030414009d0308140086040), (211,0x10007f83c41c20dc06c035c1920a0), (213,0x5801e20e106a83241820a004e82000c205c02c0140086019), (215,0x3a01a00cd064827413207f030817c090043), (261,0xd5064027413009503c81840b00500218080032011), (302,0x14e06701fc0dc061028012808c043), (310,0x1e20c906102881400920488230114010), (312,0x10107883040fc043), (340,0x17007883bc10007103601a00a0030), (342,0x13405a01f40f203c01c00d4064024), (351,0x2680b403e81e407803b01c00dc06a024), (363,0x8003c41d80d005801a4092029), (364,0x17008003c41d80e806802c010007103601a00a0030), (426,0x1f20f1070037019a0c806082f015209404601f40f00610280130086040010006402200f), (431,0x1e20c90500274086010), (481,0x1f009d03e8140086030), (496,0x110048823c0a00300100044018008), (499,0x10007883b01d00d005801e40d2049), (506,0x2200f107082c014009104602200a00300100044018008), (576,0x8003c41d80d005801e40d2049), (607,0x7903c41de0ea072033c1840a2), (622,0xfe030817c09e043), (623,0x1f20e1066032414009d03e8140086030)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd31004a81a3c006e0cc0804ac20a412de14150a0c85c74112e09d30436401f6002a0d350385834240e1e0d3d03278006c272a07030628806dc040e0217069281c1c17da131b063c84c2400320013001c83484117e02df069484f24273a1399015880a54077a0d2d049b80164194e000b002b85ae421ca141901d78436421be10d30864842f4216210a5084c8422c044205b1010c850ac285a14270b39859c42d6e0fbb07e183f4c1fb61675060b82efc25f612fd0a0a8504c265e009b004c84cfc2d1e009502a48152c301a0cdd00388205400fa13df034580104269e137109a6806760eda012b83b7802be0ece07d2804ac34241a7a064f069a8182c0b2e09a904b7825d42ee60d30802cc50542826164d04dd8216410ae082d002ac205427bd0039817680bac2dad0015869284f240026001909ce84e6400420d090a3f851cc2ec6001501af822fc05e6131b016f834d41a520ad70bab8200410060d2d03ca80ef4052a0337001c834f4136a0a0d0c268278408f90039800c800841a1214730a3f8004c1a6a0ad70bab834b4117e139f09cc827c40a8e0c5101918251c06b609a1000ec25bc1a61001586928004c00420d090bb18006428e6147f09e484c2418f214150a098348405da02eb017780b6c17da0d350694850142c220ad70bca855042dc617db0ac685d5c10020803033e83144194e0d2d03ca8330408fa17a100df80dcc26ee09db0bea8121414190013800c84c2418f214150a098004c26e6001d0a048534c0072142b000a822b400a20d09038282fb42712138109bd8329c1982164d04dd816440ffe0a0a8028c4dcc26120c790a0a8504c270e138509bc84dfc17da0cc106538568c3022069f03a1819c42c6e1460800ac004c0072001b0a15850b4284e0019000e8534c2812001509b984d8c26c20d210028834240e0a070d038082fb418a2138909c084dec2de6037900068329c19820415013580acc00aa16fb002c82b4c0f8209b701aa857bc1416064d06a28227c07de008981ea834a200b3001309b1800e400a20d09000a81c1417da0701062885bcc056616fb038684d8404d60d210006801540bfe027502d98105427020ca701bc8006c003a135f09ae859cc2ce216b707dd83f0c1fa60fdb0b5c843942cea132f0a0c834f40c9a03ef01f684d0c033a03ab0c0a85a3a00a30d210009800e40036142b0a1380064003a14d30a048005426e61309097d831e4282a141309c384e1426f2137f032b8034c17da0cc1065381bfc116a158d062881a7c0ce213df01fc850fc1a5a17110a3085ed41a7a074304dc8284200730019000e8534c28120015000984dcc2736130909ce831e4282a141300108342428fe0039002c834f400a2064d01af822b42712138109bd8329c198218110b26826ec2cc609e504ee816441a520d4503df80f5418a202c301be80334083203ee802cc342429a61373056985ac40f820803065384e0c2702137705f683304116a154b034e401461a4200210684851fc003a1409000a8006426120c790a0a8504c1a7a064d00288314400b20bed028c822d42b1a1767065385d2c037a047f01b74016600a20c51000a8348406ee064d000c8004c003a0021001c8342428fe02530066834b40416174a8028c00841a12147f000e80054003200af019a80d6200730d090a3f8534c28121373056b820ac11620801040184e242702137b0a7a8283c194e0cc1039781d0428c1001d800a8004c00321309063c850542826173b01598007400360039068481c140e1a070105f6831442702137b0b798329c1982164d04dd816440f820d3d032680df42e91003980098007400361429000a85cec082e0d2501db84dcc00321309063c850542826138509bf8195c01a60bed065385d240dfe158d062880df415061549069e834841a5a09b5045e861640d3d001d800a85cec066e0417069280edc002600190984831e4282a1413001083424033e035f09c084dec194e0cc10b26826ec0b2208af03df834f418a2064d0afb80df4019a01ab0ba44005600261373000c834d400361831000a834241056147f056b84e242f1d001b838581c1c1a12138505f640056002a139d09cc8004c26c60d2509b080a64066e0d35000c860c406be0d0909c0851fc194e0385004a822ea002b139d09cc8004c26c60d2509b080a6405660d3509b98006427360d2100198342428fe070b056b82004002a0d3d01c281f14194e0c51000b84e0404b600890c05400561a6a001900198342415ae001309b9851fc0e160801069084e7427321363069284d84053203370bc68256c2f1208c305f684e042f16001c8009c006400261473000a8006c007203c30569826d400b2142d0a1481c2c0e0a070d05f6801442e9e13c50328804ac06f2036d0696825042dea000f0b9b404ae002a00190009851cc0786001b0569801442e9e06510a69826d4115a0a15002c81c1417da070d0385850a4285a1427001c851fc2612139d063c850542832012b0b7a821d410f20d2d0b888203c298a032504358337413b207b70ac4852bc0ee214e305334014600260059038282fb40e1a0019000d80f0c136a0ad3001c8005428e6179b0a3f84c2418f214150a09834942e7613c901db84c6c2de202a100288003c00160ca703e085974100e164b03988330408fa145d001a834a4114a036384ed8285200b30019000d80f0c136a00130569800e4002a1473098484e74282a1419002c8502429a608ad050a8137c2e36037901b180e041a5a0d3104b1820342f6607db0bc14137e002a00190009851cc0786001b0569801642e9e06510a048137c28fe179b0b5881edc19ba003901af80334025603250ba3834b2064b006302ab80c9200b30019000d80d7c007203c30009851fc2f3616b103e08329c001600150066851cc26120c790a0a8504c1a4a173b09e480edc263616f1015080164280a08bd0ad180126009206a4826fc0064003603c304da8004c15a600150a39822e4128a04df0a048534c2e9e095d0b3082ea42f9d04df81e18137c0035) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1b109f884fbc0bd205e702e780ef416fe0a6905c082cb416620b1b058782e2c16f20b8705ab834b414560b2b0575400de1a4a0013000a834d40e0e0bed016f834a42636070b068484e540e060c5103878006c003200390690822fc2792130909ce84e6418f20d3d0327806dc040e0217015880a54077a0d2d049b80164194e000b002b801f406ce) (ReplayFast.packedGroup 1 0x59858185ea403e2164d000784f940c4e02b105998184c163e0ca7057e84f7c0c2a029502bd815ac0af2))))
def a10 : List (Nat × Nat) := [(9,0x4e81f40a0043), (10,0xcc05002740fa043), (13,0xe10508274086031), (14,0xe106f833c0ac043), (27,0x1f00cc04e81f40c0043), (28,0x14209d0288134092043), (36,0x6802c0140091046022002200f), (40,0x1e20ec068032417809d046010c082031), (42,0x6a832418a0c20510248114086), (44,0x8003fc1f00f707a03c01de0ee07603ac1d20e807383981ca0e407183881c00d706803301940c804001fc0f907403601980c906283081800a204e824811c08a04482000fe07d03701b00bc057026812808804302080f006002f010006402200c), (68,0xce03f81840be043), (87,0x7c03001720b505982a0130038), (149,0x7c03d01800bc05c82d41500a404c0250070034), (206,0x3e01e80c005e02d41500a404c0250070034), (433,0x8003fc1e20ec074034019e0b0)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x705038681c0401020bed062880be428a6037d0696857dc07660547020d816e40c0603f300238282c137609bd0653806f406dd0021800d850ac285a14270007800cc00320013000a822dc29a614090984831e4282a141306848034c00a20021002d85bd428a613c9014880bc405ba0bed0694851d42b4606ff034f831440ce6005909ef4016e003200150a6985024002608b7000d850ac0066005100078034c1a7a064d0c28826ec137a0ca700d980dba00430019000a8534c28120013045b8006c2856003300288003c01a60d3d032681c1c0e060bed06288514c036e185104de80dba0037000f00198005400260019001080d7c1a1202ff0a398006c003b0ad30ba74006e003200150a698004c116e00210007800cc06be02ff0173834a400360d090a29834b42e3603b30a39851fc05f2005b0997834f40c9a05470afb8106c0b72060301f98007418a2004704008282c038618088023c34f40c9a0c1705df84eb427560ac10566835142bce03cd01ed8183c0b9a059702cd84cb4037a09bd02488121a003b000f0009800cc0032035f0a29834f42bee05b906968151c0c9a0021068485c6c28e6147f017f80054116e14d3000e82004141607c70c0440076001e001300198006406be1453069680ecc00b60d3d0326800841a12171b000a8534c116e02ff0173834a4003615f7020d80fcc0c0605b902a380be415820acd06a28579c035e060f04de8166a00370d090a39851fc15ae080104018283c2a5a079504ed811f2001f0033000c8004c002a08b70a6985024273e139b069a82574033e070703818006c0e16070f05f6831441a121395000e82b44136a094504d48011c1a520a4504bb825bc1a8a0d31032085ea4043e0627019980d4c042e16f5043c834b42f0a035d0b3482854068a04f1017e851bc0ad6057902bd856bc194e0cf705308003c2c7a01a8810bc3514136a00470694822dc29a6140909cf84c2427320c79014880bd42e9e158f0a348274c13b209e30bc2833042f66087d00f8834b4101e061301ae852bc0ad6057b01918287414d10047845b8534c281202e9016f85f342b1d001d869a8067c0e160d0909ca81c0c18a2070705f681c3c0036001504ae800cc00320013045b8534c28121309063c8505428260d3d0327806dc0f060207010c816c40446021702fe806ac008e024f0a378329c0016001d0b7a85b3410f20d2d040880dd42d2213df02c9820b4137a04f1023d8216427de0823055f8263c04ae0d44800ec34f418a20d35045b84f24052202f502f582b2c04b6094901b3800741351025b8565834f418a2059702c98026c176209bd05cc8563c13b60d4502b5834c41252096f0ac34093e00320013000a800cc1a6a019f03838006c0e1e0703062881c2c1a120d3d0327825740f06139500db8081c0b620223010b8011c035608b70a698502426120c790a0a8504c049e16f50b66821e41a5a081101ba85a4427be05930416826f409e20a11023d8276c2f0a15af06a284fbc04af056f02b5824441a61024f869a8067c0e0e0bed038183144049e0ca70005800640026001500198006c0e1e070b0684834f40c9e095d03c184e54036e020702d88088c042e004702fe8087c285608b70a698502418f213c9014880bd40bd60acb0505854b4175617590129c4d340201024f800c8004c002a0033069a8067c0e0e001b038781c0c18a2070b0684834f40c9e095d03c184e54036e020702d88088c042e004700d5822dc26120c790a0a8504c2c9a09bb0af4856bc09e2005784ca853d2008f0d3d00db82fb412ba08b70a69850242612139d0a0a850641a5202e9002380b7c2dea08790696821ac06ea14c502c986044137a0ca705088563c00161469055f8015c19820d4509ac8093609aa020b80f8804ea0357024f01268164a033f0d3500198005400260019001080d7c1a12147f0a3982b5c2ec217630bc7400ce00320013000a822dc28121309063c8505428260d21001980be405c20bed06948067c0e0a0d0900d584de426fe0cc10653806fe2b1a165880d5c00cc00260d21017c82fb4033e070506848195c272a02e1069480054003214d30a04822dc05d6142d043c8219c0dfe0c51043a81c2428561475013080bdc2736130909cc831e4282a14130a088505c03560d3d00df8329c0362001701038087c04f2025704dc861342cca0a1106a2833042cee09d90443807c428c2069f03fa84d3427c614b7008284f7c080214af0071803a427de0cf703cf81d740f2501bf8a3a850542826158d04db81a7c110e0a1080d5c00cc00260d21017c82fb4033e070506848195c272a06ff062880064002a14d3045b8502405d6142d043a81c2428ea02e1069484c2418f214150a09806dc040e03330afb8207c27be0673034f80bec2b1a16c080cfc006400260d21001980be417da14750170834a405d60015045b8534c28121309063c85054282614170010814640d3a0d0909f6819f428fe13df09f184f9428c2087b001bc532c2ced003386908005400260019069a800cc1a12147f0a3981c2c15ae082b017e85e3a002b0013000c84c2418f214150a0983494279200150a13850a400720d21045f800dc05e203b7017980b7417da0d29038281c240e0e06ff0a3a8568c2cb20d09062881a7c19821395032b819cc26f213df002c826d410ca18590c268081c1a5a0d45020980db407e603d1004ac34c400fb092f0ac9401661a12065709ca84bec1a7a01b701be8081c082605b10199817f407e615f7040a8198c28ba1443066e815240b2e05ef02c98183c137a0d4504ed82842006f0019000983494002a00390690822fc16a20b430a1682d94284e0b0b09e482d24273e0b5309cd82cfc273a0b4509cc82cec26120c790a0a8504c16d60d35000d81c2c0e1e0707038182ce41a120b15058382fb416260c5109ca80bd4263602df05bb82d2c1a5200370568826d4128a0b9304d482dc4309a166905b0825dc12de0b8f06a282784111209e3044682d9c16ba0d31032082c8c19820859043082dcc00b1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2ff017980b9c05f21453043a834a42ca20d2d0c2882044309a0c5101d980db427be0d45041685ea408260219019980c840646006302ac833740f760ca70005806c401360047038880fcc0d3203d1042c824bc1a61004784cc8267405720a69052f8021c0f2e0cf68010c006c001e0033000c8004c002a08b70a6984cbc1a7a064d0010851cc0e16) (ReplayFast.packedGroup 0 0xb8010826d4285a142709cf84c2427320c790a0a8504c2822))))
def a11 : List (Nat × Nat) := [(5,0x7883b01a00cd06483001780a104e823010007d030814408604101e00c0040011), (7,0x4e81f40c0043), (10,0x6602740fa043), (13,0x5002740fa043), (14,0x3e41e20cd0648304160070), (16,0x7c02740fa043), (25,0x6402740fa043), (27,0x1960ba05702ac14408a), (43,0x7883a01c20d906682c0142070), (62,0x7c83a01ae0d00678324110048), (74,0xf9074034019e0c90440158090043), (213,0x17807c032410007903a0144092038), (223,0x34019e0c205782a41440920488230114010), (261,0x12e05701fc0dc04101800bc05400e), (294,0x12e05701fc09e04101800bc05400e), (297,0x9402a014a06801c00c0052008)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe8707354201e1d020e6a83ffc3a0c1cd107fd873e839a20ff70e83073341f961cfa0e6683f1c39fc1cc907d787308392a0fa70e5d072441f461cba0e4683e7c39641c8907cd872f8390a0f970e59072141f261cb60e4083e3c39541c8107c5872d838fa0f830e55071f41ede1cae0e3c83d9c39441c7907b1872b838ea0f5f0e51071d41eb61ca60e3883d3c393c1c7107a18727838da0f3f0e31070c41e6e1c5a0e1683cbc38cc1c2907838716838520ee30e2f070941db61c520e1283a6c38bc1c2107418714838420e7b0e2b070741cd61c4a0e0e8397c38ac1c19072d8712838320e3f0e27070541c6e1c420e0a838ac388c1c110711870e838220e1f0e0506f841c361c020df08385c38141bdd07098700837ba0e0f0e0306f641c161bfa0dec8381c380c1bd5070186fe837aa0dff0dff06f441bf61bf20de8837bc37fc1bcd06f186fc8379a0ddb0df506f241bae1bf60de28300c37d41bc500cd8300803320bfb05fd006641b760c020dc68361c17f41b8d05ff82ff8370a0bdb05ed06e141b060bfe0dc0835fc17b41b8105eb82f5836fa0bdf05ef06de41ab60bd60dbc82f3c36dc0bcd06ab86d88179a0b670db702d941aa61b6205b282bdc15ec223906a78a8b8445a0d4b11030b4541a862a22168a834fc43dc21dd069d8819840a20d331033081341a3e206210248344c40c42045067d8817840820cdb102f080f419a6205a101c832bc40b4203506558815840620ca7100707f941946200e16988327c3f3c1f8100a787e383ef4014d059b87dc8029e0b3600a682e6c3eb4014d058182c0817320c9b058107d04192e1eba0f528323c3d741ea1064187ad83d3a0c7f0f5b07a6418ee1eb20f4a8307c3d641e91060b87ab83d1a0c070f5507a2418061bbe0dd682ffc37741ba905fd86ee8374a0bdf0ddb06e8417b61bb60dce82f5c37641b9505e986ec83732019b0dc506dc803320b8f0db50066c171c019905e786d4803320b9f1519088d417361f460f9e82e5c54341f3d05c786d68369a0b670dab06d34166e1f620faa82c2c3ebc1f5505818a8783e920af7151b088f403361b4a0da28053c3ea41f4d004d848b8244411a208cc8006c0034019a004d0053858720af306470ae04147e0a3e055b81ea80fda0a9713850b3641526272214f282a3c229c0a37067d0abc4145e19960d83007181f8419f90515849c813f6145a0a5e80b0c28bc0d82016103dd400d61ad600350665413ee290a1489043b413ce125a03cc804dc5014282a14130a3685b42005f01ef0017804ea000b00050041c020c013500998a6b8207410e9000780038018600c200988278c2484079904ef865584d3426aa0733006881c7c09db013d06624138e28fe1481066d4137e197a1603065041326195a160306714131e290a14890b1141306290203590bae83572090f132f0a4081aa40df9048589f084fa40d36047f8a2b821d208fb1467033e81a7208f714050a0a8504c265e147f0a3885d940df90477839e81cfc1555007182a48151c00e10475836e810561076161881b2c00340d410137809b801060d1e004080c3c1854030e0618804ec0d94010f0087004e40f6e1a7e0c990a0a8504c26e6138909c184df417fe0cb90669850142b1a157080c9c064c018a03c789aa80192034b080100d28032a078313a109d180b0a075f03c100e0c0f1c265900f381d78172c0bdd00c5809d803cc0279009f8562825c40381007f803f80314013d03cd84b780f0e113a09a681dec17342bc903ad81d680ede0b9615e681d9c194c0caa080080d6c1f0c035a0cb880e0c256c124209a48008c4e04002101a180d0807040f4e0ca281d5c311c0d560cb081c0c5284293a09ca81bec33441b360d71044e825bc112e0891043380de609b214b9050040dde1afa01af06b180cde00320337015c40dd6282a14130a2d8501c06e3165b09ef40db603ee0367826a804ea0197080104058032c03fa021189c28084206bf064f01aec2b6c1001035989978256c3039035585f481f7c17c90335866c81f7c1979006580328058a064b14150a0985014280e0be1017fc2fbc27bd02fd82a48152c0ed902fb823a811dc2cb502f9844e80bde12ea09a28130c0984063102f584fa8131c1a950285857882bbc168e0b4505a680a14169502f3835580bc6127606f28177c31140d560c888176c34bc18a6095b049d806a205d704c50264813041ae60d9f0174c22740369006781b98019c05c102e780d280dcc00c602e1800680b7e302e00cb0bdf409560e660731039681f5a01df071b007783312001300090117c08bc04a901ed865b807a403da0cd100688518c05b7144b03aa40b160f5217f2815cc0ef40567022b018c40046002215388150c2f2c2dd60bb88148c4c0407f10017865c8005c2a71027f81d7809e604f616ba813ac13cc04d705c702c940986065e0337012dc058c04b3136701494095e077a157c8127c15dc0ae6056d06c38366c048309710488408b6048214c1041e408662aa20cec810bc2d1c04fe0b4480e1c0ef42ace01b080dec4cbc29060965037e406ee037606ab03548339a03770c5b035f8312a036f1405033485e7a036714590a2d858ea036303bd0b3e406be279213c506b1406a6290a148b04774067e0de606f9037081f620333132509918059201a700050042c02140135008189e2858ca00b70cb903e68596a00b314550a2d81cc200a314b30023c08b41049003382a38008606e20592800dc560404b1001981de8004a002b14130a0a8608a0027022b0b3d4003e037616570b2a4002e00320013000a800cc001e00210005851cc0102001c8005c00840036142b0a168509c001e0033000c8004c002a08b70a6985024273e1309097d84e6418f214150a0983424272a065700698014400160bed0a3a8568c0e0e06ff034f8314410ca0207020980ccc008e0d2d01d980db4064203f3003180b1419ba0d29033980662008f16f501758606a00170019000a8534c28120013045b8006c28560033068480144001e00d3032b84e540015) (ReplayFast.packedGroup 6 0xcd8066836ba0bfb05fd06d74179e0bce0dae82d9c16cc1b5d09ab86d9836ba0b03058104d542abe155e100286fcc37e420050a6385318400a14bb0a5d0801419460ca210028533c299c20050dfb8afe8400a14970a4b08014194e0ca610028557c2abc1fe10df98b4683fc214c70a6307f84297614ba0ff08555c2aac1fe10a69853483fc214c30a6107f8419460ca20ff08523c291c1fc50a2f851783f8a14830a4107f1428ae14560fe28512c28941fc50df58b4d83f8a148f0a4707eb428be145e0fd68521c290c1fad0a2d851683f5a014f00a707e542856142a0fca8509c284c1f950a0d850683f2a0c9f064f07e542856142a0fbe8509c284c1f7d00a7805383eca14330a1907d9417360b9a0fb282c2c16141f650df187db83eca1ba70dd308884375e1bae111086e8c374422210dd386e98441a1baf0dd70883437be2a2611068350c1a8421f50dcd86e6843ea1b8f0dc7087d41a7e0d3e10fa86e1c370c21f506a58352843c20d4306a10878437361b9a10f086e3c371c21e10dcb86e5843c21b8b0dc5087841a7e0d3e10e88352c1a9421d106a18350843a21b9f0dcf0874437061b8210e885d8c2ec421050ba985d48420a173f0b9f084142eb6175a108285d1c2e8c21050b9b85cd8420a17630bb1083842ea61752107085cfc2e7c20e10c17860b841c2175f0baf083842e96174a107085cec2e7420e10ded8b4a841c215fb0afd082e42c4e1626105c8577c2bbc20b90ad385698417215970acb082e42e061702105c857ec2bf420910b8b85c584122162b0b15082442bc615e21048856bc2b5c209106898344840d20cdb066d081a4195e0cae1034832ac19542069069d834e8405a0d1f068f080b419f60cfa10168334c19a4202d0cdd866e8424a194f0ca70849434c61a6210928684c342421250cd9866c8424a19470ca30849437ae2d3a109286f4c435c21a10db586da843421a8b0d45085c4379e217e10b886d3c369c21710cdd866e84282194f0ca70850434c61a6210a086f2c439c21c10de38b4f843821b7b0dbd086c4377e2a8a10d886eec5a5c21b10db786db843121b5b0dad08624376e2d4610c486d4c36a421590da386d1842b21bb316a70856415ee0af6111882e7c173c22310dd78a8a8443a1bab111308864374e222a110a86e8c44542211069f888281a7a1b9f10ff034f43736220a10f886e5c43fc21f10dc78880843d21b8b10fd087a4370e220210f286e0c43b421c50dbf88758438a1b7b10df0869436e621b610d286dbc4354219d0db58b50843321b6310d50866436b6219610ba86d5c431c21750da98860842da1b4f16a5085a43696218210b486d1c42f421650d458861842c21a6316a9084f434262152109e867bc42a421390cdd88558426a19b310a5084d43306214a10988653c429c212d0ca388518425a194310a3084a4305e211e108085dfc423c20fd0bb18848841f2175f108b083e42eb62122107a85d5c422c20f50ba98846841e2174b1087083c42e8e211a107685d0c421c20ed0b9f8844841d2173b1085083a42e6e2112107285ccc421420e50b8b88368416a170316ab082c42dae20da1058858ac41a420ad0b13883784152160f1069082a42bf620d610528578c419420a50aef88358414215b71065082842b5e20c2104e8569c419c20990ad188308413215971063082542b2620be104a834ec41140d390699882281a620d1f1041034741a26208e06888562c41040d11067d881e819f20cdb1043033642afe207a066c8334c40e40cd10657881f8195a157b1039032b4195620760654855cc40dc0ca90aaf880a84002155710110800429a6201a0ffe8533c404c1ff90a65880683ff214c7100f07fd4298620120ffa852fc40241ff10a5d880583fda1497100b07fa42926200a0ff48523c3fbc1fc10a4387f583f8214830fef07ef428fe1fd60fde8517c3fb41fb90a2d87f383f7214570fed07ed428a61fce0fda8512c3fa41fb10a1d87f283f62014f0fd50053428661fa200a6850ac3f541f910a1387e983f12141b0fd307e1428061f9a0fc282e6c3eec0b9909f187da817320b0b0fbb02c2427661f6a058484e6c542c1f2909cb87cd83e521387150b07c9427061f360f9284dcc3e741f2109b787ce83e3a13570f9907c7426a61f120f7e84d3c541c1efd09a587c483df21347150707be426861f160f7a84cfc3e141ef5099d87c583de213330f8507bc426561f0e0f7684c8c3e1c1ee9098f87c183dca0c9715030325426161eda064a8323c3db40c8d064187b78190212f30f690320418fe1ede063e84bbc3da40c7d063b87b5818ea12eb0f65031d4183e1ed6060e84b8c3d940c1d060b87b38182a12db0f6303054180e1ec2060284b4c3cfc1e590965879d83caa12c70f410794425861e760f2884afc3cf41e4d095d879b83c9a12b70f3d07924254e1e6e0f2484a6c3ce41e45094b879983c8a12930f3907904251e1e620f1e84a2c3cd41e390943878c83c0a12830f150780424f61e2a0efe849dc3c5c1df90937878883bf2125f0f17077d424b61e220efa8495c3c4c1df10929878683be212430f13077b424761e1a0ef68483c3c3c1de90903878483bd211f30f090779423d61e160ef08479c3c1c1de108ef877583b5a11db0eeb076a423a61dce0ed28473c3bb41da108d1877383b42119b0ee907674232e1dc60ece8461c3b8c1d9908bf877283b2a11770edf0765422e61dca0ec8845bc3b7c1d9108b5877083b1a11670edb0763422c61dba0ec48457c3afc1d5108ad875f83a9a11570ebb0752422a61d820ea28452c3aec1d45089f875e83a82113b0eb707504226e1d7a0e9e844bc3adc1d3d0889875c83a7210fb0eb3074e421ee1d720e9a843cc3acc1d350877875783a6210d70eb5074b4219e1d5e0e968431c3ac41d290861875683a5210a30e8d073c421161d220e76841ec3a341ced083b8747839d2105f0e89073a420ae1d120e728412c3a2c1ce108238742839c2103f0e8b0737420761d0a0e6e8408c3a1c1cd9080f8740839b2101b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x16b00004084e0426000080a1c050c0001059d82ce800020313018900004186e0c3600008083c041c000100a380518000207f703fb0000413fe09fe0000849dc24ec1e09092b849583c12120f09070782424be125e0f048490c24841e0908f5847a83c121277093b0777424ae12560eee8483c241c1ddd094384a183bba128309410777424de126e0eee8494c24a41ddd0903848183bba119b08cd076c422fe117e0ed88473c239c1db108b9845c83b62116b08b5076c422c611620ed88466c23341d8508bf845f83b0a11df08ef0761423a611d20ec28465c232c1d8508bb845d83b0a113f089f07554222611120eaa8454c22a41d55089b844d83aaa10f7087b0755421ae10d60eaa8431c218c1d55089f844f83a4a111308890749422be115e0e928455c22ac1d25089d844e83a4a10fb087d0749421de10ee0e92841dc20ec1cf508258412839ea10230811073d41ffe0ffe0e7a8422c21141cf5081f840f839ea101b080d073d41fee0ff60e7a83f1c1f8c1cf5083b841d8398a104b082507314204610220e6283ffc1ffc1cc5085184288398a105f082f07314208e10460e628407c203c1cc507fd83fe8398a0f9307c9072641ede0f6e0e4c83d6c1eb41c9907cd83e6839320f8b07c5072641ec60f620e4c83e4c1f241c6907b783db838d20f5b07ad071a41f5e0fae0e3483e9c1f4c1c6907cf83e7838d20f8f07c7071a41ece0f660e3483d3c1e9c1c69095f84af83cba129b094d07974258e12c60f2e84adc256c1e5d094984a483cba128b094507974257e12be0f1a84a6c25341e35096984b483c6a12cb0965078d4257612ba0f1a84a5c252c1e35094784a383c6a1bc31501078d41dc60ee20e1a839ec1cf41c35079783cb8386a0e9b074d070d41cbe0e5e0e1a838fc1c7c1c350715838a8386a1b930e1f070d41dc60ee20e06839ec1cf41c0d079f83cf8381a0f37079b070341db60eda0e06839ac1cd41c0d0641832083d7a0c77063b07af4192e0c960f5e831fc18fc1ebd060f830783d7a0c17060b07af419060c820f42831dc18ec1e85064b832583d0a130b098507a1425e612f20f4284bac25d41e85070f8387837ca0e0f070706f941bfe0dfe0df28385c1c2c1be507038381837ca0def06f706f941bae0dd60df286ddc37dc1be5070f8387837820e0f070706f041bfe0dfe0de08386c1c341bc107058382837820dfb06fd06f041bb60dda0de084d0c26841f01099584ca83e02131f098f07c04269e134e0f8084cec26741f01099184c883e02134709a307c04268613420f7084cac26541ee1098f84c783dc2135309a907b84269e134e0f7084cfc267c1ee10db38a8283dc2019b00cd06e441b760dba0dc882ffc17fc1b9106c18360837220bdf05ef06e4417a60bd20dc8836ec1b741b7505ff82ff836ea0d8706c306dd417b60bda0dba82f5c17ac1b7509b984dc83e5a139b09cd07cb426de136e0f9684e1c270c1f2d09b984dc83e32139b09cd07c64272e13960f8c86d7c54241f19) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x81a4c0d24000101cd80e680002023f011f0000402d6016a0000814ec0a740001005d802e80002058f02c700004099e04ce0000805ec02f40001032781938000202d7) (ReplayFast.packedGroup 0 0x88b0445000040e56072a))))))
def a12 : List (Nat × Nat) := [(2,0x11804c01600700370100064022007), (3,0x11804c01600700350100064022005), (4,0x14806401a00b00550280124022005), (5,0x2740fa043), (6,0x260120061028012407003000c805802200c), (7,0x3a01a80b003c8150082039), (8,0x9402a00d004901c00d4052011), (9,0xa603300d805c02a8134092011), (10,0xe806102dc1600a90510274132028), (11,0x2500f805401e00d004901c00d4060019), (12,0xa603300fa06c02a8134092011), (13,0x29011006402400d0050027812c0920440180044018008), (16,0x17807c02000f20740340154092038), (23,0x12e05701b808203001780a803e011), (25,0x17807c02000fa0790340154092038), (26,0x1a80ce057015002200f), (32,0x10e06782bc09c02e00f003c014006), (35,0x7203301900c5061021009a049), (38,0x3781b40d806b835018c0c204b02480ac052), (40,0x7483301900c5061021009a049), (44,0x1d00b80548234110028), (45,0xf807402c014809904381e0072028), (46,0x88821008802400a0030010005), (48,0x11804c01600700350100064010005), (50,0x13405a02540e803c01c00d4048019), (51,0x300130095040015409204101e00e0032011), (56,0x11404a01f40f207500e0054024004), (63,0x11804c00e006e01f00c8050022008), (64,0x17007801f40f20710280124082030), (65,0x11804c01600700370100064010007), (66,0x11804c01600ae0380100064010007), (67,0x11804c01600ae03801b8064028008), (76,0x3941b80d5068033411804c), (77,0x6803081520a20500274122010), (78,0x11804c015c09203801b8064028008), (79,0x7f83841ae0d5060828013a060), (81,0x8c821008802400a0030010005), (83,0x580049022810c084009002800c004), (90,0x8e821008802400a0030010005), (94,0x8f821008802400a0030010005), (98,0x9702b80dc03701800bc05400e), (101,0xa004001820bc05c02c014008001e00e0032011), (102,0x31404b023811808800b0038018008), (105,0x11804c01600ae0380100064022007), (119,0x1900a9053812006e027), (121,0x17c04001fc0fa074036016c09a03c), (131,0x94821008802400a0030010005), (143,0x96821008802400a0030010005), (155,0x10e06782bc0de04e00f003c014006), (161,0x97821008802400a0030010005), (176,0x3e41780b505482740ea015), (181,0x9a821008802400a0030010005), (195,0xbf03f810007f03d01b80bc037), (196,0x9b821008802400a0030010005), (201,0x26812e05a02b812a07403700f006e03501800bc03200e), (204,0x4d016807401e00e006a013), (207,0x3e01b00c005a02a014009904a0220070018), (208,0xc105c82a00f2039), (210,0xa004001820bc05c02c014008001e00d4032011), (212,0x1b80d806a830c128054), (214,0x1f00c105c81e0072035), (215,0x7803300fa06d), (216,0xbe03f00fa079036015409a041), (217,0x1c20dc0528274132094), (219,0x3401520a004e8264122010), (221,0x9d04a8150068018), (222,0x1fa0d5050027412808c), (224,0x5740b403a00f007002400a), (225,0x3f019807d03c81b00aa050026811008200c), (230,0x9d821008802400a0030010005), (246,0x3c01d00a6047022010e07002080fc06e028), (264,0xa0020008203e01e00e0040011), (265,0xa0821008802400a0030010005), (267,0x72c09e04d), (268,0x2680f005a01d00e005501e00e0048019), (278,0x67032018e0c2053821809e049), (279,0x14806401a00b00550280124010005), (288,0x7f83d81c20d806b831812c056), (295,0xf0070836018c09603c81dc0e0037), (298,0x3e01d00c005a02c01520a404c0220070028), (299,0x14c06601f40d8055028013409200c), (300,0xa603300d805c0280134088025), (301,0x29813406602d00e806c02e014009a04401e00e006a014), (304,0x3501980b403a01b00b805802a814009a04401e00e006a014), (307,0xa4821008802400a0030010005), (309,0xb883e010007903a01a00b0038), (314,0x7c03c010007903a01c40d806802c0140070030), (316,0xa603300b805b028013c09a044), (319,0xa603300fa05b028013c09a044), (322,0x4001fe0fe07e83f01f60fa07c03dc1e80f007783b81d80eb07503a41d00e6072038c1c40e006f83701b60da06c835c1a80d306803301960ca064031c188), (328,0x35419a0a904a0230110085), (334,0xa6821008802400a0030010005), (336,0x6c0280128088043815803000b), (345,0x15406a01d00b805802a8134092014), (348,0x15406a01f40e805802a8134092014), (354,0x6c02dc1520a004c822010e018), (355,0xa7821008802400a0030010005), (365,0x2f81600af053029411c02e), (367,0x30013008002c010407803800c8050022008), (368,0x30013008002c012408203c01c0064028011), (371,0x180098040015409204101e00d4032011), (372,0x7f83b81c20cf066831811c04e), (373,0xf8070833418c08e03c01c40de02f), (374,0x1c20c304e82500a8018), (375,0xa304e82540a8018), (376,0x7083541700a004c8250110018), (377,0x7083541700a004e8264110018), (378,0x1fe0ef06401c40de048), (379,0x8003fc1c20dc068033c140060), (380,0x8003fc1c20dc0678334140060), (381,0x5c02c01520a404381e40e2069), (382,0x5e02e016a0a404a01f40f2075), (383,0x2881240900450218108010), (402,0x4e823410c010), (403,0xaa821008802400a0030010005), (410,0x1820bf05a00d806802e), (411,0x35019807d03a01b00b00550268124028011), (420,0xab821008802400a0030010005), (426,0x1820bf04800d805c010), (428,0x3841aa0bc05a828013a08c), (430,0x7083041780b80580280102040), (431,0xe106082f01700b005002040fa079), (434,0x3c018009004001c40920410148080032011), (435,0x12e05701fc09e03e01800bc05400e), (438,0x12e05701fc09e03701800bc05400e), (440,0x3a01840b805802a41480a20490228108028), (442,0xe806102e01600a9051027411a028), (443,0x1e00d406601f40e807002c0124028011), (444,0x7f03c01de0ea07482b80fe02f), (446,0x3f81e00e9070835c19a0c605702380e004e), (448,0x1f00f007583a4190068), (458,0xad821008802400a0030010005), (469,0x15009d04a8150050018), (470,0xbe03f010007f03e81d00b6055), (471,0x3700c005d02d015009803a00f007002400a), (473,0x6082f01700b005002040fa071), (475,0xbe03f010007f03e81d00b805b), (478,0x1fc0fa07b033019008402200f007002400a), (480,0xa703380dc05d02d814009e046), (481,0x7083781b80d80678334140060), (483,0x13405a02540e803c01c00d4056019), (486,0x7083701b00d70678334140060), (493,0x3e014009d04381e00e2031), (509,0xb0821008802400a0030010005), (522,0x35c19e0a604b0238110087), (546,0xb2821008802400a0030010005), (570,0x35c19e0b70530238110087), (571,0x8003fc1ec0de05782ac14e07e), (573,0xdc06803081820a20500274122010), (574,0x34019e0af0500244118010), (575,0x3701a00cd06202c411804c), (578,0x1b80d0066828012a0910460214098010), (579,0x1b80b5050027413208c), (608,0x7082d414009d04a02300a804c), (611,0x6e034018604c), (612,0x12806602d01500790340130060008), (623,0x12805a02b815007903400c005c008), (625,0x5e8274080034), (630,0x12e06402b80dc04801800a804c00e), (631,0x9703a01900b0044021c0dc04801800a004a00e), (632,0x7083701ae0d50678334140060), (633,0x7083701ae0cf0668280132060), (637,0x1d80dc066830c11804c), (638,0x8003e41d00d806a82e00f0075), (639,0xb8821008802400a0030010005), (650,0x8003e41d00e106a82e00f0075), (651,0x6a030417e0ae03f0150052027), (653,0x34019e0af0500244110010), (655,0x17107002000fe06102e01600a004f), (675,0x33c1920af0500244110010), (676,0xa0030008203e01b80d4060020), (677,0x18009004001b40a004101c0080022008), (685,0x16007002000fe06102e01600a004f), (700,0x3c01c007f03881b00c205c02c014009e030), (701,0x1dac1fc07e), (704,0x4c108003e810007a), (706,0x5540450218014006), (717,0x554043021000c004), (718,0xbc821008802400a0030010005), (729,0x2d4047023001c00c), (739,0x2d40460220018008), (741,0x13ac1f407a), (742,0x5540450210014004), (743,0x1dac1f807c), (755,0x2d4047022001c008), (756,0xc3812c016), (757,0xc38128014), (758,0x1880b4c128014), (759,0x1880b4c12c016), (766,0xc4811c08c0440038018008), (767,0x6242d304b025002c014), (768,0x66c30f), (769,0x924457), (773,0x24b11641d0068), (775,0x24c116c1d0068), (781,0xbf821008802400a0030010005), (797,0x93045907403780d005e), (799,0x24d11741d0068), (800,0x93445b07403780d005e), (803,0x93445f), (805,0x45d07403780d005e), (806,0x13ac200080), (807,0x2be154c124012), (808,0x5ce051027804401e), (809,0x2e71694144022), (810,0x306173c15c02e), (811,0x307174415c02e), (820,0x306173c150028), (822,0x308174c15c02e), (830,0x3071744150028), (836,0x309175415c02e), (839,0x308174c150028), (844,0xc245d7), (846,0x3091754150028), (847,0xe8470307503900d4064), (848,0x1c0c1d40e607201a80cc064), (850,0xe8470307303900cc064), (851,0x1dac1f0078), (852,0xb4811800c), (853,0xb48110008), (854,0x61c2d3), (863,0x6202d5), (864,0x1890b5412c016), (865,0x1890b54128014), (878,0x6282d504b025002c014), (885,0x19c0c3c148024), (886,0xcd8140020), (888,0x670311), (891,0x19d0c44148024), (894,0x19c0c3c140020), (895,0x67430f0520280048020), (896,0x674313), (897,0x19e0c4c148024), (898,0x19d0c44140020), (899,0x6783110520280048020), (900,0x678315), (901,0x19f0c54148024), (902,0x19e0c4c140020), (903,0x67c3130520280048020), (904,0x6bc337), (906,0x1b00cdc15402a), (909,0x6c0339), (911,0x1b10ce415402a), (918,0x6c433b), (919,0x1b20cec15402a), (922,0x1b10ce414c026), (926,0x6c83390550298054026), (928,0x6c833d), (934,0x1b30cf415402a), (950,0x1b20cec14c026), (952,0x6cc33b0550298054026), (961,0x6cc33f), (971,0x1b40cfc15402a), (973,0x1b30cf414c026), (975,0x1b40cfc14c026), (976,0x710361), (979,0x1c40d7c160030), (982,0x71435f05902c0064030), (983,0x714363), (984,0x1c60d8c164032), (985,0x1c50d84160030), (987,0x71836105902c0064030), (992,0x718365), (994,0x1c70d94164032), (995,0x1c60d8c160030), (996,0x71c36305902c0064030), (997,0x71c367), (998,0x1c80d9c164032), (999,0x1c70d94160030), (1000,0x720369), (1001,0x1c80d9c160030), (1003,0x1c90da4160030), (1009,0x1d90e2417803c), (1010,0x76438b), (1021,0x1da0e2c17803c), (1022,0x1d90e24170038), (1023,0x76838905e02e0078038), (1027,0x76838d), (1030,0x1db0e3417803c), (1031,0x1da0e2c170038), (1032,0x76c38b05e02e0078038), (1038,0x76c38f), (1039,0x1dc0e3c17803c), (1041,0x1db0e34170038), (1042,0x77038d05e02e0078038), (1045,0x770391), (1047,0x1dc0e3c170038), (1053,0x77438f05e02e0078038), (1054,0x774393), (1058,0x1de0e4c17803c), (1064,0x1dd0e44170038), (1072,0x7b43b3), (1073,0x1ee0ecc188044), (1075,0x7b83b5), (1077,0x1ef0ed4188044), (1083,0x1ee0ecc17c03e), (1084,0x7bc3b7), (1085,0x1f00edc188044), (1086,0x1ef0ed417c03e), (1092,0x7c03b506202f808803e), (1099,0x7c03b9), (1101,0x1f10ee4188044), (1102,0x1f00edc17c03e), (1103,0x7c43b706202f808803e), (1106,0x7c43bb), (1108,0x1f20eec188044), (1109,0x1f10ee417c03e), (1110,0x7c83bd), (1111,0x1f20eec17c03e), (1112,0x2020f6c19404a), (1113,0x8083dd), (1114,0x2030f7419404a), (1115,0x80c3df), (1116,0x2040f7c19404a), (1117,0x2030f7418c046), (1119,0x8103dd0650318094046), (1121,0x8103e1), (1125,0x2040f7c18c046), (1126,0x8143df0650318094046), (1128,0x8143e3), (1139,0x2060f8c19404a), (1140,0x2050f8418c046), (1142,0x8183e5), (1143,0x2060f8c18c046), (1145,0x858405), (1146,0x21710141a4052), (1148,0x85c407), (1153,0x21710141a0050), (1155,0x86040506903400a4050), (1166,0x860409), (1168,0x21910241a4052), (1172,0x218101c1a0050), (1173,0x86440706903400a4050), (1174,0x86440b), (1175,0x21a102c1a4052), (1179,0x21910241a0050), (1181,0x86840906903400a4050), (1182,0x86840d), (1184,0x21a102c1a0050), (1185,0x21b10341a0050), (1186,0x22c10bc1b805c), (1187,0x22b10b41b0058), (1188,0x22d10c41b805c), (1189,0x22c10bc1b0058), (1190,0x8b442f06e03600b8058), (1193,0x8b4433), (1197,0x22e10cc1b805c), (1198,0x22d10c41b0058), (1199,0x8b843106e03600b8058), (1200,0x8b8435), (1201,0x22f10d41b805c), (1202,0x22e10cc1b0058), (1204,0x22f10d41b0058), (1206,0x928459), (1208,0x92c45b), (1210,0x24b11641bc05e), (1211,0x93045d), (1212,0x24c116c1bc05e), (1218,0x24d11741bc05e), (1223,0x97c49307703b00dc06c), (1224,0x260125c1dc06e), (1226,0x98049507703b00dc06c), (1228,0x980499), (1230,0x26112641dc06e), (1231,0x260125c1d806c), (1232,0x98449707703b00dc06c), (1233,0x126c1dc06e), (1234,0x98449b), (1235,0x49907703b00dc06c), (1236,0x26112641d806c), (1237,0xb4811c00e), (1243,0x27513041ec076), (1244,0x9d44bf07b03d00ec074), (1248,0x9d44c3), (1249,0x130c1ec076), (1253,0x27513041e8074), (1254,0x4c107b03d00ec074), (1260,0x154810c006), (1272,0x1548108004), (1280,0xaf8555), (1286,0x2bf1554124012), (1289,0xafc5530490240024010), (1290,0xb005550490240024010), (1292,0x15f8114086042002800c004), (1294,0xb4857d), (1298,0x2d315f413801c), (1300,0xb4c57f), (1301,0x2d415fc13801c), (1302,0x2d315f4130018), (1303,0xb5057d04e0260038018), (1311,0xb50581), (1312,0x2d5160413801c), (1313,0x2d415fc130018), (1315,0xb5457f04e0260038018), (1316,0xb9c5a7), (1317,0x2e8169c144022), (1326,0xba05a5051027804401e), (1327,0xba05a9), (1328,0x2e8169c13c01e), (1329,0xba45a7051027804401e), (1330,0xba45ab), (1331,0x2ea16ac144022), (1332,0x2e916a413c01e), (1365,0x2ea16ac13c01e), (1367,0xbac5ab051027804401e), (1372,0xc145cf), (1374,0xc185d1), (1375,0xc1c5d3), (1378,0xc205d5), (1380,0xc6460b), (1381,0x31a182c16c036), (1384,0xc6860d), (1385,0x31b183416c036), (1387,0x31a182c168034), (1389,0xc6c60f), (1399,0x31c183c16c036), (1400,0x31b1834168034), (1406,0xc7060d05b02d006c034), (1411,0xc70611), (1417,0x31d184416c036), (1418,0x31c183c168034), (1461,0xc74613), (1472,0x184c16c036), (1477,0x31d1844168034), (1484,0xcb8635), (1485,0x32f18d4180040), (1486,0x32e18cc17403a), (1487,0xcbc63306002e808003a), (1488,0xcbc637), (1489,0x33018dc180040), (1490,0x32f18d417403a), (1492,0xcc063506002e808003a), (1493,0xcc0639), (1494,0x33118e4180040), (1495,0x33018dc17403a), (1496,0xcc463706002e808003a), (1503,0xcc463b), (1547,0x33118e417403a), (1616,0xd0c65f), (1617,0x3431974184042), (1619,0xd1065d0640308090042), (1632,0xd10661), (1644,0x344197c184042), (1646,0xd1465f0640308090042), (1659,0xd14663), (1668,0x3451984184042), (1688,0x6610640308090042), (1698,0x3591a2419c04e), (1745,0x3581a1c19804c), (1746,0xd6468b), (1747,0x1a2c19c04e), (1748,0x3591a2419804c), (1749,0xd8469b), (1750,0x3621a6c1a8054), (1751,0x130c1e8074), (1752,0xdb46b3), (1753,0x126c1d806c), (1754,0x1acc1ac056), (1755,0x36d1ac41a8054), (1756,0xdd86c5), (1757,0xcd8148024), (1758,0x3771b141b405a), (1759,0xe286ed), (1760,0x38b1bb41c8064), (1761,0x3a01c5c1d406a), (1762,0x39f1c541cc066), (1763,0xe8071507503980d4066), (1764,0xd7815402a), (1765,0x3a01c5c1cc066), (1766,0xe8471707503980d4066), (1767,0x3a01c0c1c8064), (1768,0x3b51d041e4072), (1769,0xed473f07903c00e4070), (1770,0xed4743), (1771,0x74107903c00e4070), (1772,0x1a2c19804c), (1773,0x1acc1a8054), (1774,0x1b6c1b405a), (1775,0x3761b0c1b405a), (1776,0x10dc1b0058), (1777,0x1bbc1c0060), (1778,0x3811bb41c0060), (1779,0x3581a6c19c04e), (1780,0x36d1b141ac056), (1781,0x198c184042), (1782,0x18ec17403a), (1783,0x1d0c1e0070), (1784,0x154811400a), (1786,0x169013801c), (1788,0xba85a9051027804401e), (1789,0x2e916a4144022)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x117c8709c384c22f906618330845f21c330e1908ba438561c2a11748706c383422e90df386f9845d21c370e1b08ba4383e1c1e1174870fc45dc22e905e582f2845ba0bc705e308b7438261c12116e870ec45e422dd0e1b88b8845ba1c0b0e0508b64385e1c2e116c870cc45fc22d90dff86ff8459a1c070e0308b34385e22d21166830fc187c22c106338319845821c2b118108b04384e22c611608700c380422b90e0b8705845721c23117b08ae4383e22be115c8703c381c22a5062183108454a1bef0df708a94383622e611528705c455422a50e0988ab8454a1bfb0dfd08a64381e2296114c8702c45ac22990e0388a7845321c03115908a2437fe22a2114486fec451c22890df788a4845120c4b0625089f418d60c6a113e86f9c460c227d066188a0844fa0c5f062f089d412e60972113a8306c18342261061d830e844c20cbf11430898418de22ca1130831ac44cc22610633889a844c20bc305e10895418be224e112a8312c44dc225506218894844aa0c3f1139089541876225a112a8306c44bc224105e5889e844820bc7115b08904178622461120825cc449422410495824a812e2097704bb025c4043e021e13b2806dc036c27650429821484eca0847042309d94177e0cc213b282c5c17942765056582c584eca09d3056509d9412f609d213b2824ac12f427650441824a84eca087f044109d9410f6087e13b2821dc10f427650439821d84eca086f043909d9410d6086e13b28219c10d42765042f821984eca0857042f09d94109e085613b28212c109c27650421821284eca03bb042109d94071e038e01dc8218c178c03b901e180f080772021f043100ee403e601f2010e82c4c1784021d056382b18043a09cf04e700874124e0926010e81e4c0f24021d039181c88043a047f023f0087407260392010e80adc056c021d011d808e8043a0237011b00874045e022e010e808ac0454021d011380898043a02230111008740a2e0516010e8100c0804021d042d82c48043a01b7042d0087402c6016200da806ec037401b500df806f8036a07cb03e5006d410a6085200da8055c02ac2659058782ef84cb20ac305870996413960ac2132c8248c13942659038f824884cb20627038f099640c1e0626132c8144c0c1c2659024b814484cb2047b024b09964077e047a132c80e3c077c2659015980e384cb2023301590996403e60232132c8070c03e4265900b1807084cb2015300b10996400ae0152132c8014c00ac0051002d8016800a200f7007b0014417760bba0028806cc0364005104238211800a2015700ab00144176e0cbe12fe82c1c176c25fd055f82c184bfa0a67055f097f4138609c212fe8246c123425fd03e381f184bfa078b03c5097f40e2e071612fe8188c0c4425fd0305818284bfa050f0287097f40926049212fe811dc08ec25fd01ff80ff84bfa038b01c5097f4055e02ae12fe807ac03d425fd00dd806e84bfa01af00d7097f40246012212fe803cc01e425fd002b801584bfa004f0027097f4149e0a6605268304c18340a4d0539829c8149a0a5305290293414de0a6e05268297c14bc0a4d0535829a8149a0b9305c90293414c60a620526829ec18dc0a4d052d82968149a0a57052b0293414ee0a760526825ac14f40a4d0497825a8125a095304a9024b41266093204968250c1284092d060783048125a095f04af024b4126e093604968258c12c4092d04ad82568125a096704b3024b41296094a04968255c12ac092d04a382518125a0b8b05c5024b4129e094e04968292c18d4092d049f824f8125a093b049d024b412de096e04968231c1494092d045b82318116a08bb045d022d411ae08d6045a8234c11a408b5046582328116a0b8705c3022d4119e08ce045a8291c18cc08b5046182308116a08bf045f022d411b608da045a8222c148c08b5044382228110a0b83060702214115608aa04428223c111c0885045382298110a08af045702214113e089e04428228c11440885044d82268110a0a4305c102214112e089604428224c112408850459822c8110a072b0521022140e4e072a0392825ac12d4072503a781d380e4a074303a101c940e5e072e039281d1c0e8c0725039f81cf80e4a074b03a501c940e76073a039282dec16f40725051d831780e4a0737039b01c940e6607320392820fc107c072501cf828e80e4a039701cf00e540736039a01ca80ebc075c039505fb82fd8072a0a67053300e5412a6095201ca81a8c0d44039502af81578072a03a301d100e540b4e05a601ca813bc09dc0395033181988072a03b701db00e5408a6045201ca80ecc0764039505af82d78072a0bf3062500e54075603aa01ca80e9c074c0395041182088072a0a23051100e54049e024e13708090c048426e1011f808f84dc20bef05f909b841286094213708231c118c26e1034d81a684dc203af01d709b84048e024613708168c0b4426e10273813984dc2065b032d09b8405ce02e613708110c088426e1014d80a684dc20b4f05a709b84063e031e13708286c188426e10125809284dc20813040909b8402fe0a1a1370805dc02fc017500bd805e802ea059f02cf005d40a96054a00ba8060c03040175017180b8802ea043b021d005d40526029200ba82d1c168c01750509830f802ea021b010d005d4030e018600ba8202c1014017500b58284802ea016700b50059416860bee00b28093c049c016502a38151802ca016f00b7005940b36059a00b28137c09bc0165032b8195802ca02df016f00594086e043600b280a3c051c0165050782d0802ca031b018d00594042e021600b2805cc02e4016504038201802ca0697050700594000e0696000282f9c17cc000501cf80e78000a02430121000140a7e053e0002802fc017c000502c981648000a04d302690001402fe017e00028194c0ca40005016d80b68000a042b0215000140516028a000282cfc167c0005018b80c58000a0be3061d000140426021200028052c0294000503fd81fe8000a0a0305010001400060be20000824cc12640001) (ReplayFast.packedGroup 6 0xc4509ef84c0c05ba0c5106f582efc16d6069909908310c180a0bb9009583c240d8e006b02c9801bc062e05cd014982834082e0a4701f680fdc267a0aae8787c6044137604db05058217414060f0d8a9a83c2e2936149d04fd404ae17720c0506218314418be0c5709908312418c60c4f07838312c0762036b032d8516c188e0f0902c98154c025615968784c4de405ba05bf02d2816a40b6a03ed0b0f80fdc02020297099e8032426aa134b015a8551c03ca013a8783c0ec406d61379032d80b742722055102c9816fc0b6205b501f68587c07ee020d014984cf401920f0580f283c0e0466154683ccc51940f3207df83ef820221df70b990651842bc1b5614170a0c836e41bbe10c90995833a63026096f866c82e920473023b011c4156619d2096f06724155e282a1413064f8351c27bd017b82ab815640f75017580ba805ec0c2d038380808329206e7038301b9835fa18e30efb056d82afc18e60c71068585044282e141905258298c157a1327099482b4417520f0186ee83bfe1a120efd86d8836921df70d0b06f58505c28320ef985d182ec41def0d09099583bd61b4a093986ee836c208f3134709a28059a08e70473023c832e210eb09390aeb408ae28aa14570115808c6046208748402c32b400320cb08031c4e5c00c617ee83d2c1f840f4a080483eac200c1002079503ea415161ab604c582628331a0a7f0545029f854ca1de7147d0aa141f0e2a7a0c6a80d0c1f0c03410eef896e83bba1ddb12f1077643bbe25b60eee8776c4bbc1dd90ee5895a83b921dc712e9077143b66258e0ed88768c4b541da10ecd890983b321d971275076543b2625820ec8875fc4a641d7d0ebd895783af21d6f11d7075b43ad624ba0eb48757c468c1d5d0ead894483ab21d3f124d074f43a7625060e9c874dc4a4c1d350e8d891e83a321d17126f0745439e6246e0e78873ac491c1ce90e73892b839ca1ce312030738439be244e0e6e8733c471c1ccd0e658910839921caf11fd072b43956241a0e548729c464c1ca50e4d88f5839321c9311b707244391e23ca0e46871ac46c41c690e3388e0838ca1c6311d107184388e231a0e228710c46741c410ee5895b83b921dc712f1077143b6625920ed88768c4b741da10ecd890a83b321d971277076543b2625920ec8875fc4a6c1d7d0ebd895b83af21d5f11a5075743ab625160eac874fc493c1d3d0e9d894583a721d37129b074d439c6240a0e708737c48a41cdd0e6788e48399a1ccb122907324395e240a0e56872ac48541ca90e5388ca8394a1c9b11ed07264388e232a0e228710c46941c410eb788ec83ada1d6b125f075a43a36247e0e8c8745c49dc1d150e79891f839e21ceb124f073a439ce24be0e728724c46e41c910e4788f68391a1c6b11b9071a438ce23920e328718c47641c610eeb877983baa1dbf0ef1077783b7a1dd70eed077543b5e1dae12f48763c3b1c25e90eeb877584bd21dbf0edf097a43bce25d612f48778c4b5c25e90eef896c84bd21ddb12ed097a43b061dd20ee5076043b861dc212e08760c3b0425c10eeb897184b821dd312b1097043b9e25ca12e08772c4acc25c10ee3897384b821d9f0edd076c83b3a1d2b0e95096643b3e1d9e12cc8770c4bdc25990edf896784b321dbb12c3096643b6e25a212cc876cc4b1425990ed1896984b321d270ed307494397e1da20ecd072f43a4e1d960e928743c3a1c25710e77873b84ae21d270e93095c4397e1cbe12b8876bc4b7c25710ed5895e84ae21da71271095c43b46241e12b88767c4aec25710ecd890884ae21d971273095c43b26257e12b88753c3b0c1d7e0ea68744c3a24254d0ea7875384a9a1d8f12f3095343b16255612a68761c4a54254d0ec1895484a9a1d7f1297095343af6255a12a6871bc3aec1c6d0e7b875c839ea1c6f0eb7071b439ee1d6a0e7a8755c3aac25450e97874b84a8a1ca30e510951439ee1cf612a2871bc38dc25450ebb88e984a8a1d731259095143ade23aa12a2875ac496c25450ea9875983aa21c530eb10757838a21d530ead0754439661cb2129e8754c3aa4253d0e29871484a7a1d671285094f43ac6233e129e8757c4684253d0ead894384a7a1cfb0ea5074f839f21d330e99093d438b61c5a127a873ec39f424f50eab8932849ea1d53127d093d43a9e251a127a8752c492424f50ea3893f849ea1d43128f093d43a7e2496127a874ec4a0424f50e9b8948849ea1cff0e910746839fc24cd0e9989308499a1d2f1263093343a56259612668749c49a424cd0e91891c8499a1d1f126b093343a36247612668745c49b424cd0e438721848ba1d13129d091743a1e24f2122e8742c494c245d0e838921848ba1d0312330917439fe2462122e873ec4904245d0e7b8928848ba1cf312350917439d6248a122e8739c4954245d0e6d873a839b21cc30e730738839821cdb0e6f0736848aa1cc30e610915439de242e122a873ac488c24550e7388ff848aa1ce312010915439be244a122a871cc39ac1cce0e388731c398c24310e39871c848621cdb121b090c439ae238612188734c487424310e6788e2848621ccb121f090c4398e245a11f48730c47dc23e90e5f8903847d21cbb11f908fa4396e241211f4872bc47ec23e90e558905847d21c9f0e570727438ae1caa0e5307154393e1c9a0e4e8722c391423e10e4f8727847c21c570e2b08f843966234e11f0872bc479c23e10e5588c7847c21ca7119108f84393623d211f0871dc39341c920e3a8717c38bc23b90e3b871d847721ca311db08ee4393e23be11dc8726c46cc23b90e4b88f0847721c9311b508ee4391e23c611dc8722c47bc23510e438952846a21c8311cd08d4438fe237a11a8871ec46b423510e3b88d5846a21c7311bb08d4438de239611a8871ac46bc23510e3388df846a21c6311cf08d4438be23e611848716c4a8423090e2b88c3846121c53119708c24389e231211848712c466423090e2388c5846121c43119b08c2438761c3a117c8708c384422f9065f832f845f20c6f063708be4387e1c3e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x14d10a9b82ad4054e0f17847b82a221e2b136d09ad84de409aa01f10789c08341e230223009d40a9e29a202a68626c4de407aa01f10625c0fdc0826020c8602c313c26f20c650a688301c177605b10106807a403e20c4d0633830142a6e0ab504b382a2211b708db0623c239410bd0c05862784de418be0c0705dd816fc0b6203f7010680f6407aa03cf00f98319c18ba1537055a82ee614a60aac818bc312418b20bdd0a018318418ca14d106298301c17760c45062a8568c117a1475062b8316c1e1e031704de8282c1422085d050181b1e09b60f0c818bc311c18be0c57062d80ec418c6036b06248313c26f2065b062982eec180e0c4505ee8500c27be1303016e831542b460c510621830141772006b09b484db4278613c7018b804040206001f00738038c261e130b062681b1c1e22059302a88154c1896012b8a2d804aa1e2303b101b584de40cb602dd02df816c40b7203ed0b0f80fdc041a0319099e8032403ca05410a8f40c5e18c60c5f01b58319429a20c0705dd8101c0b4a03f702c980f540aa60c670153c54dc156a0a8a8035c311c18be0c57062d80ec418c6036b06248313c26f2065b062982eec180e0c4505ee8500c27be1303016e8516c26420c550ad18314418860c0505dc83c1c1896006b000f84c3c2616130d014981b1c054e05b500818164c01c605530626804ae2b2e006f83b381dba003f0027000f401ae188e0c5f062b8316c07620c6301b58313c0cb60c49062982eec180e) (ReplayFast.packedGroup 1 0x180b0c07063283c6418ce01f1026a84de40b520c05078fc4d5c02750f1d80f88135407aa1379062680fdc26ae0f1b8205804ea1e33))))
def a13 : List (Nat × Nat) := [(0,0xbe821008802400a0030010005), (1,0xab821808c02600b0038010007), (15,0x2200900420110060024010005002400c004), (19,0x424084022009002800c004), (20,0x2300980420110070024010006802800c004), (21,0x4240b403a00f007002400a), (22,0x84823009801c0080034014004), (47,0x88821808c02600b0038010007), (49,0x9a02d00fa05501c00d4048019), (53,0x7c03801a80cc06002f015c0a804f027013008d03601a009e04801c006002000e), (55,0x7a02f01720b705a8290128034), (60,0x454084022009002800c004), (61,0x8a823009801c0080034014004), (72,0x45c084022009002800c004), (82,0x8c821808c02600b0038010007), (84,0x45c0b403a00f007002400a), (85,0x2300b404c01d00780380120080034014004), (88,0xa40320168074034014009404401e00e0048014004), (89,0x4e02100b804401e009004001d00a0030010005), (90,0xb882780bc03e010007c02c00e), (91,0x8882700b803c010007402800c), (92,0x8c82700b803c010007402800c), (93,0x4f02180bc04601f009804001f00b0038010007), (94,0x13c08402f011007c024010007c02c0140070030010005), (95,0x5c40d803c01800a804800c), (96,0x8882780bc03e010007c02c00e), (97,0x8c82780bc03e010007c02c00e), (107,0x484084022009002800c004), (108,0x90823009801c0080034014004), (109,0x2a80e406a033019008403a01700ac04400a), (110,0x2900c804201a00a004a022009002800c004), (111,0x8a82900c80340140094044004), (112,0x49c0b403a00f007002400a), (122,0x49c084022009002800c004), (124,0x2a80d405a01d00b805602200f007002400a), (132,0x94821808c02600b0038010007), (133,0x9482700b803c010007402800c), (134,0x9482780bc03e010007c02c00e), (135,0xbc03e01c80d4066032010808003d01d00d004401c), (136,0x8482a80d403a01700ac04400a), (137,0x8782a80d403a01700ac04400a), (138,0x8a82a80d403a01700ac04400a), (139,0x8b82a80d403a01700ac04400a), (140,0x4cc0b403a00f007002400a), (141,0x9082a80d403a01700ac04400a), (142,0x9382a80d403a01700ac04400a), (143,0x2100d804401e00c005402400a0030010005), (144,0x86036011807803001500980480160070030010007), (145,0x4440d803c01800a804800c), (146,0x4640d803c01800a804800c), (147,0x2700d805c01e00c0054024010007402800c), (149,0x3d01780b705a825011a034), (162,0x97821808c02600b0038010007), (163,0x9782700b803c010007402800c), (164,0x9782780bc03e010007c02c00e), (166,0x4bc0d803c01800a804800c), (171,0x4cc084022009002800c004), (172,0x4e40b403a00f007002400a), (173,0x9982a80d403a01700ac04400a), (182,0x9a821808c02600b0038010007), (183,0x9a82700b803c010007402800c), (184,0x9a82780bc03e010007c02c00e), (185,0x4d40d803c01800a804800c), (186,0x17e07f02000fe07a02f00dc066017), (189,0x7c82f016a0a904a01f40ea055), (197,0x9b821808c02600b0038010007), (198,0x9b82700b803c010007402800c), (199,0x4dc0d803c01800a804800c), (208,0x6082e40f2039), (226,0x4e4084022009002800c004), (227,0x2f00f805a02000f407403400f007002400a), (228,0x9c82a80d403a01700ac04400a), (229,0x17408603d011807c03c01d80c805402600b0038010007), (230,0x17408403d011007c03c01d80c805402400a0030010005), (231,0xb883680f405e02e016c0a404a), (232,0x8882e80f403e01e00ec06402a), (233,0x8c82e80f403e01e00ec06402a), (234,0x9482e80f403e01e00ec06402a), (235,0x2e80f406c01f00f007603201800a804800c), (236,0x9782e80f403e01e00ec06402a), (237,0x9a82e80f403e01e00ec06402a), (238,0x4240e406a0330190084022), (239,0x5140b403a00f007002400a), (240,0x9082f00f804001e80e806801c), (255,0x4fc084022009002800c004), (256,0x9f82a80d403a01700ac04400a), (266,0xa0821808c02600b0038010007), (269,0xa082700b803c010007402800c), (270,0xa082780bc03e010007c02c00e), (272,0x5040d803c01800a804800c), (276,0xa082e80f403e01e00ec06402a), (277,0x3701a00cd0588154092045), (280,0xec06e034019a08c02a8130092045), (284,0x3100c80540260114084022009002800c004), (285,0x514084022009002800c004), (286,0x51c0b403a00f007002400a), (287,0xa282a80d403a01700ac04400a), (292,0x51c084022009002800c004), (293,0x52c0b403a00f007002400a), (308,0xa4821808c02600b0038010007), (311,0xa482700b803c010007402800c), (313,0x5240d803c01800a804800c), (315,0xa482e80f403e01e00ec06402a), (323,0x52c084022009002800c004), (324,0x5440b403a00f007002400a), (325,0xa582a80d403a01700ac04400a), (335,0xa6821808c02600b0038010007), (337,0xa682700b803c010007402800c), (338,0xa682780bc03e010007c02c00e), (339,0x1fe0fd07a03c417809e04e024811407c), (343,0xa682e80f403e01e00ec06402a), (356,0xa7821808c02600b0038010007), (358,0xa782700b803c010007402800c), (359,0xa782780bc03e010007c02c00e), (360,0x53c0d803c01800a804800c), (361,0xa782e80f403e01e00ec06402a), (386,0x544084022009002800c004), (387,0x54c0b403a00f007002400a), (392,0x54c084022009002800c004), (393,0x5640b403a00f007002400a), (395,0x7c03801a80ce06603181800bc057027813809804681f00e004801c006002000e), (404,0xaa821808c02600b0038010007), (405,0xaa82700b803c010007402800c), (406,0x5540d803c01800a804800c), (408,0xaa82e80f403e01e00ec06402a), (421,0xb882700b803c010007402800c), (422,0x55c0d803c01800a804800c), (424,0xab82e80f403e01e00ec06402a), (441,0xf806a0164092019), (449,0x12806002a00d004001c00c0048008), (453,0x564084022009002800c004), (455,0x5a40b403a00f007002400a), (456,0xac82a80d403a01700ac04400a), (457,0x1b408403d01780b805b029012808802400a0030010005), (458,0xb883900e806c0340194088024), (459,0x8883680f405e02e016c0a404a), (460,0x8c83680f405e02e016c0a404a), (461,0x9483680f405e02e016c0a404a), (462,0xa083680f405e02e016c0a404a), (463,0xa483680f405e02e016c0a404a), (464,0xa683680f405e02e016c0a404a), (465,0xa783680f405e02e016c0a404a), (466,0xaa83680f405e02e016c0a404a), (467,0xab83680f405e02e016c0a404a), (482,0x574084022009002800c004), (484,0xae82a80d403a01700ac04400a), (497,0x57c084022009002800c004), (498,0xaf82900c80340140094044004), (510,0xb0821808c02600b0038010007), (513,0xb082700b803c010007402800c), (514,0xb082780bc03e010007c02c00e), (516,0x5840d803c01800a804800c), (520,0xb082e80f403e01e00ec06402a), (527,0xb083680f405e02e016c0a404a), (528,0x4540e406a0330190084022), (529,0x8c03901a80cc064026010804401c0080034014004), (530,0x45c0e406a0330190084022), (531,0x49c0e406a0330190084022), (532,0x2900e406a03301900840340140094044004), (533,0x4e40e406a0330190084022), (534,0xbb82a80d403a01700ac04400a), (535,0x5140e406a0330190084022), (536,0xbd82f00f804001e80e806801c), (537,0x51c0e406a0330190084022), (538,0x52c0e406a0330190084022), (539,0x5440e406a0330190084022), (540,0x54c0e406a0330190084022), (541,0x5640e406a0330190084022), (542,0x5740e406a0330190084022), (543,0x57c0e406a0330190084022), (544,0x5a40e406a0330190084022), (545,0x7202100e806c034019408802400a0030010005), (546,0xb883980ec06e034019c08c026), (547,0x8883900e806c0340194088024), (548,0x8c83900e806c0340194088024), (549,0x9483900e806c0340194088024), (550,0x9783900e806c0340194088024), (551,0x9a83900e806c0340194088024), (552,0xa083900e806c0340194088024), (553,0xa483900e806c0340194088024), (554,0xa683900e806c0340194088024), (555,0xaa83900e806c0340194088024), (556,0xb083900e806c0340194088024), (557,0xe603b01b80d80680338118078030015009804800c), (558,0x8883980ec06e034019c08c026), (559,0x8c83980ec06e034019c08c026), (560,0x9483980ec06e034019c08c026), (561,0xb883a80f406e03601ac09402a), (562,0x9783980ec06e034019c08c026), (563,0x9b83980ec06e034019c08c026), (564,0xa083980ec06e034019c08c026), (565,0xa483980ec06e034019c08c026), (566,0xb083980ec06e034019c08c026), (569,0xf805401c40d2049), (572,0x4d016807401e00e006a023), (582,0x5a4084022009002800c004), (584,0x5bc0b403a00f007002400a), (585,0xb482a80d403a01700ac04400a), (586,0x3b00f807203801b40d40660320130084022), (587,0x7503680f406e03601ac0bc05c02d814809402a), (588,0x1d408403d01b80d806b025011005402400a0030010005), (589,0x8883a80f406e03601ac09402a), (590,0x8c83a80f406e03601ac09402a), (591,0x9483a80f406e03601ac09402a), (592,0x3a80f406e03601ac09403c01800a804800c), (593,0x9783a80f406e03601ac09402a), (594,0x9a83a80f406e03601ac09402a), (595,0x9b83a80f406e03601ac09402a), (596,0x7502e80f406e03601ac09403e01e00ec06402a), (597,0xa083a80f406e03601ac09402a), (598,0xa483a80f406e03601ac09402a), (599,0xa683a80f406e03601ac09402a), (600,0xa783a80f406e03601ac09402a), (601,0xaa83a80f406e03601ac09402a), (602,0xb883c80f407603a01cc0a4032), (603,0xb083a80f406e03601ac09402a), (604,0x16b8b3c52e28f016a095), (605,0xa883b00f807003681a80c804c), (606,0x5bc0e406a0330190084022), (610,0x1980ae03881bc09e04c), (624,0x5bc084022009002800c004), (626,0x5d40b403a00f007002400a), (627,0xb782a80d403a01700ac04400a), (628,0x5d40e406a0330190084022), (640,0xb8821808c02600b0038010007), (643,0xbc82700b803c010007402800c), (644,0xbf82780bc03e010007c02c00e), (646,0x5fc0d803c01800a804800c), (648,0xb882e80f403e01e00ec06402a), (654,0xbf83680f405e02e016c0a404a), (656,0xbc83900e806c0340194088024), (657,0xbf83980ec06e034019c08c026), (658,0xbf83a80f406e03601ac09402a), (659,0x7902e80f407603a01cc0a403e01e00ec06402a), (660,0x8883c80f407603a01cc0a4032), (661,0x8c83c80f407603a01cc0a4032), (662,0x9483c80f407603a01cc0a4032), (663,0x9a83c80f407603a01cc0a4032), (664,0x9b83c80f407603a01cc0a4032), (665,0x5d4084022009002800c004), (666,0xa083c80f407603a01cc0a4032), (667,0xaa83c80f407603a01cc0a4032), (668,0xab83c80f407603a01cc0a4032), (669,0xb083c80f407603a01cc0a4032), (670,0xbf83c80f407603a01cc0a4032), (671,0x1f40f20750350198084022009002800c004), (674,0x19c0cc05701c40de04c), (683,0xfe04e821810807e), (684,0x1c20df05a015809c034), (687,0x5dc084022009002800c004), (688,0x5dc0b403a00f007002400a), (689,0xba82a80d403a01700ac04400a), (690,0x5dc0e406a0330190084022), (705,0x5ec084022009002800c004), (707,0x5ec0b403a00f007002400a), (708,0xbd82a80d403a01700ac04400a), (709,0x5ec0e406a0330190084022), (719,0xbc821808c02600b0038010007), (720,0xbe82700b803c010007402800c), (721,0xbc82780bc03e010007c02c00e), (723,0x5e40d803c01800a804800c), (727,0xbc82e80f403e01e00ec06402a), (734,0xbc83680f405e02e016c0a404a), (736,0xbe83900e806c0340194088024), (737,0xbc83980ec06e034019c08c026), (738,0xbc83a80f406e03601ac09402a), (740,0xbc83c80f407603a01cc0a4032), (749,0x604084022009002800c004), (750,0xbd823009801c0080034014004), (751,0x6040e406a0330190084022), (752,0x1680b3c52028f0132095), (753,0x2e71678a9c51e03d41aa095), (754,0x2e71678a9c51e03d416a095), (760,0xbf821808c02600b0038010007), (761,0xbe821808c02600b0038010007), (763,0x5f40d803c01800a804800c), (764,0xbf82e80f403e01e00ec06402a), (765,0xbe82e80f403e01e00ec06402a), (771,0xbe83a80f406e03601ac09402a), (772,0xbe83c80f407603a01cc0a4032), (774,0x2d21678a4851e0284132095), (782,0x1690b405242900142099), (783,0x2e21680a885200384142099), (784,0x2df1680a7c5200354132095), (786,0x2da1680a685200304142099), (791,0x2d71680a5c52002d4132095), (793,0x1710b4854429201c20a1), (794,0x16d0b4853429201820a1), (795,0x2ea1690aa852404041c20a1), (815,0x2ea1690aa852404041820a1), (816,0x1750b6855429a02020c1), (867,0xfe077835019c0cc062830815c08402a813c09a02f), (972,0x3041780b705a82bc140040), (978,0x8003fc1f20c105e02dc140040), (993,0xff078830414602e), (1002,0x4001f00c105e02d01600a80500260080038), (1007,0x6082f01700b705802bc140040), (1026,0x14c06a033015007d0360124050011), (1082,0x8003e41d00e106a82e016a078), (1133,0x6a83401920c604a82200aa048), (1180,0x1acc1b405a), (1207,0xd1063506102e808403a), (1500,0x8003fc1f40de06b82f816e07e), (1538,0x17907883801aa0c005e02b813c09c04c022810007c02c014009e04101c00bc03000e), (1571,0xd806a83401920c604a82200aa048), (1573,0xe006002000c205e02e01600a004101f00f0070030), (1574,0xe006002000fe06102e01600a004f02080f007002f), (1592,0x5a70600274084040), (1652,0xd6063506102e808403a), (1785,0x2e916d0aa453404041fa0c1), (1787,0x16f8b6c53e29b01aa0c5), (1790,0x16e0b6c53829b01920c5), (1791,0x2e416d8a9053603a41920c5), (1792,0x2e116d8a8453603741aa0c5), (1793,0x1720b7054829c01d20c9), (1794,0x2e616e0a9853803c41d20c9), (1795,0x2df16e0a7c53803541920c5), (1796,0x1738b7c54e29f01ea0d5), (1797,0x1708b7c54229f01ba0d5), (1798,0x2e916f8aa453e03f41ea0d5), (1799,0x1748b845522a101fa0dd), (1800,0x2ea1708aa854204041fa0dd), (1801,0x1750b885542a202020e1), (1802,0x2e91710aa454404041fa0e1), (1803,0x1730b9054c2a401e20e9), (1804,0x2e91730aa454c04041fa0f1), (1805,0x1748b9c5522a701fa0f5), (1806,0x2ea1738aa854e04041fa0f5), (1807,0x1750ba45542a902020fd), (1808,0x81c3de5c70091), (1809,0x81c3d25c70091), (1810,0x2070f3873cb8e1a70091), (1811,0x2070f38724b8e1a70091), (1812,0x83c40e1ef0e786bc34e01a2091), (1813,0x82440e1e90e486a434e0142091), (1814,0x41d2070f7479c39d1c70d7469c034419a091), (1815,0x4102070f4079c3901c70d4069c0284132091), (1816,0x81e3df5c78095), (1817,0x81e3d75c78095), (1818,0x81e3d05c78095), (1819,0x83e40f1ef8e7c6be34f01aa095), (1820,0x82e40f1eb8e5c6ae34f016a095), (1821,0x82040f1e80e406a034f0132095), (1822,0x2078f3c720b8f1a78095), (1823,0x2078f3c72eb8f1a78095), (1824,0x2078f3c73eb8f1a78095), (1825,0x41b2078f6c79e39b1c78d6c69e035418a095), (1826,0x4122078f4879e3921c78d4869e0284132095), (1827,0x8203d25c80099), (1828,0x8203cf5c80099), (1829,0x2080f40724b901a80099), (1830,0x8243d05c900a1), (1831,0x8244101e90e486a43500142099), (1832,0x41f2080f7c7a039f1c80d7c6a00354132095), (1833,0x8243ce5c900a1), (1834,0x8283e45ca00a9), (1835,0x8283d85ca00a9), (1836,0x41e2090f787a439e1c90d786a40344142091), (1837,0x20a0f50748b941aa00a9), (1838,0x20a0f50730b941aa00a9), (1839,0x8484141f20e906c835401d20a9), (1840,0x8304141ec0e606b035401720a9), (1841,0x41720a0f5c7a83971ca0d5c6a802e416a0a9), (1842,0x82e3d85cb80b5), (1843,0x82e3cf5cb80b5), (1844,0x20b8f5c730b971ab80b5), (1845,0x20b8f5c72e38f5ab80b5), (1846,0x8304171ec0e606b035701720b5), (1847,0x8303d75cc00b9), (1848,0x8303d45cc00b9), (1849,0x8363df5cd80c5), (1850,0x8363dd5cd80c5), (1851,0x42420c0f907b03a41cc0d906b003a41720a9), (1852,0x8363dc5cd80c5), (1853,0x83e41b1ef8e7c6be35b01aa0c5), (1854,0x83a41b1ee8e746ba35b019a0c5), (1855,0x83841b1ee0e706b835b01920c5), (1856,0x20d8f6c738b9b1ad80c5), (1857,0x20d8f6c73ab9b1ad80c5), (1858,0x20d8f6c73eb9b1ad80c5), (1859,0x42420d8f907b63a41cd8d906b603a41920c5), (1860,0x42120d8f847b63a11cd8d846b6037419a0c5), (1861,0x8383e45ce00c9), (1862,0x8383db5ce00c9), (1863,0x20e0f70748b9c1ae00c9), (1864,0x20e0f7073839b5ae00c9), (1865,0x84841c1f20e906c835c01d20c9), (1866,0x42820e0fa07b83a81ce0da06b803e41d20c9), (1867,0x41f20e0f7c7b839f1ce0d7c6b803541920c5), (1868,0x41d20e0f747b839d1ce0d746b803341920c5), (1869,0x83a3e15ce80cd), (1870,0x83a3de5ce80cd), (1871,0x83a3db5ce80cd), (1872,0x20e8f74742b9d1ae80cd), (1873,0x20e8f7473cb9d1ae80cd), (1874,0x20e8f7473a39b5ae80cd), (1875,0x84241d1f08e846c235d01ba0cd), (1876,0x83c41d1ef0e786bc35d01a20cd), (1877,0x41f20e8f7c7ba39f1ce8d7c6ba035419a0c5), (1878,0x83c3dd5cf00d1), (1879,0x83c3ce5cf00d1), (1880,0x20f0f7873c38e5af00d1), (1881,0x20f0f7873c39d5af00d1), (1882,0x83e3db5cf80d5), (1883,0x83e3cf5cf80d5), (1884,0x20f8f7c73e39b5af80d5), (1885,0x20f8f7c73e38f5af80d5), (1886,0x8423e95d080dd), (1887,0x8423dd5d080dd), (1888,0x8524211f48ea46d236101fa0dd), (1889,0x2108f8474239d5b080dd), (1890,0x2108f84752ba11b080dd), (1891,0x42a2108fa87c23aa1d08da86c204041fa0dd), (1892,0x8483e85d200e9), (1893,0x8483dc5d200e9), (1894,0x8483d45d200e9), (1895,0x8504241f40ea06d036401f20e9), (1896,0x8503ea5d400f9), (1897,0x2120f9074839c5b200e9), (1898,0x2120f90750ba41b200e9), (1899,0x42a2120fa87c83aa1d20da86c804041f20e9), (1900,0x8503e45d400f9), (1901,0x2140fa0754ba81b400f9), (1902,0x2140fa07503a45b400f9), (1903,0x8544281f50ea86d436802020f9), (1904,0x4292140fa47d03a91d40da46d004041fa0f9), (1905,0x8523ea5d480fd), (1906,0x8523e15d480fd), (1907,0x2148fa4754ba91b480fd), (1908,0x2148fa47523a15b480fd), (1909,0x8544291f50ea86d436902020fd), (1910,0x8543e95d50101), (1911,0x8543e85d50101), (1912,0x2150fa87543a85b50101), (1913,0xff07e82f81760a3), (1914,0x1a2c1b405a), (1915,0x66106d030808403b), (1916,0x33118dc1b40c206002e8084040), (1917,0x6ec31a830813a042), (1918,0xdb468b), (1919,0x36d1984184042), (1920,0x66106d03080b4042), (1921,0x2d015409a04502100e804401e00e0048014006), (1922,0xb4055026811408404101f80bc04401e00e0048014006), (1923,0xf8070033018007903601a00c2055027813408404101c00d405e0220090030014006), (1924,0x179070033015c0a804001b00d006102e016009e04d021010407002f014808802400e0060028010006), (1925,0x1fc0ef072833815c06e), (1926,0x7f03bc1a80ce06603141840ae04201b80aa04d), (1927,0x7883b01a80d006703301920c606102c015c0a904402100e0055027813409002f), (1928,0xa082b80dc03e01800bc05400e), (1929,0x6002b810006e02080f807803801800bc05400e), (1930,0x1800ae04001fc0da04f02080e005e00e), (1931,0x8003f41f40f5076035417807c), (1932,0x1fe0fd078835417809e04e024811407c), (1933,0xb082b80dc03e01800bc05400e), (1934,0x1c00c005702000fe06102e01600a004f02080e005e00e), (1935,0x9702b80dc03e01e80c005e00e)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb0b0a528537c29c214dd0a6d827ec16aa0b2705c382dfc154e0b690576419ae13be0d77026d8335a0993031702648317c137e06678335819960cca06670640c2f8418cf0bef05ed82ed427bd0c5f863e8348c2c0109bf8264851cc062e09bf05f082fbc17b20bdf05f682ecc18020bf305fd82fdc29a20acd0b2980dac07620a0f04dd826bc136609bd07928274c13c20be30a578154c14420be502c982f9c26ee05a502dc8317a137f14730abc81a6c280206730a01830fc137e0c558648830cc1a6e159c861fc30fc18a909bf8a3981a6c2806145f0abc819cc28020acd0b298283c135e09b304de8278c13b609d30445826fc290a0c1d06978349c1a8e085f01b580ec40d8a0931079281ed42c2a0d3302a98202c03fa056b01e8854ac0b2509bf834d8500c28be0c61064483204137e0c9f01b580ec42a6a07b50b0a83c9410be080b00fe854a4126205930646831960c720c6382b5853f218c3069b0a2f855e42802159d0a578508418560c2301d883c9412d614dd05444132628e60317026482fc417c20bef05ec82f6c17be0bed05da82ecc18020bf305fd82fdc17ea155f0a6882b342ca602dd01b580ec4141e09bb04d7826cc137a0f2505f18154c0b260f2b02d2816e407aa0c0304ee8274417ca14af09bb8288417ce0c5f89a48581402060c5b89898311209931473018b827542af2069b02648500428be140306c98324418660d3706a8835841af60d6f05668594c27be0a0f04dd826bc136609bd098184fe40cea06710a9a8333c10be04db04a88316c077e0ac6862dc32d4199e137706bd834d4191e0c3105e68364c1e4a055302c9816940b5205b906228581402020ceb09aa81ed42c2a013b062cc07f4101509d58335831f41a460bc3060f8559209931473018b855e40d3614010a2f8500c09920d4b061382f1c184a0d2906b58356c190a0c830695835d406d603b109ef82b342ca60f250981819d40ce20a0f04dd826bc136609bd02a983324195e059309bb816940b5205b90622804042c061355067281ed42c2a0a210405852bc03fa09d5009d4132628e6069b0a2f80c5c0992140b0a06830ac183e0c3f061181be406d603b105668594c05ba09310792826f4185e0553062bc0f3c1e5504c98a3981a6c2806145f0abc85004062e04c9062a8314c18fa0d2309ef43156193a0d4309ef4314e28020b970a3982b342ca60a0f04d981b140f6a080b0a1b81d1c0d22003f06358330c27bd0b9786938320427bd06c584df84f7c29560d2f03628337a137f14ad0644831b40d8b03b102a8828e41e4904c98a3981a6c2806145b09908517c2af2031709ed84c0c27ba13f709fc84fd40cea0671026480dfc06d61639037a81be41b020d4d06658339c0d8a07bf03d182b342ca6085f0658833f4141e09b304de8208426ee164500718136c172e014b009c81cde03f208028264c2c6c28e6031702648355c1a920d4d066282b342ca602dd01d88283c1e4a14b9026d852c40aa602030363c120c137e0caa8101c3314138e0593079581efc0b7e05a901ea820040e6e080b01f68356426f2020303f0804e401c60cf88264c51cc062e06c706b383574159a16530507826ec135e09b304de81324189303b5056341326198e0cad09bb8136c1ace0acd06ae831fc18420d2505e2851cc1e4a055302c9816fc0b4a05a902dc82eec07e60c450080813240b1f135502c785852188b001f0603c4c3c17bb130b018c42eee07b203d501e7835a41abe09d10498852bc0f2b14df048b41b1e161e0b4d0a3980c5c0f2a0d81066a82eec137a0a0b050882174158206c685ddc3604076202dd05dd82b041b4203d5079580fdc0aa205bf0678816542c72056b04988362a17770d8101d880b7428e60a0b04d9854d410be093106c580f3c1e5603f702a8816fc19e2059503da815cc0ad6080b068281f841b4107958a3980c5c16ee0acd0b298283c137609af04d9826f40f2a03bb0563c2a24150a14dd045ec530c295d0795858f82c04162e0b89058282c441e4a08bd059b858541006080103ca82cbc158e0ccb06588155419ce0cfd09bb8164c0b4a16448563c2cac16c60b6f016e8085c16be0b2305a082bfc17220b5905a882e0c16620b6d05a482d0c2a6a0553059e8217c16f20f2b051c824c40dd203d901ea80f3c29ba14df0a6d8538416ba0ccd058582da4171a0b8705aa82dfc164e04db04dac2dcc15d908bd816e826d41a5a0c2905e48321c19960cb1026d84de40aaa08bd02c941556146e05550673426d605ba153502a98217c0b260f2b0b8b824c4079e0ccd05e58322c19660c2d026d84de4117b0f0909ad8310a062f0c55063082f7418ca1475045e85344062e09b504aac2b1c1415031785ee8315418c208bd06298301c17760c450ad1855e428ea069b0a0184f7c0ce20c49033a84fd427f2066f0ace8316418ca14d1018b82b342ca60a0f04dd826bc136609bd026d825541e3209fb0a61829361e2e0a8a84aac3194159a0c63062b8317c05ba14d106298311418aa0c5b0a9a80dac0762085f04aa83c940aa60a4d07958190c0cb60c6703ea83cbe13a20f2d8510852ba1e5705930794c16fc07ed0a4d86298311407b203d501e78319c13a214af052683c9e29be090e8792c2a141e471591054543c2605ba05b507848314605260c4f89878007a188705bf02d48248e07da058f8101804ea062f0c5305dd8301c188a0bdd0a0184f7c26061321062a8568c18c208bd018b8163c137a0827842e8209c10b1058f86248313c18c60c5f032d8316417760c07063283c6418ce04d500f883c841e2a03d509bc8315c05ba0c510621831541246037f01b08216410be09b3040b80a4c053203eb013e858840c4e0223016a818540c26013b015d84f340b1e056909aa8091408a204328790c4de4055602b1062ec04ec180b135701064248e18b20c5f05dd8301c18ca0f19063380f5418c60c4f032d8312429a20f1d04b3830140b260595051a815ac0ade0a87062e8248c122609110a4c8261a180b0c4f062482eec1809) (ReplayFast.packedGroup 3 0xf178071815cc2c2d0cdf856c851cc162e0643032d80e24166e161504018200416be074703d1819ac19be0d75066a832ec1b420cf1068284ddc007e07e7067ec4d2419f700e304df4337e286e07470a008337c0d220cf9036282e5a19f30c27001f8304219bf07a30597850dc0e8e0b6f058f85004166213d909fb84fe427ea0675058d82c3c16020c9d04378331c195a0ce3067d84ddc269201f98071807e4137f0aed0081421be171a09bf05a38085c298a0d770437854dc29220a88864ec332c19620ce7067e8145c26ee164500fc82bb60296013884dfc2d0416e60b23059582d3415fe0b9305ac82d4417060b6d05a482e24168603b10a9a82d8c1e4a0b3d042f8154c126206e905bc828e416ba))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xd7b09ef854d40cde13f909fa819c410be0ccf04a8824c41b0a0cff0b0a819141b2a0f2f0153433fe196a0d7b0619833ac0aa213490798833fc0f46151d037d43cc626ee) (ReplayFast.packedGroup 0 0x797c30cc1ac2))))
def a14 : List (Nat × Nat) := [(252,0x5f82b815006e03400e006e03001780a404800e), (257,0x10007c03a41cc0e407003201820bc05802b814c0a4050026411008003c81d00dc06803081700b0050027812007000e), (395,0x7003301780a004e02600f807002400e0030010), (612,0x1f00f107003501a00cc06082f014009c04001f00f207002400e0030010), (682,0x1fa0f506a01e40ea054), (711,0x25c10006082d41600ae05002640dc030017809404200e), (818,0xc904c8240112010), (819,0x648264112010), (821,0x1e20ef06702b80fc06f), (866,0x4001fa0f807603901c00d406602f016809c049022810c08403e01e40c204d), (867,0x1e20e906401e40d2048), (923,0x10006082f01600a002000fc06e02f), (970,0x7a83cc1bc0d806b831812c056), (1043,0x3a01aa0d00648318110048), (1079,0xf807a03b01c00dc06d83501a60d0066032c1900c704001fa0f807783b01cc0e407003501a00ce066032418c0c205f82f01720b40570278138099049022811008403f01f00f206e030815409a048), (1118,0x3ec1e40ef07303901840a2), (1169,0xb004b81c00c105702000dc06102e01600a004101800bc05400e), (1194,0x7e83e41e20ec0740340160070), (1242,0x8003fc1fc0fd07e03ec1f40f807a03c01de0ee07603ac1d40e9074039c1cc0e5072038c1c40e006e036c1b40d906b83501a60d0066032c1940c8063831006e), (1247,0x5702a00dc06801f00e006002f014809804800e), (1258,0x4c8244112048), (1318,0x4001fa0fa076035417807c), (1379,0x4001fa0ef07603981c80dc06102f014407c), (1398,0x9482b80dc03e01800bc04c00e), (1483,0x198092045021810804c), (1501,0x7a83c41de0e607203301920c60610288132096030817c09e04c), (1518,0x15406a01d00b805802a8110012005), (1538,0xa0030010004101f00e006002b), (1539,0xaa03500e805c02c0154012005), (1567,0xfc045021810807c), (1569,0x5e41c00c105702000dc06102e01600a004101800bc05400e), (1570,0xaa035011007402e01600aa04802100880300120080028012006), (1572,0x10007e83bc1d80e607203081780a203e01840ba055), (1575,0x22009004502100880300120080028012006), (1576,0x14c06602200d805c028013409004201100600240100060028012006), (1577,0x7e83e01e20ec07003501a00ce06603241820bc0500270132092047821810807c03c81c00c204f), (1578,0x1c00d006782c014009104502200c0010), (1579,0xf807002000f207403401840b805802b814009e038), (1580,0x8003041780b8058028008203f), (1581,0xaa035011007402e01600aa048021009c0440180090040014009), (1582,0xa004b81800ae04001b808203e01c00c005e00e), (1583,0x3c419e0c80608264090010), (1584,0x10007e83a81cc0e407003501a00cf06603081780b0051028013809104401f00c2010), (1585,0x17e07f02000fe07903701840ae03e), (1586,0x17907f02000fe07903701840ae03e), (1587,0xa20480218108010), (1600,0x480218108010), (1614,0xd406082fc16c0b405702a00fc06e034015007000e), (1647,0x1f00cc06401f00f107783b01cc0e407003501a00ce06603241840c105e02a014009c04c824411e08804202040f80790340184090038), (1660,0xce057024c11e00f), (1661,0x5702a00dc06801f00e006e03001780a404800e), (1662,0x5702a00dc06801f00e006e03501800bc05200e), (1663,0x7c03801a80c105a02a014009c04c825811008403c81a00c005802b80e005e018), (1924,0xbc83801980ae054022010006c03401840b8058027813409004202080e005e02901100600240100070030014006), (1931,0xf805401e40e806802c015c07003701800bc052024), (1936,0x29a0c005702000dc04101f00e005e00e), (1937,0x8003f41e80ec07003741a80cc05e02700f805c), (1938,0x4001fa0f407603801a80cc05e02700f805c), (1939,0x7b03d41e60de06b831812c056), (1940,0xbc838010006102f01700b0050), (1941,0x7c038010007903a01a00c205e02e01600a0038), (1942,0x7e83d41d40e6072030816a0a2), (1943,0x2000fd07c03c41de0e607203801a80d006603241840c105e02c01500a20500270132091047822811008404081f00f20680300120070018), (1944,0x7c02a00f207403401600ae03801b80bc052024)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x82181da851d40d3614030a2f855e40296031709ee819bc27f213f5033a819c4152209bd05088217410b20a0304a8824c4051f028f06b58356c19920d770a9a813641e15028f836282b84190602dd0785820842a6a0d1306658360c179201f1078e8184c051e062b831580af219070d0f0663835a41abe137900f8815ac18ff061305e3c188c0c4e0c5c8548c55e40ce213f509fc819bc27ba03b50a3a81a6c2806145f00a580c5c16ee0a9105088217410b20a0304a8824c4188206c5057082f1c17920d1306658360c18ab01f10aa6431061a220cc906bb835b409b20c2d80f8830a60ad60c2581e885532178f06c5057083c341a1e0cc706b48357c03e20c1c8570c135c0cd50a9185b7855e40ce20b23033a82c0427ea0b0f09fc82d0427ee0b1b033784f74260613d90a3a81a6c2806145b099082d3417220b3905ac82d4417060b31058b82db416920b89058282c44168609bb04d982814163e0b75011b82ad41a3a0d7506c08359c19aa036b0a9a80ec4042e02dd05af82cf410be0b63078e824c4171a0b5d06c582004079e055102a982d9c07ee0b29067882dec0b7e059502ba815cc16fe0b2d0682804ac0f3a06b703b981e341612075d03af81fbc152215f5059282ccc170e0b550570408de178e0d6b06898332c1b0604d501ea807c4046e0bc90309855340c4e03eb0b1042f261b06056b02b7835e41262037f8489856ac1221023786658344c03e204d5079083c541962137706ae80b74190e0bc90614834b41e3a029301bf8217c2c72023706738007c272216030610c087c04190bc781b5830841a220bc70612834a41ab60c830664832bc1aee137f0a9a80ec403e2085f0498835b40ad603d102ca816fc0b4a063902d8816e407e60613030b80834018e00c90269c134c099a136509c780404188a001f0985815040a9a02330a8f80c86274e03208610c0dac17960d0f0663835a409aa03d500f88303412620d5f060ec15ac2a990c0d8b1c81be42a3a0ce285e5c0dac2a6a03b1016e8217c1262080102a881b1407ee05bf02ca828dc0ad6057502b98347c19ae0cf3068381e740f1a078f056cc07cc0feb075b03fa428de199a0d8d078e834520d8b03d501e783632076b1475034d8500c28be15790a008052c062e0a0b0507826ec135e09b304de80ed4290a0c1d0a4384f741a5e0d2b06938350c10be036b01d881b1405ba09310792828dc18ae0d3281dac51d40d36140309908517c2af2140101da82b64178b0c2b064484f7a15b31401061f82eec27be0ad9064242eee181a1421061182b1c0762096a856cc0dac28020c3f05cb84f7c076206c5016e83c94146e0f2b01ea80f3c193e0c8d04ee824c418d6161b0b1c40ed6280213db09ec84c0c0cde13f709fc84fd40cea067101da834741aea0d8106b38335405ba036b0a9a80ec41e3a085f06d0824c413a20d8b0400852bc079e055101fb833c40b7e059502ba815cc1a0a03bb83ce831d2076b0ac701da835741ad603bb016e83c9412d605550a478523410120ab781b08315a10130d7904988245a076b0ac7040480ed41a1e0d5b0692837641a120bab058382b14195a137f063f83084178a036b07928154c1776059302df816940b7203f306228031c0192010106fc84d2c13ff0a2b04fec28340b99080981b5854d40762085f0792824c40aa6059302d2816c40b720801068882f1c184a0d29064183324195e137f06228581402020ce509b282884041a14af00f8827441aed080181b58164c0b7205a501d880b742e2e0f2b01e782f2c19160cb30616833341a2a0c4509bb83c240f7f136900804052e062e014b064a82f44186e0d3b06a982ff41b320d6306c78365c1afa15a30a38855e40d3603b10ace8517c2642140309ef84fe40cea06710404819740cb60f250b0a820042b8e055303df854d414720cb7042e8528c0907048304e44202619a20d3b05e8830dc192a13df09818358c1b1e0d71016e835f407620d9701b5836641aa60d390649807f41e4a0ab706cd8135407aa03f702058105c083205bf015e80aec04fa09fd00fc821742a6a158309b184d6c06da013b0680807c403f607a30404427f60b26059502a0815340ad6056904e2c10cc0489020584ff8528413f901fd86b18363c05ba0d7d01d88365c06d60d53069d8571c0aa61535042f8217412620d8701e783cac03f3048304e2832da029703170a398052c1b220d5505ff82f5418760d65064c835fc1a7e0d9d04ea855e40d36159d01d885344159a16530a01835cc1e4a0a0f04dd826cc137a13df016e832e42a6a130309fc819d40ce2085f066982544126204db09bb83624079e01fd01fb856cc040a161504018200419de07a309a4807e41a0501fd865c8334c26ee0bff04ea835fc192e0c3905e9834f4080e040b020d8132419de07b50b0a828dc101601fd06228199e0276055d89aa804020993041b02038157426920c4500804052e062e04c9062a8199c062e04c9062a82b6428e60c4100a54315615b2147306ab835241aa20d4d0a688594c0cb603b10507820041e4a14b903df852c4138f09c70241832aa18830c41060082fec29a2064305078314e13b60c028620c55e40d36140103398517c28060a0f04ed824540c860c54848ac351c18820c9f09ef4052e15fe04c9056c82e4c28e60b5905a882e0c062e0b31058b82db416920b89058282c4416860b7705a68314c18020bf305fd82fdc17ea14d10b298190c0cb6038901d88085c141e09bb04d9826f4171a0c03059b8585410060b5f05b183c94163e0be305b78277413be0aa703f381f8415460aa5059582f9c0aa60a39059182f9416e60b69059982cbc17d20b8705bf84d2416f214df0a7084ddc01c60f3105aa82c9c163201030b0b82d6c17f2014b0498858a40272091504198210c007e06db059f82cf416060cdf858682b8a18a704c9056c851cc062e0b0505bb855e40d36145f0a018282c141e09bb04d7826cc137a0cdf060e84f741a560d430629834da19bf1401056c851cc16220cdf06c9832441e5d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc878a00827ec295213df0a0d8308e19f20690830cc5004122a04d7050180b7407aa036b01d880fdc0c6205bf020c8105c08260c3f042e821642a6a023504988527c276a14b507858560c2d760a9109ef819fc26c6136d098c84e740ad6142109828302c182a02bb01068081c0b2e061904b58090c03ce133b0064815042d120a8683c0c5004140602dd01ea80dac076203f702df8106428ea09b304de828142a6a0f2b02ca815440aa6056b02b682a441262085f04198308c0cfe02bb026a81e0427be0c838a05850340df107818a1c850ec18da0c6f03a981dcc0f0216388611c500418460cf9001f830be18d613de8611c50040d2202bb0a19813542c720cbc8548c30bc191a13de8501c308c172d) (ReplayFast.packedGroup 0 0x186609ae06190a5e8321c0cfe1575015d820cc1521))))
def a15 : List (Nat × Nat) := [(165,0x3e01c00d406803301820bc05002700f807002400e0030010), (252,0x1e00e906481e40e0069), (254,0x7c03d41e00e006a03401980c604c8220108080038013c090038), (258,0x1fc0f0077833815c06e), (283,0x1fc0f807203801a80d006703301920c6061030015c0a8053028013c09c04c825812408804202000f206803081200700180080038018006), (327,0x7f03c41de0e006b035019c0cc064831818a0c206002b813c09904b0210100079030816007000e), (400,0x15406a01ec0b805b02c0154088014), (447,0x3f81ec0e006c035c19c0c604f02580bc056), (474,0x4001f00f107003501a00ce06603241780a004e024411008003e01e40e006102400e0030010), (477,0x7b03cc16e0b5053026412c036), (577,0x7c03c01d20e607202a00f2029), (612,0x16107a835015008803401700b0055024010807003501800a40440180090040014006), (617,0x2a812806a02a011007f03d81e40de06802e01600aa04d024010808203d01c00c005e02901100780380180090040014006), (686,0x9402a00d003801800ac052008), (780,0x5381fc0f807783b01d00e006a034019c0cc06483081800bc04e026412208f045022010c08404001fc0f807903081780aa050027812007000c), (789,0xbf83380dc05e028013c09400e), (819,0x12e09402b815006e03400f807003001780a401c008), (866,0xfe06b01840be04f), (960,0x2020f807883a41c00d406803381980c906102f01540a4050026412208f044021810808003f81e40c20550278120070018), (991,0x9402a00da06801c00c0052008), (1018,0xfe06002fc16e0b505982b813c03e), (1024,0x7c03801ac0d4066030015c0a804402000f207403401840aa04f02681200700180080038018006), (1028,0xde06a03481920c604c82580ac054), (1040,0x3e01e20e006a034019c0cc06482f014009c048822010e08003e01e40e006102400e0030010), (1162,0xfe045021810807e), (1250,0x3180e406a03301900ac0480238108044006), (1251,0x7c03a41cc0e406402a00f2048), (1278,0x15f812408a0420048014004), (1279,0x5a804e024811408400e0048014004), (1281,0xcc045021810804c), (1307,0x1fc0e006b030015c08003081700b0056028013c07000e), (1352,0x1ac0c20450218108056), (1371,0x7c038010007903a01a00c205c02b814009e038), (1388,0x1fc0c005f82dc16a0b3057027808202f), (1392,0x1e20ef06702b80de04f), (1501,0x8003f41de0ec07303901c00d4066030817809c04981f00c2055), (1506,0x1a80c20450218108054), (1507,0x5fc1800ae04001b808203e01c00c005e00e), (1508,0xfe070035019c0c9063027813209603c81dc0bc054), (1509,0xfe07c03901c00d406803301920c6061030015c0a80530278132096044021010007903401840aa04f02681200700180080038018006), (1542,0xd806a033014009c04c82581240880420154098018), (1550,0x7f03e010007f03c81b80d005e02c015c07c038), (1552,0x94830010004101f00f0070030), (1553,0x33815c09e049823c114086), (1554,0xfe07c02000fe07903b01b80d006102c015c07c038), (1556,0x7f03e010007f03c81b80d006102c015c07c038), (1558,0xfe07c02000fe07903701a00c205802b810407002f), (1559,0x30815c092045021810802e), (1568,0x1fc0f8077835819c0c005702000f2068030816009c038), (1577,0x1e20ef06782400fc010), (1578,0xfe07c02000fe07903b01b80d005e02c010407002f), (1599,0x1fc0c005702000fe076037017808203e01c00c005e00e), (1601,0x1b00a004c824c110018), (1603,0x1fc0ef07303381840ae047821810806e), (1647,0x8003fc1fc0fd07e03ec1f40f807b83d01e00ef07703b01d60ea07483a01ce0e607283901c60e2070037c1b80db06d03641ae0d406983401980c80638310016)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x154d02698185a13c30bfb05fb80dac17e603b106008534417de0be105f58283c1e4a09d304f08154c295e0be502c98288403e205b105f381d9e2722020c81dac0cec029603170a3a855e40d3605470a00819cc0d02145f0a01830fc140603b5050582844156a09e304458245410ba08590a42824c418c20c0b0548854d40ad6149f0ace8305418660c1101e884de418fd03b58abc8500428ea069b0a0180cec0ce60c3f00a580c5c137609b304de80ed4156a0a0503b38254417820c138a428521c10bd0bc18abc850040d36140303398280c1816036b0a9a80d6e06b60cad06c241d9e2af21401033981a6c280609150501830fc28be067902a38140c290a1309063b82f04183214870a448342c1a5e0d370661832a4195a076701d884de409aa01f10699822640ad603d104c481654291a149702d2816c40b720a8701068154c181f136500818040401ca0c448281c55e428020c0b05db8140a181715790a00830ac1912159c85dbc151c18c215790a0081a6c2806067305018516c2a6a03b1065682a440ad6059502d2816c40b720bb70ace850ec260e0bbd0604831e418e60c69063584dfc041a136509c88040c02020c6d00728038c188a0c6f02a981e740ee50bb78a058503c260a0bb706058306c182a0c11060784de4041a136509c88040c02020c1303b7803940aa60c448656c24c419570829042f431862af21401057d8567418e601f1063542bee182a01f1060840ed6137a09b304d7855e428021475034d8500c0ce60a03061f8517c141e09e304ed8274c111603b504a88217c290a1535057d40ed62af21401033981a6c28060915061f8151c0ece03b5057dc35ec19120c6083b3c52141a160d3706618217c03e209310614834ca076b15790a0081a6c2806067305018151c2a6a085f049882a44076a05038648830cc2b3903b58abc850040ce6069b0a01824540ad60c3f063080f4418e60c55063540cee0296031701da82fac17c20bef05ed82ed418020bf305fd82fdc17ea14d1016e80dac0762009309ef84c0406760ab5060180f5407ee05bf031881cac137a003b02818300c17de0bb505ed82f8427be0bf5026b81d9c297a090d05f482414126206d7042b829f627d206f88486c07ac007b056d0309400ee17f60bf3016e80f5407ee041705d982fb417be0bd905f582f941e3a0c4d001d800f426da136b09c984e3c121316350aa341d9e1806085d042c84fa427d6093105fc815ac0b2e061302a88154c03d60be703b782fa40ece15ac839fc4fac27ce14608395c164c0b2a055102a9815b417ce0be901ecc1e742b59033b81da82fbc176a0bdb05f080c5c0296009309ef82fec17e60bf701d882d8c06d60b5f05fa80b74042e0c010a6882d3417220b5905b682d2416ee0f2502a982de40e7e0be501ef82c0c07b20a0b0ac7851bc15c20be305b980cec297a072b0482c55dc17f1072b8a5e82c7c16e20be5059182fbc176a0bdb05f084f7c18020beb057f82ce416a20b83059882c5c17120b05058882d0c12620833042b82cfc27d20819040d82c2c0de606f900cf82b1c1676076903b581e74121a0905036d823fc12120a7d059382ca4165e0be9039582d6c16d20b0d05aa82dfc170e01e9058d82ccc15f5033b898082fec17e60bf701d880dac17ea02dd05d982fb417be0bd9042e821641036093105fc80f3c07ee0f2b020b81064083605bf0238811bc2d76032302cb809f40616033b0a998323e007602ba81ecc154c17f6036b05da82f6c17de0be105f5826ec135e09b304de82f8c0b260f2b02d6816ac07b203d501e78300c17f209310618858e4144206d7036781b6c295e0be90a9b8274401c601e90558c2ac4191b057700be430c617c60beb05f38067c269213910a7f41cfe17f6146905058283c137a09dd079581a4e07aa0c0281efc2fd4176a0be5001f81a4a01270bfb05f982fdc0762036b05fa80b74180214d105d982ed417b20beb098184f5c2bf203df055a8300c07aa03f7020c810740b7e0631061881cfc1062083709fe82fe40ad60595019f826f4008a0c8d05084011609ae1575030984d0403e201eb00228024c011d073f861882fec17e60bf701d882fd405ba036b060180f5407ee063102df84f5c17de0beb06138217410b215350498852dc17f2056b039f8323628d20be5078e8012c191701f1030941cfe18060bf505088518409ae0f0b030981cfc03d6165f05f4430c617f60bf305fb80ec417ea02dd01b58300c07aa03f702df84f5c17de0beb09fc8309c10ba15350a5b830c428d20be5001f83c7218630a11026b83c2c0e8707430a304309e17ee0bf305f7826cc137a153502ca8217c0ad60bcd849882fe207bf13d7098182fec17e60bf701d880dac17ea02dd06008534417660bed05ef82f6417d60f2502a980f7c1062083705fc80f3c1e5603f704de8101c08260417020c8106c0b7e0a0b0ac7831140b2e13730a37851a415c213bd02b382f8c17ca02bb0161811c404fa1533098e84d2c046601050149804b40c33136d010640f7e17ee055305fd82fcc0762036b016e82fbc2b8e1535042f82174126209bd062b82fe2076b014b018b851d42af2069b0a008517c280603b506c98324418660d37068b835841af60d6f09ef84c0c27f2067503388333c0c320ab506ca8135403e203df0508820861e1a085c81efc36541af60d61069b826cc137a1535042f8254412620d8502b580f7c2a990619869b835841ade0d7b066783c3c196a1379069a8323c18620bcd06488364c14160a0f04d7826cc137a0ae10563854d4077e085f0792825440aa6059302d2816a40b720c450b028040419d613550510804ec295e01f104e883652076b1475034d8500c28b6144d09908517c2af2140100a580c5c076a0821030c8309c190a0d2b09ef4186628020a03061f82ad4122a03d5016e81864290a148706978217c10ba036b01d8824c4137a03f70699816fc0f03056b02ca4186628020bc50a008280c05ba0c3f055a8245407aa147501b580ec407ee041903c0818641421) (ReplayFast.packedGroup 3 0x6830df9052082b14142a0b0702c282eac182e0d090a118369429de0db103918377429da0309098a84c44068100eb898082fac17c6137f05d982ed417da0bdf05ed82f6412620cad09f481cfc0de606f900cf8511c0f3a06cf036d82fa4284a01eb02b684cd40412020d00be8031c0192138f00758551a1123137f00f88083426ca0103008080394003d0687860182fac13760be309bf826f413660bfb05fb80dac17e603b105d982ed417da0bdf05ed82f6417de0be109ef854d42606082d06568309c17f205bf02d2818e40b6205b902b580f4407ee03f3016e8031c019204d305f281a1c112a08910a4a826240d9616190393c1c9c182314ed008184d2c003d04d389bf807c4041a))
def a16 : List (Nat × Nat) := [(29,0xe0066030015c09004001fc0b805802780e0020004), (30,0x17e07f02000fe079037017807c037), (34,0x17e0a703f81de0c704b023810007f03b01780ae05002781040300170090040014006), (73,0x3e01e20e006a034019c0cc064830017809c04c824011008704001f00f207002400e0030010), (117,0x50026c0f8076035c1a00cf06483001780b005782a014009c04c824011008504001fc0f206102400e0030010), (413,0x7c03c41c00d406803381980c905e028013808804001f00f207002400e0030010), (416,0x33116a8b5215609403b81ac0c205f02dc1600af054028813c09c049024011408603b01a00b005702a810807403801700a404401e00e004802000a), (429,0x70034019e0c9062026411007903001640aa048), (474,0x7c03c41c00d406803301920bc050027012208804001f00f207002400e0030010), (492,0x3d01780b705a826410a034), (495,0x19c0ae048023c10c010), (617,0x2fc1540a004a01fc0f806a030015008804001fc0f207603401780b805802a813409004202080e005e02901100780380180090040014006), (641,0x1f00e407003501a00cf06603241840c005e02c01500a004c824411008003f81e40d005802400e0030010), (780,0xa0030010006d02080f8070030), (835,0x1fc0f807883b81d20e006a034019e0cc0648300132090044021010007902400e0030010), (841,0x1fc090030817c09e010), (915,0x2500af054029c110087034012008403801800a40440180090040014006), (917,0x2f00f805e026412008504001fc0f206802c0154070010), (927,0x1d80c505e02c0154085), (929,0x7783b01780b0057829011e08c), (947,0xa0030010004101f00e006a030), (960,0x17807c02000fe07903401600ae038), (1040,0xfe07783a01a80d006703301920c606102b8110084037015409a048), (1096,0xa004a01800a804402000fe068024010808203801780a40440180090040014004), (1154,0xe606b033818e0c2048021809e010), (1156,0x14c06601b00c2050027813408403a0110078038012006002800c004), (1158,0x17e07f02000fe0790370178082037), (1264,0x8003e01e20e607203801a80d006783301800bc058027012008003f81f00f207003400e0060010), (1342,0x6c031414009904b022010a018), (1368,0x26c10007f83e81dc0de05b01f80f203e01c00dc04c016), (1405,0xc0057024c0fe03f), (1499,0x3e01c80d4068033c1980c906103001780b0054028013209104402000fe07903401840b005502400e0030010), (1504,0xe407003501a00cf06603241840b0050026412208803c8164090010), (1510,0x1b20c904c82400ac010), (1541,0x1a80d006783081600a004882200a8010), (1543,0x2a812806a02a011007403401700b0055024010807a03801800bc05202200c004802000a), (1544,0x9402a0110068024010807003001480980440180090040014006), (1545,0x1b00d0064830c110048), (1560,0x4d01f00d806002d01500a004c824011007402a80e0030010), (1584,0x68033c1840c005802b814009104401fc07e010), (1605,0x17e07f02000fe076037017808202f), (1606,0x13607b82d80f203e01c00dc04c016), (1607,0x14e06701b80bc050027811805e007), (1621,0x6c035c1a00cf0648310110048), (1622,0x6b834019e0c90620264110048)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc69063581e8c26fe0c6f0a7c807a401c60aec83f7c335419760cf1068284ddc03e20cfc80fdc0efc127e15790a3981a6c2806089104de826ec19060c130a2f821bc2802086d03f7819cc0d02159d061f831a419220c6b05668283c13c6088d04458217c032201f100fd857ea03230c6b09bb8262406c20a91047181b5c0db60c6f02b68038c0272019100be4262618d61377061482a4411c606d70637815b401c605950487c16a4027108e3837c8237e11aa0916844ac237c11c60a848448c500428e61653042c84fe4187d07ef849f8304c137609af04d981fbc10d9086f8a00851cc0ce20c3f09ef82b342aaa0a0f03a3857ea10db09b304d78500428e6093f06098327c122a0da109fc84fd4159a085f037c8283c11ba0ac683f7c500409b20d7506c983354187e0cbb01ea81354007e137709fa81bd40f460d050345c07dc0ada06658071818a60c2605b58311804e209b3147305668283c09b20cc906358135c0b6a0ac6826cc51cc159a0a0f026c818a40c8b14a904fd418c613f614a70643418b6127e13f909fa8236c0df106298a3982b34141e0ac7026c816d613f608f70a6182a2a077f09d5033282fc201d7014b0075831f41a460bc3060f8343417e20d5706a4835441a9a14750abc81a6c29a2065b01b580ec42b3a140306a584f7c05ba066f09fc84fd40cea0671066284de41e3a0d59055a80a9c2a6e0a0b050782a24297214b104e8825ac291e148d0a578288429b60ce1055684e4403e6020d020980fdc079e038984878353a01d7014b018b82c4401d6038905f58196c17f5038981da82b0c162e0b0505bb851d42af2069b0a2f8500c141e09db0505826f416de09bb058f826cc135e03b504ee82c8c13a21401056182e4c06760b8d057f82ce416b20b5105c182cc416da0b4905c482d0c169a066b05b980e241b260c910619834dc1a2e0d6106bd835bc199e0cb5056384f7c295e1535010b800fc077e096b0a498523c291a13f709fc84fd4167a0b0105b183c94170e0b5505b482c6c1682085f05878154c144214e10a6d8254412620b790595833ac164e0b7f055682d7c16ba0d8509a4807cc1e620b330266c2cb415c5038985b782c7c280203b5019d82ce41662065b01c48342c18e60d0f0689830541a3a0d110652832fc16be14af0563854d4076213df001f829ac12d6148d0792819bc27ee13f909fa82c040aa60a210a708536c1636085f05878336c155a093109a4834541e620b2d067a821bc0f1d03b5819d836540cb60d1e819dc190c0c8a0d168075c052c062e033b01da8300401d6029580458091e156a184a8045c1a1417f20bfb05fb80dac180214d105f982ecc176a0bed05ef82f6c17b20bef05f082fac1806056b01e881a1c0ba213730a2a8514428de146905f182f9408e2046f00f88091c2602029502cb815440a82055305f3856b40f3a0be90071816d40c4e02270309805f4099a008b0a99416d603e203d1010480834018e00c909ab84e3c068a04cd0a998547c0116030900be80d3e069e034281a2c184c027f0623009f40a5626020c0305f5807c417f60bf701b582fcc07620bb305f682f7c17b205bf031c816c40b6a05b901f98184c0c2e020d006380324099a136d09b584e3c27220be703578198c1036029509d482e9c2a3e007502a080c62048f01f101e8815ac0d0a036b01d884f7c2606082d042e854d4046a14b504368165c0a82062902098189c0446035301fb80fcc0c2602dd006380324099a15e30212810cc048e0345019f80c240daa008f0a8f8038c269e01410021c1a2c00850629841684c0c03e203d101d880824041a00c7006484db426ae136b09c7818a4099a04d50a8f810cc266a03090123825ac068a0a8703168174e0ba606168314c4c0c0762061303188188c0c5203f7009d80b740fdd086d80f880f44076205bf031c816c40b6a05bb01fb80fcc0c260617010680b74018e00c9026684db426d6138f014a84ea4047a151f0123821260616034482e8c300c17f6036b05f980ec417660bb505f682f7c17b60bd905f782f8417d61663050882f9413c609d309bc807c40c26063103118189c0c52063901fb80fcc041a0597016e8031c0192136d09ab84dac271e054102a6804ec027e131709df81fbc27be13010aa3854cc0ba20281029241fbe105a068b042e8010c046a158b0af181c8e050202948343c300c17f603d102b582fdc06d603b105d982fb417be0bd905f5816540b7e05a5031c816c40b7203f30063803240d0e146f0a3482f8c17ca0891097c8134a0d0f0c030b318284417ca09e3061641a16126215928075c0ed417f60bf701b582fcc07620c010a6882ed417b60bef05f08052c17d6033b018b826ec135e09b304de82f8c26fe00eb0a2a8512428a2146905048281c17ca0f2502a98164c0b4a05b103438040427be130101a084d942692020d05f3807a40d5e0be9033181e74109e06f28080c2fdc0aa6059302dc816c40b4a0beb05f184dfc29a20bb305da82fb417be0bdb05ec82fbc17c213030416831142c0a14ed008082f9c01d200e309b284d2c14420be9010682244295e165f03f784ee414da09cf0342822142ac5068784dd82f8c137a0bb305f682f7c17b20beb060181a1c260208908075c0ed4180214d1019d803ac03cf0ab500cd403ae029603b505f5826ec17c6137f04de826cc135e0bfb05fb80dac17e603b106008534417660bed05ef82f6406760317060182784140a0687098084f5c0e5605bf02d2816b40b6205bb044882f9401d60bf902b580f4407ee03f3016e8031c0192034109b284d24041a0be700f58079c0d5e0be9042481a360f3a06f281a0c2f8c17660bed05ef82f6405070103008084c4c003d01e785ef82f8417b20bdb05da82ecc1be20a130515837ec157e0adb05f282fcc17da0bef00f3807ac03ea0be901a08507c283a068d05d7822540e9e0d090a658369410da0db101418377206830bd905ed82ed417660df10509828ac17f20be505f182fbc17da0deb05df82dac0d320bdf05f082abc0681) (ReplayFast.packedGroup 3 0x3dac4f7c260208150358823ac0df206f301b5850d40f6a072b040182f9c0b4a137f09a480d0209b30c010a6882b3428e60a0f0b29826bc077e093f060982f8413660ac7047b82a2c298614af05358300c137a06cb037c81bd411ba07a3042f82fa4105a083105fa8136417f204d70a9381f8606c20c2880fdc51cc077e093f06098320c2af2069b0a008517c2806086f0448826ec137a01fb05608283c13be09db04058200c2c2a143703f381f841e320d0506ba8335419760cf10071800fc26ee134904df4202e158214010a398320c10160f1906ba83354187e0cbb001f84ddc27ea1639037a833c40f46134906828262603d20cfa8405c50040cde1437033d84f7c1016))
def a17 : List (Nat × Nat) := [(33,0x10e067821c09c01e008003c014006), (69,0x7f03e01e20e807003501a00cf06603241800bc04e026412008804001f00f207002400e0030010), (117,0xf807883801a80d006602f014009c04401f00f207002400e0030010), (128,0x2000ff07e83e01ea0f107703981c80d406783241800aa0540270132090044021c10007903401700b004801c00bc030010), (159,0xbf82b80dc03e01800bc054026), (200,0x3f81f00de06c035418c0c506102b81460a004c822811008604202000fe07903701a00c203e01c00a403000e), (243,0x7f83f41e20ec068033c160070), (253,0x7c03c41c00d506803241820bc050027013209104001f00f207002400e0030010), (291,0x3fc1fa0f1074034019e070), (321,0x9402a0110068024010807003001480900440180090040014004), (330,0x7e83e01e20e807003501a00cf06603241800bc04e026412008804001f00f207002400e0030010), (413,0xe006002040fe079), (416,0x9402a012008803401200700300120060020004), (418,0x7f02b810007f03b01b80bc03e01800bc054026), (423,0x9b83580ec05e02c015c0a4016), (452,0x7b03781a40c806302580ac048), (474,0xfe0700300102079), (479,0x4c8224090010), (614,0x8003fc1fc0fd07e03ec1f40f807b83d01e00ef07703b01d60ea07483a01ce0e607283901c60e2070037c1b80da06c835c1a80d306803301960c80638310036), (620,0xf807883541a00c906082f014009f04c824010e08003e01e40e006102400e0030010), (730,0xbf82b80dc03e01800bc04c00e), (744,0x7f03e01e20ec07403801a00cf06603241800b0048022010007903b01c00d205e02a8120070010), (745,0x17e07f03ec10007f03b01780b603e), (788,0x7f02b810007f03b01b80bc03e01800bc04c00e), (790,0x3541a00c9050026411e0880438154090018), (792,0xfe077839819c0ae047821810806e), (802,0x3f81de0e606702b814606e), (818,0xfe05702000fe076037017807c03701800bc05200e), (834,0x74035c1a00cf0648264110048), (835,0x3f81f00f107603a01c00d4068033c1920c0048022010007903801a00ae04d02400e0030010), (837,0x7f02b810007f03c81b80bc03701800bc05200e), (838,0x6c02dc16a0a004c8250110018), (913,0x14c06601b00d605c02d813408800c), (986,0x4001f00f406c03541a40c906103041780b0054028814009f04c824812008a044021810007f03c81a00c204801c00a4030010), (1008,0x3f81f008003f81e40dc068030815c07c038), (1015,0x7e02d81680ae05401fc0f806e034010407000e), (1029,0x3fc1e20d806a83381840c105e02b81500a004e026412208f04402100f806e0340104070018), (1060,0x15606b01d80e605e02c015c0aa046), (1078,0x3f81e20ec07483541a00c906082f0140099047822010807e03e01c0090018), (1079,0x1e20ec06803081820bc057828012409104782100f8070), (1096,0x7883a01b00d0064830411e08804201f00e0048), (1098,0x8003f41d80d506282f00f8055), (1135,0xde06c035c1aa0c6062825812a056), (1137,0x6f03601ae0d5063031414009904b02200ac018), (1159,0xbc82b80dc03e01800bc04c00e), (1220,0x5702a00dc06802080e006e03001780a404800e)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d580548023a041309b304dd824fc1086071280aac300c18020bb305da82f7c17b20be105f581b2c0da206d3036a82fa417f2056d00f580d8407a20aad0aa6818e40b5a05b102dd8185c02fe0209010680d0c2782138d09e98031c0192139109d3804640b0e015504ed817520e270be309eb8300429a20bb505f0858e40df206f50b0c82f9c11c208dd03ec84d24150a0a87039081c4c1412090b8a30820ce28f614c90b3b41cee13760be304d9826bc27ae0c010a6882ed417c203bf049f8304c190613f909fa8217c2c7206f904708237417ce0a85054384d24141209dd03898518426a6147b0a6481cec0d0706830a12419ee29a20c13055a8293414da0a6b00788563c10ae09d7033bc204c295d00f184d7826cc295d00e7818b80efc01d601fb049f8304c19060b050a3a855e40d3614010a2f8516c280600f10073830fc27be0ab5078c850e428760c730a7b82a2c14160a0f033b850dc2866067b09bf84e44137609df0635858e40dea07d9052682a840f16067f8071807a402a3013901118083201cf14010a3a82ce41722093f06098320c17060aff059882c5c16da0b4905c482c44168613db0337819cc27ee13f909fa819d40ce2062d078c82d3410b2085f0b1c81be40dea0b01059182d5c17ae0c3d064d835041a3a0d7506c98359c0b9e0cd50678826ec135e09b304de8205c165606b904708235411ba07d906f88085c05ba0dd509bc84e44163e0cbb05b782cec16120b7b05b28193c2692067f01b080f3c16ce074b05c6820cc041a0413010f816c4044a03ef0b0f8040c0b26059500b48031c019200e702a18153c0aea0a2503528298c21ca0abf086e82b6c1b620ba106d2833641a1218130864836e41b7a0dc10a118372c175e0dd100a8829e4142d083385aa82c3c16820b1b05b082d4416ee01f300f482cd4165a083305ba8283c11160b5d044782a3414aa0b87047ec2df415d5088f859682cd4161e0b1b05bf81e2c15f20aeb059282e1c0eca156a8445c2cb4166a0b55058782d0416360b6105298246c16fe078b0547825ec170e1425057a822160ec60b248419c2cb4166a0b0f058d8277c13a20b730a578293c16fe078b0a7381d94170e07f7859282bd20e97137900f882ab40e8f05b10106419fe1b160a530489403c628ea031701df81a6c2806145b0a2f855e4280200eb00fd82ce41722093f06098320c16a20b3105b682d2417120b0505a182ddc01e20b7105058284410b20857056f84fe4297a088b05018245427be0b4d0639832142aa60c91054580f54042e04d709bf84e4416ce0b730643819fc0e960747058082c840adf056f03a9c07ac0dc7090d0370c189c0419056f8a56850ec28720817059d824fc16c20aff058b82c4418de04cb035a81ae411ca08e1046a8237416560b0905ab82dec16aa0b6502cc81bd40ade07a9058f4166618de14ad0a1d850e40dc6059882b7c2cb4166a0b27058d82e3c17060b0f03c5815bc16fa0a5904198242c0daf0b3f0346c2d6c15f104cb837c81b840de500f18a3a80efc0d3614030a2d8513428be15790a00824fc18260c8305b682d24137609af04d9826f4110a067702a3819c4187e0a03048a84f7c151614ad0639831a4190a0c9109c884dfc07aa00f104218132c041a022702d882ab41522015f04708235411ba0a8704c38245c123206d70268c15bc14ad015f80cf81be40d1a06db0637815b42a76015f00bf4132e18e6143900f8807ac03ea0c6f03a981a34140a03eb847082374150900f181df8151c28ea069b0a01855e42802093f06418304c0ce213df064280b74042e091501ea831cc18d2137f09c884d2418f20c0905de84c1c28720c3f033f819dc289a0b5105c482c1416860b3d042f80fac041a021f0313816c4044a02d50b018040c155a1313000f84c2c15220833015d80b0413ca04d502658134404f60753044781ad402d2016309e58153c084e058b0078815b402f2014f030b81fdc28ee05d48447c067c0df2068d0519823fc18de08eb02dbc15442a7503eb8639831a426fe0c850a56850ec28720b1f049f82d8415fe0b170588807c403d601f50590831bc0ea604d7034681ad40d720b2b058480fac0dc20599836b854bc14b2079081f5c2dcc166a0b2d01ea82d9c164e0b1b058082d3416de0b8f059c82e4417060b31058781e2c0ade0b7d052c820cc11fa090b059f80aec16aa0b5b02db80b540b2a0599010380dac146a03eb05ab8223616f60b63057c41a360d1a019e8442c2dbc163e0b8f01df81a6c2806145b0a2f855e428020b3905c8824fc18260c8305b082d4417060aff059882c5c16da0b89058282c4416860b23053a819cc0d02159d061f82454160214390a1d84c1c177a0c09063c831cc18d20c9106358318416360b2709bf82ccc1516134909c880834043e05b10b018040c2626001f098584c3c01c60b09059d82cb418de0aad05ad82a4410520cad036b82d04161e1639037c8238c165608db04708235411ba097f044682214111e0b5705bd82d5412260b6505b382dd4168e0b4b057c815bc16f90aad81b081e021517143b0636828cc151306b503b7429d6127e0c13053a84fe427ea0a6f042f858e40df20d1d06ba8364c19aa0da106788235407aa137900f8813542722020d03138184c0ad6056f04898362a14eb140106418245427be14390a1d831cc18d20c850648831ac26fe03d5001f807c42c3604d50348858e40dea1437063681f642722020d0313824340c26056f03c5429be2802093f06098320c27b6066f09fc84fd410be06f9047082374140f0a8704f1c2774284a0a7704f0c29c4295d09dd8537829d4295d09db8a73851e4295e0a750a124261e292e098684e9c26cc135e1401049f8304c19060a05047b84f7c190e0c85026b8245211ef093f060984f6c27f213f5056381ed610be04d9846e81be203f703bf049f8304c1906147300fd82f84176a0c0105fd85344159a16530507826ec135e09b304de82f8c158e08f704ac82a2c298614af05358539414e20c030a12813640f69) (ReplayFast.packedGroup 3 0x26bc2d94150e0b6705be82774131601f50599816ec163a0be30c0880b1409ae14c3059782dcc295e14e7053982c9c170a0ae882ddc4e440ad603d101b084dfc2692020d0b578104c0c4e05b101128150c0a9e03ef03098185c155a01690063803242776138d0b44407d6176a0be100f8807d417ca157b0b1f855fc04130a710a12405e626060c0305fd82ecc17b20beb01df824fc18260c8304dd826bc136609bd05f184dfc0e7601550b1c81be40dea0be7035c81f642722134901048217c1062082d041b82fe417ea036101e8815ac155a02dd02df816940b5605b102dd80fbc2c3e010300b480834067e00c7006484e2c02f2))
def a18 : List (Nat × Nat) := [(115,0x1f00f107003401980c905e028013809104001f00f207002400e0030010), (120,0x3c81e20ea07483241840a2), (168,0x6002b810006e02080f807803801800bc04c00e), (170,0x7f03e01cc0e4061030013809904b824812008704001f00f206803080e0060010), (175,0xbc04d81f00d806b83001500a3050026412808803f81e40d006101f00e006a018), (188,0x7f03e01e20e907003541a00c906002f014009c04c824011808704001f00f204d02400e0030010), (250,0x1fa0fb07883901bc0da061029814009c04b024812008e03f810407e010), (253,0x3e01e20e006a83401920c105e028013809904001f00f207002400e0030010), (260,0x7e83ec1e60da04f027012408a), (501,0x8003f41d80d506282f012a07c), (613,0x36016e0a004c8250110018), (616,0x7f03e01ee0f207302d80fe079), (619,0x2000ff07f03f01f40f807a03c01d80eb07503a41d00e707303941c80e307103801b80da06983401980cb065032018e0c403f81fa0f807a03c41d80e607203801b80d806b034019c0c906103001780b4053028814009c04c8258124090047022010e08003f81f00f207603801840bc057028013c08404101c00d404401800a004802000a), (620,0xdd06c035418a0a004c8258110018), (695,0x10007f03e01ee0f407803bc1d00e707303941c80e006e035c1900c703f81f00e606a832418e0c506002f81460a004c822010007f03c81b80bc04101e00e0060018), (716,0x3f81f00e605f028c13209704a81fc0f2036), (731,0x17807c01fc0f2068030815406e035), (733,0x1fc0fb07c03801800b404001fc0f206102b814008404101f00e006a029011005002400a), (746,0x2580b403a01b007803801800b8048014006), (827,0x7903a81cc0d506483141840a2), (829,0xff07e83c41b00d506803241780a204401f00e0048), (831,0x6002b810006e02080f007003701800bc05200e), (833,0x6d02e815e09c049023c114087), (838,0x8003fc1fc0fc07d83e81f00f707a03c01de0ee07603a81d20e807383981ca0e407183881c00df06e036c1b40d906b83501a60d0066032c1940c80638310056), (875,0x8003fc1fc0fc07d83e81f00f707a03c01de0ee07603a81d20e807383981ca0e407103801be0dc06d83681b20d706a034c1a00cc06583281900c706200ac046), (880,0xbf830010004101f00f0070030), (881,0xfe06002000fe079037017808203e01e00e006e030), (931,0xbc830010004101f00f0070030), (933,0x7c030010007f03c81a00c205702080f007002f), (937,0x7f030010007f03c81b80bc04101e00e006e030), (986,0x6e83601aa0d0064831814009904b0220090018), (1019,0x8003fc1fc0fd07e03ec1f40f807b83d01e00ef07703b01d40e9074039c1cc0e5072038c1c40e006f83701b60da06b83501a60d0066032c1940c80638310032), (1049,0xfb05702ac14408a), (1090,0xd982ec16e0b3), (1093,0x10007f83f81f80fa07c03dc1e80f007783b81d40e807383981ca0e407103801b80da06b83501a00cc065032018e0c404041fe0d806b834818c0be05b829813c09c04b0248114036), (1094,0x8003fc1fc0fc07d83e01ee0f407803bc1d80eb07503a41d00e707303941c80e307103801be0dc06d83681b20d706a034c1a00cc06583281900c706201e805c), (1095,0x10007f83f81f80fa07c03dc1e80f007783b81d80eb07503a41d00e707303941c80e307103801b80da06b83501a00cc065032018e0c403fc1ec0e6072030817c0b7053028813c09c04b0248114036), (1147,0x2000fd07783b01cc0e406a83401920bc050026411e08804381f0090018), (1150,0x8003fc1fc0fd07e03e81f00f707a03c01de0ee07603ac1d40e9074039c1cc0e5072038c1c40e006f83701b60da06b83501a60d0066032c1940c80638310076), (1157,0xfb07602f01600ae052028811808a), (1219,0x3f81f60e006f833813c05e), (1257,0x7f03f41e20ef07603a41aa0d006703241780ae050026411e08804201f0090018), (1261,0x3f41f60e607203081660a204f027012408a), (1262,0x3f41f60e6072036c1840a2), (1264,0x7e83ec1d40e607203081760a2), (1265,0x1fa0fb07303901840a204f027012408a), (1283,0x1fa0f407603981c80dc06102f014409e04e024811407c), (1335,0x1fa0ec07303901aa0d006482f014009c04c824411e08804381f0090018), (1348,0x7a03541780b50590290132034), (1349,0x3f41aa0bc052028c132034), (1366,0x17807c02000fe07903401840ae038)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb89058282c4416860b7703ce82cac19da055109c884d2416f205a50237811c4027a0b33010685abc082602250199815d40ae60163019182dfc165a0069018680ce4144a0b5505b380fdc07e602dd006382d2c1ae20681033c82c042a6e0a6305c382afc15b60ba1066c8604c21920db906e08059c147207650a518529429c2077f06e682c9c1636028d89a884f0c15ee0221014682d1202cf153705a582d0416a20b89079282a1c12d6148d00b38524415320898809ec365c1afa0ced02a882de416560b3b05b882d0419a20cb7064a82f44186e0d3b09ef84c041b1e0d19032d82e4406d60b5f06b180ec416720d99061a834e419260bcf05c182cc417120b7700f98079403de01e9033a82d2c1ae20681033c82c042a6e013d02cb815d40eca0a8704b58523416d2016683b2c28e4294614e100a981e2a02cf0b8d059182c7c16c60b5905b682d2412d6148f0a468524416aa0aa905a3827d413da0b7304478054e01d20728809ec4d24272205a902d5816c40b72016300b38081c0646133709ea80c240232151f0aa38054c27721351007281de40ef607650a57804f413de09ac82d2c4d240b26160502d28007c01ca0102833ac4d242722065b016e80f3c1e5603f70237811c4081a0413020b816fc02c60167010385aec0b2e133709e8819ce04f6065d813e8547a0c4f0cd1065b8325417a20c37069d84f7c1b2e0d8f068c8196c1afa036b06a981974099606430680821640c4e01e90071807e41b3606150a92419761b2e0d53035981abc27d20ced042b815442722134900fc819262a9e05928321c334417a206f902658090c1052161b06b84189e196e0c9505e8830dc1a7613df06cb8363c1a32065b06b1835f40762036b06cc8354c10b2085f00fc84fa40df204cb0a19834042a6e01e900718090c0c2a059302ca8154c150e062384b58523c291a1628830ac16940b620613831c8040a04870d01061b859e41b0d023586c78358c1afa03b105b18365c1a32065b01b582ce416b20d9906a9834ec186e0c35069c8324c179e0bd105a882db416920b8905a184c0c27ae066f033984fdc27f213f5033a819c4169a0d7105a082c0416460cd100fe8085c05ba0f1d09bc82dec1e4a0b8d06cd854dc170e0a8704b58523c291a133505aa82da40ad2093106c380f3c07ee0413020b8106c083a05bf0309821742a6a023509da85aec04fa030b01068081c048601e500f7807a401920d010aa381e7419da0551019fc01b40631030b89b684dac2b05024386c380f3c1a321379061a834e419260bcf01068081c03e601e500f7807a4019200a9068081e34011e0a5501a180cfc061602430a8f4184e12620d8705ae82c3c16360b9105af8365c17060aff059882c5c16220b7700fc8213c16de059302ca82cf40aa2057502b982ca419da0b7f0596834040f3a06fb03c681e3c0d6e0a9900f981d7c16120b75059982c9415cd0569842c8217c09ab14b30a9a407de077e0bfd0075855e41aa60d3b061b82f44192a01f701eac4f7c05ab13010a01820540d62069b00fdc51440cc501f786a9824fc1b2e0d8f06cc819bc0ce613f909fa819c41ae20859042f81be40dea0cd100fc852cc11c208d5046e829bc150a0a870a5d8197414f60d9b056e80f5409aa07a304c3834041236056d00fb8361c06c2154c8075c515c28be069a806ac0c5c077e00d5063e8348c17860c1f05f88355c1a920d5106aa851d42af2069b00758567428060d4b09ef80b742606066f09fc84fd40cea0671078c833141ab2064301ea8135403f60d0d09bc807c4048a092706a7815ac0c2606230313804ec26ae16068122c58e40df206b90073407ee29a20acd05268283c298609fb0a5c8594a01cf0ce106628352c1ab204d50690831ec1a1a137900f884e442c0e062701118089405aa06150309804ec057613cd02b5815a426aa135101228058c0a9e0432806ac0c5c077e00e706c882ffc1a7a0bd5061d8359419320bd3061c8325c1a7e0d9d0a3a855e40d36159d0a688500c1ae613df016e84c0c0cde13f9033a819c419a601fb00a5835fc1e1e0d1b01d8832e426fe07e704a8824c41b1203cf040982b3c0c9200d505078282c1e4a0d9f0401856ca10270cb9068d84dfc1afe0cd306ce8534417fe1475069f8325c18720bd3064c830ec17aa0d3d06c883c7407ee0d9f055a80a9c141e0a0b0401c2744137a00f102648288419dd07e7842c80f4610be09b30a9a407ee27f214d1049f82164135e09b305374039e1706031701df82cc401d6093f0073807ec17c20c0105fd819ec0c860c0280fdc0efc127e0c13064182c1428ea1579034d8500428be140300fd830fc27be0acf064882934141e065b0321831cc10060aa3064f407ee28ea093f05b082d4415fe0b1705b682d2417120b1105a182ddc0ce613f709fc84fd40cea0671031682d3416360b41042c8217c161e1639037c81bd416020b2305ab826ec135e09b304de8205c165606b904708235411ba0b1f053782dbc16760b0905bd82d5416ca0d7506c98359c042e065b032e8190c166e0d1d040182e4c141e0b8d06d081e8c0fce0aa505538277c15460b2f059982dfc16d2091b05b982e1c16ba0aea8073c0c5c077e00eb049f8304c190601fb007382fac17c20bb5060082fec0cf60c0301e884f7c2602081503588215c10be06f903798132c137609bd05f481f640ada01eb051981c4c155a059505fc80dac0e7708ff047541c4e17d60be309bf816940b620341031cc4d940419061785f4859e417f104d784d9826bc13ba1425053b829c401e103d1807380c5c077e00eb049f82f841802067b060182e3c29a20bfb05f982ecc176a0bed05ef82f6403f60beb059c82e4418260c8305b082d4417060aff059882c5c16da0b4905c482c1416220b4305bb84f5c2bf2017905b88216410ae13f909ff84ff41062082d041a820dc10260817058182c6c161e1639037c82d7417f20b4d05fa82cfc16760b2b05f381ae411ca08e1046a8237407a2056b010b80b7416120b5705bd82d5409ad) (ReplayFast.packedGroup 2 0xc0500a041de6168e0b6905a082d44169608990575827d416e505a982cb85abc0b52016789ab80502027b0b8d058782cec16e20b41066882c8c196e0b1f064a82f44186e0d3b09ef84c041b2e0d8f068c8196c17220d6306be80ec416c6036b05af82ce416b20c3505e7837c40c9e0d9905fe837bc1a720c9305a882e0c077e0aff059882db41692))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x36b05af82ce416b20b83059882db416920b890340819e41602153705c3816a40aa20553059482dec150e096b0a478523429220b5503bc80b74079e03f702058104c0ef7) (ReplayFast.packedGroup 0 0x40b85c880ec416c6))))
def a19 : List (Nat × Nat) := [(106,0x1f00f107003401980bc05002700f807002400e0030010), (115,0x7f03381900c606002d015c08003c81780a004801c005001c006), (117,0x1da0d00500244110010), (158,0x75834019407f83e01e00ec07403901c00d4068033018c0c005e02e416e0ae054027013209604782180fc07c038015c09004401c00c0030010), (169,0x7302b81500a7051021805e029), (179,0x9702b807c03d01800bc04c00e), (251,0x3e01e00e006a83401780a004e02640f807002400e0030010), (253,0x310162094046022010a004), (282,0x3200f807803b01c00d406803301800bc0500270132091047822010e07c0380120070018), (289,0x3c01ac0b604b823c10c070), (290,0xfe06c035419c0c8063030015c0a004c825811008003c81780a004801c006001c006), (326,0x4001fe0fe07e83f01f60fa07c03d01e00ef07703b01d60ea07483a01ce0e6072038c1c40e006f83701b60da06c835c1a80d306803301960ca064031c1880a081ac0a204d01e00c005e024), (362,0xd50680324140099048822010a010), (389,0xa603941920c502e014009a03d), (415,0x15406a01d00b805802a811006a005), (488,0x1e20e906c03501a00cc0648318184088042015409a048), (490,0xd506803241840a20500264124091045022010c010), (517,0x3fc1f60f807a03ac1c80e206f836c1ae0d406983401980cb065032018807f83f41f00ec07003501a00cf06603181800bc0570270124091047822810007c03c81d80c205702a813408203e01c00c005e026), (618,0x7483501980c506102100aa04d), (619,0x3f41f60f107483241840a204f027012408a), (692,0x6c03501a00cc0648318184088042015409a048), (722,0xf8054022010007903a01a00b004802100e006a03001780a40440180090040014004), (724,0x3e01800ae04001e40ec07402c010407c03801800bc04c00e), (777,0xa004a01800a804001a008203e01c00c0052026), (778,0x5e41800a804001a008203e01c00c0052026), (779,0x6b02d812e092048023c10c010), (785,0x7003741b00d706a033018c09c03c81dc0b8037), (787,0x7c03c01d80e006c03501a00cc06002f015c0a8050027013208f04402180f807002400e0060018), (796,0xa0030010004101f00e0060025), (801,0xf006c032418e0ae050026412808f04402180e0018), (804,0x7c02d010007903a01a00b003c01c00d4048014), (814,0xe4066032016809e04d025810807402200f007002400a), (825,0x72033019009e04d025810807402200f007002400a), (826,0xf807003301800b403c81d00c205c02c015c09e04d022010808203a01c00d4060029011007802400a), (905,0x17906002a012008804001a009003e01c0060020004), (925,0xf406c035c1aa0c7062025c128054), (946,0xf807b03d41c80d405f02dc1680ae054028812c08603a00d805e029), (956,0x10007f83f81fa0fc07d83e81f00f407803b81d80eb07503a41cc0e407103801be0dc06d83681ae0d406983401980cb065032018e0c403fc1bc0d0067832818c04e), (957,0xa004b81800ae040010407c03801800bc04c00e), (1011,0xf106c03501a00cc0648318184088042015409a048)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd87039880f3c0ad7134901fb808d6081a016280a5c4c040df2084b0331403561b1e0d6306be80ec417a20d53003482ff4114e0cd1001f81a44283e096b0a1b84cc41ae208c106cb80dac1a32065b078e8586c192a0c37069d84f7c2806130109bc830d41a720c9305e780c5c077e0cb7006a81acc0d5e0ced02a884e44269205a500b1811bc081a05ab011280cbc07ee03ed0b0f8165c041a031f009ec0f3c019201e500f484f3c1b0e056106808294c0afd00d5865b8325417a20c37069d84f7c26020d8f06b1835f407620d9701b58346419a21379032d836640df206fb0425824c40cc60d870a2e8510c288a03cf067681f6407ee055109c88104c0b7e020d02cb807a40aea0765033c83c9200d3031701df82c1401aa0c9505e882f3c19260d39061a830dc1a760d5305fe836641ac60d8f06cb855e401d601f700a5835f41a32036b01d88196c046a13df09808500c0d3613730a28851b428ce0cb706688189c12620d87001f801a41b360add00f8815ac1e4a040b02a9833b40d5e0663040d801d200d300d5018b8354c077e0bfd0abc803ac03ee014b0582808d4192a0bd1061b834ec27be1403034d84dcc28da14670313824c41b0e0cd1065b8514426020d9706c7834640cb60d7d01b5801a403e601e90680804f410820663037481b940d6606af0146833b42722134900b1816ac0b2e057503c68530402a5013d806a82ff4062e03bf064a82f44186e0d3b0582855e401d601f700a5808d427be1403034d8519c19a20d190034807a41a0201ef00f2807cc03e2003f05808354c26e6146d0313824c41b0e0b5d0a28851241b2e0d8f032d835f406d60d99057f82c5c16220b4303d184fa41032084f040d82c2c16e2013d037381b340db21537034882c340d02028d019141a06149e0a5103c3852bc0fba13b902dcc279c284a03f384348273a06470d99061b82f442a6e0d0105c683344196e0d3b064a80c8c0672075d03ad8509412fa0aa904f68279c295d033983c881f7401d214250394825f4066709ed055440c8e16fe0b7905c382cec1a020b2d059a832dc19a20803059182c7c1b2e0d8f068c8196c17220d7d01b582d7c1ac603b1059c83664186a0d39064982f3c192a0b83059882e2416ee0b2b0676819d406460a87051c8528c29c2015303c840c8e12d6148f05aa81de2027b00d5064a82f44186e0d3b058280c5c077e0bfd0abc803ac03ee014b011a84f7c1afa0d9706c780dac1a32065b0a0181a6c26e614510a368519c19a207a309f482c2c1aa6081b03138213c1032006900f8824c41b0e0b5d058b804f40df50069818b80efc01aa0bfd0abc803ac03ee014b0582808d4192a0bd1061b834ec27be1403034d84dcc28da14670313832dc28a2130106cb8363c1a32065b06be8354c00d20841033181ba40d6606af0146833b4272213490186c058c05bb02250106401a601aa0bfd018b80efc2af20c9505e8830dc1a760b050075807dc0296023509ef8500c0d3614670668800fc1aa613730a368189c12620d8705ae832dc28a20d9706c7834640cb60d6306be80ec406d60d99058b81e8c27d2081904278206c1616006906808090c01c60573037d816a4027a05530792829ec153e0a9b0543825ac2922141f03488226405ba0f1c8034c0354192a0bd1061b834ec160a031701df82ff42af200eb00fb8052c046a13df06a9835f41b2e0d8f01b5834640cb61403034d84dcc28a2146d0a33833440f46081b03138213c27d2003f04988361c196e130106b180ec4186a0d39064982f3c162e0681037381b340d22028d003a815ac00d1028d82a88154c01cb15ad0676401a61aa60d7d06cb8363c06d60d19032d833440f46081b09f482ff4007e0d870591832dc26020d6301d8830d41a720c9305e7801d40ae60b2d0034401d6081605a902cb85abc01ca05b909c9801e400ea03188034c2e340db20b0d036682dc41afa0d9706c780dac1a32065b03d184fa416160d53040d8206417fa003f05808361c16ba130106b180ec4077e0069067680a34272202dd01e78312a0613041301fb401a61b2e0d8702ba83664186e0bd10366854dc26020d7d069d80efc00d215ad03ba828840f0a075b0afa85614284a0a7f099a825f412ae08870554401a61b2e056702b8815d41b320c3705e8854dc196e0d8f068c8196c1ac60d7d01d880dac186a0bcf06f88193c1a760d39064983254272205a50106811c408260333019180c6406120339003480fcc144a00c7053182afc15b60ba1066c8604c21920db906e080c3414420dd706e78372c21ca09ed06de826b412fa0789055440c361b1e0d6306be80ec41b320777054381e140eba096b0a4682aa41bae09ed06e540a3616960d9702ba82dfc0ae20b7906cc830dc17a2153705c382cec16820b33065b8200c163e0d8f068c8196c17220d6306be80ec416c6036b05af82ce416b20c3505e7837c40c9e0def069d834e419260c9505a882e0c15fe0b3105b682d2417120b05058882d0c16ee0b2b067684e44269205a50106811c40826022501998058c06460069018680ce4144a0b5505b380fdc07e600c7053182afc15b60ba1066c8604c21920db906e081de4150e0a390a518529429c20dcd059380a320ef30b6305ac82db41692096b0a46852440ef10803858d803a4163107a3865b82ff42806130106cb8354c186a0d39064982f3c077e085d0331807e40d5e0ced03c7c15440b490681806a80c5c1aa603bf05fe855e401d601f700a582c14046a0c9505e8830dc1a7613df0a0181a6c26e6146d0a338189c12620d8705ae8365c1b1e0d19032d835f406d60b1709f482064109e081b058581bec027a079d02b58102c19d9003f8340800fc1ae1040b82a884e442d5d013d858782cec16e20cd1065b82c7c1b2e0d8f068c8196c1ac60d7d01d880dac1b320bfd061b82f44077e0aff058282c4416860b7705c6804f4165e0d0100f48038c0ae6040b06b8800fc0b52069102a98507c0eff0f2504b5819e614f60a868205c2df416320b3305918196c0815) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x62781e7815cc02ef03f700b2c16fc0b2d00d585fe8325417a20c37069d84f7c28060d8f06b1835f407620d9701b58346419a21379032d8354c00d208a706b882304062e03bf034b800fc2c3600d50a1f8052c0d6606af0676815442722057f037a81ea41a0201e90205808340446022500b18059426aa017700a0415fe19da0d8f0429824c40dd2) (ReplayFast.packedGroup 1 0x6cd83b581da41652069b859382bca0d230b6904c182d9a0cf31379033c8083426da014189ab84dac028202ab815580a4a0cf30413011180ac407ee0139015ac0ad42d75))))
def a20 : List (Nat × Nat) := [(31,0x1e009104781c005e00f), (52,0xf807003401980bc05002700f807002400e0030010), (58,0x1f00d406002b812808003c81d80e805c02c015408804202080f807003001780a40440180090038014004), (106,0x3fc1f00f007003501980c005e02b814009c04782180f807002400e0030010), (114,0x7a03c01780b804c82140e0034), (158,0x1fe0f003f01dc0e0066030817c0b4053027810407e02f010807802400a), (160,0xcc05701b00b8050026811007c03d01800bc04c00e), (165,0x3441920a4050026412c094046022010a018), (178,0xb083e010007903b01d00b0038), (187,0x7c038010007903b01d00c205e02e01600a0038), (282,0xb082d00e803c01c00d4048014), (326,0xf005e02e013208503c81d40e0055), (341,0x9783300d805c028013408800c), (346,0x14c06601bc0be05c028013c09a044), (366,0x9a830010004101f00f0070030), (388,0xa0838010006102f01700b0050), (390,0x6002d010007402080f807803801a80c0048014), (401,0x7a03ac1c80d0066032c1940c806383100ff07c03d81e00ec07203801a80d0067833018c0c005f02f01700ae05502a013c09c04301f80f8074038015c08803a01c00d806001e), (409,0x7f83e81ec0e706f033c17c07e), (412,0x3fc1f40f606782f81780b805b82c815c0aa054028813c09c049022810c07e01d00d805e029), (505,0x7d03b81d80eb06d833c15406a), (517,0x7c030010007903b01600aa04101f00e006a030), (693,0x1c00b404001d00c205e02e01600a003c01c00d4052014), (703,0x1e00e006c83441920b405802a414809904a822010007403801700b005002780f0070014), (732,0x7f83e81d80eb06782e815409e04e024811406a), (787,0xf807002000f207403081700b0057028013c070037), (828,0x1c00cc06002b810006102e01600a004f026811008203e01c00bc04c00e), (832,0x1fe0fa07b83b01c80cf06102f81780b7055028813c09c04b824811403a), (840,0x77c1fe0d7), (845,0x8003fc1fc0fd07e03ec1f40f807b83d01e00ef07703b01d60ea074039c1cc0e5072038c1c40e006f83701b60da06b83501a60d0066032c1940c806383100b2), (870,0x10007f83f81fa0fc07d83e81f00f707a03c01de0ee07603ac1d40e807383981ca0e407183881c00df06e036c1ae0d406983401980cb065032018e0c403d41720b5), (959,0x7f83f41e80ec07003681a80cc05e02700f805c), (967,0xf8054022010007903401600aa04802100e006a03001780a40440180090040014004), (1025,0x69c05e029)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x131d009d828d402520b7b007f8294c2b3614d5001f819bc27ee0b010a9b8590c0302084d00fc8272411e214b9047d82aa203030a53041882bfc16860b7103f98205c11aa0b3b048d8222c152e0b74809dc4d2402c605ab02c98165c08e2046f02b38547c26a213c300b9404a626060d39064982f3c186a1547098e8161c16ca0b8d065b84d24042e0d9706cc82ff4186e0bd1058b82e24160a0a3502a18153c16f600ff09ba8566c29aa14cd001f819bc27f20b010a9b82e1c0bae012902b88547c26a204cf013e8128202530b4105ae82d5c165a0cb7040182c7c161e0b6706cb81abc16c20b9106a9830d41a720bcf05c182bfc16620b1105a182ddc02760b71042d8205c11aa0b3b05aa8023c15d6034d009482dca02770d97061a834e419260bcf00fc827240b2a13b702d38038e26a2151e8063c0354062e03bf06a982ff400d208c1045381a8c0d6a0ced049f8325417a20c37069d81ac427be0d6306b8833440d7200fb0162832dc269206d106c780f3c1b2e0361068c84e4426061379032d83664186a0d39064982f3c041a0413010f816c404460225015880fdc07de161f00b1805a412ce03b901d88031c146a054302a7803fc26ea144f0acd800fc0cde13f709fc854dc2c8600e300be850940302013b02b8816342c06001f098784c7405320221013e84d3c2a3d013b81a98088c0b620cd106cb8354c186a0d39064982f3c0b2a01f902378216c11aa008f09a7808840276131d0267854ca011f00a901838023c061e034280c0c294c029e08c5048d405f6266607e903b181f72029f0a5304bd82a74284a013983b181e2a01c7057300718053c0b2a013902378133c2a3d00fb86c780f3c1b2e0361068c833b427220c9505e8830dc1a7613df09818354c127e1379032d8366417fa0c35069c8324c179e03bf0680807a40ae6020d0b578104c044e05b1051a80fdc07de161f02ca8259c077200c700fc805f428da00ff0a2e8566c27ee13f903998216c102e00fa807fc2a1c14f60a84807dc089c01f61349007f80604029e15470359c4c740425017d868c8340403d20cb703ec8038c0dea06d500be41a8e127e0d19066884de41b2e0d8f032d835c41b320bfd069d830dc17a20c95037c81bcc09960d0100f480f5c052e13f503658361c2b36153701e7815cc06c2069703dc833b42722020d0b578104c146a041b01fb41a5e1b2e0d8f01b08346409960d0100f481be40cb60d99065b8067c01c60a3300468106e12ce0a868082c34041b1e0d6301d880414065e0cb681ebc4f7c2c3613010a018205403f606a2806ac346419a2137906cb8363c0cb60d6306a9801a417fa08a706b88085c169a08c105a7830d41a720c9305e782e0c062e03bf059882c4416860d7d01b580ec401aa130309eb80af4081e06b7036482c240a820d8701e782d9c07ee0413020b8106c07ae06d10b1c8214c1096084705b882cf41682067900f8807cc03ca01ef00f482e3401920233034b851b4063f143d018cc1c740e710233818c80c7c046615d88064c4c7c272600c9020141a5e1b0e06af06c7835f406d60b5f068c8196c17220b3902a88154c0d2d06af85be815d416fd069785bd82ca419a20cb7040182c7c165a0b3505878361c16ba0d8f06b1835f407620b6305ac82c8c1b320bfd069d830dc17a20aff058b82db416920b89058282ddc0d2e06af001f819bc27ee0b010a9b81e340f260b87052781d7c0d6506af85bd82ca416c60b59057f82c5c16da0b4905c482c141606159b035183c9428b60a7b03b982e1c150e075f04b58523c0d5d069785bd82ca416ba0b6305ac82db416920b890a2b851440d2e0f2503b982c0c14f6075d03af82e1c0d6715f50357c2c9416aa0af6833cc0ec4041a162109b684dac2726138f0063858d405270f03014940f5e07ae146d01f6415061262155c8207c35f4186e151d067640fb61a320d0100f48363c1ac603b106cb80dac26f2065b01e780cbc0ae603f70205816fc19da059503dc850f403f2073081ebc32dc065e0d870498855740d9207d8815ec363c1ac60d7d01d8835c41aa603bf014b8361c00da010506808081e0da207a9037d404161b2e0d8f01b58346426f2065b00f4815cc0c4e040b02a98609c19d9006d86cb8363c1afa036b068c8196c1ac603b106b880efc1aa6029706c380f3c07ee05bf020d810640826040d020384c0c26f20c35069c8324c179e0cb7019781b440df6079d06768154427221349062283cac0b2e020d01038058c020a046f02388159c03ca01ef0064801b4025a012f0a9980a062a8e0281015e40cbe1a32137906cb8363c1ac60c35069c8324c179e0d0100f48038c02790297849885baa027b03b101b58196c079e0573031380fdc0a82054d02078104c082e05bf00be808342c420595099c84db426d6139309c7811bc052e1635032e403561b1e0d6306be80ec41b2e036b068c8334426f2065b06a9801a417fa08a706b882d3411820d3b061b830d41a720c9305e782f44192a031701df82c14168613df09808500c01aa0b0303518566c28a2146d065b819e40d6606af0676815442722134902d28313402c6046f0206816ac044a032f01fb80fb42c3e0597010680c7c07ae013c833cc3344196e0803058f84c041b1e0d6306be80ec416c60d9701b582d7c16b20b23068c8196c17220b39010b82d3c1b320b83057f82cc4162e0b6d05a482e2416220b7705858198c0296083f04268206c10960b4105b882cec0de604cb00cf82cbc1a0201e9007182ccc0cf2004b05b981b3c0aa20553059482dec1e4a0a7b05c382a1c12d6148f0a4682d5416d2008d05ad8361c123206db031182a54161a0b7d05c682baa011b03cf02b9802340db303f70207805f20d9f0b33068082cbc1b2e0d8f06be80dac16be0d6301d8834640cb60b91059c8085c169e0d99061b82f4417060b3105bb82de40c4e0b5b06c381b3c0db61537058681a440ada05ad82cb815de0b5a017c82b6c2e1c16820b6305ac82db416920b8902bb815b40c460b7f05c681b34150d) (ReplayFast.packedGroup 2 0xc35069c82f3c0b2a01f9042d8205c11aa16bb013d8023a02770d1900f982cd403e20b8d00f4807bc03ca0cb7058f8354c17fa08a706b880f3c16ce0d9701b0833b427221303058482cac26f2065b05c882ce4042e0b4d046082d3c1b320c37061a834e419260bcf05e882e0c16620b1705c482c1416220b7704b380ee4076203a905b28551c16ae))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x130305a78358c1b320bfd061b830d41a720c9305e782f441692066f09fb84fe40302058d02ba8580c0f16001f098781d8c2d761425013d825640251018186cb8358c1aa6) (ReplayFast.packedGroup 0 0x4b869c82f3c0302008f041b809ec0582004b0161404a61b2e054302a882cd4196e))))
def a21 : List (Nat × Nat) := [(37,0x5e02ac14e0a603e01e00d806b03541a40ce066032412c095044021c10007603901c00bc05c02c015c0a8050027813409003a01c00d805e01e00e0060024006), (54,0x3e01e00e006a03381980c0054028013209404381c00a004801c00bc030010), (70,0x38016c09704001e40c205c02c015c0a004f01f00e006e026), (99,0x1fe0f807803801980c005e02b814009c03e01c00ae04801f00e0030010), (100,0xb082700c205c026810403a014), (106,0xff07c03c01c00d406603001780ae05002700f807002400e0030010), (113,0x7203301900b404201d00bc05602200f007002400a), (125,0x7f83e01e00e006a83001780b605a028013208403e01c00ae05002781340900380178060028010), (127,0x3fc1fa0f4076037017807c), (130,0x7c03c01c00cc06002f016c09904a01c00ae055028013c07002f), (148,0x1e00e707003681ae0ca05e02ac14c09403fc1f00f006c03581aa0cc05f02f016e0a8050027012c095047822010e08003f01f00ea07002f01700b0057028013c09003f01e00e807003601a80cc06002f00f0070030010), (156,0x7b02f81760b7053025806c033), (157,0x1e00e606b81fe0f807803601aa0d106002f016e0b4054028013809604a822010e07c03801840ba057026812007e0380178060028010), (158,0x3e01c00cc06002d80f206102b81540a004f026810808203e01c00dc060029013008802400a), (167,0x10107f837c1ae0b70530278138096049022806c033), (190,0x3fc1f40bc05d82dc154033), (259,0x5b82a414009904a022010e018), (281,0x15406a01d00b805802b815409a04201d008803c01c00a0048014006), (320,0x29c0ce03701ac0bc050027813408403a0110078038012007002800c004), (329,0x14c06601b00b805a02a814009a04201d008803c01c0090030014006), (331,0x6b832414009904a022010e018), (350,0x3e01e00e006a03381980c005e028013209404381c00a004801c00bc030010), (396,0x7402e016e0b00548290110087), (399,0x7402e016e0b505802a4110087), (407,0x1f00f007003301800b6038015c0aa05002780e005e029), (491,0xd506703241840ae051028012e0940490244114088043013c05e010), (502,0x1f00f007003301920c005b02c015209904401c00ae055028013c07002f), (519,0x3c01a80b404e0254108070), (525,0x7e83e81e80ec06a82f00f805d), (672,0x6b83241700a004c824410e018), (694,0x4001f80fa07c03dc1e80ef07603ac1d00e707283901c40e006f83701b60d706a034c1a00cc06583281900c706201fa0fa07603801b00d706a033018c0bc05c82d413807c03c81dc0b8037), (699,0xbc82d80ec03e01c00dc04c016), (726,0x7c02d810007903b01d00b003e01c00dc04c016), (828,0x5302800cc06002000c2055028013c09a04202080f80700300110048014006), (843,0x1f40f807803b01c00d806a83001780a8050026412808803e01c00ae05002780e005e018), (849,0xff07c03c01c00d506703241800bc057028013809904a02200f807002800e0030010), (855,0x7dc0f2057), (857,0xa0821009a0440120050010005), (871,0x7b83d01ce0e4071035c1a80d306803301940c806383100ff07c03c01d80e006c03501980c606002f01720b605a827013209703e01d00e005002780f8070026), (876,0x1c00b604001d80c205e02e01600a003e01c00dc04c016)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x36b01d880f3c07ee041709818104c26fe067903f8804bc161e0b35058f82d9c0d5e0b6305af82d640ce20b0309eb8519c17220b39010b82d34169e0d99069d8325417060aff059882c5c16da0b4905c482c4416ee040f035b81b241612054105ae858e410a6084b042382dc4167a0b410b0c81c940e420b2f068080cbc0c4e01eb059081d3c0aa2054d02a982e3413ee09e9059481dcc2c820b7b007f83c9416e6015d8a57825ac291e0a7b03b082d54170e0b250572404be28ce06d101978570a01ab0bfd03388354c1a760c3705e883254077e093f006a8361c2d0602970af881b2401f70717039081f6201ab0d53049f82ff40ce2167f09eb8519c1b2e0d8f068c8196c1ae203bf01b0804bc0e2e02c50680815cc026a137900f4803540df206f3036a81ee419da00fb09c8808342d5e013b81138057402fd013583a881d640ea9012f86a9824fc077e0bfd03388566c2cfe146706b883664186e0bd1009a81be427f606cb0a9b81a5c025d0135868c832dc26fe0d53049f82ff40ce2167f0a3380efc0d6a00d5009681f640dea13fb0097c570c0eb207508096c1fac01d3072103aa403561a3206b5067684e440d720d8f06b880f3c1b2e036101df82ff40ce2159b06a9859fc27ae1467032d836641a760c95007d81b440fd607210b0c81d5c106a0837026d827a4018e00ff04b380fdc082604190106804d4057500c7850f828c4295d004b86cb8363c1a32065b05c882ce41ac60d53003482ff4114e0d71010b82d3411820b4f06cc834ec186e0bd1064a82e0c062e03bf059882db416920b23066880354127e06a3035881ad427be004b06c385a0c106206d3006381f64025208d7046c8234c01d1012984898247c122d00e9835884f7c0da60831049f80efc01fe159b0a6a853340cde15370b21803a411e207f304638040e136214ae8074c235411c60a9304894031e192a0bd1061b834ec0d6213df06c381b4c161e0d53041882d040d22093f01df85a0c16b606b9058481ad416560b6106cc82ff415fe0b1705c482c1416220b4305bb80b1414a60b1f065b82dfc1226091104018235411ae08d904648231411a60981059e81fcc16f60b5705a982d9401fe15370a12807e4289e159b05c38590c266607e903ee805f416de003f054f82cd40efa0b25058082e34165a0af68025c346401aa031701df8354c17fa006904608229c0d4606b5067684e440d720b0905958325417a20c37069d81ac427be093f066884de416460d9706c78196c16720d7106b182db41692036101e7803ec0da202c5065b84d24018e01f100f98079403de01e9009d80fdc080e040d020b81064083a05bf00648058c02d2054302a78012c01d20595008180cf4025a012f015d403a61ac60d53061a834e419260bcf00fc811bc0fe60817033985aea00970d9702a183664146a0551065b84d241ae20b4d05fe8354c0252159b007f8234c0096058d0081804b4025e00e90047c0aec106e16188025c4c0c1ae20d6306a9830d40095) (ReplayFast.packedGroup 3 0xd7101df804bc0e2e013501f680b14108e165e8097c365c1b1e031706b182ff400d20d5304608229c009600d506be80dac1a32065b01d8835c4079e03f7020b8104c16ce06af05b182d7c16b214670ab98516c077e06710acd859fc1606130305c882ce4042e0b4d05a7836641a760c35069c8324c179e0c9505c182bfc16620b1705b682d2417120b05058882d0c16ee0b1f065b84dfc0cf207f1059a804bc161e0163037d82c2c057a06f9014b82c84025a075503a78214c1096084705ae82cbc1a0207d90392827dc13d20b71059e82d040c4e01eb05b9815440a9a055305c682ca40ede164105bd803fc02ba0f2480b1c2304114e0d7106be832dc179e0c93069c830d41ac60d8f068c8365c0cb6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xd53003482ff4114e08c106b180c5c077e13d7006a804bc1b0e0931036980a5c02bb16390207404be062e0d6305fe801a41aa608c104538012c01aa0d7d0338859fc28ce) (ReplayFast.packedGroup 0 0x12f8a0184c04127e081503588198c2cce144300cf403560096))))
def a22 : List (Nat × Nat) := [(37,0x7f83e01e00e006603001780ae05002700f807002400e0030010), (71,0x14e067032414c096047022010e06e02f014009e00e), (99,0x3f41ea0ea07303541840a2), (106,0x7f83e01e00e006603001780a004e021c0f807002400e0030010), (116,0x5f02dc1600af055023810e02e), (125,0x7c03001720b4057829c10e038), (129,0x7903a81d20e406483081520a2), (148,0x3fc1b00d7069031812c056), (150,0x7f82dc1600af055023810e02e), (151,0xf806a83241840c00578288140099049024411408804280e0030010), (154,0x3fc1600af055029811c02e), (157,0x2820b603b01d407c03801b80d402c015), (174,0x7803601a80a004e026412c09504402100e0018)]
def s23 := carry4 6 s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits4 (runProg 6 (evenMask 34) (s22,get4 s22 0) p22).1 a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step22 {f : Nat → Bool} (h : Good4 f s22) : Good4 f s23 := splice4 h ok22

theorem allReplay {f : Nat → Bool} (h : Good4 f s0) : Good4 f s23 := by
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
  exact h23

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<3117 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<3117 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<3117 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<3117 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<3117 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<3117 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<3117 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<3117 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<3117 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<3117 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<3117 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<3117 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<3117 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<3117 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<3117 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<3117 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<3117 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<3117 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<3117 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<3117 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<3117 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<3117 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<3117 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<3117 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<3117 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<3117 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<3117 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<3117 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<3117 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<3117 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<3117 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<3117 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<3117 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<3117 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<3117 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<3117 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<3117 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<3117 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<3117 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<3117 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<3117 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<3117 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<3117 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<3117 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<3117 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<3117 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<3117 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<3117 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<3117 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<3117 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<3117 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<3117 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<3117 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<3117 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<3117 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<3117 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<3117 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<3117 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<3117 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<3117 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<3117 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<3117 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<3117 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<3117 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<3117 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<3117 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<3117 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<3117 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<3117 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<3117 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<3117 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<3117 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<3117 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<3117 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<3117 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<3117 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<3117 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<3117 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<3117 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<3117 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<3117 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<3117 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<3117 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<3117 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<3117 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<3117 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<3117 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<3117 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<3117 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<3117 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<3117 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<3117 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<3117 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<3117 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<3117 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<3117 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<3117 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<3117 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<3117 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<3117 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<3117 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<3117 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<3117 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<3117 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<3117 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<3117 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<3117 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<3117 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<3117 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<3117 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<3117 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<3117 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<3117 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<3117 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<3117 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<3117 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<3117 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<3117 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<3117 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<3117 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<3117 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<3117 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<3117 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<3117 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<3117 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<3117 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<3117 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<3117 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<3117 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<3117 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<3117 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<3117 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<3117 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<3117 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<3117 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<3117 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<3117 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<3117 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<3117 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<3117 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<3117 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 11, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<3117 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<9035) : outRef i%2≠0 → outRef i/2<3117 ∧ newAt (outRef i/2)=i := by
  by_cases he0_71 : i<4544
  · by_cases he0_35 : i<2240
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
  · by_cases he71_106 : i<6784
    · by_cases he71_88 : i<5632
      · by_cases he71_79 : i<5056
        · by_cases he71_75 : i<4800
          · by_cases he71_73 : i<4672
            · by_cases he71_72 : i<4608
              · have h := routePg71 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h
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
          · by_cases he75_77 : i<4928
            · by_cases he75_76 : i<4864
              · have h := routePg75 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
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
        · by_cases he79_83 : i<5312
          · by_cases he79_81 : i<5184
            · by_cases he79_80 : i<5120
              · have h := routePg79 ⟨i-5056,by omega⟩
                rw [show 5056+(i-5056)=i by omega] at h
                exact h
              · have h := routePg80 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
            · by_cases he81_82 : i<5248
              · have h := routePg81 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
              · have h := routePg82 ⟨i-5248,by omega⟩
                rw [show 5248+(i-5248)=i by omega] at h
                exact h
          · by_cases he83_85 : i<5440
            · by_cases he83_84 : i<5376
              · have h := routePg83 ⟨i-5312,by omega⟩
                rw [show 5312+(i-5312)=i by omega] at h
                exact h
              · have h := routePg84 ⟨i-5376,by omega⟩
                rw [show 5376+(i-5376)=i by omega] at h
                exact h
            · by_cases he85_86 : i<5504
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
      · by_cases he88_97 : i<6208
        · by_cases he88_92 : i<5888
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
          · by_cases he92_94 : i<6016
            · by_cases he92_93 : i<5952
              · have h := routePg92 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
              · have h := routePg93 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
            · by_cases he94_95 : i<6080
              · have h := routePg94 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
              · by_cases he95_96 : i<6144
                · have h := routePg95 ⟨i-6080,by omega⟩
                  rw [show 6080+(i-6080)=i by omega] at h
                  exact h
                · have h := routePg96 ⟨i-6144,by omega⟩
                  rw [show 6144+(i-6144)=i by omega] at h
                  exact h
        · by_cases he97_101 : i<6464
          · by_cases he97_99 : i<6336
            · by_cases he97_98 : i<6272
              · have h := routePg97 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
              · have h := routePg98 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
            · by_cases he99_100 : i<6400
              · have h := routePg99 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
              · have h := routePg100 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
          · by_cases he101_103 : i<6592
            · by_cases he101_102 : i<6528
              · have h := routePg101 ⟨i-6464,by omega⟩
                rw [show 6464+(i-6464)=i by omega] at h
                exact h
              · have h := routePg102 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
            · by_cases he103_104 : i<6656
              · have h := routePg103 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
              · by_cases he104_105 : i<6720
                · have h := routePg104 ⟨i-6656,by omega⟩
                  rw [show 6656+(i-6656)=i by omega] at h
                  exact h
                · have h := routePg105 ⟨i-6720,by omega⟩
                  rw [show 6720+(i-6720)=i by omega] at h
                  exact h
    · by_cases he106_124 : i<7936
      · by_cases he106_115 : i<7360
        · by_cases he106_110 : i<7040
          · by_cases he106_108 : i<6912
            · by_cases he106_107 : i<6848
              · have h := routePg106 ⟨i-6784,by omega⟩
                rw [show 6784+(i-6784)=i by omega] at h
                exact h
              · have h := routePg107 ⟨i-6848,by omega⟩
                rw [show 6848+(i-6848)=i by omega] at h
                exact h
            · by_cases he108_109 : i<6976
              · have h := routePg108 ⟨i-6912,by omega⟩
                rw [show 6912+(i-6912)=i by omega] at h
                exact h
              · have h := routePg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h
          · by_cases he110_112 : i<7168
            · by_cases he110_111 : i<7104
              · have h := routePg110 ⟨i-7040,by omega⟩
                rw [show 7040+(i-7040)=i by omega] at h
                exact h
              · have h := routePg111 ⟨i-7104,by omega⟩
                rw [show 7104+(i-7104)=i by omega] at h
                exact h
            · by_cases he112_113 : i<7232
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
              · by_cases he122_123 : i<7872
                · have h := routePg122 ⟨i-7808,by omega⟩
                  rw [show 7808+(i-7808)=i by omega] at h
                  exact h
                · have h := routePg123 ⟨i-7872,by omega⟩
                  rw [show 7872+(i-7872)=i by omega] at h
                  exact h
      · by_cases he124_133 : i<8512
        · by_cases he124_128 : i<8192
          · by_cases he124_126 : i<8064
            · by_cases he124_125 : i<8000
              · have h := routePg124 ⟨i-7936,by omega⟩
                rw [show 7936+(i-7936)=i by omega] at h
                exact h
              · have h := routePg125 ⟨i-8000,by omega⟩
                rw [show 8000+(i-8000)=i by omega] at h
                exact h
            · by_cases he126_127 : i<8128
              · have h := routePg126 ⟨i-8064,by omega⟩
                rw [show 8064+(i-8064)=i by omega] at h
                exact h
              · have h := routePg127 ⟨i-8128,by omega⟩
                rw [show 8128+(i-8128)=i by omega] at h
                exact h
          · by_cases he128_130 : i<8320
            · by_cases he128_129 : i<8256
              · have h := routePg128 ⟨i-8192,by omega⟩
                rw [show 8192+(i-8192)=i by omega] at h
                exact h
              · have h := routePg129 ⟨i-8256,by omega⟩
                rw [show 8256+(i-8256)=i by omega] at h
                exact h
            · by_cases he130_131 : i<8384
              · have h := routePg130 ⟨i-8320,by omega⟩
                rw [show 8320+(i-8320)=i by omega] at h
                exact h
              · by_cases he131_132 : i<8448
                · have h := routePg131 ⟨i-8384,by omega⟩
                  rw [show 8384+(i-8384)=i by omega] at h
                  exact h
                · have h := routePg132 ⟨i-8448,by omega⟩
                  rw [show 8448+(i-8448)=i by omega] at h
                  exact h
        · by_cases he133_137 : i<8768
          · by_cases he133_135 : i<8640
            · by_cases he133_134 : i<8576
              · have h := routePg133 ⟨i-8512,by omega⟩
                rw [show 8512+(i-8512)=i by omega] at h
                exact h
              · have h := routePg134 ⟨i-8576,by omega⟩
                rw [show 8576+(i-8576)=i by omega] at h
                exact h
            · by_cases he135_136 : i<8704
              · have h := routePg135 ⟨i-8640,by omega⟩
                rw [show 8640+(i-8640)=i by omega] at h
                exact h
              · have h := routePg136 ⟨i-8704,by omega⟩
                rw [show 8704+(i-8704)=i by omega] at h
                exact h
          · by_cases he137_139 : i<8896
            · by_cases he137_138 : i<8832
              · have h := routePg137 ⟨i-8768,by omega⟩
                rw [show 8768+(i-8768)=i by omega] at h
                exact h
              · have h := routePg138 ⟨i-8832,by omega⟩
                rw [show 8832+(i-8832)=i by omega] at h
                exact h
            · by_cases he139_140 : i<8960
              · have h := routePg139 ⟨i-8896,by omega⟩
                rw [show 8896+(i-8896)=i by omega] at h
                exact h
              · by_cases he140_141 : i<9024
                · have h := routePg140 ⟨i-8960,by omega⟩
                  rw [show 8960+(i-8960)=i by omega] at h
                  exact h
                · have h := routePg141 ⟨i-9024,by omega⟩
                  rw [show 9024+(i-9024)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<9035 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<9035 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<9035 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<9035 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<9035 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<9035 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<9035 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<9035 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<9035 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<9035 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<9035 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<9035 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<9035 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<9035 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<9035 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<9035 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<9035 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<9035 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<9035 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<9035 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<9035 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<9035 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<9035 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<9035 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<9035 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<9035 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<9035 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<9035 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<9035 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<9035 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<9035 → wantedMask (newAt (1920+i.val))=get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val)<9035 → wantedMask (newAt (1984+i.val))=get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 64, newAt (2048+i.val)<9035 → wantedMask (newAt (2048+i.val))=get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg33 : ∀ i : Fin 64, newAt (2112+i.val)<9035 → wantedMask (newAt (2112+i.val))=get4 s23 (2112+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg34 : ∀ i : Fin 64, newAt (2176+i.val)<9035 → wantedMask (newAt (2176+i.val))=get4 s23 (2176+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg35 : ∀ i : Fin 64, newAt (2240+i.val)<9035 → wantedMask (newAt (2240+i.val))=get4 s23 (2240+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg36 : ∀ i : Fin 64, newAt (2304+i.val)<9035 → wantedMask (newAt (2304+i.val))=get4 s23 (2304+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg37 : ∀ i : Fin 64, newAt (2368+i.val)<9035 → wantedMask (newAt (2368+i.val))=get4 s23 (2368+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg38 : ∀ i : Fin 64, newAt (2432+i.val)<9035 → wantedMask (newAt (2432+i.val))=get4 s23 (2432+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg39 : ∀ i : Fin 64, newAt (2496+i.val)<9035 → wantedMask (newAt (2496+i.val))=get4 s23 (2496+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg40 : ∀ i : Fin 64, newAt (2560+i.val)<9035 → wantedMask (newAt (2560+i.val))=get4 s23 (2560+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg41 : ∀ i : Fin 64, newAt (2624+i.val)<9035 → wantedMask (newAt (2624+i.val))=get4 s23 (2624+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg42 : ∀ i : Fin 64, newAt (2688+i.val)<9035 → wantedMask (newAt (2688+i.val))=get4 s23 (2688+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg43 : ∀ i : Fin 64, newAt (2752+i.val)<9035 → wantedMask (newAt (2752+i.val))=get4 s23 (2752+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg44 : ∀ i : Fin 64, newAt (2816+i.val)<9035 → wantedMask (newAt (2816+i.val))=get4 s23 (2816+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg45 : ∀ i : Fin 64, newAt (2880+i.val)<9035 → wantedMask (newAt (2880+i.val))=get4 s23 (2880+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg46 : ∀ i : Fin 64, newAt (2944+i.val)<9035 → wantedMask (newAt (2944+i.val))=get4 s23 (2944+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg47 : ∀ i : Fin 64, newAt (3008+i.val)<9035 → wantedMask (newAt (3008+i.val))=get4 s23 (3008+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg48 : ∀ i : Fin 45, newAt (3072+i.val)<9035 → wantedMask (newAt (3072+i.val))=get4 s23 (3072+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<3117) : newAt i<9035 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_24 : i<1536
  · by_cases he0_12 : i<768
    · by_cases he0_6 : i<384
      · by_cases he0_3 : i<192
        · by_cases he0_1 : i<64
          · have h := newPg0 ⟨i-0,by omega⟩
            rw [show 0+(i-0)=i by omega] at h
            exact h
          · by_cases he1_2 : i<128
            · have h := newPg1 ⟨i-64,by omega⟩
              rw [show 64+(i-64)=i by omega] at h
              exact h
            · have h := newPg2 ⟨i-128,by omega⟩
              rw [show 128+(i-128)=i by omega] at h
              exact h
        · by_cases he3_4 : i<256
          · have h := newPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · by_cases he4_5 : i<320
            · have h := newPg4 ⟨i-256,by omega⟩
              rw [show 256+(i-256)=i by omega] at h
              exact h
            · have h := newPg5 ⟨i-320,by omega⟩
              rw [show 320+(i-320)=i by omega] at h
              exact h
      · by_cases he6_9 : i<576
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
        · by_cases he9_10 : i<640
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
    · by_cases he12_18 : i<1152
      · by_cases he12_15 : i<960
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
      · by_cases he18_21 : i<1344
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
        · by_cases he21_22 : i<1408
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · by_cases he22_23 : i<1472
            · have h := newPg22 ⟨i-1408,by omega⟩
              rw [show 1408+(i-1408)=i by omega] at h
              exact h
            · have h := newPg23 ⟨i-1472,by omega⟩
              rw [show 1472+(i-1472)=i by omega] at h
              exact h
  · by_cases he24_36 : i<2304
    · by_cases he24_30 : i<1920
      · by_cases he24_27 : i<1728
        · by_cases he24_25 : i<1600
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · by_cases he25_26 : i<1664
            · have h := newPg25 ⟨i-1600,by omega⟩
              rw [show 1600+(i-1600)=i by omega] at h
              exact h
            · have h := newPg26 ⟨i-1664,by omega⟩
              rw [show 1664+(i-1664)=i by omega] at h
              exact h
        · by_cases he27_28 : i<1792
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
      · by_cases he30_33 : i<2112
        · by_cases he30_31 : i<1984
          · have h := newPg30 ⟨i-1920,by omega⟩
            rw [show 1920+(i-1920)=i by omega] at h
            exact h
          · by_cases he31_32 : i<2048
            · have h := newPg31 ⟨i-1984,by omega⟩
              rw [show 1984+(i-1984)=i by omega] at h
              exact h
            · have h := newPg32 ⟨i-2048,by omega⟩
              rw [show 2048+(i-2048)=i by omega] at h
              exact h
        · by_cases he33_34 : i<2176
          · have h := newPg33 ⟨i-2112,by omega⟩
            rw [show 2112+(i-2112)=i by omega] at h
            exact h
          · by_cases he34_35 : i<2240
            · have h := newPg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
            · have h := newPg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
    · by_cases he36_42 : i<2688
      · by_cases he36_39 : i<2496
        · by_cases he36_37 : i<2368
          · have h := newPg36 ⟨i-2304,by omega⟩
            rw [show 2304+(i-2304)=i by omega] at h
            exact h
          · by_cases he37_38 : i<2432
            · have h := newPg37 ⟨i-2368,by omega⟩
              rw [show 2368+(i-2368)=i by omega] at h
              exact h
            · have h := newPg38 ⟨i-2432,by omega⟩
              rw [show 2432+(i-2432)=i by omega] at h
              exact h
        · by_cases he39_40 : i<2560
          · have h := newPg39 ⟨i-2496,by omega⟩
            rw [show 2496+(i-2496)=i by omega] at h
            exact h
          · by_cases he40_41 : i<2624
            · have h := newPg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
            · have h := newPg41 ⟨i-2624,by omega⟩
              rw [show 2624+(i-2624)=i by omega] at h
              exact h
      · by_cases he42_45 : i<2880
        · by_cases he42_43 : i<2752
          · have h := newPg42 ⟨i-2688,by omega⟩
            rw [show 2688+(i-2688)=i by omega] at h
            exact h
          · by_cases he43_44 : i<2816
            · have h := newPg43 ⟨i-2752,by omega⟩
              rw [show 2752+(i-2752)=i by omega] at h
              exact h
            · have h := newPg44 ⟨i-2816,by omega⟩
              rw [show 2816+(i-2816)=i by omega] at h
              exact h
        · by_cases he45_47 : i<3008
          · by_cases he45_46 : i<2944
            · have h := newPg45 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
            · have h := newPg46 ⟨i-2944,by omega⟩
              rw [show 2944+(i-2944)=i by omega] at h
              exact h
          · by_cases he47_48 : i<3072
            · have h := newPg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
            · have h := newPg48 ⟨i-3072,by omega⟩
              rw [show 3072+(i-3072)=i by omega] at h
              exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
