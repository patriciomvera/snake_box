import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x13785773e90f9bb07ebed46b828f3bfc2a90d391100d28f353e503450d103433e80f8d3e14f833a5ce7b39e07272dc0b6f1b9abec3060b7208f823f09048be0908c160cec33106fc3ec077c30daf2c57914f810a15e85330d3033200140060d343390cd03330c8c3210c803180c5c316 else (if page < 2 then 0x35f580361a969f4b998644c093015a656944b90c172e6cb9a5d70c14304d10e442cb9955ecbdc2f6d0db2e5157755d4bda4368bfc43e0b9659f0bfb43dcbd7435954fb1c2c56b126c225b5d67e59e49b426d49cc26dc9b83f02c48b086bef57cc8cc23388fe2346c201310f5613184f4 else 0x24949132465a6b7d09a6779bde6d20cc7f46f488127491bb42095de46f15d14744ec9b7799a8616c459616845a07172c9ab1fac2510e8467113c3c77132c99b12ec24afc9a0e0bbc2e40d95a4b0d69a490d603576a880476961a4768fac7cb1c6c57b12ac23afc4d6b35b53863650d85)) else (if page < 5 then (if page < 4 then 0x3a3a0337994e91827de6880b4e9379aa02f82620dc77c60da7809e007faddf082ca0a17541d4c7d01f3e74c6034324cc9180c8c8d3149bf13200c7f7cc9bdd3224c887f89be931f5f27b39ecbcb276c76b0a2bf6274c9d527909d62761acf6b3acceb2eec9cb1d6c27afd5f342430910 else 0x57b1f5786a95e97d4a30ab416ceeb3a6cd1b2fac9fb20ec78b17ac51b0aabf84ecd3d14f293c389622474cd135878653338915356785d34c86e934f784e208b2aabd6405115446b5c10454d1aa45461e54691c0a46791a086dacedb3a2c9eb20ac5db0a61803860e29388ce943a29e6e) else (if page < 6 then 0x663999f85ad9a885ce17cb442c8661ed8828375883838ed0fb3c2cebb286c7ab0b2bfa5fbd7ea5e823138836d0eb3beceab2feca0b212c79b14ac2b5c8601d5d057385cc572b87a56bf5b596be5af16d55af56c77fe23605b4a00486f96cd8c355c857c9f5b571d5ee7d615c65779f4b else 0xa0ce7449fb273b98d4b152c64b2f2c84cb932e0cbb32de78027ae612983e7cb983a60d9f1e7c6983278924ac92d96927949e2a5a0967e7849e0e59e98ac68e1a4c69a9d1671a9bf4526981c5c2980a60198003770dd437466419a266119aa85d99896666165663199c85a19a685c59b0))) else (if page < 10 then (if page < 8 then 0x594564b59167d65b767dca3ea7d5a3de7d3a5ee8f6a62150654e55075449604580e970503e972a5c53d34a2928e4a7e8f49c9e72547da63d419d09841a506a41c11ce470e66c47328eb3de0ff0987661c3fba61b9868ff2a3a26193920e4f3a7a7469fd673e9cf68229d067409fa673a else (if page < 9 then 0xa84aa11a12d90463f19b666c99bc66cd9b7a58e85466fd9b5a6e29e9613189ca0e694ba0ed898a53a836626e9a9a0e294aa73e94ca69974b5e0d7895dfe7ff5e3d782a015788a4327fe5e31780a009786a4227fc5e2e987a006907a01290b9ff69a4a00e90aa616800a41a984a68a7c2 else 0x7c2e7a79e99e957a5aae1ab76adaab6675a79f27537a0e752a9967559d42a5f9d61e829d46a617731db576d9dbd7429ceb7381d799c2aa857206a82a9b66416dc9b736dd9b826df1c1f709dc2aa922a0f6b89ae0988e622a92a6216895a2696e1a7c6a0a5b669eda8096d2a1769fe5b3)) else (if page < 12 then (if page < 11 then 0xa9be914a9bab4f87d2911a45ea71a45aa70ad621b2a14615785021858606189860a18c861a183863a187862a184863e18ba19e0cc83c2aba83d6b0baada08d830282faa7a82cabcaa9aac7e04ba02a810812a809a9b2a69a032aeea9a2a6aabaa7c37ed5fb67f0a7e09f89eff7c4df01 else 0xa6b29b28dae36fa6b69af8dd69b3ac46b5eac3eb8f8c6e3408d12348a64a994abd63438d1e991a64eaf48d36998abe2b56a65a995abda306a5822d68b462cd8b323028c0623c8986954a55a25c8982266a566ac0aafab7a87fa1cd872a1f087ce1f6a44e1f2a44a1f9a462a72a442915) else (if page < 13 then 0xd4e53a94e69f5951a9f6ad0e9f7ad129fcad1ab89a7e29fbad1654da7f6b47ae2ab48ae2eba1946e51994a652da7aa531a7b2532a7beb3da7c6b85a76e4b392be4ae92ae4ad903242fa7569d7a766b7dae469b48fb23e48f8e3dd8f863df8fea3fd9012402900eb9e8da236ca6ba36e else 0x660d98265a9934648988161e587857715d9570959b564919a4665197462916d453513c44ad11943b4fe33f70fce327cc9e3274c9c326cc9a322cc8231a4c583114c3f30c8c1e301cbf52fd0bef2fb4be92ea8b8c21548532144850213884c20ec7fd1f9c7e11f3c7bd1d7870816d4355)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x228488c222c8a8227088322084a2120c8b906000c6b64ad8c22d48b322c08af22b48ab22a48a722988a522ec8a3228889f227489a22548ba223888517588b80f361668575ff47fcdff17fc1f487d1dd5d756dd5a700dc017001bfe6ff5bec6f85ad369b9a69663598b66299876619985 else (if page < 16 then 0x980e5f896b65a5965e58e962655295a630f8c25d6586a1d6488661a7881dc78483dc77881a2043fa1ad886d4f4969c9a718c5621087061ab560d804560478a4f88788431c74443152d31dad2d1429e22460613f31285810124cf4a1238f434f78f3a484520b3cdd2124804f4b3cc08ac else 0xaa2eb22ab92ae3a0a298da776826a6329cea62e939a74297d9d3e96600069059d36904a51274ea50e9019bda711a78a709a392705a38296c9c22964a36e93e9c1a8daa4d6934a37e5ac96ae8d79c8a7d19c7e8349e5a795a08e7939ac282e9c0e59a9c026fe965a61f984e6119822606)) else (if page < 19 then (if page < 18 then 0x77d552f37c568f9a065c3548a64326c23b1991e3802c10b0a5bd4b651a5cbd923fe6c0a48ce169b519013d302f638a871d8b002b66445560742697faba2981ab9eae6ae3aaa3aa82b54aa8ab7faa86b79a4eea91a4f2b7ba3ee8fea972b5ca96ab59a386a30a8bab50ad3a8b3aa3aae5 else 0x9e90824194b2b9a025c54e6c23741e107935d0dbfa11d8e01a758ff64015840af8b9808b65d4645a3d10b866d181e823576c664654c527927b93f8504926a4f25b877c69dd51c6802b53851a99914d9c1a2c6a553d8ddd8b8e64426bc46f24483f7616a4e519e953e6ecc2f34a606a4) else (if page < 20 then 0x76f90431a6c90e5fcd0561e155001bced85089613c2be17e68b6103d42690a1689c683243d7e75fc5518a2c23a573a65a80ae62a68c2190c8784bc553aa4b041ecb0e8e5c6c2659c7dd84887499b20226a40a2a92d1505134e4f5e412869f8ad2648928a4de9afc221415591a930219c else 0x3c9a21527c493133e8cd586461945ea19d38182d78b5c6d6ab5a6d68b59ed64b56ad59b556d54b52ad3d11da53c7a383f28ca46c873ca6ed1b244ed1d1c6f50848af34e3c4629bb1948888c89e4e710585c0c7ee13e684da1413bb4ef0b2607d89d72fb1b946d4491163d18ec41fe29c))) else (if page < 25 then (if page < 23 then (if page < 22 then 0x8a29af34e0e8b8194c651a2888cd936a56aa2ea29a5c94af68c79d3c417d28f499e4ac2bac9bc3d40f4f1ad268a1398b1d919171da2ca68613a1b6a58ecf0891be4a76e0644b53d18f28ebda462df16f93b20ebe3af0eb30eb9403479c41e78f1e5e600174f4dda02747e51f88750d36 else 0x9b0e58117a9b696cec6339259b6735826a87cfce0d7e18adf948c6b22b79af735ba443a30e5779a1d60793d8b3391362ce54f54ed5c9a5732bc0d55371cdc58b2c62e37f246b3799f9a3744ada822627436aa57536e586997896725c6db377ec0dee18b10541a2a4464bc68b618c462d) else (if page < 24 then 0xaf66847c651e417905ec5f3d4d0534d532593177c17764c723686362c35b59195557fa2fe2ae53916a417acb3e17b45de895c2c49a886b93cba09c37a65826d298f52cf4aa88a25b2d19a88f669e4b312bfcda7110171f97697eb95e22a354e04e55c4e32f10f88b65c5044d2bb8924 else 0x95d19911a8649185ba6cba13868886b85ee1a24b4a4f2d2fe643465a63755d28fa1b106c3cb4992e8af746a0e106d6db668de822c92916d36ec0e7a2f092ef0a15b6872f06b18ab18f14e4908d8a2cb4707f10498b263e000a687ca1ed2cb573d5c04ec0ae27940b7486421938f5c72b)) else (if page < 27 then (if page < 26 then 0x8e5647408ccd682d888c7410a88a6db071c354108795ea8c1601e4fd363a5f94a9a1502b61f2a1f7a4732a7cd4135216c17e885fc2404db06d7d08608b8bb841d5b9658c5ee641f07ba07be88e7c8926f782108a60893904e55b9764393cf4ff22bc86c4ab02ae5b956390cc663865e6 else 0x90d95250761e8d359e4928e364976e188bf667932e3590d6392f98602c9e614924cd99357a4b69271ca241363c9547dd034e68222088e49009650bc2d30d8b18e063284d864b8eadb5c17e468019fa38e0a8246a089e3e5183d51d1938d478ede8466d3648735c8b2e185a4bb97ae592) else (if page < 28 then 0x6d75f9e22a85d322c48981abc8b723413ac92e08bc221c891175489722581244e2d0dd7388748095d5572cd01dc08f5cf60a00282215d4bd411a12366855c153a4afe2c087784cb4b0b207075d33d13cd6caa59108e06a01a157d28eb269d79b25e373b860b73ce437092643a6ebd39d else 0x2e35226c5cf22c831222908880fec314)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x1440421260c6115170739457498699bc98024649e70935a9e7e5cac10ce0ce7273893d251265a26309c5185e6a418609a726a025225d4973627c9e624b94f01abc6060cd436556049691e589572490b51095833915da68818b89460cda78529809a4271e599093ca1d25fca1e106ca1f else (if page < 2 then 0xc1614fac1609efc161a4c27a705818adac0c160913096f058269490bc163058c16305832e0932c163058c160990270b0582435734c16305827349203c20972c16061f98f8eeb284dae50cdc94e2698974c163058c163058c160a19000423626249b0260473799c4333918c96f0cb04ec else 0xc1609f455b455b25047411cc86b7c16073fc1607312dd49bbaac0628283e8de10806291854a255c4891a3c70a3d278c9f915d479b1060a1c275c861127025824f099a289c9a3c1602501d0091224c09092dd9886281c4232758942263e63f282c98823642a126089b89a6d8282dcb058)) else (if page < 5 then (if page < 4 then 0x1ccf0587eef058094647a2762a622418a1a254cf472dec9ec55d4f46265f05827317c918389d427c493526149eb25706262577058474b05894b7058259e655284927e24630587a2f0582534243527062f29949f82b0c2372658a3e25f96ad2550a2626e9d231c18b6e2aa3058280f058 else 0xc16305826342a06b468f12667058c160311268b058c16305899af058c16305856154951bab0583c7492b283462c26558532683058188c71f182667418b492d249637e5590a6700aca20c161714c1628dac160a16525ca092720797c1630585258a04288898e245c9aa186b058243034b) else (if page < 6 then 0xc16060fc160a4d26856b8290f058c1618da2564f541bb09cb28909dcc1609ca24999b3c160a1541a099f245305881fb0581d6e084c163058c16076f2755739c163058c163058c1630582704b74271b058c16305827b8a47c160a2124d09b36a9f058c160419c163058c1630589a9c9c0 else 0x3d58f3328e4994c1630581873058c16263a36224f8c160738c1612bd184f058c163058c163058c16305825f499ec160605c163058c163058c1627a4a2361795b0c96e18586dc3c849f518c0720c1604b8512e50f2a6899b278247cc16051ec163058257f058c1609d1c160d74243c625))) else (if page < 10 then (if page < 8 then 0x26fb05886809bc245b058272705824aa6306b7d44c96b1a9fc16095000b3058c16022c26f425d186cb702d6ea6c199525708e0a48707c943c16024cc161d13c16049b0858a30c160a2f44e022d50b49ed11a897728db0581a4305827ce8c327889f01b3473626487301d947990780a42 else (if page < 9 then 0x2587058c163058c1609d326a7058679f058c160a0528b2712c163058c161a4b25795abc163058c163058c163058c163058c163058c16092cc16091dc163058c163058c16091f9b0b05857b0b91c16092918c705824e86b6c160931c163058c160915c16305824bf05809046ad9aa09ff else 0xc16305894c7058c160936258b058093b058264c945c163058c1630581f3f058c162bd724ff058c16062224130588e73058c163058c160a06c163058ab8b058c163058c163058c16094bc161b6427ef058ab13058c163058c163058c160a0e24a09580cc9ea1c163058c162bb12a63058)) else (if page < 12 then (if page < 11 then 0x1467058c16305870ef058c163058c163058c163058c1615878be7058c163058c163058c160a40c163058c1609fdc1630582500621255b058c163058c160b501823058c163058c163058c1609af966f05828bb058c1609c4c163058c160952c1612c92b0b058c160948c1630589673058 else 0x2647058c160f6cc16094cc163058c160a2aa333058c16305828b7058c163058c16073bc163058c16096dc163058c160a00c1630581cd4127adf3058c16091e28a3058c16305826c7058242b058c1630583d13058c1609ab2775b319a7b058c163058c16096cc1609e4c163058c16073e) else (if page < 13 then 0xc16305825e7058c163058c163058c1609dac161dd1c163058c16305825f305826bb05826b684a25d8b8d3c609de277c73cc160960c1609d2c1606662e33058c1630584723058c1630582932ab618906107bf7058c163058c163058c1630582447058c163058c160a3bc160a3c993b058 else 0xc161d7bc163058c16305826b3058c160f41c163058c163058c1630582015b62c1609b9c163058c163058c163058c163058c163058c161579c1630589a2b058c163058c163058c16270b55d30587bc136dc163058c163058c163058c163058c163058c163058c163058c163058c163058)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0xc163058c163058c163058c163058c163058c163058c163058c163058c1630582833058c163058c163058c163058c163058c163058c163058c163058c163058c16305886ff058079099c5433058c16132f241ca29c16305827970582a4095bc163058c163058c163058c1608cdc163058 else (if page < 16 then 0xc163058096557ac163058c163058c163058c163058c163058c163058c1630589543058c163058c163058c163058c163058c163058c1625b5c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c16305826c8a9324fb058c163058c163058c163058 else 0xc163058c160a3f28c7058c163058c163058c161259c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c16031528c8734c163058c162786c163058c163058c160426c1628e427a0295c163058c160b73c163058c163058c163058c163058)) else (if page < 19 then (if page < 18 then 0x1cf70581ceb058c163058c163058c163058c163058273f058109e7cfc163058c1630582a58fbcc163058261305855ef058c163058c1630582557058c16305808cf058c16305862d3058c16305825c49dbc16094f99c3058c163058c160f19c163058c163058c16075c350f058c160947 else 0xc163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c161269c163058c163058c163058c163058c163058c1630580954a38243b058c163058) else (if page < 20 then 0x602f058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c16305824cf058c163058c163058c163058c160619c163058c163058c163058c163058c163058 else 0xc163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c16305825c3058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058))) else (if page < 25 then (if page < 23 then (if page < 22 then 0xc163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058 else 0xc163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c160ef4c163058c163058288f0582677058c163058c163058c163058c163058c163058c163058c163058c163058c1630582b23058c163058) else (if page < 24 then 0xc163058c1630581853058c163058c1609b5282305824ef058c163058c163058c163058c163058c163058c16305853ef058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058 else 0xc163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058)) else (if page < 27 then (if page < 26 then 0xc163058c163058c163058c160607c163058c163058c163058c163058c163058c16068ac163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c163058c1630584303058c163058c163058c163058c163058c163058c163058 else 0xc163058c163058c163058c163058c16305828d3058c163058c1606b2c163058c163058c163058c163058c163058c163058c163058c163058c16305828d7058c163058256b058c163058c16305818ab058c163058c163058c163058c163058c163058c163058c163058c163058c163058) else (if page < 28 then 0xc16061d1990a11c163058c1630585c6b058c163058c16305824e7058c163058c163058c163058c163058c163058c163058c163058c163058c160b9227f3058c163058c163058c163058c163058c163058c163058c163058c163058c163058c160a10262894ac1609f2c163058c163058 else 0xc1630582527058997a65f285f058188061ec1609f6c1630583c03058)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then (0x4b815c06e01f00c005e0260076f01f80bc01fbc07e02f013fe02f015809e52119948447a4152069014ca00d003801800a404c0240044a015006801c00c00520260124a015006801c00c00520240045481a4052009a903480e4053a4072029004d481a4052025a903480a404f520290138027480a404e009e4052027004fe037017809e9c06e029013d380bc052027dc05e029013f082840c2021c1050810404342061020808708104042011a102080840338408202100ce1010806402319088dc8264072019c205901080663005801c008003201600a00223009801c008003201600a00223009802c008003201600a00223009802c00e004001900b00523009802c00e003201600a0022640b203900ccc81640320099901080640131002800c00400110070030011100480140060020008803801910048014006002000880300110804401e0098784277813c05e00f91047804401f0e047013803c010007802800d1e04f017803e780bc02200fd20490148027901480640130804401200300100048018009080440120050010004801800912049014802624092019004c480a40320099202900c802624092011004c480a402200992029008802624032011004c900c804401348064022009,0xe5b0df70dc90d9b0d6e0d580d420d130caf0c4b0be70bb80b890b5b0b2c0afd0ace0aa00a730a460a1709e809bb098c095d092e090008d108a30875085f08300802079e073a06d60672060e05df05b00581051d04b904550428041203e403b50351032202f402c60299023501d101a201730144011600e700b8008a005b002d0000) else (if page < 2 then (0x140060020008203c01c00c00418204101f80f70417e04101fdf81fc07e037bf01f80dc05f7e07f02080fefc08203f017ff02080fc05f7e04101f80dff810407e0378203f01b80bee40f203900cdc80e4052019f20390148066e40f204101cdc8104072019f204101c8066e4082039014f902080e40530407202900cdc81e4072035b901c80d4033e407203500cf901c80d4053c80d4052019b902080e406be408203901ac101c80d403304072035014f901c80dc033e4072037014f20370148067c81040720378203901b8066080e406e029e406e03500cf203701a80a6080e406e0359b84d66e12f9b84a66e119f705b81dc06fe40ee03901bc101f80e406f3603b00f8070037019009802d3605b00f8070037019009802d3605b01d807c03801b80c802d3605b01d8070037019009802d3605b01d807c037019009802ddc07e037013cd42533508ccd4223ea0b503a80d66807401e00e006a0320120052680b401e00e006a0320120052680b403a00f00700350190052680b403a00f006a03201200525e1199702b807c03001780a804c00e9702b80dc03e01800bc0540269702b80dc03001780a804c00e9702b80dc03e01800bc05400e,0xdc10d5d0d2e0cff0cd00ca10c720c430c150be60bb80b8a0b5b0b2c0afe0acf0aa00a720a430a1509e709b80989095b092d090008d108a308750847081907eb07be079007620734070706da06ac06960680066a0654062505f705c905650501049d043903d503a70391037b0365033602d2026e020a01a60190012c00c800640000) else (0x5501a807402e01600aa05200a5501a807402c01540a404400a5501a807402e01540a404400a6a81d40aa045d503a81740abd40ba055022f083440c2051d103881840a3c40c2051008e10288124023c40c2051024e10288134023c40c2051026e10288134093840a204f008f1030814409f840a204f024f1028813c09b840a204f026d3c283c40de051027d3819c06e02f014009e04a0236f02f813c01fbc09e047007ef027812c01f7c09e04b007ef02f813c0974d0a0d3426f4d08cd3019806c028013409404400653019806c02e014009a04a00653019806c02e014009a04400652819406a02d01380960420056b0278134097490a0d242534908cd242234806401a00b005002481180894806401a00b005002481180114806401a00b00500248110011920690248027240d2049022e902481140139205902481168812408a009920470228026b813c092047a203100c80540240114084004c502a813408b8a0550248116a8134092045a084de82135a084be82129a0846682111a0020008203e01e00e0060020a0030008203e01e00e0060020a0030010004101f00f0070030a0030010004101f00f0060020a0030010004101f00e0060020,0xdcf0d6b0d070ca30c740c450c170be80bb90b8b0b5d0b2f0b010ad30aa50a770a490a1b09ed09bf09a9097b091708e908bb088d085f0831081b080507ef078b072706c3065f0631061b060505ef05d90575051104ad047e044f042103f203c403960368030402d502a602780262024c02360220020a01f40190012c00c800640000))) else (if page < 5 then (if page < 4 then (0x1c206102c80878410206102cf081840b2051e10308174043c20810308177840c205d028f081840ba059e1030817c043c206102f8147840c205f02cf081840be05de106f81840bffc0be057027ef81fc0c205fdf030817c09ffc0c205f027ff030817c0af840be057027fe83740fa05de106e81840bbba06102e8137e81840ba04ddd03081740abf40c205d02ae102e815409bc20d90308167640f205900cec81840b2019d903c81840b3e40c205900ce102c8124033e40c2059024f902c8154033840b205500cf903081640ab840b2055024f902c815c033840b205700cf903081640af840b2057024d902b8154033840b205702ad5c2ab570a4d5c2835709ad5c23357088d580ec05e02c015c0a404600b5581ac05e02c015c0a404600b5581ac07602f01600ae05200b5581ac07602c015c0a404600b5581ac07602f015c0a404600b6b817c0ae047ee05f02b811eaa14daa8526aa141aa84d6aa119aa8447c81d40b2055aa01d00b805802a8148088014aa03500b805802a8148088014,0xbf10bc20b930b640b350b060ad70aa80a790a4a0a1b09ec09bd098f09600931090308d508a708780849081a07ec07bd078f07610732070306d406a506770649061b05ed05bf059105630535050704d904ab047d044f04390423040d03f703e103cb03670303029f023b01d701a8017a0164014e01380122010c00f600c800640000) else (0x7d03c81d406bf40f207502afd03c81d40cbe40ea07301af903a81cc0abf40f2075039dc42c3710abdc42ab710a6dc4293710a0dc426f7109adc425f71094dc423371088dc010007103701b00d00500185c01e008003881b80d80680185c01e008003881b80d80500185c01e008003881b00d00500187f83bc0fe06ff107781c40dffc0de04f017f781c40de02fef03881bc09fc40de04f017f781fc0e206ffe07103780bff81c40de04fe206f03380bff81c40de067e206f03580bf881bc0d604ffe07103781aed2145b48426d00e803c01a40cc06402400a3a40d2049014f481e40d2029e903c81a4093e40d2049014f481c40d2029e206902480a7a40f2071034f903881a4053e40e2069024f10348194053c40d2067014f903881a40cf610abd842ab610a0d8426f61097d842330107082040c36004001840bc05c02c01400416007002000c205e02c01400416007002000c205c02c0140041c20810308087840c2051010f082040c2051,0xb5f0b310b030ad50aa70a790a4b0a350a1f0a0909f309dd09c709b1099b0985096f0959094308df087b081707b307840755072706f806c9069b066c063e061005e205b405860558052a051404fe049a046b043c040d03df03b003820353032502f702c9029b026d02570241022b021501ff01e901b9015500f1008d005e002f0000)) else (if page < 6 then (0x2040fe061020c081fc0e20418103f81c40c30207f03c8106040fe079030c081fc0fa061bf85c6fe137fe07702f80fff81dc0de03ffe077037817ff81ec0de03ffe07b03b817efa171be855efa155be8506fa135be8466fa111be03f010007d03d01b00b803cbe03f010007d03a01b00b803cbd03e80fc07b03901a80b403afb03f81ec0e7fc0fa07b035de42e3790abde42ab790a4de42837909bde426b79094de42337804001e40ec07403401600717807c02000f207603a01a00b17807c02000f207603a01a00717807c02000f207603a01600717807c02000f207603401600717807c02000f20740340160071e40ee075034fb81dc0ae037f703f81dc06ffc0ee05701bf7039815c06fee07903b80dfc81dc0ae037f207703380dfc81dc0ce057f703f81e40effc0f207701bff03c81dc0affc0f2077033f903b81cc06ffc0f2077039fa81d40aa035f503e81d406bea07d03a8157e81d40aa035f503c81d406bea07903a8157c81d40aa035f207503280d7c81d40ca055,0xbc60b970b680b390b0a0adb0aac0a960a800a520a2409f609c8099a0984096e09580942092c09160900089c083807d407a507770761074b0735071f070906f306dd06c706b1064d05e90585052104bd0459042b03fc03cd039f03710342031402e602b80289025b022d01ff01d101a301740145011600e800b9008a005c002e0000) else (0xe1060828413fc20a104f82478414209f04cd0827c132091d805c028013209604a02236014009904b0250110018d805c026412c0940440063601700a004c8258110018d805c02801320940440062e413209500cd0826412a019a104c825c0333209704a80668413209704aeb02d813c097049021802dae0b704b821edc13e097043eb82dc132097d704c825c10f6e09904b821f5c13e09904bdb827c1320979f04c825c10f720b504c82575013809804a8248108014d405a027012a09204200535416a095042ea82d413a095d505a826412baa09904a8216d4132095042ea8274132095b504e826412b3a09904a8217401600a00488238118088b0050024411c08c0440043401600910470230110010d0058028012208c0440043441620a1048d8828412208fd1048823c11b9c0ae04f023c1140860076782bc11e08791047821c01f9e091047821ebc12208f043cf824411e087c9044821c01332089043802644112087004c04102061020c04102071020c081c40c20418082040f20418082040f20618103c8184083020790388106040f2071030c081f40c20418103e81c40830207d0388186040fa079020c081f40f20618082040fe041,0xdc00d910d620d330d040cae0c580c020bac0b560b270af80ac90a9a0a6b0a1509e609b709880959092a08fb08cc089d086e081807c2079307640735070606d706a80679064a05f4059e054804f204c304940465040f03e003b103820353032402f502c6029702670237020801d801a80179014a011b00ec00bd008e005f00300000)))) else (if page < 10 then (if page < 8 then (0x3d817c0b805b82c812c036f605f02e016e0a604b00dbd817c0b7059029812c036f705b829c12f7e0b704b80dfdc17e0b704bfb82fc16e0a7bf05b829c12fee0b7059829edc1660a704bfb82fc16e0b3bf05b82cc14ff20f505c82d6f01700b50590290128034f405e02e016a0b205200d3d01780b50590290128034f405e02e016a0a404a00d3d41720b501ade82e416a035b905b82d4167e40ba05b02cc1440920197982dc16a0b3bb05b82d4167e00c005882b81500900185f02c015e0aa053023805ddc0b005782a814c08e0177702f81600af055023805dde0bf057829efc15e0a7047d782ac14e08fea05d02b81560a204500aba01700b00548298148088b805802a414c0a404400a3a01700b00548298148028e805802a414c0a404400a3a01700a90530290110028e805c02c01520a404400a3a41720a9014dc82a4112029e905c82a4113720b105480a6e416e0a9053f302d815c0a7051021804d6e0a7043809f9c15e0a7043db82bc14e087a9053821c04fce0a9053821edc1520a7043d782a414e027e705782a414f5e0a9053821f0014209e04e0260120020e0060028413c09c04c008384142091010f08304142091e10608284133c20a104c824704142099048f0830414209de10508274123820a104e82478414209d04cd08274132091,0xf1a0ec40e6e0e180de90dba0d8b0d5c0d2d0cfe0ccf0ca00c710c420bec0b960b400aea0abb0a8c0a5d0a0709d809a9095308fd08a70851082207f307c4076e071806c2066c061605c0056a053b050c04dd04ae047f042903fa03cb039c036d033e030f02e002b10282022c01d601a701780149011a00eb00bc008d005e002f0000) else (if page < 9 then (0x7283341920c5d5066832418b0006082f81780b80580282000c105f02f01600a00204001820bc05c02c0140040808304142041c105882840830106082e4083820b90508107041720b1020c041820b9058e082e41620a180830417e041c105f82840830106082fc1730107f830417ffc0bf05d02d815c09e01f7f82fc16e03fff05f82dc13ffe0bf05b82bffc1820bf04fe082fc15e03fff06082fc15f820bf057827f0417e0b701fff830417e0b7c105f82dc13f820bf05b82bffc1820bf05de082fc1760afc105f82ec16ff00c005c82d816809801c7c82e4132039f905c82a4073720a904c80e7e41720a904cfc8304172039c105c8264073f20c105c8267041720a901cfc83041720a9c105c82a4133f20b905a80e6e416a09901cfc82e416a099b905a82a4073f20b905a82a6e416a0a904ce082e416a039f906082e416b820b905a8267041720b5054fc82e416e099f905c82dc153720b70548267e41820b905be082e416e099c105c82dc153f20b905b82d6e416e0b504cdc82dc16a0a9c105c82dc16b820bf05c82dfd817c0b805b82c814c096,0xcb30c840c550bfe0ba70b500b200af10ac10a920a630a330a0409d409a50975094508ef08c0089108620833080407d507a607770748071906ea06bb068c065d060705d805a9057a054b051c04ed04be048f04600431040203d303a403750346031702e802b9028a025b022c01fd01ce019f01700141011200e300b4008500560000) else (0x3d01b80d806a8310128054f506a831412bba0d50628257c81b40d40698308124052f206d03581a60c2049014bcc1b60d7069f9836c1aa0d3f306b83541a7b60d706a834fc41c20d1048e88324122051f10688324123c20d10648147841a20c9048f883841a20c9e10688334123a20cd0648247841a20cd064f0834419e091d106783240a3a20cf0648247841a20cf064f703781a00cf065031809dbc0d0067832818c08e02777034019e0ca063023809ddc0de068033c18c08e0277603701a00cd0650310099d80dc068033419408c0267603701a00cd0620230099ba0cd0628137341960c5046f5836c19a0cbcf066832c097d60cf066832fe41d20d9064f403601a00c90630310111b00d006483181880880247403401920c60620220091d00d806483181880880247403601a00c90630220091d00d80680324188088024648314112049e90648314093d20c90638127a41a20c9063f4832418e0c5d7063821c08f920c7043811f9c1920c7043eb832418e087e706b832418f9e0c9063821f901980c80628308108044e406a032018a0c20420113941aa0c5042e6831410a045d5066831408baa0cd06282172418a085022ea832418a045d5064831410bca0d50648317341920c5022e6832418a085,0xe7e0e280df90dca0d740d1e0cef0cc00c910c620c330c040bd50ba60b770b480b190aea0abb0a8c0a5d0a2e09ff09a9095308fd08a7085107fb07a507760747071806e906ba068b063505df0589053304dd04870458042903fa03cb039c036d033e030f02e002b10282022c01d601a701780149011a00eb00bc008d005e002f0000))) else (if page < 12 then (if page < 11 then (0x7c83a41ca0c9f10748394153e20e90728327e41e20e9072f4839c192069e90738324153f20e907382a7e41d20e7064f883a41ce0a9f1074839c193f20f1074839fd81dc0e8073831814c0668003841bc0dc06c03401410007083781b80d80680182000e106f03601a00a00304041c20a1030f083441420618083841a2061e106c82840c30107083640c3c20d90688187841ba0a1030c041c20dd030f083741a2061e106e83640c3c20df0508186020e106f8187841be0d9030f0837c1ba0a1fe070037c1b40ce04f017b7c1ae0cf02fff83841be0cfe106f835c0bffe0e106f835f841be0d7067fe03801ba0da06a02700b9fa0e106e8177f41c20dd04efe83841ba0cde106e835413bfa0e106e8357841ba0d5066fe83841ba0dbf906c83240b3f20d90648267e41c20d904cf08364192059e106c8324133f20e106c8327e41b20d5064f083641aa099f907083641abc20d906a8327841b20d7064f083641ae0d5f606f03601ae0d2063025b781b00d7069031812c056f606c035c1a40c604b015bd81bc0d806b831812c056f706b831c12fbe0d7069825f701b00d50690310128054f406e03601aa0d204a0153d01b00d50690310128054,0xdc30d940d650d360d070cd80ca90c7a0c4b0c1c0bed0bbe0b680b110aba0a630a330a0409d409a509750946091708e708b80889085a082a07fb07cc07760747071806e906ba068b0635060605d705a80579054a051b04ec04bd048e045f0430040103d203a303740345031602e702b80262020c01b601600131010200ac00560000) else (0x7b83cc1ae0b7ff07b83cc16ff20f705b81dfe41ee0d703bfc83dc1ae0b7f907b839c16ffe0f907b81dffc1f20f705bff83e41ee0d7ff07c83dc1cff20f7079835ffc1f20f7079fc03d41e40e406a02d00e9ea0d505a81d7f41ea0b503afe83d41aa075fd07a835416bfa0f507282d7f41ea0e506afc83d416a075f907a83540ebf20f506a82d7e41ea0e505afc83d41ca0d5fd07c83d40ebfa0f907a82d7f41f20f506afe83e41ea0e5fd07a83cc16bf20f507982d7e41ea0f306afd03d81e80f306902c80e50007883b81d80e806802c2000f107703b01d00b00384001e20ee07603401600708003c41dc0e806802c00e10007883b01d00d005801c2020f107481c7c41de0e9038ff03c01de0ea07303380ddfe0ef06781bffc1de0cf057ff83bc1ce0aff107782bc0dfe20ef06781bffc1e20ef037ff83c41de0afff07883bc19fe20ef075833ffc1e20ef075fd03b81d80eb06502a80d5f00f007483981c80a80347c03c01d20e406402a00d1d20c905481a7e41d20a9034fc83a4192069f90748324153e20e905481a7c41d20c9054fc83c41d2069f907883a4153f20f10748327a41ca0c9054fc83a41ca0a9,0xd730d440d150ce60cb70c880c590c2a0bfb0bcc0b9d0b6e0b3f0ae90aba0a8b0a5c0a2d09fe09cf09a009710942091308e408b508860857082807f907ca079b074506ee0697064005e905920562053304dd04ae047f0450042103f203c3039403650336030702b1025b020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 13 then (0x1c20b5044818406a0098083f81f80f807803001010107f03f01f00e00600202020f10708306020f90708206020f90708306020f90788386020fd0708306020fd0788386020fd07c8306020fd07c8386020fd07c83c6020ff0708306020ff0788306020ff0788386020ff07c8206020ff07c8306020ff07c8386020ff07c83c6020ff07e8386020ff07e83c6020ff07e83e6000ff07d03d81bc0be03f4001fe0f6077037817c07eff07782fc0fffe0ef06f81fffc1de0df05fff83dc1de07fff07d837c17ffe0fb07781fffc1f60ef05fff83ec1de0dfff07d83dc17ffe0fb07b83be000fd07d03d01d80dc05e4001fa0fa07a03b017807c8003f41f40f406e02f00f90007e83e81d80dc05e01f3f41f40f4076037017807c8003f41e80ec06e02f00f9fc0fb07903a81b40ba03d7f83ec1e607bfd07d83ac177fa0fb07982effc1fa0fb05dff83f41f60ebff07e83ec1e70007c83d81e80e806c02e2000f907b03d01d00d803c4001f20f607a03a01700788003e41ec0f406c02e00f1f20f607a03a01b00b803c4001f20f607403601700788003e41e80e806c02e00f1f20e905c81e6020f905c81e6020f907481e7e41ea0e903cfc83dc1d20798083fc1f20f7f706b82dc0effe0f705b81dffc1ee0d705bfb83cc1ae077,0xebd0e740e1d0dc60d960d660d360d060cd60ca60c760c460c160be60bb60b860b560b260af60ac60a960a660a3609df09880959092a08fb08cc089d086e083f081007e107b2075b070406ad0656060005a90553052404f504c604970468043903e2038b033402dd0287023001d901aa017a014a011b00ec00bc008d005e002f0000) else (0x1de0e106081bc0c2041e907083040d2061020f0835418206102a8107841920c10308124083c20c5060818408a041fd07082fc0fa06101ff0835c17e06102b80ff841aa0bf030815407ff20e105a81e40c2035e907082d40d206101af0835416a06102a80d78418a0b5030811406bc20c105a8184082035f907082a40f2061014fb838415207703080a7c41c20a90388184053c20d705481840ae029e106682a40c204d014f0832415206102480a78418e0a9030811c053c20c10548184082029e105f82a40c203f014f082d415206101a80a7c41c20a7038818404fc20cb0538184096027e1060829c0c2041013fc83841320790308067dc1c209903b8184033ea0e104c81d40c2019f107082640e206100cf7838413206f0308067a41c20990348184033c20d704c81840ae019e106a82640c205500cf083341320610268067841920990308124033c20c704c818408e019e106282640c204500cf0830413206102080678417e09903080fc033c20b704c818406e019f905a82640f203500cfb82d413207701a80678416a09903080d4033ba0b504c817406a019d705a82640ae03500cf082a413206101480678414e099030809c033010708244102061008fe838412207d0308047e41c209103c8184023ee0e104881dc0c2011f107082440e2061008f483841220690308047841aa0910308154023c20c90488184092011e106382440c2047008f083141220610228047841820910308104023c20bf048818407e011e105482440c2029008f0826412206100c8047841aa08f030815401fc20c10448184082009,0x124111f811af1166111d10d4108b10420ff90fb00f670f1e0ed50e8c0e430dfa0db10d680d1f0cd60c8d0c440bfb0bb20b690b200ad70a8e0a4509fc09b3096a092108d8088f084607fd07b4076b072206d90690064705fe05b5056c052304da0491044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000))))) else (if page < 21 then (if page < 17 then (if page < 15 then (0x3b009fc027d009d3009e6013b804ea0138d006cd00880364c0273003cc00bc08ddfb10d63fc07e009fe01f0027f0078009f801c0027c0060009eb0158027a8054009e701380279804c009e401200278601386013c0020004ed806c013b401a004eb805c013a8014004e8c0271804e600300139000980422c0273005fc83c41c20790388187dc1de0e103b81bc0c3f20e106b81e40c2057f5070835c0ea06102bf783841ae06f030815fa41c20d703481840aff20e106a81e40c2055f107083540e206102afc838419a0790308137d41c20cd03a818409be20e106681c40c204dfd07083240fa061024fc83841920790308127dc1c20c903b8184093e20e106481c40c2049ef07083240de061024f0835c19206102b8127841aa0c90308154093e20e106381c40c2047f907083140f2061022f0835418a06102a8117f41c20c103e8184083f60e106081ec0c2041f907083040f2061020fb83841820770308107d41c20c103a8184083e20e106081c40c2041,0xb8e0b7b0b690b570b430b300b1e0b0c0af70ad60ac10aaf0a9d0a850a6d0a4b0a290a0709e509c309a1097f095d093b0919090408f008ce08ac088a086808460831081e07fc07da07c507b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000) else (if page < 16 then (0x97047821f1c112087c505282171412a085950468217141120859504482170814409204502181090e085f6077039f703a81cfe81b409bf40da065e206d026fd03881b7881b40cbf40da06bf606b025ef03580af781ac097ec0da06bde06d035f7033809fb819c08fbc0d2067ea065012f503281174819408be6073eb035f3819f940cbf407a035fa04101ec101e80d7880c4023c408203182031008f101880a710148046080c4053c406202fc405e01182031017e202f014f681b6f407b62031da00dda03df401bb404b28037d012fa031c404bb4057e80aeb012d580af580bc0574a025d4052025b6013,0x750072e070c06ea06c806a6068406620619060405e305c205a10580055f053e051d04fc04db04ba0499047804570436041503f403d303b20391037c03670352033d031c02fb02da02b90298027702560236021501f401d401b30193017e016901540140012c0119010500f200df00cc00b900a50092007f006a0049003400140000) else (0x6d834c197f60df06def836c1a7ba0db069fe82f413bfa0bd05afe830417b820bd04ee082f416bfa0bd05dde82ec16bf60bb055fd82fc1777e0bb059f882c4123e20c1058e082c4123e20b1054d882a4123820b1054f882c415f620af048e082c415f620af054f602f01600aa0520233b411bda0bdbd046f682969411b7a0a5ed058d88236f4163620a5ed055d58236ac14b620abeb05782af9416a0a5b50528216a414a085b50548296fc13e08fbf04f825e7c12e08fdf050827f7413a095bd04e82577414209da104e82576817409e04e0248115b609dcd04e82373411a085cd04882367412208d9104682171c14e087c704b821e9c12e087c7047821e9c11e087,0x80b07e907c707a507830761073f071d06fb06d906b7069506730651062f060d05eb05c905a7058505630541051f04fd04db0492047d04680453043e0429041403ff03ea03d503c003ab03960381036c034a0328030602e402c202a0027e025c023a021801f601d401b2016901540132011000ee00cc00aa00880066004400220000))) else (if page < 19 then (if page < 18 then (0x3981ac0ce063830810c057027fc83541780b805a8290132034b003800fa07103081780a004d0104001820bc05c028008003f01be102d414e0a204c825c12a0920456102d414409904a8248114086f405c02d416409401a6102881320920488228113b00d605c02d816a0a004e826412401800b4001fa0f907403601700b503c64830814409904902281130007f83e41ec0de06c030817c0b805a82880fc078d806b82e0140099048821c031b00d706102e016a0a2050026412408a0440063f81f008003f81e40ec06e03401780b003e01c5801c008003081540a004d0100067841920b005002441180880085e01f008003c81a00aa03801a8066680b403a00e006a03200a7f83f41f609e04e0248115f40be05e02ec1640aab0038010006102f01540a0020fd070837417409e049022bf41c20c105f02f01600a00204a015006801c00c0056029013520190079034015c0a004f0248022e20e004001840bc058028008220090027813405e020008c001e20e807083341600709402a00d003801480980110006082f816a0a90205e01f008003f81e40e806801b80d7701a00cd0650310099e60d3059fd83cc1a7ee0f3059fb83cc1a7ea0f3069fd83d41e7fa0ed066f6839419bfa0ed072f883b419bfa0f1076f683ac19bfa0ed075f5832c157f60eb065f783ac157f60ef075f3831c14fee0e7053fb839c18fee0ef073f4839c18fee0e9073f2831414bea0e5062f4839418bea0e9072f683a41cbe40ea07303901840a2fb06d832fec1b60d3,0x1166110310a0102f0fcb0f5b0ef80eaf0e590dcf0d6b0d150c700c0d0b760adf0a6e0a0b099a094308ed08a4084007ea0787072306b2064e05f705a0054904ff048e04450423040103df03bd039b037903570335031302f102cf02ad028b026902470225020301e101bf019d017b01590137011500f300d100af008d004400220000) else (0x12805401a006a0300148064011da0e705c02a4110028e805a82c015209904400a36016a0a004c8258110018ff07e83ec1c20a10490244115840a9052828812408a0435c01e007903881b00a004902080c2f20c004802000a004101c0080022008c105a82a414c0880147c832416a0a90530220051c00c004001840b805802801040780380180082800c0040010407c0380107883841820be05e02e01600a080030416a0b00500264081e20e105002441180880087e83e41820b805802800810007e83041700b00500102000c105c02c014003d01afc02a010007903a01a00b003501800a40117807c02000f207402480e0052019c804801a00c2055026812406002000880235c1920a604c82381100878003fc1820bc05c02bc0810007f83e41ce0d806482e00f14806401a00ae0500248110011c20dd06a82e813c0920455f01f808003e81e80e805c8802400da0500180080022008de06e834019e0cd063031411c04ec205482881320920450227e41aa0b805a82c8132034ee06382f815e08701769831c16c09e04b824802df60f405e02e016c0b505202881240340197d82d81660a204900caf81600af055025c1220870175841e008003881b80d80500187403601aa0d00668324110048f906e03601aa0cd06482d4132054b0038010006102e015c0aa050027f802b812008003881b00a004f01800bc04c020008ea01f40c205d01d007800c004f405e02e016a09904280d3601a00c906302200e2069014e483081440920488228113e00e004001fc0e206c030817009e03001068033c1840b005102801240910450220021da0a00488238110010f405c02d412808d01a5801c008003081540a004d0248082000f107703a01a0070c2054828812409104502276019e0c906383081700b605a828813c0990490228030016a6032418a08503601700aa0500268032e20d402e01600aa0520220053c012008003881b00a0049014808002200c8003041780b8057810007f0007f83ac1bc0cf05f027813809204501fb401600af04882301100870087b83d01e60bc05c02d4148034b0038010006102f01540a004d024d2019006803081540a004d0248023b817c0af053023805da00a00488238110010,0x195918f518ac18561800179d174716d61658160f15b9152214cb1468141113bb1365130e12b7122d11bc113210dc108510210fbd0f670f100eac0e3c0de60d900d470cf10c670c1e0bbb0b570af40a840a13096f090c08b6085307fd077306e906a0065705e6059c05460488040a03a6031c02c5023a01d701740103009200490000)) else (if page < 20 then (0x7f83b81c20d0067831811c04ee805782a414808804380a3c41920a00488230110010a083500b805802a8148088014be03f010007d03a01c40b803cf9074030816e0b0054828812408a04400a2e00f004001c40d806802480c0023e80bc05a82a413209401a50018008002080f0070019008eb0344ca02200a804801a00a003801800a40400110047f83841b80d806802800c1f20d805b828013208804380629a0fc04001f40e806c02e00f2000f1074034017a070e805c02c015208804280a3a01700b705782a4148028e805c02dc16a0af05480a3a41a80c80628308108044d0058028012208c04380429a0d402e01600aa0520220052aa0fc04001f40e806c02e00f2f80f907a835410007d0360170079e80bc05c02d415209401a7f83dc1d40e406b83081450007c83d01b00c905c02a40f1e20dc06a833419208c0267083541780a004e8216500a801c00dc06a03001780a4011fe0f107603a01c20b005781c3a183c80e5f20f106082f01700a00205c02a414c08803c81c40d34006002000f206102080f8060019fd06a82f01700b504280d3f41f40f4076038417807ce805c02a414c0880146c035c1aa0c205c028814009904902281100188003e41ec0e80648304132078c9055828012208e0085f01f807d03c81b00b8055020d3019806c02e0134092044008c001fa0e106c03341920a00307c02a010007903a015c0920350148047fc1c20df05d027012408af00600240100071034012408203801480800220088003c41dc0ec07083241600a9ff07e83c41d00b005781c3e41b00d706102d41440a004c824812208a00c7403081700af054828812408a04400a3c01800ae04001c40dc05002080f806002f0130083c015c08003881b80a003e01e80c005e026e805c02c01520a404380a34019e0af0488230110010fd07883a01a00c105801c3241840a905102481140898003f41f40e106682f00f90007f83d81cc0e406f030817c0af051027813809204501fbfc1f60f304f027012408af005402400e206802780e006002f0148080022008e806102e016e0b0054828812408a04400a3841820be05e02e01600408003f41f40f406e01f3f41e80e80728310148064,0x190f18ac18561800179c173816ae163d15e71583156b14d3147d141a13b6136c131612c0126a121411be115a10f61085102f0fd90f750f1f0ed60e650e020ddd0d870d310cc00c6a0c140bcb0b340ad00a870a2309bf095b08de088807e40780072a06930616057204e80492043c03e603900339027a0224018000f600a000560000) else (0x33818782900493089320ec03661c09600b61c09400a5d02d2828813c02200f5a62be8270039c0c1d40e607201a80cc064e8470307303900cc064cbc63505d00eb44197c184042ddc6c506d016b1a1837061746d215f6be155675130e61126e4c1176040f86030f7fe01dcfbc3b7e306cb870b4ed20460032758400101bc0da06c035c1a80c606102581240560294c02400c205002480e006001900b00440190007c83a01c20d505c01e00eba00c2054828814009d0488043941b80d5068033411804cdc05a828013a0990466e03401840c1051028013a0910084b815c06e01b80c005e02a0074a015006802480e006a029008d002000c105e02e01600a004000f0070019008e0026010005802080f007001900a0044011b00b705482801320880438063e01e008003c81d00e206c03401600a003801853019807d03601540a004d0248033f41aa0a004e82501197c07e01f40f206c02a8134083e00cc03e81b6680b403a00f0070035009dc01e007d03c81c40a004902080c3a01700a904682200517807c02000fa0790340154092038a603300d805c02a81340920119702b80fe06e02080c005e02a0074001fe0f107083701b00d70648282000ff07083701b00d70680282e010007883b01d00d005802000e206c03401400617007883bc10007103601a00a0030d806b82e016e09904a02200312805401a007003001480340117906b01d80b0057029011802d7807c02000fa079034016006a019f9074033c19a0c906102881320920450123a01b00d0064831010e048b083500b805802a81480880148003fc1820bc0578280081f20e106082f01520a00207c832416a0b00548220051f20f10708334152070,0x136a1339130712e312bf1273124111e8119c116a1138110610ee10d610be10a6108e1076105e1046102e101710000fe90fd20fae0f890eff0e750e110dae0d580d0f0c9f0c3b0bd70b3f0ab50a5209bb094a0901089d086e081707a6075d06ec0688061705a60542049d042c03c9036503010290020601b0014c00f5009f00490000)))) else (if page < 25 then (if page < 23 then (if page < 22 then (0x2000f107603a01920910387a83a01b00d406603241840a204b8248114088042015409a048a003000c204101f00f0070030ff07c83dc1d40e4061028a000f1074032414009104401c00210007883a01a00b005002441100700087c83c81d40e906483081452905a00f007003501900900290007f83f41ec0de05f0280138096049024411408703f62029012808c0440217fc1e40f107783901840a28003fc1e20ec07382c01520709a83e010007903a01a00b0038d806082dc140099044021c031f00f50738350168074f506a033018a0c2042015409b6e0b005782a414809904400a3fc1600af055029811c02eff05b82c015e0aa047021c05dfe0fd07a03b01b80bc03e6b832414009904a022010e018f805b02000f207603a016007c03801b809802d7906002a010006802080f8070030014809a8012806002a010006802080f8070030014809bb41a00a00488220021fa0fb07883a41920c205102781380920456002b810006e02080f007003701800bc05200ed805b82801320940440062000fd076035418a0bc04a81f2f00f804001fc0f2068030815c071fa0fb07303901b60c20517e83ec1cc0e406102cc14409e04e0248115fc0ae04001fc0f206e02f00dc06002f014803ba01ae0d006783241320880247b03cc16e0b5053026412c036f805401e40e806802c015c07003701780a40490007e83bc1d80e607203701840bc05101f2000fd07d03b01aa0bc03e7403541a00c90630220091fe0fd078835417809e04e024811407cf405e02dc16a09404680d3041780b705a82bc1400408003e41d00e106a82e016a078dc06803341620550248116680b403e81540700350120066000f806082f01680b0054028013004001c5ec0e406a0330190084022a581c80d406603201080454503901a80cc064021008a1207203501980c804201142415406a01d00b80560220055541e407a03b01d00e60520194641d407a03701b00d604a0154d40d803c01800a804800c86440706903400a40508644090680143b81c782f0079db0e34170038e386c60b205800c80611708660d802c6c833b05500ab6219c82a80552688ba0e803467430f0520280048020,0x18ca187317a8174416ee167d15ff15a915451493144a13f41390132c12c91280121d11ba1164110110ab10480fb10f260e8e0e450dbb0d240cce0c6a0bf90ba30b190a820a1f09bc0925089a084307ed0770071a06c40660060a05a6051b04c4046d041603bf035b02f70293023c01f001be018d015c011100df00ae007d004b0000) else (0x6d030417e0af04e02481159a0c905a8264110085d806802d4140099048822010e0180087403541a00cd0648264110048e806b8340192099044021c091d00d806683241840b0051024812208a0440120021fe0fd07d03e41d80b503e6a834019a0c90630264110048f806002000f206802c015408203801a80c0041f60cb05d02781380920457e83b01a00cd06202300c205d02ad801c008003081700b004f0106f035c19209904381fc0f207702b7c836016a0a004c822010a0188003fc1f40e907383780fda00bd0500244110010d806082d41400990440214031b00d406803301920c2047822010e05502681238018007f030817009e04d02080f00700300104001fa0fb07a03b01cc0e406e030814409e04e024811407cf907903c41d40e9061028b1016a099048822010bfa0fb07303901840ba05102781380920457f03d81800b805b82b814c09e04b00f806d0007f83d81e40f107203781840be05101fbe41b00d505a826412c08800c7f83f41f20f407602f013c09c04902280f9fa0f907883a01a00b00387e83cc1700b705a8290069fa0d506102f01700b5051024811408601a5041f008003c81d00d005801c6a8324148099046022010bae0c905c026412808804380638018008003f81840b0057026810407002f0105841980c004001700a004d0220104070020a605001980c004001700a004d0220104070020ff07883b01d00d005801c3b41d00d80680324160091044021c090010b0038010006102f016009a020ff07e83c41de0e6072030816a0a203e5801c006102b815409e04d0107b03781ae0c904c821c0adf00e004001fc0f2068030815c09a0380106c031417009904b022010a018e006f83741a80cc04e0172000ff07e83c41d80e607203401840b505802880f8070f806002000fe079034016008203801b80831016a094048822010bc00c004001840bc05c02c010407c0380105f82ec16c04101fe302dc15e096048822010f7807c02000f2068030815c070037bc03e010007903b01a00c205701c74036019e0c9048822010e048ff06f03601ae0c605b82580ad6007002000f206102a814009a020e806c03401920b004882301100870240043e41920c205c02dc1600a905102481140880146783241840b0051028012409104502200210007f83f41e80d505d027813809204501f3f818008003f81d80c204f02080f007002fff07e83ec1cc0e4061028ba01b00d506803241840a2050024812208a0440120021d00d80680324140091044021c090010,0x1cb71c611c181b9b1b381ad51a3119db197818e1188b181b17b7174716e4168d164415e1154a14b313f4139e135512cb124111b6115310c91073101d0f930f2f0ed90e760ddf0d540cbc0c660bdc0b780afb0a970a4109b7095408fe084c07c2077906ef06b3065d05ec057b051804b5044403ba03230299020e0184012e007d0000)) else (if page < 24 then (0x4a015007902480d40600290047403081700b005482981480a204c8248115f20dc06a831016a09902a5b02cc15c0ab05102481140320154e01c00900180087083601920c205c02c01440a004c824812208a00c0042820fc04001f40e805c02680f2000f907a03601700b705a825c12807801a4001f20d806a82e016e0b504c825c0f0034f907503981c80c205e02e016e0b50520288069fe0f905f02e016e0a604b00db001720a803c80e6700e004801c00600210007e83e41d00d805a826410a07dfc05a02000fa074036017007803801a8090029d00d806683241840a2050024812208a0240043e41b00d506102dc1440a004c824811408800c74035419a0c904c8244110048f907883a01c20a004882200e0010be04001f80f907b03a01b00d504001f40d805c01e00d7c81e20ed0730308145fe0f907883a01a00af0387c83d01780b504c82140697e07f02000fe06e02f015c082037f906c03401840b5051028013209204882281100180087c83601aa0b50500264110018d806803081700b005102801320920488228030010f804e01c009003800c0043c41de07f037ca015006801e80e0052008ff06d02fc16e09e04e0248115e20e106102881320920488230114010b805802a414c0880140097c41aa0cd06482300fa06102ed8010007d03c81840ae04f0268083b41aa0c904c822010be20e806c033c1920880438123fc1fa0c10578280081b00d506082d41400990440063e01aa0c906002801320910440214070018fd07883a01c20c904881c3a01b00d506803241840a2049022811008602478832414009104402140213405a01f40f203801a80a4029aa0a404c8230110085022ec035416a0a904c8258110018d806a82dc16a099044021c031fc0c004001fc0f206e030813c08203801b8082980cc03e818409e04d0220032f00f804001e40e806802b80e35c1920b70530238110087be03d41aa0b504001f40f206c02e00f3541920b5048822010bfe0f107603841a00b005781c3541780b805a82c81480349702b808203701800bc0540290075041f008003e81e40d006102a80e2e016a0b204a01f40f2075a603300d805c027813408800cc20450218108013bc03e010007d03c81a00c205501c50419806c02e014009a0440066c02dc16a09904a022010e0189a83500e805c02c01540a4014,0x1aa71a4319b9196318f318b7180617a21717168c15f515921556150d149c1405136e12d7127412041152110910b3105d0fec0f3b0ed80e340dde0daf0d580cf50c780c220bbf0b4e0b050aa20a5909f6096c0916087f082907c5076f070c06a9061205ae054a04f40476042d03ca037403030292023c01d8019c012b00c700640000) else (0x35419a0a404c8230110085e106683041400910440184083c20d006082441180880084001fa0ec070835416a07c8003f41f20f1070837016a071030c001c20de06b83541a00ba050027812408a8003e41c20dc06b834019e0a0cf06102c01440a0049024411e08a04400438181f40f2075035019b601a00c205b82d41440a004c824812208a00c0043401840af05102801240910450220021ae0c906102e016e0a2050026412408a00c5c02000f107703b01a00b004001b80d80500185f81fc08003f81d80e205e01f00be000c105f02e01400408003f41e80dc050024411c08803e00430417c0b50580280132040be03f010007d03c81b00b8035ff07e83e41ec0e806c03540f10107403841920c604401840910107403841b00c906302200c2048d706483081700b505102801320920450063f41f20f4076037018207cf906482dc140099044021c031b00d0064831011007103480a6c008003f81840b805702a8140041d00e106c03241880910440123e41e20d006483101320880244001fa0f907a03701b00c205e02e01520a203e01e3c018009004001c40d005002080e00600200088022000fd07a03b01c20d505e01f2000ff077037817c07903b80de900c8034015c0aa0500278134093800a1048810404340060028410004101e00dc060019e605b02b814e0a204300dc05f40094030015008003401040700300148080011c20d5066832418c0990440123841a00cf06682f416a09e04e024811808a0267083341600a004882200210007883b01c20cf05781c2000f906082dc1600af0500103e01e008003c81d00e206e03601a00b00380187c83241840bd05c02a414409204500a2000f907883b01920910386c03081700a70510280132096049022803120080028010407c03c01c00c00400110070022e01600a9052023c10e0288003c41d80e706802c00e1fa0fb07c83d81d00d805c01e2aa02280140060027c83c81d40e906102a4145e40f107503a41840a9051500180079030810407803701800bef00f804001e40ec06802c00d6f80fc04001f40d806102a80d6e00f003e81c40d006102800c36018a0b8050026410a018b803c010007103701a00a160091047023011006101080678181c80d406603274238181a80cc064ff07c83c41d00d806b82e00f10006082f01700b004c8184042011,0x1aa21a4c19e91993193c18cb184017dc17521706166215e5155b14c314521408138a133412d0126d12091198110e10b810550ff20f810f1e0ebb0e160d720d0e0caa0c390bfd0b8c0b290a910a2e0997094108ea088607ef0772071b069105fa05a4054d04ea04ab045503ff038e032a02c60262020c01b50152011300d400710000))) else (if page < 27 then (if page < 26 then (0x8003f41f20f606a82e01320788003fc1fa0f907303701840bc05101f220090030813406002000880228007f03e81040700370180082800c003e81e408203001000670016804101f00e006a0320148080029700af05482901100870147503981c80c205b82d41660a2f906c03401920c4054822009198090036017009e04d02200bc040011a0030008203701a80c005e020f9064830815e0a9051026412408a0146a83341520940440217f41e40ed07303081450007e83e81d80dc02080f6000ff07d03d81bc0af03f50018007d03c81040700300106783241840b70530288132092047022810fdc0be05e82bc11c02eff07e83841bc0d806803340c1b00b5054826412c0880428062f00f804001fc0f2074034015c0ab4c07803300fa06102681100230007e83e81f20e606e03081780a203e6c03081780b805b82d41520a7051026412408a01a0062800c0040010406a0300148082800c004001fc08203701480835816c097049023c0ae037f606f035c1aa0c9062830814409904902280add00c205c02a41440a004902441140880140043501980b403c81700b0055028013408803c01c00d4029f00c004001fc0f207402c010406e020e806c035419a0c90488220091d00c205482981480a2049024411402888024009a04901800800220088803c01c20d106481c008202f00cdb82d41600a90530220051d00e106b83341920c2051026412408a0247b02f81700b7054826410e036f406e03601aa0c905a82140a96e0b505802bc152088014500180080030810407c03c008c4012006102481040600110060023d41d40e606a830816a0a2f907983701ae0d50620153b817c0b705802bc1220870175c01e008003f81c40d0061027f883241840b8054829014409204500a2fc0fe04001fc0ec071030813c07df00f004001e40ec07103601a00b005001c00c3f81e008003f81d80e206c030813c07c030e806c035c1aa0d006483081440990490228091fa0f106082f8140040e0617007802000fe07903901c40a0030ff07e83d01d80c105a828814009904902280f80400194001e20ee0760324160070e0607d03901b40cdd00d806803241700a004c822010a04800c7a03701b00d506102e01440a004c825012408a02a0063a01ae0d006683241840a204c82481140488003fc1820b705002640815005a01d00a003c01cfd07c83041600a004c81033c19a0b00500244110087,0x1b801b1c1a9e1a3a19d6197218f5189f183c17d9175c16f8167b163215e91592153b14d7144d140413a1133e12cd126911eb113a10d61072101c0f850eee0e3d0dc00d5d0ce00c7c0c0b0bb50b2b0ac80a650a0f09ab093a08e4088e082b07c7074a06d9064205b8052104d8045803a703500311028701d6014c00f500ac00560000) else (0x2000fd07a03b015e0ab04f027010e07cf907a02ec16e0b504a00d33012006c02e014009a044018008002200c0046f03601ae0d4069832c18c0c204b02480ac052a0030017e04101e00e006e0300104001fa0f1070835416a07c8003e41d00e106a82d41320788003f41f40f907602d40f9f20f1070832418c08802450413005801c008003201600a7f03e41d00d806a82e010207e0388106e00f004001c40d805002780be800c003c81c40820350180082800c004001e408203c01a80c00410007e83e81f20e106a81f3f817e0b703f010407ff20d705b826412808800c7e83ec1f20e90548278138087fd07c83b01c20dc05a81f2800c004001f408203e0180082800c0040010406e0350180082000fd07a035419a0c103e4001fa0f406a833417807ce1066831014a0a10308133e41d00b505802a410e0288003e41e80e806c02dc0f1e80b705a82c4128034e106a83341920b10265c01e007903881340920410186002a012008003c814009204101c00c005202000880230015009004001a00a004101c00c00520200088023f41e20ec070835416a07cc004c02000f206102080f006001900a0022e00f003e81c40c205002480c0053b00d5064830816e0b505882881320920450062800c003e81840820380180083a01c20d806a83241840a2050024812208a0240043a01c20d806a83241840a2050024812208a0440120021fa0f907083541a00a00307c83c01d20c904381c00c20590084001f20d806b83541820b705a81e3601aa0cd06483181220880247402bc1520a0048822010e028008578280132091046021c021a00cf05002441100870084001f20f406c035c16e09903c4a015006801b80c00520240047f83f41f20ec07303901840b505101f22009003081340520200088023e41ec0f40740360182078f406802e016a09404882381100340087a030416a0a904a00d3f41c20d505a828012208e04401f00c2010a003000fe06102080dc0520208003e41ec0d806a830416a0788003fc1820b705a82c0141d00e106b83401920880438123f41f20ec07083701780b503e70030010006102e015c0a004101e00e0060020d505c02801320960440062700f20700308164070010ff07e83e81e80ec06081f3a01700af0548290110087cd064830816a0a204c8248114085,0x1a5219d4197e18e7185017df1788172416cd167716131596153214ce145d140613bd1367130412ae124a11e6118f113810e2108c10350fec0fa30f3f0e8e0dea0d940d0a0c990c020b9e0afa0a4909f30983091208af083f07e90793072f06cb064e05ea0594051704ce044403e0037c032502c2025f01c80172011c00c600700000)) else (if page < 28 then (0x1f20d5066832418c0910440123e41bc0d806b831816e08702b7e83e41ea054009fc83c41820a1044021c0e204801c00640260108003e41d80bf05e02d413c09c03e004e6c0ff07c82d816a0b002000e0052013cd06482c01400910440043901a80cc06282100277105a00f007003501900900297007801fc0e206c030813c061fa0f907a037019a0c103e6b02600bc05802b814808c038010006402c014f90700364192098027813407002000c804e000b605a024411e08d04381b808003801800a4048013f90608220108070024004c0213605b00f807002f014804e6c0ee04702340fe04101c00b80520138d042813000d4005f82dc15e08002080f0070030a003000c204101f00d4053fa0e1068033418808c0264a0150068024810406a029008fc03c013008003c81c40d806802c014007003701480900320140045e01f008003c81d80b005501b80d7841920c105c026412c08800c4401a00b00500230110050018008002200c00444012006102681040600110047603841aa0cd0620244099800a804001a008203801a80c005202000478030015008003881a00a004101c00c00520200044001c20c105c02d4122061008c001fa0f907403841840b705a82880f807803080d2dc16a0b0054822010e028fd07c838419a0c90500183e41ec0e806c02e0102071020df01f807d03881840aa035f906a82f01700b504280d3541920b705a826411008700c7083241840c105b8288132092045021c0317007802000e206802780bc0237007802000e2068028013c05fc20d706102e016a0a2050026412408a0440062e00e906482a41000710268046e00e105481e40e206c03080a4023bb8b4e0c2051016808403a011007ae00e906482a41000710360140061d00e106c03341920880428123341920c2054828812809204502162009003881340400110047083241820910460220021c20cd05802801220870085f01f20f506a82000fa06c0308134079f20f607403601aa0b705a81e3ec1b40b304f027012408ac9058024411c08c04401c40c2051e706482bc12c091044021fb01be0db068033c19a08c0267e83e41d20cd06482f81700b705a8278138091044021c09803601a0043b01d60dc06d834019a08c0267e83d01cc0e406682dc16a0b304f027010e07ca804c01a00b003501800a404001900a0022000fd07c83b01cc0dc06582f010e07cec074837019a0c904601300937007801c40d80680308140082030,0x1bf51b921b2f1af31a5c19de1960190a18c1185d17f917a3170c168215d0156d15161498146913f813a1134b12e7120f119e113b10a3103f0fe90f5f0ebb0e570db20d5c0d060ca30c4c0bf60b930b090aa50a4109aa094608d5086207f1078e071e06c70671061b059d053a04e40474041e03bb02d6027301dc015200d400710000) else (0x7c83601aa0c90630304140091044021c0fa071037014009a04802080f80700190098042000f906082f01600a002080fc05e013f9060828411e08804381c409a04802080e00520190098042000f907903ac1cc0d505e027813807c009fc830411c087038813409004101c00a40320130080027e41b00c9048822010e0690270120027c009804001540a004d01c0080032013fd07c83c01d80d5068033018c0c104402000e206102681200600290098033e4108048020004c020009,0x5d304ba043c037e02f3024201c5014800560000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1801 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<11829 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank) i else 0x200000001200242000000010002018020024000000121024100000002090000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<11830 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<11830 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<11830 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<11830 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<11830 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<11830 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<11830 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<11830 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<11830 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<11830 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<11830 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<11830 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<11830 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<11830 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<11830 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<11830 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<11830 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<11830 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<11830 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<11830 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<11830 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<11830 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<11830 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<11830 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<11830 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<11830 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<11830 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<11830 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 9, refAt (1792+i.val)<11830 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1801) : refAt i<11830 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_14 : i<896
  · by_cases he0_7 : i<448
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
      · by_cases he3_5 : i<320
        · by_cases he3_4 : i<256
          · have h := seedPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := seedPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
        · by_cases he5_6 : i<384
          · have h := seedPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := seedPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
    · by_cases he7_10 : i<640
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
          · have h := seedPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
  · by_cases he14_21 : i<1344
    · by_cases he14_17 : i<1088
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
      · by_cases he17_19 : i<1216
        · by_cases he17_18 : i<1152
          · have h := seedPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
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
    · by_cases he21_25 : i<1600
      · by_cases he21_23 : i<1472
        · by_cases he21_22 : i<1408
          · have h := seedPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := seedPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
        · by_cases he23_24 : i<1536
          · have h := seedPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
      · by_cases he25_27 : i<1728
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
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
theorem seedOk (f : Nat → Bool) (h : ∀ j<11830, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1801) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<11830, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1801
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)



set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb3d068d8382609be07528599c1cec071a075b02d88069c042a075100188149c063a077903ba81d6403be019d010482ccc094204eb03a9812c4101e0dff02c281aac1b76075c86fcc1de40eea05f702f8817ec0eb2076306dec077c033506ad820b8149c0c360621011781ab40b0a057102bf8352c123e08f303ae836ec04aa0c0f03f281d841b130d8903a9436ee02c20d93019381d521b23077903b9817540bb205cd03ab82f7602fe066180e881d820b63073b03a8800c419e205b08180c105c0a4e073b018081d8c0cc205f105ee80e340eb60317018881d740b0a061685eec0c040ec605f103308105c0a4e073b06c8816140ae2057f03ae82f74062e0acf027281d6a1b23073b06dd835fe15ee075c8180c1cec05fe02fd018081d6c0eba038d06b0c161415ed0cf1820b80d640a4e07af039d803fc02020ccd03d181ef408ba074703b08173407fe0763007881d14064a085501d280f3c106a09b101b580f7a07ff076102e681d3c0e8205f1032a8188407fe057102bf80f54113f0ce50690416c60e76075100188105c06b2052703d780c740e9e073903b681d0417ce0c5101c680de40eb60317069c803fc02020ccd03b081e8c0e8e05cd06da81aac08ba05b102f882d2c0caa062101ff822b4114a05710678416c608ba076103b1803c40e8a0325065282c6c074a0d9101e78091c09320839044f835fc0cd205b0822ec117401eb00f506b041aae0ea2073b018e82fdc0d550031818e830f400620c5086c7c1dcc0eee0e1b03a3433760eba073b066e8302c09b30755026c8349a1b1b074f03a0803fc020207bd0078835ae0ec20d3b869081d8a19bb075d012c8302c0fca07e300b081d4c0ec20dbd03ad42fde0eae073b043181d740452085b042a820ec107e083d04208105c06b2052703d781d3c0e72076d03a0830f4071a0379019980cc40a860bf703aa8134419ba0783066680ea41937010f003742fde0eb6075d03a2809241bc6016101d48302c12aa027303ac8235603ba08d485eec105c0e72074f05c480d640ee6076d03a080bf4062e0319018780c240ec6075b03b0817c4071a0d21067f82c1e069a03768355c1cec10c6075d042a81d14082e035903a88149c0f5e031d03b981ddc162a0755012482fdc0eae0bdd03a981f9402ba06ab03a381eec0f06008f01328095c05fa0dbb02f8835aa0d57086303ae821540e8a083b041e8105c0a4e074f039c81db40e820d3b01a3823f40baa037703dd81ab40c320d4d01c681aac0be2031903ad82c1c0ec50bf7839d80c740ea20527058a81d5410c6075d042a81d140e9e073903b681d040cda0c5105f082c04006207530272813ac0fca075b018b823841797027306b4419b60ea20b1503aa8218c0eba077903ba830f4071a033303ad812c416ee031700b0812840eb201ad00ee814e6193602088033c02241c020751039d81ce40e9e0b89018e819b40e7a0527021f828bc0f5e005d006d802ec00ce00c703a481d1c18a2035905d182e0c067e0c3d01c680de40eae0bf703ad80c5c17960841041e820fc10760855043180ccc0662054306f181d54162a04d183aa812640ea6075b03ab81d1c0e92073b039c81db40ae2057f05f6812f4099204d100e98363c0a72081702e6836341bdf086501f142fb60e8e074f03a082fb21bc7074503ad80c5c02c2024906058266c04e600f1046a81d8c03ba01e302f882fae165a075885e5c1d6c062e075703a481d440e76073903a782e24165e058502a181d4c101e04df019b80c94064e080103a281d540492016104cd803c401e60beb03b14150e0eb607e500e78059c04aa0273046a8081c035a0759024e817dc0a1601e302a181d52165f075b03ab81d440e76073903a782e240ef2077503b681d0416ea0b1503a981d541796049d025081d64165e01ad00ee8326e0432019c85e5c1d5c0eb6075300e781f940ea2073903a782e24162a07550259812c415c204e9030c824940be207628517c1d3c0e72076d03a081d0c10b6058f05018261c11cf0747005a81d220cdb00d9006481d0c0e8e085b02c78353a01130e0103a881cec0e72074f05c480c7410be0de3004480d2401b200c903a1810de1406074681a4c10dc0e76085f039e80e2c0a4e0371057281ffc100a0749019c802ec108a03bf03a1402260f6e073b042f81d44063a074f039c81db40e820349004481cf40716052702198239c06e20ae50585837cc1796075903ff820140e92075503a9813a409ca04eb04d881f940eb60317032f81d1415ba03cf03b1803d405520c9a832fc1d2401d60d69013383782069307b7039d8217c0e9e0773039c81db40eee074103a18280c0b1e042f03a382674144a099706628261c0f76074506ce81e1400a2074903ad8023c01d603170197c044c0211008983db81cec10be0751018e81dcc0eea032f03a98203c09be0df306ce80cdc00a2038b06fc81d6c064a032901938200c062e074503aa837fc0492016103ab806f40072025f00448095c1816078f0041c017c0105032f83a881cec063a0e09019381d54065e0527028f8379c0092075a8197c1d440fca073b019381d54064a07450124805741c1a0349042f837cc1006093701978197c0cda076303b0803c41c21034983db81cec0ee6077703d18212410e6086f04fd81d840e8e030903c1837bc04ad032f839d81d4410be0e0d06f9824dc064e075500ae80c940e8a0249040181f940f6e077303bb8383c1c22032f03b0820341c2609fb051780c5c0692025703a3809941c3707bb03c18023a126f032703aa80574064a0745012481f940f6e075103a781d5c16ba04e9027281d6c00920317049b82382065f073b042f80c940e8a0e0d070780c9c0eaa015d01248200c0646032903f281edc0ea20e1103b08384c009203170197827ec04ae026301348020601020e0383c680422065f073b03a881d841c26085f06f981d3c0e72076d03a0821340ee2032f055a8380c159a0b02870cc36741c2f052f070ac21340c610e1383ad813941a650e11839d838440ea1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x359029381ebc063a003301bb80d1c0eae0545026f8139409d60753047081d6a0a8b0751039d81d3c0e72076d03a0831ac12020b0103a280c9c0b22058503aa833740492075c8019c00cc0b62011306c78069c031a0269020b81d440a4e07af039d80c74071a037901b581d6c1b220df90356815140caa065b03b081d740d4a0c0f00b3805840ea60755040781264162a0dbb06ff82fda0d4b022302c8818620a8b05b100d3800cc0e76038d03ad837e4031a011306c78364406d603790087808540ea20031020b80d640a4e07af018e81ce40eda076305998127416360745007882d440752080101cf81a940a1a050b043d80794102e020902a2835f409d60abd03c18164400dd06a583ad81cec0d4a) (ReplayFast.packedGroup 1 0x1ab60e76073903a782e2409be04e903a98150c162205910597400ce0b62011306c78085404d2073b03a8800c4082e))))
def a0 : List (Nat × Nat) := [(24,0x1f20c906002dc1320910438104042009), (25,0x7c830016e09c04c821c10004802080e006c02900c804c020009), (51,0x3e410804801c804c020009), (64,0xa004b815c080037010407c03801800bc04000e), (65,0x25c0ae03701a406002f01500a401c009), (68,0x3e4182084024004c020009), (122,0xfe05f82dc08203f), (384,0x3e41920b704e02641100840408104026010), (407,0x9a820008203e01e00e0060020), (420,0x1f20c9060822010e04101c8060026010), (511,0x7f83e41b00c905f02e016e0b504b01f006c013), (539,0x7c83241600a904400d0050013), (558,0x5f82dc08203f), (616,0x1f20ec07483801a80d006482f01700a404f027011c08c044021c09c04c01b00d0026010), (620,0xc905002441100870288138026010), (668,0x70035810006102f01600ae0520280118040016), (673,0x7c83c01c00d806482dc12c08704001c40d005502680c0040013), (674,0xb803e41b00d0050022010e08002400c0026010), (728,0xa003e41800b704e026410e0800240104070036014804c020009), (815,0x7802d8100071036014009e04101c00bc052013), (816,0xfc03081740aa013), (822,0xe806c03001620a104c824411008702a8120082013), (850,0xf907b03d01b00c905c01c40d2029), (853,0x1f20d406002dc1620a104e026410e0800240104070036014804c020009), (854,0x5801f20e006c03501a20c905c02dc160096044021010007103081540a00480180080026010), (1103,0x1fe0fd07c83c81cc0e406102d414407c), (1130,0x16007002000c205702a814009e020), (1139,0xb605a0104072013), (1179,0xd806a033012208f044021c0e204d0240104032013), (1303,0xf906482e012208802080e4050013), (1411,0x6c03501700b405002701320960490220108014), (1431,0x1f20e807003601a80b805b82c011008404001e00e20480180080026010), (1509,0xb083c0100071036014009e02f), (1518,0x2a80fc06a01d00c205802a8148028013), (1525,0x3d81bc0c904c821c0ac013), (1526,0x1f20ea07303901780b805b8290068013), (1531,0x3e41d20d4064830016e0b10508270132088043820008203801b00a4026010), (1613,0xa082a00d003801800a404c024), (1656,0xa003e41920c005b826410e08002080e006c0290100064026010), (1693,0x3f41f20ec07303901840b505101f80f8013), (1712,0x10007c83c41920a004882200e0010), (1717,0x1f20ec07303901840b505101f80f8013), (1727,0x100074032414009104401c0026010), (1732,0xfd07a03981c80b705a82cc13c09c04381f0098013), (1734,0x2800f907603981c80c005a820008203801800bc040013), (1735,0x2680b402080e0052013), (1736,0x5501f20f505a81840b0013), (1757,0x1920b0048823011008703881840a2013), (1758,0x15606b01fc0ec06102c015c0a4016), (1777,0x1f20f007003241800b7057026410e071034015409e0410180098040013), (1783,0x7a02fc1780bb05c02d4148034), (1788,0x5581f20f705b81840b0013), (1793,0xa0020008203e01c00c0056020), (1796,0xd10648244098013), (1801,0x7e83e41aa0c905002440c0013), (1802,0x4001fa0f406e02f011a07c), (1803,0x8003f41e80e106a82f011a07c), (1804,0x8003f41e80e106a83241820bc04882200f8010)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x76d03a08151418d6090101308098c119f07450194815fe1722005504674133e02ae0751025d81ebc0e76074f039c81db40e82075b02728093418d6090103a280ca401d6010503c68151404c60b908126c1d6c0f5e073b061e80e3401fe07bd02674055e0ea2058503ae812ec0b2207af039d809a4021e011500898363c0816024d03ad813940a8a038d026781f8c04b2025502d78055c1c2207628267c1d6c0ec2066b066e409360ea2058503ae812ec0b1e0591039d8232c0ea6080f026f81514049a07990037801540e8a0331819282154066d024d82c8816140eba08cb03a98137c101e057f02b88163c04b2025500b0836ec0eaa083d041d821540662049903a280154049a006f026781e0c097a0bec80e4c38040f5e0067004481d440e76073903a782e24063a077303ba800cc0e7a053706be81d6c0092035f0134804340226003906c780714037a01c900da81d5c0eb2049d02fb837fc1b2e075302c8816141a6208cb83f28206602ce025481afc1cf40e72074f05c4814dc1afa075b002481ebc0ea2073b007f80404199a0d3903d181e7408ba076102fa8206406be0206840cc11740eb60049032a819a40ec6075d007881d14064a085501d280f3c194a0b9b041b8091c0eb20d93012b8077c036a08ca82fac1d1c08160101022e803fc0f46057102bf8386c0e8a0325042a80e94079e0835041882fb206bf074703b0817340816075103b981db406be084704568229407be0bed040c80d3c0bea04d9828e8188206bf074703b0817340816075b039e81d440e76073903a782e240c62081b01ca80c8c06be04d9026f813a409ae075303ae81d5403ae0de7049280ffc0ec504d983a381d840b9a0751039d81ce40e9e0b8903b981db41a36034f0563814741415020783d781cf40eb60049066681d1c1a72076102e68102c0202045d007f81e740f46073b03b981dd41bfa00f103b1817c41c36061d0310807140a3a003903ab8097c041e0e1f03188074c040e0b69026c4349e1a4e0754870fc1cec11520acf03ae813ac1c3b0223012a4386e0e8e040b03a781d040ae2057f06c68211c168e0ce486fec1cec0e8a0325042a80e941bf709b101e7435f60e7a07af03a881cec09ca051f06fd8386c00920dfd007f833341a7207a303a381d840b9a0d7d05678240416020d71068680c8c0a6a062a86bec1d840e7a0751039d81ce40eda038701be837a412ee062b06be81d8a1bfb0751028f81cec09ca073d03b981dd404d2010d02a2800e40a9a01b503ac812741bf90dfb83a88147c0e7604e5039e81ebc0ef2077303ba819740ce6066b03b181d740ec207e303de837ec1c1e0b150580812c41a1e010d00898069c0eaa0c3d025081d6400720d8f00f3806bc036e019703ab817ec1b2d0e1b83a88147c0e7604e5039e81ebc0ee6077502d8833740fc607bd06fd82c041a1e0c3d03ac803fc021a0113001c8363c035e01b7020582aac0ead0dfb839d813940f5e059102c2837ec0ec60e0f01348045404aa025900ab838460eaa032704ca4383e0e76074f039c81db40e8200ff0082830f401e20e0d863581d121bf7058502c881cec09ca07af02f8816bc04ca026906c7803fc020a040b061e81174120209ff83ff8200407f905af82728095404b2015703aa80c9c093205af04ff426560e760245012381d141bbe0994866ec1cf40f5e0751039d81d840d560763066e830f4070e037d06be818ac1bd205cd05f3437a60ec20d6303a881cec09ca051f02d881ce40eda098302998234c0ea6086d049b818e410820c5a86bec1d440a3e04e5039e82c5409620d0f03aa812840eb201e70699806dc035e0dfb06a6434ce0eb2073d03bc81dcc0eea0de88315c1d3c0e72076d03a0815c40afe0ac3040b818ac0c5306290579433760ea2073b02728147c0b62090104d58384c126e07528355c1d840ea2051f039d813940e9e073903b681d040d56097703128188c19b30af3058041aae0ec20751039d813940a3e05b1035582cd40ea60c5b06b1824da18b7076103d781cec12020337061e821341ae20be783a38363c167b0113066641aae0ec20751039d813940a3e05b103d782104107a0d71059e8263c0e8e0d8f03a9824dc0f7601130480830f401fd053783a881cec0636075b028f81cec0ea2031b03ad819dc09ca073903a782e240ef2077302d880bf40612076303b081aac1082083d059e81d5c0c4e0d71031c8263c0c6a0d8f02e7817241be2053700c5812dc02fe049d04d3c06bc0eb10627839d81d6c09ca073903b6825dc0c4e030102b1c269c0ac50b3d83b081d6c0e72076d0699825dc156906ab839c81d3c17120751039d80c6c0eb604e5033b816c406120761017e81d8c061e07410355815c40afe0b05059a8358c0d590b3583b081cec0eb604e5039c81db41be6098f066c80e1c103b086d04d341ab60eae073903a782e240ea2073b018d81d6c09ca067702d880bf40ec6030903b081d04160a077903b981db40ea6093706f882404066e04b701c380df4109a0849024e82d2c1a42063503ac8173c1b1e053700d782e020d5705f103a881cec0e9e073903b681d04095e0b75062d83534111a0df082d8c1d440e76075d043181614166a0c26818dc0c5c0616031b03ae81d84063308a9061340c060e76080d04fd81d7405fa0317018481d8c0eb607610272814d413d10033870081ebc00ce008903a881cec0e72074f05c480c740ee6077703a08149c06b204170018800cc0702080d01bb827ec1a52081d040f80cfc0eba074503a38363c0f760cf50089803c401fe0d6703b180c6406120951067e81d820067073903a782e240e7607510700802240062041701ac8149c0f5e0067018e80c040b620269010a8044c1b1e003305f3831441b6a038d035581d6c0d5a016706dd8203c0ea506ad83a881cec0e72074f05c481db40e8206ad058881d4c101e0b75019b816440b0a032501938302c166707450597c09240ea90b1183ad81d5c0ea207e5058882cbc0b2208e182c2809520d5b075b03ab81ab40ea1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x65d005581d8c03cf01e700cb409360e72074f05c481cec063a0e0100448019c0392015703a880fdc0eb6024d02728147c160103f783d781cec0e72074f05c480fdc094e01010024800c40e7904a78075803bc1bf903f783d781ce40e9e0b8903b981db4187a0ccb06ab803fc02020d3903b181d1c0f4600eb03b0817c40caa040b03a2817340c420325042a82b6c0a4e051d041c820d40c6203df040d80d3a02af07af03a881cec02ae04cf01fb830f41aae0d3902fa81d8207ef04cf00ab81d440b0a075d02c7816440f5e073b025d8137c094e0753046580984124a074506fe80fdc1635092583d78015401d60ad08467c098c04c207af01928233a09770751025d8163c0b2207af039d81d3c0e72) (ReplayFast.packedGroup 1 0x157077303ba813940a3e0d0f025881514162a07590250830f4071a0755039e800e4035e01b703ab82aac1b2e))))
def a1 : List (Nat × Nat) := [(25,0x1f20b704c8210090036014804c020009), (85,0x5c02ac11807c83a01c20c906002e016e0b5048822010e080029012008203801b80c0026010), (171,0x1f20e906002dc110087040012008203801b80a4026010), (228,0xf905b8210090036014804c020009), (243,0x15606b01fc0ec057029013c08c016), (259,0x14008003e41c00c906002dc140098044021c10004101c00a4026010), (294,0x2800f905b8210100048014804c020009), (384,0xd8064828013a0880408104026010), (396,0x4001fa0f90788324122070), (397,0x3e41920910408184082013), (408,0x34015e091046022010e010), (431,0x2800f906002dc130088042012008203801b00a4026010), (605,0x1f20e90680280110087040012008203801b80a4026010), (620,0x8003e41ec0f407403541920b8), (667,0x7c82dc11008404081200820380148064026010), (689,0x4001fe0e106c03401740a004e0248114060), (703,0x9704a015c0a8034010407003701800bc05200e), (727,0x17007f83c01c20c9048821c10007103601a0060013), (728,0x2000f906c03401100870380120026010), (762,0xa003f41f20e9064830016e091043820008203801a00c0040013), (787,0x8003fc1fa0fb06c03241100810300104026010), (788,0xfd07d83e41d40e906483081760a2), (789,0x7e83ec1f20e90648278138013), (853,0x10007f83e41c20c0044021c10007c03001200820380148064026010), (854,0xf907303901b00d406602c011008404081200820380148064026010), (1036,0x17007802000e206c034018409a030), (1038,0x7f83f41c20df05e827012408a), (1125,0xb803c0100071034018409a030), (1127,0x5c4150091047821c0d004101c00dc052013), (1136,0x2e00f9074832410007103601a00a0030), (1170,0x5002500c005402000d004101c00dc05e029), (1226,0x136068033c11c08803f81c40de04101c00a4026010), (1235,0xd602c8154032013), (1279,0x3d817c0b805b823c10e036), (1416,0xb805801f20e006c03501700b70580220108080038814009a0480180080026010), (1431,0xce03881bc05e013), (1433,0xce05701c40de013), (1434,0x8003fc1f40d8066832416008803e0180026010), (1438,0x9a830010004101a80c0052020), (1523,0xc005a020008203801800a4040013), (1581,0x4001f40f9068030016008e04402000f804101c00a4026010), (1644,0x1f20f207503601a00c90610288140091044021c090010), (1683,0x6802801220880438138026010), (1689,0x6b02600bc05802300e0040013), (1780,0x2000fa07c83d01c20c004f022010e08003e01200820380148064026010), (1789,0x1920be05802bc14c0a0048823805c010), (1790,0x6482f816e0a004380b8026010), (1798,0x3401840a2050024812208a04400b8026010), (1799,0xa0034018008804001fc08203c01c00c0026010), (1805,0x5001fa0f907483241800b7040010407003401800bc040013), (1806,0x17007802000f20710360140060029), (1807,0x17007e83b41920a004402000f206c01800a4026010)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x73b00cb81d14064a0751018d81d240f5e031d03ba81ddc09be04e9026b81d4c0eba075503f28005c0ec600ed068a807841bda024300518012405e60bd1002c81cf412aa0758800bc1cec0ea2031b03d780c740ed2076b032a81d841a720c3d002480e54002d005f839d8065c0e8a032503a881d6c0636074903d781dd40eee0269010a804340c82051d061e8056409be04e9026b813ac0ea6075d046581d540fca005f06f68095c014607630125803bc0c1206550481825040ec2080503de8075411f60d0b00f1808760a16075880acc1cec0eb60641061e81d44021a051d00cb81d1410aa032503d780c74066e080f03a9805640b0a0669032d82c540ec2076303aa81ef403aa0b5a80acc1d44021a051d013480c6c0f5e031d03ae8232c114a0e0680aac1cec0ea20e0100d781d6c063600ab03d78019c0e72074f05c480c7409f602690086804540226015900d3814741b1e082f02d88065c0e8a0325042a80cdc101e075303f28055402ce0755024c82c54125208e080aac1cec063a019703a280c9410aa0337040781d4c0b620751018d8229402aa058505db4065e0e9200eb06f0405560e76031d02d8805840ea2031b03a481ebc0e72076b03b481cdc18360a6303a781de40e7e074d03be81e040efe077b03ba81d040fca08a5043181614161e04b1042682034093a04a102df829d40eb2025106d38077404b6015503b38065c043e021d009d80a9c180d08a583f2805840e9207af03ba81ddc11960d69012b8017c1252074501258028c01de09408417c1d240eea0777026f813a409ae075303ae8232c0eaa07e501118164400be0ded004f81d8c0fb705f303e0c185c07cf03e7030f419060ea2010d028e8045404d2073b018d81d240f5e031d03ba81ddc0a8a04df02748135c09d6075303ae8232c0eaa07e5002f835a404ae00a303a28092c01de0325031ec2154079709b101e5418960e76075103ad80c6c0e9e073903b681d04187a004902a281cf409be04d702758267c179a075303aa81d640eae062380e7824c209f701af03ad802ac00ce0089070081d440e76073903a782e24063a076903b580bf4187a0049039e8005c0a4e04fb03ae813a40b6104fb83a881cf40a4e073b018d81d240f5e076d03bb81d0409f6074501ca80c941a520763049082124108a00ed057d837640f7a074703b0835c4084e05cd049e413ee0e760751018d81d240f5e00eb057d837840f3a026702a2813a409ae04eb025ac35a40ea90395839e81ebc0e76074f039b81cfc0efe073903b681d040e8a0325042a831ac1a5209b106f9813a409d60771056e81d4c100a07e504bc81d1c1b1e07bb03c180994152a025703ed82a6a05fb073b03a881d6c0636074903d781ce40e9e0b8903b68355c01fe01010665834e40e8e07a30075803bc0ec6076103a280c9410aa01d704d882484067203cb049c82dcc101a063d032082bba03af074103a781d840ec6073905c481d140e76032501d3833f40e8e05cd03a881d6c0636076d017e8137c09d60753040d8075c072a0379021382d2c108e08ad0452823f415f20b2704c640e560ec2076303a781d040e7a0e0503ab80e54104204b506b88194c097705e90672412d60b9a074f03a0818940c460b05057981212074f05ab01d38240a090b07c10242820bc130102fd839d81d1410aa073903a782e24064a074703b0817340ea2077303b681ddc0e820337062d82134106e08450406824ec11b206250311818c415ba03e101bc82bcc1012034f027d812d2035f00ab03a4838040f5e0067004481d440e76073903a782e24063a076d03a0813940a3e02fd018d812ec187a038d02a6815840aaa05b100d7803fc02020ccb069c81e8c01d6076303b0833f40e8a09770356c17b419c101af839e81d44063604e503d780c740ee60775013480434022a0113001c8363c036a01bd00d781d640eae049d06ff835bc0a5308cb03a940bf601560749070081ebc00ce0089039d81ce40e9e0b89018e80bf409760c3d0356819740ce6066b03b181d740ec20cf903f1809a4022a05288356c1cec063a0749025d80e340e7a0c3d03a88147c09ca07af03a781dcc0eea073903b681d040b62033303de81f8c01fe02690086804540226003906c7814a40ec601af02d78218c0b0a0bb7058782dd40eaa084d03a981aae0b7e015d050b406be0ea2051f03a481dd40eee022302c88017c1a1e009f03ac80ab4035e061f02e4c17540ead052983a881cec09ca074903d780c740eea0777007683784014200a303a280aa400be0325042a81d64066e049d06ef835bc08b30247012c40cce0e9204bb039d81ce40eda07610199825dc08b20762825dc1d440a3e073b0272812ec1601045983a4803b40ea204e503ba81ddc187a038701be8332c0c560115068780284055207588199c1d840ea2051f039d81dcc0eee0d6300e4830f4071a037d039e81aac1bd2076302e6803b406130cf503a340bf60ea2051f039d813940e72074f05c4819dc0b6202fd018481d8c0ec2062706b181d5c03920c3d01c681cf4049a0753049b80ccc066e084d0424826e40c6a05c905708151c0d5a0b63050540cce0ec2077303bb8210410aa0b7303a281d1c01d60cf48126c1d84166a083d04c7407260eae0751039d813940e9e090104d582d740ea500ab8033838040ea2073b039c81d3c1712031d005580c6c0a6e075b039e80e3418a100ab80e4838040f5e0067004481d440e76073903a782e24063a076d03a08055c049a0269010a80434022601a706c7802ac0eb60333028e82c5417c20b0103aa81d4c09d204eb03ae81f941bda0d6903b181d1408b20dfc828ec1dcc0eea0527029481cf4009200388199c1ebc0ea2073b03b981dd4187a03330293814a4099f0039039e40cce0eb6040b03a881cec0e72074f05c482c540eaa04a702588137c09d204eb019981d4c0eba0b1103f2837b4119605d503b1817c40d4904a783bc81dd4093a04a103ac80774033a01b500d681cf407ef0db503ab402ae08160751039d81de40155) (ReplayFast.packedGroup 3 0xaac216c02aa0745069580c9407320c3d06bb80f3a02ab07bb039d803ac19d60afb061e8021e0eb604e504ec402160e92074303a781dd40e72076d03bb81d04197a09fd01d181d14004b00eb0051400860e8e07bb03a181cec0e9e073703be81dac0ee6073903b681ddc0e8200b100598023c0f22078503c5832f413fa080101d181d1401d600870042800940041005f8033802241c020751039d81ce40e9e0b89018e81ebc0156074900d781d6c06360155000b8099c042600ad0059804540a3a0d8f031280162002f073b03a881d6c06360749018e81d3c0e72076d03a08065c0e8a005f002c830f400920c6b039e8149c002d005983d78332c1a720763032a81d82002f))
def a2 : List (Nat × Nat) := [(11,0x26c10107c83801800b60438120082038014804c020009), (16,0x9b84381d00b4044021c08203801b80a0026010), (18,0x13605b010407003701900bc04c016), (44,0xa004041f20c0040018408203801b80a4040013), (47,0x3e4108048014804c020009), (66,0x4d81d00b6052024411008702080e0050013), (67,0xc9058028012208c0438180026010), (85,0x7c82dc108048014804c020009), (170,0x5001d00c906002a8152091046022010e04101e00e006e03501800a0026010), (203,0x4d816c04101c00bc052013), (215,0x7c8384108048014804c020009), (228,0x8003f41c20d806a02801100870300120026010), (235,0x10007c83801800be05e02d814208804201f80f804802080e006802e0148080026010), (270,0x3d81bc0d806302580ac013), (294,0x8003fc1f40e106c033419208803e0180026010), (382,0x5002000f9070030016c08804201200820380148080026010), (388,0x1800b402080f80700320148080028013), (409,0x8003e41c20c005b022010e08003e018009004101c00a4026010), (467,0x3fc1ce0be057823810e02e), (485,0x1dc0c905f02c015e0a0048823805c010), (499,0x8003e41ec0e806c02e416a078), (507,0xc905b82d41320880438150030013), (556,0x17007803bc10007f03881b00d0030), (578,0x3f41e80e807283541920b5), (595,0x2ac0c906382dc16a088043818409e013), (602,0x1700780338100071036014005e013), (605,0x7f83f41f20f707683981840a2), (615,0x8c02600b00380100058028013), (654,0x8c03e41b20c90308104070013), (660,0x17007803301000710340184060013), (740,0xf907a82d40a8013), (785,0x16007002000c205702a814009e04d), (786,0x5c02c00f907003601800b5044021c0900410180084026010), (798,0xee06482f815e0a0048823805c010), (853,0x2e010007883b01d00d005802000e206c034013c09a030), (854,0x8003fc1f40f9073837815e07e), (992,0x4001f20f6074036016a078), (1005,0x8003fc1f20e806c02d40f0077)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x325019480c9c064607ff040081d140eaa00f100f082afc11c6029d00528094c13f60df3040681d4c1792015b0024808240422021500404094e0ec60745007881dcc0eea004f02328040416a2010d02048133a036f075d03a881ebc070a073b0431816dc0b16075b002581d8c0ebe015903a781dcc0eea073903b681d0412020337002782124101a080f05e481d4c16560759024e80d8417360b1b01d481d1401e201b70028800e403960ad301bc81d8405620acd00dfc178c0c7101b783d7801dc021a006f0058c1e540211004b839d81d440ebe015903ae8218c0f5e074f03b981dd40e8203d900db82cdc009605bb02bd819240c9a025302d182bac0b420645032781d1407aa075500788029412020337040781d4c0162080d03ad82f24009e015b0683807841656020903ac8083c165a00388058c1cec1202077303ba806fc0722039301c380e3402020d6d05e4402960e8a077503bb80ca40ffe0801008280a6c00aa00a5003fc02c400fd01bf83a88148c0e76075d043181d7c0e72076d048080cdc070e037d0424820dc17920d07046b806fc0aca040184a681d5a036f073b03a881d7c02b2075d043181dcc0eea084d045482b3c066e076103ff8200c0f7a038501c880e4c070e038d007f82f24021a00390291806dc0eb203fb829e82c4a070b073b03ae8218c109a0337019381d5411560753045481d84159e075103af805640eb601cb00278075400a2038501078341c16d103d9839d81d440ebe015903ae8218c0e9e073903b681d040cca0663032b81d6c0ec207bd00e5827ec16160df3040681d540ea60bc906838075402b603058024825aa039707bd03ad81cec0ea2075f00ac81d7410c60c3d007f80854021a02c505c381d5c03960337019381d54038e0b6900ea82ef40ea501c780e3807141746073c80edc1d7c0c060605058b81d620397075f05c381d5c0e76077303ba82124101a0bc90683800e405620a0f01b581794155d011180888043c0f5e0325019481ffc1002074502bf8041607f603d901fe4012e0ea2075d039d8218c166e057b02b681d7c02b207af03a781d040b7605a302d28167415d6074502fe80f5403b6076103de8116c020a004b019b80ca40ffe0801020080fec08de03148025c1d840ebe073b040682f24009601cb016d80b7c060901cb83b08203c0ea607e90406820dc109207bd03e381d3c0e72076d03a0828b40eae0ca900e58194c11ae05c1041080e5609e6081680e5c1d84101e075303f4820340e72076d04c5818b406fa02d700ea81d6a020b076103de80f540bfa07c703a281ebc0e76074f03a0811340c8600f30325830f4020a010d016f8072c066e080d040780be40ea607e901ca4072e0e8a077303ba80ca40ffe0801040180c541576073d001c8072c036e021c822dc1d840f7a03d502fe81f1c0e8a073b00ac81d7410c607af03a781ce40eda07410480827ec1be60d11019480c8c0ffe0801040681d4c131607e9018a80fec01e602f9008280b7c072b0a2d03ab832a406d304f302e040c560f5e0aca80edc1d740e76086302dd816840eaa074f03a081d44166e057b057580f540bfa07c702b681d7c02b2073903b6821d4160a0b3102e3818ec0b8201db043c80c54120209fb0191820dc101a0817017c8235a062b075f039d8206c1792004b017c8194c0a8e075b068382da4041e02150182c014419ed02f9839c81db402bb045b05e14009e0ee6077501b480d84004d015983ae8218c0e9e0741017c80c14062a015903b181d840ada057b0043c22a41649007983a081d3c0e72076d039d831ac0e8a0b6105678044c0e8e07bb03af80c3c020a0e0f003c81d8c010e086304fd837cc0ee2075303f282a52010f024903af80c3c04ca074703a781d04010e0c0b012c820fc02ba016103f181d4c0eb6076106a4814cc1bae065903ab818d415b2047f014282b8c1609038b83d78137c09d204e503a981d740eb6030f01118232a063b00fb0078811ec05e7066703b1401ae1b9e073c8028c1dcc0eea005101c8801aa054f074703dd81dcc0eee0d8f05df8023a0487073b03b981dd4101e0df306ce8014400d7038b03ad8019e0e7a01c5001c4017e0e76085b03a381eec0ea2031d03a781ce40eda0741002f81ebc1b1e006b01328044c00ce008702748162c02b20ccd0707830f40ec60b0b06f982b3c0eaa0753059b8087e02ba021381248078e0fca025a80acc0c44061e030503ad82ebc0ec1006781cf81cec10b607bb03a280c9400ce0837056d80f3c0ec602f906ed4017e073e073b042d81d1c0f760751018e81d3c0ed2076b039c81db40e820015002f8162c0b2a075d03db80c3c02b20745019282e6c0eb201e3061e837f41be60c6b06ed81d4c09ca0269046581d6a03c7074703dd81dcc0eea0777007f804340226008f03c282b7c0e7a01b7001c4056600be058b03ae80c3c0f6e059501cf81cec10b6074703dd81cfc0e9a077303bb8021c11b6008f014280a0c04f2027f03cc81e140f16075703b080efc0826073d00ac803fc04d20259011e809041539015982c581d740f6e073b042d81d3c0e72076d03a0830f400920b0b06f981d6c0eaa075302728145c0a5e015d0124831ac120209e906d280ca40ec60263050f4021e0eba030f03db81cec0e9e073903b681d0404ca011306b3830f416160df303aa81d4c02ba0dae802fc0e7c0e76085b03a381eec0e9e0773039c81db40eee074104c380eec08260847042281e140e7a008f004b8044c00be074503d480564187a00490043405660f7600ff06b380c5402ab0aff03ae4019e0e760339019b830f409d20d6703ae4017e0eda073903a081cec10b6074f04c38104c0e7a039f03b981dd41a560325061e82e6c004f003900db81d6200430751039d81ce40e9e0b89018e81da40ed6076d03a08380401120067002f81d0c002a085b02c78009c140609f503a381eec0e760743042d81dcc0eee0749001080214108a083503c28023c0226015503db81ea40eba074502748242a02ab07bb039d805540e85) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x73903b681d04064a03a5063580cdc1736004f040781d64165607528052c06dc0f5e038503ad8012c0ec6073b03a881d7c02b2075d00788029408ea004f00e582c8c0202067b008680b14056202b305628178c053a01e5039e80e04179101e5839d81d6406c20751024e82c6c10ea075b002781d8c0e9e077303ba81ce40eda0741001c810240702037901b582ddc165a0b5105668079410020633058f81a9c1a3500a5802581d8c01e201b703ad81cec0ea2075f00ac81d7410c607af03a781ce40eda074106358240413f60b0b06f9820340eaa075305e480784049e015b00248238c0412029d010a8029408ce010080dbc1ebc070a075b002581d8c0e76075103af805640eba086302dd82f1c036e) (ReplayFast.packedGroup 0 0x27c1cec0e9e))))
def a3 : List (Nat × Nat) := [(16,0x1f2084024004c020009), (19,0x2300b7050825c10e07901c0080032013), (37,0x3fc1f00d005b82d411008703801a009004101c00a4026010), (39,0x1f00e0068032416e0b0057822010e08003f81e40d006102080e0026010), (40,0x8c030414209103c8104070013), (47,0x6002dc1680a904381e409004101c004c020009), (51,0x11804c01e40c20380100058028013), (53,0x7083241820b804b0220030013), (60,0x26a0f806803241800b405002200e206802781040700300138090026010), (63,0x9b82b80dc03e01800bc04c00e), (67,0x10007f83f41e20e607203401840b505802880f8070), (82,0xf8070034016e0b5044021c0e006802c012008203801780a4026010), (88,0xa0020008203e01c00c004a020), (130,0x3d817c0b705a829812c036), (136,0x2820f605f02dc16a0a8048823c10e06802080e0052013), (170,0x4001d80e806482440e0013), (172,0xd006482d412208103c81c0082013), (174,0x3fc1b40bf05b827012408a), (223,0x8003f41f40ec05e02d40f8075), (227,0xd505b82d411008703c81840b2013), (237,0x2f00ff07c03dc16e0800340184070013), (241,0xb802000e206e034014009a030), (265,0x17004001c40d0050027813406002f), (271,0xb802000e2068027813406002f), (289,0x46019a0c906082c011007902080e0026010), (339,0x2680b805a02c01520a60440104070013), (377,0x10107083040fc013), (380,0x1fe0da05f82dc138013), (386,0x70030010006102e01600a004101e00e0060019), (394,0x30015c080037010407803801b80bc05200e), (398,0x1c20c105e02e01600a002080fc05e013), (436,0x7d03d81e80f306d8354164072), (453,0xb8034419209103c8104052013), (458,0x7983541a60ba04f027012408a), (509,0x7f83841b00d706302dc12c056), (512,0x70837417409e04902280a8013)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x73d03ac8094c0ea604c9026383224094a048105c480d6c08d30d7902874094e0aaa005302ad8157c0eae025303af80f44037201fd00de81cf4035a075901c7811a4071a073b03a781db40e72074103a8823ac03f601f3041e821040f42056103b7817040a1207430674821740b1e074503ae83224157a07e5067681d520b83075103ab81d3c0ef20773039c81db40e82026900a48063402f6052303f4804fc1912058502c8816761196075c8284c1d5c07a201bd039e80e3c0e9601ad03ac806e40ea201fd012981d7c0f42055b002981584199a07470213814240b0a0c03030b81d8c0bee0547866581d220a13025303af81d5c07a201bd039e81e84071e01fd03a58014c199a0747021381d3c0eda073903a0806e40ea208eb00d681d640abe055b02b081d740fca054704658164412520c4f030b8343c0a120b2903f84151e0eae03d100de81cf4071a073b03b78155400a6055b02af8094c0ebe01b900fe806b40eb2038f023481d2c03f601f3041e821040f42056103bc81dcc04da026f009f805ec0e46052306928151c1a71046983a581d3c0eda073903a081d4411d6083b041f81e840efa078103bf81dec0b12011b025b83124095e049d03ae8163c0b2207f106428232c15da026901a1833340e8d03d1812981d7c107a084103d081d5c0abe055b0029815540ac2077903b481df40ed6078103bf81dec0ee603d101278148c125a028b0146806040e8e039303a88149c190a058902ce811a4084e042b03a58169609ae05a38086834e20b3b075f03d08156c00a60561030d818540b0a059103ae80c1c1196025f0274815940e950589841f821040ea6057782418131a0acb02690138834e41bf20547805d81d220a4f042304e64148e0ec204fb82e7818c207a3075f041e81e840ab6005302aa815840e9e074101378062407a2085b042e8214410b2073b03ae81d140e96031700b7813cc095a057302c98302c181e024503b0833f40ec504f383b981dd40872043d026740f460316018903af8014c0efa078103bf81dec190a03d1027481d2c09ae04eb806e8109c1b1d03d18029806240ef6077d03c081dfc190a04e903a58135c071a073b00c6809bc0ebe083d042081e840ab6055502b080f4410ae075d018b805bc199a07470239808a4181e0d0d03b0411ce0e9601ab00c681d7c0c2e061506fc817340e920761005d834e207a3005300c481dec0efa078103bf8321409d2074b026b80e340ebe083d03d08157c0ab6055502b081d3c0e8207450239812b40c2e03d1017f80c5c0616091b03b181d84112a0cfc8274c1dcc0eea085f01c781cec0e7a0001001d411ce0ef6077d03c081dfc190a018f00c481e840abe005302aa811cc09ae038d039d80f440b0a058903a880e4c074a04df8003804b209af077303ba81cf401b200388256c1d2c0356018d03af8185c0c2a0df903a4833ac01d6074700818173408eb07bd03b04119e0ee607770211810f411b607468190c1db40e72074103a7826440ebe058f03a28185c07720df9044b8202405a30c3903a44094e107a084103ab8157c0aaa056100dd80844049e026f010b806240592018d00c38063c04a6046703a880c840e8602d1042c81d2a05a3005300c4811fc0e76085d03ae805bc10a2074500c6809bc107a07a102ad815540ac2074f039c81db40e82031102398072c11d6038301bd8359c0e8e0421016881ef4181e0cf7060a826fc199e07488168c1d340e9e073f03a081dfc0efa0781039c81dac0ed20737060d8298c0ef60a7506d381d9c0eba026f041e821040f42077903b681ddc0ec20631031a8236411660763064a80a4c05a20a988190c014c08fe073b023a81d7402de0320823fc0e44071a01cb03a5411d6108207a10029815540ac2073903b68218410ae074b03a280c44039600db01c180dec020200ff066f803c40ec207630237c236419c5032183a8820fc107a084103d08157c0ab6005302aa815840e9e074103ae8088c061a0c0f046581d840c620753031a822cc099204c70450811fc064208848233c20f40ac205550420808440376055f0029815340efa078103bf81dec061e0c85011580e4c074a0379038e8116c0eba030d010580d84057202b1060581d240e3602eb006d81c5c0ec6074b0232c11340ca1045b81d281dec0efa078103bf83214045607a10431821840e76074b000380f66062203a9806d8350a074b016d00b581cec10c6075c81c9c2aa4022e07528187c1e8410b6085d0428821640e76075d03a281d2c02da030f011080e1604aa0c0b03ce81e7c0206007d803e800b204a7055502af81d5c0376083d02b0821040422024f00c780b240312026f041f8156c00a6074f039c81db40e8201f700fa80744039e0761031881d4c131e0b6b045982234099208a1044280c840232025301bc81d0c10ba0851042c81d740e8a074b01108072c1816038301bd80914070308d903b140de60456012d0003800340e76038d039e4094e111a075700dd81d3c0e72076d03a0812b40e3a048102558179c17120379011580d840562025303a440de60e86085901d0826dc0e96042100e540d86045600c3015840c860e9e077d03c081dfc0ef6073903a8812041712049f0190812c40c1a057502bb80d84190a02b1006181d220643074f03b981dd40e72076d03a0823ac0642003b039e40d860e9e077d03c081dfc0ef6073903b681d040aea0577064280ac404a700db007281d2c1b66073c8127c20fc1082075703bc81dcc02fa017f00e88073c0ec2075305b582aa4090607508108c09f4050e063103b0408260eae075d03bc81dcc03ca08cb00e78045c122501e583ab820fc1082074f03a982aa4098e0d8304ed4072e0ee60775039e8037c007101c783ab81de40ee6016500e78045c1412091c80acc1d5c0e9e077903b981ce40eda0741049180cd40eaa080f00f08057c0ea6090700e78045c141100a586df81d0a009f004b03b181cec0ea2075f00ac81d7410c6075b002781d14014a01b780dd8071c0ead004f83ad8013c0ebd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x77d03c081dfc0ef604690395806b40982081702ff8163c0b0a0731064281d74062e05090288813e4116a061b0213810fc17cd05ff83ab806b40e96075f0188817fc0e920603006d8032c0c0b00a503a34180e0ebe074b03ab81de40ee60b6f03a3821ac0422017d016482e720bff075f03a581d5c0ef20773005f80a8c05660b6f016481d1c02fa086b0108413060e96074f03a0821fc0982051104488273c110a076302f5817fc05fe075f02fec1d240bf300bf0591411a60e9e077903b6811a20b83048106ee8131a0a13074b03ba81ddc0bee05ef02fc81d240ec600bb0665803b407a3011500504094e0eae055f02ad815340aaa074f03bc81ce40eda07410420820fc07a201b900de806b40ea2) (ReplayFast.packedGroup 1 0x260c0d6c093a074f03b681ce40e8208eb01c781d2c071a073b03da80dec0706025303ab8156c00a6054d02aa815840ef2))))
def a4 : List (Nat × Nat) := [(39,0x3e01c00d005b82d411008703801a009004101c00a4026010), (62,0x220090037814007e030017808002200c), (82,0x2dc16a0b0044021c050013), (172,0x1c00d406802c014009104402000fe06102c0124026010), (219,0x5b82d411008703c81840b2013), (227,0xe006a02000c20580268124040013), (229,0x46013007902c0104040013), (242,0xe906e03501a00b10420130092013), (260,0x1e00e906e03501a00b104202000d006102c0124060013), (264,0x8003b01b80bc03c81d40aa013), (295,0x15406e03501a00b103a01840b0013), (297,0x1c20d405882840c2013), (360,0x7302d815c0a7051021805e013), (391,0x2e014008802c41520790308124040013), (400,0x2ac10006c032418e0b805702a41480780308160050013), (432,0x17807c02000f207402c012406e029), (444,0x5201c20c805081e40b00500248110052013), (448,0x7e83ec13c09c04902280fc013), (450,0x5c0280110078030012008003881a00a004101800bc040011), (457,0x3701a00b102a812408a013), (466,0xb10308144092013), (468,0xc0054024010007903401400820300148080022008), (488,0xa082d80ec03e01c00dc064016), (492,0xc005402400f206803081400820300148080022008), (557,0x7882c41500790308124040013), (562,0x8003fc1ec0ee06f030416e07e), (563,0x2680f905c82a40e8013), (564,0xde06c035c1a80cb06302580ac013), (567,0x4001fe0fd076037013c09c049022808203d), (569,0x2aa10007403601800b805a81e00c205801800a4040013), (570,0x7e010407a013), (575,0x8c038414209103c8160040013), (598,0x2aa10007403601800b804001e00c205801800bc040013), (608,0x3b01d20e4070835c1a80cd06583241420990438184088013), (619,0x46013005802080a4040013), (623,0x14806401a00b00500248110052011), (628,0x11807083041620a102c00a4040013), (629,0x4d01f20b904c8104052013), (633,0x4601f20b90548160040013), (637,0x8003f41f20ec06e02f00f8075), (644,0x7c83dc1ae0c004000a4040013), (657,0x8003e41d80dc05e01f00ea013), (659,0x8003e41e80d806482d4152078), (675,0x14006002d810007f02080a4040013), (690,0xb883e41ee0c003e81840b004101800a4040013), (699,0x7603701a00cd0648230098045), (708,0x3701a00c9058813008a013), (718,0xb803c01000680308134060013), (721,0x8c83000fa06102080e0060020), (722,0x30013007d030816008203801800a4040013), (736,0x7603701a00cd0648214098006), (764,0x1f00c004001fc0f206802c010406e020), (766,0x3e01800b604001fc0f206802c0104040013), (770,0x2dc16008804380d0050013)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x74104a280b1c04d6075f01888192c098e011903fc811a402fa02c90158802fc01be0a1503a4411a604fa064503b0409ae0ed60ddd011681d5c0372075303bc81dcc0952058702648131c0eba0119018b809ac04de017d00c0807440ec205cf0304409ae0eba075703bc81dcc0eee0c0f012a81d840c12079903ce8173c0b9a017d03a3808c60316008a8116c08c4045a074302c981d7a026703cf009581d44071e074b01c68157c0ab6054d02aa815840946013302c9808b40ebd013382a68156c06b6055f02aa81d4c0e9e0757009581d44079e07ef0334822fc08d2080903b681d040e72056101c680e3c0e9604a304a281cec02da01b903da8094c00a602c701df8001c0ca2026b009981992058f074b021c810840ebe074701888193a026707710424821340e9e076d03a081ce4128a01b9039d81ed4058e013306558001c077e0439021d81d7c062202110158419a6023209da8332c1d4c0abe055502638375c1156065b83b08195e181e075c8328c1d5c0ea201b903a98157c0ab6054d02aa804b4025e0119036c819420947035b039d81d4402da075700dc81d4c0efa078103bf81dec190a00070118804dc025a012f008c8128c0ca30469045f404de0e76077b03be81e040efe0c85000381ed4026e018f0099837541956074703cb8348c00da0749006d81d7c1b220d2481e7c0e340e76012b03a8805b4071e074b03da81d4c04a6075702af8156c00a6054d02b081d3c0eea0739032482e2406b60a7b024a80c7c0852050b03fe8202410060653000381954079e06170188819441a8903cf83a581dcc0eee0427020b810fc0e8e0cf503a48363c0f0600eb0077803b401320d2303a280f3c0ec60227041c82cdc0eb90655821c80f020ca703bb03a140c7e0e9e075703a981d440c920495039c82e24071a073b00b6806e4071e074b03da8094c0abe055502b081d7c0622064b02db808840c9a0645018f8194405620a330166828620ca300e3006d8265c0e85064f806582dba0c8b02110142821d40e8d049586a880464111e0494818fc15840abe025303a980e3c0e96075f0325816dc0fc6079f03ce81e640f1e064d01c681cec0ea2016d03ab806e40ab6031105268298414be0221054182a2415220a5b052b81ce40e9e064905c481ed406f6038302aa81de40ee60a7f03278046402fa064500c380c7c1955064f83a981ce40eda077702638132c10920837031a82a3c150a088306ca82a2a0c9b076103f18166a0c93038d039d81d4402da075700dc80e3c0e96075301298157c0aaa0561031d81d7c062206490325c1e941162059a8324c1d7c0ed60ddd03a880e3c0e96037b01c181d4c0eae04c90263816dc023207f503fd808840c8a027d0143818220c8b075f03a881d5c0ef2077300be80b24031e02b101bc8038c076e0742831dc1dac1bba075700dc80e3c0e96038d039d81ed406f6038303a98094c0abe055b0029815540ac2077903b9812a4099204c7008c81fd40c0a017d00c68062c0b6e0317032281fec0c75064582b08157c04a605b701c781d2c0ab6055503228356c0ec10645818b81da40efa076b03bf824b40f7a0be50320c1f8c061105b782db81d720c77074b03b981ddc0e8e07bb0666802340e860633821d80eda0c130761039c81db40c0706030318418160e72076d026081d840a4605cf0301c260c0bd7086d05b64130604fa028d014581854084e07468254c1d5c0ed2077d03b581dfc0f4a084b045881d84125a07bd018580c24051a028b05e981d1a0613076103ab81de40ee609d500bf404ae071e074b03a98094c0eae055f0029815340e9e077903b481df40ed6077f03b981ce40eda0741047580c24191201b9038a804ac0f4a0847045881d840b36092d018581d7c095207f105be81d1c0516050f0608412a608520b2c8095c1db40e82075302af81d3c0e720309064481c540eae01b9047580e3c0e96038d039d81ed404a6055b0029815340aaa056103bc81dac0ee605c105c48127406b60b2d025c811a40e3601190264821240ee20845021481d7c0622021100be80b24030e02b90095832aa0853074b02f781d8c05fe050903a1810e4132d030983a98157c0ab6054d02aa81d3c0ed6073902148170406120b89025581c540952035b02348132a0853038f03a580e340e7607b503ab8156c00a6054d02b081d3c0ed2077d03b581e040efe077b03a081e94116208a7045581d840eba092d03de80c2c02de059b03af8163c0b220af302608321404aa05eb0134809cc199a0d390081831340e8e04290379823a40ec5059b83b481df40efe076b03b0824b40eae077903b9806ec135e027d0287c0b8402fd04c183ae81d3c0eda073903a0823ac0e96077d03c081dfc0ef6058f02c882bcc190a025502f5809a4165a0ccd03f882df40e8d030983a781db40e720741047580e3c0ea6075702af8156c00a6054d02aa81df40ed6078103bf81dec0b820b89024e812dc11160483026081324061201fd00dd806b40ebe0b2d02c7813d60a120c848184c20dc1092035b024e80e3c0e96055b0029815340e9e077903be81e040efe077b03b681d0406120b2d02878292c112208b70440822140f8a059b027a8163c0b0a0c8503ae80c5c0a1104f581c781d2c071a073b03ab815540ac2077903be81e040efe077b03b981d7c0622021100be809bc059204f50642817fe01b60511811780ac209eb075f02c5816540eba02b900b781ccc18150309842480d6c093a074f03b681ce40e8208eb01c781d2c04a6075702aa815840ef20773039580c240ebe03110108805f4059202b9015880a8c01b600cb030281d220613072b041b82124071e074b01c681cec06f6038303ab8156c00a6054d02aa815840e9e077903be81e040efe077b03b981d040b1e057102c281cc4190a075d00b780c5c0a12051101848220409ea088503e28166c0e5a0c0b01378060402fa01d1029140c26106e084903a581d3c0ef20773039c81db40eee0817027c822d4117608bd06928186c11ae0427021f82c740611) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x77d03c081dfc0ef60c850003832ac00ea018706ea81d1c1b22042703048186c061605088251c0e340e76016d03ab806e4071e074b03da8094c00a6055502b081df40f02077f03bd81d7c0622064b02348128c190a000701d44128e0e96075f01888193c0e8e074f03ba81ce40eda074104a281b7c058e03bf0679802940746074503a4803ac017e03cf815182b520267012b03a880dec071e038301c681d4c0eae055f02ad8014c0aaa056103a781ce4079e049105c4812540265049183a8808b40e76016d03ab806e40e9607b503a981df40ed6078103bf81dec1bba04a30642804dc000e012d02488131c115e08ab02548165a0947076b06ee808b40eae01b903a581d4c0e9e077903b981ce40eda) (ReplayFast.packedGroup 0 0x2cbc13340ea904a983a581cec0f6a))))
def a5 : List (Nat × Nat) := [(149,0xe106b83501920a104c8184098013), (153,0xe106b83501420990308158098013), (155,0x14908003601ae0a804c82400d006102c0124082013), (278,0x7481a4092013), (280,0xaa82d00e803c01a80c8048014), (309,0x2000f907483701a80d0054827813809904281840a004c0248104060013), (355,0x3001720a904c81a00c205802a80c0040013), (388,0xfc06a02000e806c02e0160078013), (399,0xc3c1f00e807083501900a104c8184098013), (487,0x7c02d810007903a01600ae03e01c00dc04c016), (532,0x7c83dc1d00d706002c01480990438184040013), (564,0x4001d80dc03c81d40aa013), (584,0x2000e906e03601ae0d4068032018009e04e02641200850308130040013), (586,0x70835019a0c806102941420840308154098049), (593,0x1f00e106b835019a0a4050826410e068030815c092013), (596,0x10007c83b01b80d806b832c1800a804f027013209003c01a00c2058024808002600c), (608,0x10007c83a01b009903e81d40aa013), (634,0x7c83dc1ae0c005402000b403a0100078038013), (647,0xbe83500e805c02c01540a4014), (648,0x17807c03a410007903a0160070029), (715,0x3b81bc0d0063023809c013), (717,0x3f01a80790360184082013), (731,0x4001d80e806802c00e0013), (757,0x7e83ec1960bd04f027012408a), (767,0x17807c03a410007903a0160082029), (769,0x4001fa0f4076037019609e04e024811407c), (770,0x10007c83b01d00dc06c032c13c09c04c81d40aa013), (772,0x10007a03b01b80cb04f02700f8013), (793,0x7402c01520a404c8220072028), (797,0x3e41d00e106a02841320850308130092013), (800,0x1f80d404001f40e807102e0160078013), (804,0x1d00e106a03201420990428184098013), (805,0x3b41a80cd03c8184082013), (806,0x3f01a80790388184082013), (807,0x3e018008003c81a00b005502080d4060020), (809,0x3a01600a60520220050013), (810,0x7c83a01600a90530290132088), (811,0xb803c00fa0680308140060013), (813,0xb803f01e00680308140060013), (818,0x5c01c20c405082300d00610280130060013), (820,0x7483501900c506102100aa049)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x74b01bd80e0c0ea6055f02ad815540ac2077903b581dcc02ea06a70066805f402fe048300e8822fc095e07610449822c41bae05c103048212417120889031a83614064308b302f3403360e8e07bb03a781dcc0e72076d03bb81d04031601ab00468022c019a00cb006381e140ebe0743067480c820d4f074703dd81d440eae077903b981ddc096e04b10241805f40316008d00658031c0ebe067b82c781d0a02eb074f03b681ce40e82011f03a8823ac0eae012b03ac806b4071e074b01c681cec0f6a075302af8156c0aaa056103bc81df40f02077f03bd81dcc1a020b8900ba832140cf604b702588120c02fa026f0164817fc1ade059103ae805bc05c20c0f0302417fe0ebe031102ff419ee0ea2075703ac806b40ea6074f03bc81dcc0e82049f00ca806ac02fa017f024180744117e04af03b0818141162087504448171c0c6a04a384508221202eb073903a781d040eda0751068082e2411d6075703ac806b4071e074b01298157c0ab6077903b98108410520175040480654078203bf0165806ac0b2a058f00bf81d7c03ee00db0158405d60ea2075700d681de40ee604b70258805d40906059502c781d2402fa075f005280b24062200db05ce406560eb2077903ba812640942075500ee8067202eb075103ab806b40ef20773025b812c40906059502c7805f40ebe02c9018880486017e0b18808fc1d5c0256075900d680e3c0e96038d039d81ed40ea6025302ad8014c0aaa056103a781de40ee60775039c81db40e82016d00ca808b402ea075f01888192c0c9e046903a3808640e8609450163820a4077e04a300018047c199e0749005f80a8c163202c90165805f402420198808fc05d400a6038f03a580e340e7607b503ab804ac0eb201ad00ca808b40ebe0311032781d1c0ac2055503a98192c08d2037b01c18157c0ef2077303ba81ce40eda084906198131c0eaa011900ee8047c02fa01ab00ce4128e00a6038d01c781cec0e960757009581d64035a016d00ca808b402ea075f0188815840aaa07530325811a40432074303a781db40e82073904a281ed40c9e074704148094c058e03bf01bd80e0c0abe055b03bc81dd4094601a9005f8037c0e920ccf0424830cc0eaa065180ee818ee023e019c810cc001c01b601a984b880ac202eb0195011680e340e76016d009581d64071e074b03da81d4c04a6075702af8156c00a6055502b081df40f02077f03bd805d40eba08ab02c28161c0af205bb06428001c0c92063b0138806a40342021904a7419260ef6077d03c081dfc190a077303bb81d1c0f7600c703c182bc41ba9063b83ab806b40e96074f03b481df40ed6077f03a08109c0c7605cd02e2836440ec20aeb010b824b406160645862681d8a0c77077b03be81e040efe0c8503a581cec0f6a060501858350c01b600bb01d1c186c1bf2074880bac0654045a0757009581d64035a038f03a580e340e7607b501bd80e0c0ea6055f0029815540ac2077903b481df40ed6077f03b980c5c07460175017081814125a07bd03f1805fc0612026f063b827ca0c0b076104588165e10ea06308170c0c5c0ed2077d03b581dfc0b9a0d9103b080b84125a04a983de827da09470195011680e340e76016d03ab804ac0eb201ad01c781d2c0f6a005303bc81dcc04e201ab00d0805f40433002b008c81dc40cc9017582b08155400a6055f01c680e0c071e037b03ab804ac0eb201ad00ca80e8c084e074b018b808b40e76016d03da8156c0efa078103bf81dec0bb204a306428001c1a8600db005d8186c0e920df902f8809c4043201a900d081d8c00560c4d03b8805d40cca04ab00964128e0bb2042703a580c5c045a075303ab81d3c0b1e026b02c3819a4117e04950304811a40f7a0c0f030d809a404e20df9007f8040c014e0748824ac20a40bb2075703a781d04109608b104538192c0ec20c19030d80a2c121103a383a580c5c045a073b00b681ed40ea6075703a781d1c0922058f0135819a4117e03a3014580a440ec208b1030440e8e0b0e074703dd80c5c045a07b503a981d5c0ef2077301d180d9411620bdc8248c1d2c0e7607b503be81e040efe077b06428001c018e0d4281d1c1d1c0f7603170116805b40f6a075303ab81d3c0ef20773039c8163c04d6057302c382e240cd208bf02638212406ca017f00e8836140ec1036583a381dcc0eee026f00c5827cc063f07990045406560eae012b03ac806b4071e074b01bd80e0c071a075301298157c0ab6005302aa815840e9e077903b981ce40eee0133018f818ec032a0b8901d18211c108a078506a8820a40992011903a38181402fa07bb011840c7e071e074b02b08094c0ea60133018b80d940eae012b03ac806b4071a073b03da80dec0706005302aa81de40eea073903b681d7c063e064b0110819340c9e0469038f81d1c10ea0635046c81d8c053201df066a810a60596019a81b2c1dcc0eea0a7901b2829ea0747038f03a580c5c071a073b02ad8014c0ac2074f039c81db40e82019504a2810e40caa099701cf8001c044e06e103a4802ec1349019583a580c5c0e76016d03da81df40f02077f03bd83214000e022706a180374018e0747006d804de0c2a047306c8404ce118e075c8095c0e3c0e96038d039d81ed40ea6025303ab8156c00a6056103a781de40efa078103bf81dec0ee60775039c804ac0ea201b90099804dc0c920b89024a80d6c14f6031f0398810a40c2e061f021c8109c087e072f064281d1c1b1e07bb00898062c01fe01f700bf404de0266038d039d804ac0ea2016d03ab806e4071e074b03da80dec0706075302af8156c00a6055502b081d3c0ed2077d03b581e040efe077b039c808b409220b89024a819a40946073101d183214026e00070097806540952084d0458819940ec20273049680c2c041504a983a9822fc098e0771025440e8e071e074b01c681cec0f6a025303ab8157c00a6054d03a781ce40eda074104a281b7c058e058701df833cc1842075d040480e8c073e0745018b81d2401d6099b0396809240b2d) (ReplayFast.packedGroup 3 0x2330615024a808b40b0e04c703ae804640f6e071784898303a0e2b075f018581ef40e7a077303ba81ed402ea074302938108c0ea206150001808b40b0e003b0379c1d740acb025f0607405d601b2012b8000828da023f075303ab8157c0ab6005302aa815840efa078103bf81dec071a038301c780dec0e76074b03da804ac0eb201ad008f81d4402ea06d903a38178c04fa028d03af8149c084e04c106428186c0b0a059102b281d740dbf016f06074178e0ec205e3030241b660ea60285014580a440ebe07610458818240a4606a784248132202eb074f03b681ce40e82011f03a8823ac0eae012b03ac806b4071e))
def a6 : List (Nat × Nat) := [(102,0xaa84001b00c906382d01320740308160082013), (140,0x2000f907a03701b00d406803341700b505482300fa07803a81840b805802a81480a004c0248104028013), (143,0x3841a80a104c8184098013), (144,0x17807c02000f2068030815c082037), (149,0x30013008002c01040780380148064028011), (153,0x4001d00e106682c00e0013), (155,0x2000f907403601800b805a81e00c205801800a4040013), (186,0x180098040016008203c0148064028011), (202,0xab03581920c704381840b0013), (212,0x1f00c004802000f207403401600a004101c0080022008), (268,0x1f00c004802000f207403401600a004902080a4040011), (368,0x1f20f506a02d40e80710308160082013), (399,0x9a02d00e806d01e00d4064014), (400,0x3ec1f00f50720350168074), (434,0xaa83c016808003a01c40d004901e00c0026011), (465,0x5582000f907a0360170078030816006c013), (532,0xbc83580ec05e02c015c0a4016), (584,0x1800a804802000d005002480d4040013), (593,0x3ec1e40e6072032c1840a2), (596,0xbe03f010007d03a01c40b8041), (690,0x8c83c00fa07103401840a0030), (715,0x4001fa0f4076037016a07c), (753,0x4001b80cd05a81f00ea013), (767,0x17807c03a40e806102c0104052013), (770,0x4001e80dc06682d40f8013), (797,0x15606b01780b0057029013c092016), (802,0x2c00fe04001840b805702a8140040013), (804,0x2d01500680248104026011), (808,0x15606b01840b0057029013c092016), (829,0xf90748324050013), (851,0x3b01b80d0066832817a04c), (876,0x2000dc068027813807502a813006a013), (879,0xb803c00fa0710340184060011), (889,0x8c83c00fa0680308140060013), (906,0x4001e80d806002d413007d03c01840b00500208080026011), (907,0x1e00d403e81c40d006102e01600aa0520280110060014)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb89049d82b040eba039f005280f041222057503a8402a600a6011f023f81cec0556073d01c781d2c0f6a031103a781db40e82073904a2801cc02d2075700e78094c0abe055b02b081de40ee6017f01378085c0592018d00c38063c0322020b06e5802a40d7607510258812bc019a011b041481084076e06dd0360c036c167106bb83da81d5c00e601cf01298157c0ac2011700988064c0b6e013303d2828820327076f00b481f940e42013e8098c351c0eb900a983a581ed40622016902c081d44022e00070116804c40152058702ce402a60e96074f03b681d040e72073d04a280ae40c9e02b100548064c0e8e074903ac816ae014a035d066b81fc20b03058b06d581d7205570053008f811fc0e76075700398073c04a6055502b081d3c0ef2077303ba81ce40eda07410155805fc04de058103a580e3c0076003900008000c000a00d30074803140ea2074703a4820a41186044902268261c1942074503b1816540eba07ad017b8232a0b03077903b981d5c00e601cf02b08155400a6011f0155805fc0322018700c680b2408fe073b00b48157c0ab6074f039c81db40e8201cb006f80c440f6a0dcb01c781aec128a06cb01588000c167206c103a880f0e023604ae8155c11fc0e7607570142811a404fa028703a38212c0ec2098301558072c06d7036b04f840aae115a074703a781dcc0eea073903b681d040e9608c301c480dfc071e0419068c8219c102e003b01a781fcc1586000104be4047e0eae007300e78157c0ab6055502b081d3c0ef20773039c81db40e82025f00c4805fc03020469013e8045c023607a5042681d840ea208a904c8812bc0eba01670186836941b5607b7039d831ec0e95007383ab8014c0aaa077303ba81ddc0ea6011f039e806f400e60747008c81d0c055603c30069800e409070097046d40f0e0aaa005303ab81d4c023e073d00de801cc0232074303a38094c0e9e077303ba81ce40eda074103af80f0c007600390279802e40192074903a580e440e760003000282c340ea103c383af81d5c023e007303a38155400a60753039e806f40232074301558094c0ab6056103a781de40ee6073903b681ddc0e82009700c48068c11b6046700bf802e4019201d103a481d2c0ec20df9043980e2406fe098504588185c0c6a086702b98160416a502ab839e806f40ea6055f0029815540ac2077303ba80a2c0522028503b081d7c11620523062981e8c10ee074b036c8032406fa0039039d8043413de03170146c28040eb9011983a381cf40ee6077503bb8033c0f060039004b8236c1b1e0aa7014880a140e96076106f581d7a00e70757008f81cf4037a075301298014c0aaa056103bc81df40f02077f03bd81dcc0eea011903b0818140bc605cd03af801cc190a00e5001c80624057a017f00fb80ac4045e02aa8039c15840aaa0753008c818140ec205cd03af822c410ea063502ee8178c0eae011f039e806f400a6054d03a781dcc0eea0741003980a34083200e9020381d2c00720749018883304021a02bd015a825a40ec600eb007783104160a05ab03a2401ce0ac2055503a9804640c0a076102e681d7c0bc60757008f81cf4037a0253002981de40ee607750072800e4031202bd00bf807dc056200730155c088c0265028d8414815840aaa0753008c818140ec205cd03af822c410ea063502e3817740bc60757008f81cf4037a025302af8014c0e9e077303ba81ce40e82028d015580f0c0ee2081105c48265c090608bf045082214182e03a103ae80efc02de07b90002800ec0e5f004500154120e0e72074f05c481d5c0ef2077303b681d04078a099106508120c0aea0595067981d7402fa0b0503a2805bc061a026f0396c1d8c0e570245060540f160eae074f01e240f0e0ea608b103ab81d3c0e72076d03a08375c0992084f045081e2410d203c3044280e6c077e03bd04c881fd4078b066903a840aae0ac2055503a9804640c0a076102e681d7c0bc60757008f81cf4037a055f002981de40ee6080f023f8375c0312068d00be40a360ea6074f039c81db40e82073b0407824640992084f019b80efc11420789043480f140785011983ab8047c0e7a01bd01298014c0e9e077903b481df40ed6077f03b981dd40e72076d03a0824b40232028d00bf809bc0312003b001c800640e860829021280aac0e760391023f824640e96075f01db80b84083f058703ae40aae0e86074f039c81db40e820003000281cac0ea1011983b481df40efe076b049681d5c023e073d00de8094c00a6074f03bc81dcc0eea073903b681d040232074b01c881cec0556017f0137806240076003900008000c000a041f03a181d441052072b865080edc0eba05950382c05bc0f720c0e8155c1d2c0722073b043781d5c0e7a01bd01298156c00a6056103b681ddc0e82027d014581d7c083a061b04c280aac0e86082901f1822e410ca042b81f580f5a0557073d03b981dd40eee0001001d802b403460df903a4803041bea01ef83b180aac024700f90050404660ed2077d03bf81dac125a0757008f81cf4037a055b0029815840ef2078103bd81dcc0dfa017f00c0809f40232075f009180434034601ef020e810ac08460d3903d78321203df01ef03af80c2c0f7a055b0029815840ef2077d03c081dfc0ef60775030a8186c1bf20749005e81c7c190a07af061d833e40e0a076302f781c8e03360758838fc1d7c0a4e058703a8805ac0eb9012383af81cf40ee60775026b800ec0e860123038dc149c0ea106fd839e81dcc0eea018900d5800e4039600bd007080e8c0ebd049586fc8186a02330757008f81cf4037a075302af8156c00a6055502b081dcc0eda027d014581d7c092a041d01c880e240c2a06fd038a804641a32081101a741c560e7607b5039e81df40f02077f03bd8321401b20001026b81696008a007704f5412560eae027d039e806f40ea6077d03c081dfc0ef60715039d8203c02320c8503d7803640b49011983ab809f40ebe076903be81dfc0ed6092d03a981de40ee605270211804640ea1) (ReplayFast.packedGroup 3 0x47386fc81d24023e04730155417660f6a059302c381d740fca031704f9411ce0eae077300e781de4022e018100c88173405c2076103ae81fa414020a3081e0c02a40ebe075700398073c04a6055f02ad8014c0ac2074f03bc81dcc0e72076d03a081d441322058f02578046c0302018900c5806ac09e60615030b837e40e92011f01558280c0dae04728155c1dcc0eee0747005a8236a023f05d9014881d1a01530073012981d5c00a6055502b081d3c0e72076d03bb81d04023e047f039d805a40ede02ab039e80e0c071e037b04a281d2c062200a90142811a404fa028703a381e94108e084b03b0810840c6e092b01f1822a4115a))
def a7 : List (Nat × Nat) := [(57,0x1c20d40508184098013), (84,0x7083501520a103c81840b0013), (140,0xdc06682d013005802a80a4040013), (143,0xf907a81d40aa013), (145,0x13605f82d80fe07601c00dc064016), (152,0xb803c00f204d0248104060013), (201,0x14c07883840e206102e0134088011), (247,0x26c0fe07b82fc16c03801b80c802c013), (326,0x1f20e106682a40e0013), (341,0x2680b403a010406e013), (437,0x7a02f016a0a90508264068019), (480,0x1c20d405482840c20580240104060013), (481,0xe806c034019208802a8134090045), (482,0x1d20d40640314108013), (527,0xf907482a40e0013), (533,0x7b83c817e0ba0598288124032), (569,0x15609a03e41ee0f5070835015206102c01540a004d024810402600c), (577,0x46416807401c00d4064014), (586,0x5582000f907a03601700b703c01840b0013), (704,0xb803a41920a90400134026011), (722,0x46415009003401400700300148080022008), (725,0x3601ae0c205b82d41600a9051026412408a04400a0030013), (748,0x2e00f907482a40c204d0248104026011), (861,0xb805301d00e106a02840f20610248104026011), (864,0x14c0a0033018008003c81700a004d0220104052020), (894,0x2aa10007a036013006102c0104040013), (898,0x5c01e007d03881a00c2011), (906,0xa804c02400d00580280104040013), (909,0x10007c83d01b00b505481e0090013), (911,0x2000f4074836016a0a903c01840a2013), (913,0xab03580ec05e02c014802c013), (917,0xb803c010007f03881a00a002f), (918,0x17007f03c0100071034014005e013), (919,0x8c82400a00300100044018008)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xce704db82e94053b080505c44063e0ea6027f014481d841aa608b1042481824099100f381c681cec071e074b03da80dec0706007302ad8014c0aaa056103a781dcc0eea073903b681ddc0e82018f03a18251401e60311014e80454022602df02e881eec019603b9046d8023c04fe028903c281d84130608d903b181aec076e041303a4803b41023029b005041aee1082083d031840ee600e6038f03a58063c01e6031102b08155400a6055b01c681cec0f6a029d016f8174404d2074f03b681d040e72074304a2820a4084206a901db80ee4144a0ba5042e82014026207f105a081d420ba3074f03b681d040e72074304a281d1c068e0829021080edc107a085d04f881d740bca05df03f281d840b3307bd016cc075405a9029d83a781db40e82073903a1825140e96025303a3802a410520421006f802fc076e03b903a4820f4199d025383dd8359201e7074f03b681d040e72018f03a182514071e074b01c681cec06f6038300398156c00a6054d02b081d7c1ae6043903a3818540c2e099d04db81eec0b9605d102e181d1411320761044281fa4061601d504e980b7c05b20cad0464803c401e60755048681d8a031f038d039d80e3c0e9607b501bd80e0c00e6005302b081ce40eda018f03af835cc0e8e00c706c78044c1a720ccd03b080bfc07020d6280c7c0e340e76038f03a581ed400e6055f02ad8014c0aaa056101888036c019a0ccd0054c02a40e8d00cd839d81ed40e9e073903b681d04021601a706e580024000e07510257812c41932048703ac82e24036601948054c0d1c0e96076d03bb81d0419be00ff03b081e8c18f205df031b8211c07be03e10204824ea00e7055f02ad8014c0aaa056103be81e040efe077b039c81db40eae007300548321404a6029d00c7816640706038f01bd803340d76074b0260818541a9a04eb03b081d2402260983068a80e020b33075700e781d3c0ef2077303ba81ce40eda0741039e81cc4037a06150073800e4008a018900c08045c0236075102578249c001e0d1f039d4063e0ef6077d03c081dfc01520c8503ab801cc039e077903b9816640e7a01bd040881d44022e01650006808b40302018f0482420460eae0599039e806f4053a077b03be81e040efe00a90642801cc00a6077303ba816140b22075d03c781d2c0722073b00008367c0ff70045001d41e3e0eba07b3026b80c5c0d83025f046541666053a025303bd81df40f02077f00548321400e6075702af8156c00a6055502b080e340706038f01bd81cec0e9607b50360816640f1e01b900fe810dc0ea2061b02c28164409d6075d03fcc09941195078f83a581b040e7607b503ab8073c0e9e077903b981dd40e72076d03a080604022e011b03a8816140ae208eb02c881d74096e031704658097404ca026901388372c09d60ccd00008186c0e8e0df902848245c0eb2019503adc23fc0ea9059983ab8073c0ef2077300dd805fc03020469013e8045c1096076103a8818ac0c6d029d812981dec0efa078103bf802a4190a007303ab8156c00a6054d02aa815840ebe01bb039880e340706038f01bd81aec0e76074b0117805a40f6a0311006d8193c1a860747000381d44053a0b8f066f40a760ebe077b03be81e040efe0c85011781d3c0e72076d03a081d8410ea0983031882b3411b207a5044381d740ec60c9d02cc80a7405360299044981d240eb2073381ae8142a0e63075700dd8073c0ee60775039e8006401ca0469013e800e40ec2025f045481d740e4b030d011181ecc119506bb83ab806ec00e601cf02af8156c0e9e077903b981ce40eda0741035d80604022e011b03a881bf611d604ae835dc1dec0efa078103bf802a4190a038f03a58036c0622038d039d81ed400e60169012981d5c039e055f02ad8014c0aaa05610137806340316018700c88337c1b1e0dcb035d818140012075101e182ce204a7077b03be81e040efe00a9064281d5c00e601cf01298157c00a6056103bc81dcc0dfa075f00dd80a1c02fe0019016480634071a038f039d81d2c0f6a0311006d817fc19be02b103b08088c0eba07218454816da0dfb077b03be81e040efe00a9064281d5c00e601cf002981de40ee6011f000c80e34071e00cd039d81d2c0f6a06c100bf806e403fa075102c2816440eba07e50465809a405ca0ccd03a3817340ec206dd83de80b520d83073b03da809bc030e0dcb000381d440b0a05910239c1d7402f703170465400660eae077903b981dd40e7a01bd00bf8062400760019001c403360ef6077d03c081dfc01520c8503ab801cc039e077903b980e34071e073b03a581ed4019a01b90003805fc030e0dca8066c01cc071a073b00b480e3c0e96077b03be81e040efe00a9064281d5c039e055f02ad8014c0e9e077903b981ce40eda074103a8823ac095e011b00bd80634031601910275803340e4a03110360403360ee6075700398073c0ef2075102ad8157c0e9e076d039c81d0411d604af008d805ec0962038f03a580e340e7607b503bd81df40f02077f00548321400a60561030b810dc026e00cc821bc07f4035a03c1828481d620153025303ab8157c0ab6005302b081d3c0e72076d03a0802a4037201fd00dd806f4035a075103af81cf40eb2099102c7812bc071e04390644818540c2e088d06f88142413c100a983ab801cc039e025302ad8014c0ac2077903b981dd40152075f01e081d2c0722038f021781cec0e7a0473030a8185c023e017f00c4806ac0076003906fc8000c000a000103a481d44017204368239c1cec0b1e059302c381d440eba000303dc8255a078300a903af81d5c00e601cf01298157c0ab6005302b081d3c0ef20773039c81db40e8203c1039d80e3412320473037e80604022e011b067781d4208e7073d03ab81d3c0ef2077303ba81ce40eda0741008f805fc031204f3001c8135c019200bd03a381d2405c2041f04c340f060152075f03ab801cc039e055b0029815840ef2077300b481dbc0f6a03c1008b8060404de018900c5806ac09e605d9030a811cc0c2d) (ReplayFast.packedGroup 3 0x9cc04e40bca05e3041a809f4077204ff01158001c08fa08398247804b2106f00db006f80ee2105f055f0039803cc0ea6081b00e0802340e8e038f03a580c44071a073b03da8156c00a6055502b0802a4021a010f01628042c105e0797041a80ee404560007015881b9400d9083583b981dd40006003e8417c1cec0f6a082106558000c0771081b83a781ce40eda074103a8823ac1035082183da8001c1955081b85bc81d42011b038f03a580c4401e6075301c681cec0f6a037b01c1801cc0abe055b0029815540ac2077303bb81eec0196025300898063c011a0091035481e0c0773034703a781ce40eda074103a1825140842))
def a8 : List (Nat × Nat) := [(12,0x6a02600e806102e00a4040013), (57,0xe106a02840c2013), (70,0x74038414209903c818406a013), (84,0x28010007083701aa0c004c82000f203801a00c0040013), (102,0x14107403601aa0d004c82400f20610268104052013), (121,0x3a01c20a104c818409a013), (156,0xa084602000e806e03601aa0cd05a826412807903a81600a004901c0080026011), (189,0xb803c00e20680308134082030), (199,0x4001b80d5068027813807903a813006a013), (297,0xa0030010007902080d4060020), (334,0x1840a704b8228108013), (364,0x17c07e02000fa074036018409a03c), (480,0x7c83dc18008002b00a4040013), (539,0x1f20f707083000c205902a80a4040013), (569,0xb803c00d00610268104060013), (716,0x17c07e02000fa074036018409a041), (744,0x5f01d00d504c82000c204d02080d0050013), (861,0x2000fd07a037016207c), (864,0x8c83c0100071034018409a030), (878,0xbe03f010007d03a01b00b8041), (894,0x3a01b00d006483101840a204c8248114048), (912,0x8003f41e20e806802c00e0013), (914,0x5c01e0079038818409a029), (920,0x2000dc06a02600f206102680a4040013), (921,0x7b03781b00d706302dc132056), (941,0x73035819c0c706102180ae013), (967,0x1e009803401840b004d02080a4040013), (1020,0x9a83c0100071034018409a030), (1021,0x8882600b002000c8058028008), (1032,0x13605b01fc0f203e01c00dc064016), (1037,0x3a01aa0d00668264090013), (1040,0x8802400c204902080a402200c), (1047,0xe8070828413207903a0184070013), (1050,0x8c01600920380100064026011), (1051,0x1d00d806a833416a09903c8104072013), (1052,0x2900d5066832018a06802c0140092008)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7b503db81ea4066e075d03a280c94115607f10246c12341b91049383a5801cc00a60561069c803fc0ec207bb0458808a618f207468046c0e340e7a039103a58002c00e6055f0029815540ac207af006c802340ea6080f006a8135c012e010d06c7834e40ec205df0302403560ea6074f03a0806f4038601b500e281d440eb2075f023e8131c194e08a7057940236071a073d01c881d2c01b207af0005801cc00a6077303ba802340072003d00fe8070c038a0001000781d440ebe058502c8806bc0eba08cb05cb809941b1d008d83a581ebc0016007300298158404be009700868363c1a720761063c81e941152075d01148059c1b01000b80398014c0ac2077303ba802340e7a000b03a980354038a0883001c80114021a08a50249816e40722074b03d7833dc0ec20c79045481d740446078e82dcc1cec0f6208888249c2294011a073d006a8071400a6077303ba8158400e60883001c80434008a000b03a98157c0ab607430249816e40f420841042c81d2c19ee08bb863c81d820b73073b03a1820a4117607b903da81eac0eba074b046181d140b72041901e4c0f24077908bb839d81dbc0e86073d03a781dd40e720cfb0146800140ea203bb0257812c4090e080905c44124e0e8608a50414802340e7a00d500e28014c0ee6077502b0801cc110600390086802b40a9a074f039c81db40eee074101c880e1c06fa0919042d832f40e9603b701d680c440e92008504b481fc401de00eb007680d2c0e8a0763059080e6c073a0493004f822be054a098c8452c02340e7a00d500e28014c0ee6077502b0801cc1106003900868025c04be000b03a9815540e72076b03b481cdc18360a6303a781cfc0e9a077d03c081dfc0ef6076d03bb81d040e8e08db013c80a2404fe076104c181e4c1142039101c480dfc10e6073b053a823640c62016906d381d8c11520767017b832540eb908a183a5822560622025283c9c1d1c0ee6077703c8c1e440f26008e8441c0394084a040b806981d1a01ab008d039e801cc0ab6005302b081d3c0ee60775039c81db40e82075f020581d0c10ee0747044a8220c01aa00c9005c8185c0e96074901c8821641bf2073b04c38068c112f0005001d4220e08160743044a802340e7a005303b981dd411060038844ac02340e7a007302af8156c0e9e073903b681d04038601b503a881d6413220893868782eb21107056100398102c0e86087703a381d7c0abe005302aa81dcc0eee009700868236c148e05d7020a810bc0e92074b03dd8023c0f220d3906ab81d84062e06bb02f6c2d240eb9040b83af802340e7a007302ad8014c0ac2074f03a08094411060045004b804341126083702ea8102c083a061f03a481d2c1a2a07af03b1834e40bda05e903b08339418f10893800581d4c011a073d002981dcc0eee074703c18363c011e074b03c980e440e7608898000833ea1107008d039e801cc0abe055b002981dcc0eea0039001e8070c0002000f03a8806bc0773048702574094601ce00cf041b81d1a0017008d039e801cc0ab6005302b08002c1102025100728039c106d025182b08002c1106005302ad801cc011a0881039e815540ee60775012881d7c106e05d5020e818140c3e074b0185814241a7207590086806d40071025182b08002c110603b9004681cf400a6077303ba807140072025f0022801dc1112000d0115801b40f320251022d80e940eba025b81868095204a3000b0115815841106055f0099805ac061a025b012a809440b7f08ab02df422260ac2000b0441802340e7a007302af8156c00a6074f03b581ce40eda074103a8811f4095e0a0b04938003c0fe2073b067d837741a9201330111805bc0cc90887800682ffa110707a103d9804ca1103073d03b981dd40e8e00cf03c1821b40ebe087f004b800e4007a01c300008003c0ea20cbf039d421fe0e8e077303bb8236c011e05d703d181efc10f30d5303b0421b60e8e0783039e8033c0ee6077503bb807140072009705d48236c011e0761014481e8c1aa503b98005802340e7a086d03a38033c0771086d804681cf40ee6005303ba8156c0abe007300798070c0016000d001d80af4021a0045012f815540ac20877007280c3c045606e5009981b8402d607b301868303c0bc602b08005c01cc0ac207430005821b410ef075f0211820da10db008d039e8156c0abe007303a1803cc0386005303b981dd40ac2000b0212800e4057a010d00228097c105205550187804cc061a022104368108c083202b103a58178c0f6e0cde8436c05ac0e86008d039e8014c0e9e076b039c81db40e8203b704cb82464002207f1039d8367c1bba07f503dc81992084b0743041481094106e00df0069803140e9608c303a4821bc172608590434c0fa407790837855581d7a0017008d039e8156c0abe007303a1803cc0386005302b081d3c0ee60775039c81db40e82074701dc8034c01aa00c9005c81d7c0c2e074b03a480e4410b2098706fc81cec0016082f80d1800ea07730747004681cf40ab6055f0039803cc0386005302b081dcc0eea0777001c80114012e03b903a580e4410b2073b0099805b4000607b900158170e0f2e079b004740ee600a6073d03b981dd40386003900868025c0e8e077703dd8023c0f2e013903c8803fc0722073b0146c05b414910139818880c5c051a075e8079c1d3c0e72076d03a081d44132209348046c01cc0abe055b0029815540ac2074f039c81db40e82038d01c781cec0e9607b5007981d4c1036016d004681d7c1ae6074703dd804e40e860945021c82674144a09b7030a8185c0e8a0a4302e58170c11320761044280c2c114e04c70264813f4091a04bd05c481d54100a039f000e80dcc0e9200c90001803ac1845013982b0801cc011a075f06b981d1c01e6075301c681cec071e074b03da8014c0aaa00c706c78044c199a0d39018b81d84026605cb035d40236071a073b02af801cc01e60753040d805b4071e074b03da8156c00a6055502b080c44011a074701a380704106e00a90417804340271) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x29b007780a94131a07628453c1d0c1406058703a8822960eba07b700984164e0e7a077303ba81d7c0a4e071f02c98161c0ea2075d00e181edc0fca0317012a8220e04be00388249c1d0c0e9e073903b681d0401be04928192c02340e86085b03a781db40e720741048c80e340e7a039103a58002c00e6055f02ad8014c0aaa056103b981dd40ea6080f006a80c94007201cb0249c0324017a00e103af81d1c0e9205d5065b802940c3603ef03f880cde069608f28192c157c00e6039103a581d3c0eda073903a0802340e860919042d80c940aaa000b01c681cf40ea6080f006a804e40ab6056100868068c092600df0064802f401c2075f03a381d240baa04948192c1d4c101e074f039c81db40e82) (ReplayFast.packedGroup 0 0x2c6c16340ade057d065780acc0e92))))
def a9 : List (Nat × Nat) := [(5,0xe807082840c2013), (70,0x1c20a10488184052013), (106,0x1d20dc06a834011806102c8130032013), (121,0x7403601aa0d006682a4090013), (156,0x38419a0a90408184082013), (276,0x8003f41d80e106a81f0068013), (296,0x10007403841aa07801c80a4032013), (301,0x17007801e40e206c03401840a0030), (326,0x130090030812407003000c805802200c), (402,0x1c20a10488184098013), (411,0x3d01aa0b805a82c810a034), (476,0x7403601aa0d0064822010a048), (484,0xef07402fc1700b005782a4148028), (517,0xb403c80e4032013), (530,0x10007403841aa0b501c80a0032013), (582,0x3b01c20d5066824410a04c), (585,0x2000d806a82c011004101c80a0032013), (710,0x17808003e01e20e906f030816a0b005782a414409e04e024811408804001e40b004101f80e0050013), (713,0x2000f4074836016a0a904c01e00c204d02080e0040013), (732,0x8802400c204d0148080032013), (735,0x4001e20ee074034019a0b0), (737,0x4d016803801a80c802800d), (758,0x3f41f20e806802c00e0013), (968,0x4d016803801a80c8062014), (969,0x13405a00e0062013), (1047,0xab82600b002000c8058028008), (1051,0x8003a01c20d505c02d40f0013), (1076,0xe805f82e016e0b305802a4148028), (1078,0x2000d506682d013007903080a4040013), (1083,0x8003a01c20d505a82a40f0013), (1084,0x4001e80d506682f00f8013), (1087,0x13408003e41aa0cd05a00e0048013), (1088,0x4001d00d806a833416809803080a4040013), (1089,0xb882600b0038010006402c014), (1091,0x9402a00f204901a80c0052019), (1092,0x110048018409a0300148080032011), (1097,0xe807083601ae0d506803241840a20490228110048), (1098,0xa003000f206102080d4060020), (1099,0x11804c02240b002000c8058028011), (1104,0xa003000f206101a80c0040013), (1106,0x5c01e00790268124082013), (1107,0x5c01f20e905a82c01100790268104050013), (1111,0x10007f83981c80de06102f815e0a204f027012408a03f01e40ee037), (1117,0x4001d80e106a82d40f8013)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x76b03b481cdc18360a6303bd80e0c14ea0da703b38019c068e037b00058156c0eda019302108162c13a208f303a8821d410d601c103b08205c056202b30511809ec04ea0503045e813bc182e09c303ac81f14053e0c0480c9c0f5c0ac205550029801cc071e0225003a81d2c062200a900a480b14022a0067004681cec0016055f02a681df40f02077f03bd832141a8600010003800240ea2056d0483810240e920197058c81d1410ae019301f083244185e0b9502d481d541742076281f0c1d64068e074f039c81d04108e084b05dc82f5c07c20b89045c82cb20327038f03a580c441632075900398019c068e008d039d8156c0a9a055503a781ce40eda07410393813fc0912047d066381d4c054a019300f980aca120f034703a781ce40eda0741048f8184c11c307f10416c20b41681061381a3836d4167e0749058c81d6207af056102aa8014c00e6038f0112801d40e9603110054809a400ce034701bd80e0c011a073b00058156c0efa078103bf81dec0e52061302ea8140c128608bd01eb832140ae6058503a8805b4000e0d4282b9c1d7402de08cb032b80e5a07af074f03a0815cc0b1e0587060c81d440eba090900b68289a00eb0073003380d1c071e022500468002c0ab6005302b081d3c0e72076d03bb81d040ebe05d502138250c0c3608b9003a82514120e09d105a6821ac17e203d6803ac158400a600730005802340e76006701c180e3c06f6075f02ad81754084e061b01128250c11720891047081d440efa078103bf81dec190a0007003a423860e96074f03a08161415e6075d0484805bc0ddb0c0f0134834e200eb077b03be81e040efe0c8502ad8019c00e6075f02ea81584084e061b01128250c1172038f03a580d1c011a073b0029815540eda077703a0801d400da078501ef821d410d6076101eb80c2c1a720d4300d3807ec1bf1007583a581cec00ea010f06e5834e4072f060503a94089600ce008d0005801cc0ab6005302b081bb4044a075f02ea82384121a038301bd80e5a121b073b03be81e040efe077b03b981dd40e7a0907064280e340002090b803b800f2120f074b03af81cec0b1e0587038f81d440eba0003045bc0c5c18890397847081d2c00ce0073011281d7c0baa06eb000581bb4011a073b02ad8014c0aaa056103a781d04072e042705fd80d1c0c36088b03748140c112208b70442824241a72090701348161c0e3e06568484c1d8410ea0e0a8483c1dec0efa078103bf832140e96030b069c8371c0292000703a881614126608ff866981d4a11c300670039808940ebe05d5000581bb4011a073b02ad8014c0aaa056103b981dd4071e086f020e81cf411c208e982e1800f40ea20001033d423860ebe074f03a08097c00ee038d02c381c7c0eba0c0f062381d82071b077d03c081dfc0ef6038c8112c019c001606ed004681cec00e6055f0029815540ac2077d03c081dfc0ef6077303ba81bbc044a073d00e2800e404be0077004b80434057a08a101c480dfc11c208e303a8823a40b16038c8474c1d74061a08cb00c780ac211c3077303bb81e5c0f36076f00c780242044b006703778002c0dda008d039d801cc0abe005302aa815840706038f01bd81d2c114207bb0188809a4021e02c500898089411d2075100e082384056108e983b981ddc0b16058103ae8063c02de025503cc80242044b031103dd81d3c0efa078103bf81dec0ee6073903b681ddc0e820c8503c1837540122075102f2809fc031e076104c182b340b390067804681cec0016007302af8014c0aaa056103b981ddc0e8e022503af823a40ea208fb00338236c11fe038301c780dec0e9608a100c780c441b1e026902c081d0a11ff0747011281d7c0ee6077700338236c04fe055502b080a240ec209830005802340e7608e903a8823ec00e6055f002981d3c0eea073903b681d040e7a01c5001c8097c008a010d045080e2406fe0873046c8063c159a063103b1805a40b72075d03d280bdc1b4a07428033c002c011a073b047481d4411f6022503af81d1c00a6077303ba8025c022608a101c78019a11f707b103dc81d0c0b16075c8474c08940ebe0747004681cec00a608e9004b8044c0b86073d01c781d2c0f6a08a08474c002c045a022503af81d1c011a073b03b981ddc11b6079301928238c071e08e1032481d2a11c7073b03ba80a340e7908e1813f815540ac2028903b08260c0016007302af8014c0e9e073903b681d040706038f01bd81d2c1142018f0134804c40ade057d045482d62044b0747004681cec0016005303b981ddc044a073d01c781d2c0f6a07bb045f81d44045a064902c381d74062e00ff01348044c13e608d783cc8023a117f074b03a381df40f02077f03bd8163c0b0a0c8503ae8107e1b1e0317059e408960e8e008d039d8002c00a6077d03c081dfc0ef6022502e181d440b1e0591064281ec40002041f040cc026412fd05c380e1820d2083f077303ba800041b1e003d01c8c0e3c0e95022583a3802340e76000b03be81e040efe077b03ba801dc012e0793011280e3c064a028d03a88163c0b22038d864280e1e0002097e8192c1d1c0ee6077702e140896021a009703a381d2c0f760d8f04f781d0c062e041e8046c002c00e6055b0029815840e9e077303ba81ce40eda074101c880e340e96073d004681d0c1232085b0249808940e8e07bb019281d7c0b1e058703a881d74038607b7018b800e406fb010d007f40c96044a074702b08156c00e6039103a580e340e7a008d03a781db40e72074103a18246410b6049300298071408fe0097008681e4c1141022582b08156c00e6039103a580e340e7a008d03a781db40e72074103a18246410b6049301928002c00a6022503af817540b25022582b08156c00e6039103a580e340e7a008d03a781db40e72074103a18246410b60493019280df4070e000b002981534038a047f01888097c021a02bd04b48229c0b1a0cf7007f81d840f3a0c79045481d74044a081882c6c1d0c0e9e073903b681d040f6e07a903ae816340e89) (ReplayFast.packedGroup 3 0x1d60ac2038f03a5801d4062200a901348043c0eba057300b78064e181e05df03b04043e07ae056102aa8014c00e6038f0112801d40e960311005480b1400ce0347004681cec0ab6010f00c9805a403f6016d03a980ac40ea208ab023e811a409fd010f81eb815840aaa0053003980e3c044a007503a580c44015202df01628043c0e9a074f039f81d040efe077d03c081ce40ed60769039b8306c14c6077b01c1829d41b4e076700338002c0bca05df015880adc0ec201f300e081ef41732094b03a881e640fce07df03f68162c180e0c8503e9801ba032703d702b08155400a6007301c78089400ea074b0188802a4058a074d03a781cfc0e82077f03be81e040e72))
def a10 : List (Nat × Nat) := [(51,0x1c20b40508184070013), (58,0x1c20dc06a82d414209903401840700340180080026011), (70,0xe105082440c2013), (201,0x5c01ea0f006a82d40e20680308140060013), (274,0x38414206101c00d4060013), (402,0x13405a00e002600d), (446,0x8c830010004101e00e0060020), (451,0x9402a00d003501800a4032011), (454,0x9402a00d00350180064026011), (456,0xe10508264080013), (459,0x4001e80dc05a81f0098013), (527,0x300168071030810407003501800a4040013), (697,0xb804001e80f006e02d410006803080c0026011), (710,0x5e02000f8074837816a0b004f027011008003c816008203f01c00c4050013), (737,0x8c01840920380100064026011), (777,0xbc03e01aa0c905c02d413208804382000f206803080e0030013), (886,0x3c018007d03881a00c205002080e0060020), (1036,0x9a82a00d003501800a4032008), (1046,0x3541920b504c8230110085), (1115,0xf006002400e206803081400820380180080022008), (1119,0x1f20e9064830016806101c00c0040013), (1131,0x9a02d00da03c01c00d4064014), (1136,0x3541920c205a82881320920460228110086), (1137,0x4c02400c204901c00c002600c), (1140,0x8c03e41d209803080e004001900b0050026011), (1149,0xe906480c4026011), (1151,0xa603c019807d0308110026011), (1155,0x17807c03d01aa0c905c02d413208804001e40d006101c00d0030013), (1156,0x4001f20f207583981aa0b504f02700f8013), (1157,0x94826007002000c8058028008)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85f034e81464000a077503bb81d74026604ed04f181d4c1382047903f480754083a0411034481d1c0e9200a103df81a6417b1010f8033806c40e7a0773002381dd40002003b00228097c0f62000503a781ce40eda074103af808bc0e96085f008780c0c06e6075d027680dec0d2a022b005a816dc0ea2016903b7821340707092706e640dee0e96085f039e81d7c01ca01b1034381dcc008e07750000800ec057a00ad03d88001405660d8703a3821bc1b860479020281a240e920de1014d81d14140e076281b9c0c0c0f62069700b781f8c1c39010f803381d7c045e074b042f81cf401ca01b1034381ec4008e000503b0821cc0a5e0aa5063c822a40eba02230087408be0e7a00e50033806c40d0e0773002381dd40002003b00868025c00ee07b106c780c440d160a37069c82f140ec20223063c822a40eb901b1834381cf40ee6004703ba800040076010d003b8097c0f62069f00d881d7c01ca008d03a5833dc1a7e076105e2819bc03bf022303ae406c60e7a077300d84019e0e7a077300338083402c6075f00d8c19d40cd6074b023a805d202c7020d039e81dcc008e07750000800ec021a0045012f81ec401ca008d03a5833dc146e076103cd819bc0056016f03ae402360f620679033881d740ec2016f01118195a00cf073d002381dcc0eea0001001d801140b7207530296801dc0f620005003381d7c01ca086d005a8043c1156008d03a5821bc10c20477020c8101400da08c503a481e5c00aa002b03a2805bc02c601a1861781d52011b073d002381d7c10da00e5029681dcc0eea0001001d80af4021a07b1000280c44056205e3069c81b5c011900b583a9808b40456022303a8835240265008d843781d7c0622073d007281dcc008e07750000800ec057a010d003b81ec4021e08c505e280acc10c20109004d828e400e7040503a44019e0e7a004703b981dd40002003b0022816e40ea6052d00d180434012e025f03d8814640012005302ea8002c0c0a030b069c81c1c083a083701168064c0ae5005383a381e0c10fd000b83a581d4c0a5a07b10002821bc0baa041d023b827040c0a0d4903ae81d4402de0d3c8004c0394018200d9006781d240e96074706fc8344a000b077903be81e040efe077b03b981dd40ac2005302ad801cc011a073b0033800140ebe00b50642800240e7a00c1006c80004019e074903a581d1c1a2605fb02f8817dc0ec6075900ef806d4105e019a8004c1dec0efa078103bf802d4190a000503af815840016008d039d8019c00ea022d00398157c0ab6005302aa81d3c0ef20775039c81db40e82038301c780dec087e074b006c8031c0176074704a181d24068e05d501ea80f4c17de061b06928247c102e0b4d0448817ec0be207590475800240ec60751017f8077c0362019b0138806840ae60cbb05ab82f5c1b160752805ac08bc016a06a301b9408be011a073b0005800140ebe058f03a8805b40b0e075d02b08019c00ea022d00398014c0ee60775039e8070c0006003b012f80114026a0d9f011740dce000a075f0033810f400e6055b02b081d3c0e72076d03a080e3c128a074b005a8124c0192083d041d823f40e8d00b58005800140ebe058703ae80e3c0e96031701bd80e0c011a073b02c781d4402da0067021e8158400ea022d00398156c00a6055503a781ce40712074703dd802d40e92037301a282e2407c2065703b080fb61aba0d6281f0c1d240e96026901388040c07af045d065980e461bf205f7014f40dce0ebe058703ae80c5c0e9e076d03a081ce4128a058f03a880dcc06b207f1067381d4c0bb207e5013880b94059e0cff030d836640ec1038983ae81d2c062e074f03b681d040e72094503af810f41052034702ea815cc0c360269013880b3c0e9200b50053823f406ff07a3008140b3e1abe0df9014fc06c40eb100058033809ec000a0742813dc039401b600e981c881cf2000b05610005802340e760067003a808b400e6055b03a781ce40eda0741000280e3c128a043b03a580c4401be00cb005f81d1c0e92082901a382e94170607f1067381d4c02d200e90667824ac137603bf03b0821740f7a07e900ea8195c05ca0b988074c1d3c0eda0741039c82514068e0ce703a9820a40f46083d0424821d4077e0b4105d381d8407da075103f480754171a09e504d6400160ac2000b004681cec00ce00750116801cc00a6074f03b981dd40e72076d03a081cf4038a00df0069803a4018a074b03a381d2410b208290461821bc172603e901df82644000a0751001d805b404be0045009a832ec045f002b009681d4c0ee2048f0332401d60f6207b503d581ee40e86074b03a281d740b0e038f03af81cf401a600c503a381d24089208c28033c002c045a008d039d8014c0ac20067003a81ec40f6a07ab03dc823ec0e86074b03a281d740ea20587020c8230c071e086f04a981d7c0892073d03b1807040e9205c3017b80a6c057a02b28116c1df40f02077f03bd808b40ea2059102ca81d7c045e0c84803ac019c011a073b0005801cc0abe005302aa815840e72076b03b481cdc18360a6303a781cfc0e9a077d03c081dfc0ef6077303ba81d0400ea073d013d8064c0ebe01c5001c8011400ee02bd014f8162c190a000102dc8231400da075306a481e640f1607970455811f41396002b02658204c0402016f00b1829d4056202b3064881d541b4e05e303e9816840b3e05a7025f81d9c18de0763016782a5a053f0075002981cf40ee6077500058023404f6019303af8071400720135012f81cec00e6075100b68238c0006077103b7804b40cca048f03a94064e0e7a073b03be81e040efe077b00c98161c0b0a0077064281d4400020a130471409ee00ea0067004681cec001600730029815540ac2073903b681d7402de010f03af817540326025f02b98303c062e02fb03b081d2c0ec60d63013ac0e24044b037f046c4064e0e7a077303ba823a2021f075d00b781cf40ee6077500e280c340072025f00c9815ca00eb02250033802340e76007300298155400e9) (ReplayFast.packedGroup 3 0x980d88043c0a320009011781d840b96052f035d80e241b1e0c790302821341152075303ae805a40ede078f0113800bc0ea20023019dc1394124e033a81c4c1a6c000a077503bb81d2c10e60961023c810740822068903a381d240142038d034c81a541a39022f839e81dcc008e07750000800ec0346006700d88043c0a320009034380b6c028a010d005681ec406f6074b01178361c0e8e0373820e8370a045f074b028c800140d2a037303ae8218c09da09e301178270408f202f5020881a240ec60de1050381d1206f7068b069c40dce0d2a074f039c81db40e820697011381d4409ca0927065f8313c0ea6068d0669408be0e96))
def a11 : List (Nat × Nat) := [(2,0x7082840c2013), (4,0xab04d826812808803841aa0c20540288140098049024411406102c00c005202000c804c022008), (5,0xb804001f20e106a82d40c204c02000a4026011), (41,0x13408003e41aa0cd05a00e0052013), (51,0xe106a826012006102c00a4026011), (57,0xc105c82d406c013), (58,0x8003a41c20a101c80c4026011), (70,0x170080838418207903080a4026011), (90,0x8003841aa0790348130052013), (116,0xe10508100030013), (177,0x2020e104c02400f206102c00a4026011), (201,0x3e41e20e904c02400d006101c00c0040013), (208,0x8003c41d80e105781c009c013), (216,0x101070826012206102c00a4026011), (239,0xf003c81a4052013), (274,0xff07e83ec1c20c1050827012408a), (278,0x3a40d2013), (314,0x7f83f41f60e1060828412408a), (317,0x1c20a103c80e4052013), (335,0xd60308164092013), (359,0x5581f20f705b82641280880308124030013), (413,0x3841920c20580288140092048823811808a), (441,0x8003e41c20c105a82440c2011), (445,0x2800e104881f40c204101c00c0040011), (447,0xa0030017a08002080f8060020), (449,0x11006803241840b0051028012409104602280a00300100044018008), (452,0x26c12808003f41f20f407083601600a804881840800380180064026011), (456,0x5581f20f705b8184092013), (491,0x15607c82e016e0a904c821c0c204902080fc06c013), (496,0x5c41f20c005c02a4132087040018409203c01b00c0040013), (502,0x4001fa0f907483841aa0a904f027010e07c)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x687003681a540446022b03ae81d4403eb08a9057f406c60e7a0049000481d5c037a04d7008681ebc01b20311007f81e6c1a72076100228058c0e7605b90000800ac0ea601f50325814cc08d2001880b1c1cf40012075700de808e40e9607af006c8012409ae010d069c81d840cd6075f0281806c402c50239810681d5c037a077903b481df40ed6077f03b9819d40cf2067103af81d740ec200e50111808be125a0b87013e801860592017e8004c1cf4000a073903b581da40e6e0c1b053181d3c0e7e074d03be81e040efe077b03b981dd40eda0741000481cec045e075f00e28039409de02050024807e40406074b042f801840aba0553011c819e40ce20667051f800dc0eba076103b1829d4001e07b3011181f8c0cae0da7061880cd412460c9d0519809b40ece075303b881d54052e03b58637804ee027601408030c00240e76073d0277801240e96085f011781d7c01ca01c5000281d3c0ee60775039c81db40e8204050030800dc001a000f03a88145c09ca0b0305b0811dc076a0aa48202c00240e76073d0277801240e96085f011781d7c01ca01c5000281d3c0ee60775039c81db40e82023f0437800dc08ee047900068003c080a0751061881d240a2e04e505cb83674161607530567831ac12020b8903b881d540e8a0803007b812dc1bc2048900a382e7c117504ef839e808bc0ebe00e500e2800240e76000503b981dd400720077008680af400c2023f0188813bc0a06037301598155410c6055b06ba81d820ab707af00028019c0f7a086f036b801ce021208c5007d8026c00e6047a82aac08bc0ebe073d000480394038a077303ba800e400c2023f018880af4000a050301b980ac409de07af012f81cec0e9e073903b681d040eba08cb03a9814b40bc60067032b831f40a9b016b049381d420a07075f018881ebc057a010d012f80394038a023904de833dc01fe076103ce819bc0cb2075d03b18088c04b202ed817680aca09df073d0004808bc0ebe00e500e281dcc0eea00390030808fc028a073b000281d3c0e72076d03a080034001e0751028b81394172e0b030567824041712022d01938200c0eaa0d2d025b81d4c0912078f04fd81dc4173e0d4103b0408fe015a007703af80394038a073b000281d3c0e72076d03a081d2c10be086f011c811dc08f203b3020280034001e074903a88139418d60745007b83782047302bd012f81d7c0e760005039c81dac0ed20737060d8298c0e9e073f03a681df40f02077f03bd81d040aba020d02a9819c40cce0679051f81d840ec6075d053a81ecc0fc60223012c8369c0562023f011c8132e18de076681d9c1d2c10de073b042f81dd40eee0477023c81064080a074901b98231400aa07450503811541022076281b9c1cec0e9e073903b681d04045a0223011581d740ea20171849382bda00c300ad004b81cf4045e075f0072807140012073b000281dcc0eea077703a38363c11b60ba903c181d2c051207610047819c410be052f043981e7412ba06310552811e40766040d045481b54159e074903ae8028c02e2030d0111801841ba5022f800481cf4045e0675033581d2c0ec207af006c8012400ce07bd0247810441b1d022f828c800240e76073d000281d3c0ee60775039c81db40e82022f03a581ebc01b20049026581e8c0f3a07bd03dd81d840e8e05cb063c8354c091e08a903a9800f40eba025f00b380c5c06e602548265c1cf4045e074b0024803640f5e000903b981dd408220d8f02478019c007a07610086831e401fe08a9025fc0c5c0eb9048f839d80034001e075105cb806ba0823073d03a5801240ee60775004b8044c007201fd007f408be0012073b039e800140ee6077503bb8217c0112022f00208012401ce075101f581d1c019e0783001b8025c0f26008f01ea81efc045a022703b081d7409da0b4881f5c21bc083a047681eac1cf4000a077303ba81ddc019e0783001b801dc012e006d050281b4c0f46008e81e9c1cec045a022705ed81d7201cf073d004481cec10be074f03b981dd40e72076d03a081394124e0c6b05b081d14140a047703d38039c083a0411001b81d1c0e92007704e3402260e76000d0007802240ea2038f840583672045f0009039d8217c000a022f00058073410de041d03d7811da045f0009039d8217c0a32073d000281d3c0ee60775039c81db40eee074103b08172c0a5e08730629822a40eba022f03a38033c0f06003d003b8025c1b1e008f050282f1406e7022d0113834dc0ea1022f83b08172c0a5e0c530423821cc1ac60519000281db40eee0741020e811ec08ee070703738344c172603eb049d407360e7a077303ba8002c10de041d023d811dc01f600d903de80c2c021200238086800f20017073d03b981dd40eee01cc8004c1cf40ee6077503bb8011c0f6200010004807140ebe00230033819d40016010f00e6c1d1c019e078303df800f4012e008e8087c19d406e50067839e81dcc0eea074b006c8168c0079000b839e80024038a075f00da81d64039a006703a58002c018200cf03a4834bc0e8d000b803381cf4001201c503af807ec000207b1002381dcc0eea003d012f80114012e05b900158002c06490067801181cf4001201c303a8807140ebe01fd000081ec4008e000503b981dd401b207bd001e80114012e010d02dc8363c1a72075306a4821bc083a0a388011c1cf4001201c303a8807140ebe01b503ac807f4039a00010023800140ee6077503b08172c0a5e066b035d8008c00ce00d9001e80114012e05b901cb8363a00cf076102e581cf40ee6077503a5821cc12c20d53007381d4c007a004502dc4008e0ebe0761033581aec0e7a000103d88011c000a077303ba813940ace0c73029e81d540ec6002303a58258418a600e703d2822a4007a075d0017c097c1bd90023834381d7c0e7a000103d88011c0ee60775006c81a2c007a0509003b804340c3e00ff011682f120013073d000081ec4008e000503a781dcc0eea073903b681d0400760045003b8025c015a01a3003381a1c0011) (ReplayFast.packedGroup 2 0x79500d8809b406e602b3015880a1c00e2000d000781d4409ca0e1f0480811a40a66054f03a982d740f1e0bab03f8401c6000a0163039e81ebc01b20049000481d5c037a04d7003b81e5404da037303d18025c1b1e074f03b981ce40eda074105e2801c41232085b04148026c1862074903a98101c0e62078f01ef814d412c607f701a7409b60002))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x80b039882e240a9e0b5c8038c1d7c0622073d0024800240eae01bd026b80af4021a0077012f803640f5e0163000281d3c0e72076d03a0825a41a7208a1007f81d840f3a) (ReplayFast.packedGroup 0 0x9b600120757000281d3c0e72000d000781d4418fa04e506ce81d4c1202))))
def a12 : List (Nat × Nat) := [(4,0x1c20d504c0184052013), (5,0x2d013007d0148080026008), (17,0xa0826007002000c8058028008), (23,0x8c83c00fe071036018409e030), (48,0xbc83500e805c02c01540a4014), (51,0xc004c01f40c20300148080026008), (56,0x7c03841800980308104052013), (57,0xa004a02000c105e02d41600a805002000ee06802080f00700300148080026008), (68,0x7c838418202900c804c020009), (115,0x8003e41c20c9060828013005802000a4026010), (135,0x3e41c20c105a82440c2011), (157,0x14c06601b00d605c028013c09a00c), (177,0x2020e104c0184052013), (184,0x8003c41d00c9061028814009204882280e0010), (216,0xe106002601200790308104052013), (230,0x10007c83041600a004c01f40c20300148080026008), (250,0x4001fa0f10740324122070), (279,0x7c035010007d03c81a00c205802a814807403800f005000c004), (284,0x8083841a80c103080a4032013), (287,0x2320f807082d40c20400148064026010), (310,0x2000e10608260122079030810405202000c804c020009), (374,0x2f00f804001fc0f206f034016007e038), (441,0x40014007903480a4026010), (455,0x3841920c1048822010a010), (473,0x9b04a02000b505001e4080038014804c020008), (474,0x7030a603300fa07903a81b00cc05c028013c09a00c), (489,0xf9070828011006902480a4026010), (490,0xf90708304130068030816008003501800a4026008), (501,0x4001f20c105a82c0140040), (520,0x135070830013006101e00e0060013), (583,0xf9070835416a02900c804c020009), (607,0xf00408184082013), (613,0xdde07d03c81d40d4066), (678,0x1840a2049024411408903881840a2013)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x73d00de800240e86000503a781de40ee6073903b681d04008e02050024807e40e76074b00bf824640592018b01588003c045a041906624003600120743039e80014050a027d03a381d8410ea000d0023801240e76074b042f819c4083204768006c09f40ec2028503a381cf4037a000903a181d3c0ee60775039c81db40e820039008680034041a066f0338819640eba074b04b481d8c0f6e00ed0078803fc0e92074503cd82144195e091904c88238c0ea1000d80c48083c04be0743014281d1c1052027d03b080a0404ee028703bc81dcc0332075300e780604022e011b03a88003408d207a50426822a40eba030d00b38082c0d76075303ae8059c061a076d039c81d0c0e82074f04c880514015a025f000281cdc0e7e074d03c081dd40eee001b03b7816040f72014101dd80edc1196025703ec80eb4043602af00a582a840e92009f0367804f2003708df039d400360eda073903a081d3c0ea209910002815440a9e04af01168162c0eba030d0465836ac0f5a0e0d039d400260e7a000503b981dd40e72076d000481d5c037a0163000d81d2c01ce075f00728003400720045004b802b4001e023f0437805f4050e027d00cc81d840ea6073102dc814ac0a6a085f06e1811e40806068905bf801c202fb073d007381d7c01ca000903ab806f40ee607750006800e4057a018900b181de40032017d00fb80764039e02b104ac81d4c045a022303a8804cc09ba05888007c1dcc0eee074701428236a001b073d007381d7c01ca001b03a58058c0012075700de800140e9e077303ba81ce40eda07410023808140e760373042f80734001e0c31020e800dc001a075102728367412020c6b05b082b3c10160745023c811dc1712040305ae81d240a2a054f007b801540eb2046901e7410760ebe00e5015e808fc11ba07468007c1cf4037a074f03b981dd40e72076d03a08249c001e0751013680f56026a003680e6c006c0e96073d002381cec10be0005007381d7c02c603730102803940012075700de81d3c0ee60775039c81db40e82075306cd81384101e0c3103f88003c0fea003706eb80af4170e07608073c006c0e960163039e800240eae01bd000281de40ee6077500e68011c03f2073b00738022410be075101f581d1c019e0037004b806240f26018101ea8045c045a022700e9c04cc0ea501cd839e800240eae01bd03b481df40ed6077f00e68047c003201d904968073c0ec2075302e680462039b073d000481d5c037a077303ba807340ea601d3039d80e260b72000103fd4074e0012075700e681d4c039e0019000d81d2c02c6073d00de800140ef2077303ba8217c07d60747006780a2c00720761003b8025c015a018904b081e4c0302042f008b81d440a3e03890073407360036074b00b181cf40012075700de80014039a085f01f581d1c023201d3029980064080b028b03b0407360036074b039e800240eae01bd03b981dd40e7607b10000800ec015a018900d1810140a0601cd020e8046400160555829981d820a07073d03b9800240eae01bd03ba81cec0002003b00228097c0f62001b03a58058c01ca04ef043081cd4118e022d00c9413be0e7607b103ae80c340446016f0203c252404a90405800d81d2c02c6073d000481d5c037a000503bc81da40efa076b03bf81dcc0a3e055702a781d44023203eb00cc80e4c07bf092d00c0407360036074b00b181cf40012075700de800140c2a061b0116837e407aa074903a38030410de03eb003dc23e410a6007186f081d1200370163039e800240eae01bd000281de40ed2077d03b581dfc0ee607af006c8012409ae0045004b802b4031201a306c7801c41b22007b000d81cec0b72000103a980664125a006700c081074039a06f70420820fc10a601af03a28186c069f0df900cb406be0aae054f0263406660ec2053303024006e00f6073d0024800240eae01bd026b8062401b2009706c7801c41b2201a300568058c000a074f03bc81dd40e72076d03a080d3c035e022d000d81d440a3e04e50493818540c3e0d4d0258810740a12074900cb81d640e8a02ad063581a3c0331001b800481cf40eae01bd00b18012409ae0189006c8025c1b1e007101a7806bc045a07af00028006c044e075d0431813b41692076100e68019a069f0d9103ab81de40ee601f7018b80c2c0636018103ae81d840ea20117043a822a40c6201b1829981d4a035f0071039e803640092000903ab806f409ae009706c7804d4021a0077012f8058c000a074f039c81db40e8201af0006806c402d6034f048c8216c0d0e06db0618809b40ea5034f83d782f1400da00ff03cc81c0404a901b183d7800140e9e073903b681d040eba086300d882464178a00ff00848107410de00fb04b3406c60eba07af0002806c404da0753063e82804186d026d80b282412036304ed034882b3c184d01af803881cf40092000903ab806f409ae010d006c81ebc02c6000503a781ce40eda074103a881394124e01af03ae8218c0b0a0af705a480dec0ec101af80b1801c40ea2051f003d81cf401b20049000481d5c037a04d7004b8363c03120d91029381db40e72074f03a08249c021a0077012f80014035e0c7d038081e3c0ea501af83b681ce40e9e074103a88249c09ca00d903d7825a401fe079d03ca82f1400de000100d7831ac1016074504b1801ca00f70071039e801240012075700de8135c021a0077012f803640f5e0163000281d3c0e72076d03a081b940622070704b4803fc0362079d03ca81a6c06e60bc5003780034001e075100d78139410160c6b04b181d140eba0073803d8096200e3073d0024800240eae01bd026b80af40312004500b181d7c00e205b903a9801cc03a60533000c809f40ec1007383af8192c062200d903ab806f408d202b104ac817fc04460751009981374049d0071839e803640092000903ab806f409ae009706c7801c410de06d703af80c44057a010d003b81ebc02c60005042f81a2c06e602b3013682f1400e5026d803881a2c0ebe073d00248058c04d9) (ReplayFast.packedGroup 2 0x75300be80c3c049e01cd826e81d4202fb022d03b081d0c0e9e073903b681d0402fa099103a8808840eba066f0099405f60ec208b1043a81d0c1052074f03a080eec076e03ad020c81d240e9609690660803ac0ec60745032c82b640736098f00b1c17741609014b83a9800140e9e073903b681d04123204e10407830c4027b068d02634039e001a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x66b000783644033100e7800681cf4037a000903a181de40ed2077d03b581dfc0ee607750073800e404be0045004b80434031202bd0007805fc03ee01d904968073c0562) (ReplayFast.packedGroup 0 0x10dc1da40efa076b03bf81dcc0eea01f904968073c0072076103a98025c0312))))
def a13 : List (Nat × Nat) := [(4,0xe104c0184052013), (6,0xe106a02600f20750308154070013), (7,0x2680b403c8154070013), (13,0x7083241600a00460220026010), (56,0x4d816c0ae01f00e0052013), (57,0x2e00f004001c40d806801f80c005e027), (61,0x13608003041780b805b02c414004001c00dc052013), (115,0xf807083501300790308154070013), (158,0x3b01c20dc068033412208c030813008a011), (165,0x1d80e106e02c0152091030813008a013), (177,0x7f83f41f60f5073030816a0a2), (190,0x14007c03841b80cd05a82c010007c03c81d00d205801c00a0040013), (204,0x4001e80e106682d40f8013), (215,0x7603841b20cd06202300c204c), (216,0xfd0708374098013), (230,0xe10688334090013), (233,0x4001d00e105801c0098013), (269,0x7c83841a809803c81840ba05802a80e0032013), (310,0xa403200d006102a8134092008), (423,0x55826c0f907b81840b004101c00bc052013), (452,0x4c02400c205802680a404001900b0050026011), (490,0xa482600b003800c8058028008), (495,0x15406a01f40c205802a814808803a00f005000c004), (514,0xfc03a815406a013), (515,0xb804401e009004001c40d00500180080022008), (631,0x2e011007802400f20610148080026008), (682,0xe106e83340f8013)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaad01f481d14196e07ad01228246404b2073b012f8011c112d000d800481d0c0e7a000503bc81dcc037a000d008181d2c10b2043100c48034c018a074703a4821bc155a013f04c2811dc0e8a04610106819c40cf2076303b081d7403a2027d03d681f8c048a033501168096404de0273016680b9402fe02b904a58039c05ce004700b78082a066b074303a3820a40e9e073903b681d04076e099701de81fc405eb03e903f980f920313000d000481d0c0206074b0218821640e7a01bd000281d3c0ef2077303ba81ce40eda074103af804fc0cea03eb04b08210c18520c6303a381d840ea200b900e880a2c0e920c2d022681d140ec602f5009a80edc077a0919000880fcc0e7606170023814640273003b00c4805fa026b076101168161c0eba0db903d681f8c02d602e5012a4040e001a073d00de800240e86000503b981dd401be00e10064802f40092075f03a381d24098e0103009c800ec04be013500c48068c1b220df9030d818740a3e022d02c381d440eba016b013680b6e0cae017c809cc040c000a000903a181cf4001a00df03af8131c017a0749006481d1c01c201bd03a781ce40eda0741009c808b40b1e058703a881d7400060011018b81cec10b60c31005281d4c0fe208cb0405809bc04e2033506c8837e40aae061a809cc1cf40012000d00708037c0ebe00c903a3802f40e92020103a28040c0e86082900028131c009201bd0212804e405b605490174821640d0203b682a4c1d1c0ebe074f03a0837040ec102e981858356205b7075f03a781d0408ba00f103b1817c40c3a0617008f80b840b8a05d302a482d3c0eb9013983af80634034e0d9106fc8187202070005000481d0c0e7a000d006f81d7c098e00bd03a4803240e8e00490070806f40ee607750106815640cea066b032e819cc0ec2076303ae807440f7a07e3009c800ec040207450078809140206026900c68069c04b20d9106fc808b40c31020183a1820a410a209df06578163c00220750809cc1d840eba07e303de81d7c04be010d00c48068c05b6010306c8837e405ae06190174808b404b1000d839e806f400120743000281dcc0eea000d03af80804027e00490263804e400720675033581456021a0d3903b0404fe140a074a809cc0804027e000d03af81cf4037a000903a1800140ef2077303ba801240072010d00c48131c027208590217811ec01f605150084807dc062e030b017f805fc0eba076103b18047c0b0e08a902de8190c1a09051583af81de40ee607bd028a404e6000a075f026381de40ee60d39009c814560f76074706c8805340306075300c08045c0ea20503828f8149a027300050263803fc02720317042e81d72098f074f039c81db40e8204c68100c04fc001a075f039e806f400120743000281d3c0ee60775039c81db40e8207a3041e80804007200970086806240436074b009c8131e0f6a07b7039d81d74083b09190202c161c17b5013983a581de40ee60d39007f81d8403ee0317009c806040eba0753008b8161c169204e303a84086e0f46086f043981d1c080a0a288100c2124107a07a3039e806f400120743000281d3c0e72076d03a08011c040a004900fc81cec0e9609190437821cc1862096303a381d841456028b0184404fe001a075f000481d0c0e7a000503a781ce40eda0741009f8011c0092073b03a58217c123206750502810bc18c60b6104218212409b603bf019c820040d06017981e38209c0659013f800681d7c0e7a01bd000481d0c0ee6077503bb800e404be00970086805140436074703c980c9411b605d700bb805e4051607610297819ac050207a304398023c0e960799007f808040272013f03a940a060ec20d53031881d4c0f4a08a9009f8059c0eb9021b83af814640e86074f03a08108c0baa021b03b0814bc0cd6087506234086e0ebe05d5028c81d0c0436087701168161c0e3e065703ae81ee40f6e00e6810dc19d40ce6074b069c81edc0eb9018380e78074402fb075300a6c1d840cd601988006c1cf4037a000903a181dcc0eea000d03948053403ee01d900fc8073c03a20177001c81d4c0ec2025f00228025c021a02bd04588003c05620c790116805f40aba05590187803ca029b000d039e806f40012074303b981dd404360039012f8083c008a0097008680af4001e0281037d80c4412d2014d03d08217410a2085b007f81d740e8a073b03ce81e6c02de015b803e8095a029b0009039e806f4001a021b03b981dd40072025f010780af4012e000f014080c4403120145008681ca40e86000503a781de40e72076d03a0805340e760919061881d4c02b6018301588045c045a075101cdc145c1a69015b839d8001418620753018881bec0e9e073903b681d0402f2027d059c81d841a2e015b063881d52029b0009039e806f4001a021b03b981dd40072025f010780af4012e000f014080c440df6018900a280434008a074303a781ce40eda0741034981ed413de0d3903d181e740f36076104718177c0ea2099100a6805e40736016900b781d4c0eba040383378354a07370751028b81d8405d60d53023e813740cde04af03ae808b404a902eb859c81d4a029b076d039c81d0c0e82074f03a8826440a2e0761029781a4c0e52077903b98060c0562070d0116805f4095e0753026a8139c0282075501058053400590281839481d0c000a074b00738216410de0419023b808340ce20679033381d840eba0763013e81f8c0f72016f015a8082c05d60256810dc00340e52073d00de800240e86000503a781de40ee60775039c81db40e8200470102801240e76074b042f8246418620753007381d1c001e0285004b80b040316003701588060c045a0127008d81d440a2e0c4a8073c1d3c0eda073903a181d040e76091903a58217c000a06eb0414821bc0832096f023b82e4c130a055d03338219407d206f10480831ac104e045e8006c1cf4037a000903a1800140ef2077303ba8003401ce021b00bf80624031600390007801240e960277843782812043700e7039e806f40435) (ReplayFast.packedGroup 3 0x29383b581da40e6e0c1b053181d3c0e7e074d03be81e040efe077b03b981dd40e82044d022481d8c0e8a02f7013981e8c10e6087103b0829d404fe0da7051481d9c012e02c1016e800e4057601f9014b80a4c05730c8f062e409ce0e960859009f811dc0ce2067903b081d7404fe07e303d680966048a0c2a8073c1cf4038a000903a181d2c10b2000d03ab800141052086f020c804fc130a04770230808340ce2067903b181d840eba07e300e882ab401ce074505c981eb4048a00d3013f830aa03a3077503bb81d24018a029b007c806260566010381618028201cf075d03a581d0c083208590437811dc08c20763039e81d3c0ee60775039c81db40e82))
def a14 : List (Nat × Nat) := [(6,0xe104c01840aa013), (115,0x7082d41300790340184080013), (129,0xbc82d80ec03e01c00dc064016), (154,0x3f01f20e905482000c205502480d405e013), (156,0x6a02600e805c02c01540a402000c8058028008), (159,0x3e41c20bc0548280080013), (166,0x3e41e80e106682d40f8013), (173,0x2e01100780240100071036014007e030017808002200c), (188,0x33817e0a7047822810c00e), (190,0x3e41e80e105a81f0098013), (193,0x7c83d01c20b503081740aa013), (196,0x7c02d810007903b01a00b003e01c00dc064016), (232,0x1f00bf05b02000fe0790340160032013), (256,0xf905c02dc16a0af0140064026009), (269,0x2680c105e8154070013), (300,0xf807802000fe07903a01c40d806802c00e006002f), (313,0x3841780b8054828010007f03c81a00b004001c00d405e013), (315,0x3e41c20c105a82a4140040), (320,0xa604001e80dc06a82f00f806102e011002600c), (329,0x3841820bf05c02dc1680a9050026011407903401840b004001c00d4032013), (348,0xe0617c07e02000fa07903901980b8035), (365,0xb803e41e80f007082d40d00610280130060013), (372,0xa003000fa06102080f8060020), (373,0xa605001980c004001700a004402080e0040013), (378,0x17e0bc05c02dc16a0a7052022410a034), (410,0xe805f82f01700b705800d0050013), (461,0xe807083541920c205102801240910450220090010), (513,0x7e83d01e20e106a833417807c), (514,0xf907883841520a004882200e0010), (526,0x7c83c41c20c2054828814009204882280e0010), (611,0x3e41c20a90500104062013), (641,0x8003e41e80e106482d4152078), (650,0x11907e03000c204101c00c0040013)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x30f004b80c4401be000503a781ce40eda0741007e8238c123200b9016dc1d740262016b03a9830c409c2080f0001c000c1b9900b983a781db40e72000903a181d040e7a0029000881d7c01be004901888070c039600970086803f411c6091900228097c061e00050276802e4108a09630001805b41b9900b9839e800a40022075f006f800240e86004901888070c039600970086803f411c604ed03a781db40e720741048c802b4000a077503bb832f4017203ad036881a5c0e9200a3063580a0601d60744807ec1e6c064a0419007f402e60e7a002900248070c0022075f00e5804340012074300228097c061e00df000681d5c077603ad005c803f408820d3903b08041e0cde0d74807ec00240e8603ad03a481cf4038600290024800440ebe01cb00568025c01be077303ba81ddc0d9a0419005181d1c01fa008e805cc1cf40052004900e1800440ebe01cb0086800240e860045012f80c3c062200df000281e540f2e00ff047181a2c08e20037827682bd20023073d00148012400120743000281d3c0ee6073903b681ddc0e8204c700088097c012e010d001b81d1c019207bb004780c940f32078504718246410b600a701db810bc082a0d39007f8041c0e920761018b80bfc01d6075d03b181d14115209c48053c08b40b0e075d018b805ac04a90037801b800440346025f000681d5c0a320005000481d0c005204c7039e8070c009205d50211800ec014e0837038f808b40b0e0593016d4029e014e073d00148070c001a0757028c800440346003702ea800240e860423001d80434008a025f00028131c0092074f039c81db40e82031103838094c061e0cf70305803fc0ec20d4f03d182d12014f000903a18108c001a075702ea800dc0022010d012f81464000a0029026381cf400920621030d8161c0e0e0131067b805f2007700df005e80e8a006f001100868097c000a000903a1800a4098e073d0024819d40cd6065d033981d840ec6075d0174834e402d600a70078810f40192065703a481d140e8e022d04ee40046001a0757028c81cf4038600290024800240e86000503a781dcc0eea073903b681d04007204f3001d80324017a0011000181d1c0e92073b042d80294092607f102ae82d841b6d0029800481d0c0e7a000503a781ce40eda074103a5821640052075f009f819d4085e0c2904218212410de0873063181d440ec201c3001b808b40b0e075d018381f8c02d600f901df8049c01720047039d82d84181204db01e383084104e032d03aa8007e003e0744805cc21bc0e8e0849042c81cf40ee60775039c800e4007600b9000181d240e760449022580e7c16c2033903a28136c065a0147800f81d52024f075d03a381d2c04be0097012a81e4c0f5a00b903a2830b40e9100f983ae81cf40386074f03b981dd40e72076d03a0824640022073b002381ee413e600e7812f800ea006f074b0002800240e86002903af804fc10de074703b681ce40e82074f0217830a40ea2067506318210c001a0757028c821640e7a077303bb8291c0c2e03b701de80fcc12320749039d802e4008e048302e1400a60012074303a582164000a074f039c81db40e820029001b820a410de04190073811dc076e067904c880b9c0eb900378002800340eae000903a181d2c10b20029015d81cf4038a074f03b981dd40e72076d03bb81d040e8e00d3001b809fc11b60265004b80b0405ba00390023807e40406073b048c830c4198a07530217810340fd202b503a483174053602a30439819c40ec60759023c8281c088e0457029e831d40e8a04ed026d812d40eb90037839e81d1c01a60005000681d5c0012074303a582164005202bb00e281d3c0ee60775039c81db40eee074103b0814bc10e60671009f811dc08f2040d03a480ca40ec601d1014d803e4014200ad00598051c006e003901928236c008e01f902f081cec050209190093838640ea1032983b0819c410e6000d03ab814bc0e7a074700698071400120743042c800140e9e077303ba81ce40eda077703a08115c0652075d01f28211c109a08ad01d08260c051208db01728025c0442003903a88011c1322001a81d0c1d0c0e9e073903b681d04160a063f046c8190c0f8609c905c480e840ca607fd02b440f960ec2052f03a381d3c0e72076d03a0818c4156a028902ed82c140c7e08d9032180b940f8609c9011082e240ea2049f01d0815a206530761029781d1c0e9e07410454818c4156a028902ed82c140c8602e505748268c05cf022103a840aee0e96030d017b80c0c0626075d03b181d84115205bd0149c21cc192e0283832182ad20053074b000681d5c0012074303a781d04045a00e70149810340e9202bb001480c3405ee0303018981d740ec607610454815bc04c7057d011ec2c141569002983a5808b401ce000903a180a4c081a0749015d810bc0e7a01c5042c80014052e07610468808b401ce0747039e8071401a6074b000481d0c0526042f0172809e40506000d03ab80a5c0ec205e1020681d24057603b1000281ce40ed60769039b8306c14c60a6503a781cfc0e9a077d03c081dfc0ee6077503b681d0408c601d103b18281c088e045703a2829dc129a0a670534829bc14da09ed03b282c241aa60ad9031b82054139207530454822b4160a0a6b05c481d740f86057503b381eb4180e07510465808f40f0e025f013180994147a0037001c80c94005208e301948318205cb074703b981ddc15ce08da814bc1d1c01a6027f03df80a5c141d029381168039c0e7a01c5000481d0c0e960859000280b9405260749015d804fc08ee020d0333807440ec502bb839e81d1c01a601c5039c81dac0ed20737060d8298c0e9e073f03a681df40f02077f03bd81dcc0eea074103d1821cc10e20761053a80c0c04fe0da7051481d9c012e02c1016e800e4057601f9014a80ae6054202b88172c1d1c01a6022d00e281d2c000a0985063181e8c10e6020d030781d84141e027f014bc0b0414510293839e8039c0e8e00d300e281d2c00120743000281ce40525) (ReplayFast.packedGroup 2 0x25f01878083c0622000d03ab81d3c0e82050b02868152c0a7e04f102dd8082c110a089d00ea82ad40ec1012d83f5804bc025a08cd03e881f2c0eb20a7102898270c09e20339830081432065b074f039c81db40e8207b503db81ea40e76075d03a280ca6123202e78276831aa0173073d0014801240386001103af8072c021a000903a18011404be))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x12f02da816cc0fca0249063340eb60c0e02a503a440e8e0ebe073903b682b141776076301cfc2ac40ec1012f839e800a4009201c3000881d7c0396010d000481d0c008a) (ReplayFast.packedGroup 0 0x97c1ffc100603a303ac80eb40a26))))
def a15 : List (Nat × Nat) := [(1,0x11006802c014008c0440140092030010006402200c), (8,0x1f20e104c0184092013), (15,0xae047813c02600f), (20,0xe104c0184080013), (27,0x2000f107403841600a004882200e0010), (29,0xab04001f20f406c02e00c205802080e4032013), (83,0x2e00f907482a40d80610248104060013), (92,0x7403841720980308124060013), (115,0xb882600b002000c8058028008), (124,0x1e00a904c022410006c0340184092013), (126,0x5002680b90548200082038018008002600d), (131,0x1fa0f1070835416a07c), (147,0x23210007c83c01680b005002000d80680280100032013), (150,0x1c0c2900e607203841aa0c806302580f207703a81a00b00500278124026008), (151,0x1780b805801f00f107603a41cc0e407083541a00bc0580278138098047821c10007903b81a00c2050027813409203801800bc040013), (163,0xce04780bc02600f), (286,0x4001fe0fd07603981c80d506102f014407c), (305,0x10007f83f41e20ec07483981aa0c205e02a414407c), (320,0xae02080fc06e013), (321,0x10007f83f41de0ec06a82fc17807c), (329,0x4001fe0fd07883bc1d80d506082800f8040), (331,0xf805a02000fa0790340160032013), (348,0x1c0c2f80fc04001f40f2077039017006e035), (349,0xe806a82c014008103c8184080013), (365,0x17008803c01c20b005002441100790308124082030010006402600c), (370,0xf805a02000f20740340160070013), (371,0x3c41c20c205782881400920488228110010), (404,0x3c41c20c205782a41440a00490244114010), (406,0x1c20a90500104062013), (412,0x7983601ae0d206302580ee056), (463,0x1fe0f106a82f013c09c04902280f8013), (464,0x3fc1fa0fb07403901c20d505f82f01600a40500278050013), (470,0xf706b81e40ee013)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x75d0188808b4000a032d04658054417120753026e807140aea0583000481a8c0d6606b9029081db40e8208eb03b581da40e6e0c1b053181cfc0e9a077d03c081dfc0ef6075703268192c058e064f029981d1c10520cf303a28070c094a020f02648290414ea0da703b3808cc10b6073b00b7836c404aa0c0b03aa81f540fc20241011ac12f414e5023383a3821d40e9e073903b681ddc0e82084f005281e2411460bf90442808a60b8e03e28107c1d7c062201c503ae800240d66083f04078130c014a073b03a4805bc1b6205f9060581d540ec606c300fdc150409a501c3826e812dc1bae0809041f80efa02a30753026e81d3c0eda073903a08002411d6076b04158377409020c7f0070c375c0c990011800280cb4001206b303a781ce40eda0741000881d5c019207f100708037c0622012f021081d1c001e014f80898094a025f075703a781db40e7207410004823ac0d72052106d181d4c039e082b00de81a8c0ef2077304db82674194203b7035081d140eba085b03f28059c0e76092f03b781d5409aa04af035a8275c122900e183a781db40e7207410004823ac0d72052103f88368c0ea6082b000280cb40d46075f021c833a4136e0ca103a281a840eba031703f28059c04ae024503b18197412a2061702f880eaa01930009035181ae40a42074f03b681ce40e8208eb007081d7c087209b70404835bc097e00c88070c1d5c037a0009035181ae40a42074f03b681ce40e8208eb006f80c440192015f040480694136e04210007403260fde04b102598137409c604d502728139c1be2075303ae81d540e76088f00a2827f40e890011800280cb4001206a3035981ae40a42074f03b681ce40e8208eb03b981ddc0d7a0011001481d7c062200b9021080db40826074703dd8094c022a010b00898069c11b6008f0363809fc0f0a07610297813fc08fa048703a982e2413fa008503a2802f4038a015f0258402f60e7604e3026a8139c1972014503aa402e60a42074f03b681ce40e8208eb0512826dc133a001503a282e2410120c35025881d4c09c604d5027381d740eaa003983f2835a200530009035181ae40a42074f03b681ce40e8208eb000281b2c08720a2504db800541712080904028316409660377027e81852002b082b05a04004601be00e10064802f40ebe09b703a38250c0e92000d81f78365a0013074f03b981dd40e72076d03a081cf400120743000681d5c00520049000881d440a2e0991000a8053c0172015100978068c007201cb0064802f40ebe074703a48163c1852082904b6806561b2e015381f782e4a02a3073d002481dcc0eea025f0138800e4039600c9005e81d7c0e8e074902c7837e41b2d00b980a780054005200b903ae80c5c0eda0739000481d0c0e82074f000881d441322000d03ab8145c000a032d039e801240ee60775026e8135409ca04e702ae81d4c0eaa073b03f2805140e8a085104ce8124c11060da480a7c0054005200b903ae80c5c0eda0739000481d0c0e82074f000881d441322073d0024800340eae01fb00da807140eb2075f02c7826740e8a003d026e8135409ca075303aa81cec028b07e50464803f604ba0d68801ec1d440a2e074f039c81db40e820892800ac00a40172075d018b81db40e72000903a181d040e9e001103a882644001a0757028b80014065a073d002481da40ed6077303ba81ddc01c200fd00f9807ec036a01c503ac81d7c0b1e042f020a8108c0e92074703dd8355c0822026900868042c0292046701928023c007a079903e68095c04aa07cf0119808d4002a089300a1c137409aa04e503a9805040eaa011d80a7800b201fb073d0014803840172075d018b81db40e72000903a181d040e9e001103a882644001a0757028b80014065a004903b481cfc0e9a077303ba81ddc0072025f010780114012e010d00a28068c01fa012f026e8135409ca04e702ae81d4c0eaa073b00168232c0fca0dab012b81f3c0476015300a780544041601430699807540f92048903b08047409660237054f8126c046607c70672831e40e8e0279046d404be005200b903ae80c5c0eda0739000481d0c0e82074f000881d441322000d03ab8145c000a032d039e81dac025e07f10243812bc045a058f046581d7c0ea60ddd06d08375c0696029703b0404be005200b903ae80c5c0eda0739000481d0c0e82074f000881d441322000d03ab8145c000a032d0097808b411960753023e812dc02bf049d00ca404be0eda0739000481d0c0e82074f000881d441322000d03ab8145c09620d0f00ca402e60eda0739000481d0c0e82074f000881d441322000d03ab8145c0e7a002900248138c0b1604af02588121c17120809024c8343c094209b703aa81d6401c201b500ee834ca00230005000481d0c0052032d039e801240386001103af8037c03960311012f80114012e010d0187802e4025e015f033c808a40e7608e303cd80c94057b086f051c408a602be012f005c81cf40052004900e1800440ebe01cb0086800240e860045012f80c3c000a074f039c81db40e820919027681a2c18f6090104228202c18420b8880afc04bc0e7a01c30014801240022075f00e580434062200df0002800240e86032d000681d5c1a72015e8097c1cf4038600290024800440ebe01cb00868097c062200df0002800240e86032d03a781ce40eda074103ae804c402d6075304b981e740f3e00ff04718246418f900b9839e800a4009201c3000881d7c0396010d000481d0c008a025f01878025c062200df000280cb401fa00b9047180ec405b6073d0014800440ebe00df0002800240e86032d002480c44038601cb004b8043401fa08e3000681d5c025e037b03458057e0ec202530337822a40451012f839e800a40022075f006f8001400120743019680124062201c300e58025c021a00fd0471813b40172057d02b780af4045a02b301d88011404be030f0107800340eae074f039c81db40e82092306188258c148a0c6b05b082b3c1202075503a98202c0e8a015f05c480c8c025d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x75d03bd81df40f02077f0642803640f5e074f039c81db40e820c0b06e2800040e760c6b04808083e0e8a0327059740046001206b3035c81d3c0eda073903a0823ac000a032d0008808b40b1e058b03af81d74038a00df01888232c0ea6015105c48083c186a015f024c8069c0eaa00ff00b0808ce0f3a02548107c1ce40e9e001102c781d7c0b16) (ReplayFast.packedGroup 1 0x23b818881dec0efa078103bf80044190a07af000481acc0e9e076d039c81d0411d6000503ae8088c11960753026e808dc02de0161069381cea046f))))
def a16 : List (Nat × Nat) := [(4,0x7082600c2013), (6,0xf907403601aa0b705a82cc14e078), (8,0x17007083241520610208080032013), (10,0x3541920a904c8230110085), (20,0xf907403841aa0c90548184032013), (28,0xb803c0100071028013c09a02f), (30,0x7403841ae0d50680220090013), (92,0xb803a01c20d506482e01520990400120050013), (94,0x8803841a20c9048020009a0410178080032013), (100,0x3a01c20d406482a410e0610208080032013), (112,0x7083501a00cd06202300f20710308130082013), (126,0x8883c0100071036014009e02f), (142,0x220090037814009e04b018008002200c), (151,0xe807083501920b805482141000610180080032013), (161,0x298110070834419206f03601700a0030010004c02200c), (162,0x1e009004001c40a004f02680bc040011), (167,0x9a830010007902080d4060020), (168,0x1c20c905482140f20710308130082013), (169,0xf706a82f01700b705a829c148034), (175,0x5581920c704381840b0013), (202,0x7c83a01b00d505e02e016e0b505382900f0034), (225,0x1fa0e106c03341920c405c02a41480880438130090028), (253,0x7f83b81c20d0067832818c04e), (263,0x2b812208f04381c40de013), (276,0x7e83cc1780b805a82c8148034), (281,0xb803c0100071034014007a030), (282,0x703073039019e0cd06581a80cc064), (283,0x5c01e00d006002a014008804382000d00500208080032013), (285,0x5c01e00e1064821c0f20610208080032013), (350,0xa004001820b805a82c014008001e00e0032011)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5036b802b40ec207b103b981dd40eee075d03f18195c1b52006900328018c0ebe013f033a80fac0c2e07a30631818540e8e06e301fa80a3c0116074900598027a015b067104af401de008206d70002800240022003503d8808b40b16058f03ae81d7c02de008d032b8105408ed0041800881d3c0eda073903a08002411d6000503a182164085a0dcf001a8010c045a058b02c78160c11f6075d01f481d7c02de06570186801040ec20581012a81be40ce2075300a881e94131e053305c4818c4100e08050381822cc186a096f02f34010e0e86074f039c81db40e8209b701db8201412e9004180028002400220743042c810b4006a022d02c5823ec0cae03e903b0819c408ed0035829081d3c0e72076d03a082fd40e75001183a781db40e7207410004823ac000a00110023801240e76074b02728240418f6085f04228202c1712003503a1810b418410035800481484000a0011002381cec09ca06b903a781db40e7207410475801240e960c7b040582e241602022d040781d4c18d60745010281e9c006a067902ce400d60012052103a781db40e720741047581ae400220047039d81394040a004903a5831ec10160b890002831ac0e8a07a702a281d7c101e09010401812dc1602088b06f8808b40646080d056782d8410be004104b2811dc052e037b002140046001205210002800440e96007703ae80fcc0086041104298217c0e8a073b0000810c40ebe0449033a808b418c6061504d981ac4006a00ad00608033c0e92074706fc806ac1b2100ad83b981dd4007e00ad00d1837e41bc10035800481b2403fa01ed00da800d40eb205f702f7837840ec602f10632411260022007701f981d2c00860411042f810c40ebe075d039d805bc0002085303a2820f4108207b3000481a8c000a065703b0819c418c6044104c4810f40eaa01fd00da806f409aa08cb03ac81d5c0ea6052d0639411060ec2073903b680304019e074903a38112c088608d30686410f60e76000103b981dd40b4a003e8218c1cec0002077303ba8071401ca004502774010e0eba07b30004810cc0836004303af81d1c038a030d011180b9411960297036380a140ea6076103ab810be0ce20d548208c004400ee075d01f981ecc0e96074f03b681ce40e8200090475800140822022d021781d7c1906067503b0811dc0cae084900b78006a085f075d03d981d2c0012000500e280c340d9608cb03a981064011a0423861881cea0833074b04b2811dc052e0415843981d8208230011003b81d7407e607b303a5800240d72052103a781db40e720741047580014081a01c5007280c34044608cb03a98368c09ba0b7905c4812c40eae023900af82594034a000e8206c01dc0eba074b0004814840e9e076d039c81d0411d6000503b981dd40eee075f0641819d407d60761023b818540e8e07e3018381e8c109206c7006781e0c003608db05f180004012e01f3001f40fce0022007703ae81d2c001206b9029081d3c0eda073903a0823ac000a0743042c810b407d2013f023b826140ebe020d03388199c038a076103b180fbc045a09bf04c3826740d420c5701d5c226c101203aa81f7c1d7c0e86042d042c81d3c0e72076d03a080744052e096f005280fc40fe2034301bb40fa6001207430216821640eba074f03b681ce40e8208eb00028210c1092087301db8006c0ec2022d047d805bc0cad007783a580024000a06c50271819e410c2007703a1810b40b1603e584f1811da00ef0005000481d2c10c2067904b281d1c09c606c503a781db40e72074104758033c0f060077039d831ac16c20acf06ce808ec12020745023b83244171207a7020781b0c1bc900778067800240d46077303ba81ec4000203e5011681614071a075f003b80714007d03e5800481a1410c20679027181b140d72052103a781db40e7207410475812bc1326013302db81ad40ec2075303d280f1e03aa019d80b4802560ede0d7a8008c00240d72052103a781db40e720741047581df40f02077f03bd81dcc0eea06b300088321401b2019d03f88025409c6023b000081a14077a04af06d18121c0ea6075702dc806f4008b0045001f40ef60ef6077d03c081dfc190a00d903d781dcc0eea022d02c281d7c038a0311001f809e600ee010d8086830da0477074f039c81db40e82073b040582f02012b074103a781db40e72019d03f881dec0efa078103bf80044190a00d903d7800240d66075d018b802540476022d046581d4c1a020be6811dc0c5c001206b3035c814840e9e076d039c81d0411d6077903b9812bc1b4606b5024381d4c0eae016700de8073c0217018100c68064416710095818b81dec0efa078103bf8321401b207af000481acc0a4204dd02728139c0aba0753016d816e4045a0223008580254077a075e80cec1dec0efa078103bf80044190a00d903d7800240d660521011d81d7c04f2075d018b8067409ba04e50273815740ea602db02dc808b40216009501dec34e409d60d8f01d8c23b40ec1019d83bd81df40f02077f00088321401b2023b03af809e40eba031703d7800240d6606b9029081d3c0eda073903a0823ac000a077903b981dd40a8a000100b783714045a092905bb81adc0932019c813cc00240d72052103a781db40e720741047581de40ee6077503628138c0ce60d6f02d881adc0932049d0000806760eaa075900da80774033a01a3001f408ee0ef6077d03c081dfc00220c85006c81ebc001206b3035c814840e9e076d039c81d0411d6077303ba807140622023b0271809e40e760001001f801dc021a01a3007f8057c178a022d0258409e609c607ef000481acc0d72052103a781db40e7207410475800140d0a0bc1043182c041202027905b082b3c0ee2080d02bd8200c06460753025b81ad41be2037b0491834e40fd201d503aa80e8e02920b8a81bdc1d3c0e72076d03a081d840cde036d856682ad206970b3b010540b6e0ef6077d03c081dfc190a00d903d781cec058f000106a1409e60012074f039c81db40e8206850120c203c1781) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3170183806e6015a076080dac0c341c3901ab800280024006a07b103a781db40e72074104758373c0a4201ab05c48201c15ca04b103a481be4000e096500da40236011a067503af406d6015a0761025881dcc0eee074703c1802dc0f7e008f004c82ffc00da075f0494819d407ca075c80d5c1d3c0eda073903a08002411d60521000280dbc0ef2076903be81dac0efe077303bb82d7c191a034503a381be40eae07830056806e40ec2092d03df8068e05160b810045401de0012052103a781db40e72074104758001402e6016d02588323400d3080705c44018e000a00090008800d40e9e076d039c81d0411d60dcf00208148400ee006903ae805bc00c50069836b81b8400cb04e3033c80f9200c7) (ReplayFast.packedGroup 0 0x6470cdb023d407b6000a))))
def a17 : List (Nat × Nat) := [(8,0x2e00e10648184032013), (26,0xe106482e01600a004c8060026010), (32,0x5c01c20c90608184050013), (33,0x3a01700b004b8220050013), (34,0x88816007002000c8058028008), (49,0x17007083241820b805802a40c2013), (50,0x1e20e807083241820b805802800e0040), (52,0x18e0c204b8228108013), (59,0x1d00e106482e012e0610288060026011), (70,0xb804041c20c103080a4026011), (74,0x33012006c02e014009a0440180080022008), (86,0x3f41c20c105c02c0140040), (133,0x3501980c004001700b0055029014009a04402080e0040014), (134,0x9404641800a804001a008203801800a4040008), (206,0x33012006c030817009a0440180080022008), (209,0x6a02d00fa05c02c01540a403c01a80c8048014), (213,0x10007403841a00c906082e01600a803080a4030013), (218,0x17007801e40e206c0308140060029), (220,0x7083041700b005001f0080013), (246,0x7083041700b004081c40c2013), (285,0x1e20e104c8214026010), (288,0x1e20e106683081440990490244114010), (316,0x4641800a804001a008203801800a4040008), (355,0xc0054024010006802801040700300148080032011), (365,0x1800a804802000d00500208080032013), (401,0x2000ee06082f81700b0057828011c02e), (421,0xcc06002000c205e02e01600a004d0220104070020), (438,0x4001fa0f107603a41aa0c906102f014409e04e024811407c), (445,0x3c41d80e907083541920bc04f02700f8013), (465,0xa083300d805c027813408800c), (469,0x18e0b6057029c144026), (472,0x10007c83a01b00b805a81f00f0013), (478,0x3c41d20c906002a00c20410100064026008), (483,0x33012007d036018409a0440180080022008), (498,0x2000f107403401820b805802800e0040), (503,0x3e01b00c105f828013208804001fc0fa06802c00a0032013), (518,0x7403841920b805801e00c20400148080032013), (524,0x10007c02e01600a004c82000f206802c0100032013), (529,0x38419a0b00500220026010), (535,0x3f41e80e106a833418207c), (536,0x17007802400f20610148080032013), (542,0x2a012006802c01400700300148080032013), (544,0x3e41d80e106082fc17807c01c80a4032013)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x74104758198c0cb20761032681f8c052a022d0110802e401e604af064c82acc08420753024381d640e8e01d505c4806cc18ba02e300af40a560082074b03db81d3c0eda073903a08002411d60005046580a52048f004103a581edc041a074f03b681ce40e8200090475800140446024703318196411960761032680a560ea6065706a4805bc084502478111801040e9600db03db8152c0aa6020d02ae81d3c0eda073903a08002411d6000503b581d8c048e08cb004b81d4c1082058906a4817040eae0b8900dd80a5405bb0ac5015982d9c0eb1029583ab806ec0082074b006d800440012052103a781db40e7207410475800140ef20773016080b241b1e018104bc807e406b205fc8123c088c01b6020d02ae800240a42074f03b681ce40e8208eb03bc81dd40b6a07190337831640c9a0711064c81d6403660ac5014c82842012f076303a581edc0e9e076b039c8232c0cfa0ca303a981d54116205c105c4812641902073b00b78302c048a024703a28018e065604cc8020c1d3c0eda073903a08002411d6000500208018c0866075f004b81574041a008d033c8199c08d6073b03ae81d8c12460223004cc328c0ea9009780208002400c6041b03a381e0c081e0749021981d7c086a042d0008800140ee60097018182ea404fe0099016080a540f66022303f1801bc05ca08c1015b8092c00aa009b00ff81d8c0e8a03f3050340a560e8e077303af82ea405ba02c1005980c0c0e92075d02718218405e2029503d2822ac18ba02d580ea81d4a052b075d027181d7c0e8e027f03df80c0c0e9e073f03a681e040efe074102db83244045a057b017282304056e01f303b180a540542094b016a82bac0c5a07d703f380b4e154602d28178c1d7410c2075f013f80c0c0e9200050385822a413260c97011681bd411820de103b182e540e89009780048018c0866075f000281d3c0e72076d03a081d8410e60097018680bdc0622075d03b18325c09c60861045482cdc08ae0447060f832440af601b9846982ada012f076104398002400c6041b03a3810cc0ebe043503a781d04012e075d02718218411520993060f83244045a057b055b814bc0eae01bb0084c0a1405c9009783b08002400c6041b03a38103c0e92043303af810d4085a0041029081d3c0eda073903a0823ac000a07b30111802bc0e8a085300d581c041b1e07bb04658025c0582011303a98090c163204dd002681d64021200ed03b1814cc143501ab8429821cc0e92075f000281dd40e72076d03bb82ed408f20763022a81144088a029b005080bc4016602c3064f8003c1632075503ab81d6409aa053b063a402be044607b303b0821cc0e8e078303a481dcc0eee0055003780264015e0d8f046d8003c1bc2028903ab803dc0a5e06bb023c4018e008200110004814840e9e076d039c81d0411d6000506e78018c0f42083d04308214c10be075d03a281cec02de008d007d806ac0ebe022306078302c11960db103b0809140ea6075503b1813740a6603cc80d5c1d3c0eda073903a08002411d6001106e78018c107a086103ae8010410be073b0046803ec02de085303a2821040f4205210002806e40e0e022306318303c181608cb06d882094048a075303aa806ac0ec604dd01e6c15040acd01b983a781db40e7207410004823ac00220dcf0031820f410c2075d00208217c0e76008d007d805bc10a6074503d081484000a036f00dc8195c0fc6022d0113835a40c2a0755026a82834189e0c8d0446813f41be101b983a781db40e7207410004823ac00220dcf0031820f410c2075d00208217c0e76008d007d8214c0e8a084103d081484000a036f03b0806e4009a06f901e6815440a5e053303ab81d4c1196022d030a8323415f903cd83b081d3c0e72076d03a0818d40a460d0d03a381eec018e0a2900598044c032e010901ac80d5401e207f103b180cf6067a08d880dcc1d840e9e076d039c81d04001208eb00088373c00c6083d043081d740082085f039d8023401f6016f042981d14108207a102908001418c6082500d5818d403720c1d0116815c418160cfd01a6c09140ec501b986318219c104a03f5031f81d2411f2045e80d5c1d840eba001103a781db40e7207410004823ac0a42000501b781dcc0aa2052f02998207c0ea60df7046580d34045a02270646403ee00120521000281d3c0e72076d03a080c34062e0307017d81d7c18c6076103b18209412a204470469833f200c70041000880024000a003500468018c0356058503af803ec0622030300dc403ee0b0a075f0116800240a42074f03b681ce40e8208eb000281dcc0eee03cd03cc81e7401f6086f043981d1c0ec200d10047809fc05820b9d05c3810460eb209b503ab403ee0ebe00050004800d40f62052103a781db40e72074104758259c08ee0c01007d8036c021202c500898363c16be0c5505c481d6415ca0b1903a440f36045a058501e681d7c0ada057b000280024006a07b103a781db40e72074104758148406de0dcf01258259c08ee0c01007d8209401b603f303b0822a419220ab702978207c0a5608d303ab82b3416fe044300dd818e40e8a070300cb80b0c0bfd03f3806d800240a42074f03b681ce40e8208eb000281ef40e16010902cd8044c17660d8e8125c1d7c0ee607a30437821cc0e8e076103c18034404fe024a81e6c1d7c0012000503b981c0403da00ad04b2811dc0ec2074703d1809fc0fc6078300688092e05ca01f305f1406ae00c6022d00208001400120011001a802340f62074f03b681ce40e8208eb06e7814840ed6075d00b7807b4181e0c0b0465809540ec2075303d2821cc015a04dd02998263c0b82047b037f8159c0c620709043382e2401f608250323821f41166080503ff82b940ec6062f022f8091400ef083101e64018e00820005000480044006a008d003181ec40e9e076d039c81d0411d60dcf003b806ac09ba04e3026a81d4c0eba075503f2806d41bda075f04d981d8c0bde05f103ac81d24199201ed06b48095c0e8a024b01f4c114c0645) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x16700e781d1c0f760cc28171c06ec0012052103a781db40e720741047580014100e015f01b8825e4034a043b00074069e0e9e076d039c81d04001208eb062c815740a4204af03a1808340082074b005c83264090e0421021d8104c0eb20b8903a381d24036607bb00768057c034e0afa814ac1d0c041a055d002081d2c0012052103a781db40e72) (ReplayFast.packedGroup 1 0xa8c157400220009029081d3c0eda073903a0823ac000a0773011680884095e0c5900d381d5c037602e303f883034090201510245810840876))))
def a18 : List (Nat × Nat) := [(32,0x2e00e106483040c2013), (49,0x7703781a00cf06302bc10e04e), (59,0x3b81d60b0057829811c02e), (75,0x2e010107f03e01e00de06e03401920c0058028011008003881a00c2013), (76,0x170078033810007f03881a00c2013), (87,0x2000e106082d81680a805001f00f207101c00bc052013), (125,0x4001c20c906082f017009704081c40c2013), (132,0x1f00b404001e40d005802a80e006a013), (168,0x2e0101070832415207f03c81c40d206102080c0050013), (211,0x17008083a01c20d506481fc0f206102400c0050013), (213,0x8003f41f00e1064830416c0b405782000e20680308100070013), (220,0x4001fa0ef07603981c80e106102f01740a204f024811407c), (291,0x2e010107c03841920790388184052013), (293,0x1f00e106082f410006c0340184052013), (330,0x2e010107f83841920790388184050013), (361,0x3e80fc07b03901a80cc06402d0108074022), (362,0xcc03e81840ba013), (366,0x2f00f806f032413208704001fc0f20680308160070013), (414,0xff07e83ec13c09904a8248114085), (422,0xfe03881bc05e013), (486,0x8003fc1c20dc06c034019e0a0), (500,0x2000ff07703041700b0057828011c02e), (520,0xd806102e01440a004c824811408802b0150030013)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x741047581de40ee6032b063682dec0e8a074903f8802fc01d60b5505cb80404091609f903ab4080e0082074b007681d7c06220097000280a5400220009029081d3c0eda073903a0823ac0efa078103bf81dec0eea004d00ff807e40406073b00d2813940442097905bd831b4104607f101b182df404760c5503a981d74084207e500da832120443074f03b681ce40e8208eb019581d140e7604e5056782d84034a075f03a580a540a420747006580fcc17620b89019381ffc1006075501ba80d04049203f90172808b404420d7e81fcc0a2404fe0c4303b0409260e76074f03b681ce40e8208eb05e482c0c16e2024901168078c0ea503f383a381de40ee6075701fc8003a01db0005002081d2c052a00110004814840e9e076d039c81d0411d6077903be81e040efe077b03b9803b40622071d01f98013403fe01f9039d81394179e054503a381fc40196080b000d820ec10b60b41064281d5c1b1e03f9814282e0207e700110004814840e9e076d039c81d0411d6000501fc82d9412f20b8903ff80fcc034903f9807681c740082074b018880014052a000903a38032c04a608bf00898363c001e074303ab810e4017103f38076801040e9600110004814840e9e076d039c81d0411d6000503be81e040efe077b04f381d24017e03f3040380dc412f2043900598321207e700ed034d81c740082074b018880014052a0009029081d3c0eda073903a0823ac1ade075d00b780fcc096204dd026a81d4c0eaa08cb00a28088c0e8a0ce903a140fce0eba004103a5803b406220097000280a54045a060d045f8232c181e032d80cc81d4a01db00970002801040e9602950008800240a42074f03b681ce40e8208eb0092803b416ca0979021382f3411ca0b8901b781d5c0eb2035303ff80cfc035a01a50026804dc045a058503ae80c5c02de0c0f046581d840ea6087503158263a034b073b00c5c1394120100ed8002800240a420011004b804940082074b009480a540e9e076d039c81d0411d6077903b981d1c1b1e018b00d2802cc082e0bdf063481d5c0eb201ad06fc8186c0c2e0291045f807e402fd00b383a581d1c0f760005014a8363c02260afb005981d3c0eda073903a08002411d6074900cb803b40e8a076301958013401fe08bf018b81d7409c60bd48195c1d3c0e72076d03a081cec04af04e50635405960eae077903b981dd40c2e061502f9817bc0522075900d68066c03d6017e8092c1d3c0eda073903a0823ac0e86058f021c833a4136e0617009280dc20253074f03b681ce40e8208eb021f80dc4018e074302c7833a4136e06170092c1d14100a03f9044c80b42018f043f01b881d3c0e7200c6804bc00140082074b014a800440012052103a781db40e72074104758083402ca0763004b81d84024a012903af819cc087e075d01b881f8c04ae00c78063802ec0e8e074905b280d641711025783ae810fc0e9e076d039c81d0411d607430517833a40e76074500b78069e048a02568094c025c0ec20125002081d2c00220009029081d3c0eda073903a0823ac000a01a7006d802fc17120743051a81d22012f066f03358025a024b016503b1808340aba0005002081d2c052a074f03b681ce40e820009047580bdc058a01250335804a202cb065d03318025e0ebe009703ae404960082074b03de80494041a055d000280a5400220009029081d3c0eda073903a0823ac0ee60777017b80454022602df0094819cc0eba030303a38363c011e0db903a181e140eae058f021c803cc076e016506a440c0e0e9e0775039c81ddc16ca097905c480d6406b6074903ac80aa6055201678076802820253074f03b681ce40e820009047580104000a074b014a81574041a02f700c6804940ef2076903be81dac0efe077303af8069c17120167009481d5c125a01bb00cfc09f402fd012983af8152c041a055d0004814840e9e076d039c81d0411d6047d061a812e40382022d016e40496041a055d0002801040e960295000881d3c0eda073903a08002411d6077d03c081dfc0ef607530092804a40ce6066f033181d7c0ec2076300d38067c0fd20b8901168162c0b360c85017b80b1402260ac506c781d64068e0ad6817bc1d2c0f7a02f68094c08340aba0005002081d2c052a00110004814840e9e076d039c81d0411d6075d046581f94045a019f062c812bc0ebe066b032e81d840ec607bd00ea837b40eaa0abd024c81d640fe20b65024381d1c0eae028b00d680c22024b075302a5808340aba0005002081d2c052a074f03b681ce40e8200090475805940ce6066f03318091c0ebe076103b180494025201a703de82e2405ba02c5017bc34e405e3004d070740b7605ba075e80b2c0594041a0005002081d2c052a000903a781ce40eda074103ae804c4119607e503af8089c04ae065d03a1833a405c70763014cc09140e89029583d780cb40e85024783a9805940cde076100ea81fa40e9607bd033181d8c041a055d000481d3c0e72076d03a08091c0e760bc1070781dc41709024780ea81fa4009a09ad00f0c05241a7101a7800880544012e075d033181d8c0cde076102a9815740082074b0004814840e9e076d039c81d0411d6000503ba81ddc047607b500268069c0b360345056480dbc0e9200e3014d803b407a20cf880d3c1dac0f4a07e902e081d4a033f001100a88025c0eba066303b1819bc0ec2055d002081d2c0012052103a781db40e720741047583164095e016703f88121c0902059b03f481d4a02cf004103a5800440012052103a781db40e7207410475800140ef2077303ba81ddc0932049d0403812840eaa075901b8825e403c201b3014c8038c0e8e019f013f8069411b5015182ae800240a42074f03b681ce40e8208eb0002818440c1e071d01b88323400d20c58804bc01040e9607b702a58154c041a055d03a781db40e7207410004823ac000a024703a180a540ec60151004b8162c0e32066f00d381932012f0763004b8216c10a2073b03a2805bc0e550151814a81d8c0e86004103a581edc02a1) (ReplayFast.packedGroup 3 0x22183a781db40e720741047582df4172e075300e781d5a0217075f018881d3c0eda073903a0823ac0ef20775040380d6c06b204b103ac81d24045a02a3005f810a4163100ef827280024000a0011029081d3c0eda073903a0823ac12f20203002081d2c01da075f018881de40eea0777011081a4402160b8903ff8201c100a035b01ac812c40eb20749011680a8c017e0b1902fc80b0c0596076300508066c01d600ef00ee81d14120605ad03aa4042e000a000900088010401da075f03a580c4404060221029081d3c0eda073903a0823ac0ef2077305be80d0c16aa0b9703a980dbc0916075700b48038c02150221827281d2c052a052103a781db40e72))
def a19 : List (Nat × Nat) := [(75,0x2e010107083240c2013), (89,0x1f20e1064830016c0b403080e0052013), (99,0x1f20d8050026411004101c80a4030013), (118,0x2e00f907083240c2013), (119,0x170070832416a09103081700b0013), (133,0xf806c034019209904b821c0c205e02c0120082013), (146,0x2000f906c032414009903c00a0030013), (148,0x4001f20d8064828013207802080e4030013), (168,0x8083e41c20c903c8184030013), (178,0x2ac15408003fc1f20e807083601a80b803c018406a013), (179,0x13605b01fc0ec04101c00dc064016), (197,0x3841920a00488238110010), (207,0x15406a01f40f205c02c01540a4014), (210,0x3841920a00470220026010), (211,0x17007802000fe071036014006002f), (240,0xa683000fa06102080e0060020), (257,0x2e00e10648184042013), (272,0x6482d413209104281840ba013), (291,0x8083c41c20cc06002200c204902200e0060013), (299,0x3841920c205782881400920488228110010), (330,0xe10500104062013), (332,0xae03f81c40de013), (340,0x13605b01fc0ae04101c00dc064016), (366,0x17807c037819209904382000fe0680308160070013), (369,0xfe05701c40de013), (376,0x140068030011008003f818408203c01c00c0042013), (379,0x5001a00c004402000fe07d03080e0060013), (385,0x9b03e41b00b5050026411007f02080e0030013), (405,0x3841920af0500220026010), (406,0x4001e80e105a81f0098013), (505,0x35016807902e0160070013), (508,0x10007603841aa0bc03c81d406a013)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x30d02c7808b4000e02670004814840e9e076d039c81d0411d6000503ba81ddc0e8e082902108044c077e0115061280ddc0d42034305c480e64014a074503a480314014606b100758317c0e950115800481d1c0842074f03b681ce40e8208eb04148025c045a058f02c581d74061a011301df8001c059a0269029080014100a07f101a180dbc038a0115015881b1c1256091f068c81e8c003609ef03a540456018a00df03a481d2c07e20c5e8089c0024084200070166814840e9e076d039c81d0411d600050351825e406de08e501a181d641712035903a48030c163100978003809940012052103a781db40e720741047580014012e06a3008581d1c1052042104bc80dbc11ee0bfc8085c0024000a07730369803441b1e0ba903a5803b40ec100978004814840e9e076d039c81d0411d6000504bd81d1c012e00d700698038600860370804bc00240e9e076d039c81d0411d6097b03a38001c04ca077303bb8236c0012074f03b681ce40e8208eb04bd81d1c000a00970186809fc0ec200e103a5803b6085a00ac8070c001c04ca000903a781db40e7207410475825ec0f2607470134800140ee6077703dd8023c0f0a03b702168104c04a60afb03a48013401d600b5819581d12013f0007013481d3c0eda073903a08002411d6055d0338819640e96025303b181eec05e100978003809a40e9e076d039c81d04001208eb000281d7409c6004102db82cdc041a0679033781d8c0e960761014a80bda00830847045480edc0ec20421013f81d1a000f0005002081d2c052a0097007681d7c06220203000381d1c019607bb01298044c1b1e0a29000781d0c0512027f03ab81d840a5e06bb004f81d7409c600b4804fc038401da075f000381d1c0082074b006581eec06220203000280a5404a601130514809fc0ec2009701448003c0eae052f035d81dcc0eee008f03c281e641b1e0743008a800240a42074f03b681ce40e8208eb008583694017203bb020981d2400b602a3014d80abc0eb20763050e8095200b7074903ba81ddc013e00a101ce8016c0e89010b800281d3c0e72076d03a0805cc02de0161039d803be124607548070c01040e96000703a381eec01da075f006581dcc0eee0311010180014052a025300898023c0f3200e10071c1d7402d600108070c03b40ebe000703a3801040e9600cb03dd80c4404060005014a8094c02260a29013f81d84012e0289000781d5c0a5e06bb06c781d0c09c60719005ac162c0e41001184b981d72000f0203007681d7c000a004103a580a5400220009029081d3c0eda073903a0823ac12f200ef039d802d401c60753026e834041712080501ac81d24017e010b000381d0c1052042101df83284136e083f03ae812ac01c1000780b680c44000e022b036d8350a021700090002800440a42074f03b681ce40e8208eb04bc8038c0ea60d0105c480d6c0eb2080703ff8137403e600ed004b801040e96010b025b807a403ba056704a381d5201c700b500f9803bc0e7600090002800440a42074f03b681ce40e8208eb04bc801040e9600ed03af80c4402d200e302a88045c02360d01026282e24031b0807025b4045e0eae01cf039d81dbc0ef20773008b82084030f018700c0405a60e9e076d039c81d0411d6097903a1816040842036f04db80d0c0539011b807781cec02d200ed03af800140082074b014a8046c0eba07e500da4046e01c600ed03af802d40eae074f03b681ce40e8200090475814840082020300f9803bc0e76016902a8805dc04fa0761029a821d4050e074b006d8073c000a001104bc80c440ef207730454826e4031a0181008d812bc045a057b02b682b34160a035502fe81d8a031b01cf03a581d7c0622074f03a08085c0592018d00c88082c12d202eb008d812bc045a057b02b680acc160a01d5817781d8a02ef074b03af8036c0eae01cf018881de40ee6017f016480634032205ff01e180baa01c7004103a5803b40ebe00db005a81d5c039e00ef039d805a403e6020301888025c000a02950004814840ef207730071805fc042e02c9010580ac403d2022302b38050609c6075c8071c09f408d202df03b0402d603e600ef039d80024000a0011029081d3c0eda073903a0823ac12f20203002081d2c01da075f01888025c052a077d03c081dfc0ef60347056480dbc0e9200e302108321403aa07130375802d400d2075300a0805a403d600a9010a8082c03d20567027181d74044605728034c1d3c0eda073903a0823ac1a020069061a402d60e96075f018880014052a000900ec805dc039e00a9005a82d0a03ab077b03be81e040efe0009000881d3c0eda073903a0823ac0a42000501a380dbc08420c85007781cec12f200ed03af8025c0082074b014a80b5c0ea602a100b4807540ec20c79016fc1e94115201b503ae40b5e0e9e077903b6813740a5a047d02b38141409fe02cb8283821ec058b08b5027b40a860ef6077d03c081dfc0012001103a781db40e720741047581484000a034701b781084190a004103a5803b40ebe00e3056481d2403e600ef039d825e404060311004b80a540ea6016900f580504196204ff05c48122406b6034b03ac807a403ba056700a4c13540ea90141839d81d4c02d2076f03a581d7c06220005014a800240e72076b03b481cdc18360a6303a781cfc0e9a077d03c081dfc0ef6074102a8814bc0a620761053a81ef41a7207e906d380b14029202df006680b5c0282076702ff808b40fba0c6f0124c0a84056501f38004800140022052103a781db40e7207410475825e40406004103a5803b40ebe0311014a81dd403e601bb00d9807040eae075901a3826d406b6035701ae8038c0fe20b7d024381d4c03d60cb1028081544127e04b680f5c1d2c0bca05df03b081ef417e60d388077c0024000a0011029081d3c0eda073903a0823ac12f200ed03af803bc037601b303ab81d64172e035b05c4403be09ca00090002800440a42074f03b681ce40e8208eb04bc803b40082074b0077807ac04420b8905bd81a440215) (ReplayFast.packedGroup 3 0x22b074903dd8359c182a00d38026802d2019700a3000380994021600c5004b8162c0eba030d02c7808b40e9e076d039c81d04001208eb00028032c01a6011506844034e0146000701328042c018a009702c581d74061a058f0116809a40012000500e28034c052e079303b08027c0832004903598359a022b00070166800240a42074f03b681ce40e8208eb000280dbc136a034503ac82e240366035906098044e054607488065c09bc04ca000503bc81dcc0eae01bb000780a140196017f03a5802b40cc100c58004814840e9e076d039c81d0411d600050354820a40842097901b7823dc077d00a3804b8162c0eba))
def a20 : List (Nat × Nat) := [(3,0x17007083240c2013), (8,0x17007801e40d80500248104060013), (32,0x3c41da0e805802a413208803c81d4050013), (45,0x4d816c0a905381d8070013), (52,0xe106a83341920b504c825c090013), (75,0x7403841920b005481e40c2013), (79,0x4041fa0e106482000f206101c00d4060013), (81,0x7083241600a903c8184068013), (90,0x3841920a004400b8026010), (98,0xe106482d41600a903080d4050013), (101,0x7083241700b005481e40c2013), (105,0xe1064828011006102080b8042013), (112,0x1d00d805c02c014009904400a0030013), (113,0x17007801e40d80610248104060013), (118,0x7e83841820b00548280132040), (119,0x6803081600a2050024812208a0440138026010), (133,0x13407082c015207903080d4052013), (137,0xb603c81dc0ae013), (138,0x2800e1064830016c0a004401e40e206102080d4060013), (139,0xd404801840b004d0248104052013), (160,0xe106883240e0013), (164,0xe1068832409c013), (180,0xb803601920b5050026410004d0140060026011), (187,0xf806c03501a00cc064830011007403081600a004d02400a4040013), (195,0x8883500b805802a8148088014), (198,0x6c03401920c404b822010e048), (234,0xfe03b817c07e013), (245,0x7a83541800b504001840b804d01c00c0040013), (292,0x17807c02000f20680338160070037), (354,0x3d41b40d60698308124052), (357,0x3d41be0d3061025c124052)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1008014c1d2c0872042103af8359c0e8d001d804b821640e96085b039d8013410ba075d00b780c5c10a20745041d820cc107e084103d08001c04d2025d000481484000a074f03bc81db40052075f06b3833dc038a09bd006f81d1c0ec200eb0078803fc0e92076303ce81e540f1a079b05a381964005a0a4f0526831e4003a0a51053081d5415020a7d026a81504150e0a5d02b38294c1512052b0546813e414aa0a93052c400a6012e085903a58216c0e76004d042e81d74062e07a103a781ce40eda074102c7800a40192012f03f84025e000e02690004814840e9e076d039c81d0411d60005004b81d7c0176074305018163c08720ce9061481d1c136e004304c381d14027e0c2503a480a54009206b30675402ee012e075f0003809940012052103a781db40e7207410475800140146020d00ee81d140176058f03518031c1b1e082905b28340c1711020d83a781dcc0e72076d03bb81d040e960c83033a811dc12ca076103d181d1c039e078303a4806ec011600cf01458082e17be075680eec1e9c012e075f00518001c04ce02650004814840e9e076d039c81d0411d6000500ee8080c01b20d8f00c08065a040700c706c780544032d01ff83b981dd4000201f7806c800fa03bb01dd004b81d7c014600070134809940012052103a781db40e7207410475800140e760035000d80c6c09ca0b61035c803640d66084500b08363c199a08fc80eec025c0ebe00a300048001403fe01dd002680124006901dd804b81d7c0146000701388099400120521000281dcc0eee074b0641819d408ee096503b081e8c0e8e01cf03c181d2401160df900ecc0a3c0c3500bb804b81d7c0e9e076d039c81d04001208eb000280cac0176074900ec801340e960675061640766012e075f000281d3c0eda073903a08002411d6032b005d81d240302074703c181ec4014600070134809940a4201d900ee806ec018e01f3861681d2a03bb020d033a833340e9501d9804b81d7c000a074f03b681ce40e820009047580cac0176074900c081d1c0f6200a300038099404c2038d0067808b41b1e040c80c0c028c000e02710137809740012052103a781db40e7207410475800140ef2077300a881ae4008e068502dc81d4c09ba0d0105c480d6406ee034703ab806f41b22015f00c1812dc0d6a0180805dc00140e9e076d039c81d04001208eb01958025c0ebe00a30003809a404ca01d903b0802ec03ba01ce805dc08340cea074b005d8013400b101dd800281d3c0eda073903a08002411d6032b03d88025c0ebe00a30003809a4023601dd005d801340ec60d390437807c608a6047a80ecc1ec4012e075f00518001c04d20265000481484000a066b00e781734023601dd030a802ec009a076301168076403d3070b069c4073e0e8e078300e740776012e075f0003809a404ce0009029081d3c0eda073903a0823ac000a011b005d80c0c009a02ff03598332a03b3009703af819ac0f6200a300038099404c2025d0004814840e9e076d039c81d0411d6000504a8807640f06074702e68046c029a01b303a9800040d0a0dca80ecc1ec41a46000100d981d1c039f00b700ddc1d1c0ee6077706c78023c12ba074a80d9c0dbc06e2075f03a781ce40eda074105b28173410ea033f05c48186c06a6011582f4802ce19ca0b4a8051c0024084e043f020b810cc01650097800380b3404d20267013081d3c0eda073903a08002411d6000503be81e040efe077b004b832140146074700a0804540836042705f4810240e960749014a8065c0e8a032b00268332c020200ff066f81d8c0f2a0761032c8066c00de009b0159806ec035707570297802a20337022d0111806461342075c80b9c1dcc0eea01c500b6404560146074700a081dec0efa078103bf8025c190a0007012e800240a42074f03b681ce40e8208eb00028034c02a206b900b980d1c06ee0359003481fc4022a075280b9c1dec0efa078103bf8025c190a00e5000481ae4000e025f029081d3c0eda073903a0823ac000a077303ba81d5c037601610023805b60002003e80b0c1d5c0e9e0739039d80694003604e506188202c0ea60b5d05c4405460e9e073903b681d0401af097901b780d6411e900d383a38035c01a5014180048001406260311008dc25940e9500d78003809740012052103a781db40e720741047580014068e036f01bb81ae400d20753006b80d6c0fe2011585cb81cec008e05b8806bc07140e9200070138809740e9e076d039c81d04001208eb000281de40eea0759015183324033601a500f881a140b7100d383a481d1c000e026f0004814840e9e076d039c81d0411d6000503bc81dcc0eea075700dd8034c0d960d91038e8060c16ca015104bc8239411de018100bf82e24100e03530387809f4096604b703b0815c40c560551043a8334201a7075700dd8030c0e8e00070166809c40012052103a781db40e7207410475802bc050e027d03b0821d412560b8900af8034c0eb20b1901168088c0456014102584034e01860007016681d3c0eda073903a08002411d60005062a81ae40d7e00cb0159808b40446014105bb4032e054a029b0596814f40ec500af83ab806ec018600070166809bc0012074f03bc81dcc0e72076d03a0805fc06c202b501588073c0546022d03a9832d40eb100a383bd81df40f02077f004b83214000e02cd0137800240a42074f03b681ce40e8208eb000281de40ee600a3035481bbc12f200af01b782394068e034303ac81d5c171201b3014280d6402fe074900fb8031605460dd08057c0344000e0269013381d3c0eda073903a08002411d60005020d810240e960749014a80c44032e00d306ab4028e0ef6077d03c081dfc012e0c8503c180344000e02650004800140ee6077706c78236c1752000f004781d2c0512076103ab81e8c190606710297802b40c62040f045481d74061a02230057806ac0e8900978003809a404ca074f03b681ce40e820009047580014012e058b03ae8028c021600c50065810b401ae041303a581e4c0229) (ReplayFast.packedGroup 3 0x9b83b1801bc0cb2009b063c802fe056e02b30057c06140ead002d800e8001c04ca0009029081d3c0eda073903a0823ac000a036f001681d7c062200db06c780544068e0749006981d5c050a00ae8016c1d3c0eda073903a08002411d60521000280dbc06e2001d004b820f4108207a10003809bc04d2026701328031c04060d8f018181d14179a08e505b280cfc0ec60853019581d5c0eb20b890026806b406a60d3906c882d2c0ec1001d804b81e84000e02690004814840e9e076d039c81d0411d6000503a18216410ba085b042881d2c0eba073b03a280c5c009a0029000e800b40ebe01250335819740ec20763005dc03c405d1002d83a58359c0e8e015103a4803ac017e))
def a21 : List (Nat × Nat) := [(14,0xe10648184050013), (20,0x14006002e415209903880c0040013), (22,0x3841920b80308104030013), (75,0xe106482c00c2013), (77,0xbc04a01fa0f8076038416a0a804001f80f807903400fc07003701800a4048013), (81,0x3e41c20c905c8184052013), (87,0xd403c81d40b2013), (89,0x1fe0fd07c83d01e40e606102f014409e04e024811407c), (93,0x14006001fc0fa06102080c005e020), (95,0x17807c035010007903b01a0070013), (98,0x17807c02000f205802b815406e035), (101,0x1c20d7064826410e07903b815806e013), (105,0x1c20c905c02d810007903080d0052013), (107,0x6c03081700b705a82881400990490228110018), (138,0x1fe0fd07c83dc1e80e606102f014409e04e024811407c), (141,0x40016a0b00500264080013), (160,0x38416a0b004081e40c2013), (168,0xd805c02dc16a0a004c8220030013), (176,0x1c20d806a03241600a00440120026010), (182,0x11802c00e005202000c8058028011), (185,0x11803c81840700290100064026011), (192,0xf9070832416e0b503080a4026011), (200,0x3fc1fa0e805802bc0e0013), (205,0x7f83f41600af03c81a4052013), (213,0x28010007e838418009904001e40a803801a00c0040013), (217,0x2000ff07e83981b00b805a828013208803e01e0030013), (221,0x26810005c02d01600a001c00a4048013), (231,0x13408002e01680b005000dc052013), (236,0x10007c83d81b00b803e81e00ea035), (244,0x14007e83840fa06102080e0060020), (248,0x8003fc1820bc05c02c015e0a0), (249,0x8003e416e0b00578280080013), (251,0x11802c010405202000c8058028008), (255,0x8c01600820290100064026011), (257,0x13609a03e41b00b8050026411004101780a4030013), (261,0xf906c030816e0a2050026412408a0440150030013), (262,0x9a03e41c20d805c02c01400990440100052013)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x41b03a580a540812000103a8808ac0da6074f039c81db40e8202cd015f80b0c1baa0bff00cb81cec0cfe0745063581384009304ed0023c04c40ea500078377800040ea2022b00e0800240d520783000281d3c0e72076d03a08001c0e9607bb00168024c04fe028503b081d5c0a36034702978322a005b077303bb80ac4002702c100484001e0dde0009035481b4c00020751000281d3c0e72076d03a081b9c00260dad000381d640a36055903ab8046c050a085f04d481cea002706e70377800040ea2022b00e081b4c0012000503a781ce40eda074104788004c0e7607b1051d8256c04c20093013f80a14011a076103ab8046c003b052f035d4001e10de06e70377800040ea2022b00e0800240d5207830369800140e9e0775039c81db40eee074104bc836b41766015103ac81d5c0e920cc9015180a14163209a9055c80b0c0e76090103a2802840aba090e8000c0024000a074f039c81db40e8208eb02908001c059a0097000e800b40e96086103ae80004008e075f01868088c0092041b00a8823940e9200d303ac802dc16310049804b800b40e96086103ae8011c0ebe030d000e820f4108207a10003809940ee6077703a38034411b60ba9000781d840eae009f01fc4011e0002002d03a580074012e083d04208001c04ca0009029081d3c0eda073903a0823ac000a077303bb8028c0cea0c6301b882094008e074703c18012411b6008f03df81d840a4605cf002ac234c009b086704dc40126003a004703a381e0c005a074b00518025c10c2075d041e819d40012000503a781db40e7207410475800040a420371007d8318c10be073b00b78214c0e8a07a10003809bc04ca025d03bc81dcc0eee00b7006881d24190e044f05ef831a407ea076303ab81d640c36024500d680a4402fe008b00fc800ae0f360999002e800aa008f002d03a5819d4000a001d00518318c00020097042981d14000e026f0133800240a42074f03b681ce40e8208eb03ba81ddc02a208e505d981d240eb20757002a803dc035a0de1004e836440186003f81568186a00030097001681d2c10be073b000e8001c04be025d03b981dd4008e000102dc81d4c1a92075700de800fc01ca00cf006081d7c0e8e018103a4400b6003a0097041d820f4108207a10003809c404d202650004814840eda077703a080134005a0049006c81acc1a720d8f03b081aa400ae06cb03358173411fa0d71030d80f8c0eae043706fc824ea00af004d001680024003a00070132803641b1e06a90359801240d460097041f81e84059a026901308097c0e9e076d039c81d0411d6000503af80c4402e601c504de803fc01a6073b01958258c0d620795035781d140eba00f1011181d8c03b602b1003781b1c00ae0d4b01b380ff2009b001d004b821040f4200070166809a404ce0265013081d3c0eda073903a08002411d60005023680ebc09d600dd03af8363c0622040903a48065c0e8a032b042b801340eba0d39007f8332c0202022303b081e540135) (ReplayFast.packedGroup 3 0x8cb03b0806c41a19008f83af80024000a073903b681ddc0e820677004781d74062e0307017d81d2c0236076103b1821040b9a0c928047c07f40ebe0677010280024084e0525000281d3c0e820057008d80a540dce030b017f804dc0ec207630045c15e40ad6006f84548348200af075f03a781d040f420841043081d2c026e030b017f815e40ad60d6a8003c1b4c00020751000380c34040a0141022d81d72000f06ef000081d44045601c1000481aa40f06000503a781ce40eda0007020d80f740812035101ed81d2c0e9207bb0016809fc050a076103ab8146c0a5e04ff03748015c18260b19014d81d640ec60659056c818140c6e084d045682904092e08d903fa8017606ae0978802bc00140012))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x70047800240ebe0427029281aa40f0606d300028024404c20267051d801b40e76067f042f8215402a2074b0049c065c0e890091841e821040002075103ae805ac181e) (ReplayFast.packedGroup 0 0x4bc30c4179a0759026d81d4c0eae0c3f03aa401b60002075103ae8089c0f66))))
def a22 : List (Nat × Nat) := [(0,0x7083240c2013), (3,0x7082d40f206101c00d4052013), (9,0xbc81d007803801a80c8048014), (14,0x4001fa0f4070835416207c), (21,0x8803c015c09004001c40dc05001f00f407203001780a4040011), (22,0x3e010007903a01a00b003c01c00d4048013), (31,0x10007c83d01b00b803c01dc0ae037), (35,0xb803c01980790248104060013), (36,0x2e00e106883301220790248104060013), (38,0x7e83d01d80e105f82f017607c), (42,0x3f41e80ec070837417e0bc04f024811407c), (43,0x10007883601700b505882040f006102c00a4040013), (46,0x6c035c16a0a004f8264110018), (54,0xf007082d416206101c00d4052013), (55,0x1fe0fd07c83c41cc0e406102d414407c), (69,0xff07e83e41e20e906102d414407c), (71,0x7082d410207803080d4052013), (72,0x5c01f20f007082d41620800340184060013), (73,0x4d816c0ae02080e0052013), (75,0x5201f20e106c03581a20c805a82c014009904882200d00500248060026010)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1808 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1808 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1808 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1808 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1808 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1808 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1808 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1808 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1808 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1808 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1808 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1808 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1808 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1808 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1808 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1808 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1808 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1808 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1808 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1808 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1808 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1808 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1808 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1808 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1808 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1808 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1808 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1808 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1808 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1808 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1808 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1808 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1808 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1808 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1808 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1808 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1808 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1808 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1808 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1808 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1808 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1808 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1808 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1808 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1808 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1808 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1808 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1808 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1808 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1808 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1808 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1808 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1808 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1808 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1808 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1808 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1808 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1808 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1808 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1808 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1808 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1808 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1808 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1808 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1808 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1808 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1808 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1808 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1808 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1808 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1808 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1808 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1808 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1808 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1808 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1808 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1808 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<1808 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<1808 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<1808 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<1808 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<1808 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<1808 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<1808 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<1808 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<1808 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<1808 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<1808 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<1808 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<1808 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<1808 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<1808 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<1808 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<1808 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<1808 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<1808 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<1808 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<1808 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<1808 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<1808 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<1808 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<1808 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<1808 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<1808 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<1808 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<1808 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<1808 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<1808 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<1808 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<1808 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<1808 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<1808 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<1808 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<1808 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<1808 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<1808 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<1808 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<1808 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<1808 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<1808 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg120 : ∀ i : Fin 64, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<1808 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg121 : ∀ i : Fin 64, outRef (7744+i.val)%2≠0 → outRef (7744+i.val)/2<1808 ∧ newAt (outRef (7744+i.val)/2)=(7744+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg122 : ∀ i : Fin 64, outRef (7808+i.val)%2≠0 → outRef (7808+i.val)/2<1808 ∧ newAt (outRef (7808+i.val)/2)=(7808+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg123 : ∀ i : Fin 64, outRef (7872+i.val)%2≠0 → outRef (7872+i.val)/2<1808 ∧ newAt (outRef (7872+i.val)/2)=(7872+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg124 : ∀ i : Fin 64, outRef (7936+i.val)%2≠0 → outRef (7936+i.val)/2<1808 ∧ newAt (outRef (7936+i.val)/2)=(7936+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg125 : ∀ i : Fin 64, outRef (8000+i.val)%2≠0 → outRef (8000+i.val)/2<1808 ∧ newAt (outRef (8000+i.val)/2)=(8000+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg126 : ∀ i : Fin 64, outRef (8064+i.val)%2≠0 → outRef (8064+i.val)/2<1808 ∧ newAt (outRef (8064+i.val)/2)=(8064+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg127 : ∀ i : Fin 64, outRef (8128+i.val)%2≠0 → outRef (8128+i.val)/2<1808 ∧ newAt (outRef (8128+i.val)/2)=(8128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg128 : ∀ i : Fin 64, outRef (8192+i.val)%2≠0 → outRef (8192+i.val)/2<1808 ∧ newAt (outRef (8192+i.val)/2)=(8192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg129 : ∀ i : Fin 64, outRef (8256+i.val)%2≠0 → outRef (8256+i.val)/2<1808 ∧ newAt (outRef (8256+i.val)/2)=(8256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg130 : ∀ i : Fin 64, outRef (8320+i.val)%2≠0 → outRef (8320+i.val)/2<1808 ∧ newAt (outRef (8320+i.val)/2)=(8320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg131 : ∀ i : Fin 64, outRef (8384+i.val)%2≠0 → outRef (8384+i.val)/2<1808 ∧ newAt (outRef (8384+i.val)/2)=(8384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg132 : ∀ i : Fin 64, outRef (8448+i.val)%2≠0 → outRef (8448+i.val)/2<1808 ∧ newAt (outRef (8448+i.val)/2)=(8448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg133 : ∀ i : Fin 64, outRef (8512+i.val)%2≠0 → outRef (8512+i.val)/2<1808 ∧ newAt (outRef (8512+i.val)/2)=(8512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg134 : ∀ i : Fin 64, outRef (8576+i.val)%2≠0 → outRef (8576+i.val)/2<1808 ∧ newAt (outRef (8576+i.val)/2)=(8576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg135 : ∀ i : Fin 64, outRef (8640+i.val)%2≠0 → outRef (8640+i.val)/2<1808 ∧ newAt (outRef (8640+i.val)/2)=(8640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg136 : ∀ i : Fin 64, outRef (8704+i.val)%2≠0 → outRef (8704+i.val)/2<1808 ∧ newAt (outRef (8704+i.val)/2)=(8704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg137 : ∀ i : Fin 64, outRef (8768+i.val)%2≠0 → outRef (8768+i.val)/2<1808 ∧ newAt (outRef (8768+i.val)/2)=(8768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg138 : ∀ i : Fin 64, outRef (8832+i.val)%2≠0 → outRef (8832+i.val)/2<1808 ∧ newAt (outRef (8832+i.val)/2)=(8832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg139 : ∀ i : Fin 64, outRef (8896+i.val)%2≠0 → outRef (8896+i.val)/2<1808 ∧ newAt (outRef (8896+i.val)/2)=(8896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg140 : ∀ i : Fin 64, outRef (8960+i.val)%2≠0 → outRef (8960+i.val)/2<1808 ∧ newAt (outRef (8960+i.val)/2)=(8960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg141 : ∀ i : Fin 64, outRef (9024+i.val)%2≠0 → outRef (9024+i.val)/2<1808 ∧ newAt (outRef (9024+i.val)/2)=(9024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg142 : ∀ i : Fin 64, outRef (9088+i.val)%2≠0 → outRef (9088+i.val)/2<1808 ∧ newAt (outRef (9088+i.val)/2)=(9088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg143 : ∀ i : Fin 64, outRef (9152+i.val)%2≠0 → outRef (9152+i.val)/2<1808 ∧ newAt (outRef (9152+i.val)/2)=(9152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg144 : ∀ i : Fin 64, outRef (9216+i.val)%2≠0 → outRef (9216+i.val)/2<1808 ∧ newAt (outRef (9216+i.val)/2)=(9216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg145 : ∀ i : Fin 64, outRef (9280+i.val)%2≠0 → outRef (9280+i.val)/2<1808 ∧ newAt (outRef (9280+i.val)/2)=(9280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg146 : ∀ i : Fin 64, outRef (9344+i.val)%2≠0 → outRef (9344+i.val)/2<1808 ∧ newAt (outRef (9344+i.val)/2)=(9344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg147 : ∀ i : Fin 64, outRef (9408+i.val)%2≠0 → outRef (9408+i.val)/2<1808 ∧ newAt (outRef (9408+i.val)/2)=(9408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg148 : ∀ i : Fin 64, outRef (9472+i.val)%2≠0 → outRef (9472+i.val)/2<1808 ∧ newAt (outRef (9472+i.val)/2)=(9472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg149 : ∀ i : Fin 64, outRef (9536+i.val)%2≠0 → outRef (9536+i.val)/2<1808 ∧ newAt (outRef (9536+i.val)/2)=(9536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg150 : ∀ i : Fin 64, outRef (9600+i.val)%2≠0 → outRef (9600+i.val)/2<1808 ∧ newAt (outRef (9600+i.val)/2)=(9600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg151 : ∀ i : Fin 64, outRef (9664+i.val)%2≠0 → outRef (9664+i.val)/2<1808 ∧ newAt (outRef (9664+i.val)/2)=(9664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg152 : ∀ i : Fin 64, outRef (9728+i.val)%2≠0 → outRef (9728+i.val)/2<1808 ∧ newAt (outRef (9728+i.val)/2)=(9728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg153 : ∀ i : Fin 64, outRef (9792+i.val)%2≠0 → outRef (9792+i.val)/2<1808 ∧ newAt (outRef (9792+i.val)/2)=(9792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg154 : ∀ i : Fin 64, outRef (9856+i.val)%2≠0 → outRef (9856+i.val)/2<1808 ∧ newAt (outRef (9856+i.val)/2)=(9856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg155 : ∀ i : Fin 64, outRef (9920+i.val)%2≠0 → outRef (9920+i.val)/2<1808 ∧ newAt (outRef (9920+i.val)/2)=(9920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg156 : ∀ i : Fin 64, outRef (9984+i.val)%2≠0 → outRef (9984+i.val)/2<1808 ∧ newAt (outRef (9984+i.val)/2)=(9984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg157 : ∀ i : Fin 64, outRef (10048+i.val)%2≠0 → outRef (10048+i.val)/2<1808 ∧ newAt (outRef (10048+i.val)/2)=(10048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg158 : ∀ i : Fin 64, outRef (10112+i.val)%2≠0 → outRef (10112+i.val)/2<1808 ∧ newAt (outRef (10112+i.val)/2)=(10112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg159 : ∀ i : Fin 64, outRef (10176+i.val)%2≠0 → outRef (10176+i.val)/2<1808 ∧ newAt (outRef (10176+i.val)/2)=(10176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg160 : ∀ i : Fin 64, outRef (10240+i.val)%2≠0 → outRef (10240+i.val)/2<1808 ∧ newAt (outRef (10240+i.val)/2)=(10240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg161 : ∀ i : Fin 64, outRef (10304+i.val)%2≠0 → outRef (10304+i.val)/2<1808 ∧ newAt (outRef (10304+i.val)/2)=(10304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg162 : ∀ i : Fin 64, outRef (10368+i.val)%2≠0 → outRef (10368+i.val)/2<1808 ∧ newAt (outRef (10368+i.val)/2)=(10368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg163 : ∀ i : Fin 64, outRef (10432+i.val)%2≠0 → outRef (10432+i.val)/2<1808 ∧ newAt (outRef (10432+i.val)/2)=(10432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg164 : ∀ i : Fin 64, outRef (10496+i.val)%2≠0 → outRef (10496+i.val)/2<1808 ∧ newAt (outRef (10496+i.val)/2)=(10496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg165 : ∀ i : Fin 64, outRef (10560+i.val)%2≠0 → outRef (10560+i.val)/2<1808 ∧ newAt (outRef (10560+i.val)/2)=(10560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg166 : ∀ i : Fin 64, outRef (10624+i.val)%2≠0 → outRef (10624+i.val)/2<1808 ∧ newAt (outRef (10624+i.val)/2)=(10624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg167 : ∀ i : Fin 64, outRef (10688+i.val)%2≠0 → outRef (10688+i.val)/2<1808 ∧ newAt (outRef (10688+i.val)/2)=(10688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg168 : ∀ i : Fin 64, outRef (10752+i.val)%2≠0 → outRef (10752+i.val)/2<1808 ∧ newAt (outRef (10752+i.val)/2)=(10752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg169 : ∀ i : Fin 64, outRef (10816+i.val)%2≠0 → outRef (10816+i.val)/2<1808 ∧ newAt (outRef (10816+i.val)/2)=(10816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg170 : ∀ i : Fin 64, outRef (10880+i.val)%2≠0 → outRef (10880+i.val)/2<1808 ∧ newAt (outRef (10880+i.val)/2)=(10880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg171 : ∀ i : Fin 64, outRef (10944+i.val)%2≠0 → outRef (10944+i.val)/2<1808 ∧ newAt (outRef (10944+i.val)/2)=(10944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg172 : ∀ i : Fin 64, outRef (11008+i.val)%2≠0 → outRef (11008+i.val)/2<1808 ∧ newAt (outRef (11008+i.val)/2)=(11008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg173 : ∀ i : Fin 64, outRef (11072+i.val)%2≠0 → outRef (11072+i.val)/2<1808 ∧ newAt (outRef (11072+i.val)/2)=(11072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg174 : ∀ i : Fin 64, outRef (11136+i.val)%2≠0 → outRef (11136+i.val)/2<1808 ∧ newAt (outRef (11136+i.val)/2)=(11136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg175 : ∀ i : Fin 64, outRef (11200+i.val)%2≠0 → outRef (11200+i.val)/2<1808 ∧ newAt (outRef (11200+i.val)/2)=(11200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg176 : ∀ i : Fin 64, outRef (11264+i.val)%2≠0 → outRef (11264+i.val)/2<1808 ∧ newAt (outRef (11264+i.val)/2)=(11264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg177 : ∀ i : Fin 64, outRef (11328+i.val)%2≠0 → outRef (11328+i.val)/2<1808 ∧ newAt (outRef (11328+i.val)/2)=(11328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg178 : ∀ i : Fin 64, outRef (11392+i.val)%2≠0 → outRef (11392+i.val)/2<1808 ∧ newAt (outRef (11392+i.val)/2)=(11392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg179 : ∀ i : Fin 64, outRef (11456+i.val)%2≠0 → outRef (11456+i.val)/2<1808 ∧ newAt (outRef (11456+i.val)/2)=(11456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg180 : ∀ i : Fin 64, outRef (11520+i.val)%2≠0 → outRef (11520+i.val)/2<1808 ∧ newAt (outRef (11520+i.val)/2)=(11520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg181 : ∀ i : Fin 64, outRef (11584+i.val)%2≠0 → outRef (11584+i.val)/2<1808 ∧ newAt (outRef (11584+i.val)/2)=(11584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg182 : ∀ i : Fin 64, outRef (11648+i.val)%2≠0 → outRef (11648+i.val)/2<1808 ∧ newAt (outRef (11648+i.val)/2)=(11648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg183 : ∀ i : Fin 64, outRef (11712+i.val)%2≠0 → outRef (11712+i.val)/2<1808 ∧ newAt (outRef (11712+i.val)/2)=(11712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg184 : ∀ i : Fin 64, outRef (11776+i.val)%2≠0 → outRef (11776+i.val)/2<1808 ∧ newAt (outRef (11776+i.val)/2)=(11776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg185 : ∀ i : Fin 64, outRef (11840+i.val)%2≠0 → outRef (11840+i.val)/2<1808 ∧ newAt (outRef (11840+i.val)/2)=(11840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg186 : ∀ i : Fin 64, outRef (11904+i.val)%2≠0 → outRef (11904+i.val)/2<1808 ∧ newAt (outRef (11904+i.val)/2)=(11904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg187 : ∀ i : Fin 64, outRef (11968+i.val)%2≠0 → outRef (11968+i.val)/2<1808 ∧ newAt (outRef (11968+i.val)/2)=(11968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg188 : ∀ i : Fin 64, outRef (12032+i.val)%2≠0 → outRef (12032+i.val)/2<1808 ∧ newAt (outRef (12032+i.val)/2)=(12032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg189 : ∀ i : Fin 64, outRef (12096+i.val)%2≠0 → outRef (12096+i.val)/2<1808 ∧ newAt (outRef (12096+i.val)/2)=(12096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg190 : ∀ i : Fin 64, outRef (12160+i.val)%2≠0 → outRef (12160+i.val)/2<1808 ∧ newAt (outRef (12160+i.val)/2)=(12160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg191 : ∀ i : Fin 64, outRef (12224+i.val)%2≠0 → outRef (12224+i.val)/2<1808 ∧ newAt (outRef (12224+i.val)/2)=(12224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg192 : ∀ i : Fin 64, outRef (12288+i.val)%2≠0 → outRef (12288+i.val)/2<1808 ∧ newAt (outRef (12288+i.val)/2)=(12288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg193 : ∀ i : Fin 24, outRef (12352+i.val)%2≠0 → outRef (12352+i.val)/2<1808 ∧ newAt (outRef (12352+i.val)/2)=(12352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<12376) : outRef i%2≠0 → outRef i/2<1808 ∧ newAt (outRef i/2)=i := by
  by_cases he0_97 : i<6208
  · by_cases he0_48 : i<3072
    · by_cases he0_24 : i<1536
      · by_cases he0_12 : i<768
        · by_cases he0_6 : i<384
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
            · by_cases he3_4 : i<256
              · have h := routePg3 ⟨i-192,by omega⟩
                rw [show 192+(i-192)=i by omega] at h
                exact h
              · by_cases he4_5 : i<320
                · have h := routePg4 ⟨i-256,by omega⟩
                  rw [show 256+(i-256)=i by omega] at h
                  exact h
                · have h := routePg5 ⟨i-320,by omega⟩
                  rw [show 320+(i-320)=i by omega] at h
                  exact h
          · by_cases he6_9 : i<576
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
            · by_cases he9_10 : i<640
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
        · by_cases he12_18 : i<1152
          · by_cases he12_15 : i<960
            · by_cases he12_13 : i<832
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
          · by_cases he18_21 : i<1344
            · by_cases he18_19 : i<1216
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
      · by_cases he24_36 : i<2304
        · by_cases he24_30 : i<1920
          · by_cases he24_27 : i<1728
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
            · by_cases he27_28 : i<1792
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
          · by_cases he30_33 : i<2112
            · by_cases he30_31 : i<1984
              · have h := routePg30 ⟨i-1920,by omega⟩
                rw [show 1920+(i-1920)=i by omega] at h
                exact h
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
              · by_cases he34_35 : i<2240
                · have h := routePg34 ⟨i-2176,by omega⟩
                  rw [show 2176+(i-2176)=i by omega] at h
                  exact h
                · have h := routePg35 ⟨i-2240,by omega⟩
                  rw [show 2240+(i-2240)=i by omega] at h
                  exact h
        · by_cases he36_42 : i<2688
          · by_cases he36_39 : i<2496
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
            · by_cases he39_40 : i<2560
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
          · by_cases he42_45 : i<2880
            · by_cases he42_43 : i<2752
              · have h := routePg42 ⟨i-2688,by omega⟩
                rw [show 2688+(i-2688)=i by omega] at h
                exact h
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
    · by_cases he48_72 : i<4608
      · by_cases he48_60 : i<3840
        · by_cases he48_54 : i<3456
          · by_cases he48_51 : i<3264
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
          · by_cases he54_57 : i<3648
            · by_cases he54_55 : i<3520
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
            · by_cases he57_58 : i<3712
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
        · by_cases he60_66 : i<4224
          · by_cases he60_63 : i<4032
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
            · by_cases he63_64 : i<4096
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
          · by_cases he66_69 : i<4416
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
            · by_cases he69_70 : i<4480
              · have h := routePg69 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
              · by_cases he70_71 : i<4544
                · have h := routePg70 ⟨i-4480,by omega⟩
                  rw [show 4480+(i-4480)=i by omega] at h
                  exact h
                · have h := routePg71 ⟨i-4544,by omega⟩
                  rw [show 4544+(i-4544)=i by omega] at h
                  exact h
      · by_cases he72_84 : i<5376
        · by_cases he72_78 : i<4992
          · by_cases he72_75 : i<4800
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
          · by_cases he78_81 : i<5184
            · by_cases he78_79 : i<5056
              · have h := routePg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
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
              · by_cases he82_83 : i<5312
                · have h := routePg82 ⟨i-5248,by omega⟩
                  rw [show 5248+(i-5248)=i by omega] at h
                  exact h
                · have h := routePg83 ⟨i-5312,by omega⟩
                  rw [show 5312+(i-5312)=i by omega] at h
                  exact h
        · by_cases he84_90 : i<5760
          · by_cases he84_87 : i<5568
            · by_cases he84_85 : i<5440
              · have h := routePg84 ⟨i-5376,by omega⟩
                rw [show 5376+(i-5376)=i by omega] at h
                exact h
              · by_cases he85_86 : i<5504
                · have h := routePg85 ⟨i-5440,by omega⟩
                  rw [show 5440+(i-5440)=i by omega] at h
                  exact h
                · have h := routePg86 ⟨i-5504,by omega⟩
                  rw [show 5504+(i-5504)=i by omega] at h
                  exact h
            · by_cases he87_88 : i<5632
              · have h := routePg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
              · by_cases he88_89 : i<5696
                · have h := routePg88 ⟨i-5632,by omega⟩
                  rw [show 5632+(i-5632)=i by omega] at h
                  exact h
                · have h := routePg89 ⟨i-5696,by omega⟩
                  rw [show 5696+(i-5696)=i by omega] at h
                  exact h
          · by_cases he90_93 : i<5952
            · by_cases he90_91 : i<5824
              · have h := routePg90 ⟨i-5760,by omega⟩
                rw [show 5760+(i-5760)=i by omega] at h
                exact h
              · by_cases he91_92 : i<5888
                · have h := routePg91 ⟨i-5824,by omega⟩
                  rw [show 5824+(i-5824)=i by omega] at h
                  exact h
                · have h := routePg92 ⟨i-5888,by omega⟩
                  rw [show 5888+(i-5888)=i by omega] at h
                  exact h
            · by_cases he93_95 : i<6080
              · by_cases he93_94 : i<6016
                · have h := routePg93 ⟨i-5952,by omega⟩
                  rw [show 5952+(i-5952)=i by omega] at h
                  exact h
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
  · by_cases he97_145 : i<9280
    · by_cases he97_121 : i<7744
      · by_cases he97_109 : i<6976
        · by_cases he97_103 : i<6592
          · by_cases he97_100 : i<6400
            · by_cases he97_98 : i<6272
              · have h := routePg97 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
              · by_cases he98_99 : i<6336
                · have h := routePg98 ⟨i-6272,by omega⟩
                  rw [show 6272+(i-6272)=i by omega] at h
                  exact h
                · have h := routePg99 ⟨i-6336,by omega⟩
                  rw [show 6336+(i-6336)=i by omega] at h
                  exact h
            · by_cases he100_101 : i<6464
              · have h := routePg100 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
              · by_cases he101_102 : i<6528
                · have h := routePg101 ⟨i-6464,by omega⟩
                  rw [show 6464+(i-6464)=i by omega] at h
                  exact h
                · have h := routePg102 ⟨i-6528,by omega⟩
                  rw [show 6528+(i-6528)=i by omega] at h
                  exact h
          · by_cases he103_106 : i<6784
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
            · by_cases he106_107 : i<6848
              · have h := routePg106 ⟨i-6784,by omega⟩
                rw [show 6784+(i-6784)=i by omega] at h
                exact h
              · by_cases he107_108 : i<6912
                · have h := routePg107 ⟨i-6848,by omega⟩
                  rw [show 6848+(i-6848)=i by omega] at h
                  exact h
                · have h := routePg108 ⟨i-6912,by omega⟩
                  rw [show 6912+(i-6912)=i by omega] at h
                  exact h
        · by_cases he109_115 : i<7360
          · by_cases he109_112 : i<7168
            · by_cases he109_110 : i<7040
              · have h := routePg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h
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
          · by_cases he115_118 : i<7552
            · by_cases he115_116 : i<7424
              · have h := routePg115 ⟨i-7360,by omega⟩
                rw [show 7360+(i-7360)=i by omega] at h
                exact h
              · by_cases he116_117 : i<7488
                · have h := routePg116 ⟨i-7424,by omega⟩
                  rw [show 7424+(i-7424)=i by omega] at h
                  exact h
                · have h := routePg117 ⟨i-7488,by omega⟩
                  rw [show 7488+(i-7488)=i by omega] at h
                  exact h
            · by_cases he118_119 : i<7616
              · have h := routePg118 ⟨i-7552,by omega⟩
                rw [show 7552+(i-7552)=i by omega] at h
                exact h
              · by_cases he119_120 : i<7680
                · have h := routePg119 ⟨i-7616,by omega⟩
                  rw [show 7616+(i-7616)=i by omega] at h
                  exact h
                · have h := routePg120 ⟨i-7680,by omega⟩
                  rw [show 7680+(i-7680)=i by omega] at h
                  exact h
      · by_cases he121_133 : i<8512
        · by_cases he121_127 : i<8128
          · by_cases he121_124 : i<7936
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
            · by_cases he124_125 : i<8000
              · have h := routePg124 ⟨i-7936,by omega⟩
                rw [show 7936+(i-7936)=i by omega] at h
                exact h
              · by_cases he125_126 : i<8064
                · have h := routePg125 ⟨i-8000,by omega⟩
                  rw [show 8000+(i-8000)=i by omega] at h
                  exact h
                · have h := routePg126 ⟨i-8064,by omega⟩
                  rw [show 8064+(i-8064)=i by omega] at h
                  exact h
          · by_cases he127_130 : i<8320
            · by_cases he127_128 : i<8192
              · have h := routePg127 ⟨i-8128,by omega⟩
                rw [show 8128+(i-8128)=i by omega] at h
                exact h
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
        · by_cases he133_139 : i<8896
          · by_cases he133_136 : i<8704
            · by_cases he133_134 : i<8576
              · have h := routePg133 ⟨i-8512,by omega⟩
                rw [show 8512+(i-8512)=i by omega] at h
                exact h
              · by_cases he134_135 : i<8640
                · have h := routePg134 ⟨i-8576,by omega⟩
                  rw [show 8576+(i-8576)=i by omega] at h
                  exact h
                · have h := routePg135 ⟨i-8640,by omega⟩
                  rw [show 8640+(i-8640)=i by omega] at h
                  exact h
            · by_cases he136_137 : i<8768
              · have h := routePg136 ⟨i-8704,by omega⟩
                rw [show 8704+(i-8704)=i by omega] at h
                exact h
              · by_cases he137_138 : i<8832
                · have h := routePg137 ⟨i-8768,by omega⟩
                  rw [show 8768+(i-8768)=i by omega] at h
                  exact h
                · have h := routePg138 ⟨i-8832,by omega⟩
                  rw [show 8832+(i-8832)=i by omega] at h
                  exact h
          · by_cases he139_142 : i<9088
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
            · by_cases he142_143 : i<9152
              · have h := routePg142 ⟨i-9088,by omega⟩
                rw [show 9088+(i-9088)=i by omega] at h
                exact h
              · by_cases he143_144 : i<9216
                · have h := routePg143 ⟨i-9152,by omega⟩
                  rw [show 9152+(i-9152)=i by omega] at h
                  exact h
                · have h := routePg144 ⟨i-9216,by omega⟩
                  rw [show 9216+(i-9216)=i by omega] at h
                  exact h
    · by_cases he145_169 : i<10816
      · by_cases he145_157 : i<10048
        · by_cases he145_151 : i<9664
          · by_cases he145_148 : i<9472
            · by_cases he145_146 : i<9344
              · have h := routePg145 ⟨i-9280,by omega⟩
                rw [show 9280+(i-9280)=i by omega] at h
                exact h
              · by_cases he146_147 : i<9408
                · have h := routePg146 ⟨i-9344,by omega⟩
                  rw [show 9344+(i-9344)=i by omega] at h
                  exact h
                · have h := routePg147 ⟨i-9408,by omega⟩
                  rw [show 9408+(i-9408)=i by omega] at h
                  exact h
            · by_cases he148_149 : i<9536
              · have h := routePg148 ⟨i-9472,by omega⟩
                rw [show 9472+(i-9472)=i by omega] at h
                exact h
              · by_cases he149_150 : i<9600
                · have h := routePg149 ⟨i-9536,by omega⟩
                  rw [show 9536+(i-9536)=i by omega] at h
                  exact h
                · have h := routePg150 ⟨i-9600,by omega⟩
                  rw [show 9600+(i-9600)=i by omega] at h
                  exact h
          · by_cases he151_154 : i<9856
            · by_cases he151_152 : i<9728
              · have h := routePg151 ⟨i-9664,by omega⟩
                rw [show 9664+(i-9664)=i by omega] at h
                exact h
              · by_cases he152_153 : i<9792
                · have h := routePg152 ⟨i-9728,by omega⟩
                  rw [show 9728+(i-9728)=i by omega] at h
                  exact h
                · have h := routePg153 ⟨i-9792,by omega⟩
                  rw [show 9792+(i-9792)=i by omega] at h
                  exact h
            · by_cases he154_155 : i<9920
              · have h := routePg154 ⟨i-9856,by omega⟩
                rw [show 9856+(i-9856)=i by omega] at h
                exact h
              · by_cases he155_156 : i<9984
                · have h := routePg155 ⟨i-9920,by omega⟩
                  rw [show 9920+(i-9920)=i by omega] at h
                  exact h
                · have h := routePg156 ⟨i-9984,by omega⟩
                  rw [show 9984+(i-9984)=i by omega] at h
                  exact h
        · by_cases he157_163 : i<10432
          · by_cases he157_160 : i<10240
            · by_cases he157_158 : i<10112
              · have h := routePg157 ⟨i-10048,by omega⟩
                rw [show 10048+(i-10048)=i by omega] at h
                exact h
              · by_cases he158_159 : i<10176
                · have h := routePg158 ⟨i-10112,by omega⟩
                  rw [show 10112+(i-10112)=i by omega] at h
                  exact h
                · have h := routePg159 ⟨i-10176,by omega⟩
                  rw [show 10176+(i-10176)=i by omega] at h
                  exact h
            · by_cases he160_161 : i<10304
              · have h := routePg160 ⟨i-10240,by omega⟩
                rw [show 10240+(i-10240)=i by omega] at h
                exact h
              · by_cases he161_162 : i<10368
                · have h := routePg161 ⟨i-10304,by omega⟩
                  rw [show 10304+(i-10304)=i by omega] at h
                  exact h
                · have h := routePg162 ⟨i-10368,by omega⟩
                  rw [show 10368+(i-10368)=i by omega] at h
                  exact h
          · by_cases he163_166 : i<10624
            · by_cases he163_164 : i<10496
              · have h := routePg163 ⟨i-10432,by omega⟩
                rw [show 10432+(i-10432)=i by omega] at h
                exact h
              · by_cases he164_165 : i<10560
                · have h := routePg164 ⟨i-10496,by omega⟩
                  rw [show 10496+(i-10496)=i by omega] at h
                  exact h
                · have h := routePg165 ⟨i-10560,by omega⟩
                  rw [show 10560+(i-10560)=i by omega] at h
                  exact h
            · by_cases he166_167 : i<10688
              · have h := routePg166 ⟨i-10624,by omega⟩
                rw [show 10624+(i-10624)=i by omega] at h
                exact h
              · by_cases he167_168 : i<10752
                · have h := routePg167 ⟨i-10688,by omega⟩
                  rw [show 10688+(i-10688)=i by omega] at h
                  exact h
                · have h := routePg168 ⟨i-10752,by omega⟩
                  rw [show 10752+(i-10752)=i by omega] at h
                  exact h
      · by_cases he169_181 : i<11584
        · by_cases he169_175 : i<11200
          · by_cases he169_172 : i<11008
            · by_cases he169_170 : i<10880
              · have h := routePg169 ⟨i-10816,by omega⟩
                rw [show 10816+(i-10816)=i by omega] at h
                exact h
              · by_cases he170_171 : i<10944
                · have h := routePg170 ⟨i-10880,by omega⟩
                  rw [show 10880+(i-10880)=i by omega] at h
                  exact h
                · have h := routePg171 ⟨i-10944,by omega⟩
                  rw [show 10944+(i-10944)=i by omega] at h
                  exact h
            · by_cases he172_173 : i<11072
              · have h := routePg172 ⟨i-11008,by omega⟩
                rw [show 11008+(i-11008)=i by omega] at h
                exact h
              · by_cases he173_174 : i<11136
                · have h := routePg173 ⟨i-11072,by omega⟩
                  rw [show 11072+(i-11072)=i by omega] at h
                  exact h
                · have h := routePg174 ⟨i-11136,by omega⟩
                  rw [show 11136+(i-11136)=i by omega] at h
                  exact h
          · by_cases he175_178 : i<11392
            · by_cases he175_176 : i<11264
              · have h := routePg175 ⟨i-11200,by omega⟩
                rw [show 11200+(i-11200)=i by omega] at h
                exact h
              · by_cases he176_177 : i<11328
                · have h := routePg176 ⟨i-11264,by omega⟩
                  rw [show 11264+(i-11264)=i by omega] at h
                  exact h
                · have h := routePg177 ⟨i-11328,by omega⟩
                  rw [show 11328+(i-11328)=i by omega] at h
                  exact h
            · by_cases he178_179 : i<11456
              · have h := routePg178 ⟨i-11392,by omega⟩
                rw [show 11392+(i-11392)=i by omega] at h
                exact h
              · by_cases he179_180 : i<11520
                · have h := routePg179 ⟨i-11456,by omega⟩
                  rw [show 11456+(i-11456)=i by omega] at h
                  exact h
                · have h := routePg180 ⟨i-11520,by omega⟩
                  rw [show 11520+(i-11520)=i by omega] at h
                  exact h
        · by_cases he181_187 : i<11968
          · by_cases he181_184 : i<11776
            · by_cases he181_182 : i<11648
              · have h := routePg181 ⟨i-11584,by omega⟩
                rw [show 11584+(i-11584)=i by omega] at h
                exact h
              · by_cases he182_183 : i<11712
                · have h := routePg182 ⟨i-11648,by omega⟩
                  rw [show 11648+(i-11648)=i by omega] at h
                  exact h
                · have h := routePg183 ⟨i-11712,by omega⟩
                  rw [show 11712+(i-11712)=i by omega] at h
                  exact h
            · by_cases he184_185 : i<11840
              · have h := routePg184 ⟨i-11776,by omega⟩
                rw [show 11776+(i-11776)=i by omega] at h
                exact h
              · by_cases he185_186 : i<11904
                · have h := routePg185 ⟨i-11840,by omega⟩
                  rw [show 11840+(i-11840)=i by omega] at h
                  exact h
                · have h := routePg186 ⟨i-11904,by omega⟩
                  rw [show 11904+(i-11904)=i by omega] at h
                  exact h
          · by_cases he187_190 : i<12160
            · by_cases he187_188 : i<12032
              · have h := routePg187 ⟨i-11968,by omega⟩
                rw [show 11968+(i-11968)=i by omega] at h
                exact h
              · by_cases he188_189 : i<12096
                · have h := routePg188 ⟨i-12032,by omega⟩
                  rw [show 12032+(i-12032)=i by omega] at h
                  exact h
                · have h := routePg189 ⟨i-12096,by omega⟩
                  rw [show 12096+(i-12096)=i by omega] at h
                  exact h
            · by_cases he190_192 : i<12288
              · by_cases he190_191 : i<12224
                · have h := routePg190 ⟨i-12160,by omega⟩
                  rw [show 12160+(i-12160)=i by omega] at h
                  exact h
                · have h := routePg191 ⟨i-12224,by omega⟩
                  rw [show 12224+(i-12224)=i by omega] at h
                  exact h
              · by_cases he192_193 : i<12352
                · have h := routePg192 ⟨i-12288,by omega⟩
                  rw [show 12288+(i-12288)=i by omega] at h
                  exact h
                · have h := routePg193 ⟨i-12352,by omega⟩
                  rw [show 12352+(i-12352)=i by omega] at h
                  exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<12376 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<12376 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<12376 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<12376 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<12376 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<12376 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<12376 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<12376 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<12376 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<12376 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<12376 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<12376 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<12376 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<12376 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<12376 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<12376 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<12376 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<12376 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<12376 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<12376 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<12376 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<12376 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<12376 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<12376 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<12376 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<12376 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<12376 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<12376 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 16, newAt (1792+i.val)<12376 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1808) : newAt i<12376 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_14 : i<896
  · by_cases he0_7 : i<448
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
      · by_cases he3_5 : i<320
        · by_cases he3_4 : i<256
          · have h := newPg3 ⟨i-192,by omega⟩
            rw [show 192+(i-192)=i by omega] at h
            exact h
          · have h := newPg4 ⟨i-256,by omega⟩
            rw [show 256+(i-256)=i by omega] at h
            exact h
        · by_cases he5_6 : i<384
          · have h := newPg5 ⟨i-320,by omega⟩
            rw [show 320+(i-320)=i by omega] at h
            exact h
          · have h := newPg6 ⟨i-384,by omega⟩
            rw [show 384+(i-384)=i by omega] at h
            exact h
    · by_cases he7_10 : i<640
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
          · have h := newPg13 ⟨i-832,by omega⟩
            rw [show 832+(i-832)=i by omega] at h
            exact h
  · by_cases he14_21 : i<1344
    · by_cases he14_17 : i<1088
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
      · by_cases he17_19 : i<1216
        · by_cases he17_18 : i<1152
          · have h := newPg17 ⟨i-1088,by omega⟩
            rw [show 1088+(i-1088)=i by omega] at h
            exact h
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
    · by_cases he21_25 : i<1600
      · by_cases he21_23 : i<1472
        · by_cases he21_22 : i<1408
          · have h := newPg21 ⟨i-1344,by omega⟩
            rw [show 1344+(i-1344)=i by omega] at h
            exact h
          · have h := newPg22 ⟨i-1408,by omega⟩
            rw [show 1408+(i-1408)=i by omega] at h
            exact h
        · by_cases he23_24 : i<1536
          · have h := newPg23 ⟨i-1472,by omega⟩
            rw [show 1472+(i-1472)=i by omega] at h
            exact h
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
      · by_cases he25_27 : i<1728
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
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
