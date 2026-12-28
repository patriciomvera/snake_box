import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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

namespace C6CarryV4
open Replay ReplayFast
def refAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0xbc85d80b602401180880420e107e03ec1d20e8072038c1c40540288140118089043807803801b00c806002e01500a004c02404f007803401800a004801c00c00500200cc05c029010004400401f00e806802c010007002c010003a1ea35ac1709c9ce18d4002000 else 0x1db18ecc7214f1da98dade60c01e683081880c307c83e01e20f51f1da0896607a25891dc8ec09d23790648340651fc0fc87dc3ed02f8f980500270130096d6569a05d02ec17816805f02f41b40ddb4006b83480780d786b03561a60d282501261850bf81740b817a) else (if page < 3 then 0x351c900d271e0341c7405a02c01580aae9d6842750a4c52028f28c89a84d22683378a285122663450a30a2a2670c8190038e1c624011fc36663e31e87148fd6f40b498e82fc3f71fb05f0c706370be8fd6d066583269908c7814532605482a23b81db9904c7e150 else 0xef2344e9b6f7477a3951b816a0c223903067260c01c951b618246c9c8d19c1814669c89197751b43a33c28c8cc4652326e716f6b4f22a0fae0c50631c5418e0c80650324220817086843020c71f0820424210103ba85a18e8c74004002a8e820a739e0298e76727)) else (if page < 6 then (if page < 5 then 0x39911848c076c2442bec95c7692439d609089ce3ababbd5dc4ab4e55e7ee776f9b50a96079e7161e98f407a23d21fe905d4aa4112085d4ad109bc1d68eb93989be4dea6a85808da15f9f045427c046c0af91ae7bfbcf5be130e1910c9878d27a1e03aa0734ea68d2 else 0x3462bd9258bae349a4e95f0690496adf95ea673470237cce28e333923791c48dd470e00118a645324190cc966443239928c8c6495b32d2cb30818298965102a81452d15a0a58a562b39fa95e85852c2201d00c52e578abc0b068055249594fd0a48be8de82df445c) else (if page < 7 then 0xb7edaf1b460cb65483341a00cf660da31a48d1d04182d5a3e0b468f3431a0cd056825a2d9accce025b3400deccf65d01ad972cb801900c406002fc00dfcafa77a2b7e1a7cd406a33511b3d356b4a363ae50d946cc5a32e4ef05755b451a00cfc68e57e1a4525e92e else 0x7a70f5c7b042b21510a5e24cd7786bc3c6d636a1b48cc9b0a35071f0d3dc7632d6b535a46c43611b03a7465ee331a638c9c62d67beb5e96dfe1970cc867033621175888403f02046fa8809be81f568a344efe96fe0b585b42e016f664da34294de56f2378ef897a3))) else (if page < 12 then (if page < 10 then (if page < 9 then 0x8201a71d5e6977573e89d4afff755396ccece4933a3921cb267572c391dcaa65132a1938cae6503299958c9e65232ada409ec6076d29734c0cfda3029731b425f92e43640bf0f516c7be78c02d9b3003e69b34d8e7a4e1fb0b97017cb91988ca4d6269dfdae00f53 else 0x8531e31a6b0a48519cb8e60cea397b3a613f09ec165faaf7375eb49c2c615b0a88511bf0e1aca1386328215870b64fc29e14a70a64f428614109dc4060e2ff17c9bd4ddbee8b703352bb58d4c6a93541a9cdd46e43739b84dd26e27ebc051d64698753ba99d56ea4) else (if page < 11 then 0x4d12685de10de86cc36e1b50ff887a5a9d8096975fa5a222098475f3ae619498175dc3d91d28e6475a3a11dc8ea473a3b51d88d346ab8311a8e0b855b82a1550a986fc3710ae8a76dda15914cdba42ac37514adb945122861848a4451c320e667793c734dcf1ad36 else 0x56cac8df72b1458d2c8163eb22589c61d642fb78662c7a2d6a9e54cbdc553af6655e3dc1538ab08b4aaee18af6d55c3db30429b5501a85de56a1679542c142af29857c2bb1a78c4c506267105879c3160f30157fbbeedf32f5b77aba4dc1ed8499f76ba6913409a3)) else (if page < 14 then (if page < 13 then 0xbd8dd36e176b181b2e91746ba25d0ae81788bcb5e02f45784bc38c5638b18f87bb85402d71ab8b5c65a616eeb785c4c02a1f715d5c2c57238eb8780443e62b78e1c63626f10787ac31e0fb0197fdbef5f36f5f74bb84acd5f96b3a59cacd9670b377ef3f9ad2f186 else 0x4348ea47323891bc8da46b234919c8ca46204e91848be45d22d91648ae455229914489c07803b01d00e407003701b00d4069831bb25a657debec62fb18d8e507883db216116c6863bc1f635ac7f842c4f99050888a0c6ab1d78e3c6462170f9840c075ffefc17cf) else (if page < 15 then 0x92cc9608ad32098fc90a48324091fca2048c24712409304942499634a3e51d2929484b1258728d975067834222a970889a5b52d6938cb302e32cb92b495658f2c592a059247d23d91e48ee56329306883481a60d40a1050654a13f94c04fa52b294929493a4dd26a else 0x96f4d6ccdb39f9654ca66512c89cf4e7659332795e1998cb865b330197ccca66432d1978cc666232c9974cc337c9bc9414a0c50c2839424a106329914a726ad35594fcc726d246823611a88d64e927313966b12789a9c9d87b43db1ee0f748b4459995115e648452)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0x47ba3f51e48fc47b23ed1e28fa47aa3e6871437a1b509a5147b33dd9ed11752b04609ce0e6d27c92fcfea4bd3f892ecfde48d245922490cd586af37d1bc65fe6f537a4decddf2f997c4eda5f53769bacbda7852fc9bc4dde5ee6889d14b825bf35d9ae4b767433a0 else 0x5b54e196dd4259bfadc6903382a10ce166fcb73a4bce12847381a3f2b8d5d2ae4572acd147ca4452128fd480a41996cccd58b330995d1d13729a5982510260741e980d07687f302a1f50725a691248ca44d22c91548a265133a993974a6725828f447f23cd1f08f0) else (if page < 19 then 0x942b50a50751ba79d3ad95acaf93133d64c14ec92549264912479e7afe17fcbfc5fdafe97f2c889ebb2519153da64852aa7acc925efd14d7cabdea2c4f117c3454a2b2e427734439dbd11a771442a22d106888b7c9d2cea27473ab9d24e9e7553a69d4acf16ceb75 else 0x983d4f1e0530aab4cc16a6f53677d4c35e0930cabe4c1aa73538ab35596a6b57dabd4b51d2ee8f749bb29daaec7767bb3a5db52aab03b265e557b7684bbeacee2e71338a9cfd2cf969555aa7b53a6ae354daaad576ab4aea56b2b3a77d47a9d54e967eb3f99fed3f)) else (if page < 22 then (if page < 21 then 0xad9cebe7653ac9daceba7633b49d6cec2766fee7f53fca716fed7fc4e45fe338aaa1ce22a8138dad8d4fdfd8ff79c84e26a8538fae5d506b5d53ead6d725f28f8d7c8be426db373ad3bd19e86f407a0cce266f5b099ad3fab3cedd76cbb71df8f069873be2610eff else 0xb064fce16b0b985a42e217f0b385bc2fa17b0b285b42f21770ba9e841ba0d706a834c1a211b3dd9f042427bd3e1aebc0de07105c9e6d6020bd5ce82fcf3a0b13caac1c16eb9f57f82ed78ab035cd806403605f0329df55b206b3bfab7d6d6ad756eada40cebc356d) else (if page < 23 then 0xac4447e8b9129a315182c670fca25511e899449a27d12e89144eab851361e943aa1e558e877562b0a5586c2761286a434e19f0d087443ae1dd42a87543b68530f3a17d526a8d618aa4586a82d419a99d062a65611a0bd4c6c2160f9ff5002a09503b074ffea0560d else 0xa59d77ac451838c145fe3255d4a4fd296bab61cae9d9162c715e8afc5c22e9178a4345ce2ef485a43d6de2fb48baddd226b73479a3e56ae8f75aab0bd1eab53616b0ad18e26d13489844ce2651318a3451e2951508a4453229f46aac9d65621910789051768bf461))) else (if page < 28 then (if page < 26 then (if page < 25 then 0xa6f580a9c160490e53729bf225a70d816c814e2b2ac7ee3f51f98fc47de40d5fa905d7eebfb63ba61c77e3bd1dd8edc772bd7637af658da37f1ce8e8c74e97f5e4af347363a14c2af3d8d234f1a58d246863471a28d7c6c29591b18dad2b63714b0aedd2ba963624 else 0x8b2d8fac7310eb0ec35ac01070afc40fabd1013aeb5721f2d5ac7863b7eaf2e99ab25551abd519681539d8034cc5d6529e92947d523d1b537745148e506e80273a9e89ac8a2046e1f04bd44a21a394603631df8f6c7ee40721f91090ed3664354daa6ed8064374db) else (if page < 27 then 0x4a6252d2949494a4251d28c9454a2250928293149824950e083841b20c90608283f71f50f9e7c63e216c8a544b824e124091a44f20690047083651b20d5465032218d0bb459a2cc1610ae856c2b415389c83e211c089844acdb217b3647fecbd1e3b2e46a630b647 else 0x1de245e62e3cb2858914488243121090448023f12788d446623212708b82c719e0b0c4b42c10650afafd82b0a3c0ab244657e16628544e60f504c7b9bad5c6ce3571a334d994c7c63a31cd8e2c65630316d806aff537a9a54cc9894bc25b52d69644b0a55d2a294e)) else (if page < 30 then (if page < 29 then 0x51a28b548aa2c515a44121e90e486a42d21490948224692048ff8fb1c463b47108d01c3e25e70e8361c25f24f4474ab8b1ab53f46542ff4e04ae85219c012307ba282140ca0450128013fc9fc4fa28713d09e44f02868f2479119f1e3c4b878d0661e2afdc77ca3d else 0xca11c673ed938358e7cb3e192ac9611b73d791d0d164702e51d78cec67225912b89541920c7062830be29f12f887c3be15e76f3a79cbcddaa4d506a7b535a98ca5652469994713565141b593af455faafd17e6bf25f82fad7d4be75ffaf99476a3a51ca8e146ca35) else (if page < 31 then 0x90b678f4d5a69cf069a34cf9ded32e9933ada62d30e74b4bfa5e87ee72b4b7a5ad2ae95349f9bdd2740f7493a48cdcc04b3679b2cd83f4b47ba3bcd0e8d9dbda32d18e8b7459a27d136887441979cbc2e4742da15cb0e83d37595bd05269b40ba04ca4651ce73943 else (if page < 32 then 0xd5b6ad7567ab2d58eabf55daadcc2e613306c97d536a97549972cb8e5c16fba9cd4dea6b52fa96d4aea4b523a90d46ea33517a88d43ea1b509a83d4164db26ba7f344e4c74fba7c33769e74f1924c918ecf4e5a71c8ce460297915c8b69b410b914026e9b33cda6b else 0x35b79e5d6d67935b39e1d6be76f5ab155ceceb4f5a59cdd6867321eb9c6ce2e7135970c7ce0e702183ac5d626b0b369ac17fdeaff57dabdd5deaeb573ab7))))))
  (v >>> (13*(i%64))) &&& 8191
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then 0xdb86d00621830bd85cc2e4beb431a2e8e481d121b26f270a08943ace09b6c8bb043828012809104282080fc07703a01c00d6055024010c08003501980b80560270113788f62426056815001a0a304b02200f204a02280e006001fbb6d29acbb5d8bad5aaadb3434 else 0x2079ba0db81772071b5a3e20de21910d10b6c2b3dc8350e6d2af93c478d490fe729498ad8580d3003b491a511e64dd1a613765b35910288838413206102d3628bc396c7640021953ff1365a60aeb9251cba5160d005ab2f9a342e57f1d7317d81cd0de00d80681b9) else (if page < 3 then 0x249f3008e7c30231f00f3879a3cc1e5dc647df68ab425648437538a70d4971d15f30a4149c72c57430d142e9c28ea9c2042221027c93dc3f46fc37d08309e933e9a09b7837a45f22e86e8db46d70dd916917b1746481c50dd616964306202fe41f20b1c40e0a178 else 0xa3c4cd1d1e57593fb2b14ce19a0e632943827d30df1f3d4c61c052d1f1932a1bf4c81f153161e2999265852298e4c4a61b7809b34e432d63b75d32b1ca5806f09d06b1632564a6b686864d0d419b2634c696227b32c507498364ce2ca4a5e5312998c9049d4d07d4)) else (if page < 6 then (if page < 5 then 0x14a32b4b0e2962c8ce00b2699c616859d7da7b62d378801c3e2026005a95daff605cb02a03058b4e03a641d058d9f08301969384067d63019c589a4110126320d73ca03a8652a5b193a2305ee88a4e58c513928727f14cd98605b00e990f59d2aef005bf859760c8 else 0xf1002e0982cca007069a1d9337ae38681a1e6df38f2cd8db6c9e36eacd1900b3263f260453898f547263190898d54631fd516c7dad1c3b8532c37876ccec01f1eb80f9582b8d3aa5762925cc6733b0f7883c41e2043451fa02de20924165fc411d607003569aa116) else (if page < 7 then 0xf1078820040d9719caabc40ae6743065d0dcaea397b41bc40e983ed02cc253330f106f5e6850a1ddf86a00421a106c4e929acd1b6e9b741b9cdcd5f13a441c8a4ca210ba4e2cc09742af855dc42c07f4d2c1a201b641b1f09b8000ae4d734e30bbd99ace9d7ca569 else 0x573a21c3b0460abd95bd32e0c768c5720e575052fed1f5652bd3534af3e74a0c29998695feb47b99fc0c441a886f107883c4133d26d8a627bfe207cc7883c400569c4d1068f86e44ccb42933de204dc26a5331e20f1006afc411919d33e5d359344691f883c41e20))) else (if page < 12 then (if page < 10 then (if page < 9 then 0xa0590b5604b1658996bcb300ff9f03417c400ba189f880e54164f107883c40f498403cf62d0f4783f4591e8d07d8b0ef8f7beafc586ac2a5004292621620986d0bc34f881d06caf2ba28b6903e209d651dbc41e20f100743c4056d2f67881364db5a3ca9abc40c2e else 0x919a0d1cdf22f9161f40fa4e223e8b88644521ff101e4e679370f104bba4e32389149e54f56ddb3d4b7664da7a86ec48d24607a76ebc89e44921e2629c94e4cd1f13cf880331e20399788032c1a7ae71ca17c9e20f104bf08564d726b15915d31de0d195ccad7472) else (if page < 11 then 0x3788001016837c9cc15e6cbc0627880012727a39f88185f3437fef88017f5cbf102945f70fb39133ede4ed2257db49a24cc9924ca3d51326f53935bd4a4cf265a3d2f5161c7154379c7fc4124df101c80e794802177880b4eb10f102f8d92e82141b39c506ae70 else 0xf1078823d5e20f107883c41e20058c75ce53173a3a2c65dfa56a5864771667e200ca2c2cad800c84b8318f6be202cc8314f251065602b6a116ad98454ba55b10899734b8c9a3e20f10130bc41e2039d03e49a01620eff883c40e920b67883c41e20f10002bc41e20)) else (if page < 14 then (if page < 13 then 0xf107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c40738f107883c41e20f107883c41e20f101363c41e20a484da3c402e6f107883c41e20f107883c41e20f107883c41e20 else 0xf10521686742ba14d08a84141da0c505a827e20a07d0067fb3fb9f9cfc67dd3ec9f4cf967bd42ca11d0668073fe9facfbe7c9e2065c7883c40d21f107883c41e20f1002dbc41e20f107881779e20f1078823bfe20f1051ffc41e20f107883c41e20f1078826c7e20) else (if page < 15 then 0xf107883c41e20f1055f29eb4f2a777883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c401f9f107883c41e20f1053b7c40f75a4d4fd27e5497a4acfc031d48ea45d21bc41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e20 else 0xac8d63fc414b2a9d560e937509a845262aff57da4cd41a8ef48fa4653da9e759facbd2269e158aac0d2229de2acf107883c41e20f107883c40865f107883c4085df10788179be20f107883c41e20695491fc41e20f107883c41e20f102dfbc41e20f107883c41e20)))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then 0xaf45272bc964ca4f5912bbf62ba4ed89ebbd622b12f883c41e20f107883c41e20f107883c41e20b10d87e8055e3a0057767ff5dbae95747c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e20ae8573eb334b5a5a54f6a794b1 else 0xf107883c41e20f107883c41e20f102f241dfe20f107883c411ecf107883c40bc4f107883c41e20f107883c41e20f107883c41e20f107883c41e20b53596ad494dab235366c0f4d7b0358c3c41e20f107883c41e20f107883c41e20f1078829b162fb025246d6d49f) else (if page < 19 then 0xf107883c41e201df7883c41e2074d7883c41e20bf1dd62f4d7e1f107883c41e20f107883c41e20f107883c41e20f107883c407cef107883c41e20f10788175de20f103246db16d7b6b5612cd3580b59560acd1e20b53d99ed4b626b2e588ed53624b2df881929e20 else 0xf1078823cbe20f107883c41e20f107883c41e20f107883c41e20f107883c41e20f10476bc41e20f107883c401b0f107883c41e20f104ae3c411ddf107883c40bd55e54adfc41e20f107883c41e20f107883c41e20f1032ffc41e20f107883c41e20f107883c41e20)) else (if page < 22 then (if page < 21 then 0x3eb5756db5816c09603af51757bf2dd66f4fe20f107883c41e20f107883c41e20f101ce7c41009f107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c412b4f107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e20 else 0xb7d5be70295e6b7c604701f5cab6ed75edb983caeb5b6f03d81bf107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41190f107883c400e3f107883c41e20f1021c3c40ca0) else (if page < 23 then 0xf107883c41e20f107883c401adb2fdeab0a565ebd4e14309d76af106057c4176cc1fe04eed7839c1bd8a2c5575df107883c41e20391f883c41e20f102303c41e20f107883c41e20f107882c5375cc1ddd6f071836aff5806e53600b946076bff727c0d6062bcb5e7 else 0xf107883c41e20f107883c41e2095b7883c41e20f107882907e205bf9337c41e20f10788287be20f107883c41e20f107883c41bf1df36f6b7a7bf3df5efb77e1660bd5f883c41e204b0f8801e1e20f107883c40871f107883c41e20f104acfc41e20f107883c41e20))) else (if page < 28 then (if page < 26 then (if page < 25 then 0xf107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c40165f107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c40d2cf107883c407d5 else 0xf107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e2095ca94bc41e20f107883c41e20) else (if page < 27 then 0xf107883c41e20f107883c41e20f1078837d1e20f107883c41e20f107883c41e20f101333c41e20f107881a4a89e658a647c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e206917883c41e20f107883c41e20f107883c41e20 else 0xf107883c41e20f107883c41e20f107883c41e203c07883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e20f101ee3c411cdf107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c408679c5165bc41bf2f106fbbc41e20)) else (if page < 30 then (if page < 29 then 0xf107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e20 else 0xf107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c40b25f107883c41e20f107883c41e20f107883c41e20f107883c41e20) else (if page < 31 then 0xf107881a5fe20f102f33c40b2a8527880359e20f1006a4349e20f10040fc41e20f10788044fe20f107881357e20f107882503e20f107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e20 else (if page < 32 then 0xf107883c41e20f107882579e20f107883c41e20f102fbbc41e206647883c41e20f107883c40722f107881631e20f107883c41e200fa7883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e20f107883c41e20f104927c409c4 else 0xf104e2270fe2016f4aee575e200e778828ea717f107883c41e2065b4ad595ccb00947883c41e20064f883c407574def883c4075ff107883c41e20f107883c41e20f107883c40166f107883c41e20f1025c7c41e20))))))
  (v >>> (13*(i%64))) &&& 8191
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 16 then (if page < 8 then (if page < 4 then (if page < 2 then (if page < 1 then (0x13405a011006da01d0088036d008803400b2c03600b001d601b005800f600f005800f600d005800e100c80440131202900c8026480a403200989014804401324052011004c48064022009920190088026900c804401348064012005a4022009002e4022009002d2019004801e9008802400f06043011804c016007002000f1c04e007001c700b801c0073805c00e0038e00f003800e7007801c0077007801c0071c012007001ce009003800ee009003800fc012007001c101080440120050018008002c501280140071402a005001ca015002800e2803400a003a803400a0038a009002800e5004801400750048014007a009002800f0c106043001d1820c04600393041804c0070e083003800e14106005001c08084022009002800c004001c1810c00e00383011801c00706013003800e0c016007001c1810c00a00383011801400706013002800e0c016005001c1801c00a003acb38b14d6a0a,0xad50aa70a7a0a4d0a1f09f209c6099a096d093e091008e108b308840856082907fc07cf07a30776074906e506b70689065c062e060105d505a7057a054e052304bf049104630436040803dc03ae03810355032a02fb02cc029d026e023f01db01ac017d014e011f00f000c1009200630034002c0026001e0017000f000a00020000) else (0x9b00f806c0273605b00e806e6c07601d00dcd807403600b9b00e806c0273601f00e806e321118c026007002000c80580280088c02600b0038010006402c0148c02600b003800c80580280088c02600b0038010006402c0088c02600b0038010006402800899010806401364042019004d900c805401364032017004d900c805c02b17081db825c06e0178b02580ac01e00c005c0240069702b80dc02f2e03700c805eb80dc032017dc032017003ee01f00c805fa815406a0159502a80d402b5406a015002d501a807402b2a05500c80565406a01900ad501a806402ba806402a005d403a01900ad300d804c0079806c026003d805c026003d805402600388841e2210588024006002000880380180088802400a002000880380180088802400a003000880380180088802400a0030010004401c00c8802400a0030010004401c0088802400a003001000440180088402200d004c201100780261e103a204f008803e100f804401f0e047013805c01e007802800d1e04f008803e3c05e011007cf017804401f3c03e011007de01f008803e7804401e007bc02200f003d6823405a00d9a02d00e8036680b401a005b403a00d002c680b402200d,0xdc80d990d6a0d3b0d0c0cdd0cae0c980c340bd00b6c0b080aa40a750a470a1909eb09bd09a70978091408e508b60888085b082e080007d107a307750746071706e906bc068f06610634060805dc05c605b0054c04e80484042003bc0358032b02fe02e802ba028d022901fa01cb019d016f0142011400e700b8008a005c002f0000)) else (if page < 3 then (0x19405a025002e501a80b404ba80b404a005ca02d0148096d014809400ba80b4052025c6033011800f180ac046003c6027011800f1809404600390846e421039002800c00400108078038018a1030808402342041010804708104042011c2041010806684042019008e1010806402304042019008e1020808403b8404201d008c1010807402308074032011c2041010807f0808403e011c202100f8066100f80640231e04f017807c02000f805801d7c07e01f00ddf00f806c01ff807c03600fbe01f00d805ff00f806c02ff00d805c01f7c04201f00dfe02100f806e100f806c01f0807c0360178e84463809c02e00f004001d00a0032e80f403a01bba01d00d8036e8074036015f403a01b00af4036015006dd0108074037e808403a01b8403a01b006c201d00d805636103db04d816c0377609b01d806e7c13601f00dce826c03a01b8d016807401e00e006c02400a9b02d80ec0373605b00d802e6c07601b005cd816c0360139b01d806c0273605b00f806e6c07601f00dcd807c03600b,0xbf50bc70b990b6c0b3e0b110ae40ab60a880a5a0a2c0a160a00099c096d093e091008e208b308850857082907fb07cd07a007720744071606e906850657062905fc05ce05a105750547051a04ed04c004aa0446041803ea03bc038f03630335030802db02ae02980269023a020b01dc01780149011a00eb00bc008d005e002f0000) else (0x15e02f015803ebc07e02f015d780bc056027968447b415a06d016de82b407a02db105680c405b2c03600f006002d01500900195a06d0168036b40da03d016d680f405a00dad03680b404b5a02d0128036b407a02d012d681b406202dad01880b401b5a03d01880b6b406202d012d681b405a02bad01680ac01b5a03d01680aeb405a02b012d680c405a02b95846e56103ad05580b40572a05501a807402e0158088015ac07602d015eb01780b4057d80bc05a02b94846652111948417a4152069014f103480c40532803400e006002901300900112805400e006002901300900112805401a007003001480980492805401a006002901300900112805401a007002901300900112805401a007003001480980112805401a00700300148090011520690148026a40d2039014d480e4052009d20390148026a4052025004e901c80a404bc80a404a009a9014809c013a4052027004d202701280264e11b93840f4819c052027e406e029013c9814c06601b00b804e0220036e02f013801f380dc052027dc052027003e701780a404f780a404e007dc05e029013d6829405a025,0xcf10cc20c930c640c4e0c1f0bf00bc10b5d0b2e0aff0ad00aa10a720a430a1409e509b609870958092908fa08cb089c08860870084107dd07af07810754073e0728071206e306b5065105ed0589052504c1045d03f903ca039b036c033e030f02e102b402850257022a021401fe01d001a3013f011200e400b70089005c002f0000))) else (if page < 6 then (if page < 5 then (0x9b02d80ec03e01c00dc0640269b02d80ec03e01c00dc0640169b02d80ec03e01c00dc04c016b703b80dc04fdc06e02700bdb81dc07e037ee03f01b805fb80fc06e027fc06e02700bf701b80cc04fb80cc04e017ee03f01b80cff01b80cc04f6e03f01c80dfb80fc072037fc07203700bfe03901b80ce6a1299a84666a1119a8417c81d40720359a02d007803801a80c80480149a02d00e803c01c00d40640249a02d00e803c01c00d40640149a02d00e803801a80c80480149a02d00e803c01a80c80480149a02d00e803c01c00d4048014ea0350128057a80f406a015b501e80e406bd406a03300afa03501980566611b99840f901b80d40673205901c807403401980880253205901c80740360198088025cc076037019f301b80d4067d80dc06a033810388104063c406202d008f102080c405b0406202d008f101880b4053880b40520118203101680a7880c405e02dc405e02d008c101880bc05b880bc05a0299784a65e111ef05781bc05f2e03700f806002f015009801d2e05701b806002f015009801d5e06f017803ebc0de03f017d780fc05e00faf03780bc04f5e02f013803ebc07e02f013d781bc05e02b,0xd800d1c0cb80c540c250bf70bc80b9a0b6c0b3f0b110ae40ab60a890a5a0a2c09ff09d209bc09a60990097a094c08e80884082007bc075806f406c606980669063b060e05f805e205b5055104ed04bf049104640435040703d903ab037d0350032202f402c70299026c02560240021101ad0149011a00eb00bc008d005e002f0000) else (0x7e037017807ff80fc076037fc076037017df81fc08203ffe04101f807ff810407e02ffe04101f80de080fc06e01f8203f01b80bff810407e03b8203f01d80dfe80f405a01dbd01e80d405bf407a035016fa0350168077e810407a02d8203d0168076080f406a02dfa03d01d80b7d01d80d405b0407a03b016cec26f3a05d01e807c03c01d80c8055ec07602b00dfb01d80cc037d80cc05601bf603f01d806ff01d80ac037f80ec06601bf603d01d806fd01d80cc037f80f407601bf905c81e4073820b902080e6e40f203900cdc81e4072029f20390148067c8104072019b902080e4053e4082039014dc81e4072035f203901a8067901a80a4033e408203901ac101c80d403304072035014dc81e4072037b901c80dc033e407203700cdc80e406e029f203901b80a7901b80a40337204101c80dfc81040720378203901b8066080e406e029f203901b80d7901b80d4033c80dc06a0298203901b80d66e12f9b84a66e1119b01d807c03801b80c804c016,0xb8b0b5e0b300b030ad40aa60a780a4a0a1c09ee09c0099209640935090708da08ac087e0850082207f507c707b1074d071f06f106c406960669063c060e05e105b405850556052704f804ca049c046d043f041003e203b503870359032b02fc02cd029f02700242021501e601b8018a015c012e010100d400a60090007a00640000)) else (if page < 7 then (0xa4844692107f206902c81269006802c01400920460220022900c803401600a00490230112900c803401400920460220022900c803401600a00490230022900c803401600a0049022002348164092045a3840f3c18e04f023df02b813c08f4606301980ac048023810800d9c09e047003e3815c09e047ae04f023801f3815c09e047c702b812408f8e04f024811f3813c092047ae04f024811e8a103cd062813408b740aa04d022d1018806402a012008a04200262815409a045aa04d02280172815409a045c5026812408b34092045002e5026812408b5409a049022e3029810c0078c096043001e3023810c0078c08a043001d0426f4109ad0425f41094d0422340040010407c03c01c00c004140060010407c03c01c00c004140060020008203e01e00c004140060020008203e01c00c004182081020808704102041018e08204082039c102080e40438208102080f70408203d010e0810407e021c102080fc0738204101f80f67e1219f846e7e1039f02f80fc04001f80e805c01e9f02f80fc03f01d00d805c01efe03f017807efc0fe03f01bff01f80dc03f7e03f01b80bff80fc06e02f,0xd300d1a0d040cd60c720c0e0baa0b460ae20ab40a9e0a6f0a4109dd09af09800952092408f508c60898086a0854082507f7079307640736070806d906ab067d064f062105f305c505970581056b0555053f052904c5046103fd0399036a033b030c02dd02ae027f0250022101f201dc01c601b0014c00e800ba008b005d002e0000) else (0x3081740b2055aa03500e805c02a8148088014aa03500e805c02c0154088014ba0550228056c815408a015aa0530228057a81640aa053b20550298116c815c0aa053e605702a814f440e2051008e881840a2011e2061028804788144092011e20610288127440a204d008e881c40a204de20510268047881840a204da204d02480478814409a049c20510268127440a204f008f1028813c023840a204f008f1030814409f4409e049008e8814409e04da204f02680478814409e04dc205102781368813c09a049a784be9e129a784469c06e02f014009e04a023003a9c0ce037014009e04a023003a9c0ce03701780a004f025003a9c0ce03701780a004f023003b3c0be04f007e781bc0be04fde05f027803ef813c08e00fcf027812c01f9e05f027812ef813c09600fde05f027812e7812c08e00fde04f025811ef813c096047a684d69a111a601b00b8050026812808800ca603300d8050026812808800ca603300d805c028013409400ca603300d805c028013408800ccd026812c08b4b081d2819406a02d013809604200565813c09a04bd604f026812ed813c09a04ba484b692129,0xd1e0cf00c8c0c280bfa0bcc0b9e0b700b420b140ae60ab70a880a5a0a2c09fe09cf09a009720944091608e808ba088b085d082f080107d307a407760748071a06ec06d606c006aa064605e2057e051a04eb04bc048e04600431040203d403a60378034a031c030602f0028c022801c401600131011b00b70088005a002c00160000)))) else (if page < 12 then (if page < 10 then (if page < 9 then (0x1be07f030817ff81840be01fdf030817c09f840be04f00fff030817c09ffc0c205f02be102f815c09ffc0c205f02de102f816c09fba07d02e8137e817409a01ddd02e815409b740aa04d00efd02e815409bba06102e81370817409a01dfa06102e8137081740aa04dc205d02d8137d816c09601bf605b029806ed814c09601bf605f02d806ef816c09601bbe05b029806fd81740b601bba05b025806ee816c0a601bbe05d02d806eb2103ac03600c005902b0150090018d903c8164033b207902c8127c8164092019d90308164033b20790308167c81840b2019c20590248067c81840b2049f205902a8066c8154092019f205902a8127081640aa019f206102c8157081640aa049d903c81640afe40b205700cf902c815c093840b205700cf903081640af840b2057024d902b8154093840b205702ad5c29f570a4d5c223840be05902bd581ac07602f01600ae04600b5581ac07602f015c0a404600b6b817c0ae017be05902b805eaa135aa8447c81d40b2055,0xb9d0b6e0b400b110ae30ab50a870a590a2b09fd09ce09a009710943091508e608b8088a085c082e080007d207a407760748071a06ec06be06900662064c05e805b9058a055c052d04fe04d004a204740446041803ea03bc038e03600331030302d502a70279024b021d01ef01d901c301ad017f011b00b70088005a0044002e0000) else (0xee06f033818f4819c0c6027d2067031811fb81a40ce063de069033818f2818c08a025ea0650318097a81940c6045d20650318097481940c6045ea069032818f681a40ca063b184fec6133b184aec611bb1840fcc1c6073031f5838c0d6063e7071819c0c7ca0e3032818ec407203501980c8063021008b8c0e6063011f181cc0c6043e3035818c047c606b031810f8c0e606b031f1819c0c6023e3033818c087c6073033818f8c0d6067031f181940c6023e3032818c087c6073032818f8c0d6065031f1819c0ca063b0853ec2141b084d6c212db084a6c211db08466c2111b002000c205e02e01600a0020b0038010006102f01700b0050b003800c205e02e01600a0020b0038010006102f01700a0020b0038010006102f01600a0020b0038010006102e01600a0020e10408184043c206102c8087840c205d010e102e8164043c206102f80870817c0b202181030817c0b30206102f81777c0fe05f027ff02f813c03fbe05f02b813ff817c0ae04ffe05f02d813ef816c0ae04f,0xbdc0bae0b800b520b240af60ac80a9a0a6c0a3e0a1009e209b4099e09880972095c0946091708e808b9088a082607f707c80799076a073b070c06dd06ae067f0650062105f205c30594057e05680552053c0526051004fa04e40480041c03b8035402f0028c025d022e01ff01d101a201740145011600e700b9008a005c002e0000)) else (if page < 11 then (0x17007802000e206e03401400617007802000e206c0340140061e20710348147c4102071034f881c40da069f103881bc0d30207103781a7c40e206f036c081fc0e206fef037813c05fde07f037813ff81bc09e02fef03881bc09fc40de04f017f781fc0e206ffe07103780bff81c40de04fe206f033813ff81c40de067e206f03580bf881bc0d604ffe07103781afe81b409a02dda06502680b7e81b40ca02de206d02680b7e81c40da02de206d03280b7681ac09a02dfa06d03580b7881b40d602dd606302580afd81ac0c602bf606b031812f781ac0c602bde06b031812fd81bc0d6063da06b031812fd81b40d6063de06d035818fc41d2071034c081e40e2069e90348124053d207903480a7a40f2069024f90348124053d207103480a7a40e2069024f10348124053d207903881a7c81c40d2029f20710348127c81a40ca029e206903280a7c81c40d2065f206903380a7881a40ce029f2071034819ecc0e603b01b80d0067023009b3818c08e027ee067031809fb819c0c6047de067031809f7819c0c6047,0xc350bd10b6d0b3e0b0f0ae00ab10a820a530a2409f509c609980969093b090c08de08b008820854082607f807ca079c076e0740071206e406b60688065a062c05fe05d005a205740546051804ea04bc048e045f0430040103d203a303750346031702e902ba028c025e0230020201d401a60178014a00e600b8008a005c002e0000) else (0x17607b01f80ee072033015806dee07f03b80dfdc0fe07702bff03b815c06ffc0ee06701bfb81dc0e6037fe07703980dfdc0f207701bf903b815c06fee07f03c81dff81e40ee037fe07903b815ff81e40ee067f207703980dfe41ea07903afa81d40aa035ea06502a80d7d40fa07502afd03a815406bf40ea06502afa81e40ea035f503c81d40abe40ea05501af903a819406bea07d03c81d7e81e40ea035fa07903a8197e81d40e6055f207503980d7c81d40e6055b984eee40f203d01d80e807302900cb9818c0a6033f607303180cfd81cc0c6053ee07303180cfb81cc0c6053f6077039818fa81cc0c6033ea073031814fd81d40e6063ee075039818ee2167b88586e2157b88556e214fb88536e2149b88506e2137b884d6e212fb884b6e2129b8847ee2119b88446e2107b802000e206e03601a00a0030b803c010007103701b00d0050b803c010007103701b00d0030b803c00e206e03601a00a0030b803c010007103701b00a0030,0xb550af10ac20a930a650a370a0809da09ab097d094e092008f208c4089608670838080a07db07ad077f0750072106f306c506960668063a060c05de05b0059a0536050804da04ac047e0450042203f403c60398036a0354033e0328031202fc02e602d002ba02a4028e02780262024c02360220020a01f40190012c00c800640000))) else (if page < 14 then (if page < 13 then (0x5fc2537f08cdfc2237f082df81fc08003f81e80ec06e02f5f81fc08003f81e80ec06e01f5f81fc08003f81e80ec05e01f5f81fc08003f81e80dc05e01f5f81fc08003f81d80dc05e01f5f81fc07f03d01d80dc05e01f7f81fc0be03fff03f81bc07ffc0de05f01fff81fc0ee03ffe07b02f80fe040fe05f01fc081fc0f6077be85c6fa161be8536fa111be03f010007d03d01d00d805cbe03f010007d03d01b00b803cbe03f00fa07a03a01b00b803cbe03f010007d03a01b00b803cbd840ef40fa03e01ec0e406a02d00eaf40fa03f01ec0e406a02d00ebec0fe07b01dfd81fc0f605bfb03f81ec0d7f607f03d81cff81ec0e603bfb03e81ec0e7f607f03e81eff81f40f603bfe07d03d816ff81f40f606bfe07d03d81cef2171bc8586f2155bc853ef214dbc8526f2141bc84def2135bc84bef212dbc84a6f2119bc8446f008003c81d80e806802c00e2f00f804001e40ec0740340162f00f804001e40ec07403400e2f00f804001e40ec07402c00e2f00f803c81d80e806802c00e2f00f804001e40ec06802c00e2f00f804001e40e806802c00e3c81dc0d20598103c81dc0b377081c081fc0f2077,0xd4f0d390d230d0d0cf70c930c2f0bcb0b670b030a9f0a700a410a1309e409b6098709580942092c09160900089c083807d40770075a06f6069206630634060505d605a80579054a051c04ee04c00492047c04660450043a0424040e03f803e203cc03b603a0038a0374035e02fa0296023201ce016a010600a200740045002f0000) else (0x18c0a604b023811008700363829c10e083c704b821c1074e097043820f1c11e087041d3823c10e08397047821c1078e089043820e9c112087041cb822410e0838f044821c107880a404a023011008500262829410a083c504a82141074a095042820f1411a085041ca823410a083c504482141074a089042820e54112085041c6822410a083c20510248114086042020f0c10e083001d1821c10600393043820c00716087041800f0c10a083001d1821410600393042820c00716085041800e1c10a083001e0427f8108de042078008002040fc07c03c01800818008002040f80780380180081020710308106040f2061020c081e40e20418103c81c40c30207d03881860208103f81060208103f8186040fe061020c081fc0e20418103f81c40c30104081fc0f30207f03c8106040fe079030c081fc0f20718103f81f40830207f03e8186040fe07d038c081fc0fa079bf85e6fe171bf8586fe14fbf8536fe141bf84defe135bf84befe12d,0xb5d0b070ad80aa90a7a0a4b0a1c09ed09be098f0960093108db08ac087d084e081f07f007c107920763073406de06af06800651062205f305c40595056605370521050b04f50491042d03fe03cf03a003710342031202e202b302840255022501f601c701980169013a010b00dc00c600b0009a0084006e00580042002c00160000)) else (if page < 15 then (0x354132095042da826412a0859d04c825402baa09d04c8256d413a09904ae9826c126083b304d824c10736097049820e6c12a093041e802c01400910470230111600a0048823811808800868028012208e0460220021a00b004882381180880086802c01400910470230021a00b0050024411c0880086802c01400910460220021a20a104882374412208d044d0824411a089d1048823c1134209104782274412208f046d0824411e08d910478234113de0cf057823f3813c090047822810c00ece057027812008f045003b3c15e08f007e782bc13e08faf048823c01f9e0af048823ebc13e091047d7824411e087ed06682b411b9809c04802341140840066682b413a08dcd056823410b5a09d04682173415a091046d6827412208dad048823410b3608b041802f2c13608b041d5826c1160839b047822c1073608d045820fa41920a9044d08264122089a804c02401120860420023201300900448218108008c805402401120860420023201500980448218108008c904c822401352099044802724152099044d48244112009c9054824411332091044802724132091044d48264122089c904c822410b32091044821724132089043cc8244112087,0xde20db30d840d550d260cf70cc80c990c6a0c3b0be50b8f0b390ae30a8d0a3709e109b209830954092508f608c708980869083a07e4078e075f0730070106d206a30674064505ef05c0059105620533050404d504a604770448041903ea03bb038c033602e0028a0234020501d601a701780149011a00eb00bc008d005e002f0000) else (0xa104f826c11f4209f04d825f701780a004e825011801cdd05e8274137ba09d04d82377413a09b04ade82741360959d04d825411bba0a104e826ef414209d04dd0827413608da104e826c12bb40ba04f02701360920456d82ec13601bdb04d822c0377609b045806f6c13609300ddd826c12601bdb04f826c0377609f04d806e7c13608b00dcf826c12601bdb04e826c0377609d04d806e7413608b00dce826c12601b9f04e826c037c20d90508267041720a104cdc028013209604a0220031b00a004c825812808800c6c02e014009904b0250031b00b804c825812808800c6c02e014009904b0220031b00b8050026412808800c5c8284132019d9050826412b4209904a82276414209904bdc8284132097a104c825c1134209904b8257dc1ae0b704bdb0278130097049021802dac0b604f026012e09200b6b02d8130097049021802dac0b604f025c12408600b6b82dc12e017d704c825c02f6e09904b805f5c16e09904beb826412e087b704f826412f3e09904b821ed013809804a8248108014d404e026012a09204200535016809804a8248108014d405a027012a09204200535413a09500ada827412a015d505a827412b6a09904a80575416a09904acc825410a015,0xe300e010dd20d7c0d4d0d1e0cef0cc00c910c620c330c040bd50b7f0b500b210af20ac30a940a650a360a0709d809a9097a094b091c08ed08be088f083907e3078d073706e1068b065c062d05fe05cf05a005710542051304bd0467041103bb038c035d032e02ff02d002a10272021c01c60170011a00eb00bc008d005e002f0000))))) else (if page < 24 then (if page < 20 then (if page < 18 then (if page < 17 then (0x5e82b414a02ded05882b405b620ad04680b6f41620ad016d882b414a02ded05682ac05b5a0ab04680b6f415a0ab016d682ac14a02db105682ac05bd60bb05682afac15e0ad055dd82bc15a0abf907482e4153d00b805802a414c0a40445c02c01520a60520220051d00b805802a414c0a40147402c01520a60520220051720a904480a7a41720a9044f482a414e029e605b02b81500a7051009b9816c0a8053828810c026af054829c10fca0ad05282179416a0ad052da82b414a085e505682a414b5a0a90528216d415a0a9052f182cc146083e3055828c107c60a7051820f8c14a0a3041f0028413c09c04c0240041c00c00508278138090010708304142021c10508244043c20c1050824784142099010e08284132021e1060828413342099048808784142099048e08284132091e1060828413b820a104e82478414209d04ce0828413a099a104e8264123c20c1050827f0414209f048f0828413e099c1050827c1334209f04c82477817c0a004f825811c01edf05f827c137be09f04d823efc13e09b047ef827c136097bf04f826c12f3e09b04b823f7c14209f04ddf828413e09b,0xd1f0cf00cc10c920c630c340c050bd60ba70b780b490b1a0aeb0abc0a8d0a3709e1098b0935090608d708a8085207fc07cd079e076f0740071106e206b306840655062605f705a1054b051c04ed04be048f04600431040203d303a403750346031702e802b9028a025b022c01fd01ce01780149011a00eb00bc008d005e002f0000) else (0xc105c8264073f20c105c8267041720a901cfc83041720a9c105c82a4133820b905a80e7e41820b905ae082e416a099c105c82d4153f20b905b8266e416e0a904ce082e416e039f906082e416f820b905b8267041720b7054dc82dc16a099c105c82dc16b7c0b805b82c814c09601b7b02f81700b7059029806dec0b805b82c814c09601b7b02f816e0b2053025806dee0bf05b80def01700b50590290128034f405e02e016a0b205200d3d01780b805a82c8128034f405c02d41640a404a00d3d01780b50590290128034f405e02e016a0a404a00d3d416a0a504afa82f416a095b905a825406bea0b50598256d41660a504afa83cc16a0b3f205d02d81660a204900cbc01800b105702a0120030f105882b4123e20c105882b7041620ad048f882c415a0a9b105682a4123820b105682a7c41620af056d882bc15a091c105882bc15b620af05682a7b817c0b005782a814c08ebe05802bc1540a604700bbb817c0b005782a814c02eee05802bc1540a604700bbb817c0b005782a811c02eee05f02c015e0a604700bbb817c0af055029811c02eef057823c05fde0bf05780befc15e08f017f782fc15e08fef05882bc05fd80bc05802b41540a40467682b411a02ded05e82b405b7a0ad04680b7b415a0a5016d6829411a02d,0xecc0e9d0e6e0e3f0e100de10db20d830d540d250cf60cc70c980c690c3a0c0b0bdc0bad0b570b010aab0a550a2609d0097a092408ce0878082207f307c4079507660737070806b2065c062d05fe05cf05a005710542051304e404b50486043003da0384032e02d80282022c01fd01ce019f0170014100eb00bc008d005e002f0000)) else (if page < 19 then (0x35c19e0c7043eb832418e047d7064831c10fae0cf064831fa41ca0c9062e883341920c5e4066032018a0c20420113901a80cc0628308108044e5064831410baa0c90628117341920c5042ea83341920c5e3069830c107c60cb061820f8c18e0c3041f1831418608380030417c0bc05c02c0141820be05e02e01600a00204001820be05e02e016004080030417c0bc05c02800810006082f81780b00500102000c105f02e01600a00204001820bc05c02c0140040c105c82840830106082e41430106082fc083820bf0508106020c105f82870417e0b9020c041820bf05ce082fc1720a1c105f82f4083fe0bf05780fefc1760b7057ff830417e03fc105f82bc07ffe0c105f82bf0417e0af04fe082fc16e03fc105f82dc15f820bf05d82bff01800bd05d02d013803cfd05e82b413bfa0bd05a82b6f416a0ad04efe830417a0adc105e82b413b820bd05a82b7f417a0bb056de82ec16a0adc105e82ec15bf40be05e02ec1640aa01d7d82ec15609bfb05d82cc137760b3055826fec17e0bb04ddf82ec15609bbf05d82cc137f60bd05d826ef41760b304ddf82f417609bf805c82d81680a804c00e2e415209901cfc8304172039,0xd9e0d6f0d400d110ce20cb30c840c2e0bd80ba90b7a0b4b0b1c0aed0abe0a8f0a600a0909b3095c090508ae0857080007d107a107710742071206e306b306840655062605f705c80599056a053b050c04dd04ae0458042903fa03cb039c036d033e030f02e002b1025b022c01fd01ce019f01700141011200e300b4005e002f0000) else (0x1c20d10648247c41c20d1064f0834419a051e10688334123e20e106883374419a0c9048f8834419a0c9e10688334193a20cf0488147c41a20cf048f0834419e051e1068833c123e20e1068833f4419e0c9048f8834419e0c9e1068833c193e20d10678337841a20cf066e8833c19a0c9f1077834419fc20df068833fb81bc0d0067832818c08eee06f034019e0ca063013b781a00cf065031811c04eee06f034019e0ca047013b7c19e08f027f7837c19e04fcf063823c09fde0cf063813f7c19e0c7027ef833c18e08fef06f833c18fde0df067832f4419e08f027ef834419e08fef06f834419fa20cf065813f4419e0cb047f083741a20cdec06e034019a0ca0620133701a00cd065031011804cec06e034019a0ca04601337419a0c5026ee833418a08ddd068833411bb60cf066832fc41d20d1064f083641a20c9e806c03401920c60620123601a00c90630310110048e806c032418c0c40440123a01b00d00648318110048e806c03401920c40440123a41a20c9044f4832418a089d10648314113d20d10648317a41a20c9063f4832418e0c5d9064831c18bcc0ce064031c1840860237303581900c7061021808dcc0d6067031c1840860236b831c10e047,0xe090dda0dab0d7c0d4d0d1e0cef0cc00c910c620c330c040bd50ba60b770b480b190aea0abb0a8c0a5d0a2e09d80982092c08d608a708780849081a07eb07bc078d075e072f070006d106a20673064405ee05980542051304e404b504860457042803d2037c032602d0027a024b021c01ed01be018f0160013100db0085002f0000))) else (if page < 22 then (if page < 21 then (0x1c20dd06d8357ec1b60cb04dfd836c1a609bdb069832c137f60df06d826f7c1b60cb04def836c1a609bfb06e836c137ba0db065826f741b60d304def83741b609bf906c82640b3b20c904c8167e41b20c902cfc8364192099e106c82640b3f20e106c8167e41c20d904cf08364192059e106c8324133f20e106c8327641aa0c904cfc83641aa0c9e106c8354133f20e106c8357841b20d5064ec835c132059f906c835c0b3f20d906b8267641ae0c904cfc83641ae0c9e106c835c133f20e106c835f841b20d7064fc83641ae0d5d906b8354193c20d906b8357841be0d906bfb03781b00d706903180adbc0d806b834818c09602b7b03781b00d706902580adec0de06c035c18c09602b7b835c18e097f706f835c12fee0df06b834fd01b80d806a8348188054f406e03601aa0d204a0153d01b00d50690310128054f406e03541a40c404a0153d41aa0c504aee835418a095f506e83641abaa0d30628257d41aa0d3062ed835c1aa0d3f0070034419c0cc0640143c01a20ce0660320120050f0070034419c0cc0480143c41a2091028f883841a2051f10708344123a20c90488147c41a20c9048f08344192051,0xd6d0d3e0d0f0ce00cb10c820c530c240bf50bc60b970b680b390b0a0adb0aac0a7d0a4e0a1f09f009c1099209630934090508d608a708780849081a07eb07bc078d075e072f070006d106a20673061d05c70571051b04ec04bd048e043803e2038c0336030702d802a9027a024b021c01c60170011a00eb00bc008d005e002f0000) else (0x7683a41ca0e3f207503981c80e3061028bcc1c60a3031f9838c186063eb071828c0c7d60e3061818fcc1d60e3031f3838c146063e7071830c0c7e60e7071818fac1ce0e3031f2838c146063e5071830c0c7e60e5071818fac1ca0e3031f383941c60638003841bc0dc06c03401410007083781b80d80680182000e106f03701b00a00304001c20de06e03401400608003841bc0d806802800c10007083701b00d00500183841a20a1030f083741a20a1e106e8364143c20df0508187841be0d1050f0837c1b20a1e106f83741b3c00df06d035819c09e02f7f037c1b40d606702780bdfe0df06b817ffc1be0d704fff837c1ae0cfff06f836c0bffe0df06d835ffc1c20df02fff83841be09fe106f833c0bfc20df067827ffc1c20df067f0837c1ae05fff070837c1afc20df06b833f841be0db02fff83841be0dbe106f836c19fc20df06d835f801ba0da06a033013805cfc06e83681a80cc04e0173f41ba0cd02efe83741aa05dfd06e835413bfa0dd06a8337f41c20dd02efe83841ba09dfd070837419bfa0e106e8357841ba0d5066fe83741b60cdfd06e836c1abc20dd06d8177f41c20dd06df083741b60cd,0xd730d440cee0cbf0c900c610c320c030bd40ba50b760b470b180ae90aba0a8b0a5c0a0509ae0957090008a90852082307f407c5079607670738070906b3065d062e05ff05d005a105720543051404e504b604870458042903fa03cb039c036d033e02e8029202630234020501d601a701780149011a00eb00bc008d005e002f0000)) else (if page < 23 then (0x3fc1de0eb067f883bc15e06ff1077833c15ffe0f107781bffc1e20ef057f883bc1d60afff07883bc1d7f80f007683a81c80cc0367e83b419a0aded072833415bfa0ed07282b7c41da0cd056fe83c41da0adf1076839415bda0eb06682b7f41da0eb056fe83b41d60cdf107683ac15bf40ee07603ac1940aa03575838c1960abfb075838c157f60eb071832fbc1d60e3055f783ac1c60cbfb07783ac1c7da0eb071832fec1da0eb071f783b41d60e3f807803a41cc0e406401a3e01e00e90730390150068f007483981c80c805401a3e01d20e60720320150068e906482a40d3f20e905481a7e41d20c9034fc83a41920a9f107482a40d3e20e906481a7c41d20c9054fc83c41d2069f907883a4153f20f10748327e41d20e5064fc83c41d20e5f9074839c193f20f1074839f9c1c60c7053fb839c1c60a7f7073838c18fde0e7071829fbc1ce0e3063fb83bc1ce0e3e9073838c14fd20e7071831fdc1d20e7071f783a41ce0e3e5071831414bea0e50718297d41ca0e3062f683941c60c5f507683941c7d20e50718297a41ca0e3062fa83a41ca0e3,0xcaa0c7b0c4c0c1d0bee0bbf0b900b610b0b0adc0aad0a7e0a4f0a2009f109c209930964093508df08b008810852082307f407c507960767073806e2068c063605e005b105820553052404f504c6049704680439040a03db03ac037d034e031f02f002c1029202630234020501d601a701780149011a00eb00bc008d005e002f0000) else (0xf907b83d4173f20f707a8367e41ee0f5074ff03e01ee0f207303580edfc0f807b83c81cc0b603b7f03dc1e40e606b02d80edfe0f705b81dffc1ee0f306bfc83dc1ae0b7ff07c83dc16ffe0f907b835ffc1f20f7073fc83dc1e60d7ff07c83dc1e7f80f807a83c81c80d403a7c03d41e40e406a02d00e9f80f507903901a80b403a7a835416a075fd07a82d40ebfa0f506a81d7f41ea0d505afc83d416a075f907a83540ebf20f506a82d7e41ea0e505afc83d41ca0d5fd07c83d40ebfa0f907a82d7f41f20f506afc83d41e60b5f907a83cc1abe60e306982cfec1e60e3059fd83cc1c60d3f7079838c167ee0f3071834fec1ee0f3071fa83cc1c60b3f5079838c1a7f60f5079838fdc1ea0f3071c001e20ee07603a01a00b08003c41dc0ec07403400e10007883b81d80e805801c3c41dc0ec07403401600708003c41dc0ec06802c00e10007883b81d00d005801c2000f107603a01a00b0038788344162071f107482c40e3e20e906881c6020f107481c7c41de0b1038f883bc1a2071f107783a40e3e20ef07482c7c41de0e9068f883bc1da0d1fe07803bc1d40e606701bbc01de0ea073033815c06eff07782bc0dffe0ef06782bffc1de0e7057ff83bc1d60af,0xe100de10db20d830d2d0cd70c810c520c230bf40bc50b960b670b380b090ab30a5d0a0709d809a9097a094b091c08ed08be088f08600831080207d307a407750746071706e806b9068a065b062c05fd05ce059f054804f1049a044403ed0396033f031002e102b202820253022401f501c601970168011200bc008d005e002f0000)))) else (if page < 28 then (if page < 26 then (if page < 25 then (0x4041fa0f1060c041fa0f1070c041fa0f9060c041fa0f9070c041fe0c1040c041fe0e1060c041fe0f1060c041fe0f9040c041fe0f9060c041fe0f9070c041fe0f9078c041fe0fd060c041fe0fd07cc001fe0fa07b03b817c07e8003fc1f40f606f02f80fd0007f83e81dc0de05f01fa000ff07b03b81bc0be03f7f83e81ec0ee06f02f80fdfe0ef06f81fffc1ee0ef06fff83ec1de07fff07d83bc1bffe0fb07b837ffc1f60f7077c001fa0fa07a03b01b80bc8003f41f40f407602f00f90007e83e81e80dc05e01f2000fd07d03b01b80bc03e7e83e81e80ec06e02f00f90007e83d01d80dc05e01f3f41ea0ed06ec041fa0f5076fe83ec1da0ddfd07d83d41dbfc0fb07903a81b40ba03d7f83ec17607bff07d836c0f7fe0fb07581effc1f60eb05dff83ec1d60dbff07d83cc1b7fa0fb05d81eff41f60db03dff83f41f60bbff07e83ec1b7fe0fd07d83ae000f907b03d01d00d803c4001f20f607a03a01700788003e41ec0f406c02e00f1f20f607a03a01b00b803c4001f20f607403601700788003e41e80e806c02e00f1f20d905c81e7e41d20b903cfc83a41b20b9f907a82e40f3f20f506c81e7e41ea0d905cfc83d41d2079f907a83a4173f20f50748367e41ee0d905cfc83dc1d20b98083e41ee0e9,0xe9b0e6b0e3b0e0b0ddb0dab0d7b0d4b0d1b0ceb0cbb0c8b0c5b0c2b0bd40b7d0b260acf0a790a4a0a1b09ec09bd098e095f090808b1085a080307ad0756072706f706c806990643061405e505b605870558052904fa04cb049c046d043e03e70390033902e3028c0235020601d701a80179014a011b00ec00bd008e005f00300000) else (0xfa81d3e20f0f783bbde06ef483a3d2068f08383c2060ef837bbe05eee8373ba05cec8363ae0d6eb815baa0d4e9814ba2050e7833b9e04ee68333960cae481238e0c6e3811b8a0c4e081037e0bedf80fb720b8db82db6a0b4da80d3660b2d980cb5e0aed780bb520a8d3829b4e026d0828342020cc80632e016ca805322090c880431e00ec48223120088003fc1fa0fc07d83e81f00f707a03c01de0ee07603ac1d40e9074039c1cc0e5072038c1c40e006f83701b60da06c835c1a80d306803301960ca064031c1888003fc1fc0fd07e03ec1f40f807b83c01de0ee07603ac1d40e9074039c1cc0e5072038c1c40e006f83701b60da06c835c1a80d306803301960ca064031c1888003fc1fc0fd07e03ec1f40f807b83d01e00ef07703b01d60ea074039c1cc0e5072038c1c40e006f83701b60da06c835c1a80d306803301960ca064031c1888003fc1fc0fd07e03ec1f40f807b83d01e00ef07703b01d60ea07483a01ce0e6072038c1c40e006f83701b60da06c835c1a80d306803301960ca064031c1888003fc1fc0fd07e03ec1f40f807b83d01e00ef07703b01d60ea07483a01ce0e607283901c60e2070037c1b80db06d03641ae0d406983401980ca064031c1888003fc1fc0fd07e03ec1f40f807b83d01e00ef07703b01d60ea07483a01ce0e607283901c60e2070037c1b80db06d03641ae0d406983401980cb064031c1888083c41c20818083c41c20c18083e41820818083e41c20c18083e41e20c18083e41e20e18083f41820818083f41c20c1,0x119c11861170115a1144112e1118110210ec10d610c010aa1094107e10681052103c102610100ffa0fe40fce0fb80fa20f8c0f760f600f4a0f340f1e0f080ef20edc0ec60eb00e9a0e840e6e0e580e420e2c0e160e000dea0dd40dbe0da80d920d7c0d660d500b58096007680570037801800150012000f000c00090006000300000)) else (if page < 27 then (0x1f60c105781ec08202ff906082bc0f2041017fb830415e07702080bfd41820af03a810405fe20c105781c408202fe906082bc0d2041017f0830415e06102080bf7c1820af02f810405fb20c1057816408202fd106082bc0a2041017e7830415e04f02080bfe416e0af03c80dc05f820b7057810406e02fc105a82bc082035017f0833415206102680a7fc1820a903f8104053f60c105481ec082029f106082a40e2041014f0830415206102080a73c1820a90278104053820b5054810406a0298082bc15208101780a7c415e0a903880bc053820af054810405e029b705782a406e02f014f883041320710208066bc15209901780a4033f20c104b81e4082017c1057825c08202f00be082a412e041014805ebc15209701780a402ff60f904a81ec0f2015c1057825408202f00ae082a412a0410148057c41c20910388184023e20cf04881c409e011e106782440c204f008f0833412206102680478418e091030811c023c20c5048818408a011f106082440e2041008eb82d412205701a8047c415e09103880bc023c20af048818405e011c1057824408202f008fd82a412207b0148047c415209103880a4023c20a90488184052011c10548244082029008e0826412204100c8047e418208f03c810401ff60c104481ec082009cf057822409e02f004e082bc112041017802601080402080ff83fbfe07efe83f3fa07cfd83ebf2078fb81dbea0f4,0x10450ffc0fb30f6a0f210ed80e8f0e460dfd0db40d6b0d220cd90c900c470bfe0bb50b6c0b230ada0a910a4809fe09b5096c092308da0891084807ff07b6076d072406db06920649060005b7056e052504dc0493044a040103b8036f032602dd0294024b020201b90170012700de00c700b0009a0084006e00580042002c00160000) else (0xb401a004eb812602ea3049d1804e60126018fe04801f8021f809003e0043e01200780087802400e0010e00480180021ac09002b004350120054008618240021800900200042d012003400857024005c010a30480042601200180087f01f8017f008b03c7c01e0017e008b0387801c0017c008b0307001800178008b0206001000176808b01a5a00d00175c08b01751822e8c0173008b00c7d83d41e207b03a81c7ec1e20e103d81c40c3f60f906f81ec0f205ffb07c83540f607902af8838419e071030813fc419e0cd038813c09bc20cf066818409e04dd906783340b204f026f0833418a06102681173c19a0c5027813408bf60f906081ec0f2041fb07883040f6071020fc83c41820790388107dc1e20c103b81c4083f60e106081ec0c2041f107083040e2061020fc837c18207902f8107c418a0c10388114083c20c105b8184082037fb06082d40f604101af0830416a06102080d75c1820b502b810406bf20f105781e40e202ff107082bc0e2061017fd833c15e07b02780bfc419e0af038813c05fba0cf057817409e02ff106682bc0e204d017f8832415e07102480bfc418e0af038811c05ffe0c105781fc08202f,0xd940d720d500d3b0d260d040cd50ca60c770c480c190bea0bbb0b990b6a0b3b0b0c0aea0abb0a990a770a550a330a1109ef09cd09ab0989096709450923090e08f908d7088e084507fc07b3076a072106d8068f064605fd05b4056b052204d90490044703fe03b5036c032302da0291024801ff01b6016d012400db009200490000))) else (if page < 30 then (if page < 29 then (0x35016805401a6402d0090034c305a00d2d0086034c005a0100069fc0ae03f00bbf015c07c0177c02b80f002ef005701c005dc00ae03000bb5815c0560176a02b80a802ec8057012005d860ae0176002b808002eb405700d005dfc0a303f7f01f8047f80a303e7e01f0047f00a303c7c01e0047e00a30387801c0047c00a3030700180047ac0a302b6a028c0a99c0a302766028c099900a302461828e8c087800a30206001000476c0a301b5a028c06968034011d7028c05d500a30147f02600fc018fc04c01f0031f009803c0063c013007000c7002600c0018d604c0158031a809802a00632013004800c618260031800980200062d013003400c57026005c018a304c0063f80fc013fc03e004fe0126078f803c004fc0126070f0038004f80126060e0030004f00126040c0020004ed0126034,0x99e096f0940091e08fc08cd089e086f0840081107e207b3078407550733070406d506b30691066f064d062b060905e705c505a30581055f053d051b04f904d704c204ad048b046904470425040303e103bf039003610332030302d402a502760247022501f601c70198017601540132011000ee00cc00aa00880066004400220000) else (0x33a192889624052009326189e4830f110c400a00106242ffc385f77f0ba442f7d085e1604b005ae816ada82bf107c1c08e00757c20d83011800cfe07e01f80f9fc0f803f01e3f01f007c03c7f03c00fc070fc07801f00e1f00f003c01c3f81c007e0307e03800f8060f807001e00c1e00e00380183f81ac07e02b7e03580f8056f806b01e00ade00d6038015b801ac06002b7e03500f8054f806a01e00a9e00d40380153801a806002a7f03200fc048f806401e0091e00c80380123801900600246b03200ac048fe03f010ff00f8043f806181e3e00f0043f006181c3c00e0043e00618183800c0043d40618153f818007e0207e03000f8040f806001e0081e00c00380103801800600206b03000ac040d40600150081900c002401030c180040c00218103f816807e01a7e02d00f8034f805a01e0069e00b403800d38016806001a6b02d00ac034,0xa3e0a1a09f609df09bb0997098009690945092e090a08f308cf08ab089408700841081207e307b407850756072706f806c9069a066b063c060d05de05af05800551052204f304c4049504660437040803e603c403a20380035e033c031a02f802d602a702780249021a01eb01bc018d015e013c011a00eb00bc008d005e002f0000)) else (if page < 31 then (0xa00200080a004eb13dd00276cfe275cec26b89de76136675135e6c130c4eb36098b35898731095e26f9884b19844af96049b136cb024ecae24dcd80ec03649c24389a64e12264d121e4411d64311ce3a11863911744bf1c88bf2f03780bd18089b17889717088e25d9701b805c89843712cc4a21a89662310c44b32c03600b10d08430c083b0808162518384099401a00508143f78103f5fd87c7fa0f87e21e7fc03cdf38777e60ee7ba1d288f7b81d188f63c05e00f3a41c8f4438fe406f6233e386f71902c8065bd0d94463bd0d9e3005800c3661a9ec8351d4867a227d4067622789814c026cf064e225,0x75c0738071306fb06e306be06a6068e066906510639061405fc05e405bf05a7058f056b0546052e051604fe04e604ce04a90491046d0455043d041803f403cf03aa0385036103490331030c02f402d002b802a002890272025b0244022d021601f201ce01aa0193017c01580141011d00f900e200be00a70090006c004800240000) else (if page < 32 then (0x3581a77571a6f4f1a2f4e1a274d1a1f4519df4419d74319cf3b19844879d0cbe243ce465d121c840c2021660326e5e325e5c324e4c31b88ef2518d4477920c6623b8e817403ac6c623c68621c6461fc4460fc4060dc3c60bc1c5fbc185f9c145f7bf45e7bf05e5bec5e3bcc5d3bc85d1bc45cfba45bfba05bdb9c5bbb7c5a910fdbc2d3887edd169e1e04f007ad4164c43b6a0b2b698b270e0270039650b03648aff600ad6213afc569109c2409200956a2abd682aad562a0882eaa14fc417050228015500a56207a7c207a7c52b81810c006a54205810108004a2b4509fe281a28501,0x71606fe06e606ce06b6069e0686066e06560631060c05e705c305ab0593057b05560531050c04e804d004b804a004880470045804400428041003f803e003c803b003980380036803500338031302ee02d602b2028d0275025d02390221020901e401bf019b0183016b0146012100fd00d800c000a80084006c0048003d00180000) else (0xf53ea0f2627ff50795f2877f13ef943c0f803b589e7c01db7b61d5c4e7db0eb33903c80e5d60e86271eb0745eac743e8872f135f44398f4239689ae6a07501ab981c6c4cfcb8e32267e58717133f2c38cccc0e603371838189978b1c044cb3203900c9c08ddfc00ddbbb8db7bb0dae25bdd86d99681b405adb46c7db06c5dac6c3d8c6b3d886b1d846afd6469f,0x468045d0438042003fb03e303be03a60381036903450320030802f002cb02b3028e026a0245022001fb01e301bf019a0175015101390121010900e400cc00a80090007800600048003000180000)))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<2086 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank) i
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<7205 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<7205 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<7205 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<7205 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<7205 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<7205 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<7205 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<7205 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<7205 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<7205 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<7205 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<7205 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<7205 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<7205 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<7205 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<7205 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<7205 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<7205 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<7205 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<7205 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<7205 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<7205 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<7205 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<7205 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<7205 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<7205 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<7205 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 64, refAt (1728+i.val)<7205 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg28 : ∀ i : Fin 64, refAt (1792+i.val)<7205 ∧ rawSeed (1792+i.val)=rootMask (refAt (1792+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg29 : ∀ i : Fin 64, refAt (1856+i.val)<7205 ∧ rawSeed (1856+i.val)=rootMask (refAt (1856+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg30 : ∀ i : Fin 64, refAt (1920+i.val)<7205 ∧ rawSeed (1920+i.val)=rootMask (refAt (1920+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg31 : ∀ i : Fin 64, refAt (1984+i.val)<7205 ∧ rawSeed (1984+i.val)=rootMask (refAt (1984+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg32 : ∀ i : Fin 38, refAt (2048+i.val)<7205 ∧ rawSeed (2048+i.val)=rootMask (refAt (2048+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3.c6RootBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<2086) : refAt i<7205 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_16 : i<1024
  · by_cases he0_8 : i<512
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
          · have h := seedPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
    · by_cases he8_12 : i<768
      · by_cases he8_10 : i<640
        · by_cases he8_9 : i<576
          · have h := seedPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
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
      · by_cases he12_14 : i<896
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
          · have h := seedPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
  · by_cases he16_24 : i<1536
    · by_cases he16_20 : i<1280
      · by_cases he16_18 : i<1152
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
          · have h := seedPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
      · by_cases he20_22 : i<1408
        · by_cases he20_21 : i<1344
          · have h := seedPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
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
    · by_cases he24_28 : i<1792
      · by_cases he24_26 : i<1664
        · by_cases he24_25 : i<1600
          · have h := seedPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := seedPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
        · by_cases he26_27 : i<1728
          · have h := seedPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := seedPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
      · by_cases he28_30 : i<1920
        · by_cases he28_29 : i<1856
          · have h := seedPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := seedPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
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

theorem seedOk (f : Nat → Bool) (h : ∀ j<7205, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<2086) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<7205, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<2086
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x803000341ff61002000683fcc1ffc000d07f783fe8001a0feb07f9000341fce0fee000683f8c1fd4000d07ef83f98001a0fdb07f1000341fae0fde000683f4c1fb4000d07e783f58001a0fcb07e9000341f8e0fce00068002c001c0fca000483f0c001c0fc6000483efc001c0fc2000483eec001c0fbe000483edc001c0fba000483ecc001c0fb6000483ebc001c0fb2000483eac001c0fae000483e9c001c0faa000483e8c001c0fa6000483e7c001c0fa2000483e6c001c0f9e000483e5c001c0f9a000483bac001c0f96000483b9c001c0eea000283b8c001c0ee6000283b7c001c0ee20002839ec001c0ede0002839cc1cf4001d0737839c8003a0e6b0737000741cce0e6a000e8398c1ccc001d072f83988003a0e5b072f000741cae0006072d000341ca60006072b000341c9e00060729000341c9600060727000341bf600060725000341bee0dfa0002837cc1bec000506f7837c8000a0deb06f7000141bce0dea00028378c1bcc000506ef83788000a0ddb06ef000141bae0dda00028373c1bac000506e583738000a0dc706e5000141b860dc60002836fc1b84000506dd836f8000a0db706dd000141b660db60002836bc1b64000506d5836b8000a0da706d5000140006000606d3000041b46000606d1000041b3e000606cf000041b36000606cd000041b2e000606cb000041b26000606c9000041b1e000606c7000041b16000606c5000041b0e000606c30000416fe0b7e000882dec16f4001105bb82dd800220b7305b90004416de0b6e000882dac16d4001105b382d9800220b6305b10004416be0b5e000882d6c16b40011055382a9800320aa3055100064153e0a9e000c82a6c15340019054b82a5800320a93054900064151e0a8e000c82a2c15140019054382a1800320a8305410004414fe0a7e0008829ec14f40011053b829d800220a7305390004414de0a6e0008829ac14d4001105338299800220a6305310004414260a1200088283c141c001105058282800220a0705030004414060a020008827fc13fc001104fd827e8002209f704fb0004413e609f20008827bc13dc001104f5827a8002209e704f30004413c609e200088277c13bc001104ed82768002209d704eb0004413a609d20008826ec002409ba000a826dc002409b6000a826cc002409b2000a826bc002409ae000a826ac1354001104d380048134c001504d1800481344001504cf80048133c001504cd800481334001504cb80048132c001504c9800481324001504c780048131c001504c5800481314001504c380048130c001504c1800481304001504bf8004812fc001504bd8004812f4001504bb8004812ec001504b98004812e400150459822c8001208af045700024115608aa00048229c114c00090451822880012089f044f000241136089a00048225c112c00090449822480012088f0447000240cfe0012033f000040cf60012033d000040cee0012033b000040ce600120339000040ba605d2000c8173c0b9c001902e581728003205c702e3000640b8605c2000c816fc0b7c001902dd816e8003205b702db000640b6605b2000c816bc0b5c001902d1816880012059f02cf000240b36059a00048165c0b2c000902c9816480012058f02c7000240b16058a00048161c0b0c000902c18160800120457022b0006408a60452000c8113c089c00190225811280032044702230006408860442000c810fc087c0019021d810e800320437021b0006408660432000c80fbc003403ee000e80fac003403ea000e80f9c003403e6000e80f8c07c4001901ef8006807bc001d01ed8006807b4001d01eb8006807ac001d01e98006807a4001d01e780068079c001d01e5800680794001d01e380068078c001d01e1800680784001d01df80068077c001d01dd800680774001d01db80068076c001d01d9800680764001d01d780068075c001d01d5800680754001d01d380068074c001d01cd800680734001d01c980e480032038f01c7000640716038a000c80c0c00340302000e80bfc05fc0019017d80be8003202f7017b0006405e602f2000c80bbc05dc0019017580ba8003202e7000100b98002202e3000100b88002202df000100b78002202db000100b680022028b014500024050e0286000480a0c05040009013f809f80012027b013d0002404ee02760004809cc04e400090137809b80012026b01350002404ce026600048096c04b40009012b8095800120253012900024049e024e00048092c0494000901238091800120243012100024047e023e0004808ec047400090119800280464000d011780028045c000d0115800280454000d011380028044c000d0111808880012021f000500878001a021b000500868001a0217000500858001a0213000500848001a020f000500838001a020b000500828001a0207000500818001a0203000500808001a01ff0005007f8001a01fb0005007e8001a01f70005007d8001a01f30005007c8001a01ef0005007b8001a01eb0005007a8001a01770005005d8000201730005005c80002016f0005005b80002016b0005005a800020113000d00448003a010f0087000640216010a000c8041c020c0019008180408003200ff007f0006401f600fa000c803dc01ec001900798000801e4000900778000801dc000900758000801d4000900738000801cc00090055802a8000200a7005300004014600a200008027c013c0001004d8026800020097004b000040126009200008023c011c00010045802280002008700430000400fe007e0000801ec00f40001003b801d80002007300390000400de006e0000801ac00d400010033801980002006300310000400be005e00008016c0004005a00028015c0004005600028014c0004005200028013c0004004e00028012c0004004a00028011c008c000100218000800840005001f80008007c0005001d8000800740005001b80008006c000500198000800640005001780008005c000500158000800540005001380008004c000500118000800440005) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x1bb00f9808ac0a32051d07188377c1c86070f042e43da61cbe0e53041e8203c0b52068f02c0819bc03e6021f0114838cc1c7a0939044f43d8e205e0f5b881a83d5e20760f53881f83d2e20860bc188258411a177f0f4b07a983d5c1eb60bbd87b182eee1ed20bb987b782ede1eea0bb587bd82ece1f0a0f808005c2f0400150bb185df8002a175f0bbd000542dbe1776000a85b6c2ee400150b6b85db8002a16d30bb5000542d9e1766000a85b2c2ec400150b6385d78002a001f0b6f000742d8616da000e85aec2dac001d0b5985b48003a16af0b67000742d5616ca000e85a9c2d8c001d0b5185b08003a169f0b5d000742d3616b2000a85a5c2d5c00150b4985aa8002a16470b53000542c8616a2000a858fc2d3c00150b1d85a68002a16370b4b000542c661692000a858bc2c8c00150b1585908002a16270b1f000542c46163a000a8587c2c6c00150b0d858c8002a16170b17000542c26162a000a8583c2c4c00150b0585888002a16070b0f000542c06161a000a857fc2c2c00150afd85848002a15f70b07000542be6160a000a857bc2c0c00150af585808002a15e70aff000542bc615fa000a8004c002c15f600088577c002c15f200088576c002c15ee00088575c002c15ea00088574c002c15e600088573c002c15e200088572c002c15de00088571c002c15da00088570c002c15d60008853ec002c15d20008853dc002c15ce0008853cc002c15ca0008853bc002c15c60008853ac002c15c200088003c29f4000d0a73853d8001a14e30a790003429be14ee00068536c29d4000d0a6b85398001a12cf0a7100034259614de000684b1c29b4000d096185358001a0007000b04b38000a1257000b04b28000a1253000b04b18000a124f000b04b08000a124b092b00074248e1252000e8490c249c001d091f84928003a123b092300074246e1242000e848bc247c001d0915848e8003a1227091b000742446122e00068487c2454000d090d84898001a12170911000342426121e00068483c2434000d08b784858001a116b09090003422ce120e00068458c22dc001d08af845a8003a115b08b30007422ae1162000e8454c22bc001d08a784568003a114b08ab00074222e1152000e8444c229c001d088784528003a110b088b000740036001e088900064220e001e0887000642206001e08850006421fe001e08830006421f6001e08810006421ee001e087f0006421e6001e087d0006421de001e087b0006421d6001e08790006421ce001e08770006421c6001e08750006421be001e08730006421b6001e08710006421ae001e086f0006421a6001e086d00064219e10d6000e8427c21a4001d084d84338003a1097084f000742126109a000e8423c212c001d084584248003a10870847000742106108a000e841fc000c1086000a841ec000c1082000a8407c000c107e000a8406c000c107a000a8405c203c000d080984068001a100f080b000342016101200068401c201c000d080184028001a0fff) (ReplayFast.packedGroup 4 0x8a503e48205c104209ad01738282420ab03cb05d082cb41c8509ad85ab8393c107a080d06fd8370c00fe008107228221413ee0a8f048b826b415ba1053853681f8a05cf0e5305ab838f41bbe021d041e820341b8606c9005480704065e104f05d0827dc0e76088501738248c1c6d02e78173841460512032a8827c2cb4165e0b310721838c4030602910034806ba209b030102b48377c0126083d0406837ec1b8606c90444820b4103e081504178393c08ee03cf0823819bc0cda0699035281aa40d560e5b07298247c16ae095b0442824bc0112073b03f182a2418560c488823c377c043a080f0406819ec0d0600a7005480764042201830821c38c4207f07150430440ee043a0e3f06fc8370400560e3100c18084403aa053f00da806dc0a2e0511002c8017c004600dd026f8036409aa05bd0140440d61bbe083d04078370c0da208a1044f81d3c12ef009703a640be605f202f307ba425be12de0977036981bac1331102f844f83e040e4e07e287c0c2134113d01b1839e81dcc144501af80d78077403610f7b848d8229c11de095a85b8c27f413e2073b05b8822121eeb083f040781eae11b607ab046e424ce1c72083f0407824cc11be08da8750c0a3c136305eb030840ab6107e080f0309818240bd205eb02f680ab4055e0e4b071c8385c135f079b046c41ce6135e073904d84173e1d4200030493817340b9e0e7b07b7c1e0c14410de7838781c4c1bce015b070f406ee1ca6080f0406816040b0e))))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3cb01e88390c0f72018301488084403aa01d9029f802bc00be005900318008c01ba04df0830806d4166a105d063e832141cb60e570288c18cc0a2e0511026a4418603060d4f013d8350c01b107b98407820341c62071303d8c2ccc10b9018d86ef808741c7e0df906e08203c101a002b00548029c00f6007d00ec808440306018d07188008c0e2a0861006e8046c11d6090303dc81ec401b201110167809f220bf0093010e801fc078e00a8882ec27dc20b70b5905d0441661bbe0093010e8394c07a20581082bc07bc01510297871e820fc101a0327019480a24052a029700fa80b841c6e08d1072b82f241cb502e7871e80bd41bbe0163004981a6c0d4206a7035481ab41cb60e5707298393c16ae) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1d900e382d6413e600a9005780f3c07a2005f002c8393c004604df014b806d405620e57064282cb417410297871f800ac166a105d063e83214191e0e5b072b814440ce9018d871e80bd41bbe016302b48024c043a0e3f06fc83704005602e7014b80cbc06620333019b816740d12066f033a811dc0906048502448393c20b208a5082f83914031a) (ReplayFast.packedGroup 1 0xb35872b81446179208d08173c0b840d360328814bc38c405ea056906ef8024c043a0e3f06fc837040056032f019880ccc0d12105f01088391403aa))))))
def a0 : List (Nat × Nat) := [(0,0x186087), (1,0x1a60c3), (2,0x1b60bb), (3,0x3ec1b60cb), (4,0x1e60a3), (5,0x3cc1a60b3), (6,0x1da08d), (7,0x3f41da0cd), (8,0xe005), (9,0x16005), (10,0x26005), (11,0x46005), (12,0x86005), (13,0x16007), (14,0x26007), (15,0x46007), (16,0x86007), (17,0x408084022009002800c004), (18,0x10a005), (19,0x10e007), (20,0x126013), (21,0x146023), (22,0x186043), (23,0x34012005), (24,0x54012005), (25,0x94012005), (26,0x114012005), (27,0x5401a005), (28,0x11401a005), (29,0x9402a005), (30,0x11402a005), (31,0x11404a005), (33,0x3c012007), (34,0x5c012007), (35,0x9c012007), (36,0x11c012007), (37,0x5c01e007), (38,0x9c01e007), (39,0x11c01e007), (40,0x9c02e007), (41,0x11c02e007), (42,0x11c04e007), (57,0x1a00b), (58,0x1e00b), (59,0x5600b), (60,0x9600b), (61,0x4401a005), (62,0x7402200d), (63,0x13402200d), (64,0x23402200d), (65,0x7401a005), (66,0x13401a005), (67,0x13403a00d), (68,0x11a00d), (90,0x2a013), (91,0x2e013), (92,0x66013), (93,0xa6013), (122,0x3e01d), (123,0x3a013), (124,0x3a00b), (125,0x7601d), (126,0xb601d), (127,0x3e013), (128,0x3e00b), (129,0x7601f), (130,0xb601f), (131,0x76013), (132,0xb6013), (133,0x7600b), (134,0xb600b), (135,0xb603b), (136,0x4680b403a00f007002400a), (137,0x13a01d), (138,0x13e01f), (139,0x17603b), (140,0x1b605b), (142,0x8403a015), (143,0x8403a00d), (144,0xf404201d), (145,0x17404201d), (146,0x7402a00d), (147,0xf403a015), (148,0x17403a015), (149,0x17403a00d), (150,0x17407a01d), (153,0x8403e017), (154,0x8403e00f), (155,0xfc04201f), (156,0x17c04201f), (157,0x7c02e00f), (158,0xfc03e017), (159,0x17c03e017), (160,0xfc03e00f), (161,0x17c03e00f), (162,0x17c07e01f), (182,0x4a023), (183,0x4e023), (184,0x56023), (185,0x66023), (186,0xd4052025), (187,0xa404a005), (188,0x194052025), (189,0xd404a005), (190,0x19406a025), (191,0x19404a005), (192,0x14a025), (198,0x7f030015e0a3050826412007f03b013c06e02f), (215,0x4a015006801c00a404c008), (216,0x1e80dc06c0354126054), (221,0xb803c014608003c81b80d8050), (226,0xec05e02b), (227,0x1ac05e02b), (228,0x1ac07602b), (230,0x15602b), (233,0x6202b), (234,0x56025), (235,0x7a02b), (236,0x5600d), (237,0xda02b), (238,0x62025), (239,0x7a031), (240,0x6200d), (241,0xda031), (242,0x7a025), (243,0x4a00d), (244,0xda025), (245,0x7a00d), (246,0xda03d), (247,0xda00d), (248,0x4b00d803c01800a804800c), (249,0x162031), (250,0x17a03d), (251,0x1da06d), (268,0xc405e029), (269,0x10406202f), (270,0xc405e011), (271,0x1c406202f), (272,0x104062029), (273,0xc4052011), (274,0x1c4062029), (275,0x104062011), (276,0x1c4082031), (277,0x1c4062011), (331,0x5041fc0f106482c01500a304801fc0ec04f02080bc04c020), (342,0x2f00f805182000fe07903a01a00b0035), (352,0xfc07a03b), (353,0xf4076033), (354,0x1ec07a03b), (355,0xfc076033), (356,0xfc07602b), (357,0x1ec07e03b), (358,0xec06602b), (359,0x1ec076033), (360,0x1ec07602b), (363,0x10407a03b), (364,0xf4076035), (365,0x1f407a03b), (366,0x10407a035), (367,0x10407a01d), (368,0x1f408203d), (369,0xf406a01d), (370,0x1f407a035), (371,0xa003000fe07d02080f8060020), (372,0x1f407a01d), (380,0x35c1700b705181fc08203f), (412,0x8a043), (413,0x8e043), (414,0x96043), (415,0xa6043), (547,0x17c0ba05b), (548,0x1740b6053), (549,0x1740b604b), (550,0x1ec0ba05b), (551,0x17c0b6053), (552,0x17c0b604b), (553,0x1ec0be05b), (554,0x16c0a604b), (555,0x1ec0b6053), (556,0x1ec0b604b), (604,0xce065), (605,0xd6065), (606,0xe6065), (607,0xca043), (608,0xca023), (609,0xd6067), (610,0xe6067), (611,0xce043), (612,0xce023), (613,0xe606b), (614,0xd6043), (615,0xd6023), (616,0xe6043), (617,0xe6023), (618,0x5880e406a0330190084022), (619,0x1ca065), (620,0x1ce067), (621,0x1d606b), (622,0x1e6073), (628,0x1b40d2065), (629,0x1d40d2065), (630,0x1a40ca045), (631,0x1a40ca025), (632,0x1d40ca045), (633,0x1d40ca025), (634,0x19408a025), (635,0x1bc0d2067), (636,0x1dc0d2067), (637,0x1a40ce047), (638,0x1a40ce027), (639,0x1dc0de067), (640,0x1bc0ce047), (641,0x1bc0ce027), (642,0x1dc0ce047), (643,0x1dc0ce027), (644,0x19c08e027), (648,0x7e83e41780b805a82c8148034), (664,0x1bc0da06b), (665,0x1ec0da06b), (666,0x1b40d604b), (667,0x1ec0de06b), (668,0x1bc0d604b), (669,0x1bc0d602b), (670,0x1ec0d604b), (671,0x1ec0d602b), (672,0x1ac09602b), (673,0x1c40da06b), (674,0x1f40da06b), (675,0x1b40d604d), (676,0x1c40da065), (677,0x1f40e206d), (678,0x1c40da04d), (679,0x1f40da065), (680,0x1b40ca04d), (681,0x1f40da04d), (726,0x1dc0ea073), (727,0x1ec0ea073), (728,0x1d40e6053), (729,0x1d40e6033), (730,0x1ec0ee073), (731,0x1dc0e6053), (732,0x1dc0e6033), (733,0x1ec0e6053), (734,0x1ec0e6033), (735,0x1cc0a6033), (743,0x36018609903e81e40ea054), (865,0x10e085), (866,0x116085), (867,0x126085), (868,0x146085), (869,0x186085), (870,0x116087), (871,0x126087), (872,0x146087), (873,0x1840a2049022810c084), (874,0x234112085), (875,0x254112085), (876,0x294112085), (877,0x314112085), (878,0x25411a085), (879,0x31411a085), (880,0x29412a085), (881,0x31412a085), (882,0x31414a085), (883,0x23c112087), (885,0x25c112087), (886,0x29c112087), (887,0x31c112087), (888,0x25c11e087), (889,0x29c11e087), (890,0x31c11e087), (891,0x29c12e087), (892,0x31c12e087), (893,0x31c14e087), (894,0x11a08b), (914,0x11e08b), (915,0x15608b), (916,0x19608b), (917,0x11600b), (918,0x24411a085), (919,0x27412208d), (920,0x33412208d), (921,0x27411a085), (922,0x33411a085), (923,0x33413a08d), (924,0x1b80d0066832818804c), (926,0x12a093), (951,0x12e093), (952,0x166093), (953,0x1a6093), (954,0x13e09d), (981,0x35c17c0b805b82c814c036), (984,0x7883241600a90530290110028), (988,0x1e20c9058028c132028), (997,0x13a093), (998,0x13a08b), (999,0x17609d), (1000,0x1b609d), (1001,0x13e093), (1002,0x13e08b), (1003,0x17609f), (1004,0x1b609f), (1005,0x176093), (1006,0x1b6093), (1007,0x17608b), (1008,0x1b608b), (1009,0x1b40ba04f027012408a), (1010,0x28413a095), (1011,0x28413a08d), (1012,0x2f414209d), (1013,0x37414209d), (1014,0x27412a08d), (1015,0x2f413a095), (1016,0x37413a095), (1017,0x37413a08d), (1018,0x37417a09d), (1019,0x28413e097), (1020,0x28413e08f), (1022,0x2fc14209f), (1023,0x37c14209f), (1024,0x27c12e08f), (1025,0x2fc13e097), (1026,0x37c13e097), (1027,0x2fc13e08f), (1028,0x37c13e08f), (1029,0x37c17e09f), (1030,0x14a0a3), (1031,0x14e0a3), (1054,0x1560a3), (1055,0x1660a3), (1056,0x2d41520a5), (1057,0x2a414a085), (1058,0x3941520a5), (1059,0x2d414a085), (1060,0x39416a0a5), (1061,0x39414a085), (1062,0x2ec15e0ab), (1063,0x3ac15e0ab), (1075,0x3ac1760ab), (1076,0x1620ab), (1077,0x1560a5), (1078,0x17a0ab), (1079,0x15608d), (1080,0x1da0ab), (1081,0x1620a5), (1082,0x17a0b1), (1083,0x16208d), (1084,0x1da0b1), (1085,0x17a0a5), (1086,0x14a08d), (1087,0x1da0a5), (1088,0x17a08d), (1089,0x1da0bd), (1090,0x1d80bc05802a814808c), (1091,0x2c415e0a9), (1092,0x3041620af), (1093,0x2c415e091), (1106,0x3c41620af), (1107,0x3041620a9), (1108,0x2c4152091), (1109,0x3c41620a9), (1110,0x304162091), (1111,0x3c41820b1), (1112,0x3c4162091), (1113,0x2fc17a0bb), (1114,0x2f41760b3), (1115,0x3ec17a0bb), (1155,0x2fc1760b3), (1156,0x2fc1760ab), (1157,0x3ec17e0bb), (1158,0x2ec1660ab), (1159,0x3ec1760b3), (1160,0x3ec1760ab), (1161,0x30417a0bb), (1162,0x2f41760b5), (1163,0x3f417a0bb), (1165,0x30417a0b5), (1166,0x30417a09d), (1167,0x3f41820bd), (1168,0x2f416a09d), (1169,0x3f417a0b5), (1170,0x3f417a09d), (1171,0x18a0c3), (1172,0x18e0c3), (1173,0x1960c3), (1177,0x1ec0c105a828c07e036), (1200,0x37c1ba0db), (1201,0x3741b60d3), (1202,0x3741b60cb), (1203,0x3ec1ba0db), (1207,0x7283601a00c906303141840a204b8248114048), (1211,0x67027812008f045021809e011), (1238,0x4001fa0f106c02c014609e04e018002200d), (1239,0x7b035c1700b70590298132036), (1240,0x17807c02000fe07903a01a0070037), (1333,0x37c1b60d3), (1334,0x37c1b60cb), (1335,0x3ec1be0db), (1336,0x36c1a60cb), (1337,0x3ec1b60d3), (1338,0x1ce0e5), (1339,0x1d60e5), (1340,0x1e60e5), (1341,0x1ca0c3), (1342,0x1ca0a3), (1392,0x1d60e7), (1393,0x1e60e7), (1394,0x1ce0c3), (1395,0x1ce0a3), (1396,0x1e60eb), (1397,0x1d60c3), (1398,0x1d60a3), (1399,0x1e60c3), (1400,0x1e40ea07303901840a2), (1401,0x3b41d20e5), (1402,0x3d41d20e5), (1403,0x3a41ca0c5), (1404,0x3a41ca0a5), (1405,0x3d41da0e5), (1406,0x3b41ca0c5), (1407,0x3d41ca0c5), (1408,0x3d41ca0a5), (1409,0x39418a0a5), (1410,0x3bc1d20e7), (1411,0x3dc1d20e7), (1412,0x3a41ce0c7), (1413,0x3a41ce0a7), (1414,0x3dc1de0e7), (1415,0x3bc1ce0c7), (1416,0x3bc1ce0a7), (1417,0x3dc1ce0c7), (1418,0x3dc1ce0a7), (1419,0x39c18e0a7), (1420,0x3bc1da0eb), (1421,0x3ec1da0eb), (1422,0x3b41d60cb), (1423,0x3ec1de0eb), (1424,0x3bc1d60cb), (1425,0x3bc1d60ab), (1434,0xfd05e02e016a0b2052028c0f0034), (1444,0x3ec1d60cb), (1445,0x3ec1d60ab), (1446,0x3ac1960ab), (1447,0x3c41da0eb), (1448,0x3f41da0eb), (1449,0x3b41d60cd), (1450,0x3c41da0e5), (1451,0x3f41e20ed), (1452,0x3c41da0cd), (1454,0x3f41da0e5), (1456,0x3b41ca0cd), (1457,0x3dc1ea0f3), (1458,0x3ec1ea0f3), (1459,0x3d41e60d3), (1460,0x3d41e60b3), (1461,0x3ec1ee0f3), (1462,0x3dc1e60d3), (1463,0x3dc1e60b3), (1464,0x7e03a81c80e106883241780b0055029013809004502100d800c), (1495,0x3ec1e60d3), (1496,0x3ec1e60b3), (1497,0x501), (1498,0x4ed), (1499,0x4d9), (1500,0x4c5), (1501,0x4b1), (1502,0x49d), (1503,0x44d), (1504,0x795), (1779,0x1920c305482240c2021), (1872,0x17807c02000fe07903a01a006e035), (1957,0x781), (1961,0x76d), (1963,0x759), (1965,0x745), (1969,0x731), (1972,0x5841fc0f0077028c10007603701b00bc050), (1975,0x7a03601aa0d206202d4132054), (1978,0x1ae0be05c02dc146036), (1981,0x2000c105f02d4152040), (1984,0x3b817c0bb05802bc14c02e), (2071,0x1dc0da05f02c015e0a604f027012402e), (2074,0x5f02c015e0a304f024009e02e), (2077,0x4d825c128054028c12c07b03c81d80dc05601f00e006e02f00f006002200e), (2079,0x5c02c01520a60520264050009), (2081,0x5c02c014c0a40518264050009), (2083,0x17f05c02c014609904801b80a003e01b80bc04000e), (2086,0xfe06082e015e0a3050826412007f03b013c06e02f), (2087,0x12807c83c41d20a302080dc05e011), (2088,0x140060010407c03c01b80d4060020), (2089,0x37c1960ba04f027012408a), (2090,0x4001f20f107603401600a3038014409e011), (2091,0x8802400da050018008002200e), (2092,0x2e0110078028c120080037013c05e020), (2093,0x4001e20e80680334160070), (2094,0x4001e20e80708334160070), (2095,0x44012004f02680bc040011), (2096,0x4d822c0af05481d80ac03e01c00dc05e02900f0060024006)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x297072b822240ad20ddf00498087418fa01b500e08164c0c361059030581844191a09f70530810041c920a8b056f82b54091603cf049e40a5e1cae02b304448058c0ad20ddf00498087411ca08f1047b823fc1c720e37071880c0403060175035180a5c08ee048502448122c1c960a4105e98417c1c8a0c7d00da8164c20b20d8986468361613ee0ad6863ec14a40a360e5305f7c323420b90bd38725838e41c620183018080874038202150141819ec036e027b033a8018c0f3e103a8351c38c41cae08890573829f40d4206a3034e81a541ca60e5b048f82d5c12ae089305d482e940a5209fd05a040a5e1c62056906ef808740cde067b033f80a5c20be01b50646839140a520ba7828d841720567056906ef8024c043a0e4f023b80f3c05660e57034f824f411ca08f7071c838c4060201830337819ec0d0600a904e4c07640421093d8444823ac061203010823819ba061300090573820fc101e0e39046d83dd417f102b386ef8393c079e047704448058c0ad20093041f8203c11fa02b303d9823ac12aa02f503378411c1c7208dd07ba80c2211d70889049c824c40cde1047071c41ece0d52069902e5c254c123e0e5a8184c392c1bf606d10184824c4126a0e390194c035c0f450309844480acc11fa0ddf072780f3c08ee016302b48024c043a095504af80bd41ad606a906a38220c123a066f033d81a3c052e00a7024f824f41aee0ba9068a829a411d502b3847e8377c1c9e03cf023b815a40126021d06438322c18f60e5300c280a5c1cb6066f033b8152c0596030902c0816340565016386ef8002415ce083f04078203402c6088903e3820b4103e08150417841341c9e0e39023b824c411ba0f75046d81e740f5e07b3072582fe406520c8702e5824f410c60e3103e48390c139209e305c6c2dec174509c98727811dc127a0c8702e5822241bbe0093041e8203c1b8606d103a6823ac1145093d87258377c165a0b2f072181f241c6108eb86438392c1c9e047706ef8203c101a0863071881f241c8608eb020e8105c18320e4905e382f4417a60e5b071b80b940d32093d0722826f616b209ad84f982e82127b105f0496c117c0aa60903832b8193a11d70e4307258377c1c9e03cf023b815a40126083d04068370c0d92041501b182664171a09f30722801fc20be073b025482214093e091f034c8396a082b040d020a80eca0f9303cf00498087400d2041b01ab81ab6014e06258208810320b970e4b06ef8393c079e04770444815a40126021d041e8203c101a0dc30368835dc1b1606a504ad81d34123e08a3072d82e4c172a054b0431838c40b96062507218147c08360589031cc16a4093d062586c2826620b970ae7072081b441b0609828194c2b9c02c607c70826838e4101e083f04988236c00120f7505fc8392c1bbe082d072780f3c08ee082f040a822240ad20093010e8394c0d4a018500c680a5c0cde0677016580c241b1a02b3025481634093e04a102c08105c1b12054b07248396c178e091f063d8312a064f09c904de8266205670ddf072780f3c0126021d071f837e41b82002b005484164014e007b003e816a400b2002302508046c089a0110814bc19ec0d22105880c6c2bb415ce083d04078370c0da20b8b00c3c1d341145018580c3838c202c7056906ef8024c043a0e3d00b180bd4031a0e3900c28394c0d4e03d1012180acc064e0e3104818221c030d024381978167420b1018787298377c101e080d04308217c0e2a071300538390c0b1a052102bf40616031a0e39071e80bd41bbe0163010e820fc101e080d04528061411d60187014b8172c0566032901938218403ea024302e6c1ed411a505cb871c823ac114a056906ef8024c043a080f040680cbc0d12105f03378391408ee048505ac8393c1c9609f707ba8224c0b960b33072180f2c014e0069081f4172e114a080f04068217c1aa60ba6814bc38f4031a018500c3838e411d608a5017a8377c02c60569004980874107a080d06fd8370c1c6e02dd019480cbc0c4a0689082f819bc1c8a047702428122c16b20e4f072581f24102e082104fb823b41eea0e57049e8224c055207e3054082b7418fa0e5b049681734110a0611004482cdc015203d105d34061e1c7208eb0452820fc101e080d034d81a840d4e06ad072d8395c16ae0b2f043182ea40f5e0893046e40616114a018d071c838f405ea0ddf00b1815a40126021d06fd837e41f3a0dc306e083e4c15ce06d1071880a5c030a018707c5840841f1e0f9507cc83e7c1f460fa9015980cbc066a062503448417c1c8a05cb071b80b74054a0639034d81a840d4e06a903568396c1cae0e4f082e81f24102e08210596826b41c8603cb0054418e60cde0675023b8121409160e4f072581f2413ee08ed031c8396c151e08e1863e82b720c730633031c818d411c108ed871c81e6c107e080f04768236617de08d88470c38dc02ea0e3f06fc820fc00560e5702e68184404a20517011ac08d409cb04e5026a4172e1ea60b59071c839041c7e0fe9000482bb414fa083f0407837ec1b8608e10833819bc0cea047702428122409160e4f072581f24102e082104fb81e6c1eea0faf046c824f41f660bef03f183ee41cae0a8107df80ac415ba0fc5063e83f2c1cb60fd10319818e40c6a0fd7081c83f6c2056103d07ef840cc1fca102d07f6840941fe60ff907ff8401420161011080b840742036051702e58184220cf069b035081aa40d5a0e5b072b8393c151e10648159c38f4107e080d01738396c056606a1072b823b40656052b871b8248c0a21032b816e80a94065502978718838f405ea0ddf00b1815a40126021d014b8390c07960069005380704042a032f010880b9c03aa01d7072d806cc036e032905ab8147c0a4a052b015281aa40d5a0e5705d0838dc1c9e0ad10832c248c20c70bc9062240a5e1c620e3d017a8377c043a029701738396c16ae02b3035081a9c0d5206ad072b8393c165a0c8f84fe82e8205670e3d041f82034064e0329015280ac4056601f5059ac2cd41c6d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1d905f1807040506027b06a182a2c037201bd02928218c0e260e4285f1c377c0126021d040782034015200af01e580f440e2a0e43072982f4e166608628143c352c1a9e029b00c1822241bbe021d010a8085c050e105f013d839141a860c7d00dc82a2e0e2a006903de829641c8501a3810e8068c03aa01e7005780854042106a3871c824c40611033380b180acc0d460297072b822240ad20ddf00498087400120a7d041f820341516017500ea807941c6e091b04688234c0f060e4902ea82f8c19020953017a80cb4066602108545c058c056606a3014b8395c0ad20ddf00498087415160e4501e38417c127a01c1024281224036e0e4b05e9801ac00c60d8d83cd829040f790a8b80b180acc0d46) (ReplayFast.packedGroup 1 0xd1c395c0566088900b1815a41bbe0093010e8203c101a0183014d80ccc1a9e0d4b00d180a1c0422))))
def a1 : List (Nat × Nat) := [(177,0x1fc0af051828413209003f81d809e02f), (194,0xf005c02c014609904802000dc05001800a004000e), (195,0x77033817c0b005782a814c09e048022810c00e), (198,0x3f81e00ce05f02c015e0a304f02400dc00e), (209,0x7f03e01820b8057828c13209003f81d809e03e01b80bc052020), (282,0x2c80e406a033019008403a01b00cc044012), (289,0x141078028c120080037013c05e020), (331,0xfe07c03041720af051826412007f03b013c05e020), (345,0x7f03801820af051826412007f03b013c05e020), (388,0x3f81f00be05c028c0ec036), (403,0x74036019e0c9047822009e048), (404,0x6b02d813c09704902180ae037), (405,0xa0030008203e01a80c0052020), (522,0x6b03380ec06e02f01600ae050027811802c00e), (626,0x4cc0e406a0330190084022), (661,0x3f41f20b80590290146034), (741,0x8003041700b005182800f8040), (742,0xbc05c02d41640a40508264112034), (786,0x8883580ec05e02c015c08c016), (796,0xb8838010006102f01600a0020), (849,0x7f03e01820b8057828c0ec036), (854,0x1ac09003b01780b0057028011806002000b004401c008), (985,0x10006082e01600a305002040fe061), (996,0xd604801d80c205e02b813c09202f014808002c011), (1132,0x7c835c1700b7059029812c036), (1136,0x7e83c41c20de06e03601a0060), (1141,0xfe06082fc1700af051826412008003f81d80dc05e02800bc04000e), (1142,0xf906b828c132036), (1153,0x8883f010007d03a01b00b803c), (1174,0x8883f010007d03a018409a03c), (1182,0xfe07c03041700af051826412008003f81d80dc05e02800bc04000e), (1238,0x8003c41d80e80668324160070), (1246,0x4001e20e80668324160070), (1252,0x9701b807c030017809801c00d), (1349,0x3841700a905182801320960148060022009), (1434,0x7e82f01700b2052028c0f0034), (1478,0x8003c41d00d006782c015e070), (1491,0x10007883a01c20cd05801e40d2029), (1513,0x7883241700b00548298148088), (1527,0x3c41d00e10668304160070), (1607,0x8003c41d80e80708324160070), (1730,0x8003c41c20de06c0334140060), (1732,0x7883841bc0d80668304140060), (1734,0x70835c1700b70500264110018), (2097,0x8003f41f20ec06e02f016a07c), (2098,0x4001fa0f9076037016a07c)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3dd0115807dc123e080f040681a0c014e08f700d3806ac10c6095d04a982ce4126e09390498832041aaa0e57072f838e41c9e057d02b0817ac029a059302cb8166c0d2200e706a3c11d40cdd00a787298247c111200a70472823c411fa08ff071c838dc1cae018300ba81e74036a059302c1815f40ac20c83072f8345e126e09568053c394c123e088904ae8254c126e09390498831ec19060e5f071c8395c0ac205eb00c180a6c0f3a058100538164c04220c0180ea806d20d07088900388385c030a00690721820bc16ae0e5300078391407ba022b00fb8247c064a0319018f805841a2a0e4f064081a0c1cae079d02be8164c0b360d51052c82e6412be07bd049b824c41a8e0e5f071c817ac17bb0183013d42e6611ca08f1071c838dc150b0183053fc05d4036901858718823dc0309079d8407820340a3a051b03cbc21741c610683868a8385c1ca6022b0444838fc1bf20dc10015823f414ba018504af81ef41aa2005f002c824dc12620d4700118397c1c7204df02b08060c0b02059302cb8166c0422027b00ea8071c0be605f700da8145409a90081841e8203400fe008107228187e001e088481b0c2b9c14fa0c7b063f82d1a042f0e57072980f440a36057f00b1c18c41d4100a7872b820fc101a0217030f806d40c16061100ba810041c6e0e49048d82f7411a100a3805181a8c06020e5700b1815a41bbe0093010e8029c06c20183028d815fc0b120d5300ed807a4042205cb810b806d206c30e57044482b9c14fa080f0406838c410c2085f038981474168e058905cc835dc0a9605ca8053c028c0d460301072b8029c1112016302b48377c0126021d0573829f4101e080d02c68164c0b2e059b0348819bc08ee048502448122c1c9e0e4b05208039c0156007f00ec839140422018307188218410be0713028e83624168d00e7810e838fc1bf20dc100158039c030a0183002f801640a36021100118075401ba106100da40616101e080d08214028e014e088900b1815a41bbe0093010e837e41b82083f040782034030a0e5301e881a0c19120c7b07278396c08ee016100a6805540a96058102c5816340b2a06910337819dc060202cb00fe8080c12720637071c823b411b6011104ae823741c960c01008d807d41236079d03cb838dc031a036100518345c03e2086304a0c05d41c61036186ef8024c043a0e3f06fc837040da2002b0055801ec0046005781b08015a0d070ddf072980f44014e088900b1815a40126021d057682b9c107a080f03418255412be015906b580584123e0b8b00c68393c1cb608a3052e8152c1002080902c081ef415b60ad702c683454136600ab003f839120d070ddf072980f44014e088900b1815a40126021d040782034127209310497824d41c720d8507278297414fe015906b582504150a048b0337819ec0d06069102c08076c03de021100558060c1a2a0c7d8430838c2150b0e4f0729822241bbe021d0576829f4107a080d06fd8370c0d920adb056b826cc1c8a0a0f003f815340b02058d0055834540f7607f103f182a0c16e10a7f87278394c11120953063e807d41236091f071b8396c0a960581032e81a440cde048b056d829fc150a0e4902edc176c0c9d0d85872980f4408ee016103378254c0d22091f02c08152c1cb5018580538222402c6056906ef8024c043a0e3f06fc8370400560c87014b806141c9e047701e780584029a015504aa831f412720931008c819bc1c72067b03418060c042201c500ec8350e022200ab05d1c046c11d7005f0159c016400450185844480a5c190e016302b48377c043a0a5d00c280acc1106091b048e8244c1c6e017504758255405ea0d7306a8835dc15ae0ba1024582cb41662066f0721819fc00d201ac8475c22241bf60dc3049a8224c0fc60ba506c781a6e15ae0961056a40ace190e088902b48254c12be02f506b9835dc12620893056b838e41746048b08278090e0cfe066e80c2c29741112029706438029c02c6056906ef8024c043a06d1036480f4c13ee09fd07228390c00fe006900558070403f20283033d8061412a6095f00ac80bd41aa20931033781c6c1c72048503de8060c1c96079f013d40616111202970643807d41106091b048f838dc1cb6017502a9807c403f601b706a882cbc1aa60955044982ea2014f088900b1815a41bbe00930004829f4056600a70644823f414ba0185012180a5c0d36095304aa831f41106091b048f824c411260e37071c805d403060d4301e8836441b1e069704758122c15b60ad7053f82e6c1c920c1905efc178417bd0d4386ef80874174a0ba904fb82cbc16620e4500da8070420bd069b8644822241bbe0093010e820f4101a0d7306bb82a041a86069b072d8247c16ae095f0442824c411260089071c82e94175203d308278070401510d43817a815a41bbe021d019680cbc0d12105f03378391409160d848540c20fc101a01f5017080b741cb605118288838da04870163005380acc19120185047e822240ad20ddf0049808741ca603d1034b8090c150202f50196807ac03da00a90646c16340b010a8180b182224056600a70644823f41ca6069706ef80f4414ba056900498087412a60955063e8247c11d60e5b023b8122c0a960adb02c082a040b1a105f072241a5e0d4e069680c2c23f41112056906ef8024c043a0715014b8394c07a20185019081a5e0d2e05ca838ac22240e2a0e3904988255412be02a5048d838da0e2b028b014883eca052f080f0406838c403470b2f042f4029e0566088900b1815a41bbe0093010e82b9c14fa080f04068395c052e06a301808068c1c620861042f81c540e260e4301e58149c014e104705a380cbc06fe06170646806f40842066f023b8122c15b60d43014780a541f670e3706a5c246c12a50d43872b8182c085a0e49053f831f4151a032d01708396a18fb088906fd8370c12a6095505f1c247412260695849a81f8a084306a1034a8172a066703570143c108406e501bd8721810fc1482037301ab8392a03470297035180c040345) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x443871c8397c1c9e0c8106e0820f4005605eb0221835240333027b013e8066403e202cd00e5814ec1a8b053f033a4110e1c720e1707218393c14b20dfb06e181b440c16061102008392408860a8d03bc8035c15b607e3055081e8a1517088900388385c030a006b00348390c105e0b5707298003c1c8a03dd0115807dc123e080f0406823dc034e01ab04318067416720e57034180c940632016102be8393c0b360c8105458257c1a8a093704988397c1c720d5582f5809ea0d070e57070b8394c123e088904ae8254c126e093904988320419060e5f071c8393c0afa05eb02cd818c404f6060b0533810740f7a00e783cf8392a014f088900388385c030a006b00348390c105e0b5707298003c1c8a) (ReplayFast.packedGroup 1 0xd6b87248352602ea00e780658092201af00d70073406660d22059b02ca838e41cbe0dc1041e800ac0331))))
def a2 : List (Nat × Nat) := [(43,0x106043015c09e02600b0038010007), (64,0x1fa0bc058028c02200d), (81,0x3f81820b8057828c13209004001fc0ec071028013c07002f), (83,0x1fa0ed06082bc14602f010804401c009), (107,0xa304c825c06e017), (115,0x13405a02540e805501e00e006a024), (177,0x17107c02000fe07903a01a006e035), (194,0x1820b00518264050009), (204,0x17109503f816c0a304001d80d803e01e00e006002e0148058018009), (209,0x7c83c41700b00548298148028), (222,0x5201c20d9064028c132079034014009e008), (267,0xf8078028c10007f03a01b809e03701a80c0052011), (289,0x9483f810007f03b01b80bc03e), (323,0x14806401e40d0057028012408c008), (331,0x1f20f105c02c0146028), (345,0x10202100a40440120088028012004), (409,0x14806401e40d0057028013c092008), (432,0x4041fa0e90640304146068), (528,0x10006082e01600a305002040fe079), (545,0xbf05e02b013609604a81fc0fd06082e816c0a3050027812e09504001e40d8068030012008203e01e00e006002e0148060018009), (648,0x7e83e41780b80590290146034), (741,0x9782a00d003801800a404c024), (749,0x17c07e02000fa06c02e0154078035), (783,0x3f419a0bc05802a814808c), (833,0x1fa0f807803241820b8057828c14008803601a00a004001c00c004c018), (842,0x6d030417e0ba057827012408a), (843,0x10006082e01600a305002040fe071), (845,0x4001c20db06c0340140060), (906,0x8003041700af0518280072029), (971,0x3a01600a6052028c110028), (974,0x1600a304401e40e2069), (1141,0x8101080520220090044014009), (1184,0x54028c06a025), (1343,0x9402a00d003801a80c0052026), (1344,0xf905c028c08203d), (1346,0x12805401a007003701a80c005e029), (1349,0xfd076830415e0a90518084022009), (1484,0x4a01820b9054028c13206801c00c005e029), (1489,0x8d81080520220090044014009), (1518,0x13605b01d807c03801b80bc052016), (1519,0x7e03d41e40e406a02d00aa035), (1521,0x3681820bf05e82bc12408a), (1536,0x9402a00d003801800ac052026), (1598,0x2e01600a6052028c110028), (1606,0x8883c010007103701b00a0030), (1675,0x8003fc1820bc05802bc140040), (1697,0x8802400b405002100e80600290110078038012008803801800a), (1698,0x17e07f02000fe07603701ac07c02b), (1699,0x17e07f02000fe07603701840ae03e), (1700,0x13405a02540e805501e00e006a029), (1701,0x4001820b805a82c0140040), (1706,0x13605b01fc0f203e01c00dc04c016), (1717,0x2680d405a028c12a07401e00e006a029)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdb9056d43ee61cb6091f071f837e41b82002b03058183c0a36050d0289816bc1c6208ef071b8175c1896064303238310609aa04e10088429861c9e0441021182b6c155a0e4a8045c222416ae0e5300fb8003c1c8a03dd07be824dc1cbe0f57049c82fe40456091f041f82034105e008b05308254c18f60c810641831041cae0e4f02f5816040c6206910337812441f0a060b014783ece11a20e3687c2c14640a36079d072181c4c1c610f5782b083d5a14c30e53047f823f411e208f7072b838dc1c62069d00ba8146c063701ad00a9c164c0af9008b8417807dc16ae0e5300078391407ba0f7d049b8397c126a092f0498824e417f2009b03a4808ac1112091f004082bb415ce083d040780c94063e031b00b08054c128e094d07278022c1eae089d02c082e2c0b3e023d04dc8297414a20a61052c8395c1c920e43028c82a460682037084dcc2b5413720ada811ec37ec1b8602378548807fe150607e28045c393c1cbe0b5707298003c1c8a03dd0115807dc0116009300ff80814041a0e4702c0816540b36069100f8808dc0bd605f902fe8395c1c960a5d055482b6c18860c1e811bc397c1c7e0df906e0820fc005606750337809fc08a602cf02de804440236023d0011805ec046d0f7d83a48394c0456091f0444820f4101e08a106b380814041a0e17041783df4064a031f00b0816041c9e059306408257c11fa08f7072b838c41f07051b00d743df61ca6091f04ae8255c11fe08fd047b8320c1cae0e3102c08146c1eef059305cc42fe60e92091f04448002415ce083f041e8203c1c72093104508228c01260e4705c28359c1c2e082f04728257c12ba08db07ba831ec1af60bf886b3c247c02ba015b00ac8393c0f3f0c8104ab4036e1bbe00a703a48396c16ae0e5300078391407ba022b00fb82224107a080f005081e7c1cbe08d5006d838e4126208a10104807fc041a058102ca816741ace05fb04728238c1c2e00630718417ee1c720931072f8247c1112083f04078236c1eea0e4b02fd81a8c18f6095b06b4c2a0406590d67871c824c41cbe0b570729808ac03ee0889048f80204107e080f04748236c1eea0e4b02fd81a8c18f60f5d04ad8067c150201f0806dc22241cb60b5707298397c11aa091f006d82cd4030a0f5d070b80a7c1cad0b35841f820340536029d014582cd211ab0c83034e81a941cae0e4f07ae8018c1c2e08fd041681a5a0f3f0ddf0444820f4101e093704508228c20be035185c28391a01b70043072d82d5c1ca6000f072280f74045601f704448203c101a0e5f01a88082403fe020501068023c0b02059b03188036c1c62018507ae8385c1cae006703ce817ac10c2060b047180a0601c2027a806dc2d5c1ca6022b00078391407ba01f702c081a440c62059b02ca8164c1cbe002b06e0837e41c7e0889002e8008c01ba091f0040801ac00d200630721810240f3a05eb033a819bc08a6023b013f80a041ad200db03058192e080e00d8811dc08ec02360df906e0820fc005602cf02de808dc022201750171807c208130e17072f8247c11120e57063d8298c11fa03a902fe819bc081208d506b38256a08130e5f02fe8385c1bf200090573809ec17ea079f02048036207530e57060d8307c1672052305e4806d402ea0e3681a8c397c00560dc10021837e41c7e0889002e8008c013e0749072d82d5c1ca6000f072280f74045601f7048f8020415da0ae7041e8203c1ea6093907ab81604113a05a1034882e2c0c96009901d880ea40cde039501c9817ac0bf205fd01a88395c1c960e49063d83d74178e0a3b00318307c1ee308fd070b4192e1cb60b570729808ac001e0e4501ee807dc0b02069102d08397c00560dc10021837e41c7e005d001181934123e00810081804140286066f0338817ac0be605fd072b831ec1eba006900318390c1c2e0a63047e8307c178e0c3d07248192c1ed7053d07b2c0e541ec7035101c943d76101e080d07188061411f20e1700338218200bb005d002f83d6e030a0e1683a4c025c0e910f57841e8203c0ac6055f044e81d260e920e4687a9c397c1ca6083d04078227c0ac60aed0573820f4101e08a1044f81d2417150a8b8031805d403160e1700ccc23dc036900a786ef8396c16ae0e5300078391407ba022b00fb82224123e0081071f837e41b82002b0054802ac00e20e1700c28017c00b2006900118390c09be006b005382a2c033208e50478823f411fe0e39071b8395c02ea079d07a98397c0d3a057d02c9818c40d2201b500c5817421ea70e37070b820bc1bbe091f0444820f4101e0dfb06e181b440d920937063482284113e095705c2805840e9a0e4f03ba8200410120a5903e182b6c151a0d91872481e360196078c82e8c395c1ca60889071f82bb415ce083d0407800ac1cbe05eb07508182c0ba605d102eb8171c1c9204d502aa836441e9708a1044f83d0e0e9e0b8a86c8c397c1cb6091f04a2824e40cde067502488190c1c9e0d8f85468312a1b13104b082442f061782104486c2c3d2c20810d6b87a9840f2177f0f57081b42ef61eb6103085ddc3d8c20510bb987c283e0a17670bb307be42ed6176a0f7685dbc2edc1ee1044585dc83daa08870bbb07b240d56177a0f5c81a7c2efc1e8501998444801c41c2e01850035800ac1b82005f06fc838fc00b2002301aa801a41c86082f05ab8394c001e0e4501ee808ac03ee091f00408066412ba0953049b824c418f60c8106418397c1c720e57072780a6c0f3a05eb02be816840c62060b030881004092a0e4901c8813c40633096d01a74066611120071070b8061400d6002b06e08017c1bf20e3f002c8008c088a01cf00348390c105e0b5707298003c1c8a03dd0115807dc123e008106fd81b44064a0319018f80c6c02c20e4f06408296412be07bb03de824dc1262092f049a838e401ae07a300cc8148c0a360e57060d8306414520c43056d406661c2e0e39006b8397c1c860e4f052c832041ca6057d02ca816640b36063103488110c1cae019902fe8307c17960bc905e3835ac1c6d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6bf044e8008c1716034b05ca801040d7201bf012b819e4036e024d0053c09b40cdd008b84448396c123e0ddf004082bb415ce083d0407807dc16ae000f072983914045603dd005381d2401b600a5004d82fe41efa0937049c824bc126a0e5f07ab8022c1c2e015d00ad8056402a20e4f0640808f412a602a1060b81a741cae08f907dc838c40b260583028f8390c14ae0ad504f083f2e1c8e0fc585c583efe0126089c860bc0a841cb60e4f06408397c1ca6058102c9818c40d220fb9072b817ac0cea0c17033743ee61c9e0e53044482bb415ce083d0407823cc11f20e370718805d4035a01b7028f8060c1c86089d052b836e613720b8a860bc114c1cb60e4f06408247c14c20fb906088305c1896) (ReplayFast.packedGroup 1 0x36e01820953049c824c411f20c0d071c838c415aa0adb0111805d413ae0a6f072381f8c1876048b01e981cdc0c8e0645005583914022207490049802340236))))
def a3 : List (Nat × Nat) := [(46,0x1820b00518044012005), (69,0x4401da0c1057828c12007c), (83,0x2fc0fe04001fc0dc05e01f00dc066027), (109,0x8804001fc0fb07c83d41e40ea07303841b80c105f82f01740b405802bc1540a6051828013c092048023411408403f81f00f007403701800aa04202000e006a02200f00700320120088030014008), (169,0x9483c010007103601a00a0030), (204,0x2500c105c82640d003801800a404c024), (255,0x7e83841ba0ba04f027012408a), (283,0x3f41c20dd05d027812408a), (285,0x96040c14607b036016806603001500a403c00c), (286,0x1fa0e106e82e814609e), (320,0x26c0b603b016407c03801b8098032009), (396,0x14406a83240c80540240114084004), (397,0x7802a010007103601a00a003801800a4048008), (423,0x86e259), (424,0xff07782bc14604e), (426,0x90e269), (468,0x25010007e83d81b00c905c028c0f007101c00c0052026), (516,0xbf04d825011607f03f41920c1057828c10007803881b807c03801b80c005e0290130078030006), (545,0x93626d), (546,0x95e26f), (744,0x5f82f016207f03e01e00c105c82bc14608003e01a00cc03801b80d405c021), (765,0x14007f03f41820b8057828c10003e01c00d8060020), (805,0x11604b017c0b201e00c005c024006), (932,0xaf051823c02200f), (966,0x6a02d013809504902100aa035), (975,0x7e83841820be05e02c0140040), (1130,0xfd06082c014608103f81c4022009), (1244,0x8003bc1c20dc06c033c140060), (1328,0x10006e028c140079030017c0b2019), (1349,0x12806082e414606803380e006e03501800a4022009), (1352,0x14806401a00b00550280134092008), (1434,0x1fa0bc05180e406e029), (1497,0x9d627b), (1498,0x9ae277), (1499,0x986275), (1500,0x9fe281), (1501,0xe36267), (1502,0xe5e26b), (1503,0xe86271), (1504,0xefe27d), (1532,0x7e830415e0a301b008402200f), (1568,0x3901a80cc06402d010807402200f007002400a), (1715,0x7e830417c0b00518084032011), (1716,0x2800f905c028c10004101f00e0060020), (1717,0xeae273), (1730,0xed6279), (1732,0xf2627f), (1735,0x8003f41f40f4070835417807c), (1736,0x6a02d014609c04a8248108035), (1756,0x8003f81e00ef07503981c20dc06c02800dc060), (1953,0x7f03c01de0ea07302bc11e06e), (1957,0x3f81e00ea07302f81600af05502980dc02e), (1961,0x7f03c017c0b0057828c05c00f), (1963,0x2c015e0a303f81c40de00f), (1965,0x1820b005180a0030009), (1966,0x3e41820b005180a0022009), (1969,0x14c06601b00aa050026812808a00c), (1970,0xa603300d8055028013409400c), (1973,0x14c06601ec0d806b02a814009a00c), (1976,0xf906082e4146018), (1979,0x5c41820b9054028c13206801c00c005e029), (1982,0x7e83c01820be057828c0d8050010804401e008), (1985,0x9402a00f207101c00a404c008), (1986,0x1600a304c81e40e2069), (2009,0x3d01780b80590290146034), (2012,0x25010007f03e41e00dc06082e415e0a305002380dc06001c00dc060008), (2015,0xee05802bc1540a6047013c02200f), (2018,0x1fc0f0075039819c0b005782a814c08e037013c02200f), (2021,0x1fc0f0075039819c0b005782a814c0a304701b802200f)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x477023a811fc1c8e00990725825e40412020505168035c04f50fd1834f8247c1bbe008106e181b240fe6073b054d82a541c920429024e818bc1eae0e170472823fc11e20e39071b83f2e0bd60f7182e98183a1eaf080f04068019400c60067015d8390c1c6208e3042e838e4167e03e182f58182a057f00db040682224107a0e5b048f8022c110a0ddf0040831ec130a02bf047e830441c2e0c45033c80f641c9e03cf01aec056c014902bf86ef80f840e920e5b063d8036c123e0889041e8203c057e08a106be8256a057f0e5b00458036c057e0ddf01f080d441cbe020d04448261418f6080d041e8247c110a008106fd8370c0d9209390498824bc126a0e3902f580d7412a60421054083d5c0e7607e305448312418560a6f033a81a24065a0161072782b6c181e0c4487abc396c18f6091f000482bb40fa207f30624810261b520c3a81aec377c07c20351072f8036c12620e3902f5824d4125e0939072d8022c057e020d063d820341112083d048f8221401020dfb06e181b240fce073b03f182a2418920c4506158302c181e05e305e482f1c1c9203e906c880d740cf2006b070b81efc105a00d7072781a7c08520675034381a4c04f6019b030a40d76101a0889041e822141b8606c903f381cec1bbe015d04c281024014a03cf01ae43646101e080d042f838c2057f0c7b04448247c1bbe0081015f81444051e0d91068cc24c41c7100db8045822241cb6091f06ef802041cae0c7b01f08083406a200db0480814441b220931071c82cd40512028d07ae8346412a50d9184808377c1112095f04ad80a94054e0f5d068cc10241c2d0511841f820340a21035183a482224107a080f049b822841146009301a8408360e920889041e8203c066e020d072f824dc114103e184448377c130a0e5b063d82034107a091f00458221401020dfb06e181b4407c200ab005483d740cf2015d0035801a41c2e01bf0721823f41262092f049a8298c12a60e3903de81eec02c200d703f68393c0f4607e301ec827ee15420ada81f0c396c18f6080d0444820f4123e008b04428377c010203cf072780f64188a0d1904fd80f841c890d1987278377c130a09d5070b819e4015e083700ac82b5418130c0d04a942756105a0a5d056a40cde107a080f03a483d5c041a0e5305be8227201b7088906ef8395c130a0e5b063d82034107a091f00458221401020dc303648036c0fce073b00ae80cdc0cf20409005280f3c1c9e03d9040d8312406ba0c4484c2c088c13aa08f9071840d761c9e09fb06ef82224107a080f06fd8370c0da206c9005781d24013a0e4701ae81f8c125e08a3068c82dec11f20c0906068394c0e3e0add01f28270413320e4281aec391c1c9e0ae7072081b44134a0aa3056e82744147e0a5704c28392c06ba0e42868cc02741c8e074907278397c1112083d04078256c114208a30540808241afe0b7b072980f940d4e0e4301968295c0d120add04cac2acc0ce1040986ef80574111208fd0416827541c9e03cf005240cde1bbe00db00ae820341112083d072d8247c0116088503f38395c18f6008104078385c11fa082d040a8393c079e09d50054802940e92004304ca8256c114208a301048024c040a008f019b8391c16f60e52819bc395c1c2e08fd0540822241eba006907218298c00560dc1002e837e41c7e0023006e827541cbe0c7b046a80cb406620337034480ea408120d7b0476819bc182f04750725426561bbe0889072d8247c01020e57070b823f413aa00a50406820f40116088506e181b240e760c7b06fd824e41262092f03f182a2418920c450615829bc000e0bc905e380fa4132909d58111808ac052e0e5284cac38e41cae0e17047e82224123e0ddf004082bb415ce083d0407837ec0da20f5d0111801ac00d200a9072181d2414c607bf006b81e8c132a09f304ed83f2a132b074904448395c1eba00690721801ac18f60aed0573820f4101e099507238024c113a0b8b05968306c1456099884cac1d2411120f5d00348390c00d60223072f825e413aa099904e882dec167603b10729823540afe06bf8348819c207d30e49071b837ec0d92078c80aec20bc02ba0e16806dc397c1cb60e57063d8377c123e0889006d80fa402c2015b07b88254a07d3088906ef8022c1cb60c7b01e78247c0d7e080d041e8221401020dfb06e181b24132a092f049a802941eba06790035801a41c2e0e43047e8298c0f7607ed03f181cec15120c4505e482f1c1b220e3681e7c0f3c07ce03e907238394c14530b7b05d24265611120ddf035f820f4101e095f04ab8239c11fa08f3047c81aa41c720e17071b838c405e60679016e805d4015e032d03a480cc4114202578102806da01b70889072d8247c1bbe0e57063d81afc101a083d00458221401020dc303648393c01b603d906228095c0f9e092f039d8257c11fa0c0d070b82b540cf209fb005240f661b8606c903f982a3c0e75025787278396c18f6080d0444820f4123e008b04428377c0102000905768203c18920c45012b81f64126a0c3b04af8255c1afe0c0d04508202415b5025786ef81afc07b20679012b41afe04460227071881ae611f2095281ecc393c1bbe0dfb06e1802bc014a009d0723827ac15b20ad505518295c0fc60e43039b80f641c890679803183d7204af0e4f06ef8002415da0dfb06e18385c11fa0a5d04a982b5415b6022704eb829bc1c8e07e3061d80f4c0fda00a5068c81eea01b70e4f072b8377c1cb6088900df824bc126a023d006d406fe18f6091f06b383dc412bd00db872d8247c01160e57063d831241c9e0e5f040682224107a088506ef8002415da0dfb06e181b440d9200db070b823f414ba0953056a82b6c13ae0a6f072381f8c1876048b01e981cdc0fda0ac303dd81f0414520d19060d82654141e0b2f038d4036e1cb60e57048f8022c18f60c4505e38392417920e3705e5831241c9e0e5f040682224107a088506ef802041c7e0df906e08002415da0ae70407837ec1b8606c900158056400e2014900a88036c1acd) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x93905bd8391c1fa30477059fc19bc14ab068f024f4285611120ddf004580f3c057e00db0406820f41cb6091f044280204101e00a900528083406a20e5f034f83f44188a0a15070b8019400c60067021b83d5c1c860e31031882174167e0b3302bf8394a142b002b06e08222400ba0df9071f8010c004600dd004f80d441cbe020d03a48002415ce0a7d047b823940f8e08ff00c2823c41c72006b00348018c1c6e05eb07218175c17ee0be1052a83f941fda0143023b811d408fe0fd70723802641c96028504bc82e6414660529050a8266a1fdb0e5f071c817ac0d3e004306fc819bc0d0e068f03498127c1d42041d00cd809ec027600d7006c43f96111202f307efc24e412ad0fd7871c837040286) (ReplayFast.packedGroup 0 0x1fdb083d040782284113a))))
def a4 : List (Nat × Nat) := [(109,0x4401820af05182400f8078), (174,0xc10518284042011), (223,0xfd07c830417c0b00518280042011), (262,0x1820af05181bc02200f), (299,0x2500af05400e006002f014809001e008), (351,0x4401f20c1057828c12007c), (411,0x2c015e0a303f81bc02200f), (424,0x1fe0c1057828c02200f), (430,0x11004801840a003000c8044018008), (487,0x8003b01600af05181840a2011), (492,0x3f41c20dd051824011a00c), (496,0x17807c02000fe0790340160070037), (500,0xd405a028c138095), (516,0x1fc0fb07c83c81d40da06082e80f2041), (648,0x1fa0f905e02e0146034), (828,0x3e41820b00518064022009), (860,0x8003e41820bc05802a4140040), (863,0xb883f810007f03d01b80bc03e), (1218,0x1f20c1058028c062011), (1226,0x2fc0fe070837c19e08003f81e80dc03e), (1258,0x8003e41c20dc0680304132060), (1277,0x8003841b80db06c035c140060), (1290,0x8804001c00c105c82bc14609003e0184060020), (1300,0x8003c41d80d006782c015e070), (1322,0xbf838010006102f01600a0020), (1439,0x7f038010007f03b01b80c205e02c014007c020), (1540,0x10007c83d41b20c105e02c0140040), (1547,0xd605181fc0c205f), (1676,0xc105f82bc146036), (1736,0xe805c02c0146028), (1963,0x17807c03041720b005182000fe07902c0064022009), (1976,0x17807c02000f207602c0154070035), (2021,0x2f00f804001fc0f205802a80e006e035), (2024,0x7f038010007f03b01b80c2058028013c07c020), (2027,0x13608703d81b00c905b02bc14609904701fc0ec06102f80e001e006), (2031,0x8003041780b0057828008003f), (2034,0x8003041780af05001fc07e037), (2038,0xfe07883801820b0057828c11c08003f81d80dc06102c014005c020)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7d7049a82024187608a106bf8255a0137088907278394c208a0e47024a8247c1bbe00810406820f4110a03d904078026c2082009104fe82e84174a0b3305bb838c41cbe0223005481d24012608a1049a8250c14a1009186ef82224107a080f072180d0c015a00a503a48024c044608a107188250c11ee0e17021e80d440121034382388054600d20f5a8048c397c1bbe08890004829f4107a080f0056802940e92009300488088c11420e310498824bc11f608ef047b838e41c6e0be1070b817ac0c1a06190313803a4017a0342804dc22241c9e0e5308228391c092a091f06ef80204101a083d044280f6400120a7d036881b2402ba009b070b80aec0292015106b3811c4126e09310497824d41cbe0e3902f5836ec11de0be105288390c0e3a043d01ac818340c4e03428822c2dec1fe709e705d240d66101e080d029282cdc10b9034387218397c1c9e0e3f06fc8370400120aed001580dc406660373072580d64146e0adb056a829bc13ee0c3b07228190c0c820647032280d0c18810dbb871c8397c0bd60e17015d8394c092a0e4f0573829f41c620905080582f5c1c8e0e490218815a40c1a062705288390c16820371082e80d041c890a5184fe82b6415aa0a6f0245828f4158505698729814a40a4a0dba824dc27f41c85009b86ef805741ca60e4f0444837e41b8200090576829f4107a080f06e181b2411ee08e5047f823c41c62100b071c838dc17c2022300ba8391c14a20adb056a829bc13ee09fd039d8390c022607cf003481494015601ad03a480d4401360093030d8397c187608a102f58191c0c8a0947030680444087a02ad80b58059a014302bf006d820341112083d072d8247c0116088506ef80204101e0dc3036880f3c014203d9062483114092a02ad072983fcc02ba016100ad812640936049304ab8385c126e09390498824d411ee08ff072f838e4201605eb07238183c0d26066f019b82df40ad2074d044e43fce1ca6088906ef80f3c20820ff30343802a4014a0e37010680d4408e20e5f070b81a7c11ee08e503e38402c1c720fe508224411e0d26066e87f9c377c1112083d04078088c043a0e310471823bc11ee0e39071b8385c1fe600ad03a48083406a208a1044e8397c12720b7b034f841161d4205eb072381a4c208704770337441061ca60ddf0407820340da206c9081e8029404460e31047b82cdc10ba0ba104fe81c72207b0e5302388385c030a00690294836ee191e0e428238c018c1fe502ad86ef82224045602ad03ce83e141c2e015b003380292055b0ddf011581a1c1c6e02af035882224055a015d00b08126412ae0609049b824e412620e5f0238817ac1c7102ad86ef808ac0d0e0e37035882224015200a5010680d441cbe02ad070b823940f8e0e3907f283a840bd604708156c1ac404560437003183fcc055a0a158318815fa0d0f0ddf0478823bc1c2e0e3100ad8175e00c600a4824ac175c17b60e368238c377c04560889031881a4c08e204930054808340afe0dbb033a411c60d26063106ef808ac1c7e0df906e0800ac0cde0673019b8156c0aaa06410323819141b7600a902be8053402aa054906204066e09c204d48050c22241bbe008b01e780afc01b60e5b048f802041c7e0df906e08002415ce002b050a8057402c2015b00a68055412ae0e17049b824e4126208f7047f823c41cbe0e390718838dc0d3e05eb011182fdc014200ab002e8016400d2002307218046c06da04df00cd8146c092a06870238819bc0cfe0691034982a2c0b120ea102a48150c0c5305c7026a4125601b60ddf050a8056c1c2e08f707188066c0a36002b06e08088c11120e5b048f80204011603cf047f823c41c6e00a10055801641bf20e3f002e8008c09be011b00348390c00d6000900b08057412ae0931015f824dc15ce0e39072f817ac17ee0175034f824e402aa014d0406820f4110a056102ad815540abe0e470238812540c52057d00f68152409aa05c7011883a841b7b06210128418a60c62069102e8412561cbe055f0723815c409290471871c817ac0d3e0df906e08124408ea047f02388182c1c96011103118291412f2022f05168035c04f90495872f817ac0d3e0ddf00aa805341bf20dc1024a8182c0c3a062f0349812940ce6044d008880b6405a201f0824ac390c13c60e5f02f581a7c1cb60dc3036481074092a043902148392c1c92097904ce825a412da0e45039d80e440fe60629034583124188a0ea106de819ca0337002b06e08377c142a015b070b823dc1c62022304448396c123e0081004580f3c11fe08f1071b802840156005906fc838fc00ba002301b68058402ba09570498838e4126e0e5f049a824e4057e00db041e8203c1b8606d107298402c1c8e074d023b8066c0d0e0b7d081dc15a411390687872f8391c08ee0069072180164044605eb034f8396c123e0e3f033783ffc0cfe068d020e82a2c07660e4b028bc25f406cd019b87298377c00d20e430035838e41cbe05eb034f8385c079e080d041e822141cb6008106e181b240336052905d482e8416fa09f3033783ffc0e760687021c81fb404f600d703e1402861c62017506ef8088c02c20889072d8247c02ba09570498838e401b60937072f817ac125e093900aa80534057e008b010680284206e051b028b8394a206f069f00d6840c60c36067f0305840a60922066e828bc38c402ea0ddf01118397c0bd6069f01e782034107a0885072d802041c7e0df906e08002415da0dc30364800ac20160e47023b819bc1ffe067f0219806dc035a0e4300c58145c0a520ba104f981cec0fa207f30624830ec0c8606410808c191c0c8a0c408805c38c415ce0a7d05bd82e94175209e30802c14a416810fff872f81a7c1cb6066f034781a4c094a060f02e98175c1c920a99854c83112142b088906ef8022c079e00db072d8247c01020a150111808ac043a0e3107298238c11ee0e39070b810dc1fe600ad03a48083406a20e5f034f83fe60bd60fec87f9c38c4101e080d00328019c0f620e4287f6c22241fd9) (ReplayFast.packedGroup 3 0x34382978377c045608890573829f41c860b4101f280d0c11c600ab071c808341eb70fe50337402461bbe022b024a8393c1112091f0040820f4101e03d106dd83d6c1c86051901a18024401560749010680d4417f20093072f80a8c0bd60fe5044e81a74172a0611056c81a4c2083048b033743d6e1bbe03d101158393c111209fd056c82b5414b20e1707ad811c406b20351005543d6e107a080f05bd8362c139a089c86ddc377c1112015d04a18206c01520093081a4026e1112091f06ef80204101a083d04428393c07b20e5308228391c013603d301e58027417420ba5072182ccc16ee0e31011180d6402ba07c70057811c41c2d0359872f8391c1c9e0889000482bb4107a080f056c8294414de))
def a5 : List (Nat × Nat) := [(72,0x11008003f41f60f807a83c41b80c105c82bc14609003c81c40c004f), (77,0x4402000fd07d83e01ea0ec06082e415e0a304801e40e0060), (80,0x11008003041720af05182400f8061), (168,0x3041600a30248060022009), (205,0x46c0e406a0330190084022), (342,0x8d82800c00400108078038018), (417,0x17e08804001fc0f807883a41900c105e02e415e0a3050024010007f03b01c40bc00c), (428,0x2000fe07d83c41b80d006703241820bc057828c140060), (568,0x1e20b00518064022009), (586,0xfd07a828c0f2075), (589,0xf10708344146048), (651,0x14606b83240cc056024011c084006), (692,0x10007603841600a303c81c00d2029), (747,0x1100480140060029010006402200c), (788,0x16203c81d40d4066032010806a022), (835,0x2200c105c82d4146090030814006000c), (1290,0xbc83c010007103701a00a0030), (1320,0x10007f03ec1e20e106e03381920a004f01fc0c004f), (1356,0x8003f41e80ec06a82f00f805d), (1757,0x8803841820b9057828c142090028013c06000c), (1758,0xbc82d00e803c01c00d4064024), (1965,0x17e08003f81820bc057828010007f03b01b80bc037), (2038,0x7f03c41c00c1057828c11c08003f81d80dc06102c014005c020), (2041,0x8003c41dc0ec070833c160070), (2044,0xfe07883801820af051823810007f03c81b80c205802800dc05c020), (2047,0x2000fe07c03b01c00bc05181f00f207603701840bc05802800f8070035), (2050,0x7c03a41cc0e406402a00f2029), (2053,0x4001f00f1076033c1600af054028c0f2070), (2056,0xfb03f81ec0e406a033019008402200f007002400a), (2068,0x2fc0fe04001fc0ec06e030816407c021), (2072,0x12907f03e010007f03c81d80dc06803080f8070021), (2075,0x7f03e015007f03c81d80dc06803080f80700300148090042008), (2077,0xee05802bc1540a604701fc0de04f), (2078,0x4001d80e106082c014607903801a4022009), (2080,0x17e07f037c10007f03b01b809e03e), (2081,0x17e07f02000fe076037018409e03e), (2082,0x8003c41d80e106782c015e070), (2083,0xbc83f810007f03b01b80bc03e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd970469402be1c9e00650721811c413fa0e170416802b614b20ad4804ec01c4101a0889041e8396c123e008b04428377c010201490729831fc015a03cf072780f64208a031f0504831241c8e0ba5004e80f2c16ee00af07218057406b100ad872d805241ca60c7f00388036c1112091f06ef80204037a06270052802b404460227010e80c7c0e92020d01a8838c41b22095b072f82ccc1262069f0721838e408660ff88313c05740c33016104a9406f61cb601490729831fc00e202bf006d820341112083d048f8022c110a0ddf00408203c1c9e03d9082283124188a0e47024a80c7c014a00ab00ae82fe40e92035100498257c1cbe089d0497824d40bd601bc818fc377c101e080d036881b240446022707188364410c209530599820b40e3901bd872f8391c1c9e0e530406820f4110a0ddf000482bb41b8606d103648057408420953052880c7c02b20e17030c827dc171e073b06c881f440fda0569061d818441abe0627038d806f40f750619856a82b64148202af85378122c158501498038820341112083d072d8247c0116088506ef8020400120aed0407808ac0c320749010680d4402920c7f01578029402ba095f04a9824bc02c20d7707278227407b20b95062482b641b4e061d8537830ea055f0e5b063f820341112083d048f822141bbe0081040780f9c07a20e4f072380f6416f60c490451824bc126a02ae830cc377c04560071040682224107a0e5b048f8022c110a00810055802bc07d603e701ee805741c9e0e45064080f640e6e043f82e88312202930ddf0115801c4101a0889041e8396c123e008b0442802041bf60dc300a4810fc07d603e501f380f7407a20e430727839141c8e0c8101ec81cdc189205d100ae8206c015e074907a9824bc0fc60a6f000382b7413a20989039c417461c9e088906fd8370c12be0ad90497824d40a5f0a6f03f1410fe029200db072f81a741bbe022b003880afc101a0889041e8396c123e008b044280204014a00ab00ae82fe41ea605eb049c809541c9e0c8101ec8254c188a031f00ac812541c2e0f8502bf80ae60c620610812ac397c0d3a022b041f8203404a90149806d8397c0d3a0ddf0115801c4057e0889072d8247c0102083f04068052412720931071c817ac05720e4f01f38029404ab015b070b83e140afe06310348819bc092206130305809540687049507d940ae61cbe00db00a4824c41c7205eb044982244126a092f049c81a741bbe022b0038820341112083d072d8247c0116088500408320407b20c4901578029402ba095300ac835fc1c2e067507c281a440afd02af86fd8370c07d603dd01e8839141c8e073703f18085e14de020580038273a029300db072f81a741bbe022b003880afc101a0889041e8396c123e008b044280204107e0dfb0364805241c9e0c8101ec8257c12b60c49062281f9c02ba082d06bf802941c2e0d6d01f280ad41c860205071b8234c17ae0d3f03c8408161cbe02f506bc8393c00120a7d016e83594065a0be10344829340ce20d71056e405261bbe022b01f38029402ba009180b08257200e302bf006d822241cb6091f06ef8020400e20c6906408251418fe0e5f07278394c07ce022b0343838dc055e00a10048802940156015b05fc83df41ea60e1702f5807a4041208f707c2840dc1c6100a1841e8203c0137056102b18227a012300db04448396c123e0ddf0040801c419020e4f063f8394c07ce022b0343838dc055e0c69072f8320c128a02bf0048802a41ea6009b070b810dc00ce0f5703ce8285201370e53047b83e14030a0f7702bf402461112005d01578394c045603e7071f837e41b82002b00ad8385c11ee08e507c2806141c72057f002c8164c0c620691001182a2c173204df02e8401c6057e00db040682224107a0e5b048f8022c110a0ddf0040837ec1b8606d10364802841c9e03d9062483114092a009b011580244040a0149072380f44047600a90055801c400ca0e1707218239411e20185038b829641c720e37056d82b5413e2073b03ba81fb40f8600d703d182aac1cbe069d02af8085a04770e47044482bb415ce083d040781d24041a035107e2405461716089c80a4c377c04560495072782224123e008100a4827ac13ba09e104eb839141c860adb02a681464087e00650052802ac041a035105fc8160c1cbe02a302f5818c40d3a060e8032c019402a1014986ef808ac1c9e0889056c82b54155e0aa905598397c1c96069d02f48109402920e4301f2814640c26063102bf80cdc015200ab00388054202930425072f817a40d3a022b071f837e41b820009053e800ac14b20a4d070b82f84057608ef046f8183c1c620e39030c8186c0c3a062303498146c00c60fe50069806bc035a06730075809f4031201d500f4805dc0c8a0149011d8008a040b0e4f06ef8222400120a7d06e181b240fce07c704a181cec1c2e0343072382774040a006500338018c1c860e31047782f84149a0969056e80ae41339034386ef808ac07a20dba815cc20f4101e09c104e18228a040b07c7070b80aec12860ddf00ae808ac1c9e08890004829f4107a080f0057802940e92020d01a883d4c013a03e501ee8228c1cbe020901028391c1c86069d015c80d0c15ba0a3d0220829341c960be102f4823bc0c1e0e31030d83e0a06870e4303e38002414fa06d1036482b24137e09c1039c8266412d2071f047782f8205730e5f034e8393c00120ae7053e81474168a08e30477838e41c6e0be102f583a84149a0693056e802561566066e8048c377c0136022b024a82224123e00810406820f4110a0e4f01ec8203c01220e4705bd8279c175a02b900ae81f1c12860e17044f8228c08e20095005740ae60a5e0e4f04f38377c04560889071f837e41b820009053e800ac15b20ad5055782aa415660e5f072581a740bd204250309818640c36061d031181a4c06860b33052c829341c620e1705f080ae408e208df00d7806b41c72018900ea807a402ee0fe500698008c0ce600eb013e819140292023a81a1c0d0c1cbd) (ReplayFast.packedGroup 3 0x3e1c256c1272093102fd817ac0c97027b0305819bc027600d7032541a1e1112094b06a883d4a01330e5f048f822241b82095f04a9824e412620d5106ac817ec013205eb01e5c04ec04f5014984448377c00e2009d018f8385c00ca0e43015f8036c101a083d072d8247c0116088500408393c190203d9041683124188a049500a440c7e101e080d00338018c18f9014987298393c1112095f04a9824dc1272093103598397c1c7205eb00a480fac13e209e104d0839141c8e0adb02a68157c091601bb00dec1a440cdd014984448257c125e093704a98393c00120aed053e820fc101a0ad5056c81744149a0a6f03f682f841876))
def a6 : List (Nat × Nat) := [(50,0x1820b00518124022009), (56,0x4401820b9057828c12007c), (72,0xc105f02f01700b00500184042011), (74,0x2fc0fe070837c19e08003f81d80dc03e), (76,0x50026c10e08003f81fa0cf06082e015e0a9051828011c08003c80e0060029013008001e006), (77,0x5f02c015e0aa05301fc0e206f), (78,0x4401820af05182400f8008), (80,0x2f81600af05181fc0e206f), (86,0x8003841b80d00648280132060), (87,0x10007883701820b00518180022009), (164,0x8803c01820af05182400f8060), (168,0x7f03c01d40e606702c015e0aa05302380dc02e), (222,0xb883f810007f03b01b80bc03e), (258,0x7d83b81bc0db068033c11c04e), (267,0x3ec1dc0db068033c11c04e), (285,0x3c019c0c1057828c02200f), (298,0xfe07e83e01e00bc05c02c014607903b01c40dc06102800f8042011), (343,0x7f03ec1be0d606702780fe04f), (348,0xb883e010007903b01d00d0038), (399,0x1700b00518064022009), (417,0xfd05e02e01640a405181e40ea034), (485,0x13605b01d807c03801b809803e00f), (543,0x2000fd07603701a00c105e02e015e0a305002700f8060), (663,0x3ec1be0ba04f027012408a), (744,0x8003ec1b80d006082f01700af0518280138060), (780,0x10006082f01700b00500184042011), (782,0x3f81f60f2075037c17407a), (787,0x10006082f01700b00518184042011), (805,0x5f82f013608b03f81f00b6051826410007f03c81d80dc06801f00e006e02600c004801e006), (835,0x1fc0f006082bc1520a3050810405200f), (993,0x2fc1780a004d822c10007f03f41f00c105e02e01600af051826410007f03c81b80d004001c00c004c02000c004801e006)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb5700078394c1c8a022b004f80f740afa0c83035981a740ab7095b0154c24dc1cbd008b802e819ec01e60889072d8247c1bbe008100068022c18f6051101548170c126e0939072f808cc0ab60e4f01ec83124188a0c0f05e3839240bc60953021082b6c1b520d9d03394178e02ba082d070b819e40b9b043102e2c030401d1055b872d8247c01160c7b02e1824dc1cbe0233049a824bc127205110154822241bbe09850006801740cf606170197802041bf60dc303648189c0ab60e53034f835a412a607e7039d81f8c15120c490622830ac1816067505be82ea20b870889041e8203c12be095b06be82284113e0d1b02e0c1d3c0131055b84448027c0d620e5b048f831ec0a2202a90006837ec1b8609370497824d41cbe0233015f83134188a07f30203c259c0fc502bf82f182f1c0c2a0429072440aa6111202a90147806aa0117000d002e8185c0b1a0ddf072d8247c1112080f0406837ec1b86008b06348320418fe0c83072f8393c1ca60233011580f9c013e06a302bf815f40142055f02b181534125e0935072281cdc0fc602bf014d838c41b220861039180d82057f0e4704d28396c15120611030581254083a043306238392c1c860a6f04bc8036613b609d28045c003400ba061704448396c123e0ddf0040837ec1b8606c900458393c07b20c49062281254053e0e5f011981a8c01b600d90308818340d42069d02108256c1ca607e704168206c125e073b070b81f8c13ee04410158c29bc15b900d9804f8036401ba0e52814fc247c11120dfb06e1824dc184e0c2904af81f9c052b081b03f1408ce033a05eb068c40366013e05688045c003400ba067b030b816340952032f04448396c123e0ddf00408022c126e093904988397c1c72069f02f58036401b602d3004f803740a520ba105d48276416fa020d88218391a01bb0e31059b8364201b7091f0444820fc101e080d014f80a540466028f070b8254c1c620e3702e68218201b30e5b048f822241bbe0081002e80cbc0952058d0045824dc1cbe0931071c817ac0d3e000d030b82b9c14fa080f04068394c013e02d30119803620117088906ef8189c001a03cf0573829f4107a080f04068370c0d92095f04ad81f9c044e06b5039d8022c1ca6009f02bf815f4014201ed072f82e1c113e020b019680ac401b30e3106c8821840e460b46804fc146c0a3a0d908045c1ad411120ddf01e7820f4101e007100478391c013208a104518022c1ae60b77070b8397c086e009d823b8127a01330dc3036881fe40e99008f8444820f4101e0b7b04ef82e941aee089e8045c22241bbe0071041e8203c114208a305bb82df416f60e5f07238067408ee093c8038c20f4101e020c802ec22241cb6091f06ef802041c7e0df906e0820f4101e080d00158022c110a00db015f801c4013a005d00328390c063e0e1700c281c5c04460059001180374023604df00478026401b200af01e78189c013e00a90106c1d24114208a3004982dec1c8d00af848f8377c01020e4f01ec802ba013f0009049880afc126e0ae7072f8036c1c7205eb05fb824e401b20e5b003882224013a0ddf018f8385c030a080d041e8247c0116088500328390c0e2e005900158370400ba0df9071f8008c01ba011b026f8023c01320233004f8088c010203cf031381a7c0152074901068101c05a606230349819bc08ea0fd705228392a080f088906ef801941c86031f070b81c5c030a051b081e814a4126e0e5f034f822241bbe03cf0498838e40bd60e1706e181b2417420ba904f98224c0e760fed03f381fb4087207ba8169c396c1b8606c903088182c092a0429012ac31141c92014983f982a540e7500d9872d8036c00e20889004e8377c063e0e1700c282034107a091f004582214057e0065072181c5c00b2002b06e0801741bf20e3f001180374023604df00478026404660223004082b9c14fa0e5300a483e1407ce06b1031382d140152020d01a8808ec0afe0e5f006c816740c62060b02f580674127205fa8119c247c11120b350158806ae1c7200a384988256a01330ddf01118385c1112091f004082b9c14fa0c690640831fc19060e5f07278394c07ce0f8505a2802640142057f0318806740d46029b005140676107e080f02f5817b411b60e388051c22241cbe0e5300508385c1f0a0ddf01f382bb415ce083d04078182c01b20e4705c58028c113d00d9820e8392c08720e4306e181b24033a097903f38036201330889070b831fc1ca60f8506ef832041c9e03e706348397c19060223048f80204127209310497824d412920e3902f580a6c013200a90106808ec0afe019d00a6c18c40c150099872f838e40bd60e17072983e141bbe03e7072180204029a0155012a8156c0aaa055f0723806740c1606230318802640af9019d870b8390c1b8606c9020e810e41c9607bb04bc81fb401b3099904ed81cea01330e3902f58385c1c7e0df906e0800241bf60dc300158076c03da054902a6813541c8a073704ed81f8c02320a8904d2804440e720233031f825a404fa02d307248035c01b205c302e280fb40b81008f80158370411120ddf004e801741bf20e3f003880c7c1c2e0185002c8008c09be011b006e8027c04460065072181c5c057e00db0406820f41cb6091f0045822140102080f06fd8370c10c601ab00ce8069c16660e5300a480f9c0d62009906348397c011e0407049c824c4125e093504a6838e40d0605eb00ed807b40a92054d02a1839140e6e07e3008c8192c0152014d00aa809540222055b026a808cc0c7e027f016ac0b5405a5064b872f838e40bd60e53070b837e4041a057f02cd818c40d22064a8203c394c1bbe03e701118222412ba016106a883d4c0151008f86348397c1ca60ddf011182224123e008106fc8252402ba00a10054815fc1ea6059b02ce818c40d2202090047817ec0bd60d4f013d8182c0cde04070830402661ca606b106ef80f9c04460e1704448247c01020df90313802a40e92020d01a8808ec0afe0e5f02cd816740c620691004c81a1c0f85) (ReplayFast.packedGroup 3 0xfc607ee03f10671832ac1c2e0ca7066f8324c0e260cb48311c31ec1bf60dc30727808f4104a07e305518295c0bf709e1056e4178e1cae0c7b04448247c12b60937072f8377c16ae0e5300078391407ba01f704c281a9411aa056f07278160c0b860e4905e38293c18320521859d814841c8505c3848f8395c0a220c7b04448256c12620e3904a98393c105a0e1701468370c1bf6092f049a820940fc6023d049c824dc1bbe015d04c282bb415ce083d04078030401e200e900698297c085e0e4b072182a8416760add060c8364413c20bcb05e4805d404760b8b004c80924049a089d00eb809ac0421008b802e816341bbe0e5b048f82224107a080d00458221403ee))
def a7 : List (Nat × Nat) := [(46,0x2200c1057828c12007c), (56,0x3c417c0b0057828c02200f), (69,0x3041700af05182400f8079), (71,0x2000f1076033c19a0c105f02bc146041), (76,0x19c0a3050824011e00e), (78,0x16007002000fe06102c014009e020), (79,0x1700b005181e40e2069), (81,0x8003041780b805b82c015e040), (87,0x2000fd07883041600a304802340c0009), (108,0x77037819e0cd065032418c04e), (109,0x10007e83041700af05181e4072037), (110,0x1e20b8058028c0d2028), (164,0x7e83741aa090046822810800c), (166,0xb883e010007903b01a00b0038), (206,0x17c0b805181fc0f2077), (213,0x10006082f01700b0057828c080036), (262,0x2fc0fe067028c10007f03b01b80c203e), (281,0x3041700af05181fc0f2077), (298,0x10007e83d01d80bc051824011a08a04201f00a800c), (330,0x7083681820ba050827012408a), (335,0x2000ff07e83ec1c20c105c02bc14608d), (340,0xc105f82bc14607e), (344,0x8003ec1c20dc06d83601a0060), (351,0x5e01fa0f907a828c10007903b01a00c2038), (361,0xbc04001f00ec05e028c12008d04001f00f2076034018407000c), (362,0x9b82e80f403e01e00ec06402a), (504,0x4001fe0fe07e83f01f60fa07c03dc1e80f007783b81d80ea074039c1cc0e5072038c1c40e006f83701b60da06c835c1a60d0064031c188064828c11205902b015408a018), (515,0x3ec1ba0ba04f027012408a), (656,0xf9074828c0e2069), (685,0x10006082f01700b0057828c0fc040), (736,0x3bc15e0a3050824011e00e), (737,0x13409704601fa0f006082e015e0a304801e00dc0690300154080008), (738,0x11804c01600aa03801a8080032008), (742,0x11804c01e40aa03801a8080032008), (753,0x2e013409704601fa0ed06082e015e0a304802040f0040), (765,0x8003841bc0dc06c033c192060), (785,0x1fa0f906783241820ba051828413c060)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x95b049b824bc1cbe07e3023b82a24093e04a1062280ffc178e0e4880acc396c123e005d01978022c1cae0c7b00478394c11120ddf011c8189c079e00810406820f40642088506e181b24130a0297014481f9c0e76080f036882a0402b2032d0038819cc05ea074d072f82ddc114503cf84448377c130a02970144820fc101e093503fb8256c0ce60a81019680bbc11ba0e388155c05d41ca609850416841741c2e0b2f0598819e40401028984448257c12a60715049c835a204730e5b048f8022c1cae051104448394c052e01750406820f40642088506ef8261418f6005d012c807040102000905768370c0da206c90727802bc07b20c49062280a7c17960bc905e383924047209f7039d81f3c0fa207e703f6830ec12a6071506af82a04049200c1070b829740f76024b84fe81c6a04730e4f00ba8394c174209d5059782cc41c2e02018155806b2018f0e5301e78393c208a0a09082a8391a011f080d0444820f41cb6091f01908221401160e57063d801740cf60ddf00408031c07d603e501f380f7407a20e430727839141c8e0a5701ec82b5418920add040d80a7c15660623072f824bc185a00a104ad8023c047206708063c396c123e008b072b8144411120ddf04c2831ec00ba032f0576829f4107e080f04068080403d201ed02a4815340a86101b0722840ac0ae200c700ac8257c02ba0239019680a24054a02a7071c838c41c2e08dd03d78218204730889041f820f4101e0239071c8236c17da0e5f017a82284113e0f5302e0408e61bbe0889041e8203c05e602ef072f82284113e035102e040566101a0889041e8396c123e0321044281cdc01160e5702888377c130a0c7b002e80cbc1bf60dc3049c824c4125e093504a5838e40fc60289054480cb41892016100ac829bc1c9e0e17052e82b6a018f080d0444820f41cb6091f0190822140e6e008b072b8144418f6005d025480dfc04b20ddf06fd8370c12a6095b00ae824dc1262092f049a8397c1c7207e305448311417960bc905e383924018e0b350146808e41c620f5d06c88385c04960b3d059c820b41c860e4f021380dc407f303f9024e4031e095202590720838fc1fd20dfb06fc83e741b820dc307c9800240d92024901288031c019200c10117808c41f4e0f87070b83f6c20720f890416835ac1f1a0e4f081983e54205a0f99081183e7c203e0fa3080c83eb4202a100d0803840041ff60ff507f783f9c1fc20fd907e983f341f8e0fc107dd83ed41f5e0577823e815d6093e03ff0250415c6101a0889041e8396c123e03210442815341c8a073702a18152403da01e900458395c0a220ddf04c2831ec00ba067b01978096403820e3f06fc837041bf60dc3001580a5c0aee057102ba8256c126e09390498824bc126a0e5f071c81f8c166a0a8906248311418560bcb05e482f1c0cea02490128839240be605f70064809b409aa01b9026f80aca0aeb057700f6807a41bbe091f0444835dc054a0d5d0339806b4127200af031380cb20403080d0444820f41cb6091f01908221401160e5702888377c130a0c7b002e80cbc01020009057680804052e05750540835dc054a0673049c824bc1296032d00b0805641c9e0e1701ec8297418920adb06d3829bc0d070937061d419ce1bbe0889041e8203c12be08a1044f801c40b810575872d8247c01160e570288822240402029700ba82034107a032104428377c130a0c7b002e819ec0b1a01c10040837ec1b8606c904a98256c0fce0937049c824c4125e0935039d8397c1c7207e3059a82a2418920c2b02ba819d40b1205f902fe82cc40bc60e4b060d8290c1c8505758444826140aea0b7d02af8391c13be0bad0325c2cb4165e04e387218019403590201840682224107a0e5b048f80c84110a0ddf00458395c130a0c7b002e819ec0b1a025900fc803cc01020dfb06e181b240b02057d027b814840bc60d910721814540402095304ad81f9c126e09390498824bc126a073b072f838e40fc6055f02b182a241c8e0c4904ed8188c134a0a6f06158274c12f20e4b019bc11d4064b05f9033940806123e0e570288822241b22017504c2831ec01020e3f06e0820f400560a81019280a9403e20c1b060c808040a760bcb05e48138c04a10321872d8247c01160e570288822241bbe0985063d801740b1a025900fc8070401e60081071f83704107a002b00fb82d5c001e0e53072280f74066e0a81019280c840b02057d027b814841b220c1b060c80a9402ea051505e582f2404a201f10100814ec09c702cd00e58138c09aa0231071c824c417da00a1072f40c86123e088906ef8020418f60511032582a041ca60985035380c840d6e0e5f0727824dc12be081b04168385c0cf2068305c382e140b060e470290840d41b22017506a8807c403f601b68341c393c10360ddf072f80d44126e0c7b0444820f4101e08a3004c8188c155e0c2906304192e15020e5304448377c130a083d0407820340da206c90721801940bc6057d02c181a9c0d6e0e5f0727824dc170e095f044f820b40402071d00f8805d418f9032587298261407ee0e4300328178c0afa0321035b80c941c9e0a5d052f8293c1c2e063f82e2839220bc70521028f8364207ef0a6305328295c14a60e170727839240cf2015b01f8c0a9c0b89033786ef8396c16ae0e5300078391407ba01f704448022c1cae0985063d801740b1a04a901cc80964042a00f3048f80204194a083d04078332c12a6095b00ae824dc127209310497824d41cbe0cc702f1816040afa033702b08157c0ac60ca1065b8227419b20e47067d814841b22051f07218188c07e20a6505218295c182e049e81f8c390c19a60cf7071c8330c1cbe0d0f06568396c16ae0e5300078391407ba0cdd066b833f403ee0d13072b83414198a0d09041f832f4101e0cb3000482b9c19ce0c1b060c817f417ea0bcb05e482f1c187a0c430681825e419fe0cc10670839241a0e0ceb0668811740722034d06668266c133e006b0569826d413760c9d06798127419aa0cef020b810ac07e1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe5702888377c130a0c7b002e80cbc01020dc303648023c1ca60297011c8189c051207e7039d80564018e01ab84ef828a202b3091f044480a94166a01aa8063c391c11120ddf002e8070401160e57072d831ec123e051100478394c052e032f04c2808e40c4e0289004082034107a032104428370c0d9207e7039d80aac018e04a906fd80f3c02b2) (ReplayFast.packedGroup 1 0xa961c9e073b03f38257c0f6602a88063c2614174a0bad02bc8192a011f080d0444820f41cb6091f0190822140116))))
def a8 : List (Nat × Nat) := [(71,0x3041700af051824010007c), (99,0x4a02000f907883b81d80d006082c014608101c00a4048011), (172,0x10007e83041700af05180e406a029), (213,0x8003c41d80cf06682c015e070), (256,0x12805401a006a0300148090032008), (284,0x6082e015e0a304801f00e0060), (293,0xf107083441500900448218108008), (324,0x14008003e41820bc05c02bc1460a004000c0052020), (338,0x4001c00cc06082f01700b0057828c12008d045021010200c), (341,0x12808003e41c20cd06082c01460a103800d4052011), (400,0x3b41820b8057828c12007c), (402,0x17e07f02000fe07a02f015c07c037), (411,0x17e07f02000fe07a030815c07c037), (504,0x11804c01600aa04101a8080032008), (507,0x2300f906c83241820b0051810406a011), (508,0x2c00e004001840b00550280114040015), (625,0x9403201820b0054028c0d003801800a4048011), (698,0xb0038010006102f01540a0020), (699,0x16007002000fe06102a814004001f), (753,0x3e41700b005181c40d2049), (799,0x2300d405182600b003801a8080032008), (825,0x2000f106082f81780b8057828c12002e), (833,0xfb07903a81b40c105f82e815e07a)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x81b01fb8022c05560ddf01a8824dc1ca6022b048f822240b82052d010382b2c07d60ad106248318403ee021302c140fde1bf60dc301f2c309c07a30c2903f14081e1c9e0ddf0729808ac1cb60081041e8203c101a03e501038391c013203d1045180fdc0b0505c180458037c1cae0e5b002e8163401e207c7070b80aec1c9e081b01558377c06a209370729808ac03820889048f80204107a080f04068019404de03e501038391c013203d104518160407ef01f7044280f6418920c55056e4081e1c9e0b85010340f961c9e0b8702b28391c040f0aaf056e831841852023c8032c395c1bbe0e5301158222415ce0a7d0407820340da206c9072180f940a32006505a3815fc0afa071d0103807a4037207968078c377c06a2093707278394c0456091f0444820f4101e0957035980fdc07d600f10721814640afe057d05c381534113e0e4502b2827741c8d00f187278377c1ca6022b0137803c207ef0e4f06ef80204107e083d040682b5415ae03d9055a80cbe110a023d061f80a7e022e09188137c394c140209e104f88391c1c8a01bf82b280a9201e30e4f06ef8394c0456083d04078370c0da2089f045082e1c170a074d07238202407a20ad702c0827c40a9a0e44806fc377c1ca6022b0045801740b1a032f012c8070401e60e5b048f822240da206c904808239c11fa08f3047c838e41c2e0e370718819e402ea01b7038f806b40306051b02908147c1c86029f01558037c1c9e0a57011f809041cbe093704ab806fc05ba00f1013780cb204830e4307278295c1cb60a7d072081b2404820e4901c58265c15aa0a8f072280e36069a097081c5c394c140209e104f88391c1c8a055f0152c15340b010283872f82aa4155a0e47013ec157c0cdd024187278295c1ca60e5b05e382a34188a0ad500fb8280413c2058102af8391a047f0e4f071c8396c00120ae700608030c1c920bc705468308c15b60c4b05118314c144e0e5f00c9c17f417e900df80458239c1c7208f907188377c1ca6022b002e80704120208f3071b805d4111208fd070b819e4036e018301558396c01e60259014f806b40a3e0e43028a814840a36018900c981b440d92071f02c680cbc123e0081041e8203c07ce015b01fb8255c126e09390497824d41cbe055502e0816040abe0563044e8037c14ca0a53031f4037e1c820e3f07f4829f420360ae7081082bb420560bbd08138407c2032101508068401c20020ffb07fa83fbc1fce06d107c5838dc1c2e0e39025480e64050602590079802c41bf60df907ce837041b860f930364800ac01be02d907ed83f841fb20fd307e683f1c1f820fbb012080914017e00c1011f83e1c00460e4907c48137c178e0f91026a8308c1f2e05f507cd809f41f4200cf07d283ebc1f6a0faa8122c096401e602a48120c391c1cbe0e43070b838e41c7e0df906e08002415ce06c9001582f2c048a0c230074817f417ea042b04bc839241332099b04b68276c136a004107228008c0722039501c68116c071500df87238397c1c860e37070b838e400120ae702b98308c0bfa0bf504bc82664133609db04f0826d40462055b0722838e41c7e0df906e0800ac019a00bf0120839240046027d04b680e3401be039101ca8127c088e038a8118c38dc1c7e0df906e0800ac04920251005f808c40ba3002302e1c137c09a9057382b9838da0b830e37072d820f4101a0dfb06e1807b403ee054d0442839140e6e07e30544831140ae70bcb05e3809240ae300c10724415560a86055502c040fde1c2e015b033c838dc05ba032d01fb80bcc04de0267072f803ac04a2041f05e58392c063b0beb061140aae1bbe0889041e8203c1286089f045081d240b81029f8473838e411f20e3106ef8394c045609010479838dc02ea0889047e8385c0cf201b700c18247c107a080f014f81adc0d4a0e5f049b80d4412ae089f045082e140131029f847c8377c1ca6022b0444823f41c2e06790480838c411e60e3700ba806b40ae6051f07218239c1c7201b700c18247c107a080f06e181b441c9e0a57014f80aac12ae01bf044f82284063a06a703a481d3c1cbe074d055a82b6c151a0e4902b7c03040ab700f10190c09ac04a502ab8473838e411f20e3106ef8394c045609010479838dc02ea0889047e8385c0cf201b700c18393c053e01ad028f8390c14ae0dc30368824dc125e0935011e83ee415aa074904f081d32053f0889041e8203c1286081b0063c227c114210350047c1d3c1c8d008b802e80964042a00f304448396c123e0ddf0040820f4101a0dfb06e18022c1cae0c7b04c2814440642088500478031c1ca60239072780f6418920c45014f82f2c17920bc7072f839240d4e069702b78235412b607e700ae820b4103605c30498824bc1c2e0e3903f18030414e60a6f015580a3401e200e906c88034c01aa0a5f05fd828bc1c9502ab870b80964038200f300ba80564037202a58078809ac04990239844481adc0d4a055a8063c023c06420e5b048f8022c1cae0511063d8017403820ddf044480a5c02ea0159011c80f3c054a095300638256a054b06b7035482ea416ee0e5e8063c22241bbe005d00e08022c1cae0297072d8247c0a220175063d80564079e0239031380204101a083d0190822141b8606c9015281cec011e00c70723819ec1bf60937049c824c4125e0935072f838e40fc606a5023b82a2405560c49041d830ac17520b7d0336817e40bfa0e4b0271c291c183503cf84c282cb4165e0b310271408e611120e5b048f8377c0102080d041e80c84110a0dc3036480a940e76008b072b831ec0a22029700ac805d4011e0985002e80964038200f30727802bc047203d904fb827540af20c4906228385c035a01b902e882f2c17920bc706a9805741c9206730060824c401e2024d0135838e2054b008f040682224107a0e5b048f80c84110a008b072b831ec00120aed03e781f440fce07f304af8254c18920937061d8397c1b4e06a9011c4031e111202970406820f4110a0ddf06e181b2416f600c704f38277c0549) (ReplayFast.packedGroup 3 0x40f0ad504eb80fac07160e4707218157c0a32057e80c6c037c1cae0e5300788397c0d3a0e4f06ef808ac0116005d033d8163403820e5b048f822241bf60dc303e38250c05560825040d8385c014202bb0032809bc040e0add01978312414de07e30616817cc0476018c82f9c397c15520ab30725817060bd206768197c394c045601f7000781604042703dd07224081e1bbe0081041f820f4101a03d90197403c61c9e00df072b8377c1ca6022b0045801740b1a01c1072d8247c1112083f041e824dc06a200f103e380aac104a081b070b80aec07ee0207034e8019404de0213056e80a7c04790213841e8203c18b60aaf004c8228a040f0e5b0727801740b1a00df072b803c4104a))
def a9 : List (Nat × Nat) := [(50,0x17009403e01e00c806082bc146098048020007002f), (69,0x1820b8057828c12007c), (71,0xef057828c11e04e), (99,0xbe05802bc1540a6051827812002e), (111,0x8003e41e00c1057828c12007c), (120,0x2000ff07803601820af05182400f8060), (198,0x2000f006c030415e0a305082400f8060), (201,0x7f03dc1e40e606b02d80fe037), (223,0x17007802000e2050027813406002f), (259,0xb804001e00e106f83701b00a305002000fe0790388180060011), (265,0xcc05181c40a2011), (280,0x13405a028c0e806a033019007803801b8090032006), (284,0x10006082f01700af05182040e2061), (287,0x2000f907403601780b605182800f807803000d4032015), (288,0x5c02000f907803a01780a3050022010007f03e0180090030), (290,0x11105a02600e803801b80d404e0240100064028008), (318,0x17e07f02000fe076038817809e03e), (321,0x2fc0fe070837c1ae0a304001d80e203e), (335,0x1f40be05e02ec1640aa), (338,0xb803c0100071037014009a030), (341,0x3041720af051828412002e), (398,0x8003fc1f20f407403601ae078), (400,0x2680b401e00e006e035013809002e014), (407,0xb803f41e00ed05182000dc011), (454,0x7203501980c506102100aa04d), (487,0x4a01f20f107483041600a301c00a4048011), (488,0x7f83f41f60da04f027012408a), (498,0x3fc1fa0fb04f027012408a), (507,0x1fe0fd07d828c13c09c), (625,0x8003e41ec0e806b82e0132078), (682,0xb803c010007f03881ac0a0030), (685,0x26811805a026007803801b80d404e0240100064028008), (695,0x26811805a02600aa03c01c00dc06a0270120080032008), (696,0xd405180d4032015), (697,0x2680fd07c83d41680a301e00e0048019), (736,0x17e07f02000fe07a03c81b80bc057), (737,0x40c0e406a0330190084022), (744,0xe406a0330190084022009002800c004)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe4f02178126a013300650045801c41cae08e7071c823e41c62088906ef8261400ba01c10480823cc1c6e0175047e8385c0cf201b700c18093c1cbe03cf00d681b440d92071f0406820f41cb6091f05ab822140952008106e182e84175a057902bd8147c16f60e47012681fcc0132073a8126c022c00e20e57047c838c411120ddf047e8385c0cf2005d00e082614120208f3071b805d4035a006501e78396c16ae0ba1028f8390c175a0b7b0473838e4036e0183012780aac123e0c45062480d6417960bc700ad815c40489009987218377c07b209a907278265c0876015b004e401c6101a0889041e8396c123e006505ab822140116005d00e08377c01020dc30364803c400e20985047e823cc11f20c11060a8385c1c6e0e310622819e402ea07f300d681cec0a3609a705d0401c6101a0889041e8396c123e006505ab822140116005d033d812a41bbe008106e181b24013200710126838c4201605690292814a41c8e0e4f072182e84175203d304f982ddc16fa073b072f81f9c01be069f023b8385c11ca0e39012ac17ac1eb5024d86ef82224101e080d036881b2411ee0b37070b82e841752047105bb82dec1cbe0e4701e98037c13fa0569038e8217201bf0e4f021b8056c015f069f004e401c6011600f100328017403820ddf0444801c41c7208e301268088c1c6100718045803c4101a0889041e8396c123e006505ab8221400ba061700e08377c01020071047b823c41c620e37011182e6402ea01ad00578093c1cbe05eb034f8037a049f0889041e8203c02bb093700a4c2ddc113d00bf834f83a8200e300990045803c4101a0889041e8396c123e006505ab8221400ba061700e08377c01020e17003882ddc16f60e5f02f58037c0d3e0e4f01ec83114189204950306810f41c8609fd05d080d64166602ab010e8095200e30e17004c8022c01e2080d0444820f41cb6091f003282d5c110a005d030b8377c01020ba505d48268c1c86043d0038824dc1cbe05eb0305818340d3e00be8038c022c1cb6006505ab8222401320ba90573829f4174a09a305a0823bc1c6e0e170721810f41bbe0471007882034107a091f0442801740c2e00f300408203c00e20d670451803ac01d200d300608392c1c9201490622812540c12060d0300817c41cbe015d062f405261b8606c900a4405761b8606d1055e82afc0e9900998045803c4101a0889041e8396c123e006505ab8221400ba061700e08377c0102080f06e181b24045600990126838e4049e0e5f049b82ddc1146089f06bb8255c02ba07f903f381cec07ee07c7041d82a3c189102558126838e41c620b9900c18385c08e201ae8127c1a740bd600de8126c239411c608df070b838c41c6e04710118c05d4035900df872d8184405a600bf824a8393c07b20c44804cc022c01e2080d0444820f41cb6091f003282d5c110a005d033d8185c1bbe008106e181b240af2051b028e814641c620e430471823bc1c720e37005f802641cbe05eb0307812540ba60254804cc377c1112083d0407824dc06a20b7704518227c175a0d7704f18026412ad00bf828d838c411c60e39028c8390c11120f85070b814740af2080d041e8247c16ae088506ef802040c0e043702208108c1c9e0e4b04fe80f64175a0ad5056e82ddc05560e5f018080a0a00cf024d00f28093a00cb008b002e8185c0b1a04a9012c8070401e60ddf072d8247c11120e3f06fc83704107a080f00158394c045600df072b8019407ce06b1007880dec1cbe093701f58385c086e015b02128146c0f3a050d0289838c400ce08e30477803a401d60e39071b802fc01a20023026f808c40b020b87044f8156409aa05e582e3814b60bca060e8118c38dc1c7e002b00f4807b40a8606290118410961ca60e5703588377c07ce022b072d80204107a080d02be8182403ee054d024a82214188a0e4501ec82a6c093903eb849b803c41ca60889041e8203c11ee0f850718815fc1732038b85c38227a06f7008b006f8395c01e20e53003281ac41bbe03e70115801740c2e058d0079822241cb6091f0040820f4101a0555015d823941f0a0e3902be817ac03ee02d3044240aee1cae00f10358822241c7e0df906e0800ac1c2e043707ab8056c01d200eb00c38183c0c16051b02868144c1c6208e30477838e41c6e00d1005f8081e0b8e05d080c3c20fc101e05eb02f6817a41c720e4b049881e8411ad00f1847f80aec1c2d0065806f8395c1bbe0e5301158022c00ba061702c68396c123e0e4f00788081c030e069d0032824c41c7202a302f580dec092a0c4500fb8003c1c8a03dd02be8146c0a320e310721823bc149a0e3702e98392206f70e5703078184406f60a5b07214019600ca00df072b8394c030e069d072d801740b1a0e4f00788081c0116061706ef8247c111200a104ab80cbc07d602bd062282b64092a0a3507258109404250065806f8395c1ca60187034e8396c00ba058d0727803c4040e008b030b807041bbe091f044481f1c128602ab070b8028405760441019780194188a0a3d024a8392c042705e903074061e1cb6005d02c68037c1cae0e4f00788081c1bbe0e5301158022c0c2e091f04448397c126e038b00c381acc0a5a095704128206c07ee0c4900fb8003c0426058280c3c396c00ba061700458394c01be00f102c68395c1c9e020701c58377c1cbe0351049b8247c1112032f062480fac030e0ad904128206c07ed0187841e8203c1b8606d1055782ad418aa018681f5c394c045603eb04d0815fc0a320e4281c5c397c126e0e4f072b8247c1112083d040782e1c1146089f02b28391c155e074706308317c07ee0825056c8255c134206b3015e835bc1af60e430137c14640c150207872982224123e0ddf0040820f4101a03d9056782b1c110a0c3f011d8255c0d66032f00508397c031b0b870630403c61c9e00df072b8394c00ba058d04448396c123e0ddf0040820f4101a00f1072f81a74031a020701ec82214065e00a1011dc24bc126a023c8103c394c0d3a0e4f01158081c15b5) (ReplayFast.packedGroup 3 0x24d850e8286c142e086105fb8311c14660d250079c11fc0ced0099872b820fc101a060b030980a3c0685008b86408393c18f60e5706418390c06c2043306c880a6c0c150071841e8203c0ac2055f02b18391c00cb0743044e401761cb6088906ef8017401e6058d030b8022c00ca0c69063d83204128a0c7f06418397c1cae0e4f072980f9c045600a102aa815fc1f0a02ba8032c022c00ba01c104448396c123e0ddf0040820f4101a0dc303648019416ae088500388395c130a09010473823f411e608f9071c8385c1c6e0e31033c805d4036e00990126831140fe609a7039d409361c6e0e17012c803cc17960bc707248030400ce024501358056c01da))
def a10 : List (Nat × Nat) := [(46,0xc1057828c12007c), (50,0x77033c1600af055029812202e), (51,0x4d016807401c00d4064014), (56,0x2c015e0a304881fc0e206f), (69,0x5e02020fd06403041700b005181d80d0037), (76,0x5e01fa0f805e02e014608003b01a00b0037), (87,0x16007001fc0f206102c014009e020), (95,0x17807c01fc0f2074034018406e035), (111,0x160070028c0fe079028013c032011), (120,0xc105c828c0f2039), (121,0x17e07f037c10007f03d01d80dc061), (164,0x7f83c417c0b005782a814c02e), (174,0x7f83c41820b005782a814c02e), (195,0x30415e0a303f81e40ee017), (198,0x8003fc1f40de05f02bc0fc06f), (259,0x3c81d40d4066032010806a022009002800c004), (265,0x17807c02000fe07903a01600ae038), (280,0x9402a00d003801a80c0052008), (285,0x3f41c20dd06082fc15e0a3), (294,0x2fc0fe07e83e01e40ec07303601ae0d506303141780b805b02c01520a6052025412208804001fc0f807603701840ac011), (295,0x1fe0f106082bc14602e), (298,0x17e08003f81820bc057828010007f03c81b80bc037), (311,0x17807c02000f20760388160092038), (453,0x7f82f81600af05502980de02e), (662,0x17807c02000f20740398160070037), (754,0x17807c02000f207302c00e006e035)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x269872d8247c0a220d5700ba82a040d2205990727808f404d20c4b05e5815cc04920e17069e81c2404e70a5d03dd409a61c9e0e5f000482bb41abe0c3b033a819c4154e05f9056d828fc1c95024780a8820341112083d072d8247c110a02b702cf8167401160e53002e80a0c1c8a0ae7053e8203c1c62024704a98257c10be0861049b824e41262092f049a81c240e220723071c8385c1c860b47014980f5c1ad2015f0727808f404d20e49021782a4204d30e4f0045801741cb6091f04448002415da0ae7041e8203c178e0a4f062582b5415b609e903ac829bc17160c3b06bf82272048f0e310444805441e1a080d041e8396c123e0885015b818c40b52059f02ce8163c01160f7f05dc83de41ee60f6d07b383d841eb20f5507a783d241ca6005d01418391415ce0a7d041f8203c1bf606d1047b823ec11c608ef047c8385c1c720e37072b80d84126e0957016e83c7407ce0e4901e680f6c086e015f03048182c1dee032d02f8817bc04e202ef0139809a41c960f030450803bc01d60f1303a081d0c048e071103d48391c1dfa085d077682d1c1dde0a39077983cf41df20f41077f83cec1e0a0f09078883c5c1e360f21079283ca41e5a0f31079b83ccc13fe098d01f5c127c07a7047b051640f3611120e5b048f8022c126e0957072780f34151a03d301ec40f9e086203e382e98182207b30e57072d8312c092a061102f8817bc18c60aab072540f4e1c9e0889072d8247c0116093704ab8395c1c620e53002e80a0c1c8a083d040780f641a4e025901f38228c0e860e4701e981d8415b20711038782aac07c503d3871882b9c14fa080f040680f4a07cf0e4f05c283154112a0e47056c82b6c0ed609ff051b81c4407c70e4301998392a07b30e4f071882b9c14fa083d0407820341142089f062a82b6407a709ff03ac82d1c10b903cd849b8395c1cb6091f0444820f4101e0ea106c0812540ba6089f07248315c1b1d0361847c8395c11de0e370471838e411ee0e17047d81a440c62091f072f83f94065e05eb07508393c0cde060b02e982984151a0e4880a8c20341112083d072d8247c110a02b70348818c40b52059f02c78022c1ca6005d014183914044a022b010f808a41c62025901b0805441c9e083304a98255c11ee08fb0471823e4126e0939011d8385c1c720e57072f817ac0cde0a610305405461c62063100458396c123e088900a88254c12ae08e3049b838e4065e0e5e80a8c391c1c62063102d48022c00ba0e5b044482bb415ce083d0407820cc104e08190411820d41c2e015104a1823ec11c608f9044f838e41cae0b8b0197810dc0c1603f7024f817c406f7047b0631405461c62008b002e8396c123e0889057682b9c107a080f04068218412b60757049b8054206c3005d0729808ac11120e5b048f80a0c1c8a02250718809640452021f004582b9c14fa083d0407820341bf60dc303a182284126e09310497824d41cbe0e3901698393c065e0953042f82184104e0823041a81c440e460e1703f18390c168e043501b881444093e049d01a080d1c051a047502318392401d20e4b05e38030c06a30a13050f40cbe11ee08fb047c8385c1cae043701f040b4e106609e903b240ade11120e5b048f801741ca600df0141839140b0e058501978089404b20e308141c20f4101a0731030f40966111203db01e280f5c1c9e0e470721820cc0e1e02ba806fc20f4101a01f702a680d4201170e53002e8396c123e08890634831ec19020c83072f8395c1c9e007101478037c05060e31011280d840b260631012c81d0c056e0e17041380b4c046606a3004581c2c057502d3871882224107a080f04a2803c4173208a0815bc38c41cae0889015b810dc0c16023302f58253c1c7208df071b805d4035a006d003780aae05760e42812cc22241cb6091f002e8320c19020e4f0729831a41cbe0071063d8395c051e028307188089406c2069103188168c0b260e3f06fc8370415da0ae7041e8203c00560e4705c580f3408ee0259070b80adc086e060b0119817ac0bd205e704a2838e41c9608a3046f81d141c6e03b300ba806b400c2006d002d8008c1c86036d028b409661cb60c7b072b831a41cbe0c83002e8247c111202588141c222400ba0e53072d831ec1cae028f006f831a41cbe007106408393c1906091f01698089405560233035180a6c06c2063103488182c0116043703878385c104e02bb0723811dc050503618729820f4101a057f02c280f6c03ee0351872280d0e0e6208848155c394c044a0889072b80a3c1cbe007104a78251401e208f704718216c1c2e0e39021b817ac0c1606310155815fc0e8609ef03b140b4e1112005d07298396c18f60e5701478037c18d20e5f0038832041c9e0c8301698390c06c2043301f18364401e208e3071c817ac0c16063102bf8078c037502d384448394c1cae028f072f801c4101e080d038782184129e09450078823dc11c60e17071c810dc0bd6060b031880aac0577074304f281d8a05570e53057682b9c107a080f072382e2c079a089f010f815fa051f051b03ce814641c62024d83878390a01bf0e53072d832041c9e03e701158222400ba0c69072f801c418f60e5706418247c15da0ae702bf8164c0b52069101268391c171600df023b8385c04b30827012c808cc0d4602838337809ae127202f304ae409661112083d04078251401e208f7044f82e641c61024d87298396c19020e4f01f38320c04560889002e831a41cbe007102bf818c40b1e0c7b072b8093404d60433012c827941c85026b863d8395c01e2094506348397c190608890305817ac030e0e3904728385c1eae0d670075409661cae0ae7053e810dc083a0433021c8385c1c960e430385823dc12f20b4504cc4093600ba074307298396c19020e4f01f38320c0456088906348397c00e2057f0348818c418f60e57048f8002415ce0a7d040782034046606a300458279401320437020e810cc08720429070b8392c1c9208270385825e40eda099903de81eec133a000d05a281e6c0499) (ReplayFast.packedGroup 3 0x6e600560d5b021b8057c093e049d030580cb408de04790230809c405d6011100dc8046c00c2005b0011409a61cae063102cf8396c1c9e023d04ff80f641c860c55003680ccc15b60a37072540266048e0151040682224107a0e5b048f82214056e069103188022c1bf60dc304a98257c0e2a0937049c824c4125e0935072f838e404d20e570119802640cea061106af8125408020c4b0212c392408470a97020ec2a1c0fc5026984448022c1cb6091f04af824c41c72005d072980a0c1c8a0953068f80964126a092f049c824dc0e2a059d0407820340512026906ad8057c1c2e0709043181dac0ec20b3901e6c1d0c1421))
def a11 : List (Nat × Nat) := [(69,0x2020f006082bc14607c), (76,0x7803041700af054828c14008c04001f00dc068), (111,0x1780b005182440e206d), (168,0x1e00c1057828c11808003e01b80d0031), (220,0x2f01600a004a01f00c1054828c10007903401840a004f026810808203c01c00dc060029012006402400a), (291,0x3c01820af051828011808003e01b80d0028), (294,0xa90518244112048), (300,0xc105782a4146091038814409a010), (308,0x17108003fc1f00ef06a834417c0bc05d028c14009e04882000fc07c03401800a004f01c00dc052019), (309,0xc105e02e01600af05001fc07e037), (313,0x7c83841700a004c8250110018), (321,0x1fa0cd05e02c0146091), (327,0x1600a304881e40e2069), (341,0xcf05802bc1460a00488220090010), (347,0x2e00f0076830415e0a304001f00dc068), (349,0x6783241600af0500244110010), (361,0x70833c1820b00488238118010), (407,0x2f00c105c82a414608003f81a00c2037), (417,0x3b019a0bc05802a8148091), (424,0x7a03701b60d706a8310128054), (432,0x17108003f81fa0c105c82bc1520a305002000dc068), (445,0x10007f83e81ec0be03f01840be04f), (486,0xf007003441980c8057824411e050), (489,0xf606c035c18c096030817c0ac04f), (492,0xbc04001fe0fa07c03841b80be05e028c10007e03e01a0070037), (497,0x17807c02000f206802c0154070035), (499,0x17807c02000f206802a80e006a019), (501,0x2c00f607003601ae0c604b02000c205802b014009e020), (526,0x7e83741aa0ba04f027012408a), (529,0x3f41ba0d505d027812408a), (530,0x7e83741740a304f0248114054)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ad033c801b400de030b072180aec1c9e0e470352810a608ee067081eec1f441c920e5b048f837ec0d92028f072b82f1c189605170539823f411e608f9070b838dc1c62051f07218294c144600c303c940396084a0937072f824bc1262008b0729801741cb6091f0444837ec1bf20f9d06e08370c1f26042907ca83e641f3e0fa307d483ec41f6e0fbd07e183f241f9e0fd50720838fc1fd20009057682b9c14fa00e501478395c178e0c4b028b830ec11f2064503238190c0c820e31080783f6c205610390287814541fba0d6b08108406c1fc6103307f5840b41fe2102507fb840741ffa101708018070e202610088072c222400ba0e5b048f80a0c1c8a0e5306e1837ec125e093503f18208c050a01c30089810940ff60779070b824c41c720787071b80a34126e0e5f003882034107a0885006f8022c00120aed02ac838c401ca022500ba82f1c0b060c4b061d819140c8e01468142c0f7c07ba03c503b281d0c1c8d01478718824c41c720937072f824d412720889071f837e41b82002b02c88164c035a06790030801b400de030b00118390c0ed602bb07278046c0e8a0e47008881224019e014b00a3403961c6e0e3100ba8394c044a0e170498838e4051a0889002e824dc1cbe0071049c8022c1cb6091f072b82414084205eb04a980adc05ba059302ce818c4065a01ad00728182a03870dc306fd824bc126a07e300898396c123e005d0411810940ff60779070b824c41c720787071b80a340f1608890729824dc1cbe0071049c8037c011600090576803440a360559071881474044a0175002d80624187601ad06258070c050a059305e3803b404f6058503028395a0ab30889002e8394c00e2008b004c81a5c0d3a08f9072b414761c7200d101468394c1c62022500ba8016c031201ad01428164c04f6065f02c24146e1c7200d101468397c051e0e5705e3814840a2e08f90718808940a3e0175002d806241c8601b7052980a14184605fd013d410a60da206c907c683e3c1f120f8b000883e1a084b093504978396c1bf60dc30214810920a330a9703f1410a611120e5b048f8017405060e45011d8393c08c60e5301ed824dc1cbe06a50406820f4110a0c430038824c401be008b0214805841cae051704a1823f411f20e170718810ac044a051f02c08390c0b52015b824e8129402b60477072381d0c13ca0764828bc395c0a420e39072f8002415ce05e30610830641c8605fd052182fd202c30e5304448396c123e005d0141839141c9e03db049b8397c0d4a00710406820f4110a02b702d480584104e0835070b8144e0856049c80b0c394c126e0e5f072781a941112005d003882034107a0e5b048f82214056e069102d4816740b26015102148395c05060e4501ed824c41c72093900458091c01320b3501558254c0a22028900b08057c02ea0e1700d681c340ed6076103a1828441c8e0a63023b81436183e049b82fe819ba05570e4f0444823f411e60e17071b810ac02ea049d0252806b402b604770036801bc05560e468214c394c11120e5b048f8017405060e45072780f6c126e0e5f0352801c412620e39006f80a3c0bd6042900dd816a40c62049d041a8091c0536060b030a8174c08f30e3704798144208830e5b06fd8370c001a072f013ac3134080e0c44812cc18c40b3a0e5700788022c1ca6005d072d8247c1112083d0407837ec0da20947011480964013208f70471823bc06c2000d03978385c1c6e01b901f380b741c92026d008a81d04114202ef01968057c1c9e0a8d055a82b6c10220a37006a81e9204db0e5b06fd8370c0fc603f705438312204b30e5301148251c0b3a0593072b803c401160889072d8247c00ba02830722820f4101e0e31013a809b40e5e025903a0822841a4e018305cc80bbc036a01af070b8079400da006f01968390c0ec6015f04ff8393a04b30e3101148251c1cb603f7012c409d61c620e5301148251c0d22063102c98395c01e2008b002e8396c123e0889057682b9c107a080f072f83f940bd6066f03058184408020e49013a8385c1732043d84508227c0877074305c5409d6086e0e4f05468298204db0e570078818c40b52059d02c98022c1ca6005d072d8247c1112083d0407824dc12ae0203013681d0411420d2700c182e640ed601af00378385a04070e570078822241c7e0df906e0800ac1c72020304728237c05ae0e17071b805d4035a01b500238018400c6006d003780c2c00460e4303b08393c0c0602bb0502810dc02be0e4703048182c065a049f02e38141c17e602ed0239817fa04db0e5b048f8255c1cae00f10318816640b26058f0406820f4110a0283072280964187e03f7008981fec04ea026d03058184408020e4903bc81e1c08730e17071b80c2c0461026d872b803c404da0e37047881e1c0f120e170724810c4061601af01ecc09dc01d9030b8031801b400de0e43013cc27fc0ec1026d80ba80b74118601b5013c809b4120a077b0129409d61cae00f10318816741c9e03d9072481de40f0e0e17071b82414086e015f016e8182c04ea032c8101c24dc1cae00f10444838fc1bf20dc10015838e411ca08df070b838dc02ea02dd00d6806d400c2006300368016c00de0e43001181d84061e0a0504ff8393c086e015f030580cb4093e02030332809c6028a030a812cc396c123e01b9072b803c40c62059902c9809c41c9203d9011e80964189605eb024a8184207b30e570078818c40b520e4f01ed810a408ba0609024e8174c02be0e3704788385a04e30e5b06fd8370c04e204230625409c61cae049505eb818441c6e0175016e806d404d3026d0128409661cb601b9011e80f620373083f041e809c20133024700a8820341112083d072d8247c110a02b70318816a40b3a059300458394c00ba02830722820fc101e0099047b823ec11c608ef042d823e406c20e17071c838dc1cae093700ba80f9c12ae0e49068f835441ac202dd012c81dac0ec2089f03a081d0c1c8e01b90134809c6022e0c29048c406e61cae0e3f06fc837040371) (ReplayFast.packedGroup 3 0x41f85fa8107c1c2e0827014281a5c0b0605718348819d2083f008b002e8396c123e0889020f8209c12a60d1d03b04107e01860931071c824d41bf606d1036481e4c083e0a31006ac03540f51041f8444801741ca60937072f801c41cb6091f006f8022c05060e4506c9834b412a607670419820d4111e0e4f035280f6c083e047507b48127a0ac70e39072f8002415ce0a7d0529828ec16860e4b0610817e417e9056187248391414fa0e4103648288c143e0a5304b980d1c1c850489872d8247c12620e39071882cd41ca60225044480174126e0e5f0038824e401be028307228250c11fa08f301428385c1c6e058300ba8164c0d22))
def a12 : List (Nat × Nat) := [(76,0x3c01820af054828c14008c04001f00dc068), (106,0x5b0278130097049021806e019), (114,0xf006d03541820bf057828c11807c), (163,0x5c41f20c105f82bc1500a3050024411806802d00e80700300120070032006), (173,0xb003801920b0057828c14009104602000fe06102e01600a0019), (176,0x7a03c01c00c105f82bc14608c03e01a00b8055), (220,0x1fe0fd05f02f01760a3), (225,0x1bb0d8625b), (257,0xbc058028012807f83e01820b905782a01460a0048823010006802080d8060029), (300,0x2e20f807803041720af051828010007c03701a0082037), (308,0x2680b403b81d007803801b80d404e024), (310,0x2000ff07603541780ba051827813807c), (312,0x9f02f80fc05f01f80e806c02e), (314,0x4001fa0f407602f017409e04e024811407c), (316,0x7083241600a00488230110010), (322,0xb0057828c14009104601c40a204d), (341,0xb004a01f20e006082e415e0a8051828012208003f81a00b805502800e0060029), (389,0xe1058028c14009104600a4032009), (492,0x23009803b81600700370138064028008), (494,0x10007f03701b60c105b02c014609103e01c40d2054), (527,0x4001fc0f707903c01cc0de06c03481a00c606082fc1700b605802bc14609c04a824411808803f81f00f407603881b80d806802680f806a030), (530,0x7803741820bf057828c11807c), (532,0x17e07f02000fe07a037018409e03e), (540,0x2500e105a02c01500a3050026012208c03400e0060029), (541,0xfe07803bc1d40e6057824411e06e), (542,0x7f03c01d40e605f02c015e0aa05302440dc02e), (544,0x10007a02f01740a304f024411a07c), (572,0x1fa0f906082f0146034), (580,0x7c83c01820bf05c82bc1500a304601f00f4068), (589,0x17e07f03dc10007f037017807c037), (646,0x2fc10007f03e41e80d805c02000fe078037017807c037), (649,0x16007002000c205c02a8140040019), (651,0x2000fe07a02e016c0b005181e00e2069), (652,0x7e83741b40d505d027812408a), (653,0x4001fc0fd06a830416c0b005182440e206901f00d4032007), (654,0xf005b02a014607f03d81b80d806801f00d4032007), (684,0x1e00c105782a41460a004601fc0f8068), (688,0x7c83d01b80d2066028c128054), (689,0x10007f03e41e80f006c83541700b6054028c0f0068), (696,0xb883f810007f03d01d80dc03e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b90406820f4110a0283072280a3c0a42051f072180c5c01860c3f023181284093a040f023d8392c083f0beb06314030e1c2e0e5b06fd81b24189603f706288044c0ff60c2300618294c0f1d0317872d808f414ae09ff062580afe18aa0ade8101c38c4107a080f072780c2c035a01b7028f8060c1c8608a1015581d0404790099806480a9c12a20889002e8394c087a063102d4816740b260e5701478096401320203012340a9e11120e5b048f801741ca600df004580a0c1c8a0dfb06e18257c12b608330413820641046083501148393c1c2e023901ed80afc1cbe01b901fb81f8c062e043d02c081674083e02a7015a8395a087b083d040782e1c1146089f03a1810960aca0e46818bc370c1bf6005d04448022c1cb6091f04af8208c103202bf072f806e40fc603f7072980a0c1c8a0833072780f6c0472095b01148037c107a080f018b8107c0b020b870105c082c113d041f84138385c10660e4f072d8247c05060e4502d4818c408f20e4905438312c178e0bd9072b80a3c086e0608815fc394c11120e5b048f8017405060e4500458257c10660e4f01ed808e4104e0e1704ad808a4106a00df041f8203c00e2058102ce818c4057e02a7017980bd41c72015b01eec2fb411b502bf84448395c051e0233021b80ad40c1502a780cd80a9c1ad1015b857682b9c107a080f021e4032601160e53002e82224126e0e5f00ad803240d4a06970065c20cc1c9d00c9872982224083e00c902908056c1b22022501ee80174126e0e5f00388396c123e00df004580a0c1c8a00cb0419811e41c9e05a901ed8160201970e5b020f8066c11120e5300648148402b60d9100ba8247c12620e39059a8089407ba008b049b80174051e051702f082f240bc60e43072f801c401be0283072280a1412a605810540816640492057300658385c056f070b013bc298c0f75015b80648396c083e019b01ee810941112005d0729824dc1cbe00710498838e41272091f006f8022c05060e4504a1823f4120208f901428385c1c6200c101128147c02ea0e43015581a9408ba042b02c08163c0b2605a903488056c1c620e17072f80c2c01d200ed00db8124c04ee066e8155c393c05130a5700a3c27fc15a900c9872d8107c03360889002e8394c126e0e5f00388247c01be008b014183914019206a50727820cc050a0559034b838c411fa09010112805d41c2e05830185803960b2601ac8064c396c083e019b01ee8222400ba0e53049b8397c00e20931049c82034107a091f04428037c05060e4500a880adc0b26059902d480394179200c904a1823f4120208f901428091c1c2e048900ba815cc0a3a01ad017180b14028e030b022680aaa019303dd072d8107c033600e502f082f241112005d0729824dc1cbe00710406820f4123e0885015b81a440b52059d02cc8164c02a20931071c824e4011602830722838fc1bf20dc10015811e40ab2024704a980a24057e0b3500ba82a040cea066f00da8092404a20453009c806240192057f808e808bc0af7002302bcc046c0221047984198209c1c9e0e1701ed80ea608ba0478815fc107c057e008b049b8397c12620e3902fe822241cb6091f002e80a0c1c8a03dd00cd8394c00e2080d041e82214056e05a5007282f1c0bc205f90725810b418360bc902cc8164c02a20ae7053e81564048e095305a182cd402ea0a81013480ea208f3042b024e811d6106a015f04a9410b6148e0a490521828fc1c2e0e4307278030406820161822e80fea01cb02bf020f80f74084a0931071c824dc1cbe008b04448396c123e005d014183914189600e502fc817f41c96042d060f828fc1c9e045d00b0410b61112005d0729824dc1cbe00710406820f41cb6091f044280adc02a2041f00cd824d4125e0931049c8037c1bf60dc304a1823f4120208f901238385c09120175028e830ac0c8a064703f18044c028d019b848f811e201cb0889002e8394c126e0e5f003882034107a0e5b048f82214056e069102ce816640b260151020f80f74084a0931071c824d4125e09390045837ec1b8606c9033a819bc1856064503238190c0c8207e300728044c104607fb02ac8091c033608fd04798385c0f1e00c1071b4066e123e0b350444838fc1bf20dc100158144412a6028906cb805d401960a81009c806d40492011100c58177c033502bf820f80f74084a0889002e8394c126e0e5f0038824c41c7209350497824e4101a083d072d8247c110a008b034e817ac056e06310348819d4057e0c4b06db811d2057f005d072d81754181e0c11006d80afc0c2a0e4f0216820cc15aa09ff0721411d6123e0dfb06e181b2418560da903f18044c104607fb04a98350411fa08f303c74107e07ba04250444801741ca60937072f801c412620e39049a824bc1272080d041e8396c123e08850045837ec1b860e57014781a740bd602b7031881a440cea041f023a8312c185607e304118091c166a05638308810060802060a823ac395c00120a7d02ea82f840c2208f5006d4107e126e0e5f07298395c0d3a093904448017400e20931071c817ac051e080d041e8396c123e0885015b81a440cea063102128022c08ea00e481eec10941112005d0729824dc1cbe00710498838e41272080d041e8396c123e088500458392401ca03dd020f8395c0d3a05eb015b818c40d220675023ac30ac18960bd905eb83a841c6d041f8444801741ca6008b049b824c4084a0e49007280f741cbe0071071c824e4101a083d072d8247c110a0bc70625830ac083e0559047c820cc1c9e06a5015b81a440ce20675023a808cc0bfa0e4b02b0c28ec183d041f8724803941cb60425048f8022c178e0c4b06158222400ba0e53049b824c407ba0e5f0038824e4101a083d044281224083e0233034e815c4056d041f872d8247c1112005d07298022c126e093102128392401ca03dd05e38312c185604890288838c4044a028305398158414de07d1072f801c41c720939006f8391400120ae7053e8158c18320c1f051282d0c131e098b02fe8264c083d) (ReplayFast.packedGroup 2 0xe488061c396c123e00c900dc816a40b3a059902c980a9c01160e53002e822241c7e0df906e0820f4101e002b04a880af4013208e700cd823f411e608f9071c80b741c2e0e3100ba815cc0406015f019680bac05e202ef04508227c0e82074307238030c036a01ad00c48099c00c2030b01298008c017a00e3008d81274093e044700884030e1cb6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x8190411820d41c9e0e1701fb81f8c04a60c4b013380bae1cae028f0078810dc092a06088133c393c178e0bff07248318c08ba0abb02504094e1c9e04630543812740856) (ReplayFast.packedGroup 0 0x30e054e008b07298222400ba02830722837ec1b8600c304ab820cc104e))))
def a13 : List (Nat × Nat) := [(76,0xb883fc1f00f006082bc14608c04001f0082030), (97,0x2f01710b003fc1fa0f006082f81780ba057828c11808003f01f00a0030), (100,0x3c01820bf057828c11807c), (101,0xc10518284122060), (114,0xb882a00d003801800a4048008), (163,0x8003841b80d80648280122060), (173,0xfe07802f81600af05182440dc02e), (176,0x15406a01d00c205802a8134088014), (205,0xfd07c8304146034), (257,0x9404001fa0f905f02e81600af054028c14009104601c40c003801b80c0048019), (261,0x7702f81600af05502980de03f), (297,0x5801fa0e006e836c1460800280134040019), (315,0x7c83241700a004c8250110018), (324,0x8003e41c20dc0648280122060), (339,0x3c01820be05c02bc14607c), (341,0x8003e41b80c90518280122060), (347,0x7c83241700a004c8250122018), (351,0x10007f83ec1de0e106e03601a00a0), (373,0x17807e83e01ea0c105c82c014609104001c40c2019), (468,0x2c010007003041780b8058024410006102a814009a019), (494,0x7f83e417c0b805b82c814c036), (512,0x17807c02000f207603a81a00aa038), (527,0x8003fc1f40f906f035c17c07e), (530,0xce05181c40de02f), (534,0x2a80f906c835c1a80a303a015409a035), (542,0x7f82f81600af05182440e206f), (570,0x10006082f01700b00488184042019), (572,0x16008003041780b8058028c14209104001c40aa04d), (688,0x8003e41ec0f406b8354170078), (689,0xbc03e010007903b01a00aa038), (700,0x40c0b403a00f007002400a), (701,0xb404201d008803c01c009002800c004), (703,0x5a02100dc06a033011008403c015009002800c004)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdf004580a0c1c8a0dfb06e18393c1066006f072b80a3c02a20e5f003881a7403f609390498824bc126a023b071c81f8c189205eb0615829bc0cea0ad9034880f7c0b0d01fb80378395c1ca60151072f81a741112005d003880a3c1c9e08330031802241cb6091f006f8022c054e095700ad803c40452058502c98165404b20361071c838c411be0e37016e805d4036a01fb00f8405461112005d0729801bc1cae028f0727820cc00c6072f0006802241cb6091f006f8022c107a080f049b806e4087a02a704ab803c4045206b302c28164c0b2a0631012c838e411ca08e3046f8385c1c620e3700ba80f9c05ba01b500f88392403f6026d0061c1d041141006f802e8393c10660889072d8247c1ca600df004580a0c1c8a019b006180544054e021104ab823f4120208f901148385c1c62017500378397c03720247072180f5c00da051f00728160200df005d0727820cc11120e5b048f8022c02a20957003180034107a080f0037806e41b0208a1044f81d0418ae0241811e8312200df0e5b048f8022c02a202a70473838e400ba0e4f041983f941112095707298084401860063041f820f402b6006f008b82464185a02f10120819d40ce205f906b88392c09130a3f056b4090602a202a70473838e411f20e3100c18396c033601750729801741c9e083304448247c011609570114824040186067f0348806d4036e0521028f83454048102f187298084415da0ae7041e8203c13d2075505c58228a05270e17051f8297c14ae0e4b07218034c0bf2006d00768080e0cfa06748037c222400ba008b0727820cc02a202a7047e823e41cb6091f04ab8394c0422015b0693801bc047a02028037c38c41c2e0e5301088393c15da0ae7041e8203c0da206c903a08228c171609e9055881d8c15ae006f0116c295c0e31020384448017402a20e5301088056c1c9e0833072d8247c0116095701538018c001a000905768311418920c0d06bf8187415b50151872d8066c00ba0e4f04198018c0e5e000d04448247c1ca600df004580a0c1c8a0dfb06e1824dc1262092f049a808ec1cbe0e39022081f8c189202ab003882f2414de0e43056d80f5c181a0c07052e8254c150205e306c88385c0452029302c1805d40b3205728061c01741c9e0833003181cbc001a008b07298396c123e088906fd8370c018609370497824d404760e5f022081f8c1892069706068032614de0ada8061c396c0336005d0727820cc1112091f07298037c01160283072280a9c042209570065823f4120208f901148397c1c2e0e3100dc805d4048e0e43028f80f5c00da009980728160a00c7008b0729801741cb6091f044480324054e009902c98018c1c9e083301788255c019602bd011481acc1cbe0e5700dc8239c033608fd047c838e41c2e0e3100ba8080a00c7009907298030c019202a7040682224107a0e5b048f822140116005d00a88395c11f20e3101128018c019606b704ab820cc1cb6091f072f806e41cae08e7071c8240403360889002e80a0c1c8a0dfb06e18209c10320823041a80fdc0fc6051b06258258418c60c0306028122202a300990444801741ca600c9010880a3c0d6201510031402661112005d072980324042200c301538396c123e00df0045802640a3a05830112808b41c620957047c820cc1cae06b10727414761cb6091f00648222400ba0e5300458032c1cbe01b9006180a9c101a083d044280a0c1c8a0dfb06e180a3c1cae08e700cd823f4120208f90290838e41c62051f07218091c0d6e09570419820641046083501fb81f8c0a360c4b04b081224180a0c62828dc385c1cbe0bc705ff8392418c6045d0060810ac15720abb07258128c0a2f00d30249c12ac01dd0489870b8395c1cbe0c43023182a1c12c20c2307248318417d600c1021582e141c960e47023ec034c08e60439807780a86095604a28123c393c10660a5704ff80aac15ae0ab5011e4032e0d4e06a500658255a01330889002e8394c0192021100618396c123e00df004c81602042300a1021e8397a013300c901538394c00ba0889041e8203c044a021f071882284113e08f903a18395c1c8e028f02b38054200c7005d01238209c1c2e083501788393c0b52059307298030c019202a70444802641cbe02110473823a411c608df072b838c41c6e028f021b805d4093e01ad023b801b400de006307238390c0e86027f84f281d9a04230889002e803241ca600c3004c8397c00e2015b01238209c1c2e083501788393c0d22063102d48166c0b2e059301538022c1cb60aed0573820f4101e0e39015080c0401c2032f07188060c035e01b50036801bc00c601d50721808440e8a08a303b382794171500e1872f838e4060202a1048f80a0c1c8a0e4f0133839241c7e0df906e0800ac051e0e5700cd823e4178e0521028d838c402ea0183028f806dc1c86006105298008c1846011b02fe819d40cde027b013f8114c08fa00e101178044408c2049c8123c0bc41c9e059d07298030c019202a70045801741cb6091f04448255c057a0229004c8397c00e2015b017a8091c033608fd016e8385c081f015f01964091e1ca600c30064822241cb6091f00458255c04520099072f8017400e2015b017a80a9c057a02f10727816740b260e570147809640ab20247071c82e6411be0e17071b80c5e02be030b816e80cb205e3059307298030c019202a70045801741cb6091f0444820cc12ae02bd0114802641cbe007100ad80bc41cae028f012c81564048e0e3905cc8237c087102f184198239c033608fd047c838e41c2e0e3100c180c2c050b017500db4030e11120e5b048f8017405060e4501ed8032c05090099872d8247c019201b902ce8164c054e008b072980174111200c301298255c057a009904738066c11fa08f9071c80b741c2e0e3107f2805d4065a015f01014094e0c6205a9072d8247c05060e4506fd8370c10660827040c8208c106a0e4f070b80fdc0fc60253062580bac178e0e490133c11740a2500c3872d8247c019201b90318816a40185) (ReplayFast.packedGroup 2 0x8e5046f8385c1c6e0437017580f9c188a0e49023182a34093a08350108c057c12ad01fb872b803c40bd6032f0305838c417320437070b405461ca6006f072b81ac411120e5b048f8017401be0283072280f6c00e201bb031880a3c00c6008b0498824bc126a0e390220817ac092a061101518036a00df005d003181cbc001a0889072d8247c1ca6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa8d024e405461ca6006f072b81ac41112005d01478396c123e0283072280f6c00c6000d006f8022c1cbe007100dd8164c0b52063100a880a9c02b600f1010f807ec1c72) (ReplayFast.packedGroup 0 0xfdc0bac02be03e706228392408c6))))
def a14 : List (Nat × Nat) := [(49,0x1e00c1057828c11807c), (55,0x1e00c1057828c0f8060), (76,0x7802a00e206e03601a00a003801800a4048008), (97,0x5f02c015e0aa053027c12202e), (100,0x8003ec1c20dc06d8360140060), (101,0x2000c105f02f01600a304882040fe071), (112,0x5f82c013609404001fc0fd07003041720b6058028c12208003881b80d205001800bc040019), (168,0x3f81f00f006082bc14607c), (253,0x1780b004001fa0f807603041780b9058028c12208003e01e40e206803081600a004d02080e006a019), (257,0x8c83f810007f03d01d80dc03e), (264,0x10006082f81780b00500184042019), (278,0xf907083641500980448218108008), (288,0x2000fd07d03b01c20bc05d028c13c07c), (297,0x2e210007f83041740b9058028c14209104001f00e2050), (307,0x16007002000c20550280134040019), (319,0x6783241600910470230110010), (322,0x9402a007003501800a404c008), (329,0x3f81f20e106c828c13008003f81e80dc03e01c00dc052014), (336,0x8c83800c205e02e01600a0020), (389,0xa0020008203e01c00d4060020), (395,0x140040018408203e01c00d4060019), (519,0x140040018408203e01e00e0060019), (540,0x7002600c205e02e01600a0038010006402c014), (574,0xe004c01840b805802b814009e03801b8080032014), (580,0x8003e41c20de06b8340140060), (585,0xb082600b0038010006402c014), (651,0x16104c01600ae03801b8080032014), (653,0x4001fa0fa07c83d41c00db05f02e414609803f01840a004d01c00dc06a020)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xed83108092201430889072d8018c16ae0c7f072780174140e007104a38022c01ba104505d0820cc123e00090573829f4014202f3071c8238c11be0e3105f0814a4151a0b4101ac8312201bb007104a3803c400c60889072d8247c00ba02830722820f4101e00df0114835dc051e08a1030881d0c0c620e47006dc0f140b1100a18038803c400c6005d07278281c10660e5b063f82d5c11120ba108228391c0142066f0349818440a520b370718402861c9e00090573829f4090a048b072582b6415ae0a3d050c8390c17c20527047782d0201170b7d005082e9200e3005d040682224107a0e5b048f8018c16ae08850397831fc05060e4500458395c01da0937049c824c4125e0935072f838e408820233006d8125402b209530210801c41c9e023b0503810fa00e30e5f072b82034107a08850407801c401ba0a0303aa827b41c860e470219811dc0c1e06930077840ec0cdd00dd872b82e84174a00ef0349818440a5200dc8038c395c01be0071011480f6c051e061100adc18c40b110159872d8022c1cae091f002e8018c18fe00ed049a820341112083d05ab82214125e0441024a824c41c7200db049b8397c04660939014183914101e0833041381d7c0ea60e4f070b81a7c086e060f031881a4c01de0ba5044e8037c00e203db01478052e043e05888077c397c16fa0b7b0106403b601160e57040682224107a0e5b048f8018c16ae0885063f80174101e095f04ad820cc104e075f03a98393c1c2e08a1045181ad4056a043706bb82ddc16fa0b7b05d08397c1c8e0d75017a808cc01d304770069c411c0c15008b840682224107a0e5b048f8018c16ae0885063f80174101e029700cd8056402ea008b04af8256c10660827041a81d7c0ea6022107278385c114208a306bb8354416ee0ba1072f82cc4165a06a9017a8390c1ad2006d0068c0cc40359008b872d8066c11120063014b805d418fe0159002e82034107a091f05ab822140e5e0937049c824bc126a0e5f022082f24011600d103ad81d7412a602dd0110815cc066a00d30727808ec087d00d383d98057c1ad100d1872d8066c123e005d0031831fc125e080d0444820f416ae0885049a81104178e0e490045803041b860dfb039781f8c02320bc905e5824c41c72029700ba8056405060e45071f837e41b82002b0076803441066083503af8393c08ba042b00698019c0ae6022f01718052c095600e900778016c00c200cf8067815ea02970e5b048f8017400c60c7f0497820341112083d05ab82214126a044105e383924011608330727810ac05060e45022e81d7c106a0937072f8052c17420ba5059682dec1c860e4701ea8054608ee04a280a5c017410660e4f072d8018c18fe0889048f80a0c1c8a0239023c4034e1c9200c1012d8101401d200ef01fd801b401a6034d07218392c165a042d04cb4034601160e5b048f8017400c60c7f0497820341112083d05ab82214126a044105e38392417920937072f824e40336029700ba8056405060e4504a980b7404420573012e80cd4096600d100a581a5c1a5e0d6903b18057c111e0e4f05d6808ec180e0ad480a5c396c033601750031831fc16ae005d044482e84174a03cf044781d8a01db008b072d8247c00ba0063063f824bc101a0889041e82d5c110a0935022082f1c1c920bc9049b8397c0336029700ba8056405060e4504138254c1a9a02dd068e815cc096600d103b180386111e0ba48068c281c14160e4f03d980ea20117005d040682224107a0e5b048f8018c16ae08850397831fc125e0935022082f24178e03e90498838e41bf606d1070b8209c011607bb03e28291c01ae07a28045c222400c60297072d8247c18fe005d04138254c0442092f0406820f416ae0885049a81104178e0e4900cd805d402b20283072281c240eba070b03868390c0682008b00d680e0401a203d5021380dc201a30e5b0031831fc1c9e023b04ea4022e166205e305d04018e00ba0e5b048f82224101e080d00a88066c01c20931071c8018c12020b350146838c41c2e006f83848218200c7005d003181cbc1cb60151048f8022c01c2092f049a8110417920bc701f48392412720e530037806ec1cbe06a50444801c405060e4501ed8022401be00d100768052c12a6047902d48161c0b02052101128364202970e530114816040b3a0d688076c391408ba0e5301ed8037c106a095301148057c0b020e1702d080e44068202b707214034600de0889072d8247c00ba0283072280544011600e104978018c126a044105e38392408ba0dc306fd81cbc0fc6011905e4824c41c720e5300dd8397c0d4a007100cd80f6c011200df071f837e41b82002b047e823e41c2e0e310060810ac044a017502c08163c0b3205a102b980e4405c602d901a58056c02960111008d8008c01a2005b00764056e11120e5b048f8017405060e4500a88022c01c2092f0031824d408820bc707248394c00de03db006f81174011201bb072f81a9400e208f90718808940b0205a101c880d041c8605a9047e8385c08560c0d04a18099c094e023b04ff811fc15bd00e18729801bc03760e5f03528222400ba0071072d805440336091f01418391407b600df004580a9c02b608e7047e8240411f2021f071c8385c1c6205810180805d40306059302cd816740b52069100da80384062e09568070c087c106608350070406ee1cb6015100cd8394c1112091f002e80a0c1c8a006f01ed8018c0e5e008b06fd8370c126e01b901538239c11fa0901071c806ec0d6e06a504ab820cc1032083501fb811040a3607e280ddc396c02a2019b049b80a9c11f20e3100ba8394c044a08fd070b8239c1c72090104798222400ba043d048f806e405060e45003780f6c00c600df0045820f4101e058102cc8167404a60957016e8057c065a057301778030c088101518729822241cb6091f002e80a0c1c8a006f01ed8018c001a00df00458395c051e06b100a8824dc0372043d0153806ec01e205a903188094c12ae0259071c8239411be0e17071b810dc03f5) (ReplayFast.packedGroup 2 0xb5704448247c05060e4504a38022c01ba0ba108228391c01420c45054682a4c1c92015900fd82ccc11de08f7059b8390c1c6e0e170308810bc068200c10106c18b407f501fb872782b9c14fa0e310294818441682069303378121409160e4b00ddc28f415ad0159807880bcc062a0e3904728238c11be0e170718838dc086201750060803be0c1e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa070419820341112083d072d8247c16ae08850397831fc1bf60dc30497824d4047607e300acc312401bb0a6f056c4028600e200f10031801741c9e0a0704198396c18fe) (ReplayFast.packedGroup 0 0x1fb8031801741c9e))))
def a15 : List (Nat × Nat) := [(49,0xf006082bc14607c), (55,0x5c02c01520a60520264122028), (56,0xc105c02bc14607c), (69,0x2000f1076034017c0b0057828c0fe06f), (80,0xfe07c030415e0a304001fc0f807903b01d00c0041), (103,0x2d01080740370110070032017009002800c004), (104,0xa082a00d003801800a4048008), (105,0x7f03e010007f03c81d80dc06802f016007c038), (109,0x17004001c40dc06c034013c09a030), (110,0x8003ec1c20dc06d8340140060), (112,0x10007883b01a00bf05802bc11e070), (116,0xfe07c02000fe07903b01b80d006102c013c07c038), (118,0xbc82d00e803c01c00d4048014), (119,0x7c02d010007903b01d00b003c01c00d4048014), (165,0xb802000e206e03601a00a002f), (168,0x16007001fc0c205c02c014009e020), (172,0x4001fa0ec07083701b60d005e02800f8060), (173,0xbc82000e206e03601a00a0030), (221,0x8003841bc0d70680324140060), (253,0x1820bf057828c0f8060), (262,0xbc83500e805c02c0154088014)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x223003f806b418e60c75063b831a41dae0edd02a68159408be0e71044482574105e0815005481d34073204a902c681bd40dce039301cb812740afa0353052580dbc0a46099b075c406de127607250637806b410ea091b005083a04102a0beb03a5806d6170e0c5e80d6c1c9412b609590444820540e9501958392838141c7a0e8f06f2839dc1d3e0e9b074a8055c17d60a4700c583a640ace0c5f063680654032e06d303a681df4100207c080cbc1e640dce07bc80cac1c940ff2016503a6820e40f3206e700c7c1f940f7d006d8036838bc1c560e1b070e824ec18de091b04568256a00db072500368053c1c0a0e8f073b83a7c1d360e9505f58291c02ae018b074c815940ace018307318317410da0875043d8220412420915039f81d04113e07e30369829cc185e0c31001281c140efa0a33045d81ba4162e08cd057f82bc203170c6b00c4c2de418bd0183874f839dc1d1e0e050392815940ace0e63062e81cfc0da6084703be8232411a60b6500afc243c11750157849f80c0c1cc5014f84568209c01420edf0743824ec019b091b04ae402860142091b0745824ec01970c6f04aa4028612a6095d06378022e127200718181839d200db0e37071e8395c1cbe091b0413824ec18de0958802dc022c00e2005d040682224107a0e5b048f8018c16ae088503978022418fe02830722838fc1bf20dc10407800ac128e02bd00508397c0d52006d04508227c0e82074303a281d5416fa0e47023b80f0c01960e57002d823dc11ca08f10718838e41c6e02210179817ac05ba01750337819fc0d020685034481a340d26032d01da8053c02ae038701c280334022201d102708072c03e2054d02a882e840a5200bf00da8171c031604d48066c38dc1cb60117011781104092a0250805ec014c00c30189013d4016e1c8e03c3072f811dc1cb60c7f05ab8385c00c20e3904718237c1c6e005b07184018602be0e57021b8397c0d5202bd0179817ac0cde068f03498127c0472060e802dc08841c2e015f072b810dc1c8e03c3072f811dc0d5202bd0406820f41cb6091f05ab8221401120c7f06fc83704101e002b016e805d4019a018300db80bdc05da0061024f812b4095e04b1025b818bc076a038701c2802f40222019700e88072c03e2054d05d0814a40c1601ad00da8179c00b6018e805ec02f408c2012e8030c08841cae0437072380af41cb60c7f05ab838fc1bf20dc10407800ac1b3e023902b4818240c36062b00d6806d40766005b0030814240046019500c7406de0d52091f0196812d40d12049f0253819c41b42018785498312203070e57072f8396c123e02f302f5836641ffd00cd872b8385c086e0e5f015e8396c123e0e39048280bcc0bd60d9507ff4032e1cbe06a9015e8396c123e019b0473823f411e608f9016e838e41c2e0e3101798057c04420175019680cd40d120573033883134185a04408036c022c01420e5f0354801c4057a0947040682224107a0e5b048f8018c16ae0885002e8203c04360d7300658280c1416075d03aa827b41c8608a3072382e3c08ee00eb06a8803341cae019b0473823f402ea0e39070b8060c02be04350036806dc01c704af024f403361112080d041e8396c123e006305ab8221400ba00cb03ae801c4128e080f03aa8228c171e00eb0045802841cbe09ed0723811dc16fa0a0307218282c05ea0d73015e831fc1afa043300718033201d7080f040681e5a01c70e5f072d8247c11ca08f1071c838dc0bd60ffe8066c1494086606a9070b8057c00da00cc8065c01741a4e008b06b98018c1aee00a1072f81aa400e202bd04a88396c18fe0b5704448247c05060e450573829f4174a0ba105bd822541aea0e4703b1811dc07860859068a8032c1cae0b4103858385c086e015f0066c127c0956062f00758061c0c1500cb842c81b440d9208fd059681c620143007104a3820341112083d072d8247c00c60b570442831fc00ba080f05bb8093c11460d7703aa82e9201170e5b0031831fc16ae005d048f822241c9e08330503807ec12ae008b072f82ddc049e0d7705d24022e00ba0e4f0419822241cb6091f0031831fc03f6095700508022c1b02024e8050c01c400ba0e4f0419822241cb6091f0031831fc03f60957015e8281c16ae028307228032c0d42032305d08395c10ca0c1300cd823f41c620ad5070b805d4151a024707244022e11120063072d82d5c18fe005d07278281c03f6008b0038820cc123e0957015e82034107a0885004480a0c1c8a080f00508395c033608e7047e823e41c720e17071880bcc04420175007182f2c189a0c45054682a4c1c9200cd01238037c1aee0da704508227c0526074303a882e4c15ae0e4706118122c078a0da3033681a2c0722034101a68265c1c850247871882e84208a0b3105968391c1c8603c10036810bc047f0341011dc06b401e3038101b84038e1cb60e5700cd801c411f20e3100ba801741c9e083304448247c00c60c7f00fd8255c044208fd070b80b7411e602bd050382d5c01c60ba1059882cb418260e43056a801b4151a01ad072480974018300c101244038e1cb60e5700cd801c411f20e3100ba801741c9e083304448247c00c60c7f00fd8255c044208fd070b80b7411e608e7015e8281c101a083d05ab822140112028307228203c01be0d7704508227c0e86075105c98391c078a00e3012480e6c0b320589028f8390c05560a5705498265c1b3603908071c395c1c9e00c1011f8293c1c9100a184448018c1cb60b57063f801741c9e0a0700fd8022c1066091f04ab801c4101a083d044281cbc05060e450407803c40472023b0050817ac0bd20e3907258239411c608df070b838c41c6e022100ba80b74048e00df06bb80a3c11420743072380f140b12059302cc818c4035a0249007181822048f0e370718805d41c9e0b570573829f41742056905a0828f415aa0a8d07248030401da03e6811dc30541b4a0ba0811cc396c123e083f0406837ec0d920495062282a341c9205d3071b823c411960e170062c03140f21) (ReplayFast.packedGroup 3 0x11cc0b6c0c7a030d0117c139c09a901b780db821a410e60887044b806b40da6085303be82b8c02be08d280dbc226c1132086b0426806b40da6077d04648234c16ca08ba80d6c1e640dda07bc80cac38bc1c560e1d0712824ec18de0beb00c58317c0ace0e288036c0a2c05220299014e80a6c04ca025f003680654036e0e8b076f83b3412360a4701178022c0359022f86fa801fc0446029b076f81c940786029d014880a2c18f60c8906458321c1dc20edb02a98117c0aca0e75044480284105e0815005481d34073204a902c681bd40dce039301cb812740afa035301b78148c03f7099b075d406de05160291014c80a7405360265012f801b4032a072501e1824ec036e0e870764837c41236))
def a16 : List (Nat × Nat) := [(45,0xc1057828c0f8041), (48,0x13605b01d807c03801b80a402c007), (54,0x6f033813208f03f01bc0c2056027813409403f01c80dc05200e), (56,0x1fc0bf05701f807e037), (69,0x1fc0c105f81f807e037), (80,0x1f20c105c02c014007e02000fc06e034), (94,0x13605b01d808e03e01c00dc052007), (96,0x13405a01d00aa03c01c00d4048019), (98,0x6a027013009504902100aa019), (101,0x7f83e41820be05c02c0140040), (102,0x30417c0b805a82c0140040), (113,0x94838010006102f01600a0020), (117,0xe8058028c110028), (120,0x9483200d00580280124088008), (167,0x1820b804c82440fc07802000fc06e034), (171,0x1fe0c005f810007e037), (175,0x3ec1e40b60598288124032), (193,0x1ec0de06002f81780b805b028813209104781f80e206f0278100068032), (195,0x8003f41f40ec07082f00f805d), (196,0x8003fc1ec0f106f02f80fc06f), (197,0x7f83e41ec0f106f02f80fc06f), (199,0x6c02e014209d04c8258110018), (202,0x1bc09803f01e00de056027810007e018), (203,0x6c035c1700a004c823c10e018), (214,0x6c035c1700a7050026410e018), (218,0x8003fc1ec0de05f02bc0fc06f), (219,0x1f60ee06c035c1840be05e02e016c0b50578288140099049023811403401900b804c018), (253,0x7f03a01b00c606202200fc048), (279,0x4fc0e406a0330190084022), (284,0x3ec17c07e03e81ec0d4066032010808003f01e80b804401e), (285,0x6402a00d0058028012408803801800a4048008), (287,0xc805401a00b0055028013409203801800a4048008)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbeb05238317c18c60c1b060f82c7c160a0af505b280c8c148e0beb06378246c12b2082d072783a9405e103618104831bc06c20a47015340d861d020ec5048d820b412b102a7863782fac15820c5f06318306c183e0b1f058282bd416ca02a70191c39ec1c6e0af08153c31bc1236095904ad821cc111208af0153408261d0e0ed1048d820b418ea09588036c0a6c053a0299014880a2c08ee03c30239811ec00da020901918385c1c3e0e2f07158386c1c4a093b06378246c17d6095904ad80bc403e608ad0444822bc14860ddd070c838a41c420165082f815340a3e033182c68160a064702090036811bc08e6047700a280a6c06620edf07668291c0116028b07458246c05360edf014e80a4406460edb04578321c12b50323814580a44053a029b00a7837d400fe0223076f83ac41cba0e1506ed83a2c0786054d01ad831ec19160c8707708160408be058d032e80c441cea088901918028206b7054d06fa8088c12360edf01e18256412b6082f0444822bc1cea105f02c6816040b0606af029180d661dc2035385e4830620663028b014880a740536047701048053c00da046f023d811cc07860145012f809940532093b017a8395c1d0e0dd9070883ab41d920df1048d8088c065a095904ad820bc103e082d040a821cc10f208890457839c41dae105f02a68100c0b1a058102c18123c091a06af028f8148c1dba0eb901f28318c189a0c4905f882f5c17b60ec1052280cbc0662078503be80fec0da6034d019ac25ec1335033181978234c0f7e08bb03cc828ac000a06d304cd825ac153d032f838181c1c0da5032d814580a44053a029b00a7837c400fe022307438246c1d560e5507078375c127603c30639831dc18d20ed7076e8153408be058102c68197406220e710444825740647082f005480294011a005f001180c3c061a0317816d80c56059606528188c01fc044603c3082f80bec0126015506a140bde02360022817ac31bc05ea0e7b071b83a0417d60a47062f8318c183e0c1b058282c7c16ca0af5057840bd618de03c3048d8256412b6082f00f9821cc111208af015383b1c1bd60e6b02a68417c0b1a058102c181abc0a3e0523076583acc179202b5853183062054f0beb05238317c18c60c1b058282c7c171209c70516828cc0f5a00030469820fc05e102098036811ec08e603c3023b8097c04ca029b00c880a74053202910145838141c3a0e3d0747839dc1d3e0dcd074d83a5402ae0beb052380bc418e20c6d06358319c054e0e99074e80eac076203a502a68089408be058102c68167c0b4205a9032e80bd4051a0813040e81c841056049d017581efc0f3206d300128211c0e5a06e9015a82324119a01f5043a824540ca607e3045d830dc15c60ae9062e82e240e8a020900db40bd6044a054d074a837341d1e0e3d070e838141bca007f01cb80e4c06a602f5017b80594014a006b002f81efc0f3206d3042381cd40dd102f786f2808941b9a0e8f071e838741c0a07bb03e0801ac0dd600a50369812440e0e0e91028f80dca05eb0e9506e683a3c1c7a0e0503c181df41d2606d301a081e641d2202f384bd828b205e30c5f06318307c18360b05058f82d9405df0bcf057840a9e1c3a0e9b023983a54148e0477074f82fac1b9a0e770747838f41c0a047b01e1831c418da0c6b063383a641d3a054d01128117c0b02058d02d08168c0b52065d00ca80a340e42082b024e80a9c073a03a7017581efc0f3206d300128211c0e5a06e9017783074119208cd048a822ec15c6000b05198262c130d02ef874e8117c17a20bd507498193c084e034d00f583a4405db096b01c840bae1d2a0dcd0747838f41c0a078303be81eb41d2606d305168109c12f60e908153c38741c0a0e3d0747839dc1b9a0e95052380a340e42081d040983a741d3e0beb015380edc057a07bf03cc81b4c004a0847039681ba4056a08c90466807d4122a065303f1822ec186e000b062e8271c146502bd83be81eb40da602b784bf828b2054f0e1d0702838f41d1e0e7706e683a54148e028d039080a9c0f7e0799036980094108e072d037480ad4119208cd048a822ec00160a3301ad825f41d2102b5874e82f4417aa0e93032780d3403d6039680dbc3a541c3a0e9b0523838141c7a0e8f073b83734051a072103df81e641d3a0e9f05f58398c036e01f504368193c113608a105ea82e0c10a60857060e406de051a072103df81e640da60025042381cb40dd201b705c082e0c119208d3057f80aae16d20af08153c1df40f5a06d30151c26041459028d812881b4c0e0a027b83be81eea04a30701011cc1e640f7901b7844d8317410d601b680cac37341d1e0e3d070e838141bca007f0128401b608de047b023980f0c08ee0145014d80a7405320291014580e8c075e03ad00ca801b40472014f01468022c0526028b07458246c053a0291013d8256a052708890457839d40aca0eda813dc0a2c0522029d014d8053c1bea007f011183b7c1c2a0ddb063d8322c190e0ee1076d8154c0aca0567073a8222404f600a08146c24ec04b60e87048d80a3412b608890457839c40aca0ed68146c37c400fe022307078375c12760c73063b831a41dae0edd02a6815940ace0e7104448257404f7089b041780734015201f902c6815f4034201f1016d80ba404db030d012ec0c440221025b86378096412b6091b074082fac03160c5f02b383a1204b30c6f0444822bc04a60c5f05f583b1c0aca0e6a8129c159c0ada0e6e811cc0a440532029b00ca80f0c04be026500c880a7405160e05071e83a3c1cee0e9f06e683a6c1d2a015705f58291c03160e9902b28159c0aba055707318317c18ba0c710633808e41116089b0435821b4036f084d00db8204c103a07e30539830bc145e08bb03d68234a04730e9d022f83a64044a0e9b052383a7c17d60e3b06e683a341d1e0e3d07028379400fe02390128c02ac0152006b00b2809260f7607bd03be8091e0f3206d2811cc08940a9a039902c68195c072e057d02768148c183a0bd50327808e40ca9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x28b014d801b404120c6f033580e1c105a0e83048d8256c10e60e0907278097c04ca0361024380dc40f6e08c9046982ff4178a08bb04878318a070f00a1043a8256206e3028b014880a740536006d049d819ac06c2048701918120406d2020906378053c028a0191014c8246c12b2095b04178207c105a01f30444822bc1c9e0ecf06e78381c1c9a0ea306e8838241d4a0ded073681534078a02f1003f8417c05f6009305f282fa401620131010a816340cae020f02c18075403ae051f0291806941d6a0c19019782f3c17a20bd505e482bc41d7a0ed3023281944186a0c6105bf80dbc13060027036181be40f7e07850097804440236002301a5c0d2c0081036f84cd8266412ea0a0c8191c082418de) (ReplayFast.packedGroup 0 0x1b0c0a741276))))
def a17 : List (Nat × Nat) := [(54,0x30817c09e04d01f80e406e029), (202,0x4401b00d706002e016a090030814009a04001800a403000e), (219,0xbe03f01bc0c005f02e016c0b004a024411c08003f01e00d805c02b010006803201700a404c018), (260,0x1fe0f806082f817009903c0180080034), (284,0x6c035c1700a004c822010e018), (291,0x6b830814409904b8248114084), (292,0x6c035c1840b805a82881400990490228110018), (296,0x6c035c1700a004c824410e018), (297,0xf007782b80de04f), (300,0x1fe0f906f030417c0b103f01bc0ac04f), (301,0x7f83e41bc0c105f02e00fc06f02b013c080034), (302,0x4fc0b403a00f007002400a), (310,0x2f80fc05a02000fc07402e00f007002400a), (317,0x6c02e016a0a004c822010a018), (326,0x6c035c1840b805a82881400990490244114018), (329,0x1fc0c105881f80de04f), (337,0x7b03781b00d704b021c0ac047), (339,0x7f83e41b00d706082f817009903f01e00dc05f02b013c080034), (341,0x3d41d40e607203081660a2), (346,0x8003e41e80e806482e0132078), (347,0x7b03781b00d7067825810e056), (350,0x1ec0de06c035c19e0c205a828814209904a8248114056), (373,0x7b03781b00c005a828413209503081640ac040), (374,0x2980c906282140d805c028013408800c), (375,0x7c83d41e40ea073030816a0a2), (376,0x10007f83e41ec0de06c030817c0b805a82880fc078), (377,0x7b03781b00d7064825810e056), (378,0x1fe0f906f030417c0b804c82400fc07803701840ac04f0268100068029), (379,0x46c084022009002800c004), (392,0x8802400c205a027813408403f01b80bc05202200f004802200a), (394,0x17c07e02000fa06c02e00fc07803b), (395,0xbe03f010007d036017007e03b), (401,0x7f83781ae0c105f02e013207e03c0180080034), (406,0x8083fc1f00c104c81f80dc06102d013c09a03f01c80dc05201e), (407,0x3241840a204c8248114089), (408,0x8883c00e206e03601a00a0030), (410,0x7403601ae0c9062022010e048), (421,0x104042015409a02400a0030010005), (425,0x8003f41f20e806c02e016a078), (428,0x2000fe07c83a01b00b805a81f80f8078), (429,0x2000fe06c030417c0b805a826412007e03c01c40dc0610278134080029), (432,0x7f830413206e02f813c09a04001f80e406e029), (439,0x3c01d00e006c03381920c604802200a0048), (451,0x4001f20c105f02e014007e02000fc06e034)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x39305968417206930de501e3801fc04460e97074d815340692058102c482cc40a3e01a5060c83a44014a0bd505e4827f40cae0e9d056e811b40ca9034986f280f1c00fe0223073183a6c1c760e0306e583a341d1e0e3d02c6816540b42065d0052802a40086006900cf8017c074a002307488046c039e011101a483064183e0b07059582f9c15e204db04278072c03e201f50174804b41d3a039305af80ebe151e0c4481a4c2f4417920e93074e8119c05d206528058c0a6c05220361074d801b41d2e0a5d06e680a2c1cee0e8f071e8381419e201450130832a404c6025f013280644053a029903358055c18da0ab7017882f9417d20beb005882b6c15ae09b301e4810dc08d60e9901a480ebc0aca056707318318412ce0431060c811cc141e088b023d81f5c0e8208bb040882264087a0481837b811fe0efa06d2823dc0f6c0fc60af1048a811e6121e047784248234208e7032f059581eec0f7a0af103be80eac08df07950369411ae1d360e77071e83a3c05e20be905f2837341c0a03d703eb81f6411760431060c82ca4171e0af10630830941d3a046d0220c2a74087f0783021ec233410f608ce81a4c26cc156e0e9b0636829741b9a0e770747838f41c0a034901eb82e6c0fb20431060c40d261cee0e9b052e831b41366042d01128153407920e3d055b83a3c05e20beb074a80da417d20dcd07028340c0b06059f02d58142c069209ff074880ddc1d26078303dd80eb60e0a0701036940dde0682041901bb40d26044a0e77074d8297418da09b30216815340792058302d1816840b2e058d067e833d41c7a0ab7074780bc417d60e9501b4833bc19920d0d065d8330c1a0a0cbf01d680d22086f077503bb810ce0f7607c1037581e8a075b0de502cf8164c1cee042d011280f241d360e3d074780bc417d60e9501b482f941b9a0e0501d681f5c0fb208bb0218810cc124608d100c082104108e01b30369801ac086b079503de410ce1bca007f02d081634044a054d074e811b407260a9d01d281e0c0156006b03dd410c617a20bc9074980ede08d20a9c81d6c37941d360e77071e83a3c05e20beb074a82fa417ca0dcd070280f6c15e20bcf042480eb418320915059581f8c141e096705c28318206930de5003f8329419f203c9066e826cc19ae0caf066782fac1d2a0ce505f482f9418da0d13052e8339c1c760e0306e5837341d1a0e8f071e8381419620cc506558332c19720e630049832840156020f00d38016400d2006b002f8071c196a0cd307488327c0f7607bd0011827840f0a077703c181df409be0cdb01db8329c19c20e93036980e2408d20795037c8335419d2039101ea80d24069a0bfb059581354199a0d01057880fb407560cdf0217c341c1935042d874d837341d1e0e3d07028147c0a460e91060c80cbc179e0bd103dd81ef41d26077d036981be40857038d04cd4101610ea087303e781ddc07bf08bb046940eb61d360e7705e78306411920523059581e0c1d2203df0749402c60536029101b083a6c053a006d074b8297405160e77071e82adc1d1e01570636819ac05e20beb06e68381404c20265014c820a410620821040b837940446007f01e380f5c1d32054d020180e640b1a00b10436821d4080a058301d780eb40aca056707318226c113e0421837981d32080b0923074e815341d360dcd0747838f41c0a051f029183a441832032f05e8823141d2607bf023281e8c0df203d48058c0d840522029d014d838141c7a0e8f0145839dc1b9a0e9b003683a5c14ba066b00ab831b4156e0821040b80f5c1d3202f105f482f9404be02650058815940ace0e63063080f6c15e20bcf0424806a602be08d08058c0a44053a029b01b080a2c1cee0e9b003683a5c14ba066b00ab831b4156e0829041882084102e040302c6838141c7a0e8f06e680f5c1d32054d06f280f1c044602f105f583a540902036900a2806a4016205828201c3794078e007f011183a6c1c7a0e8f017882fa417ca0dcd07028417c014a0e63003480f6c1d220131857882cac025f0bcf060c402c60522029d014d838141c7a0e8f0145839dc1b9a0e9b00ab80f5c1d32054d06f280f1c00fe0223017882fa417ca0191014c8148c034201a5060c80294179e00b1009880854073203bb057880eac07b60c61073182c8c05f60093009780fee03ae020e81ebc0bc417d20be501e780e3e16e603d68097c3794078e007f074d838f41d1e02f105f582fa417ca0e3b07018372c1b9a0e8d07028147c0a4601a5074883064065e0bcf05e882f2415e20e93074e80eac08ca0c61058c82dfc076e03d504c18009c0d8606f903df81e14118e012f0442804440e76011b01c7801060082002281eac266c1332034d04ba80e4203530e97041483794078e0223040b8208410620e9b052e839dc1c7a0e8f063680bc417d60e9505f482f941b9a0e05043980f541d32054d00d48398c07b60af105e78306411920523059581e0c0b060e9107498167c07bf006901a080de60832037881edc2e0407af03ab0630406a60a9a0c6d01ea80f1c044602f105f482f9420be058d00d48160c111a0523063083064075602ee81eac0bc417d20be501e083184075603cf857882f3c16520c1881d5c30c4075503c185c882dcc05de0c1880d4c31b405e20be905f2806a4173a0b9705cf8306418c20add05e78259c15e203ab861981f8a035308b900d48160a06c3006d00a280a6c053a0291014580d8406e20307018080bf40cc2066703318120c073603a7063d83224190e0ed306e78381c1c9a0ea30741839b41d9e0553048d82224078a022502c0825740b1a065d0413820bc1bda007f0052802a40086005f00118046c022203a98174811ac0ca503a781d1821d412360955041683a0a0747095904ad820b4073b0889073640e6e1d0e0ed107388246c105a038784448257206e30e8b076a83b7c12360c8904168028412b20889003840d8600da029b014e80a440516093b03358082418de0387041683a0c1236095b0444822bc1cda0ecf02b280a4406c1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xe63074d83a5c14ba0dcd0747838f41c0a0349014682b6c15ae0de504d980f2400fe0249003580cbc1d2203b1074c8229408d20c19060f82c1c165e0b8f059482f9c091b0af104278227c035a08528234c2f4417aa0bc9074983a7408d2034102a981954090f065901c840ec61bca007f011180f241d36054d0216816240b1a065d01d283064173600ab01d88283a074b0bd105ea82f241d260e9d02348195206930e63074d83a5c14ba0dcd0747838f410520831040b8379406920e99045280e9418320c1f058382ca417ce0af105a782dd4109e10450233c226c113e0421804b81082074b0e9906f280f1c00fe022305e882f5417920e93074e8154c08ca0655032b81964014a00a9003480e941d22) (ReplayFast.packedGroup 0 0xf260152004301d8c017c004503a982a980ea20693))))
def a18 : List (Nat × Nat) := [(32,0x104081021008804201200880280120060028010006), (88,0xff04c817c09e04d01f80e406e029), (151,0x8003e41d00e506c02e016a078), (152,0x8003e41e40ea07303601920c205c02d4144078), (212,0x7d83d01e40bc05c02d816a0a40510248068032), (420,0x2000de06b830017c0b805b02d413208003d01e00dc06002f816809e04d02000e807202e014809803c018), (432,0xc104c817c09e04d01f80e406e029), (440,0x3f81820b804c81f80f006002000fc06e034), (443,0x14806401a00ae0550280134092046), (444,0x148034015c0aa0500248118088008), (451,0x30417c0bc05c02bc140040), (455,0x4001fe0f1075837817c09e04e024811407e), (461,0x1f00c105f02e0132078030010006802e), (462,0xe006082c40c002e), (465,0x10006082f81780b804c818008002e), (466,0x5f01f20f506e830016a08003d01b009a040), (467,0x10006082f8170099030010006802e), (468,0x5f01f808003e81e809a01d), (469,0x3fc1f60eb04f027012408a), (470,0x3081440990490244114089), (471,0x8003f41e80ec070833417807c), (472,0x10202100a40440120088028012006), (475,0x7e03741b40d406602700aa04d), (480,0x2000ff07c83c81e20ef07303601840b805a82c4144078), (484,0x220102048014008403001480880400120088030014009), (487,0x8003e41e40f107503981b00c205c02d4144078), (490,0x14c07403601920c604401b00b8055028013409000c), (491,0x10007f83e41e20de06c030817c0b805a828813c09c04902280fc078), (493,0x4001fe0eb06f02f815e09e04e024811407e), (495,0x7902f01740b805b02d41480a204a0248068032), (509,0x9702b80dc03d01800bc04c00e), (513,0x4402000ff06f03601800be05c02d413c09c04801f80f004f0268100052020), (514,0x3c81700b605a82c414409d04c8248068032), (528,0x67029c13c090047822809e011), (533,0xe807203601a80cc0648318184088042015409a048), (534,0x4001b00cc06002e016a0a004c81e00e20690268100052018), (535,0x8003fc1f80fb07d03e01ee0f407803bc1dc0ec07583a81d20e807383981ca0e407183881c00df06e036c1b40d906b83501a60d0066032c1940c806383100fa), (536,0x1f20f506e83681980c005a827009a040), (537,0x3601ac0b805b028013c09904a0248030016), (538,0x6c02e014009f04c822010e018), (539,0x3601ac0b805b02d414009d04c8248030016), (542,0x1e80b805a82c8128034), (543,0x3d01aa0b805a82c8132034), (544,0x7e03d01ba0da06602e016a0b204e02640b8034), (563,0x77033817c0b005782a813c090045013c05c011), (565,0x8003fc1e20de06e83601a20cc06002f81700b604e02640fc0780268100068032), (567,0x61028813e09904b8248114084), (569,0x1fe0fb07c83c81d20e606c03241840b805a828814009c04c8248114018), (571,0x3d01ca0bc05c02d4164034), (572,0x7d83d01ca0bc05d82e016a034), (573,0x8003fc1f60f407903981bc0da06102f81700b5057828813c09c04902280fc034), (575,0x6102d414409904a8248114086), (576,0xc205a829c14409904b825412408a), (579,0xbe83300d805c028013408800c), (582,0x3c81dc0e607203601ae0c205f02e016c0b005782a01440a004c80b804c018)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x54d02c6812a41d060e870700837240b02058303578147c0a460e89073e8247c07ca0a6304ad830641836087905e382fac18920e7f07408118c06cf0417025140bd60162028b014880a740536036904178209c0916006d048d80bd4060e030104ad80e9c03e608730444822bc07860e6f0738815340d4a055f029481604119205a903c181284093e03ff073440bd605ea008b849d8022a05eb091b005880a2c0522029d014d80da4102a081f04178209c0916006d04ad807cc10f20889045780bd41cae0edf06ec838441d5a0ed106f8839c41dae03c3003f8417c0126054d02b280e64077604a902c6816040b0606af028f8148c1dba0eb901f283124065e0c4d023182f5c09460ec1020b8299c1d9203d504be825e4076502f5814880a741236095b04578222410e601f307bd802c40516029b01b482054103e082f04138122c00da025f013280644093a03c3017a80a4c04a604b702ac837bc1cde105f025480d9c0ad30ea906ea8394c1c1a0bc505e782f441d7e045d02518105c084e0ec7075b82fac18360c6505938159e07560af082acc12dc04a603c302b2838cc1cca0dfd06e2814a418320c1f046882324160e0be505f5822ec121e077d03d681ed410aa0005063081b4c158a002704e2827340dfd052986f0801fc0a9a0bd105e4839a41ce6045d03578149e094204ab8254816a406db00a501adc06940af902f5824e80a44053a091b04ad822bc111200b1014580a6c06d2082f0413801b404c60261017a837d41cea0edb01ad8291c14c60ecd03e483aea05eb049d01e180a44053a091b04ad822bc1112087300f9802c40516029b01b482054103e082f04138122c00da025f013280644096e04ab06f7839bc20be02fb025480bd406cf0c1f046482fac0f060ec7025a83afa05eb091b04ad822bc111201f30439812ac1cde0def082f808540126020f00e38076c03ae01d5032b812a4077601c1070583a9c1ca20dd306ea8383407860f7b05e882f5417920ebf076c811740ca204a3020b8109c05ea0ec7075b82ae4157a0beb03f180ecc076a0c1b061c825f4070a0b3b00d98016400be002301b68193406ce04c50324412ae0786054d02558149c18320c1f04648148c17d6078302c1839ac1cd205a9025a4149e0a9a0bd105e4839a41ce6045d0292c1abc0a3b0581028dc16a4094104b783db8291c11a608c903b8820fc117a08bb05fe80014121e0c6506318272c158904ab81e1812ac0b1a05a9082f812bc183e08c905f581e0c1bd60de9025ac105c0967045d0251412be17a20bc906f4837cc095b04650357812820957054d01e1816040b0606af02918306c18320beb05e882f241d860ecb06f981174082e105f0253c12a40945049d814880a741236095b0457807cc0162028b014d80da4105e08270245801b404c6026101d380dc41c9e0dd1070483a941bda0ecf082f8159400fe03c702a680e640822058d02c18147c0a460eb5053180cbc18360c1905f582f4417920ec5075e83b4c08ca03d501b181246081a048f81f78102a0917082d01b4831d419120edf074380c1c0602091b01c3839c206d30303043a8246c12aa0e870183802820607095304ac82224127603030183839d20163006d012f809940536029d014c80a4405160e2b070d83874123600b1071380f0c090a03690637831ec19160c870717838b41c52030102a98117c044a055f070c81604111205a904ae81284106a016506ee4121612760307071740da607860e1d070d8246c1bee0e2b070b8256412b601f30439821e4115a08890457837741c320e2900b28417c0aca054d02c6816040b0606af0291838b4179208d106108313416de015e8058c0a4405320e1d01458386c1236029b0715801b404c60d03012f832ec04c20265065f80644053a0c890242838741c560c89048d837dc1b7e0e1f070b832a419860d0506588331419560ccb0717824ec12b2095b07bd820cc106e0825040d807cc10d20873043b821e4111208af065a83774195a0e19067e838a400fe03c7082f815940126054d077180854073203bb02c68083c1ebe0ee502c08160c03aa01d700e38110c0a3e052300d283bf41e3a0f590710832741eaa0a57060d8306417ca0be905f582f3c17a20bd505e482bc410aa0ce5071281e9c19c20e23067f8342c1c5a03ab078183bb408ca06af005882abc18b203b501b0c0e2416b500b18678833a41a0e0ce7067b8334c19420cf9066e832e4194a0cc906868344c19da0f4d063083d4416420b7f066a8336c0766074b01b183b9c19a203d5077483bac1de20ef5077d83c041e0e0f0b078783c541e320f1f079183c9c1e560f2f079a83ce401620add07a2827c413220f47066b833341e7e0c91079e80fbc19bd00b1856880d84133d006d81318340c04c20ca9012f832ec04ca0cc300c8832c405160cbf014d80a74053202910036802c41c560e1b070e8389c12360c8901b481216060e03010241c256c07eb0889070c40da61c3a0e2b0713832241a26091b06fb836fc1c3e0e17067883414198a0cab0665834341c5e093b055b8332412b2095b07bd833bc1066083704128206c03e608890457832d4194a0ddd0656832e41c320cfd0714801fc078e105f02b28024c0a9a0cdd01cc8163419f20ca102c18147c0a4601a506698388419ee0c9d052b8339c05e20c1905f282fa417d60bcf05e882f5417920af106728389419c20e23067f8342c1c5a03ab01b4811941a0e0c610667833a416420b7f066a8336c09060add04f88335c0722034d066683244192e0cdf01fa8329a09070ad100b580d86069a034984d580e4202d7099704cf81bbc130500b180368051404ca029b00c880a7405320291014580d841c0a0e3d0747839dc1b9a0dcb070183a6c1d2e0a5d005883a7c060e0301017e819840cce066302428122c09060e9501a4831e4190a0e9d074c8154c078a022502c0816340cba03a900888046c02d603c901468092402ce0de50035811a600fe00a481e4c38ec1c060dcb0746820a410620de5003f80f240149) (ReplayFast.packedGroup 2 0x4b7060c8307c165a0beb073e815ce08360e80825bc3a141d160e87071b838041b920e7b025b82fac15720c1b063180e3c15ea0b2502acc2d9415e104b787428378c1d0e0e37073d83a04082e07c9073f839f4179a0bc3059682ea418360b0d024fc2dcc15e103ff825483a0c0786056501ff822bc12b6091f0744812760d5e0463822f8128207ff))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5a90052802a4034a009702c4815f416f2089a81ffc3a2c1bc60223074180f0c1d0e0e0106e48417c095203ff0742822bc12b60883048f8244c1d1207e3022f8128c14d2) (ReplayFast.packedGroup 0 0x16160de60b2f05928214a094702230357812840952))))
def a19 : List (Nat × Nat) := [(54,0x17c09e04d01f80e406e029), (69,0xc105f81f807e037), (88,0x26009e04d01f80e406e029), (181,0x3a01cc0d806b034019c0c90620308090046), (378,0x10006082d409e04d01f80e406e029), (385,0x8003041780b8050010007e037), (420,0x14c06e83140d805c028013408800c), (429,0x2e00f004001c40d805001c80c0052009), (432,0xfa07703b01d60aa035013c09a04b), (435,0x16007001840bc05c02b81540a0020), (436,0x10006082e014007802000fc06e034), (438,0x2e011007802401000710360140072030014808002200c), (484,0x4402040e106002841320500268100060029), (506,0xc1058826005c018), (511,0x2000e006082f81700b404f027013209003f01e00ec05e027813408003401780a4040016), (561,0x16007002000fa06102f014009a020), (564,0x8802400a004d0180080022008), (577,0x10006082f81780b804c010005c018), (578,0x1820bf04c00fc06e018), (581,0xe106082e013207802000fc06e034), (583,0x15606b01d80bc05902b815408c016), (584,0xab03580ec05e02b815408c016), (590,0x16007001f40e206102f014009a020), (591,0x7f83c81e20ef07303901840a2), (593,0xff07002f81600af05502400fa07103601840bc05c028013c07202e014808002200c), (595,0x8883800c205e02e01600a0020), (597,0x16107802401000710360140072030014808002200c), (598,0x2c00e003e81c40c205e02a814009a020), (599,0x16007c83d41c00b504801c40c205e0280134040010), (601,0x16007001840bc05802a814009a020), (602,0x16007001840bc05702a814009a020), (603,0x10007a83b01b60d805f02e01680b004f027012007e03c01d80e006102f016409e03401780a4040016), (653,0xb8838010006102f01700a0020), (654,0x78038010007103701b00c205e02e0140060020), (658,0x7803800fa07103701b00c205e02e0140060020), (659,0x78038012008003881b00c205e02e0140072030014808002200c), (660,0xf907a83c01c00b505702400e206102f014009a03901800b8052020), (684,0x3ec1ea0ea07303901840a2), (691,0x3fc1f60f207303901840a204f027012408a), (692,0x2c010007f83e41ea0f007703801b00be05c02d413c09c03f01e00e006102f014009a020), (697,0x1ac0b40308164092034), (706,0x7c83c41d20b6053828811e026)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcc506558332c0a9a0565067c80bf4195e0301067a80c1420be00ab00d38016400d2006b00cf8017c196a0023074881eec0f7a024900b48137c0c9a078503bb81e0c0efa0ce5074a8059c1d2606d3007e80484024606f903ca80d9419fa058302ca816840b4a05ab032e807c407aa01cd00fe8071c16560b27065c822e4084e0d01060f82f9408e60af101af811b407fa0e9c8236c2d44189e0a83054781f8c0e760919045f8221207fb0d0706868342c07fa0649026a817640ca1035f81af8142a07fb0cd1067483384194e0c9f06698339c07da05c9066f80ff4069a0ccd04ce827c413c20cd7066d83252084f0b2703bb831b414ba0bc505fd8230408e602f1048c80fce154a07e28182c15940a9a03c7010c83a6c18da0a5d0747838f40382021501cc80eec0b1a065702c180c14060e0341074e82f2416ae039185498311206830e9b0232811b41d260ad505e882e6c1831030782b281534012603c7010c83a6c18da0a5d0747838f40682020f00e68075403ae01c7019683064060e0bd505e4819441d39034182b281534012603c7003f83a6c18da0a5d06c38362c072203b306c180d9406820357074983a5417a2038985f58307a06cb0a5d06e683a3c1c7a0e050748827f4065e0361859682662065b0b2d059783a4400d201b28183c306418360bc505e782fa415e20b4f05b9830d416b60bad01c4826dc0769030582b28024c078e0c6d0434821e4114a0b9f05ce82e5c041e0ad7060c8306c038e0aaf062982f14179e0be901da80d8415e10301874d829741b9a0e8f071e838140a3e0523021683a4413e2032f056a826ac132d02fd82b2815341bca009301e3801fc04320e9b074f831b414ba0dcd0747838f41c0a083104108205c20be039901dd81634039e02f101eb82f9417d20beb02c183a540a3e0523074883064065e0bcf05e882f2415e20e93074e80eac18c201d1017ac119407a901d181b18271c076501cf852e837341d1e0e3d070282aac15960aaf074a80ecc06c60357074880cbc1332052305968160a023700b10036833b404c60d030130832a404be0cbb01328330c05360d0500c8832c4053a0cc5014c832ac05220ccb0145832fc09160cf3017a8073c1cf20e7b06e4838041c6e0e8707418371c1bfe0e350637831ec19160c8701e18343c1d160d0b07448344419fa0e85066e80c1c060a0301017e8154c08be022502af83324196e0e610674833e40b02088902c6816540b4605a902d5819740d2204a10252819dc105e0a69031b818ec0c6a063306578257419ce0d0700fa821b41102064f01968046c194601cb036981c14193e07bb03de81d840ed606e303bf81e040e86074504008333419c20e7f06538336c076603b5065081e8c0bba0417021380fcc07120d0106718334c1cfa0cdf066a827d412fa0cd706688266c19320b39065a4072e0e020155839f81daa0237007f00aa80444023601d102708072c03e201a100bc805dc09aa0023026c80d940a15032d81e1838d41bfe0dc7073c8378c00fe015500888046c03a201cb00f88067c02ee00ab00468008a039f02f5014580a44053a029b00588122c00da0263014c8246c065a0307018280c0405fa01cf0258c22b4104e095c80e7c246c0b3606ab01e18167409620dd70707839541d560dd90708837c41ce20223003f8222412ba082f040f820540bda0ed7063f83b740aa6045f00e7417b61be2007f011183aac1caa0e0f06eb81aac0786054d02af811840b020589063f806941dba00a502f5c117c0b3f04a902504118600fe022302c6816a40d2200a50054812840cee0043002f811840ad7044d02bd412c60d5603c3048d831ec190e059f0706837bc1baa0dd3072883a9c1c160e6f076c8088c00fe088902a98117c12ba082f040f82054039f04a10254812c40cb6068f0052802a40086019f002f8025c0046011b00e7816640cee03a902b580444113605e9808c8179e109a07e282ccc18dc0c6a059882cfc0f0c0a9a022502af816040b1a05a90348819dc0bc2082f02508167c08be0df282f0c246c12ba08730444839cc08be04a505348174c1cd205df85e8817560f0608c882e9c37141bfa0e6507198105c084e0e6b07338171e065e024882cfc01fc094200a500548117c08c2044d00218017c00ea0e13072c83abc0af5059d8355831bc0cd20c730634837c41ce20ed7076e8088c1112054d02c08117c12ba05a90417812820b370e6d01cd8373c1c0e0e4d07518222418de0c7b06458321c12ba0ed307678209c105e055301e2808940abe0ded02c0801fc0b1a05950348802940152067700218067c00be0637031a8008c023601cf02ccc044405d201f102c7c07340395032d817a80a2c0522029d014d802c40916006d00a780ffc0786032d01b5824ec12720e7481b5c149c1dbe0df10738831cc18ee0c690111801fc11120ed701b583b720a4f0c6f063d8322c190e0df5073a83b841db60223003f8222406d70553022f82574105e05268196c0a2c0522029d014d802c405ea03ff01e18053c0916006d010c80bfc0b1e0edf06f8831cc18ee0c69003f8024c1dae0edd02a68159408be05810196816340b4205a302d480e14015604a501dc80ed4072603970034801ac06d60daf06d583ae40b2309db04ce4163e05fe021901e1831bc18f60c8b06438376c1c2a0e5d0758837d41dc20edb003f8024c0aa6045f02b2816040b1a05a102d1816a4062200ab025280e1400d2006b053480ee4076a039301cb83aec06d6058784ed836ac133903ff824580dc418de0ed0817ac0a2c0522029d014d802c40916006d01318098404ca019101b48209c105e081f040a80bd41cf20e8306e3837fc1c6a0de301e18088c00fe03ff018380c0405fa0e6104448256c03ea086d048f83a240d320553022f81284095204b1032d802940152065300218067c00be063500f881616004601cf00e540ffe1bc6007f074180f0c1d0e0e370745824ec07fe0e6104448256c10da0883048f83a240aa6045f025183a1416ee089b05d481614113d) (ReplayFast.packedGroup 3 0x2cdc2ddc0abe0bd105e483a4c1d3a046502854157e1d220e9b0636829741cee0c1f046482fac0f060e950749811b406ed050b85e282f5417920bfb05788194409c30c350632412861d320e9b0636829741d1e0e3d060c8306c178a0bcf05f482fac15e20e9505a782dcc08da0bab04f380eca07df0de5010c83a6c1d3e0c6d052e837341cee0e8f071e8381410620821040b8417c07ae01c1020882aac1d2a046d02068102c07de0e9305e881e0c183208c90598806040659046d81b180d5c06c9030586f28024c194203c7066e801fc194a0cf1010c83a6c1d3e0c6d06898297419920e3b07018372c1b9a0e8d0747838f41c0a0ced0681834141962))
def a20 : List (Nat × Nat) := [(141,0x30409e04d01f80e406e029), (170,0x5802bc140091046022010e010), (229,0x5802bc140099048823010e010), (231,0x5c029c0ff07c83841be0c005082640e206e03601780a004f02000c005200e), (232,0x14e077831c0dc05e02b814009e00e), (378,0x14c07403601920c604401f40d8055028013409000c), (382,0xe106002f81700b5050826412007e03c01c40bc04f026810005e029), (384,0x4001c20c005c02d414009903c01c40d20600268100052018), (386,0x1b60da06c832c0e106002f81780b805a826412007e03c01d80e206002f013c09a04001f80e807202f014809803c018), (387,0x17c0a7053025c12807f83c41c20c005c02d416009903c01c40d005e02e013c09a04001780a404c011), (406,0x9403e41e20e906001a00800300148098048011), (416,0x4001e20e106c03001700b505001f40f0071030017409a040), (431,0x16607301d80dc068033815c09e026), (432,0x7c83c41b00d00648318110048), (434,0x7c83c41c20c60600264090040), (437,0x2020e006082f81780b804c82400fc07803081780a004d02000e405c029), (452,0x8003fc1f20f406c035c170078), (456,0x8003f41e80ec07082f00f805d), (503,0xf1070830017c0bc05c028413209003f01e00ec05e027813408003401780a404c016), (505,0x7f83841be0ba04f027012408a), (510,0x2000fc07d83e81f00f707a03c01de0eb07403801be0dc06d83681b20d706a034c1a00cc065832018e0be05e82c415407e03e81c20d806a032418c08803f01f40d806a03301700b405702a813409004201e00e8044014), (511,0x4041820b804c81f80f006002000fc06e034), (531,0x3fc1f20f507483841920c205f02f01700b5055028814009e04c825412408a03f01e0074018), (560,0x17107f038012008003f81d80dc06102f014009a04201d00a404402000f004802200a), (566,0xf9078838418009902b813c08e040), (592,0xa703fc1d00e106002e016a09903c01c00dc05e028013c08000e), (600,0x30417c0bc05c0264122040), (624,0x8003fc1ec0ee07582f80fc07b), (645,0x2f810007f83e41ea0ee07483981c80c205f02d414407e03e81b00b803c), (659,0x2020f9070030417c0bc05c026412007e03081780a004d02000e405c029), (687,0x2900ff07a03c41c20c806002f01700a404c81e00d00500278134080034), (693,0x1ec0ba04201d008803c01c009002800c004), (706,0x2a80d404201d00b8056022009002800c004), (707,0x1b00cf066832418c0880278134090045), (711,0x4a80d403a01700ac04400a), (712,0x6c033c19a0c90630310110048), (716,0x9604a823407f03e81ec0d803a01800b804802200f004801800a), (717,0x5f029010007f83e41e20e907303901c20c8061030017c0bc05c02d415e0a405102640fc07803601a00a004f0268100078034), (719,0x88838010006102f01700a0020), (739,0x6c035c1920c205c02d41440a004c8248114018), (745,0x3601700b5057028013206102c815405c018), (746,0x7a03541780b805a8290132034), (751,0x7c83541780b805a8290132034), (752,0x5801f80f9070030417c0b805a828013208003081780a004d02000d005c018), (755,0x36815e0ab04f027012408a), (756,0x2bc15609e04e024811405b), (757,0x11107002000fa06102f014009a020)]
def s21 := carry4 6 s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits4 (runProg 6 (evenMask 34) (s20,get4 s20 0) p20).1 a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step20 {f : Nat → Bool} (h : Good4 f s20) : Good4 f s21 := splice4 h ok20

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p21 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x22501e2815341cc60e3d074783a6c1d3e0a5d018383a5400b2030d00a0802a4016601c101cc810440b1a0057017d8148c0afa039f024840fce17a20783060f810f417ca08bb000282454109a08c904398211c205e089b01ddc1bcc0da5039f82918205c1042007f011280f140a9a0e3d074783a6c1d3e0a5d018383a5418da0e3b07018372c1b9a0e8d070280e7c06ae0363074880cbc16560b390593806cc004606bd035d8073c1596099d01a683a4c12d2039584b680e52069b046501a680e5a068b0b27059582f1417f60af10182c0eac18c901cf817880f6c011b0be505784016600fe022501e2838f41d1e0e9b074f82974060e0e950636838ec1c060dcb074680c3c09ce03c900598070406fe039902088073c05f6005700118017c03660b39074880d5c068a0374802bc009c00b2008d002b406ce02ee005f00d940bee102e0821071e83a3c1d360e9f052e80c1c1d2a0c6d06e68381418320c1b05e282f3c17a20be9057883a4c075603db042782a9415960aaf03f182454123208c102e4807e61d2a0dcd0747838f41c0a0e910197826640ada07be80e7c155c0aba03c502a683a541d360e3b06e683a341d1e0e3d07028147c0a2a05230748813541832032f05e882f241d260e9d023280bea034308170410820c41bca007f011280f140a9a0e63071e83a3c1d360e9f052e80c1c18da0dcd070280c14039e014101868045c058202c903f182a94080601f902c6807c40342058280e7c205c1042083106f2808941d360e9f0636829741b9a0e8f071e83814015203bb02c68160c039e0523017880f6c183203ed85f282fa405dd0305811280f140a9a0e95074d83a7c18da0a5d071d837341d1a0e8f071e83814061e04e7036080f240732041102c68160c0b02051f028a8148c0a1e06bb0748830641836032f05e282f3c17a20be9057883a4c09b60465026a80bee07aa03ed01b18102a034f011b014880a7405360e3d074780a2c1cee0e9b074f8055c01620a5d018383a5418da0dcd0702801b404c60261012f8099403220299017f80bec034e0e99023680c14105203ad04588281c086e07bb03de81e0c0efa0e93036981bc40df2079503b680ef406ca03d7000680f1c01260419055782e9416f204148182c3a6c1c7a0e8f073b83a7c14ba0307074a811b404320dcd07028379400fe03c7004980c1407e6059d0055810440b36040d05968106c1d2103f386368297410420817056680f5a060b0e9b074f831b414ba0dcd073b83a3c1c7a0e05065d8330c060a092101f98205c156a0ad7056d827dc08d503f3848a8248418da03f301eb4069e0432011b014880a7405360e3d074780a2c1cee0e9b074f8055c01620a5d018383a5418da0dcd0702801b404c60261013280a640a9a03c502b28069c1bca082901d681eec0f7a078303be83a4c0da606f101de827e4140e09ff021680ecc1d220583020b80d5c077f05a7020640ef60ec6087703b440ece1d360a5d0414838141c7a0e8f06e680eb40f760783074980f140a9a0e95063680c040b0605a702d2817240bb101a782b280f1405f602ff010c8046c0522029d014d838f41d1e028b073b83a6c1d3e0157005882974060e0e950636801b404be0cbb01328330c04c6026100c880a64012604df02368069c10520d3b0695834e41a46059d018080ecc077a03bf017ec06cc041f01d501074069e1d360e3d0747839dc1d3e0a5d018383a5408da0093003f81594078a0219017e8069c0b3a0db502f7c02ac0b2f03bb01d94137e0126056501e2815340432011b014880a7405360e3d074780a2c1cee0e9b074f8055c01620a5d018383a5418da006d01318098404ca0191014c8137c105205ef069b80ff41a6a0d2906908164c0b2e05a302168083c076601d5069980d5c03660e910386827fc0f76099904ce81e0c0efa0b2b0698825c20bdf082901e2815341d2a0e9b0636829740602058302d18169c0b4a05d901ab80ecc0bdb09e902eec2abc15ad05d98414831b414ba0e8f070283a4413fe070b059582b5c15aa07bb03de82ad40f06077d03d183a4c0df2099d04d580e320b4b0e95074d831b414ba0c19060d82f4417d20e9302d28172606ae05ab820c810320b4b0829074a83a3c1d2209ff038582b5c133207bd0557815b60df2055f81b18260a09bf0093003f81594078a054d017d80bfc0432029b01488046c1d360e9f0636802c414ba0157071d8380c1b960e8d0145839dc00da025f065d8099419860263013080644053a029900d380ff40b1a05a102d18417c0622049701c280ed409430db101c940ff61d36058302c08148c0d5e03ef860c80d0617920e9c80d3c39dc19520cbf00d380c12060f0c6d010ac2fac03fb0aab01784069e12460e9d043a83794012603c7003f808641d360e9f06368297419920ced017e80c04034e034102ce802ac0382021501cc80eec0cae030680d3c3a6c1d3e0c6d0180833d4195e0565067c8248c1d3a05530490807d41bca0093065080f1c19ba007f0652833c404320d13052e838ec1c060dcb06e683a341d1e0e3d07028340c1a0a0cb10662832ac19960cfd02c1816340b2a05a502d58197420be00ab00d38016400d2006b00cf8017c196a0023074881eec0f7a024900f8805a409be064d03c281e0c0efa08c5067283a5403fa01c700b383a4c0da60d01060c8307c197200fd009181be4164e0be501af811cc07f9030586f28024c078e007f010c83a6c1d3e0c6d073b83a3c1c7a0ca9065f80c141d3203ef02ce802ac0382037f02088195c0942056d02cd82cc4165a0b25059480cb4030201e502af82f4417920e93074e8119403d2050a82cdc3a6c18da0a5d060c8306c17a20beb074983a5408da04908250c0eec03820e99004980f1c04320e9f074d839dc0b3604a100f482cc40659059d852e837341d1e0e3d0702801a400d6036503dd81ef40df2047e82cdc3a64012603c7010c83a6c1d3e0c6d073b83a3c1c7a01c1010a80dfc07760657025082cc4165a0b25059480cb4030201d500f28166c041d) (ReplayFast.packedGroup 3 0x68f0e0501bb80dd41d26034705e881e0c07e60a21060f810f40fae0b6d045d410460f7607bd03be81b4c0dee040b837880e7e112e0869044c40e660b16058d02c98165400ae00a9018980c3401f602c10164807c4033e017700528008c02d201668189c0c3c062600230012805dc00be01b30369802ac014a088704288025c02ce08a100908073403e100a9809b80504015101a1874883a6c183203d505e4811941d390059873183a6c1d3e0c6d052e837341cee0e8f071e838141042081700d082e1c07e60e93002c8045c0fc60aa5017880f6c17ca0be90578822ec179e0849021e823440efa086d043a81b4c0383089b0059c1bcc113d005984188379400fe))
def a21 : List (Nat × Nat) := [(43,0x83015c09e0290130058022007), (44,0x3c01c20c005f02e016c0a104c82400fc07803b01c40c005e027813408003f01c80d006402e0148098030016), (70,0x7f83e41ee0ea07303901840a2), (84,0x8802400a003f018007c02200c), (89,0x7702f81600af055023c10e02e), (208,0x14c08003a01b00c606002e016a08803c01b00aa050026812008000c), (211,0xe103f013c09a03f01c80dc05e029), (217,0x9402a00d00300148098022005), (224,0x3b817c0b005782a810e02e), (231,0x4001fe0f907303901bc0d806102f81700b5057828813c09c04902280fc078), (252,0x1d00e606c03581a00ce06002e01320940278120080018), (254,0x2000ff07c83d81c20d806b830817c0b805a82880fc078), (263,0x9702b80dc030017809804a00e), (266,0x10007f83e41c20d806b830817c0b805a82880fc078), (381,0x5581d00e106002f81700b5057828413207e03c01d80bc04f02000e8030016), (382,0x9704a015c0a803701a006002f014809801c008), (386,0x4001fe0f607703ac17c09e04e024811407e), (387,0x7f83e41c20d806b830817c0b805a82880fc078), (393,0x4fc258128088030817c0af051028012409004501b00d0060028013c08404001800b805202601100780300120088030014006), (416,0x1f20f506002d40f8040), (418,0x8003fc1f20f507703a41920c205f02d414409e04e024811407e), (419,0x29010007f83e41dc0d806403081800be05c02d816a0af051027013208a03c01a00ae050026812408c04001a00c805c008), (422,0x14c06281f40d8055028013409400c), (458,0x2980d5066032418a06c028013409400c), (460,0x5c41840be057828814009204802280fc06c03401800ae050027810808003f01c80c005c0290130088030016009004401800a), (463,0x1dc0be057829811c02e), (473,0x3fc1e00e106b03001700b605a826412207803b01c40dc06002f013c09a04001800a4030016), (477,0x30814e0a2049023c114084), (478,0x1a00a00488238110010), (479,0xb883580ec05e02c015c08c016), (502,0x7f83e41ee0f5075030816a0a2), (503,0x2000f907403601800b805a81f00f0040), (505,0x2000ff07c83b81b00d506102f81700b605a82bc14409e04e026412408a03c00d006402e), (510,0xb804001e00d806002e016a07803881b80d80610280100060029), (517,0x3b817c0af053025c10e02e), (520,0x3b81b00c205f02e016a0af0510280132092045022005c018), (592,0x5301c20cf03601840b8050027813409400c), (687,0x73035819c0c706102180ae04f), (715,0x8883380dc05e028013c08c00e), (717,0x5581fe0f107403841800b805a82640f007602f013c080016), (718,0xf907883841800b805a82801320400148060022009), (722,0x2ac0ff07403841ac0c005c02d413209103c01d80c005e0278100030016), (725,0x15606b01d80bc05702a812408c016), (750,0x8003fc1c20d8068033c140060), (758,0x8003fc1c20d80678280122060), (759,0x6702400dc05e028013c08c0300088038018008)]
def s22 := carry4 6 s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits4 (runProg 6 (evenMask 34) (s21,get4 s21 0) p21).1 a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step21 {f : Nat → Bool} (h : Good4 f s21) : Good4 f s22 := splice4 h ok21

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p22 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xe9d049180f94189a009305ae82bc201270e9d049182d441899006b874b82f4417920e93025683a7200bf029101308098c00da00b1008d80a6c1d360059074b80f0c0432054d02b28067c1d3e028b073b80a7405320de5003f8024c00be0c710633816041d3a058d02d48117c20be019500558129402ca0e9500358105c0f7601a783c183a4a033f0a470531829a41d2a0e91028f80d5c032303bf02c14017e0236029106f28024c00fe056502a680bfc043203c3071d8380c1b960e8d0145839dc00da029b014e80a6407fa058d02d08168c032a00ab018883a5400d2006b022d80e141d2203b901da80e4c072e036302c3401660522011b074f8055c05360e9b06e680a2c1cee0e8f071e838140162006d01318098404be026500c880a7405320a5d06368069c1cc60059074c8229416ee0375059882cbc164a005f041480eb40821005f873183a7c16ee0e9b071e83a3c1cee0a5d018383a5408da0c6d06e6838141bca0223003f80f1c00be043702ce81044065e034701bf8025e0156009700cf40dd618320c1b05d480c3e178a0bcf05f480c36169e0af0802cc398c1c7a0e8f073b83a6c1d3e0a5d018383a5418da0dcd070281534078a0225002c820a4075a088b03dd81ef40822078303be82e1c16ee0e93036980ecc082e06f7039f80ff4114205a70437810340eda035704ff83a4200b3022501e28398c1c7a0e8f073b83a6c1d3e0a5d018383a5418da0dcd07028379400fe0059023682ddc00be043702ce81044065e0e91028f80d1c06fe041300558166c012e0b2f05928067e073e016983768214a00bf0b770452831b414ba0821040b80f5c154a0aaf03f1840bc109a0421044d401661bca022501e2815341cc60e3d0747839dc1d360e9f052e80c1c1d2a0c6d06e68381400b20169021b8017c07fa0b870208801ac065e0e91028f80d5c083603470052c104c0819005f86f2801fc044a03c502a6838f41d1e0e9b074f82974060e0e950636838ec1c060dcb06e683a341c0a058b02c68164c0b2a05a102d38015c01520375002f8008c061e030d016080b2403e2019f0052802ac092e0499020680d5c06c603a1074880e4c072e032f04f8836b41339005f803f80894078a054d002f806cc014a00ab06b18125c0932039301d08103206eb05a702c68379400fe022501e283a541d360a5d06e683a3c1c7a0e05028f8148c034a042d07488029413e2032f024c82664062703630206405a6044a03c502a683a6c1d3e0c6d052e837341d1e0e3d0702820c410420817056680bc407b6040305f282fa40b1a0af101fe82f3c170e0c1906308148c07ca057d00b3c1abc1d39005986f2801fc044a03c502a68398c1c7a0e8f073b83a6c1d3e0a5d018383a5418da0e3b07018372c1b9a0e8d070280164086e030101cc8160c170e0411003580cbc1d22035701a380df406fe038101c18015c015200a5018980c3401f602c101648059c03e2016900bb8008a068f0e91073183a6c1b9a0e770747838f4068d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xe9d022e8105c0d5e04a502c4812a4034b01a500554067e1bca0e9b063583a5c0786105f0254801ac18320c1f059682fac1d2207c9074a4017e0aca054d010c8046c05220059074b80f0c1d3e029b074d8373405160e770747838f41c0a00b100368098c04c20265014e80a64033e005f01d68097c18e20c6702c083a740b52045f024e812941056024903dd83a540f06041707494097e1c0a0e3d074783734075a0e9b074b80f0c0a9a019f01fe8169c0b5201650124810dc0f7607bd074a81e0c0efa0e93036981174082e079502068129406ae06af074883a7412460bc901f28313418320c1f004982d74164e008c80b2c3a5c1d360dcd0747838f41c0a082b04098207400d60c1f05f282fa4093a) (ReplayFast.packedGroup 2 0x157045b01c280ed41b6603928034c3a6c18d6054d074b80f0c00d20e9505f58306c183e052305e48059c0b11006986f2801fc1d2e03c3013083a440a3e006901ab8106c0156026381bf80dca04c30de5003f815341d2e0e9b06e683a3c1c7a0e05019782cb40f760c1903c182f241d26))))
def a22 : List (Nat × Nat) := [(44,0x7081f809e04d01f80e406e029), (47,0x1e007e038813c09a03f01c80dc05e029), (52,0x5c01fe0f107003601800b805a828013209003c01c40dc05e027813408003901800a403000e), (53,0xb003e41ea0e006002d40e205e0280134080020), (73,0x8003e81e80eb06002d40f8040), (75,0x2200ee07302f816c0af0540288120089028013c06002e0130044018008), (82,0xa483580ec05e02c015c08c016), (85,0x29c14c07881c40dc06c03081780b6050027813401c00c), (178,0x16008003fc1c00d806002e016a0a104c82440f007102f014009a040), (179,0x1f80c004081c40c2040), (180,0x39816c0a80538288112026), (200,0x1e00d603b01c40dc06c03401780b00570280118060016), (207,0x3fc1e20e006c03001700b504801e00ec07102f013c09a04001780a4040016), (210,0x2200900348140072030014804401c00c), (211,0x1800b504c82540a8040), (303,0x2000ff07803801800b805b02d413209103c01d80e206e02f013c09a04001800a4030016), (305,0x8883200d0058028012408c008), (390,0x3c81e20ed07303901840a2), (391,0xff07c83dc1ea0f1076830816a0a2), (393,0x15606b031c0ec05e02c015c09e016), (419,0x5202000ff07703601900c005f02e016c09c04c81e00d0057028013408c04001a00c805c008), (442,0x2000ff07c83c41dc0e806c03081700b505802880f0070)]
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
theorem newRoutePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<2100 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<2100 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<2100 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<2100 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<2100 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<2100 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<2100 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<2100 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<2100 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<2100 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<2100 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<2100 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<2100 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<2100 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<2100 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<2100 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<2100 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<2100 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<2100 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<2100 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<2100 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<2100 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<2100 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<2100 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<2100 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<2100 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<2100 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<2100 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<2100 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<2100 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<2100 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<2100 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<2100 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<2100 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<2100 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<2100 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<2100 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<2100 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<2100 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<2100 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<2100 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<2100 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<2100 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<2100 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<2100 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<2100 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<2100 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<2100 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<2100 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<2100 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<2100 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<2100 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<2100 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<2100 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<2100 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<2100 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<2100 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<2100 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<2100 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<2100 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<2100 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<2100 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<2100 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<2100 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<2100 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<2100 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<2100 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<2100 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<2100 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<2100 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<2100 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<2100 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<2100 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<2100 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<2100 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<2100 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg76 : ∀ i : Fin 64, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<2100 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg77 : ∀ i : Fin 64, outRef (4928+i.val)%2≠0 → outRef (4928+i.val)/2<2100 ∧ newAt (outRef (4928+i.val)/2)=(4928+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg78 : ∀ i : Fin 64, outRef (4992+i.val)%2≠0 → outRef (4992+i.val)/2<2100 ∧ newAt (outRef (4992+i.val)/2)=(4992+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg79 : ∀ i : Fin 64, outRef (5056+i.val)%2≠0 → outRef (5056+i.val)/2<2100 ∧ newAt (outRef (5056+i.val)/2)=(5056+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg80 : ∀ i : Fin 64, outRef (5120+i.val)%2≠0 → outRef (5120+i.val)/2<2100 ∧ newAt (outRef (5120+i.val)/2)=(5120+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg81 : ∀ i : Fin 64, outRef (5184+i.val)%2≠0 → outRef (5184+i.val)/2<2100 ∧ newAt (outRef (5184+i.val)/2)=(5184+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg82 : ∀ i : Fin 64, outRef (5248+i.val)%2≠0 → outRef (5248+i.val)/2<2100 ∧ newAt (outRef (5248+i.val)/2)=(5248+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg83 : ∀ i : Fin 64, outRef (5312+i.val)%2≠0 → outRef (5312+i.val)/2<2100 ∧ newAt (outRef (5312+i.val)/2)=(5312+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg84 : ∀ i : Fin 64, outRef (5376+i.val)%2≠0 → outRef (5376+i.val)/2<2100 ∧ newAt (outRef (5376+i.val)/2)=(5376+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg85 : ∀ i : Fin 64, outRef (5440+i.val)%2≠0 → outRef (5440+i.val)/2<2100 ∧ newAt (outRef (5440+i.val)/2)=(5440+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg86 : ∀ i : Fin 64, outRef (5504+i.val)%2≠0 → outRef (5504+i.val)/2<2100 ∧ newAt (outRef (5504+i.val)/2)=(5504+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg87 : ∀ i : Fin 64, outRef (5568+i.val)%2≠0 → outRef (5568+i.val)/2<2100 ∧ newAt (outRef (5568+i.val)/2)=(5568+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg88 : ∀ i : Fin 64, outRef (5632+i.val)%2≠0 → outRef (5632+i.val)/2<2100 ∧ newAt (outRef (5632+i.val)/2)=(5632+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg89 : ∀ i : Fin 64, outRef (5696+i.val)%2≠0 → outRef (5696+i.val)/2<2100 ∧ newAt (outRef (5696+i.val)/2)=(5696+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg90 : ∀ i : Fin 64, outRef (5760+i.val)%2≠0 → outRef (5760+i.val)/2<2100 ∧ newAt (outRef (5760+i.val)/2)=(5760+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg91 : ∀ i : Fin 64, outRef (5824+i.val)%2≠0 → outRef (5824+i.val)/2<2100 ∧ newAt (outRef (5824+i.val)/2)=(5824+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg92 : ∀ i : Fin 64, outRef (5888+i.val)%2≠0 → outRef (5888+i.val)/2<2100 ∧ newAt (outRef (5888+i.val)/2)=(5888+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg93 : ∀ i : Fin 64, outRef (5952+i.val)%2≠0 → outRef (5952+i.val)/2<2100 ∧ newAt (outRef (5952+i.val)/2)=(5952+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg94 : ∀ i : Fin 64, outRef (6016+i.val)%2≠0 → outRef (6016+i.val)/2<2100 ∧ newAt (outRef (6016+i.val)/2)=(6016+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg95 : ∀ i : Fin 64, outRef (6080+i.val)%2≠0 → outRef (6080+i.val)/2<2100 ∧ newAt (outRef (6080+i.val)/2)=(6080+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg96 : ∀ i : Fin 64, outRef (6144+i.val)%2≠0 → outRef (6144+i.val)/2<2100 ∧ newAt (outRef (6144+i.val)/2)=(6144+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg97 : ∀ i : Fin 64, outRef (6208+i.val)%2≠0 → outRef (6208+i.val)/2<2100 ∧ newAt (outRef (6208+i.val)/2)=(6208+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg98 : ∀ i : Fin 64, outRef (6272+i.val)%2≠0 → outRef (6272+i.val)/2<2100 ∧ newAt (outRef (6272+i.val)/2)=(6272+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg99 : ∀ i : Fin 64, outRef (6336+i.val)%2≠0 → outRef (6336+i.val)/2<2100 ∧ newAt (outRef (6336+i.val)/2)=(6336+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg100 : ∀ i : Fin 64, outRef (6400+i.val)%2≠0 → outRef (6400+i.val)/2<2100 ∧ newAt (outRef (6400+i.val)/2)=(6400+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg101 : ∀ i : Fin 64, outRef (6464+i.val)%2≠0 → outRef (6464+i.val)/2<2100 ∧ newAt (outRef (6464+i.val)/2)=(6464+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg102 : ∀ i : Fin 64, outRef (6528+i.val)%2≠0 → outRef (6528+i.val)/2<2100 ∧ newAt (outRef (6528+i.val)/2)=(6528+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg103 : ∀ i : Fin 64, outRef (6592+i.val)%2≠0 → outRef (6592+i.val)/2<2100 ∧ newAt (outRef (6592+i.val)/2)=(6592+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg104 : ∀ i : Fin 64, outRef (6656+i.val)%2≠0 → outRef (6656+i.val)/2<2100 ∧ newAt (outRef (6656+i.val)/2)=(6656+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg105 : ∀ i : Fin 64, outRef (6720+i.val)%2≠0 → outRef (6720+i.val)/2<2100 ∧ newAt (outRef (6720+i.val)/2)=(6720+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg106 : ∀ i : Fin 64, outRef (6784+i.val)%2≠0 → outRef (6784+i.val)/2<2100 ∧ newAt (outRef (6784+i.val)/2)=(6784+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg107 : ∀ i : Fin 64, outRef (6848+i.val)%2≠0 → outRef (6848+i.val)/2<2100 ∧ newAt (outRef (6848+i.val)/2)=(6848+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg108 : ∀ i : Fin 64, outRef (6912+i.val)%2≠0 → outRef (6912+i.val)/2<2100 ∧ newAt (outRef (6912+i.val)/2)=(6912+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg109 : ∀ i : Fin 64, outRef (6976+i.val)%2≠0 → outRef (6976+i.val)/2<2100 ∧ newAt (outRef (6976+i.val)/2)=(6976+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg110 : ∀ i : Fin 64, outRef (7040+i.val)%2≠0 → outRef (7040+i.val)/2<2100 ∧ newAt (outRef (7040+i.val)/2)=(7040+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg111 : ∀ i : Fin 64, outRef (7104+i.val)%2≠0 → outRef (7104+i.val)/2<2100 ∧ newAt (outRef (7104+i.val)/2)=(7104+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg112 : ∀ i : Fin 64, outRef (7168+i.val)%2≠0 → outRef (7168+i.val)/2<2100 ∧ newAt (outRef (7168+i.val)/2)=(7168+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg113 : ∀ i : Fin 64, outRef (7232+i.val)%2≠0 → outRef (7232+i.val)/2<2100 ∧ newAt (outRef (7232+i.val)/2)=(7232+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg114 : ∀ i : Fin 64, outRef (7296+i.val)%2≠0 → outRef (7296+i.val)/2<2100 ∧ newAt (outRef (7296+i.val)/2)=(7296+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg115 : ∀ i : Fin 64, outRef (7360+i.val)%2≠0 → outRef (7360+i.val)/2<2100 ∧ newAt (outRef (7360+i.val)/2)=(7360+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg116 : ∀ i : Fin 64, outRef (7424+i.val)%2≠0 → outRef (7424+i.val)/2<2100 ∧ newAt (outRef (7424+i.val)/2)=(7424+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg117 : ∀ i : Fin 64, outRef (7488+i.val)%2≠0 → outRef (7488+i.val)/2<2100 ∧ newAt (outRef (7488+i.val)/2)=(7488+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg118 : ∀ i : Fin 64, outRef (7552+i.val)%2≠0 → outRef (7552+i.val)/2<2100 ∧ newAt (outRef (7552+i.val)/2)=(7552+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg119 : ∀ i : Fin 64, outRef (7616+i.val)%2≠0 → outRef (7616+i.val)/2<2100 ∧ newAt (outRef (7616+i.val)/2)=(7616+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoutePg120 : ∀ i : Fin 32, outRef (7680+i.val)%2≠0 → outRef (7680+i.val)/2<2100 ∧ newAt (outRef (7680+i.val)/2)=(7680+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newRoute (i : Nat) (hi : i<7712) : outRef i%2≠0 → outRef i/2<2100 ∧ newAt (outRef i/2)=i := by
  by_cases he0_60 : i<3840
  · by_cases he0_30 : i<1920
    · by_cases he0_15 : i<960
      · by_cases he0_7 : i<448
        · by_cases he0_3 : i<192
          · by_cases he0_1 : i<64
            · have h := newRoutePg0 ⟨i-0,by omega⟩
              rw [show 0+(i-0)=i by omega] at h
              exact h
            · by_cases he1_2 : i<128
              · have h := newRoutePg1 ⟨i-64,by omega⟩
                rw [show 64+(i-64)=i by omega] at h
                exact h
              · have h := newRoutePg2 ⟨i-128,by omega⟩
                rw [show 128+(i-128)=i by omega] at h
                exact h
          · by_cases he3_5 : i<320
            · by_cases he3_4 : i<256
              · have h := newRoutePg3 ⟨i-192,by omega⟩
                rw [show 192+(i-192)=i by omega] at h
                exact h
              · have h := newRoutePg4 ⟨i-256,by omega⟩
                rw [show 256+(i-256)=i by omega] at h
                exact h
            · by_cases he5_6 : i<384
              · have h := newRoutePg5 ⟨i-320,by omega⟩
                rw [show 320+(i-320)=i by omega] at h
                exact h
              · have h := newRoutePg6 ⟨i-384,by omega⟩
                rw [show 384+(i-384)=i by omega] at h
                exact h
        · by_cases he7_11 : i<704
          · by_cases he7_9 : i<576
            · by_cases he7_8 : i<512
              · have h := newRoutePg7 ⟨i-448,by omega⟩
                rw [show 448+(i-448)=i by omega] at h
                exact h
              · have h := newRoutePg8 ⟨i-512,by omega⟩
                rw [show 512+(i-512)=i by omega] at h
                exact h
            · by_cases he9_10 : i<640
              · have h := newRoutePg9 ⟨i-576,by omega⟩
                rw [show 576+(i-576)=i by omega] at h
                exact h
              · have h := newRoutePg10 ⟨i-640,by omega⟩
                rw [show 640+(i-640)=i by omega] at h
                exact h
          · by_cases he11_13 : i<832
            · by_cases he11_12 : i<768
              · have h := newRoutePg11 ⟨i-704,by omega⟩
                rw [show 704+(i-704)=i by omega] at h
                exact h
              · have h := newRoutePg12 ⟨i-768,by omega⟩
                rw [show 768+(i-768)=i by omega] at h
                exact h
            · by_cases he13_14 : i<896
              · have h := newRoutePg13 ⟨i-832,by omega⟩
                rw [show 832+(i-832)=i by omega] at h
                exact h
              · have h := newRoutePg14 ⟨i-896,by omega⟩
                rw [show 896+(i-896)=i by omega] at h
                exact h
      · by_cases he15_22 : i<1408
        · by_cases he15_18 : i<1152
          · by_cases he15_16 : i<1024
            · have h := newRoutePg15 ⟨i-960,by omega⟩
              rw [show 960+(i-960)=i by omega] at h
              exact h
            · by_cases he16_17 : i<1088
              · have h := newRoutePg16 ⟨i-1024,by omega⟩
                rw [show 1024+(i-1024)=i by omega] at h
                exact h
              · have h := newRoutePg17 ⟨i-1088,by omega⟩
                rw [show 1088+(i-1088)=i by omega] at h
                exact h
          · by_cases he18_20 : i<1280
            · by_cases he18_19 : i<1216
              · have h := newRoutePg18 ⟨i-1152,by omega⟩
                rw [show 1152+(i-1152)=i by omega] at h
                exact h
              · have h := newRoutePg19 ⟨i-1216,by omega⟩
                rw [show 1216+(i-1216)=i by omega] at h
                exact h
            · by_cases he20_21 : i<1344
              · have h := newRoutePg20 ⟨i-1280,by omega⟩
                rw [show 1280+(i-1280)=i by omega] at h
                exact h
              · have h := newRoutePg21 ⟨i-1344,by omega⟩
                rw [show 1344+(i-1344)=i by omega] at h
                exact h
        · by_cases he22_26 : i<1664
          · by_cases he22_24 : i<1536
            · by_cases he22_23 : i<1472
              · have h := newRoutePg22 ⟨i-1408,by omega⟩
                rw [show 1408+(i-1408)=i by omega] at h
                exact h
              · have h := newRoutePg23 ⟨i-1472,by omega⟩
                rw [show 1472+(i-1472)=i by omega] at h
                exact h
            · by_cases he24_25 : i<1600
              · have h := newRoutePg24 ⟨i-1536,by omega⟩
                rw [show 1536+(i-1536)=i by omega] at h
                exact h
              · have h := newRoutePg25 ⟨i-1600,by omega⟩
                rw [show 1600+(i-1600)=i by omega] at h
                exact h
          · by_cases he26_28 : i<1792
            · by_cases he26_27 : i<1728
              · have h := newRoutePg26 ⟨i-1664,by omega⟩
                rw [show 1664+(i-1664)=i by omega] at h
                exact h
              · have h := newRoutePg27 ⟨i-1728,by omega⟩
                rw [show 1728+(i-1728)=i by omega] at h
                exact h
            · by_cases he28_29 : i<1856
              · have h := newRoutePg28 ⟨i-1792,by omega⟩
                rw [show 1792+(i-1792)=i by omega] at h
                exact h
              · have h := newRoutePg29 ⟨i-1856,by omega⟩
                rw [show 1856+(i-1856)=i by omega] at h
                exact h
    · by_cases he30_45 : i<2880
      · by_cases he30_37 : i<2368
        · by_cases he30_33 : i<2112
          · by_cases he30_31 : i<1984
            · have h := newRoutePg30 ⟨i-1920,by omega⟩
              rw [show 1920+(i-1920)=i by omega] at h
              exact h
            · by_cases he31_32 : i<2048
              · have h := newRoutePg31 ⟨i-1984,by omega⟩
                rw [show 1984+(i-1984)=i by omega] at h
                exact h
              · have h := newRoutePg32 ⟨i-2048,by omega⟩
                rw [show 2048+(i-2048)=i by omega] at h
                exact h
          · by_cases he33_35 : i<2240
            · by_cases he33_34 : i<2176
              · have h := newRoutePg33 ⟨i-2112,by omega⟩
                rw [show 2112+(i-2112)=i by omega] at h
                exact h
              · have h := newRoutePg34 ⟨i-2176,by omega⟩
                rw [show 2176+(i-2176)=i by omega] at h
                exact h
            · by_cases he35_36 : i<2304
              · have h := newRoutePg35 ⟨i-2240,by omega⟩
                rw [show 2240+(i-2240)=i by omega] at h
                exact h
              · have h := newRoutePg36 ⟨i-2304,by omega⟩
                rw [show 2304+(i-2304)=i by omega] at h
                exact h
        · by_cases he37_41 : i<2624
          · by_cases he37_39 : i<2496
            · by_cases he37_38 : i<2432
              · have h := newRoutePg37 ⟨i-2368,by omega⟩
                rw [show 2368+(i-2368)=i by omega] at h
                exact h
              · have h := newRoutePg38 ⟨i-2432,by omega⟩
                rw [show 2432+(i-2432)=i by omega] at h
                exact h
            · by_cases he39_40 : i<2560
              · have h := newRoutePg39 ⟨i-2496,by omega⟩
                rw [show 2496+(i-2496)=i by omega] at h
                exact h
              · have h := newRoutePg40 ⟨i-2560,by omega⟩
                rw [show 2560+(i-2560)=i by omega] at h
                exact h
          · by_cases he41_43 : i<2752
            · by_cases he41_42 : i<2688
              · have h := newRoutePg41 ⟨i-2624,by omega⟩
                rw [show 2624+(i-2624)=i by omega] at h
                exact h
              · have h := newRoutePg42 ⟨i-2688,by omega⟩
                rw [show 2688+(i-2688)=i by omega] at h
                exact h
            · by_cases he43_44 : i<2816
              · have h := newRoutePg43 ⟨i-2752,by omega⟩
                rw [show 2752+(i-2752)=i by omega] at h
                exact h
              · have h := newRoutePg44 ⟨i-2816,by omega⟩
                rw [show 2816+(i-2816)=i by omega] at h
                exact h
      · by_cases he45_52 : i<3328
        · by_cases he45_48 : i<3072
          · by_cases he45_46 : i<2944
            · have h := newRoutePg45 ⟨i-2880,by omega⟩
              rw [show 2880+(i-2880)=i by omega] at h
              exact h
            · by_cases he46_47 : i<3008
              · have h := newRoutePg46 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
              · have h := newRoutePg47 ⟨i-3008,by omega⟩
                rw [show 3008+(i-3008)=i by omega] at h
                exact h
          · by_cases he48_50 : i<3200
            · by_cases he48_49 : i<3136
              · have h := newRoutePg48 ⟨i-3072,by omega⟩
                rw [show 3072+(i-3072)=i by omega] at h
                exact h
              · have h := newRoutePg49 ⟨i-3136,by omega⟩
                rw [show 3136+(i-3136)=i by omega] at h
                exact h
            · by_cases he50_51 : i<3264
              · have h := newRoutePg50 ⟨i-3200,by omega⟩
                rw [show 3200+(i-3200)=i by omega] at h
                exact h
              · have h := newRoutePg51 ⟨i-3264,by omega⟩
                rw [show 3264+(i-3264)=i by omega] at h
                exact h
        · by_cases he52_56 : i<3584
          · by_cases he52_54 : i<3456
            · by_cases he52_53 : i<3392
              · have h := newRoutePg52 ⟨i-3328,by omega⟩
                rw [show 3328+(i-3328)=i by omega] at h
                exact h
              · have h := newRoutePg53 ⟨i-3392,by omega⟩
                rw [show 3392+(i-3392)=i by omega] at h
                exact h
            · by_cases he54_55 : i<3520
              · have h := newRoutePg54 ⟨i-3456,by omega⟩
                rw [show 3456+(i-3456)=i by omega] at h
                exact h
              · have h := newRoutePg55 ⟨i-3520,by omega⟩
                rw [show 3520+(i-3520)=i by omega] at h
                exact h
          · by_cases he56_58 : i<3712
            · by_cases he56_57 : i<3648
              · have h := newRoutePg56 ⟨i-3584,by omega⟩
                rw [show 3584+(i-3584)=i by omega] at h
                exact h
              · have h := newRoutePg57 ⟨i-3648,by omega⟩
                rw [show 3648+(i-3648)=i by omega] at h
                exact h
            · by_cases he58_59 : i<3776
              · have h := newRoutePg58 ⟨i-3712,by omega⟩
                rw [show 3712+(i-3712)=i by omega] at h
                exact h
              · have h := newRoutePg59 ⟨i-3776,by omega⟩
                rw [show 3776+(i-3776)=i by omega] at h
                exact h
  · by_cases he60_90 : i<5760
    · by_cases he60_75 : i<4800
      · by_cases he60_67 : i<4288
        · by_cases he60_63 : i<4032
          · by_cases he60_61 : i<3904
            · have h := newRoutePg60 ⟨i-3840,by omega⟩
              rw [show 3840+(i-3840)=i by omega] at h
              exact h
            · by_cases he61_62 : i<3968
              · have h := newRoutePg61 ⟨i-3904,by omega⟩
                rw [show 3904+(i-3904)=i by omega] at h
                exact h
              · have h := newRoutePg62 ⟨i-3968,by omega⟩
                rw [show 3968+(i-3968)=i by omega] at h
                exact h
          · by_cases he63_65 : i<4160
            · by_cases he63_64 : i<4096
              · have h := newRoutePg63 ⟨i-4032,by omega⟩
                rw [show 4032+(i-4032)=i by omega] at h
                exact h
              · have h := newRoutePg64 ⟨i-4096,by omega⟩
                rw [show 4096+(i-4096)=i by omega] at h
                exact h
            · by_cases he65_66 : i<4224
              · have h := newRoutePg65 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
              · have h := newRoutePg66 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
        · by_cases he67_71 : i<4544
          · by_cases he67_69 : i<4416
            · by_cases he67_68 : i<4352
              · have h := newRoutePg67 ⟨i-4288,by omega⟩
                rw [show 4288+(i-4288)=i by omega] at h
                exact h
              · have h := newRoutePg68 ⟨i-4352,by omega⟩
                rw [show 4352+(i-4352)=i by omega] at h
                exact h
            · by_cases he69_70 : i<4480
              · have h := newRoutePg69 ⟨i-4416,by omega⟩
                rw [show 4416+(i-4416)=i by omega] at h
                exact h
              · have h := newRoutePg70 ⟨i-4480,by omega⟩
                rw [show 4480+(i-4480)=i by omega] at h
                exact h
          · by_cases he71_73 : i<4672
            · by_cases he71_72 : i<4608
              · have h := newRoutePg71 ⟨i-4544,by omega⟩
                rw [show 4544+(i-4544)=i by omega] at h
                exact h
              · have h := newRoutePg72 ⟨i-4608,by omega⟩
                rw [show 4608+(i-4608)=i by omega] at h
                exact h
            · by_cases he73_74 : i<4736
              · have h := newRoutePg73 ⟨i-4672,by omega⟩
                rw [show 4672+(i-4672)=i by omega] at h
                exact h
              · have h := newRoutePg74 ⟨i-4736,by omega⟩
                rw [show 4736+(i-4736)=i by omega] at h
                exact h
      · by_cases he75_82 : i<5248
        · by_cases he75_78 : i<4992
          · by_cases he75_76 : i<4864
            · have h := newRoutePg75 ⟨i-4800,by omega⟩
              rw [show 4800+(i-4800)=i by omega] at h
              exact h
            · by_cases he76_77 : i<4928
              · have h := newRoutePg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h
              · have h := newRoutePg77 ⟨i-4928,by omega⟩
                rw [show 4928+(i-4928)=i by omega] at h
                exact h
          · by_cases he78_80 : i<5120
            · by_cases he78_79 : i<5056
              · have h := newRoutePg78 ⟨i-4992,by omega⟩
                rw [show 4992+(i-4992)=i by omega] at h
                exact h
              · have h := newRoutePg79 ⟨i-5056,by omega⟩
                rw [show 5056+(i-5056)=i by omega] at h
                exact h
            · by_cases he80_81 : i<5184
              · have h := newRoutePg80 ⟨i-5120,by omega⟩
                rw [show 5120+(i-5120)=i by omega] at h
                exact h
              · have h := newRoutePg81 ⟨i-5184,by omega⟩
                rw [show 5184+(i-5184)=i by omega] at h
                exact h
        · by_cases he82_86 : i<5504
          · by_cases he82_84 : i<5376
            · by_cases he82_83 : i<5312
              · have h := newRoutePg82 ⟨i-5248,by omega⟩
                rw [show 5248+(i-5248)=i by omega] at h
                exact h
              · have h := newRoutePg83 ⟨i-5312,by omega⟩
                rw [show 5312+(i-5312)=i by omega] at h
                exact h
            · by_cases he84_85 : i<5440
              · have h := newRoutePg84 ⟨i-5376,by omega⟩
                rw [show 5376+(i-5376)=i by omega] at h
                exact h
              · have h := newRoutePg85 ⟨i-5440,by omega⟩
                rw [show 5440+(i-5440)=i by omega] at h
                exact h
          · by_cases he86_88 : i<5632
            · by_cases he86_87 : i<5568
              · have h := newRoutePg86 ⟨i-5504,by omega⟩
                rw [show 5504+(i-5504)=i by omega] at h
                exact h
              · have h := newRoutePg87 ⟨i-5568,by omega⟩
                rw [show 5568+(i-5568)=i by omega] at h
                exact h
            · by_cases he88_89 : i<5696
              · have h := newRoutePg88 ⟨i-5632,by omega⟩
                rw [show 5632+(i-5632)=i by omega] at h
                exact h
              · have h := newRoutePg89 ⟨i-5696,by omega⟩
                rw [show 5696+(i-5696)=i by omega] at h
                exact h
    · by_cases he90_105 : i<6720
      · by_cases he90_97 : i<6208
        · by_cases he90_93 : i<5952
          · by_cases he90_91 : i<5824
            · have h := newRoutePg90 ⟨i-5760,by omega⟩
              rw [show 5760+(i-5760)=i by omega] at h
              exact h
            · by_cases he91_92 : i<5888
              · have h := newRoutePg91 ⟨i-5824,by omega⟩
                rw [show 5824+(i-5824)=i by omega] at h
                exact h
              · have h := newRoutePg92 ⟨i-5888,by omega⟩
                rw [show 5888+(i-5888)=i by omega] at h
                exact h
          · by_cases he93_95 : i<6080
            · by_cases he93_94 : i<6016
              · have h := newRoutePg93 ⟨i-5952,by omega⟩
                rw [show 5952+(i-5952)=i by omega] at h
                exact h
              · have h := newRoutePg94 ⟨i-6016,by omega⟩
                rw [show 6016+(i-6016)=i by omega] at h
                exact h
            · by_cases he95_96 : i<6144
              · have h := newRoutePg95 ⟨i-6080,by omega⟩
                rw [show 6080+(i-6080)=i by omega] at h
                exact h
              · have h := newRoutePg96 ⟨i-6144,by omega⟩
                rw [show 6144+(i-6144)=i by omega] at h
                exact h
        · by_cases he97_101 : i<6464
          · by_cases he97_99 : i<6336
            · by_cases he97_98 : i<6272
              · have h := newRoutePg97 ⟨i-6208,by omega⟩
                rw [show 6208+(i-6208)=i by omega] at h
                exact h
              · have h := newRoutePg98 ⟨i-6272,by omega⟩
                rw [show 6272+(i-6272)=i by omega] at h
                exact h
            · by_cases he99_100 : i<6400
              · have h := newRoutePg99 ⟨i-6336,by omega⟩
                rw [show 6336+(i-6336)=i by omega] at h
                exact h
              · have h := newRoutePg100 ⟨i-6400,by omega⟩
                rw [show 6400+(i-6400)=i by omega] at h
                exact h
          · by_cases he101_103 : i<6592
            · by_cases he101_102 : i<6528
              · have h := newRoutePg101 ⟨i-6464,by omega⟩
                rw [show 6464+(i-6464)=i by omega] at h
                exact h
              · have h := newRoutePg102 ⟨i-6528,by omega⟩
                rw [show 6528+(i-6528)=i by omega] at h
                exact h
            · by_cases he103_104 : i<6656
              · have h := newRoutePg103 ⟨i-6592,by omega⟩
                rw [show 6592+(i-6592)=i by omega] at h
                exact h
              · have h := newRoutePg104 ⟨i-6656,by omega⟩
                rw [show 6656+(i-6656)=i by omega] at h
                exact h
      · by_cases he105_113 : i<7232
        · by_cases he105_109 : i<6976
          · by_cases he105_107 : i<6848
            · by_cases he105_106 : i<6784
              · have h := newRoutePg105 ⟨i-6720,by omega⟩
                rw [show 6720+(i-6720)=i by omega] at h
                exact h
              · have h := newRoutePg106 ⟨i-6784,by omega⟩
                rw [show 6784+(i-6784)=i by omega] at h
                exact h
            · by_cases he107_108 : i<6912
              · have h := newRoutePg107 ⟨i-6848,by omega⟩
                rw [show 6848+(i-6848)=i by omega] at h
                exact h
              · have h := newRoutePg108 ⟨i-6912,by omega⟩
                rw [show 6912+(i-6912)=i by omega] at h
                exact h
          · by_cases he109_111 : i<7104
            · by_cases he109_110 : i<7040
              · have h := newRoutePg109 ⟨i-6976,by omega⟩
                rw [show 6976+(i-6976)=i by omega] at h
                exact h
              · have h := newRoutePg110 ⟨i-7040,by omega⟩
                rw [show 7040+(i-7040)=i by omega] at h
                exact h
            · by_cases he111_112 : i<7168
              · have h := newRoutePg111 ⟨i-7104,by omega⟩
                rw [show 7104+(i-7104)=i by omega] at h
                exact h
              · have h := newRoutePg112 ⟨i-7168,by omega⟩
                rw [show 7168+(i-7168)=i by omega] at h
                exact h
        · by_cases he113_117 : i<7488
          · by_cases he113_115 : i<7360
            · by_cases he113_114 : i<7296
              · have h := newRoutePg113 ⟨i-7232,by omega⟩
                rw [show 7232+(i-7232)=i by omega] at h
                exact h
              · have h := newRoutePg114 ⟨i-7296,by omega⟩
                rw [show 7296+(i-7296)=i by omega] at h
                exact h
            · by_cases he115_116 : i<7424
              · have h := newRoutePg115 ⟨i-7360,by omega⟩
                rw [show 7360+(i-7360)=i by omega] at h
                exact h
              · have h := newRoutePg116 ⟨i-7424,by omega⟩
                rw [show 7424+(i-7424)=i by omega] at h
                exact h
          · by_cases he117_119 : i<7616
            · by_cases he117_118 : i<7552
              · have h := newRoutePg117 ⟨i-7488,by omega⟩
                rw [show 7488+(i-7488)=i by omega] at h
                exact h
              · have h := newRoutePg118 ⟨i-7552,by omega⟩
                rw [show 7552+(i-7552)=i by omega] at h
                exact h
            · by_cases he119_120 : i<7680
              · have h := newRoutePg119 ⟨i-7616,by omega⟩
                rw [show 7616+(i-7616)=i by omega] at h
                exact h
              · have h := newRoutePg120 ⟨i-7680,by omega⟩
                rw [show 7680+(i-7680)=i by omega] at h
                exact h
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<7712 → wantedMask (newAt (0+i.val))=get4 s23 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<7712 → wantedMask (newAt (64+i.val))=get4 s23 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<7712 → wantedMask (newAt (128+i.val))=get4 s23 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<7712 → wantedMask (newAt (192+i.val))=get4 s23 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<7712 → wantedMask (newAt (256+i.val))=get4 s23 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<7712 → wantedMask (newAt (320+i.val))=get4 s23 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<7712 → wantedMask (newAt (384+i.val))=get4 s23 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<7712 → wantedMask (newAt (448+i.val))=get4 s23 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<7712 → wantedMask (newAt (512+i.val))=get4 s23 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<7712 → wantedMask (newAt (576+i.val))=get4 s23 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<7712 → wantedMask (newAt (640+i.val))=get4 s23 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<7712 → wantedMask (newAt (704+i.val))=get4 s23 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<7712 → wantedMask (newAt (768+i.val))=get4 s23 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<7712 → wantedMask (newAt (832+i.val))=get4 s23 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<7712 → wantedMask (newAt (896+i.val))=get4 s23 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<7712 → wantedMask (newAt (960+i.val))=get4 s23 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<7712 → wantedMask (newAt (1024+i.val))=get4 s23 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<7712 → wantedMask (newAt (1088+i.val))=get4 s23 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<7712 → wantedMask (newAt (1152+i.val))=get4 s23 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<7712 → wantedMask (newAt (1216+i.val))=get4 s23 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<7712 → wantedMask (newAt (1280+i.val))=get4 s23 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<7712 → wantedMask (newAt (1344+i.val))=get4 s23 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<7712 → wantedMask (newAt (1408+i.val))=get4 s23 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<7712 → wantedMask (newAt (1472+i.val))=get4 s23 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<7712 → wantedMask (newAt (1536+i.val))=get4 s23 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<7712 → wantedMask (newAt (1600+i.val))=get4 s23 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<7712 → wantedMask (newAt (1664+i.val))=get4 s23 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 64, newAt (1728+i.val)<7712 → wantedMask (newAt (1728+i.val))=get4 s23 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg28 : ∀ i : Fin 64, newAt (1792+i.val)<7712 → wantedMask (newAt (1792+i.val))=get4 s23 (1792+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg29 : ∀ i : Fin 64, newAt (1856+i.val)<7712 → wantedMask (newAt (1856+i.val))=get4 s23 (1856+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg30 : ∀ i : Fin 64, newAt (1920+i.val)<7712 → wantedMask (newAt (1920+i.val))=get4 s23 (1920+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg31 : ∀ i : Fin 64, newAt (1984+i.val)<7712 → wantedMask (newAt (1984+i.val))=get4 s23 (1984+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg32 : ∀ i : Fin 52, newAt (2048+i.val)<7712 → wantedMask (newAt (2048+i.val))=get4 s23 (2048+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<2100) : newAt i<7712 → wantedMask (newAt i)=get4 s23 i := by
  by_cases he0_16 : i<1024
  · by_cases he0_8 : i<512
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
          · have h := newPg7 ⟨i-448,by omega⟩
            rw [show 448+(i-448)=i by omega] at h
            exact h
    · by_cases he8_12 : i<768
      · by_cases he8_10 : i<640
        · by_cases he8_9 : i<576
          · have h := newPg8 ⟨i-512,by omega⟩
            rw [show 512+(i-512)=i by omega] at h
            exact h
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
      · by_cases he12_14 : i<896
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
          · have h := newPg15 ⟨i-960,by omega⟩
            rw [show 960+(i-960)=i by omega] at h
            exact h
  · by_cases he16_24 : i<1536
    · by_cases he16_20 : i<1280
      · by_cases he16_18 : i<1152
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
          · have h := newPg19 ⟨i-1216,by omega⟩
            rw [show 1216+(i-1216)=i by omega] at h
            exact h
      · by_cases he20_22 : i<1408
        · by_cases he20_21 : i<1344
          · have h := newPg20 ⟨i-1280,by omega⟩
            rw [show 1280+(i-1280)=i by omega] at h
            exact h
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
    · by_cases he24_28 : i<1792
      · by_cases he24_26 : i<1664
        · by_cases he24_25 : i<1600
          · have h := newPg24 ⟨i-1536,by omega⟩
            rw [show 1536+(i-1536)=i by omega] at h
            exact h
          · have h := newPg25 ⟨i-1600,by omega⟩
            rw [show 1600+(i-1600)=i by omega] at h
            exact h
        · by_cases he26_27 : i<1728
          · have h := newPg26 ⟨i-1664,by omega⟩
            rw [show 1664+(i-1664)=i by omega] at h
            exact h
          · have h := newPg27 ⟨i-1728,by omega⟩
            rw [show 1728+(i-1728)=i by omega] at h
            exact h
      · by_cases he28_30 : i<1920
        · by_cases he28_29 : i<1856
          · have h := newPg28 ⟨i-1792,by omega⟩
            rw [show 1792+(i-1792)=i by omega] at h
            exact h
          · have h := newPg29 ⟨i-1856,by omega⟩
            rw [show 1856+(i-1856)=i by omega] at h
            exact h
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


end C6CarryV4
open Replay ReplayFast C6CarryV4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H3_R3_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := newRoute i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
