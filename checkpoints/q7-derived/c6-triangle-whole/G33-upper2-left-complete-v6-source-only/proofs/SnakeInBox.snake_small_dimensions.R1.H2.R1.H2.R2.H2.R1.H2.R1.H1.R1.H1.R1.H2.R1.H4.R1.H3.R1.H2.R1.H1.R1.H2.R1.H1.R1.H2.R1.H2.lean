import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x3734db31b6817d060017e1bd81531bc46e33730dc136c8285128429d0a34db1085848b086c21807a8537079c1e614d81e514d4534078cdb005dc4b3051005d0590165059820005c0169094418a04381dd0bfc2fe0bf41da0764022095824f093824d071c1c507101c3064012c049c126 else 0x23e0df136bc1fa07e493824d093324c815b384ce0037d8ddd37fcdf537acddc3744db8147873c1498524147c52037a8db7128c4b820bc48f12644981b9440120b8df237a0dd936d47e71f882c90b542cf379cdd836d022c1b7023508bc23206a41f507d074a07cc1f21d2474807c0747) else (if page < 3 then 0x1ff09962a40e221d7878a1e2079225707871e447902568a8e1cc473424ace243864e1437e0ddf374cdbb19a0664197c62618c498918cc623263063028189881640599255859616389551654a042550515249892427a8e2138789120fdc3ee0fb497f3804df73778dba0bd48fd23ec310 else (if page < 4 then 0x3830e0537ecde23754dbe28388c423008bf22f88af22c48b428208b022cc8b52828a9337e8def27d087d21e888522209fd214087121d087527c483220cc8483894e1a3854e0337e4dee3780dd43724dbc20488172050813207c9bb388c7a21e8c7f41fc07f11ff49971fc87fe2664994 else 0x218483f1f507ce1de07772f20baa2ea0ba732ac71b1c8071e2d64b563278c9917dc5fe17e856e15c4ba12e7cb9e2d40c24306c3920e643960e50b952e4cbc22f00b8f2e34b8c2e28b8806c0e3238c4e3038b4e263860e1237f0df0378cdd636fc8dd23708d8235caa638bce2c3870e17))) else (if page < 8 then (if page < 6 then 0x1d446fc1b9c67518d459b14fc4bd126c3fb0c5025e07ec1a00580b232c84b132c48afa3424acc2b1cac93674aa42a8caa02a84cde3370ce435b0ccc332cd5d32c8d45292ca4a324ca1e2874c7831f8c76359cc60317cd583104d42303cc0e2fa097426a09aa2518bb22420b5f2290c4b else (if page < 7 then 0x13944d513404c81210483120847f11f847811b045e116044e110c433109841a0e3838d0e2c3810da83640d743580d2c33b0ce43310cac108041410203f40f403a40d702a4d2d23acb312cb0b1a2c04ae22b60aa72a74a8a2970a2428549fe26f895d24b08e523308b622288261ffc793 else 0x28ac9d527489d025cc97125b896b25a09622278898225085d216485721347bd1ed87b21ebc7a91e9879d1e647741dcc76d1dac7661d8c75d1d5c71a1c507071c0c6ff1b506d31b486d01b286c41af86ba1ac06a517b85ed17985e217545cb17085bc16e05b415b0567159456315784ef)) else (if page < 9 then 0x27b047027289c825441ac248019c23c88f023b811a03f80f627440ec256495203ac92824886b21a746961a54459107041610541df07701cb07241c60708156051c13904b412b03440ad026809710e814f04f80d002b0098394ce523938b072bc8ab22ac0a7329c8a7029b0a3b28d8a32 else (if page < 10 then 0x3670d943618d792f30bcb3564bca3554d53352cd4a24c092e2de8d432ddcd3334c8d3134f4ba32e58b942e38b8b2d6cb542d48b4c2d14b432d1874f2500a911d38a8d1be06fb24189051b98a6e29a4a671b346cb29a053b14f4a0724f4a0312e490324049eb24009d4272c9c911cc471 else 0x22e82d00754c9728c022a0ed098e0a4080d23448a509d421308ec2d42f60da700cc64f01380f829d89d71b5c98d09d8921206091d2a081ee0078bf12694c232c8809c0c48c223474c8833b4b9d0c4410b03b40c919800e3199401a24082012340995261c8b9363c87c33d0da53690da3)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x4789b926dc8e823988b8237887f20a881b2068a9b19a8ae70bec5742b44ad229e0b262c60e5827789df27a091a246c948392886339207e0391c7233918e453910e433904e4038f8e3838d8e3538d0e332bf8a542954a0225e094922a48411df4e490074029357897c291491623a85f0 else (if page < 13 then 0x3428c8d341cd0833b860c08d0ac219002211f0066309982cc15bc9c625f83fe169c2220a38231260491516fc07000246911a4068f1a246881a1400800180870210081005c0131cfc7401cf853014bc52e14b052d12a81b709082470910246090c24108f81860610182060c1bc06ec1b9 else 0x347cd2c3628d8b3678d8c367cc9622c88f6210c842219061413f07e51fa06121f8cc5a3170bfa3158cfc3364c703164c6c3010cfd3368da936a8d0f3634c7236806471e1477e0f747841e30782141472e1cb43dc1cbc7281c98a572bfcb1922a8a582b503df0ee83da0ecc3c90f88c7f)) else (if page < 15 then 0x2cbc2680fd426e0734b24301c7d10a6c0b50004589162c8cb32a0cfb36a0c0630208253028cac331857a160066d19b866f19d0ca93314c093360cd7185467020788812318cf733bccc73320c5d3324d0d30d4bf52ffcc8e2b54a562b4cc6e323ccf034788ab21b8b001864a593250cf1 else (if page < 16 then 0x1868b6231982020a70c670ab868122b899b1e1865109d09a416445f531a452a099c7ea198458a345c99a22f0d1b0880a312354afb1650abe1670d88253808f337ccd435a8d3e254c16c2d94b6410f4bb8149422e0e3c80c0eb85c007582d10b583c22af464607f08e4180813c09bcc12 else 0x1aa07c2147413810d45ce22b009226ac02c1f7444f1cec7361488656148493a0a8478d06048bb29d4652247ce4b0b702522da02ad35a0bbd01c87db32e07be0eec27c1460b670748bcf21803cd27b814b04dc17226cc667129865904c860d018cc422acc9252600645057c91327c83ff))) else (if page < 20 then (if page < 18 then 0x145c8a10fd0bbb0a588c22df01ec34188f12c2c62b09e052901d0d132ec429f0578c610110387023409121c86252f709a031e82c5012413a0b206a70b8442734a0be01e7c65a17f06932cdc7461d0cce910143932f549770f901f824dc8a6156cda60c044861b1c8e015b461c2ee4270 else (if page < 19 then 0x2cecb660e44ce60e680c528682300e845a11d34b252c588a30ec42941efc2500c54b832f90370017803d2dac02b0a28752148cb84160865e0a3009b068c26117c8b63102067226c4d27104cc0500ec1ce19288f70564a773930756252c3fd25787df1a5077c271c8a8169810c3544a10 else 0x2a68d3c14c8b822cd0a972a64a862a1c46e09803b0184043611bc437106c05b016496d19e8b4719f067d31a09e6334c40619e09752cc0cdb2d746533380076341478e1280b9a0a5417f007cc532bf044522b4444006060e08e81090a9888f05880da059c23317e42a4030889f30080c3)) else (if page < 21 then 0xc5c4852c6c42c04287e91fb8bfd2fdcc0125d8c5526b061b329c09332d039c2dfcad0025094227645771b60bfe0c5804126446801a089172770b810e6cce82fb8a5f35483a40140a962b10a6401847da2faca65105070d29743182fbccea3588d600400c863040c853310a4614cca89 else (if page < 22 then 0xbaccc302380580d6c3730fc85c30f643ab04c0acf356827b21ccb850fbcace11b4a742670998264c28104483f604403eb043c98b14ac030245037109a89a10c2c3130c005f10a4cad72c5c6270b7c528146c6d62efc0383240095357cc330ff04070bf04f52bf42980a789bd2608292 else 0x396425f07003a826102ed0b10985260c671)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then 0x2c04d9e3678c3c3678d9e3678d9e3678d9e056ca853678d9e0b30d9e367815608e0adf2470c6d33e842b2afca2728583662bacd9e112000013889d60944a873184c2b243c29e2c0862629ac3c1137409f0658b28063414c013492614fc257107824630542450ba4cb010d024a30e0a01 else 0x3678d9e3678d9e3678d9e2a58d9e3678d9e3678d9e0ef4d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e367802936781853678d9e36786871f48d9e3678d9e3678d9e3678d9e36788eb3678d9e2c34d9e3678d9e36789a00f08d9e05405410ec8c1d1130d9e) else (if page < 3 then 0x3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e1a50d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e295815c3678d9e3678d9e3678d9e367889f else (if page < 4 then 0x3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678a1a3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e else 0x367899f3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e36782853678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e367816b3678a7b3678d9e3678d9e3678d9e3678d9e))) else (if page < 8 then (if page < 6 then 0x3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e32a4d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e else (if page < 7 then 0x29dcd9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e else 0x3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e)) else (if page < 9 then 0x3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e else (if page < 10 then 0x3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e else 0x3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e)))) else (if page < 17 then (if page < 14 then (if page < 12 then 0x3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e else (if page < 13 then 0x3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e else 0x3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e)) else (if page < 15 then 0x3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e else (if page < 16 then 0x3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678b68 else 0x3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e))) else (if page < 20 then (if page < 18 then 0x3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e else (if page < 19 then 0x3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e else 0x3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e)) else (if page < 21 then 0x3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e else (if page < 22 then 0x3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e3678d9e else 0x3678d9e3678d9e3678d9e3678d9e3678d9e)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 11 then (if page < 5 then (if page < 2 then (if page < 1 then (0x948476521119402a00d003801800a404c0249402a00d003001480980480089402a00d003801800a404c0089402a00d003801800a4048008ce037017809f7017809c00fb80bc052027d405a029012c7c23b1f08cc7c2231e04f00f804001f00d005801d1e04f017807c02000f806802d1e04f017807c02000f806801d1e04f017807c02000f805801d1d088c7013803c010007403401400647013805c01e008003a01a00a47013805c01e008003a01a00647013805c01e00740340140065b01d806c0176c07601f00ddb00f806c017d807c03600bb603b00e806ed807403600bb601f00e806fb00f8074037f00e806c01719088c60130058010006402c0140045701b807c02f5c03e017003c5012805401a006002a012002440120030010004401c00c004440120050010004401c00c004440120050018004401c00c004440120050018008002200e006440120050018008002200e004440120050018008002200c00451018804401b100780340130e047013805c010007802800d7807c01e00b9e02f008803e7807c02200fbc03e011007de011007802fe011007802e1808c02600b003800d0050012680b403a00d9a02d00880366807402200db403a011006da01d006802e6804401a00bb402200d005f402200d005c9014804401324052009003c9008802400f48044012007,0xf680f520f3c0ed80e740e100dac0d7e0d510d240cf70ce10ccb0cb50c510bed0b890b250b0f0aab0a4709e3097f0951092308f508c8089a086c083e081107e507cf076b073d070f06ab064705e3057f051b04b70453042503f903950368033a030c02df02b20286022201f401c60198016b013e011000e300b70089005b002d0000) else (0xcf028813c08f4b095d2c21fac09e04b005db027812c017ac0b604f025eb02d8134097ac09e04d025db02781340978e04f023801e8213ba084be8212da0847e7612f9d84b6761299d847e7611d9d8446740ba01f00f0076032015006a740ba03d00f807803b01900aa740ba03d00f807803b019006a740ba03d00f807803b015006a740ba03d00f0076032015006a740ba03d00f8076032015006a6e1299b84466c0b601f00e006e032013005bb80e406e017ee03901b80ce680b403a00f00700350120053a80d4066015e406a03300af20350198096640b203900d8068033011004bb01b80d40672f096cbc2532f08fcbc223fc0de03f017f103780c405f2e05700f806002f015009801d2e05701b807c03001780a801d2e05701b807c030017809801d2d094cb423f2d088cb015803c01800b40540240064b015806c01e00c005a02a0124b015806c01e00c005a02a0064b015806c01e00b40540240064b015806c01e00c005a0240064a815406a01700b00560220056b01d80ac017ac05e02b005eb01d80bc057d80bc05600bd602d015802f580ec05a02bd602f01680aef01680ac017d80bc05a02b,0xd500d210d0b0cf50cc70c990c6b0c3d0c0f0be10bb20b9c0b860b700b5a0b440b2e0b180b020aec0ad60a720a0e09aa094608e2087e0868085207ee07c00792072e070006d306a60642061505ff05e905d305bd058f056104fd04990435041f040903f3038f032b02c7026301ff019b016d013f011100e400b60088005a002d0000)) else (if page < 3 then (0x7103781ac05fc40de06b027ff03881bc0d76d0a5db01d807003681a80c804c0167d036813405bc40da04d016fd03881b405bf40e206d026ed035813405bf40da06b016f103681ac05bc40da06b026fd03881b40d7c40d2049014f903881a4053e40e2069024d8429f610a0d8427761096d8423f6108ed842236007002000c205e02e01600416007002000c205e02e01400416007002000c205e02c0140041fc0be04f00fff02f816c03ffc0be05b027ff030817c03f840be04f00fff030817c09f840be05b00fff030817c0b7840be05b027fd02e813403bf40c205d00efd030817409bf40ba05b00edd02d813403bf40ba05b026e102e816c03bf40c205d02de102e816c09be40c205900cf90308164093e40b2057024f903081640af510a5d4428f5006801c00c00510270130091c40c2051008f10288134023840a204d008f1030814409f4f097d3c25b4f08fd3c2234e06701b80bc050027812801d9e06f027811f3c0be04f023e7814409e00f,0xb770b490b1b0aed0ad70a730a450a1709e909bb098d095f0931090308d508a70879084b0835081f080907f307dd07c707b1074d06e906850657062905fb05cd059f05710543051504e704b9048b045d042f040103d303a503770349031b02ed02bf0291027b0265020101d301a5017701490133011d010700f1008d005e002f0000) else (if page < 4 then (0x2fa135be84befa12dbe847efa11dbe8446f80fc04001f40f40740360172f80fc04001f40f407403600f2f80fc04001f40f407402e00f2f80fc04001f40f406c02e00f2f80fc04001f40e806c02e00f3d81ac0b603bfe07b02d80eff81ec0d603bfe07b035816fe81ec0b603bfa07b03580eff81f40f603bfe07d03d816ff81f40f606bbc84b6f2129bc03e010007903b01d00d0058bc03e010007903b01d00d0038bc03e010007903b01a00b0038f207502c80e7c81dc0ea039f207703a8166ec0f603c01dc0e406602b00dbf81dc0ae037fe07703380dff81e40ee037fe07903b815ee80f403c01d40e406402a00d2e80f403e01d40e406402a00d3e81e40ea035b8853ee2141b884eee212fb884b6e2129b8847ee211db88466e2111b803c00e206e03601a00a0030b803c010007103701b00a0030b803c010007103701a00a0030b803c010007103601a00a0030e206f02880c7881bc0da051b7852edc0ee03801bc0d406602700badc0ee03f01bc0d406602700bbf81bc09e02fde06702780bf781ac09e02ffe06f03580bff81bc0d604fe206f02780bff81c40de02ffe071037813f881bc0ce04f,0xd4e0d380d220d0c0cf60ce00cca0c660c020b9e0b3a0ad60aa80a7a0a4c0a1e09f009c20994096609380922090c08a8084407e007b20784075606f206c406960668063a05d605720544052e0518050204ec04d604c004aa0494047e0468040403a0033c02d802aa027c02660202019e01700142011400e600b8008a005c002e0000) else (0xf605f02e016e0b205300dbd01780b805a82c8148034ee05f02c015e0aa04700bbb817c0b0057829811c02eec05e02c015a0aa04600b3b01780b0056829011802ced05682ac11b760af055822eec15a0ab045d782b415608bf107482c4153700b005482981480880147402e01600a90530290051d00b805802a414c0880145b82bc14e087af054829c10f6e0af054829ed415a0a9052df028013e09a04b023803dbc0be050027c13408e00f6f02f814009f04b023803d780a004e826812808c00e6e02f014009d04d02300397609f04d822eec13a09b045cf827413608bb704f825c10f6e09f04c825ef416a09d04ad8028012208e0460220021a00b0050024411c08c0086802c01400910470220021a00b0050024411808800857827c11e08baf048823c1179a0ad04882373413a091046e682b411a08bcd04e82341175a09d046822f3412208d045ce824411a08bca055026811c08c045802afe17dbf85e6fe171bf8586fe14fbf84eefe137bf84b6fe129bf847efe11dbf8446fc0fe04001fc0f407603700fafc0fe04001fc0f407602f00fafc0fe04001fc0f406e02f00fafc0fe04001fc0ec06e02f00fbf81ec0ee06fbe85c6fa161be8506fa13b,0xde80d920d3c0ce60c900c3a0be40bb50b860b570b280af90aa30a4d09f709c80999096a093b08e5088f083907e3078d075e072f070006d106a20673061d05c70571051b04ec04bd048e045f0430040103d203a30374031e030802f202dc02c602b0029a0284026e02580242022c021601b2014e00ea008600580042002c00160000)))) else (if page < 8 then (if page < 6 then (0xab015d3809e9404b420219f00fce80766c0372e0179500ac880463c01f1a00d8b005c480261c00f0007f83e81ec0ee05f01fa000ff07d03b81bc0be03f4001fa0fa07a03b017807c8003f41f40f406e02f00f90007c83d81e80e805c01e3e41d20d905cc001e20ee07603a01a0070f107703b01d00d005801c2000f107703b01a00b00384041fe0f1077ff03c01de0ea07303380ddfc0f007783a81cc0ae0377803bc1d40e606702b80ddfc0ef075039819c0ae0377f83bc19e0aff1077833c15ffe0f107782bffc1e20ef067fe83b419a0adf1076833415bfa0f10768337c41d20c9054fc83c41d20c98003841bc0dc06802800c10007083701b00d00500183841be0dd050ff03801be0da06b03380bdfc0e006f83681ac09e02f7f837c19e09fff070837c13fc20df067827ffc1c20df067fe837419a09de106e833413bfa0e106e8337e41c20d904cfc83841b20c9f10688334123c20d10668247b81bc0d0067832818c08eee06f034019e0ca047013b7c19e0c7027ef833c19604fec06e034019a0ca04601333c19a0cb045e4831c10e047cf064831c10ff40be05e02ec16409a01d5e82ec15609b,0xd500d3b0d260d110cfc0ce70cd20cbd0ca80c930c7e0c690c540c3f0c2a0c150bbe0b670b100ab90a620a3309dc0986092f08ff08a9085307fd07a707780749071a06eb06bc068d065e062f060005a90552052304cd04770448041903ea03bb038c035d032e02ff02d002a10272021c01c601970168011200e300b40085002f0000) else (if page < 7 then (0x1e60e004c0180031e60ac04c00b0031e60980118063cc13c09800f0063f81e607e009fe03cc0f8013f807981e0027e60f0038004fcc0ca013f30700180027e60ce027004fcc16c036009f982b805c013f305600b0027e60a8014004fcc13c01e009f98270038013f304c0060027fc0f304801f8021f80f304801f0021f00f304801e0021e60900328043cc17409001d0043cc16c09001b0043cc15c0900170043cc1580900160043cc12002300879827812001e00879827012001c008798260120018008798240026010fe07981f800bf80f303e0017cc1e0070002f983800c0005f3067013800be60ba01d0017cc15802c002f98240020005e3831b8e046808207fc0fffa07df903cf981cfc40e3de06fed036f481a7840c3be05fdd02eec8167440a39a04dc9024df80fef407b7603bb901cd880c6bc05f5a02d,0x9d50999095d092e08f208c3089408650836081407e507b607870758072906fa06cb069c066d063105f505b9058a054e051204d6049a046b042f03f303b703880359032a02fb02cc029d026e023f021001fa01e401ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000) else (0x1e60e00328183f01e607c02af983c00e0055f307001800abfc0f306701f809df80f306701f009de60f006701c009de60ce032813bcc1c00ce030013bcc19c0550277f03cc17407e01d7982e80ca03af307002e80c003afe07982d80fc036f307802d80e0036f305b019406de60ce05b013806dfc0f305701f805de60f005701c005de60ae03280bbcc1c00ae03000bbcc15c05501779833815c04e0177982e815c03a0177982d815c0360177f03cc15807e0167e03cc15807c0167982b00ca02cf307002b00c002cf30560154059e60ce0560138059e60ba05600e8059e60ae05600b8059fc0f305401f8051e60a803280a3cc16c0a801b00a3cc15c0a801700a3cc1580a801600a3f81e607e011fe03cc0f8023f807981e0047e60f0038008fcc1c0060011f9833809c023f305d00e8047e60b601b008fcc15c02e011f982b0058023fe07982780fc01efc07982780f801ef307802780e001ef304f019403de609e02a807bcc16c09e01b007bcc15c09e017007bcc15809e016007bcc15009e014007bcc13c02300f7f03cc13807e00e7983c013807000e7982700ca01cf307002700c001cf3067027009c01cfe07982600fc018,0xda10d720d430d140ce50ca90c6d0c310c020bc60b970b5b0b2c0af00ab40a780a490a0d09d109950966092a08fb08bf08830847080b07cf07a00764073506f906bd06810645061605da059e05620533050404d504a604770448041903ea03bb038c0350031402d802a9027a023e020201c6018a015b011f00e300b40078003c0000))) else (if page < 9 then (0x5b02bd5009db02ad702aed0288136940ca035013809804b0056902881264811c013a4092047b2049023d1024811e8c06602b013809004700365002d5002e502acd002e5026d5026c9002e5024d5024e6023ac0473808e5011e6013d804ee013a804eb007802f600f005cb006802eb006802f600d005f80340171c04e0078e017003c7007801e3802400f3802400f28016a005d002c80163009c60079801e3002cc00b6005e2c703e046efd6069dfe07e03cc0fc07cfe07c03cc0fc078fc07983c00f8070f807983c00f0070fe07981f80cbf80f303e0197e01e6078032f983c00e0065fe07983800fc060f807983800f0060f307803800e0060,0x7cb07b707a3078f077b075a070306e206c106a0067f065e060705f305df05cb05b705a3058f057b056705530540052d051a050704f404e204d004be049e047f045e043e041f040103e003bf039e037d035d034a033803270316030302f002de02cb02b902a8029002780260022401e801ac01700141011200e300b40078003c0000) else (if page < 10 then (0x1e60ebf3073f9836fcc1afda0cd046ee833411bda0dd066e8833411bda0d1066ee834419bda0cd065ee8334197d40da067033019604aea06d033019608a025748324113d20d9064e4831c113d20c9063ec832418fa20c9063e68326ac13608bab047822e6c11e08bab046822e6c11a08bc7053821f1c12e087a704b821f1c11e087c7044821e9c1120878b043ef03580af781ac097ec0de06bda06b015ef03681af3811c04fdc0ce027ee067023ef033811f28097a819768197481975808f2808f58196d812c0377c0b601bf605f02ddf02d812ef81740b75c08e017ee057023df02b811fb81640af640ae047ea055ba055b2055b6013ae013,0x7c507b0079b07860771074f072d070b06e906c706a506830661061805cf05ad058b056905470525050304ee04cc04aa0488046604440422040003de03bc039a0378036303420321030002df02be029d027c025b023a0226021201fe01ea01d601c201ae018d016c014b012a010900e800c700a6008500640050003c002800140000) else (0x5f01f808003e81e80aa03c9701b807c030017809801d2e03f813c07c03001780b401c00bac0540296000e106e033c14009f03801825803c01800b404600c8e02700b803c016808003a01a008ec506d03580fe05f027cf02000c205e02b814007c02000f806401d70078033c100071032813c0617e04001fc0f407602b80fbcc17c0bc05d8268075c008003081780a004902380c00400110077002000c205e028012408e03001000440192c03280f006002d0067802b810007103701b00a003e01800bc05400ede05f028013e0960476ee36283ceaa044012005001800b40520200088038009fc0e004001fc0f406e03081780b805801f0082aa00bc02200f0026d03580b4056002e9a032e9a02ad54011ef02f813e20090024811c060020008803b881440937004001c40dc06501871c09e049fe06f033cb00d803c01800b404800be381c80c805a02a01300240070026f833c11f0007f83cc19e0be027f982f81700b704b4001fe0f306f02f80fde005de04f007fb02f81700b7059025a000fd07d03d01d80bc8003841bc0d80680282000f107603a01a00b0fa05f02ec1640af04d022ef813c01fa70ce6005e406a033015809c005da04f013803c005b002000c205e02c0140041d40ba02700e800b6004001840bc05c0280082aa002800c004ce057023c400a0030010004401c00cbf03f810007f03d01d809e03ee3819c09fc702b813ef80fc04001f40f407102d8134079d00e2e0ea0735e01f008003c81d80ca038f3059fd83cfdc1e7ea0f3,0x1177112010c9105810360fd20f880f170ecb0e410ddd0d860d3d0cb30c290bdf0b480aff0ada0a4d09b60977093b0923090b08f308d2086e084d080307e007bf076806f706d5068b064f060505f405d3058a054004f604ac04560435041003c8038c033502f902a20270024f01f801940171014e00dd00ab0054003f002a00150000))))) else (if page < 17 then (if page < 14 then (if page < 12 then (0x111043011804c016007002000f12881a0d002844420383400a10307c20ca063012808d0187b60ca063012808df00e8417c0bc01f00f3da1ce82f807dd00ddc170038e806ee0b20196ec34d05800c3741a582c006121c1d806cc905f60a00104a908003e81ec0f404001e80ec074b4811c00eb5057f04e0073b51d041e0070e860f003874238b83a81cc06a03376b07f01fbb583f00f9da8e87b141b40d602d015b7703681ac05a02b6ec06b015b4e19cc190048d340c802469c3398330099a68ce792016c036c90621c400ae0176202fcdf805400a2fc1746e816a6d41606d315fe54120643112e4011179c1bae98325d28647910beefa169f6b07c01e3811bb41c0060dde0e00306ec06d016b581a6c19c04ed340cc02664805d00eb1002d00697e015802cce4649aa80860030012aa0228014004e3033b8c04e8003f41c20de0680334140060d3404c0247303641ac0c7043011b1c17c0a004f826810e01e,0xaf90a950a630a3109e50999094e091d08ec08bb088a0859083408030790076c073a070806e306970672064d063505f605b705920560053b050904f104cc04b4048f04770452043a0422040a03f203da03c203aa0393037c0365034e0337031202e002bb02960264023f021a01f501d001b801860154013e012800c4009f00560000) else (if page < 13 then (0x2020b9b9050de82e6fc173720b1c202100fd601b00b8050026812807803001680a8019e20ee076038419e0b00387801c40d806102f01700a004f01780823805c02d80ec04001d0067702f815e0ad047022c05d6003881840bc05c0280082e014006002d00e806802200e9700ec05e02d013003b7013a09a04a0230039ac41e6054be051027dd02aa827803c012ba009e011007a3805b02580f004001d0064780bc03e010007c02c00e9601ac0780300168090019bc0a204fd386730260123b81bc0be05802bc14009f04700b803dc80d406603201500980480110013901a80cc06401100480140060025ec0e406a03301900457503901a80cc0640115b40e406a03301900453303901a80cc0640114ac0e406a03301900451503901a80cc0640117202d01580a8022009002800c004c8054026012004401200500180095103201500980480024cc0c805402601200090d03201500980480025dc04401200500180094b01100480140060025c41d407a03701b00d604a0155fc1d407a03701b00d604a0154441d407a03701b00d604a0155f41b407a02f01700b604a00d5841b407a02f01700b604a00d4ec1b407a02f01700b604a00d4741b407a02f01700b604a00d47c1b407a02f01700b604a00d5fc1ac07602f01600ae04600b6602280d805c028013409402a00d003801800b9683300d805c028013409400cbe83300d805c028013409400cb083300d805c028013409400cbc83300d805c028013409400c9d83300d805c028013409400c9483300d805c028013409400c8883300d805c028013409400cb883200d0058028012408c0089483200d0058028012408c0088883200d0058028012408c0088f83200d0058028012408c0089d822809402a00d003801800b97822809402a00d003801800b8f822809402a00d003801800b,0x14ea14d414bf14aa14951480145f13d5137f130212ab125511fe119c1152110910e410c3108410520ffb0fa40f4d0f2c0efa0e7d0e0e0d9f0d550d0b0cc10c770c2d0be30b740b050abb0a710a2709dd0993092f08cb08670803079f073b06d70673060f0578051404b0044c03e80384032002bc025801f40190012c00c800640000) else (0x40417b0105fc041e20e18083e41c30107c83c6020fd070c041fa0f1f405f82d41640a4be03f010007f03e81d00b803bcb063812c08fe4072035e406e035f203901bfe03700fc201d00cfe03b017ff01f80bff017807f880c405f7a0ad04ede82ec13b4209d048d0827c13b7e0bb05bdf82ec15f7e0bb04ff0828413bc20a104ff08284123fe0bf05bff82fc15f0107f83e6020ff07eff82fc1770107f8387fc17e09f8083fc1e34004000f80780380180083e80f405b880bc05b880b4023e80ec05b7007802000fa071037014005bc406202de4052019e406e029e406a029c4052011f2039014e202f014e202d014c081e40c30207d03cc081fc0fbf407a03b8103e8186040fa071c405e0118403a011c2021008c2019008c201f008f10188046000be05e02e01600a0,0x94b0935091f08fc08d908b608930870083407d007a107800760073f071f06ff06df06be069e067d065b0639061705f505d305b1058f056d054b0529050704e504c2049f047d045a0438041503be039d037d035d033d02d902b80298027802580238021701f701d701b5019301710150012e010c00ec00cc00ab008b006b004a0000))) else (if page < 15 then (0x3b583f81f00818f02780fe04f00f806802200eb803c010007f03881b009e01188014006002d00e804401d780a003e01800b403e01a0088038017fe0fa07b03b81bc07eee06782f815e0aa048db82bc1540a904700ba000bc03e01e00e006002000f806801d1c01d808003a01a002fa02d00efa03b00efd01e80760407b620ad054fc82e416f0107e83e6c4152091b1056824604063e20b1048f882c4153e20b1056c201f00ee101080771010f2021f404302021b105782a6c415e0adb10578246fc16e0aff105882bff01d807ff010fe031fc073f80f6f41760b5bd058de82d415b7a0bb056fe82f413bfa0bd056fe82f41774209f04cd082641234209f048de8286040fe071810388186040f2071bf057827efc1437e0b1bf05eff01f80eff80fc06f0207f03cff01f807e040fe061808286020b1,0x9a60974091008ac085507d90790074706fe06810637061705f705d605c1059f057d055a05380516050104df04bd049b047b045a044704340421040c03ea03c803a6038403620342032f031c030902f602d402bf029d027b02590237021501f301d101af019a017801560134011200fd00e800d300b20091006f004e002c00160000) else (if page < 16 then (0x19201dc0be058023811603f00ff1c19e0878003f41e60e104efe02000fa07a03601700a004d025008002200e0067a02f01700b604a01f008003e01a0074001fa0f307602763c05e02d80ec04001f0074e015809a022bf03f810007f03701780b603be8471707503980e206f027dc00fe071027813405b6003881840b604f0268083300d805c027813409402d010004401d0007f83cc19e09f027d8010006102f01700a001d80837813e096045807bf81be0da06b033813dfc08003f81e80dc05e02e016c09403e00d5c02800b403a01a008803afc0fe04001fc0f405e02780bec007f03881840b805b0280083f810007f03701780b805b02500f807601d8003f41e60dc05df1707f03a81cc071037813ef80fc03e81e80e206c02e00f2000fd07983b0177fc0bc05c02d812807602000e8032000e106e033c13e0700305f81fc08003f81e40ce05e01f76b08003cc1e20e106481e3b585f01f807f03601700b601d8003c41d80d006782bc0e19201e609a01d00b004401efd07983b01b9b40cb055813c09b55038e0c90278012000f107703a01a00af8003f41f40f407882b6000ff07d03d81e20e1067f1c19e0c9ea06b03380ce05a02b01366007802900e806402600c0046802f412208b0446802c014009104582226c0b603b00f806e026009f8833c14009104702332404e817403201780b40355806c02e014009a04a01e00b40540240066382c0140091046021c0217003f81c40ca04f0184700b602d00e8050023e20de06782bc14009f04700b803d2e03f813c06002f01680380172e03f81b806002f013003a5c07f03700c005e02a0074700aa02d00e8046000fd078834019e0cd05781c3f810007f03d01b80bc03e01e00e00600208001f00f0060029010006402200e00664805d02d807fbc0cf057828013e09a00f4400a0030016807402200788014005a01d008803a000e106f037019e091,0x15b91553153014f3144f13d31396133f131012ac1253120911b2113510eb1094104a10010f770f220ebe0e5a0dd00d930d3a0cd60c990c2a0bd30b6f0b160ab00a590a0009d109950956090c08c2086b084807f2078f0753070a06b3066a06110587053104e7049d042d03c90372031b02de027a01f00173014100eb0094004a0000) else (0x9601f40e2030016808fb81760b0057823811602eda05d01e80bc05c02d812807c03b011806af007801e3c05e01f008003e0139e03280ec03d7e04001fc0dc05b02780eeaa071c19e0570026ee339833809f5f8220090038813c06002000700300098801760ad01764809d02e805e02d009ce80b603e01e00ec06402a96019407803001680abe81840bc05b02500f807803b015006ac007d030816c0a004f0107a02f01700b604a01f00f007602a00d6f027812ee8047813c05e01d808803a00eb803c010007d03881b80a002d9402a00d003501800b4052008be03f010007d0328170079a70ce6065b001f40c205e0280134041840a2049d886739702b80dc03b01780b401d7e0afe0ac04e004401ba00bf0488238111fc08003f81b80bc05b01d808003e00eef06f833f701760a004e8268119a80cc06402d81300900220025d82bc15a02ef305f02f01760aac705f02c015e0aa04380bafc04b015803c01180740232e01f00bc0460110074e807c03b0118074035dc0d0057829812208e0444780c205e01f00ec03e00e005e7833416009d048823bd816e0b2053025806d10027812405201f008e7306d01940af1e02f00dc04001f003fc01e0078003881940c202000880380117004001c40dc06502858010006102f01540413605b01fc0f203e01b809802d6003081780aa05001047c15c04f01f00c005e02a010004401c007ae04001fc0ec06e02780f806002f013007ed3027010e01f00d8013cc17c0bb05b8298135fc0f004881f80e1c702b81274d01840a204fe004001840bc05802800f807803801800838e057003e7306d015c098048d360f3067015ee8027803c012,0x130c12c2126c11e211c21178114910f210b3108110010fcf0f830f2c0ee20e660e0f0d930d720d0c0ca80c440bed0bc80b710b500b380ae10a950a5909dc09ba0971090f08e008a4084e07f507ab0761070b06a7065e061505cb0599054f053004cd0483043903d5038b03000276022a01e101a50182015000c600a3006400320000)))) else (if page < 20 then (if page < 18 then (0x3f013808003e81e80aa03c0100074035f40bb05902a813403ab803c010007103701b009e011e106782c015e0910464780ae03e00f806401d7c03e81e80e807103600f2000e106f033c15809c046822a9c0ce03701780a004f00d802e000f907b03d01d00b8ce049023c001fa0fa06e033415a07cbf02000fe07a037013c03ffc0e2061028013c092020008803bf01b407d03d01d00d805e02e016c09403c00d69a2aa071c1e60be05d8120044004e383fc1e60cf05df982f81780bb045dd02780f405e01f00f007603200f807401dc7024801ff41e60ec0668277a1155023c0f3032017806e02000f80380090107983c00e0010d8869a2aa033c09c004d8855406701500097807c02000fe079034016006fd081e606402f813c03fc20dc068033c13e09d04c823b981ac0cf064031c10c04fff07d03c419e09fac03600ec05e02d011803aaa04b815c06e01b80c005e02d00700123003801a8074032016008801eb00d803b01780b404c0240074b015806c01e00c005a023ea05701e80dc06c0358128076030017803a3805c01e008003a0138003fc1f40f607702fbfc1f40ee06782f815e09f04764803e80f405d6004001e40c205702800837817c0a004f827413208e00f5d02d3808a7c13a09b0437502e815c0ac05580aba81740ac05582280550007883b81d00e106782c2e804b80fe06e01800bc04c012d004882381180880085d827c13a0960476b1079833809d880176031008f9821c09c04b005d1027812fcc17609f04e80ebcc13804c0240073771a6c1e755009e011007ec5079804fcc0b4056011dc00e206e036014007fb80d004e824411608800e58010006102b814008e01fe106782c012208e046554088014009a030014808002200e,0x13ea136d132412c01277122d11d61172110e10c410a3104c0ff50f860eef0e7c0e3f0e030d790d560d1a0c8d0c500c040bc50b610b150ab20a5c0a2009ca094a08e60883082c07a20758070e06ab0679062205bf059a056b052204d90482041c03d303970365033302f702d6029a025e0239020701e201b30169011300bc00730000) else (if page < 19 then (0xf3067032010da009f0488230111a00c705802801220870084001e20ee064831c161920c7058028012208c0084700fa05c010007400b7e04001fc0f4076037017afc04b015803b01800a804800cafc0f30480042e803681740b005782a811402200f70307981fc0de064015f0307f03cc0fdc0c1f80f303e64807982a813403a80027812407c03c014808003e019008d5405602000dc06c02f00f007003001780b403e01900762007703a81600ac053023811402eaa808a016804401b5f81a00cc05802b011c08a0440048021d40ae05602ac115dc0be05802bc14c08edde0b00488238110071028813c02174022009c048014009e0300168088024004afc17f037017807c030017808003e00e00278833c1600a00488222bf02400dc05001f00bc05402000700300093c08002f00f8078038018008003e01600764801d00b8059fc0ba04001fc0f406e02f00f807803b015006ba81740ac055822a5806c02680c005a02a00ed800e206102f01600a00208003081780aa03e010007c02c00eac04801b0078030016808002200e002d2c08e022009003c0151e03f817803e016008803b7818e0be050027c10e01ed0056827412208b0445802aa85c01e00d004e822c11008003881b80d8050027804bc010007d03881940b8050010d841f80f004001f40e206502e0142000ff07d03d81bc0bec40100078833c15e0a0048804b841a00cf05782ac14e091afc554088024009e049018008003a00e0025e02800f8076030016807c02200e005f001c40dc06102f012408e0300106c402c813008fb10d3404e023801f6201976219cee883b817608e01700b362013809b55413c02200f004b6203380a804ebf20ae0175a90115d105600b3621a6c0a988417403ab4e09e011007b620016020ff06e8368199f80e006e836813805c,0x14c414951459140313b91363131912c2125c122a11b7116b1139110710c8104b0f970f240ee50e650e290de00d6d0ce00c530c0a0b7d0af30ac10a2a09ee0997094008d00853080907b2075c0713065205ef057e053404ce047803eb036f02ff02cd028e0276025e021201ed01ae017c0157013f011a00f500d0009e008600490000) else (0x3f01e00ed07503300d9980c8da05d027013608a00d6d02e813c09b04545021bf01da0ea06602b00d9f80f007683a815806cf007483981900a80347c03a41cc0c805401a28409e0139c02800c005a02000e804c02200ec900f004001c40dc050027813404001f00d005802392007e02c00fff03e81e80dc05e027808003e013ce60ce027804e3c07f02f008003e0138c01e409202000c804f1c13c08703f81c409e04c011007c03401100257e06802381180880080013c01ac0ce06601c009d9c091016008bc01d40d606702c015e091046021fcc19c0c905600b0045e20ce016008b801be0da06b033813dbb8afc0f3067015bf41e60f1056d8007f033812008003f81e80dc05e028013c09402f00978833812004e016008b39833819004eed60fe07e0207fc1e20ce06402bfb818e0be05802bc10fa6c2c00da06b01f40c205e02b014009e020ff07883a01a00aff306b033819204c0110012000f907983601717007801f40e206e02800b63c09e02780f804001f00d005bb81c20cf05f02bc12208b8f017807c03700f806401d2801a80b405202600457e08802400a002d0100038010004e006e836819809cf907b03d01d00d803c4e817407a01e00ec054013bf01fc0f407102f013c0773a05d00f807803b015004e740ba03581580a803c01d80a803e00a0030012740ba035816c07803b015007e5806c03580ec06002d0065700178010006102f016c0a003e01e00e006002000f803af407c03d81c80d405a01d44005e0200088038018008bf012c05601f40e2030002d7e08802400600200090038018008bf012c05600ec06002f01200337813e09a04b023803dfc0bc05b01d80bc05a02000f803af00ec04001f00e8017cc1760a104d00eabf03cc19e0ad05002475816c07c03b015008003a005,0x148a1441142c13e313a713921349130012b7126e124c11dc113511031094106210180fce0f370ede0e950e660df60dad0d7e0d350cf60cc70c130bca0b980b660b2a0ae10a540a1809c20985092e08ca0874081d07d30760072406db0684062d05d6053e04da0483046e03ca0373031c02c3025001ea01a1013200ea00ae00620000))) else (if page < 21 then (0x2e803cc12001200850804fb583981bc0d606782840fd3c04e00f004eb800bc0c1d40e603f81bc0c8047017f0307503980de06402780bf3c16009d048e782c0132091cf06482b4140091d886b0066013a000f307803981ba0d806b034019c0cc05f02b81580a004f027758871c1cc0d6027e4808083b811c03f00ff1c1f00e906782a2bf071c19e0570024001f20f1077033c1539e0af050027412208e0086f036814009f04e025811c08ad8a0f307801c362071c19e0670026b00660138099b40d603501980c805a02b5d004e0072bf008fc419e0c904e8246bf033c17e08c0090042bf04780bc03e01d80dc04001f00700138183cc0fe06f032013f5819e05a02b0134045ac0cf02b01340459cc1cc0da06b02700ac048e840ea07303580c805a02b6d027813809b0456782c01400910460042000f907883b819e0c905867827c11fc0c1e007203801980c90007e83cc1e00dc0666782b4140091008580048013c03e0120078013c41dc0ea07403401980b005601b2000f107703b019e0b003874238183a81cc064ba01c7043019c024004c400ee06782f81600aa01767824411fc58dda064afc55500969c08003c41dc0d006601c0098028e060ea07301a80cc064b0055504800480219e0af047c001e20ee074033c161e20d1067f0834419fe00da06b01c000bfe0e106e033c141a20cf048c001c20de06e033c141e00ed07503301590007083781b80cf05001836817409e04e026c035f00f00748398190068,0x110a10cb10b6105d102e10190fb30f5a0f2b0efc0ec00e8e0dc20d830d370cfa0cbb0c710c1b0bb80b860b470b150abf0a9a0a820a4609fa097a092e08e508a9085007f707bb0772071b06f906ad0663062705ce055e050704c8047c0423040103dc03b7034402f802b90297024d022b020901cd0191016f012500e9009200490000) else (if page < 22 then (0xd3664808003f81e60f005e02e815c0ac04001c40dc05e027813009003e01e00c001de60be05e02ec15c0ace383cc1e007002780134e03cc1200560278120020004f305881c005c010f306803381600a00278043cc0a204f008f8838419e0af050027c05c01eed670332404bc1e60f104e022c0fe0550100046e804001c20d6068033c1160700300084024011c9017f07981fc0dc05e017804802200e003e9b07983c00e10007e83cc1e20e1066dd008f03cc17c0bb04e81fc09e03a011004401dc0c2fc0f304001fc0fa06e032017806f01079822b8185c01f80f807983c0100064028013c0235541e60f00387983c00de06402b013c027740aaa0f3032eed07f03cc0e206f027f1707f03cc1e0070037813f8183f81e606f032013f881b80c205e028012402200ef3070018002400a003580100079030815c0a0011e2e10107983840de0640278048014006e8617007801fc0ce0500248047cc120010005001b7784041e605f02d813f7783801b408003e81e80bc05b02c014009401aba00f304e026011407d03d01780b604a0110048018004ce60f304e0130091c707982c01400870278042220f3057022809c03e00d004401da6838e087027f982b809e01f007f982b812004f007f982b809e011007f1c1e60c704f021c03d7807c037019009803e0190077e02fc102071e060fc03e6c5079817c09e01faa812e05701b807c03b01b80c005e00e9d02e80fe07d01f00ec06401aba03700f807803b01800bc04601ad360f3011e802a41400910470236d3155023c09e04e017807c02000f806401c004f306f833c143a70ce65540e3833c009be0d1067fc83cc1c00a104c71c1e609c0430130038012f305d021809c04c01d004bcc13c04f009004401f7401e609800c70307c03cc0f1fc0f205e02b813c09201f00c803bf813c07f03e81b80bc05b010007c03a00edf06782840a3a680e2051027ec434d9698aa809e04e01fc0c205e010007c03200e,0x16581549150014b61450141413be138f132c129211f8116b113910ef10550fd50fb20f250ef30e9d0e6b0e1f0dc60d7a0d180ccf0c780bf80b920b560b0a0a7009bc097d092608b508830847080b07cf0785072306f406cf0690061005ac053c051704ce0434040503b90397035b030402ae0265023302010192010800d900a70000) else (0x3f81c008003f81f40e406e03081780b805802780f806002f016808804001d007003000c004d360f307883801a00cf06682440dc05e02b813c090046010004001db809403b01780b403a00e006002e020f3078833c19a0910087983240a204fe0664807983b019e0b105602440e205e02780c001dc0cd36648079838019e0be050827013009104581b80c205e027808001de60ce028813fcc120051027f9814409e021,0x51203ec031102a2024b021c0175008d005e002f0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1418 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<3673 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i else 0x40000001000000000000000000000001a0044002510080004001a00520005050
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<3674 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<3674 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<3674 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<3674 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<3674 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<3674 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<3674 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<3674 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<3674 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<3674 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<3674 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<3674 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<3674 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<3674 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<3674 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<3674 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<3674 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<3674 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<3674 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<3674 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<3674 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<3674 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 10, refAt (1408+i.val)<3674 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1418) : refAt i<3674 ∧ rawSeed i=rootMask (refAt i) := by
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<3674, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1418) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<3674, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1418
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x33d82ea80cf6143e033d852580cf60222033d853780cf614e2033d844180cf60486033d854680cf60b3e033d817c80cf60e3e033d854d80cf60cb6033d853d80cf602860a80811cc0bb404730a23011cc0c4c047300ff011cc1624047307b1011cc27f4047307fd011cc27dc0473022f011cc2284047302e5011cc0cbc0473046b011cc172c04730aa1011cc040404730591011cc170c047305bf011cc16ec047308ad011cc16d404730891011cc106404730311011cc141404730503011cc120c04730a1f011cc292c04730111011cc29bc04730883011cc090c0473059f011cc0be40473071d011cc1c7c04730a9b011cc2a54047308df011cc196c0473092d011cc2a2c04730a91011cc04f404730969011cc1a641089011183ad804460b7e011182c98044613ee011182c480446065e01118283804460a020111833b804460e5e011183a0804460eba0111846f804461332011182e0804460af2011182de804461522011182c78044610960111821c804460166011184d68044604fa05948080c27f4020303110080c13ec020304f90080c2134020305cd0080c2014020304170080c174c0203047b0330403fe09f600ff827c803fe0cbe00ff8329803fe15e600ff8581803fe160a00ff8080803fe144600ff8585803fe13fa00ff8188803fe01fe0111811c80446112201118574804460222033d82a480cf60b3e033d836380cf61462033d819e80dfe1106037f838080dfe0e22037f839780dfe060a037f83a080dfe0a76037f857e80dfe06fe038582c880e16109a038582e680e16100a0385820b80e160ba60385823d8198206ff0ae901bfc224406ff041901bfc25a406ff071b01bfc170c06ff059701bfc16fc06ff05c101bfc1b8406ff059301bfc1ab415fd033d858180cf615e6033d858280cf60472033d844880cf601fe033d857480cf60222033d82cf80cf60d8e033d851880cf60a92033d820c80cf61542033d858580cf613fa033d818880cf61446033d808080cf60ca6033d832f80cf60626033d827f80cf605d2033d811b80cf609ea033d811780cf609ee033d854f80cf6157e033d844980cf60f7a033d84fb80cf615c2033d847980cf60b22033d855580cf61086033d815280cf60b86033d834780cf60ece033d82df80cf60b76033d82c980cf60b7a033d845680cf60cb6033d835480cf602e2033d82da80cf61612033d853780cf612aa033d854680cf605ca033d826080cf60d4e033d83d680cf612be033d850f82582047300ff011cc2c2c047309fd011cc2c0c04730b05011cc288c04730101011cc2c0404730af3011cc194c0473065f011cc0c4c047304fd011cc140404730503011cc171c04730a83011cc202c047305cb011cc164404730401011cc23540473033d011cc0eb404730473011cc170c047306c7011cc16fc04730a31011cc16ec04730593011cc22b40473023901bfc08dc06ff04f501bfc08bc06ff04f701bfc2a7c06ff038901bfc1ef406ff07c901bfc283406ff09f701bfc16f406ff09f101bfc1dac06ff041101bfc196c06ff080f01bfc204c06ff069b01bfc1a5406ff070701bfc1dbc06ff030701bfc1a7c06ff08ef0207408e6075a023982e1808e60b7e023982dd808e6115a023982da808e60d8e02398518808e60b26023981b8808e611aa02398511808e609fa02398280808e60a0602398441808e614960239833b808e60e5e02398182808e60e82023983ae808e615ee0239829d808e615fa023982de808e613e202398407808e60b2e02398477808e60dbe02398356808e6109602398207808e601d202398384808e60d3e06b4807fc2c2c01ff09fd007fc2c0c01ff0b05007fc288c01ff0101007fc2c0401ff0af3007fc194c01ff065f007fc225c01ff0313007fc13fc01ff04fd007fc13ec01ff04f9007fc1d5c01ff0a6f007fc29c401ff0b0d007fc1e0401ff00ff011cc154c047305c7011cc202c047305cb011cc16440473059f011cc0eac0473033b011cc0db40473037f011cc170c047305bf011cc16ec047308ad011cc16d404730a1f011cc08e4070b024301c2c292c070b071f01c2c2a54070b053b01c2c196c070b040301c2c1014070b070701c2c2a74070b0a8901c2c1c24070b021701c2c173c070b05d101c2c0834070b07c701c2c1684070b01e3050d408e60f02023981b6808e60756023982e1808e60b7e023982dd808e6115a023982da808e6143e023983ab808e614e2023981c2808e6067602398191808e609fe02398174808e6047203c7811780f1e09ee03c781e3812160b1a048583e08121605a2048582e08121612b20485815f812160d620485858781216010604858202812160f2e048584b28121605e60602807fc2c0c01ff0b05007fc2c2c01ff09fd007fc2bcc01ff0b0d007fc1e0401ff00ff0242c0404090b0b010242c194c090b065f0242c225c090b03130242c2244090b059f0242c213c0909078183ab81e0606460781851181e0611060781827a81e0609ee078183c082b06108606708242c2a84090b03110242c1d5c090b0a710242c2afc090b05910242c170c090b05bf0242c16ec090b08ad0242c16d4090b0a6f0242c2a34090b08910242c1064090b0b0d0242c288c090b04fb0242c13e4090b059f0242c2c44090b04850560c090c158307130560c1c7415830a7d0560c1c7c15830a950560c14ec15830b070560c287c1583065b0560c28f415830a8b0560c25a415830a810560c1a64158305d30560c21141583056902cb412161122048582cf812160622048583ab8121614e20485855f812160b22048582e1812160b7e048582dd8121611260485820c81216154204858537812160646048581928121609f60485827c8121605d20485811c8121609ea048581178121609ee048582c9812160f7a048584fb812160f820485816881216155604858171812161332048582e081216057e048584b48121616260485824282b0612160ac1844682b060ba60ac180ed82b02162706df0589c1ac4162701350589c1a441625) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x3f8176800fe1446003f8117800fe1142003f8172800fe067a003f8446800fe143e003f8525800fe0222003f8537800fe0486003f8546800fe05f2003f838e800fe0e3e003f846f800fe0cb6003f8548800fe0e76003f801f801a60e060069811c8174a007f032f001fc21c4007f0493001fc122c007f042d001fc00fc00d30069047b40cf605da033d851180cf60626033d807f80cf60b12033d83d880cf613fa033d83fe80cf613ee033d811780cf61142033d817280cf6065e033d823580cf60b96033d855080cf60202033d82c880cf60b86033d82df80cf60b76033d845680cf60b6a033d844880cf60832033d818880cf609fe033d827e80cf609f2033d848e80cf61216033d851480cf608fa) (ReplayFast.packedGroup 2 0x34c224400d304190034c1a5400d307050034c1c6c00d309670034c167c00d30ae70574400fe01fe003f82c4800fe065e003f8235800fe0f62003f82e5800fe1542003f8080800fe0b22003f82e1800fe0b7e003f82dd800fe115a003f82da800fe13fa003f8188800fe0ffa003f84fb800fe0626003f827d800fe09f2))))
def a0 : List (Nat × Nat) := [(31,0x1e60cf04881b80a200e), (52,0xd36100079833410207f), (127,0x3cc0a204f), (128,0x33983cc190048), (136,0x6202aa03cc17c0b104882180dc04e026004801c008), (960,0x2000f1070833c19a091)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x59852880166151a0059814f8232a005700ff0015c16240057032f0015c11ac005707b10015c0404005705910015c170c005705bf0015c16ec005704830015c2004005705cb0015c2a84005708ad0015c16d40057003f0015c25bc005708910015c1064005709fd0015c0c44005707fd0015c27dc005705070015c14140057002b002cc165c00b3089b002cc094400b30895002cc238400b306cd002cc14a400b30965002cc1efc00b30893002cc25a400b305c1002cc0bfc00b30011002cc1e4c00b300af001b400ae01fe002b82c4800ae065e002b8235800ae0f62002b8080800ae0b22002b82e1800ae0b7e002b82dd800ae0906002b8400800ae146e002b8092800ae0b96002b8550800ae115a002b82da800ae007e002b84b7800ae1122002b820c800ae13fa002b8188800ae0ffa002b84fb800ae005600598196801660dfa0059802c802f6017a014f84b48053e0fde014f80f38053e0e1a014f80a780736054a01cd837a8073604b201cd85558073605e601cd812680736112601cd809880852029f00ff00a7c1624029f032f00a7c11ac029f05cb00a7c2244029f041900a7c25a4029f032d00a7c1fbc029f022900a7c088c029f070d00a7c079c029f06ff00a7c19fc029f010100a7c1644029f05c300a7c16fc029f050700a7c1404029f059f00a7c045c029f0ae900a7c1bcc029f06f700a7c2aac029f0a8b00a7c1a4c029f012900a7c1bbc029f014f00e6c0734042301b90108c1e34042305950108c1abc042306a10108c09f4042305930108c09740b7900bd807f802f60b1200bd8197802f608d600bd83d8802f60b9600bd8448802f60a0a00bd835d802f6118e00bd82cf802f6022e0ae8802cc1bf400b300ff002cc162400b3032f002cc11ac00b307b1002cc040400b30591002cc170c00b305bf002cc16ec00b30483002cc200400b30a37002cc172c00b30891002cc106400b309fd002cc1ff400b309f7002cc0a2400b30311002cc0c4c00b30319002cc1f8400b30291002cc096400b3024d002cc135400b30893002cc0164017b0969005ec1aec017b02cf005ec167c017b01170574401660ed20059807f8016606260059851b801660b12005983d88016613fa005983fe8016613ee00598144801660632005981488016609360059824c80166092a00598196801660906005981978016608d600598080801660b22005982e1801660b7e005982dd801660b96005984488016608320059827f8016609fa00598195801660e1a0059809d801660b3e0059837d801660dea0059837c8016615d20059816580166042a00598545801660d0600598181801660422005980e080166095e005982e280166070a00598124801660ee20059810180166151a005982de801660d4e06b48015c0c24005700ff0015c16240057032f0015c11ac005707b10015c0404005705910015c170c005705bf0015c16ec005704830015c2004005701250015c172c00570aa10015c22b4005705b50015c00fc0057096f0015c2244005704190015c27f4005703110015c1ff4005703130015c0dfc0057032b0015c079c005700690015c1c340057033d0015c0c640057013b0015c12540057049b0015c167c005702b30015c161c0057029f0015c13d4005704f30015c2aac005708930015c1a4c005702150015c0844005704af0015c0e14005702030015c0804005701f70015c2a94005700d10015c01640057066d0015c15cc0057002b005ec164c017b06b5005ec02f40713059501c4c0bfc0713072d013b40e1601fe038582c480e16065e0385823580e160b960385844880e1608320385855580e160d260385823d80e1613fa0385818880e1606260385827f80e1609fa0385842a80e1603da0385850d80e16096e038580b280e1613020385831c80462042b0aab010ac1a4c042b0309010ac13fc042b04fd010ac0854070b021f01c2c08a4070b097501c2c0344070b085501c2c07b4070b0a2701c2c12dc1435037f84b480dfe0d72037f8154814da067b00ff019ec1624067b032f019ec11ac067b07b1019ec0404067b0591019ec170c067b05bf019ec16ec067b0483019ec2004067b05cb019ec2a84067b08ad019ec16d4067b0a1f019ec00fc067b096f019ec27f4067b07fd019ec0cac067b01e7019ec01a4067b07ef019ec08a4067b037f019ec0cf4070b071501c2c2664070b05c101c2c2bac0b1d037f807f80dfe0b12037f819780dfe08d6037f83d880dfe0202037f82c880dfe0b86037f82df80dfe0b96037f844880dfe0832037f84fe80dfe0626037f842180dfe054a037f82cf80dfe022e037f857480dfe05a2037f818f80dfe0572037f815d80dfe1556037f82c980dfe0d66037f8094807b2067b032b019ec03fc067b0589019ec1ec4067b09fd019ec0cbc067b046b019ec172c067b0069019ec1fbc067b0229019ec0894067b021f019ec0854067b070d019ec079c067b0309019ec0404067b0591019ec170c067b05bf019ec16ec067b0483019ec2004067b0a37019ec0494067b0aa1019ec22b4067b05b5019ec287c067b003f019ec25bc067b0891019ec1064067b0311019ec1ff4067b09f7019ec0c4c067b04ff019ec13f4067b0259019ec0bcc067b024d019ec224c067b0769019ec1db4067b00d1019ec289c067b058f019ec2bac067b05c1019ec1e64067b0ae9019ec1a0c067b0117019ec151c067b059f019ec0acc067b0587019ec286c067b0317019ec2aac067b04b703e74049609060125807f804960b12012581978049608d6012583d8804960202012582c8804960b86012582df804960b76012582e58049611220125820c8049613fa01258188804960ffa012584fb804960a0a01258281804960e06012583898049605f20125838e8049615360125846f80496125a012585488049612d2012583868049603ce0125803480496047201258400804960d9201258369804960e46012582cf80496152a0125844980496151a012580958049602760125854580496024a0558811cc051c1089) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xff005ec1624017b032f005ec11ac017b07b1005ec172c017b0aa1005ec0404017b0591005ec170c017b05bf005ec16ec017b08ad005ec16d4017b003f005ec25bc017b002b005ec1a14017b0125005ec120c017b0a1f005ec2244017b0419005ec27f4017b07fd005ec0c4c017b00bd00a7c167c029f011700a7c04f4029f0ae900a7c053c042302a10108c13cc04230aab0108c1a44042301cd0108c25a4042307070108c08e4042301db0108c0834042305970108c085c042302130108c226c042306570108c00dc042304370108c10ac0b1d01cd835b80736057e02d080a7c04f4029f00ff00a7c1624029f07b100a7c27f4029f07fd00a7c27dc029f023300a7c120c029f032f00a7c11ac029f05cb00a7c2244029f041900a7c0a24029f031100a7c0c4c029f028b00a7c0164029f031f00a7c0ae4029f0a9100a7c2aac029f07f300a7c1a44029f069300a7c04a4029f01e100a7c07e403d900bd82c4802f60f6200bd84fe802f60ffa00bd84fb802f6046600bd8241802f6112200bd820c802f6062200bd814f802f6141a00bd84b4802f600b200bd8548802f6047200bd8196801a200b3024f0420400ae0906002b807f800ae0b12002b8197800ae08d6002b83d8800ae0b96002b8550800ae0202002b82c8800ae0b86002b82df800ae0b76002b8456800ae0b6a002b801f800ae12de002b8448800ae13fa002b8189800ae1002002b851b800ae005600598344801660d1600598343801660b3e) (ReplayFast.packedGroup 0 0x17b))))
def a1 : List (Nat × Nat) := [(21,0xf306782c00dc05b028807801c008), (44,0x1b80bb050027411808b), (94,0xf306782c013a06e02d814401c008), (146,0x3cc19e0a1037016c0a200e), (230,0x3fc1e20ec068033c160070), (284,0xfe04001fc0dc05b01d808003e00e), (447,0xe06100079833c13e07e), (450,0x5f01f80f306402000f406603001700b605101f00ec04001d)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x90b0051c121c014704890051c1e44014701f700f5401ae01fe006b82c4801ae065e006b8235801ae0f62006b82e5801ae1542006b8080801ae0b22006b82e1801ae0b7e006b82dd801ae115a006b82da801ae007e006b84b7801ae1122006b808b801ae0b3e006b8051801ae0dea006b807f801ae0b12006b8197801ae08d6006b83d8801ae0b96006b8448801ae1542006b8080801ae0b22006b82e1801ae0b7e006b82dd801ae115a006b82da801ae007e006b84b7801ae022e006b82cf801ae13fa006b8051801ae053a006b83de801ae063e006b8194801ae0b26006b8357801ae0032006b820c801ae0622006b8189801ae09f6006b827c801ae0fa6006b83fd801ae0056006b82cb801ae1126006b838e801ae0616006b8345801ae0b0e006b849e801ae0632006b8152801ae14c2006b842d801ae0ba6006b8035804960f22090a8051c03fc014705890051c0cbc0147046b0051c1ec4014705cb0051c224401470aa10051c0404014705910051c170c014705bf0051c16ec014708ad0051c16d40147003f0051c25bc014701170051c167c014703230051c164c014706af0051c0064014704190051c27f4014707fd0051c27dc014702890051c0c44014703130051c13fc014704fb0051c13e401470aab0051c1a3c014701710051c1acc014709f30051c01fc014708930051c1a2c0147093d0051c2984014705d30051c242c014704870051c1224014707910051c07dc03d5007f8188801fe0466007f814f80a2a005705010015c1414005709670015c0a7405b50019807f800660b12001981978006608d6001983d8800660b9600198550800660202001982c8800660b86001982df800660b7600198456800660b6a0019801f8006612de00198448800660832001983fe800660a02001982818006609060019850f80066017a00198015800660cee0019838080066060a0019800c801fe14ee007f839e801fe0e86007f83a2801fe15d2007f82c9801fe0b7a007f82bc801fe022e007f8059801fe0b3e007f803f8028e10ae00a3818e8028e02c200a3816c82a2a00ff0593003fc10b400ff05bb003fc01fc014700a30092c1e6c024b09910092c2944024b07fb04b34006601fe001982c4800660f62001984fe800660622001983fe800660906001981978006608d6001982e580066154200198080800660b22001982e1800660b7e001982dd80066115a001982da80066143e0019805e800660056001983888006613ee001983978006611be0019854880066060a00198380800660cee0019809280066007e001984b78006611220019820c8006609fe0019827e800660a020019828180066144e001982c78006608720019809e8006615d20019808b800660b3e0019800c8053e0e86014f83a28053e0b26014f82de8053e0af2014f80598053e00da014f84d68053e0146014f80d68053e016a014f850d8053e094a014f82a38053e13e2014f838b8053e05b20a8a805ac1ab4016b0087005ac05a4013500b38397802ce0cee00b38283802ce0a0200b3813e8165200330711000cc1cbc003308df000cc0c140033047b000cc16fc003305bb000cc0b9c00330311000cc13fc003304fd000cc1704003306e1000cc0294003300af000cc02cc003300b5000cc038c0033014f000cc164c00330763000cc08d4003305bd000cc084400330215000cc18d400330a1b000cc0234003300190167c07a401a1001983a4800660ed20019800c8264a042b04a5010ac12ac00f1021181798084600960211852880846053e025280a7c1b84029f04ff00a7c13f4029f06ad00a7c0204029f086500a7c286c029f01e900a7c05a4029f00d100a7c12741175013d8397804f60cee013d82df804f60a0e013d8280804f60e7a013d83a9804f60eaa013d82e0804f60b26013d82de804f60af2013d8332804f60166013d84d6804f604fa0594805ec10a4017b043302c7400ae024a002b8241800ae01fe002b82c4800ae065e002b8235800ae0f62002b82e5800ae1542002b8080800ae0b22002b82e1800ae0b7e002b82dd800ae115a002b82da800ae007e002b84b7800ae1122002b820c800ae13fa002b8188800ae0ffa002b8189800ae005600bd817b802f60d0a00bd805e804f61126013d8023804f6029e013d810a804f615d2013d8165804f61556013d8098804f60ece013d8108804f611c2013d8506804f6039a013d8548804f60b3e013d818f804f60e76013d80f0804f6027a02cf834880b3e03da02cf80fc80182059702b903de4085601fe021582c480856065e02158235808560f62021582e580856154202158080808560b22021582e1808560b7e021582dd80856115a021582da80856007e021584b7808560d0a021580928085611220215820c80856022e021582cf80856141a021584b48085604220215838d8085612ce0215811c808560dea021583e98165a029f00ff00a7c1624029f032f00a7c11ac029f07b100a7c27f4029f031100a7c02f4029f089300a7c172c029f0aa100a7c0404029f059100a7c170c029f05bf00a7c16ec029f08ad00a7c16d4029f003f00a7c25bc029f002b00a7c1a14029f048300a7c287c029f089100a7c1064029f07fd00a7c1414029f050300a7c0c5c029f014f010ac167c042b029d010ac2aac042b0211010ac0cac042b06bb010ac2384042b02a3010ac14dc042b07b3010ac2a44042b030d010ac1b0c042b06c5010ac2ba4042b01e1010ac2664042b05c1010ac1714042b0683010ac2ab4042b0a27010ac2a9c042b01fd01c24084605ee021184b480846028e0a8680a7c03fc029f058900a7c1ec4029f09fd00a7c13cc029f031700a7c1a14029f048300a7c0cbc029f046b00a7c0404029f059100a7c170c029f05bf00a7c172c029f089100a7c1064029f031100a7c1ff4029f031300a7c1404029f04fb00a7c1414029f031b00a7c045c029f013d00a7c2404029f0ae900a7c1bcc029f07b500a7c1e3c029f07cd00a7c0734029f059300a7c1704029f0a9100a7c262412d1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5cb0092c01ac024b0ae90092c2a84024b01010092c1644024b05c30092c16fc024b05bb0092c22b4024b05b50092c00fc024b096f0092c164c024b06af0092c0064024b08910092c1064024b09fd0092c1ff4024b09f70092c0a24024b02e70092c0c4c024b03250092c1414024b05030092c0c6c024b06fb0092c2b9c024b07b30092c2aac024b09690092c1acc024b06950092c0494029f0a5100a7c08cc029f06cb00a7c0a7c029f007f00a7c0164029f057700a7c0acc029f031f00a7c165c029f065b00a7c0c64029f070d00a7c0774029f068500a7c0834029f093d00a7c085c029f022900a7c2984029f093900a7c2784029f057f00a7c10dc0c790125807f804960b12012581978049608d6012583d8804960b9601258448804960832012580358049615d20125837d8049613fa0125857380496155601258282804960a06012583d98049612d20125834a804960626012581888049606360125808c80496154201258080804960b22012582e1804960b7e012582dd80496115a012582da80496007e012584b7804960b2601258357804960032012583fe8049613ee0125827f8049609fa0125817a804960d160125805180496063e012582538049602d6012583e08049614520125850d804961332012582e0804960baa01258259804960c720125857781e520147096f0051c1a2c014708910051c106401470aab0051c1acc014706af0051c13ec014704f90051c24f401470a610051c174c0147) (ReplayFast.packedGroup 0 0x92c03fc024b05890092c0cbc024b046b0092c1ec4024b))))
def a2 : List (Nat × Nat) := [(12,0x1e60cf037016c0a200e), (21,0x1c0c2000f3070833417807c), (53,0x3cc19e0ac03881b80a200e), (63,0x3b01c20d0066832813a08b), (81,0xd3657e0e383f01e60cf056024010006c02d00b403a00e), (89,0x62007982c4148034), (90,0x9602b00e206b01d80c005a024), (94,0x2aa021808e009), (146,0x3cc1c20cf05601b80a200e), (158,0x31003cc1e20b101d809801c008), (266,0x4a015006501800a404c008), (357,0xfd07983c41b80cd)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x28b001fc07ec007f02e9004a400de06360037807f800de0b1200378197800de003200378256800de064200378235800de0f6200378080800de0b22003782e1800de0b7e003782dd800de0b9600378448800de083200378550800de13fa00378188800de06260037827f800de09fa00378282800de0a0600378194800de0dea00378573800de053a003783e9800de0056003783fd800de15d200378475800de0b2e00378387800de0e3a00378185800de0e5e00378449800de0336003782c9800de116e003782c3800de12d20037818c800de054a003780bd800de030a0037842d800de143600378512800de01420037817f82192003300ff000cc16240033032f000cc11ac003307b1000cc172c00330891000cc27f400330505000cc01ac00330125000cc167c00330019001bc0ca4006f06f5001bc0a7411d50019807f800660b12001981978006608d6001983d8800660b960019844880066024a001982cf800660ffa001984fb8006613fa0019803580066046a0019800c800de03ee00378550800de0202003782c8800de0b86003782df800de0b7600378456800de0b6a0037801f800de12de0037820c800de051200378173800de09fe0037827e800de09f60037827c800de1556003780b0800de15d200378341800de0d1e003780f7800de111a003782e9800de143e00378530800de092200378247800de09260037805e800de085600378233800de14ee0037850d800de142e00378136800de0422003780ec800de0456003784b9800de042e00378109800de12720037801b807ce100201f38345807ce11560a5080f7c03fc03df058900f7c0cbc03df046b00f7c1ec403df05cb00f7c224403df041900f7c2aac03df0aa100f7c040403df059100f7c170c03df05bf00f7c16ec03df08ad00f7c16d403df003f00f7c25bc03df001900f7c01ac03df012500f7c058403df0ae900f7c1a3c03df068300f7c167c03df07fd00f7c27dc03df09fd00f7c08d403df030100f7c07dc03df028900f7c0b9c03df031100f7c13fc03df04fd00f7c241403df091d00f7c242c03df0a1b00f7c121c03df047d00f7c122403df016500f7c287c03df058f00f7c10dc03df043900f7c076403df01f300f7c07e403df01fd00f7c07bc049b03d50126c2524049b08b30126c285c049b026d0126c08ac049b02f30126c0844049b070d0126c0acc049b024d015fc196c057f0685003240ace112602b38345823fa04fb06cb013ec0a7c1409021182828084612d20211815180846058a0211835d808460d8602de80ecc0764042301df0108c25a4042308e102cb407be0a0a01ef8281807be114601ef82be807be12d201ef8186807be054601ef835d824b202c300ff00b0c162402c3032f00b0c11ac02c307b100b0c172c02c3089100b0c106402c30aab00b0c167c02c307fd00b0c27dc02c309fd00b0c08d402c301f700b0c2a8402c3010100b0c164402c305c300b0c16fc02c305bb00b0c22b402c305b500b0c0a2402c3031100b0c0c4c02c304ff00b0c13f402c304fb00b0c141402c3050300b0c13e402c3032300b0c0aec02c306fb00b0c1ecc02c3011900b0c01fc02c3028b00b0c1f0402c3096900b0c046c02c3089300b0c0c5c02c3099900b0c170402c3069500b0c1d9c02c30a6100b0c1a3402c305d300b0c11a402c3091d00b0c242c02c3042300b0c10e402c30a1b00b0c122402c308a300b0c076402c301fd00f74049601fe012582c4804960ffa012584fb804960f62012584fe8049600d60125811a8049606020125800c80496065e01258235804960b9601258550804960202012582c8804960b86012582df804960b7601258456804960b6a0125801f8049612de0125844880496083201258144804960622012581898049609f60125827c8049606360125808b8049615d2012583a98049613960125815d804961556012580e6804960516012583488049612d20125818b8049612020125836c8049604ee0125817f8049604de01258136804960b2e012584cc804960b82012583498049603ba01258530804960d1a012583c9804960ba6012580fe804960afe090a8035c03fc00d705890035c006400d701f70035c00fc00d7032f0035c11ac00d707b10035c172c00d70aa10035c040400d705910035c170c00d705bf0035c16ec00d708ad0035c16d400d708910035c106400d709fd0035c0c4c00d704ff0035c13f400d704fb0035c13e400d705930035c01ac024b0ae90092c049402c3059f00b0c084402c305d300b0c298402c3046700b0c29dc02c30a1b00b0c058404fb06f303c740846154202118456808460b6a021184b7808460d12021180fb8084611220211820c808460f62021184fe808460ffa021181978084609fe0211827e80846123a021184858084614360211823e80846143e0211805e8084600ba021185288084602c20211815080846057207bc80b0c224402c3041900b0c2aac02c3016b00b0401760d5e005d8008801760f22005d802e800da03ef032f00fbc13ec03ef04f900fbc145c03ef05d300fbc155414ad0161844880586083201618555805860d220161855080586115a016182da805860146016180b082942035b00ff00d6c1624035b032f00d6c11ac035b07b100d6c172c035b0ae900d6c0404035b059100d6c170c035b05bf00d6c16ec035b089100d6c1064035b07fd00d6c0c4c035b04ff00d6c13f4035b031f00d6c129c035b016b00d6c1f04035b0a1b00d6c2664035b0a2700d6c223414ad0161844880586083201618555805860d220161835980586154201618456805860b6a016184b7805860d1201618357805860ffa016181978058609f601618282805860a060161827c80586127a01618530805860ba60161848580586090e0161823e8058609120161850f8058603d6016182c78058603fa016181028058608720161840e805860632016180a78058612d20161815f81dd2029f031900a7c11f4029f08a300a7c050c029f03d500a7c2004029f06d300a7c22ac0f0d) (ReplayFast.packedGroup 3 0x4782358011e0f62004780808011e0b22004782e18011e0b7e004782c98011e0b96004784488011e08320047801b8011e15560047818d8011e0032004782568011e1542004782dd8011e115a004782da8011e13fa004783fe8011e13ee004781448011e05ce004781888011e06260047827f8011e09fa0047827d8011e0a0a004782818011e09f20047850d8011e08ce004782538011e0952004782558011e123a004785308011e0ba6004780988011e007e004785748011e0232004783e48011e0f660047808e8011e0cb6004784b48011e08ea004783a88011e0e0e004780a38011e008e006b80ed81fda007f06b3001fc0c44007f0313001fc0c8c007f068f001fc066c007f09f3001fc07ac007f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1010035c164400d705c30035c16fc00d705930035c1acc00d7031b0035c2a8400d705bb0035c22b400d705b50035c27f400d703110035c0c4c00d705050035c140c00d70ae90035c046400d707c90035c1e0400d707b30035c196c00d7096f0035c270c00d707510035c1abc00d700a30035c24f400d7047b031c4011e01fe004782c48011e065e) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x32f0035c11ac00d707b10035c172c00d708910035c106400d704ff0035c13f400d700470035c127c00d70a290035c175400d700190035c12d400d700370035c2aac00d7) (ReplayFast.packedGroup 0 0xd700ff0035c162400d7))))))
def a3 : List (Nat × Nat) := [(12,0xf306781b80a200e), (27,0x1fa0f3070833c0a200e), (31,0x3f01d40dc066832815807d03a01c40de06c02e014405a024), (35,0x2000f3070837019e0ac035014403a00e), (46,0x48015405a02000e804401c008), (53,0x2000f3070837019e0ac038014403a00e), (167,0x5d009703cc19e09d04301fc0dc06102f8154060026), (214,0x8003cc19e07d03801b40a202d), (251,0x1c7079833c0ce05a), (264,0xe060f3070833c15e07e), (318,0x4001c20de067833413a060)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4f90035c030400d704670035c247400d7006b0061c2984018705d30061c0ba4018701290061c158c018701fb042a4030601fe00c182c480306065e00c18235803060f6200c18080803060b2200c182e1803060b7e00c1801f803060b2600c182e580306112200c1820c80306155600c1835980306006e00c182cf803060d2200c18344803060d5e00c1817680306003200c1825680306064200c18550803060b7600c18456803060b6a00c184fe803060ffa00c184fb80306051200c181898030609fe00c1827e8030609f600c1827c8030612d600c1850d8030614ea00c1825c80306096a00c182e080306127a00c1850b8030610fa00c1853080306052200c1818c80306017600c182bf8030603da00c1848580306025205d2805dc040401770591005dc165c0177070d005dc0cac017705c3005dc16fc01770593005dc1acc01770691005dc1a24017706af005dc172c01770aa1005dc27f401770311005dc0c9401770507005dc080c01770229005dc080401770205005dc07ec017706b5005dc083c017709a5005dc03540177081d005dc026c017700c3005dc18dc017700bb005c401ae0d66006b8348801ae0d12006b8357801ae05da006b83d8801ae13fa006b83fe801ae13ee006b8144801ae05ce006b8197801ae09f6006b827c801ae08ce006b848e801ae06de006b856c801ae14c2006b82e9801ae017a006b82c7801ae0252006b809d801ae086e006b842a801ae03f2006b80fa801ae03f6006b849c801ae131e006b8432801ae1002006b8008801ae05fe006b851b801ae14a2006b8455808aa007f00ff001fc1624007f032f001fc11ac007f07b1001fc172c007f0891001fc00dc007f059f001fc0064007f0321001fc0404007f0591001fc170c007f0419001fc27f4007f07fd001fc27dc007f0289001fc0c44007f0313001fc13fc007f04fd001fc13ec007f0301001fc08d4007f003f0035c045c00d70ae90035c1d4c00d709cb0035c0aec00d701cd0035c0b4400d70aab0035c0a2c00d702d30035c25a400d7032d0035c1bf400d706ff0035c1c0c00d706f70035c0c5c00d708df0035c09dc00d702750035c2a2c00d70a630035c240400d705970035c09b400d704d50035c0bec00d7025d0035c0bd400d706930035c170400d702550035c165400d70a750035c0bbc00d706eb0035c06e400d708550035c07fc0181003f807f800fe0b12003f8197800fe08d6003f83d8800fe0b96003f8550800fe0202003f82c8800fe0b86003f82df800fe0b76003f8456800fe0b6a003f84fe800fe0ffa003f84fb800fe0512003f8189800fe12de003f8518800fe1446003f854d80a42006f00ff001bc1624006f032f001bc0064006f04ad001bc0c84006f046b001bc1ec4006f05cb001bc2a84006f0101001bc1644006f05c3001bc16fc006f05bb001bc22b4006f05b5001bc2244006f0419001bc27f4006f07fd001bc27dc006f0289001bc0c4c006f04ff001bc13f4006f0037001fc2aac007f00a3001fc00fc00d703010035c08d400d700470035c066400d7017b0035c061400d70a1b0035c170400d709490035c22cc00d704670035c12a400d70ad90035c1d0c00d70a170035c077400d7058f0035c23e400d702910035c23d400d704370035c25bc00d703190035c0a9400d701f90035c24e40cb5004785748011e0ea60047815d819c2007f0037001fc0064007f00ff001fc1624007f032f001fc11ac007f07b1001fc172c007f003f0023c2ba4008f06fb0023400fe01fe003f82c4800fe065e003f8235800fe0f62003f8080800fe0b22003f82e1800fe0b7e003f82c9800fe0b96003f8448800fe0832003f8190800fe0146003f8555800fe095a003f8550800fe0b76003f8456800fe0b6a003f84fe800fe0ffa003f84fb800fe0512003f8188800fe0626003f827f800fe09fa003f827d800fe09f2003f8191800fe02e2003f80cd800fe02f6003f84f9800fe1436003f803f800fe08ce003f8254800fe0956003f848e800fe1126003f8530800fe0ba6003f8098800fe007e006b827a801aa014705050051c140c014709690051c0a8c0ee9006b82df801ae0b26006b8555801ae02e2006b8347801ae0d66006b8190801ae0b76006b827f801ae09fa006b80bd801ae030a006b850d801ae0b82006b8255801ae06de006b842a801ae03f6006b804a801ae10ca006b8008801ae05fe006b853f801ae149607728023c03fc008f05890023c1ec4008f09fd0023c011c00d704f30035c0cbc00d7046b0035c040400d705910035c170c00d705bf0035c164c00d705cb0035c224400d704190035c00dc00d70aab0035c0c6c00d700190035c12b400d703210035c2a8400d705bb0035c22b400d705b50035c0c4400d707fd0035c27dc00d703130035c13fc00d704fd0035c141400d705030035c2ba400d701190035c06b400d707c10035c1ecc00d706710035c046c00d709990035c170400d709690035c1c4400d7072f0035c298400d70a750035c237c00d704690035c12ac00d705970035c10e4117d0047807f8011e0b12004781978011e08d6004783d88011e0b96004784488011e08320047801b8011e1556004780808011e0b22004782e18011e0b7e004782c98011e0d660047818d8011e0032004782568011e1542004782dd8011e115a004782da8011e13fa004783fe8011e13ee004781448011e0622004781898011e09fe00478023801ae14a2006b8119801ae0d96006b803f801ae04fa006b802c801ae141a006b818f801ae13e6006b818c801ae054a006b82cb801ae12d2006b8191801ae0f02006b832d801ae0e76006b80ee801ae0d2a006b808c801ae12de006b808d801ae0d0a006b8357801ae127a006b8530801ae08d2006b821b801ae00be006b80fc801ae03e2006b82bf801ae095206388023c0064008f00ff0023c1624008f032f0023c11ac008f07b10023c0404008f05910023c170c008f05cb0023c2244008f04190023c011c00d7006b0051c05fc0147017b0051c08440b81) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6b83fe801ae13ee006b8173801ae13fa006b8188801ae0a0a006b8281801ae1556006b8348801ae0d66006b80358028612d200a18463802860d6e00a184708028605c200a183ba802860cb600a180d6802860b2e00a18186802860d8600a1836280286063200a1849e802860b8200a182e280286010200a1852480286014200c180588030601ba00c180aa8030610ca00c183328030610d200c1840e8030600e2063a8035c03fc00d705890035c0cbc00d7046b0035c1ec400d701010035c164400d705c30035c16fc00d7003f0035c164c00d705cb0035c224400d704190035c2aac00d706b30035c00dc00d7059f0035c1a4400d706af0035c2a8400d705bb0035c22b400d705b50035c13ec00d7) (ReplayFast.packedGroup 2 0x6b807f801ae0b12006b8197801ae08d6006b83d8801ae0b96006b8448801ae006e006b82cf801ae0d12006b8080801ae0b22006b82e1801ae0b7e006b801f801ae0b26006b8357801ae05da006b8574801ae0032006b8190801ae1542006b82dd801ae115a006b82da801ae0832))))
def a4 : List (Nat × Nat) := [(27,0xf3070833c0a200e), (31,0xf306782b40a200e), (35,0x34d83cc1dc0e1067833415a070), (53,0x7e03cc19e0b0038014402200e), (81,0xe060f3077038419e07e), (93,0xbe83cc1900ba05601fc0fa07a03601900c205e02400a8022004)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x588061c293c018704f90061c26e40187045d0061c19840187058b0061c0cc4018704db0061c0cbc018702870061c0c3c0187036b0061c244c0187059b0061c287c0187055d0061c163c018708e30061c1064018704370061c10e4018706790061c1bf40187030d0061c1b44018706bd0061c26dc018703df0061c0fdc0187081b054540286149e00a1827c80286137200a184e980286002a00a1835780286007e00a182c8802860b8600a182df802860b7600a1822e8028608be00a182c580286065e00a1819880286050e00a1800c8028609fe00a1827e80286014200c381b58030e122600c3850f8030e144e00c382ae8030e017a00c382c78030e083200c3821a8030e1436006b80b6801aa01430a4f0050c274c014306ad0050c0c24014304f90050c26e40143045f0050c162c014300190050c13fc014304fd0050c1404014305050050c14440143050f0050c1ee4014307f10050c273401430a1f0050c10640143044b0050c113401430a1b0050c03c40143016d0050c021c0143099b0050c19cc014300e10050c06bc014303170050c033c014300d70050c12e4014301df0050c2224014309670050c0dc4014306f30050c1ca405b50037801f800de0b22003782e1800de149e0037827c800de13720037822f800de0b1600378197800de066200378143800de13ee0037826d800de09fe0037827d800de0cee00378380800de0e2200378397800de060a003784db800de11be003782cb800de006e00a180508030e090600c382408030e06d600c381b98030e06e200c3856d8030e0f5e00c3838b8030e14a600c380b38030e11f600c380d78030e018200c383a18030e13a600c3800a8266a018300190060c170401830ab30060c1b840183008d02b040286006e00a18397802860b1600a1819780286066200a181438028613ee00a183888028611be00a1801f802860b2200a182cb80286060a00a182e1802860b7e00a182dd80286149e00a1827c80286137200a1822e8028608be00a1800c8028609fe00a1827e8028609f600a1850f80286144e00a18468802860f7200a1805e802860b1e00a182ae8028614b200a1821a80286100e00a1820c802860ba600a1850d8028603d200a180b38028601e600a1803580286078600a183a1802860b8200a180bf822ea00d702ed0035c005400d7099b0035c027c006500378397800de0b1600378197800de066200378143800de13ee00378388800de11be0037801f800de0b22003782cb800de060a003782e1800de0b7e00378527800de09f2003784dc800de0032003784e8800de0ea60037839e800de0eaa0037800a800de0af2003782e0800de016600378356800de0102003782de800de00da0037804e800de006e006b8070801ae0aae006b84348287a007f0a4f001fc13e4007f09b9001fc1174007f0661001fc162c007f05c7001fc2134007f059b001fc2234007f0a1f03dc400de05da003782cb800de131a0037804f800de01c200378019800de10d20037850f802f2003304ff000cc13e400330313000cc03fc00330589000cc0cc40033032f000cc11ac00330019001bc0ce4006f036b001bc0ea4006f089d001bc166c006f05c7001bc172c006f0585001bc1644006f04d7001bc0a1c006f04dd001bc11dc006f05c3001bc27dc006f05bf001bc16ec006f08ad001bc16d4006f0a1f001bc02f4006f058f001bc10d4006f0439001bc201c006f07f1001bc00dc007f02ed001fc0454007f0113001fc2764007f03ef001fc271c007f06fb001fc1fec007f0301001fc27d4007f052b001fc1c44007f072f001fc04f4007f08df02cb400de01fe0037800c800de0752003782c4800de065e00378235800de113a003782cd800de0b0a00378198800de0b9600378143800de0672003781b5800de0b8e003782c8800de0b86003782df800de0b7600378456800de0b6a0037850f800de0b1e00378403800de0fe20037817a800de13ee0037826d800de09be0037826b800de06260037827e800de09f2003784b7800de045a00378443800de12fa0037849a800de0daa003784ed800de12ee0037811d800de0e0200378388800de0eae0a68800cc03fc00330589000cc0cbc0033046b000cc1ec4003307fd000cc172c00330aa1000cc040400330591000cc170c003305bf000cc16ec003308ad000cc16d400330019001bc14d4006f0435001bc163c006f0a1f001bc11f4006f088d04854006601fe001982c480066065e00198235800660f62001982e580066154200198080800660b22001982e1800660b7e001982dd80066115a001982da8006611220019820c8006613fa001983fe8006613ee0019814480066062600198282800660a060019800c800de06420037801b800fe0b3e003f801f801ae022e006b84b7801ae1446006b8117801ae0522006b8542801ae1476006b8380801ae0e22006b83a0801ae116e006b82e0801ae030a0968801fc0064007f0321001fc03fc007f0589001fc0cbc007f046b001fc1ec4007f05cb001fc2a84007f0101001fc1644007f05c3001fc16fc007f05bb001fc22b4007f05b5001fc27f4007f07fd001fc27dc007f0289001fc0c4c007f0ae9001fc00fc00d7096f0035c288c00d7022f0035c0a4400d70a8503d2400fe01fe003f82c4800fe065e003f8235800fe0f62003f82e5800fe15d2003f8080800fe0b22003f82e1800fe0b7e003f801f801ae0b26006b8448801ae006e006b82cf801ae0032006b8190801ae0832006b83fe801ae13ee006b84fe801ae09fe006b827e801ae0a0a006b8281801ae0d5e006b8344801ae00d600a18380802860e2200a18397802860e7a00a183aa8028611be00a1845b802860b8200a182de802860af200a182cb8028612d200a180568028614ea00a1804080286016600a183568028600d200a18432802860d4600a1807381ad200d700ff0035c162400d7032f0035c11ac00d707b10035c172c00d70ae90035c006400d703210035c27f400d703130035c01ac014302b90050c1bcc05a1) (ReplayFast.packedGroup 3 0xff0061c0324018700c30073c144401cf050f0073c273401cf04190073c286c01cf016d00734044e007e011382c88044e0b2e011382e18044e0b7e011382dd8044e149e0113827c8044e1372011382c58044e065e011381988044e050e0113821a8044e0b1e0113850f8044e0902011381b58044e0fe2011380108044e112a065a807fc1abc01ff0019007fc1e0c01ff0515007fc294401ff0685007fc22540cb500e7801f8039e0b2200e782cb8039e0b1600e781978039e066200e781438039e13ee00e785278039e09f200e784dc8039e09ae00e7800c8039e019200e780618039e0a1e00e783dc8039e01e200e783f88039e143e00e783078039e049e00e784f68039e062e00e784b28039e099e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc3846f8030e12ca00c3837e8030e0e2600c383668030e0d7a00c382668030e049e00c383ef8030e04ee00c382968030e063e00c384ff8030e13520a328050c00fc014305910050c170c014305bf0050c16ec01430a4f0050c13e4014309b90050c117c0143058b0050c13fc014304fd0050c274c014300150050c0284018705970061c044c0187) (ReplayFast.packedGroup 0 0x30e060200c3827f8030e09f600c3827c8030e0b2e00c383958030e04de))))
def a5 : List (Nat × Nat) := [(12,0x1e6051), (27,0x15f81e60ce06482c4022004), (31,0xce657e0798338192004), (53,0x6b0280134076030016804401c008), (80,0x15f81e60ce06482b0022004), (96,0x62007983c015c08003881b80d806b02780ec060011), (97,0x19201e60f006c034019c0cc05802b411603a)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa18283802860a0600a18415817120107047d0041c223412150057836e8015e003e005781958015e0d5e005783428015e05da0057800c8015e0a0a005782818015e0016005780418015e0062005784a68015e00ce005781908015e116e005783ba8015e0d7a0057818c8015e149205968022c162c008b08030022c20340b95002585278009612de002584eb80096006e002584bf80096097e00258570800960b1600258198800960986002582628009613fa002581888009600320025827d800960a0a002582818009609f2002584e68009608320025801280116052e004583ab801161142004584238011604820045817480116046e0045827a8011605f20045853e801160d8e00458390801160e3e0045854a8011601420045816580116143e004584e7801160b3e00458558801161516004583b5801161556004582c680116125a0045834c80116026a004580218011612d20045802b801160286004580a98146a004b0a4f0012c25bc004b09d70012c0c04004b058b0012c0cc4004b00370012c25fc004b04c30012c1314004b09fd0012c13fc004b04f90012c0094008b071f0022c0114016f0741005bc2754016f04f101204011613fa004582c5801160662004584bf80116098a00458261801160e3e0045802480116007e00448024c1c44009308470024c13c404890045838f8011605ee004584bf80116097e00458570801160b16004581988011609920045826180116098a004584fe8011609f600458282801160a060045827c801160abe004582c080116116e0045818c8011605e60045815680116052a004584508011612f60045811b801160e5e0045857e827ea007f04ff001fc13f4007f0321016440096139a002585278009612de002584eb800960602002582c58009606620025801b8009612fe0025826480096097e002584fe800960622002582838009609fe0025827d800960a0600258558800960192002584ac80096007e0025851e800960142002583b580096004a004582a28011615f60045855b80116018200458080801160d520045833b801160e2200458397801160eba004582c8801160a620045857e801160af2004582e1801160f12004584b2801160b8a00458059801160b82004580228012601020049805b80126030e004980538012601c600d68012c1dac004b04ff0012c0c04004b00370012c25fc004b04bf0012c2564004b09cd0012c1064004b058b0012c0cbc004b04fd0012c13ec004b04f90012c0dac004b03ed0012c0fc4004b09130012c2274004b059b0012c2714004b03d30012c287c004b05d30012c172c004b05910012c1634004b00490012c23b4004b09650012c2264004b000f0012c022c004b00250073c286c01cf03090073c1814133900c984bf80326097e00c98570803260b1600c9819880326099600c9826180326098a00c984fe8032609fe00c9827e8032609f600c98282803260a0600c9827c803260e8200c984ea8032609e200c984bd80326108e00c98418803260d8e00c9819080326059a00c984e7824b20183097f0060c162c018303310060c2ac4018304190060c106c018303010060c12fc01830ae10060c1324018309fd0060c0c44018305070060c13fc018304fd0060c13ec018305050060c140c018304f90060c151401830afb0060c2adc01830ab90060c2af4018301010060c1aa40183067d0060c1c4c0183071d0060c1b1c018307210060c2a54018305910060c14c401830afd0060c273c0183059f0060c2a2c018307890060c24b4018306990060c0504018307d1057f402860b1600a18449802860a8a0382801fc25bc007f04c3001fc1314007f04bf001fc13ec007f02f5001fc08dc007f06d5001fc1e7c007f09db001fc1c44007f072f001fc13b4007f0afd001fc27e404a500378527800de0b1600378197800de06620037827e800de09f20037826b800de050e0037826f800de09b6003784dc800de09b2003784fb800de0192003783f8800de05ea0037801b800fe12de003f8116800fe110e003f84be800fe126a003f836a800fe13b6003f811f800fe0476003f8380800fe0e22003f83ab829a2006f058b001bc0cc4006f04db001bc1374006f032f001bc0a1c006f00c9001bc2734006f0419001bc044c006f0a4f001bc13e4006f09b9001bc117c006f04ff001bc13f4006f0a29001bc1fc4006f003f001bc1644006f05c3001bc16fc006f05bb001bc27dc006f04d9001bc135c006f04fb001bc00dc014300a10060c0c04018309d10060c030c018305dd0060c1a0c018307170060c039c018304830060c0dac01830adb0060c0454018307af0060c196c01830a1b0060c059c018300f10060c0304022f04e700794039e149e00e780508039e060200e784e88039e09f200e784dc8039e08be00e7827f8039e09fa00e782c58039e065e00e781988039e050e00e780648039e139a00e7820c8039e145200e782ee8039e007e00e782c88039e0b8600e782df8039e0b7600e785138039e01ce011780b38286a022b0685008ac117c022b0019008ac112c022b0449008ac0dac022b0adb04f44044e0a02011382818044e134e0a8a8079c27dc01e702310079c22ac01fd00e785278039e014200e781808039e13a200e7827c8039e137200e7822f8039e09fe00e7827e8039e0b1600e781978039e066200e781438039e019200e784e68039e083200e785148039e0bba00e783418039e13ee00e783f88039e046200e7826b8039e09b600e7826c8039e007e00e782c88039e006e00e780618039e0b8600e782df8039e0b7600e7822e8039e003200e7827d8039e143e00e785138039e11a200e7805e8039e0b1e00e7850d8039e0ba600e7821a8039e086e00e780f48039e01e600e782738039e01ce011384558044e01fe011382e08044e02fe08ba807fc0b9c01ff026d007fc08f4045500e781768039e0b8600e782df8039e0b7600e7832d8039e13ce00e783428039e00a200e780178039e00ce00648064c1204019308070064c287c0b1d) (ReplayFast.packedGroup 3 0x9cd002bc106400af04c5002bc293c00af0019002bc13fc00af09d1002bc0c0400af06af002bc257400af0031002bc019c00af00af002bc042400af0057005bc25a4016f00b70060c0c84018300c10064c17040193073d04af403060b1600c181978030609fe00c1827e8030614ea00c182bd80fc2016f001b005bc0064016f00b70060c0fb4018301490060c23c40ef900b7800d802de003200b78330802de11a200b782cd802de155200b7847881df200af0a4f002bc274400af058b002bc0cc400af0037002bc25fc00af04cb002bc132400af0101002bc164400af00a1002bc12fc00af05cb002bc020c00af0a1f002bc163400af05c3002bc011400af0025002bc2b8400af09c1002bc015c0b81))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4c9002bc040400af0591002bc028400af06e5002bc011400af0025002bc12fc00af05cb002bc020c00af0a1f002bc163400af001b002bc1a1400af05c3002bc0bb400af) (ReplayFast.packedGroup 0 0xb7844e8166a00af0037002bc25fc00af058b002bc0cc400af0ab1002bc132c00af))))
def a6 : List (Nat × Nat) := [(18,0xafc0f30670158020004), (27,0x57e0798338192004), (31,0xf307803bc19c0ae), (34,0x798338190057), (36,0x33417e0a00488238110010), (43,0x15f81e60f10670278090004), (65,0x1a6c1e6013), (80,0x648079829812c036), (91,0x34d83cc19c04e), (121,0x1940af056827c13a086), (127,0x32815e0ad04f826811808b), (137,0x70307983a01b0078)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4bf0016c2b84005b058b0016c0cc4005b00190016c13fc005b008b0016c0fcc005b09d10016c1cf4005b03010016c1abc005b08390016c00b4019309450064c18ac0193031f0064c05ac019307cd01fa4022e05da008b81918022e0d06008b838d8022e005a008b80d28067a009f0a4f0027c00dc009f097f0027c0114009f00250027c2734009f04190027c00c4009f04fb0027c13e4009f04570027c162c009f05450027c244c009f05d30027c12fc009f036b0027c287c009f058d0027c2714009f05910027c170c009f004d0027c16fc009f05bb0027c0cbc009f08ed0027c1164009f0ae10027c0cc4009f04c50027c0c94009f05050027c140c009f004f0045c022c0193001b0064c0074019308010064c1704019306b90064c27040193092d0064c28d4019303190064c0a9c019306830064c248c0b3d008b82c58022e0662008b801b8022e12fe008b82628022e008a008b84e68022e004a008b80188022e0a8a008b81b58022e138a008b82c88022e0b86008b82df8022e0b76008b80278022e149e008b820c8022e09f6008b827c8022e08ae008b84898022e0ba6008b825f8022e143e008b82c68022e009a008b82658022e0992008b80508022e065e008b84768022e09fe008b827e8022e08b2008b850d8022e08de008b82388022e05da008b85708022e0032008b81928022e0a02008b82828022e011600c9851a803260d0600c9801780326034a00c980d180326063e00c980b48032602ca00c982c98032607ea00c9839380b72011702ed0045c293c011709d10045c0324011700af04d54013e05f2004f83448013e0d0a004f83458013e0d0e004f82cf8013e1002004f85288013e151a004f81538013e0d7208ae8026c162c009b032f0026c23b4009b04ff0026c13f4009b04590026c286c009b05450026c0bb4009b04bf0026c2b84009b03310026c132c009b04c50026c1414009b05030026c0c84009b004d0027c25a4009f08b70027c0c34009f06b90027c1b0c009f0ab10027c1704009f06850027c006c009f004f0045c1a3401170abb02a5401360642004d82c580136065e004d827f8013609fa004d853a8013602f6004d82e08013607e6004d839e8013613a2004d81808257a006300370018c0114006309cd0018c1064006300250018c13e4006305cf0018c25fc006304bf0018c2b840063058b0018c0cc4006304c90018c132c006304c50018c27f400630a4f0018c172c006301010018c1644006305c30018c020c00630a1f0018c1634006300a10018c02dc006305110018c00c4009b088f0026c0134011700d70045c0cac011700690045c1c2c0117008b0078c03c401ef0321007bc2b5c01ef0191007bc2ba401ef05c1007bc1cf401ef071504df403c6016e00f1800c803c601e201068045c132c011704c90045c02840117070b0045c12fc01170ae10045c01a4011702f70045c170c011704190045c1314011704ff0045c13f4011704fb0045c13e4011703190045c15c40117013f0045c262c0117091d0045c242c0117059f0045c0bcc01170a1b0045c121c011704890045c1b24011709370045c296c0117070f0045c1b34011707150045c1fec0117002b0045c165c011705c10045c1a4c011701df0045c022c01ef06ef007bc080401a100f1817b803c60b1600f1805b803c60a2200f18041803c60b7e00f182dd803c605da00f18570803c6003200f1827f803c609f600f18084803c6021e00f180db803c601ce00f18574803c613a200f18180803c60d5e00f184a9803c60af600f1844f803c60b8200f184a2803c60e7a096c8073c006401cf04ff0073c13f401cf05010073c141401cf03230073c1a0c01cf079d0073c068401cf0a1b0073c0c7c01cf01690073c059401cf05930073c259c01cf0727016e4035e006e00d780228035e139a00d7820c8035e12fe00d7825f8035e0b9600d780418035e143e00d782c68035e016e00d782c58035e0a2200d780268035e004a00d784478035e006200d781988035e099600d782648035e020200d782c88035e014200d782e18035e0b7e00d781768035e15c200d784fe8035e149e00d7800c8035e09f600d782828035e0a0600d7827c8035e12d200d7835c8035e05c200d784968035e064200d7818c8035e054e00d782cf8035e0d1200d780838035e021200d780878035e02ba00d784de8035e12ce00d780648035e15d200d783418035e10da00d783348035e001600d7818b8035e11d605928064c2744019309c10064c1abc019308c302e04015e0e32081e8026c13fc009b04fd0026c13ec009b04f90026c03e4009b00f70026c286c009b05d3048e400c6006e003182e5800c6016e003182c5800c60662003184bf800c6099600318264800c60202003182c8800c601420031825f800c601060031850f800c60b1a00318527800c60b86003182df800c60b7600318456800c6008a00318012800c605da003184e6800c6083200318570800c613fa00318188800c6003200318282800c60a0600318558800c60d0a0031800d800c60dca0031802b800c615d200318341800c60182003184b4800c6009a00318064800c605c200318496800c606420031818c800c600c200318033800c60216003180188035e088201068064c00dc019300450064c2734019304190064c006401930a4f0064c25fc019309fd0064c0c44019300250064c12fc019305cb0064c020c01930a1f0064c1634019300b70064c162c019303310064c2ac4019300570064c2ba4019300c10064c25a4019306830064c132c019304c90064c0404019305910064c0284019306e50064c006c019306850064c170c019305050064c140c019306bd0064c1b0c019305970064c00fc019305c10064c022c019307750064c061c019300a70064c0c64019300b105244013605e6004d840980136009a00c982cb803260dae00c9835e815a2018306830060c006c018306850060c0bb40183058b0060c0cc4018309dd0060c0524018301830060c10f4018308f10060c04240061) (ReplayFast.packedGroup 3 0x16505554023e05da008f83468023e011e00d783c98035e015e002e8064c078c019305c30064c16fc019305bb0064c1324019304c50064c0be4019307470064c1d240193074d0064c1a140193068b0064c200401930a510064c227c019305970064c0244019300530064c251c019300d10064c0c64019300e30064c24dc019307930064c1c540b81001d82c5800760662001d8265800760992001d8050800760e16001d82e1800760b7e001d82dd800761132001d81b580076098a001d800d80076003a00c9821d80326088a00c9822180326100200c982e0803260e2a00c980168032605f200c983a3803260e9200c98345803260abe00c9852880326063200c9844f80326128e05968016c0bb4005b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa1b0004c023c001305450004c22640013046f0004c0bb4001303250004c00b4001300090048c002c0123054b0048c274401230683051a4022601120091804882522001308990004c13fc001304fd0004c286c001304bf0004c2b84001303250004c00b40013062b0004c002c00130009006bc0c7c01af09d1006bc294401af07f5006bc28d401af) (ReplayFast.packedGroup 1 0x1300190004c162c0013032f0004c11c4001308ed0004c13fc001304fd0004c11640013))))
def a7 : List (Nat × Nat) := [(4,0x7032e803cc19c0be057821c0fe07a0370124054022010004401c00b), (14,0x32403f81e60ce04381fc0f406e03581a009c022008803c016008), (24,0x57e0798338090004), (38,0x1c0cc400f3067021c0de05b024808802200b), (39,0x57e07f83cc19c004), (43,0x2e007103701940c2050), (68,0x64803580b805600b), (69,0x7f03881b80d00500100044018008), (71,0xfe06e035814005e0200088038016008), (96,0xce04f021c0fe071028013c09802200f8044016004), (100,0xc900fe063821c0fe06e035816c07c021009004401c00b), (115,0x38197e02e010007982000fe071037019809e011)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f80b78023e0d26008f80f08023e0f9e008f80fd8023e0402008f80678023e0c32008f843f8023e05e6008f80288023e05d2008f82c98023e01fe0800801fc1b0c007f04ff001fc13ec007f0505001fc140c007f04f9001fc1afc007f07fb001fc1fd4007f092d001fc281c007f00f304e74008e0b16002380228008e0a8a002385508008e0b0a002382878008e1116002380778008e06560023800c8008e0a0a002382818008e0606002380c38008e0dc200238011800fe106a003f801f8023e021e008f83ba8023e063201068044c00dc01130aa10044c171c011305910044c170c011305bf0044c13e40113058b0044c01140113050f0044c173c011300310044c2884011305110044c13fc011304fd0044c128c011305db0044c17540113088b0044c1154011304530044c0cbc011303310044c0a1c011309f70044c1364011304dd0044c137c01130a670044c105c011305450044c1404011305050044c1adc011309bb0044c1704011306e10044c013c01130af90044c2ad4011308350044c038c011308670044c1a4c011306ad0044c175c011307b502c94013e0daa004f83ab81ea2006f058b001bc0cbc006f0331001bc0a1c006f09f7001bc0b9c006f0031001bc1364006f04dd001bc137c006f0045001bc03b4006f050f001bc1444006f0009001bc16d4006f0325001bc13fc006f04fb001bc13e4006f08ad001bc26e4006f07f1001bc16ec006f05bf001bc170c006f0591001bc2134006f09e3001bc174c006f064b001bc03bc006f004d001bc2424006f01e9001bc00dc009f09d10027c26ec009f016d0027c2444009f06b10027c0634009f08bb0027c0bac009f0ab30027c2ad4009f022d0450401360d7a004d836b8237a006f058b001bc0cc4006f04db001bc1374006f0045001bc0024006f05b5001bc22b4006f05bb001bc16fc006f05c3001bc1644006f086f001bc1064006f0113001bc2bec006f0717001bc278c006f04df001bc00c4006f032f001bc03b4006f0511001bc0c94006f0287001bc27dc006f02e7001bc192c006f017d001bc0064006f07b9001bc243c006f05b7001bc1364006f04f9001bc26e4006f050f001bc1fc4006f0167001bc24cc006f01ab001bc13fc006f04d7001bc13ec006f084d001bc174c006f00ef001bc139c006f04fd001bc299c006f0417001bc1514006f01e9001bc18bc006f0087001bc0234006f09d7001bc274c006f0911001bc2be4006f00f3001bc1b0c006f0915001bc2a3c006f00370026c1a140fe500458004801160b6a004581d480116016e00458456801160b8e004582dd801160b22004582e1816fa0067058b0019c0cc4006704d90019c0c3c006700090019c16d4006700190019c13ec006704f90019c143c00670af50019c2bec006705cf0019c00cc008b04190022c1684008b08910022c21bc008b05d10022c1a24008b05850022c1644008b01390022c049c008b07e90022c170c008b05970022c0814008b05bf0022c16ec008b08ad0022c0ec4008b01e10022c05bc008b07cf0022c19bc1165003382c5800ce15f600338287800ce0a2200338018800ce0012003382da800ce00320033827f800ce09fa0033827d800ce09f200338555800ce14360033856f800ce094600338103800ce115a003384dc800ce0b76003382df800ce0b8600338484800ce0b2200338349800ce03be00338426800ce0a1a05d28018c13e4006304a10018c117c1371000982c58002600320009827f8002609fa0009827d800260a0a000982818002609f200098004800c608b600318230800c608ce0031829a800c6120a0031853b800c60672003182c2800c60aba00318288800c60a1e0031820c800c61436003182aa800c601ea00318018800ce12d200338361800ce00660045801b80116020e004581908011602fa0045845b801160d6e0ae8801bc1414006f0503001bc0c64006f0ac50496400d60b1600358198800d6138200358160800d60d6e09788019c0024006709050019c1574006704190019c00c4006709690019c119c006704ff0019c13f40067058b0019c0ce4006705110019c286c006704610019c116c006705850019c29dc0067042f0019c10ac00670a4f0019c0cc4006700190019c04240067010d0019c00940067096f0019c275c006707410019c00cc006b0655001ac1aa4006b0ae9001ac2704006b02c1001ac1adc12f100338004800ce14ee00338482800ce0aba0033820c800ce0062003384b4800ce0d8600338232800ce0cc20033820b800ce0a4a003382c8800ce0b86003382df800ce0b760033827d800ce0a0a00338281800ce09f200338359800ce0ed600338356800ce12ce00338528800ce0b2e0033835f800ce0ff60033844a800ce139e092c8018c0024006304670018c13fc006304fd0018c24140063055d0018c10640063058b0018c0ce4006305110018c286c006304fb0018c13e40063050f0018c1554006300f50018c14d40063042f0018c10ac00630a4f0018c00640063032b0018c078c006305710018c291c006301070018c0424006302210018c0434006300250018c25bc006309d70018c00c40067020d0019c1ccc00670737032a400c60eb2003183b281952005b032b0016c1ce4005b07470106400960a6a0025821480096085600258176800760066001d83a6800d200130a4f0004c162c0013032f0004c0cc4001300190004c13fc001304fd0004c13ec001304f90004c00dc0013097f0004c12fc001304cb0004c1324001300450004c2734001300250004c1064001302ed0004c00c4001304590004c115c001305450004c11c40013046f0004c23b400130a1b0004c0dac001309130004c271400130a1f0004c174c001305910004c1634001305c30004c0284001305bf0004c16ec0013004d0004c013c001309690004c1c2c001301e30004c0074001300c90004c023c001305c10004c0224001300090016c1b3c005b07150016c165c005b0ab10016c08e4005b01470016c2924005b07590016c019c005d) (ReplayFast.packedGroup 3 0x50f0011c173c004700310011c2884004705110011c13fc004704fd0011c128c004705db0011c17540047032f0011c0cc4004702870011c27dc004704d90011c136c004704df0011c135c00470a670011c105c004705450011c13ec004702f50011c022400470afb0011c008c007f0af9001fc24d4007f06d5001fc08b4007f0887001fc1ea4007f097d001fc240c007f0711001fc1d0414d1002381d38008e1542002382e38008e0b22002382e18008e0b7e002382dd8008e09fe0023827d8008e0b16002380228008e0a8a002382c28008e0a1e002384458008e01de002382738008e08aa002382138008e08a6002384fb8008e0032002383418008e0046003f81d1800fe007e008f82eb8023e025a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3190048c2944012307690048c0114012304fb0048c28cc012307270048c26a4012302af0048c0a9c01230af50048c1a04012308010048c2a3c012306830048c1a2c012303070048c1cec0edd008f82808023e0a06008f84d380eba0113017304a1400fe0db6003f80c3800fe0dc20aa28011c00dc004703a70011c13e40047058b0011c01140047) (ReplayFast.packedGroup 0 0x48c1414012305030048c24b40123))))
def a8 : List (Nat × Nat) := [(4,0x15f81e60ce), (14,0x4401200500088038018008), (17,0x3fc1e60ce06482e813a004), (18,0x880140022005), (22,0x2fc07f03d01b80bc021), (24,0xf306703240ca004), (25,0xfc07c03cc1e00e006703241740b0050020009e004), (26,0xff07883381600af), (27,0x1fe0f30670324044004), (31,0x5d01c409e03c01d80bc04601a), (34,0x3cc19c04e), (38,0xff07982ec13a08b), (39,0x1e20d004e8244116088), (68,0x4b00e204d01800b405401d), (71,0xf307403600f0023), (72,0xba010007f83f41e60f006803381980be05802b413808003880ec034012)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x90042c16d4010b04fd0042c299c010b04170042c00dc010b00310042c2884010b05110042c13fc010b004d0042c16ec010b08ad0042c128c010b05db0042c1754010b00230042c0ecc010b03310042c136c010b04dd0042c023c010b07090042c1514010b0aa10042c1614010b088b0042c109c010b032f0042c0a1c010b09f70042c0b9c010b04d90042c137c010b00ed0042c0064010b00850043c0c84010f01910043c060c010f03a30043c1774010f004f0043c1cf4010f07b70043c2be4010f02d30043c1bf4010f06ff0043c1bcc010f0acb0043c0c7c010f08df0043c175c010f0acf0043c0e9c010f012d0043c1a4c010f01ed0043c1a24010f0205043040216006600858004802160b6a008582c58021609fa0085827c80216008a0085853380216082e0085801b80216004600858026802160b7600858456802160766008581988021609b60085826e80216011e00858384802160a1e0085844580216028a0085819780216050e008584fb802160a0e0085828280216010a008783ec8021e10e6008781068021e0746008781d38021e061a00878127814a2010b058b0042c0114010b050f0042c0024010b05b50042c0134010b05bb0042c22b4010b088b0042c00cc010b04fd0042c13e4010b0a670042c105c010b00370042c008c010b03b30042c0514010b05450042c2a84010b05850042c03bc010b05cf0042c00c4010b0a210042c1444010b04ff0042c128c010b05db0042c113c010b04270042c114c010b032f0042c0cc4010b02870042c27dc010b04d90042c137c010b00190042c086c010b02210042c0894010b01070042c0214010f05930043c1fac010f05dd0043c013c010f0af90043c0054010f06af0043c2a3c010f09710043c2254074d0085827f8021600660085826b8021609f6008582c580216008a008582a2802160012008582da80216009a008582dd80216115a00858550802160b0a00858287802161116008580778021609ce008582138021609fa0085827c8021614ce0085820b80216006e00858197802160662008581438021613ee0085826c8021609be0085849a8021615f20085855a8021601e60a8e8026c00cc009b00090026c16d4009b058b0026c13f4009b04f90026c0114009b0a670026c105c009b00370026c00c4009b00230026c0cbc009b03310026c0a1c009b09f70026c0b9c009b04dd0026c136c009b00ed0026c1514009b050f0026c1444009b00190026c0c94009b04fb0026c16fc009b05c30026c1644009b05c70026c2134009b06510026c2904009b09e30026c21bc009b0aa10026c174c009b04190026c192c009b00ef0026c044c009b09690026c2b4c009b07090026c078c009b004d0042c0894010b00850043c2744010f09d70043c2bec010f0af90043c059c010f068300d0402160b7e008582838021609fe008582828021602da0085831680216010e0085804280246121200918488802460d9e00918127814a2009b058b0026c0114009b050f0026c13ec009b04f90026c170c009b05910026c2134009b05d30026c0cbc009b03310026c00cc009b02870026c27dc009b02e70026c0024009b05b50026c13f4009b0a670026c105c009b00370026c00c4009b00ed0026c1444009b03250026c278c009b05c70026c2a84009b064b0026c008c009b086f0026c1064009b09690026c078c009b04db0026c1374009b01130026c1c24009b0ad30026c1514009b0a410026c21cc009b08e90026c2424009b08950483400de084200378292800de115a003782c8800de0b76003782e1816fa0067058b0019c0114006705450019c0024006705b50019c172c006701010019c2a84006705910019c22b4006705c30019c16fc0b750023827c8008e0b16002380228008e0a1e002382e78008e0a8a002382888008e065e002381988008e00320023827f8008e09fa0023826b8008e050e0023826c8008e0062002384fb8008e14420023801b8008e0946002385508008e1116002382ed8008e0b8e002382c28008e01de002382ea8008e0b22002382e18008e0b7e002382dd8008e00460033835e800ce009a0033846f800ce14a20033838e800ce061600338397800ce0e5600338392800ce025e0033857a800ce0b26003382eb800ce00260033841b800ce02ea061a8011c162c004703310011c136c004704dd0011c00dc0047008f0011c2a84004705c70011c1644004705c30011c16fc004705bb0011c13e4004700450011c143c004705cf0011c00c400470a210011c1444004704ff0011c13f4004704a30011c176c004705d50011c1514004705850011c222c004704550011c113c004704530011c1364004703a70011c008c00670a510019c1da40067012f0019c00cc012306b70048c26ec012305c10048c1b84012308670048c0384012302010048c005c012307530048c272c0123052b0048c175c0123031f0048c1a5c012301e100f64005e0b26001783588005e002e009c8019c162c006700450019c143c006700370019c222c006705450019c2a84006705850019c171c006705910019c170c006705bf0019c16ec006700230019c29440067012f0019c0e9c006707690019c03bc0067044f0019c114c006700190019c2bec006700330048c164c012301730048c005c0f41003382c5800ce008a0033857d800ce06620033826d800ce09ba0033801b800ce011e0033838b800ce074e00338550800ce0b8e003382c8800ce0b86003382df800ce0b7600338011800ce14a2003383b4800ce0a1e00338445800ce00960033801f800ce074600338361800ce064e0033827c800ce0b9e00338018800ce144200338288800ce09fe0033827e800ce0946003382ed800ce0baa003382a2800ce0b0a00338213800ce09b20033826b800ce0e8600338048800ce0e060033835d800ce0d7e00328048c29440123012f0048c012c012307690048c0114012300ef0048c13ec012305050048c140c0123092d0048c0c64012300910050c175c014301e10050c18a40a19) (ReplayFast.packedGroup 3 0x858456802161542008582e3802160b22008582e18021609f2008582c580216008a00858287802160b9e008580198021609fa0085853380216082e0085801b80216006200858510802160a220085827f802160946008582ed802160baa00858011802160766008581988021609b60085826e80216011e008583848021611160085822880216084e0085819780216050e008584fb8021609b2008580428021e03b6008780f38021e0bae008781d38021e0e52008781278021e112a0087846f8021e130a008784008021e061a008783888021e0da2008783678021e15ea008782e28021e0b82008783468021e0382008780c882052010b04f90042c162c010b00450042c143c010b05cf0042c00cc010b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4fd0043c299c010f04170043c00dc010f00310043c2884010f05110043c13fc010f04a30043c176c010f05d50043c0cbc010f03310043c0a1c010f09f70043c1364010f04db0043c135c010f05010043c1414010f05d70043c1c94010f08df0043c1bf4010f07110043c0b74010f09790043c030c140d00858004802160b6a00858026802160b76) (ReplayFast.packedGroup 1 0x43c0c24010f00090043c16d4010f004d0043c16ec010f08ad0043c2a84010f05c70043c1644010f04f90043c162c010f00450043c143c010f05cf0043c00cc010f))))
def a9 : List (Nat × Nat) := [(11,0x5f809602b009a03c01780a804801d), (17,0xff0798338192004), (25,0x3cc19c0c8), (27,0x1a70b4e005), (38,0x17e41e60ce), (66,0x3cc19c09d), (67,0xf3077033817607c)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x190022c1d3c008b051b0022c2084008b01550022c0d54008b085b0022c282c008b022f0022c1d04008b071f0121400e60012003982c4800e60f62003984fe800e60622003983fe800e613ee00398190800e609f600398191800e61426003980ca800e600620039811a800e60576003984e5800e6008e0039848080a2a006308bf02c94004e0096001383b48004e03ce001383868004e05ea0013823d8004e0cc20013820b8004e09f20013823f8004e0b9e001382418004e0a86001381958004e0642001380048004e0032001381928004e09fe0013827e8004e09f600138009800c60fe200318018800e613ee00398570800e60ffa003982c4800e60a66003982a6800e60312003980c8800e6030600398026800e60c460039842f800e60c4a00398313800e60c420039820e800e605fe0039821f800e601a6003983f1800e6008a003983e5800e600aa00398510800e614360039831f800e6107e00398345800e60dc600398177800e60bb60039856a800e60b4200398187800e615ee0039801c802160baa008584fe802160ce20085805f8021615ce0085818f8021611ca05d68018c0bd40063047f0018c1fc40063004b0018c1da40063047b0018c1984006305430018c0024006300190018c0c94006302e70018c013400630a550018c00c4010b0a110042c284c010b04ed0042c13bc010b07bd0042c0214010f00230043c101c010f03ff0043c102c010f092f0043c24c40fad00858004802161426008585088021603ce0085838680216097a008580bd8021610be0085809d81002009b02f50026c11fc009b07f10026c012c009b07690026c079c009b070d0026c11ec009b06610026c105c009b04f90026c173c009b05430026c0cac009b03210026c0024009b00190026c0c94009b04ff0026c13f4009b04fb0026c14cc009b054d0026c0624009b01910026c060c009b085f0026c18a4009b06270026c1884009b02ff0026c1f8c009b00450026c2884009b0a1b0026c1904009b05db0026c2b54009b04190026c1684009b00930026c1754009b06fb0026c2244009b07db0026c1664009b0af70026c2b9c009b06710026c0c7c0f85004580048011610a6004581ec80116080e004582c8801160e7a004582e180116144a004582df801160e2a004582dd8216a006304bf0018c0b9c006302f50018c11fc006307f10018c012c006307690018c079c0063047b0018c1984006304170018c150c006303210018c0024006300190018c0c94006304ff0018c13f4006304fb0018c162400630a550018c0cbc006302890018c00c4008b05230022c008c008b04a70022c154c008b08530022c2244008b05910022c1064008b05c30022c106c008b05bf0022c176c008b05bb0022c1754008b0ad90022c163c008b04350022c00cc008b06290022c189c008b06210022c1f0c008b07e30022c216c008b03ff0022c0a94008b06c90022c1bd40b0d00338004800ce0632003380a3800ce05220033851b80e62006301e70018c1c34006303210018c0024006304bd0018c062c0063085f0018c0c64006301470018c0a4400630a170018c28dc0725002382c48008e09060023823f8008e0a460023841f8008e11b6064a8009c079c0027070d0009c11ec002706610009c150c002703210009c0024002704ff0009c13f4002704fb0009c1284002704a30009c21ec00270a1b0009c0c640027054d0009c051c0027013b0009c1064002705890009c0e34002703ab0009c1574002707fd0009c28dc00270a110009c29ac002709f70009c0a2405210009800c8002609fe0009827e8002609f2000982c580026066200098197800260012001382da8004e008a001382888004e0a1e001382a28004e14ce001382e78004e082e001380198004e050e0013826d8004e09ba0013826c8004e13ee0013801b8004e0046001380188004e1442001380268004e0b76001384568004e0946001385508004e1116001381d98004e011e001382ed8004e0b0a001380778004e0e12001382ea8004e010a001385288004e025e001380438004e0642001382998004e0322001380c18004e0746001382ee8004e0e7a001383db8004e05a60013837e8004e0dfe001383818004e0de60013818f8004e11be0013857a8004e0bae001381d38004e0026009183458024603ba07f88043c162c010f00450043c143c010f00090043c16d4010f004d0043c16ec010f08ad0043c222c010f05450043c2a84010f05850043c0214010f0a510043c04bc010f00330043c13f4010f04f90043c299c010f04170043c00dc010f00230043c0ecc010f03310043c136c010f04dd0043c023c010f07090043c0514010f00ef0043c021c012303a70048c1c340fa9008780268021e0b76008780428021e14a20087827c8021e0b16008780228021e0a1e008782e78021e0066008780048021e0b6a0087827e8021e14ce0087820b8021e006e008780188021e1442008782888021e09fe008784568021e0946008782ed8021e0baa008784458021e0046008781d98021e028a008782138021e0b72008782db8021e065e008781988021e050e008784fb8021e09b20087826f8021e0a0e008782828021e010e00918367802460a520091846f8024604a20091838e802460e5e00918392802460f56009184008024615ea009182eb80246145e0091834282a1a010f03090043c162c010f00450043c143c010f00090043c16d4010f004d0043c16ec010f08ad0043c222c010f05450043c2a84010f05850043c0214010f0a510043c04bc010f05c70043c1644010f05c30043c00cc010f04fd0043c13e4010f0a670043c105c010f00370043c008c010f03b30043c0cc4010f04db0043c1374010f008f0043c1c24010f01450043c03bc010f04270043c16e4010f05b70043c0cbc010f02870043c27dc010f04d90043c137c010f00190043c13fc010f05c10043c0b1c010f06df0043c021c012301db0048c1f74012309c90048c0bcc012307ab0048c2614012305690048c1c440f51) (ReplayFast.packedGroup 3 0x3982c4800e6066200398197800e60dda00398004800e60f62003984fe800e60622003983fe800e613ee00398173800e608ea003980cb800e601fa00398192800e60a860039823f800e60a460039824b800e60096003983b4800e603ce00398386800e605ea0039823d800e60cc20039820b800e6090600398190800e6003200398011800e6127600398318800e6094a00398253800e60956003982a9800e610a60039821c800e60866003982c8800e60b86003982df800e60b760039801c8011615d2004580c28011607b20045850b80116008a004781ff8011e1422004781488011e054a0047842d8011e01ba004780d58011e01a2004780ce8011e05fe004783548024a008b00090022c285c008b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xdb0013c293c004f04550013c1094004f05890013c1ff4004f09f70013c0b9c004f03310013c0cbc004f06ed0013c125c004f07690013c0bd4004f04830013c13ec004f03a30013c285c004f02910013c0a94004f08010013c280c004f07510013c2374004f06590013c009c008b02e90022c2124008b026d0115400e600260039825d800e610ba) (ReplayFast.packedGroup 1 0x4f0aa10013c171c004f05910013c170c004f05bf0013c16ec004f00090013c2844004f004b0013c20cc004f))))
def a10 : List (Nat × Nat) := [(4,0x1e60ce), (9,0x1e60ba04001fc0de05c02d812807601d), (17,0x7203501980c805b027013004400a), (19,0x21c0f3077038417407a02d813809603e01d80b804601d), (24,0x2fc02b00d803b017809804800e), (25,0xf3077034019407f032817c0b604e), (28,0x1e60ba04001fc0de05c02d80ec04401d)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5580f3801560e1a0055823d801560cc20055820b801560906005582a18015606420055800c8015609fe0055827e8015615a6005584b580156143600558514801560b120055852a80156096a005580c58015602f6005582ea801560bba005583fe801561526005585098015613ee005581448015600aa0085821580216085e0085853b802160a4a0085801b80216142e0085839e802160b22008582da80216105a00858148802160b86008584b7802160632008582df80216004a0085804f8021603ea0085810980216041e00858047802160de60085837b80216010a009182eb802461516009180e4802460d2601f08047c1cf4011f0a130047c1e3c011f0a2b0047c175c011f02bb0047c1a4c011f009702c94015600120055823d801560cc20055827c8015608fe005585508015614860055852a801560b12005583fe8015613ee005581448015605ce005584488015608320055827f8015609fa00558514801560bba0055850980156065e005582ea80156143600558487801560b6e005580f3801560e1a0055820b8015609060055819580156003200558192801560a060055802a8023e143e008f82da8023e115a008f82dd8023e0b7e008f84888023e0b86008f850b8023e0e7a008f82c88023e105a008f81488023e0ca2008f850c8023e0632008f846d8023e08da008f83198023e010a008f83c78023e1456008f82eb8023e0576008f83498023e121a008f83578023e010e008f82cf8023e054a008f848a8023e133e008f80288023e0d0a008f806e8023e01d6008f810f8023e0402008f80318023e0d6a008f81078023e03e2008f80628023e039601c68043c04a4010f06890043c147c010f020500f6402160de60085837d802160bae008582cf802160d2600858094802160d120085828f80216040a01ec802ac002400ab047b002ac198400ab04f9002ac11fc00ab0aa1002ac290c00ab0a55002ac162400ab07fd002ac27dc00ab0289002ac224400ab0419002ac13fc00ab04fd002ac28a400ab05dd002ac284c00ab07b1002ac0cbc00ab05d5002ac079c00ab0417002ac120c00ab0a99002ac02f400ab058f002ac164400ab0435002ac10e400ab08db002ac170c00ab013d002ac16fc00ab05c1002ac29c400ab05bb002ac285c00ab0a7f002ac0a4400ab0319002ac021400ab06fd002ac1bcc00ab06fb002ac19ac00ab05d7002ac167c00ab0693002a402160632008582dd8021609060085853f802160012008584488021608320085827f8021609fa00858514802160bba00858509802160baa008585508021603ce0085800c8021609f2008583c7802161456008582eb80216057600858349802160b26008583578021600aa008582cf8021615da0085815280216005e0085832d8021601b2099c802ac04a400ab00bb00f64013608f6004d833080136082e004d8241801360012004d81d3801360b2e004d84848013607d2004d819b801360b22004d82df801360b8e004d82dd801361122004d8456801360832004d82da8013615a6004d850f80136153205888025c13e40097047f0025c173c009705430025c0cac009704ff0025c13f40097032d0025c1c6c009707090025c1c14009706950025c0114009700390025c154c00970a210025c012c009b04a30026c0eac009b03b10026c176c009b0ae70026c1754009b07c504fe4012e0656004b827c8012e08fe004b82e78012e0e36004b80228012e0072004b80048012e1426004b834a8012e065a004b81908012e0a02004b82828012e0fe2004b80238012e0b32004b815c8012e05a2004b8397814ba00730705001cc1c240073032d001cc140400730503001cc224400730069001cc10640073059f001cc27f400730a8b001cc0ad40073029904d34004e0096001383868004e09f20013823f8004e0b9e001381958004e0642001380048004e0a02001382828004e00260039818b800e6025600398097800e6026200398013800e60072004d8022801361426004d8023801360596004d83798013613fa004d82cc8013605b6004d8448801360e3a004d8397801360b3e004d81588013609c208a48023c13e4008f047f0023c173c008f04830023c150c008f00090023c13fc008f04fd0023c175c008f040b0023c259c008f033f0023c1754008f0a210023c1064008f05db0023c2244008f055d0023c0624008f05c70023c234c008f05910023c287c008f05c30023c16d4008f05bf0023c16ec1159004580048011609f60045827c8011615ba004585748011614b20045850780116080e004584698011615aa0a20801cc11ec00730661001cc105c00730483001cc11fc00730543001cc0c8400730009001cc006400730325001cc140400730505001cc0c8c00730183001cc05ec00730185001cc162400730a55001cc148c007307fd001cc27dc007302e7001cc008c007304a5001cc129c00730853001cc0ffc0073040b001cc0f6400730591001cc1ef4007306f5001cc170c007302bd001cc0b6c007305bf001cc0f240073070f001cc16ec007306a9001cc26c400730ad9001cc067400730a7f001cc163c007301a503c24009e0ed2002785508009e1066002781d88009e0b32002780708009e0596002783de8009e075a0027818f8009e057a002781d08009e0d5208bc8009c012c002707690009c079c0027070d0009c0bd4002704f90009c11fc002705cf0009c120c002705430009c0c84002700090009c0064002704ff0009c13f4002700130013c2174004f04970013c12ec004f05890013c0cc4004f032f0013c1ec4004f07fd0013c1bb4004f09fd0013c27dc004f03110013c0b9c004f04750013c03ec004f01790013c00e4004f04a10013c2a84004f08330013c2884004f05c70013c036c004f01590013c0804004f05db0013c1644004f07e30013c1754004f05c30013c0eac004f05bf0013c2844004f05bb0013c009c008b01850022c0eb4008b06fb0022c2b9c008b07810022c1f0c008b034b0022c0c7c008b0aed0022c15cc02ed) (ReplayFast.packedGroup 3 0x93850a8024e06aa0093804980286063200a1809d802860122059e8049c11ec012706610049c105c012708530049c1644012705c30049c16fc012705bb0049c2b64012704670049c0024012700190049c023c0127059f0049c0244012702a50049c21d40127001b0049c1a140fe5001b84118006e003605188048c1b2c0123027d0048c14b4012304e104fe4023e0252008f83448146a010b04a90042c129c010b01e70042c0024010b00190042c1c04010b06f30042c1bec010b0a710042c175c010b059f0042c0d54010b06930042c07c4010b013b0042c04a4010b06890042c08140a350055819580156009a005580098015600120055827c8015608fe0055855080156148600558448801560832))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6610049c105c012708530049c1644012705c30049c16fc012704ab0049c12a4012704a70049c079c012703290049c1a4c012701f10049c07ec012700930050c0c14014307530050c1cf4014305930050c0f6401430081004d4024e03ce009382548024e094e009381948024e0d26009380f88024e040a009380fc8024e0012009385098024e14e2) (ReplayFast.packedGroup 0 0x49c11ec0127))))
def a11 : List (Nat × Nat) := [(9,0x7982e810007f037816c07601d), (13,0x55400f804401e004), (19,0xf306e01f009803e01d808c03a01a), (28,0x69b07983c410207f), (34,0xdda0fe07983c00e006f), (35,0x3f01e607f03e01bc0b6022), (37,0x1e609c04081fc0de05b), (38,0x1fc0f305d01bc0b603a), (42,0x34d83cc17408003f81bc0c805b), (66,0x1dacdde10107983c413a08003f81940b603b), (67,0x7e02000fa07a03601840bc05b02c0140078011), (71,0xb002000fa06102f016c0a0011), (72,0x8003a41c20de068033c13a060), (73,0x37784001e60f1077027410007f03e81940b603b)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x53003cc2b4c00f30589003cc1ff400f308db02c74014e06560053827c8014e08fe005382e78014e0012005385218014e0b0a0053822d8014e0906005382e38014e0b22005382e18014e0b7e005382dd8014e115a005382da8014e143e0053803c8014e008a005382cc8014e0d26005381948014e0096005382a98014e03ce005382a18014e06420053800c8014e064a0053827d8014e0832005382ae8014e11a6005380828014e0a66005382a68014e10ba005380c48014e0322005383228014e0b820053839e8014e14e2005384b78014e010a005380948014e011e005383448014e02a2005381028014e0c4e005380f68014e00a60093818f8024e02ee0093828c8024e000609aa8042c16ec010b08ad0042c16d4010b00090042c29c4010b096f0042c284c010b04830042c287c010b045b0042c135c010b070d0042c13e4010b047f0042c173c010b00190042c1684010b06cb0042c1bec010b06710042c2294010b029f0042c0ac4010b05770042c0aec010b031d0042c0c54010b065b0042c164c010b00510042c1abc010b07770042c1df4010b05190042c000c0c0d007982a9801e60a8600798004801e609fe0079827e801e60306007980bd801e611a60079850d801e60832055c8014c0cac0053004d0014c011c005306930014c0ca4005300330014c171c005305910014c170c005305bf0014c16ec0053004b0014c004c00530a510014c154c005301e70014c1c340053047b0014c1984005305430014c0024005300190014c13fc005304fd0014c114c005304550014c128c005300d50014c286c005300e30014c037c005300e10014c0564005301b30014c0804005304190014c157400530029003cc0c8c00f30183003cc061400f3050d003cc162400f30a6b003cc0e8c00f30585003cc0cbc00f307fd003cc11bc00f309f7003cc08cc00f30055003cc0e8400f306d9003cc09b400f30743003cc09dc00f30a71003cc0c7c00f3034b003cc1a0c033900558354821fa0053004b0014c13e40053047f0014c173c0053032b0014c0024005300190014c011400530029002ac1c0400ab06fb002ac29c400ab03ab002ac0d2c00ab013b0047400a606560029827c800a608fe002982e7800a6008a002982a1800a609fe0029827e800a60aa600298251800a6143600298227800a608a600298349800a6065200298025800a60b8e002982c8800a60b86002982df800a603ce00298386800a6064200298004800a600aa00298014801e6063e0079815d801e603da007982c9801e602520079804d801e60b4200798357801e60f02034a8014c002400530a130014c11440053044f0014c114c005307c10014c0b54005302d10014c0e8c0053031d0014c09ac005303050014c1d5c005307530014c02a40053098d0014c16f40053034b0014c00a400f1005580048015606560055827c8015608fe005582e780156008a00558509801560a860055827f8015609fa005582a98015609460055850d801560832005582ae801560652005580258015608f600558330801560b320055853580156025a005580c88015603da005581d180156063e07c08023c00cc008f05c70023c1644008f05c30023c16fc008f05bb0023c0cac008f004d0023c012c008f00130023c2944008f05530023c079c008f070d0023c13e4008f047f0023c173c008f047b0023c1984008f05430023c0024008f00190023c13fc008f04fd0023c1404008f05050023c011c00ab0729002ac0154010b04530042c1154010b04a30042c286c010b04190042c1574010b00850049c0114012706f30049c272c012707f50049c0b6c012705930049c0c7c012702b90049c0c5c012706ad0049c27f4012705990049c29ac012700d50049c2934012700ef0049c184c0127001501a5402160e520085819580216064200858004802160a020085827d802160a0a0085827c802160306008580c2802160b1200858535802160746008583fe8021611b20085815080216142e008582778021609d60085827b8021605b600858148802160e060085837a802160632008581558021611560252802ac011c00ab0729002ac154c00ab04f9002ac11fc00ab05cf002ac150c00ab032b002ac002400ab0325002ac140400ab0505002ac290c00ab0599002ac236400ab02a1002ac0ae400ab02db002ac011400ab0ae1002ac060c00ab017b002ac0b9c0045004b827c8012e08fe004b82e78012e0656004b80048012e065a004b838d8012e0e0a004b834a8012e00960055802280156008e005583fa801560ff60055815c8015607560055852181662008f03b10023400ce09f20033823f800ce0b9e00338195800ce00660055838d80156007200448019c2a840067032b0019c0134006701e70019c0024006700190019c004c006700550019c1294006704a70019c12a4006703870019c021400670ae90019c060c006701850019c0f6400670a170019c00cc012703290049c1a4c012701f10049c081c0127019d0049c0c14012706830049c29c406a900338004800ce08f600338330800ce09f20033823f800ce14860033852a800ce0b12003383fe800ce13ee00338144800ce070e00338119800ce065600338190800ce0a020033827d800ce0a0a00338023800ce0e520033846c800ce054200338277800ce05b6003380198024e0522009383818024e0dea009381558024e115602528042c11ec010b06610042c105c010b08530042c1644010b05c30042c16fc010b05bb0042c2b64010b08910042c1064010b041b0042c150c010b04ff0042c13f4010b049f0042c176c010b05d50042c119c010b00090042c13e4010b047f0042c2a84010b0a430042c0c84010b00190042c1404010b05050042c0c8c010b0a130042c0214012700930050c011c014307290050c272c014307f50050c1fec014302db0050c164c014302b90050c167c014303170050c27f401430a550050c28740143013b0050c2934014305330050c1a6c014303550050c1a240143051b0050c05440ab5) (ReplayFast.packedGroup 3 0x338173800ce05120033831e800ce052200338225800ce089a0033853e800ce063200338066800ce01ba003380ac800ce040200338023800ce12de003380198013606ea004b837981e3a0067070d0019c0ca4006706950019c1a4c006701ed0019c0c5c00650047811781e9200670a7d0019c11240067044b0019c0024006700190019c00a40067036d0019c1bec006705770019c29e4006706850031400a60636002983448052a0027032b0009c0024002704f90009c11fc002704830009c0134002700330009c154c002705c70009c1644002705c30009c16fc002705bb0009c012c002700130014c2944005300470014c00a400a70a430029c22b400a705850029c16d400a7045b0029c287c00a7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3382a1800ce065600338190800ce001200338192800ce09fe0033827e800ce15a6003384b5800ce1436003382c4800ce09460033825a800ce0972003380c5800ce02f600338197800ce0f62003383fe800ce115a003382e0800ce008a003384fe800ce0b96003384fb800ce0b6a0033850b800ce14260033822d800ce101a0033846d800ce08da) (ReplayFast.packedGroup 1 0x3382e3800ce0b22003382e1800ce0b7e003382dd800ce0b2e00338386800ce0aa6003382a8800ce09f600338009800ce0b3a))))
def a12 : List (Nat × Nat) := [(9,0xf305d01fc0de05b), (20,0x58010006102f01600a0011), (25,0xe0669a07982e80fe06f), (35,0x3c419e0cd050024411c08b), (37,0x3f41e20d0067833415e070), (42,0x12c03e81c405a023)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9fd003ac0ad400eb02b7003ac1ab400eb069b003ac102400eb069f003ac142400eb01d5003ac075c00eb00750042c01ec010b05410042c10c40a31006382318018e0cc20063820b8018e0e1a006382548018e094a0063822f8018e07b20063839e8018e0012006385098018e0656006380318021613fa0085803c802160812008580df80216041e008581138021603a6008580e880216023e0085834f8021607fe0085837d8287200f306f7051c4018e09f6006384138018e0b22006382e18018e0b7e006383868018e0952006382538018e07b20063839e8018e0012006385098018e0096006382058018e0d26006380f88018e0452006380fd8018e0ad6006380df8018e038a006382048018e07c20063837b8018e14be0063839f8018e0f82006382de8018e144a0063815d8018e05fe006382c98018e0d3608648029c00cc00a708910029c106400a700830029c2a8400a700130029c150c00a703210029c002400a700190029c13fc00a704fd0029c13ec00a704f90029c162400a7032f0029c1ec400a707fd0029c27f400a709f70029c0c4400a702890029c2a4400a700530031c174c00c705550031c213400c7091d0031c242c00c709210031c164400c70a1b0031c29d400c704890031c170c00c704b50031c12e400c7017b0031c0f5400c705bf0031c0fec00c70a170031c16ec00c70a130031c00e400c708ad0031c0a4400c7004b0031c16d400c703190031c2a6c00c709670031c287c00c700470031c1a4c00c701f10031c163c00c70a7f0031c07e400c702050031c10d400c704370031c24e400c700290031c0e5c00c702a501fc4014e0012005382c48014e0ffa005380198014e0106005383d88014e13fa005381888014e1522005383868014e13ee005381448014e065e005384488014e0832005385508014e09f6005380098014e0b3a005382a18014e0656005381908014e00320053827f8014e09fa005384068014e0922005382478014e0202005382c88014e0b86005382df8014e0b76005384568014e0b6a005385308014e08ce0053853b8014e14360053850b8014e0972005380bd8014e008a005385098014e0072005381488014e041e0053854d8014e0426005380238014e004a03328019c13ec006700130019c1674006704f90019c171c006705910019c165c006700330029c106400a7055d0029c174400a700530031c060c00c705890031c245c00c7080d02c24014e09020053820c8014e0aba005384828014e0b8e005382c88014e0b86005382df8014e0b76005383868014e0aa6005385108014e0aa2005382a18014e0656005381908014e00120053800c8014e09fe0053827e8014e09f2005380228014e1426005380298018e00c60079826b801e60b9600798406801e60b1200798082801e60a66007982a6801e60312007980c8801e60bb6007982e0801e60baa0079850b801e60e7a007984e1801e60bae007980ee801e60d260079803c802160f82008583db80216063e008582758021605760085818e802160b26008580428024e0b460093852f8024e0b7a0093834d8024e0126009582b580256038a00958246802560b8a0095839f802560ec20095813c80256136e0095817e8025604c6009582c18025605260095854d8025612560095853f80256000e00958305802560c1200958017802560e9600768049c1a6c012703250049c1404012702190049c086c012702290049c22f4012701f10049c22b4012706470049c06f4012705b50049c01b4012708570049c287c012705410049c00140a31008581958021609f200858193802160242008580df80216041e00858113802160c3e008580e780216119e0085817880216060e008582e2802160e7e0538803cc120400f3032b003cc002400f30019003cc1c0c00f30ae1003cc1bdc00f306fb003cc011c00f305a3003cc168400f30a7f003cc06fc00f30acd003cc088c041d006382a98018e14420063820c8018e0aba006381958018e008a006380298018e0e1a006382e38018e0b22006382e18018e0b7e006382a88018e0cc2006382a18018e0642006380048018e09fe0063827e8018e13fa006382cc8018e14d6006382a68018e0312006380c88018e0bb6006382e08018e0baa0063850b8018e1386006382eb8018e03ba006383498018e00c60079837e801e615c20079837b801e60df600798335801e60b46007982d0801e60b26007980df801e60266007980ba801e6041e00798114807b200c705d70031c0cac00c709c30031c1cf400c70a130031c16ec00c707c10031c1edc00c70a390031c0c7c00c7031d0031c0adc00c704e10031c168c00c705bd0031c06fc00c7069f0031c083c00c702270031c08a400c701cf0031c07b400c7011f0031c0c5c00c701370031c168400c70a510031c1b2c0561005380048014e1426005382408014e0b8e005382c88014e0b86005382df8014e0b76005382a88014e0cc2005382a18014e0656005381908014e09fe0053827e8014e0a02005382828014e0652005383798014e1396005382c98014e0d5a005380268014e063e0053815c8014e13fa005382cc8014e14d6005382998014e10ba005380c48014e0322005382ed8014e0b82005382ea8014e142e0053839e8014e0f6e0053851c8014e063a0053815b8014e09c6005383bf8014e0b46005382de8014e037e0053834d8014e00a60063816d8018e062e00638031801e605d20079800a801e611420a7e8031c1a7c00c705c70031c164400c705c30031c16fc00c705930031c1a6c00c705990031c154c00c705510031c006400c703250031c140400c7061b0031c185400c708bd0031c025400c701d10031c191c00c7006d00dd4014e0b820053839e8014e0b7e005384e58014e0b26005383798014e0b76005380048014e0032005383878014e0e3a005383948014e144a005384958014e14a20053817f8014e14fe005383bc8014e013e09428026c1bcc009b00090026c284c009b05010026c1414009b02d10026c1cbc0a5d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x338516800ce10fa0033803c800ce0ca20033817e800ce056e003384fb800ce0812003382c8800ce077600338131800ce0d3e0033834d800ce0b8a0033803d800ce0382003380ea814220027032b0009c0c84002700090009c13ec002704f90009c004c006700330029c224400a704190029c106c00a700530031c153400c701910031c060c00c70ad50031c291c00c703d90031c284c00c700390031c119c00c7045f0031c118c00c704a50031c129c00c704ab0031c247400c703e90031c198400c705d30031c105c00c708270031c164400c705c30031c16fc00c705bb0031c2b6400c70063003ac077400eb0209003ac102c00eb06f3003ac272c00eb004b003ac1edc00eb0a1d003ac164c00eb) (ReplayFast.packedGroup 2 0xa700190029c032c00a706110029c1e9c00a70015053f400ce001200338509800ce061e0033826b800ce09fe0033822f800ce08c600338252800ce094e00338255800ce0aa6003381ec800ce0cc20033801c800ce142e00338367800ce107a0033839e800ce082e0033813c800ce0792))))
def a13 : List (Nat × Nat) := [(9,0x7982e80fe06f), (25,0x7983c41dc0c905d81fc0ca02e), (38,0x1fa0f307883b81d8070), (41,0x17402520f306602d8120076036017009a04a01f00dc05a026), (60,0x1f20f1077033c1920b0)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8ad004ac2a64012b05b5050f4024e0012009382818024e0656009381908024e0a0a009383ba8024e0552009381518024e15360093818c8024e00ea009382c48024e11c2009380428024e0ffa009384fb8024e05ce009383d88024e13fa009381888024e065e009382568024e008a009380298024e0032009381928024e09fe0093827e8024e09f60093827c8024e02fe0093850d8024e0832009382d08024e1122009382ae8024e0e32009382e38024e0b96009384698024e1242009382c88024e101a009382e18024e0b2e009382e88024e0b7e009382418024e0046009382dd8024e0cba0093822a8024e0cea009380288024e0296009380aa8024e02b2009383f98024e0f460093800f8024e07420093851880d2a010b00090042c01d4010b05890042c1ff4010b09f70042c0b9c010b07b10042c0cbc010b00450042c0c84010b00190042c1414010b05030042c119c010b04590042c1294010b04a70042c154c010b01010042c2244010b05910042c1064010b05c30042c16fc010b05bb0042c2b64010b05190042c10d4010b04370042c0214012703d90049c0614012700ab0049c25a4012700a30049c1dd4012708e10049c0ffc012703190049c0aa4012705970049c1c64012703990049c1cec0127019d0049c19d4012701ab032b402160012008582c4802160ffa008584fb8021606420085818180216142e008580428024e081a009380098024e10fa009381388024e0d9e00938397820ea010b00090042c285c010b03030042c2474010b04fb0042c13e4010b05890042c119c010b07b10042c1164010b01010042c1644010b05c30042c16fc010b05bb0042c2b64010b08710042c174c010b05530042c2244010b04190042c127c010b09fd0042c1ff4010b09f70042c0a24010b02e70042c0c44010b032f0042c12b4010b03210042c1414010b05030042c0cac010b07750042c2384010b06c30042c22d4010b01930042c028c010b03190042c165c010b08b70042c19ac010b03990042c065c010b03ff0042c1cec010b00510042c1c04010b06bf0042c0f24010b04750042c09ec010b040b0042c1ab4010b02ff0431401d6008a00758190801d600a600758004801d60a0a00758281801d603060075856b801d6030e007583ba801d60a7a00758151801d600ea0085822c8021608be008582318021607b2008581ff802160cc200858361802160e320085820b80216116e00858328802160dfe008583808021615c20085835f802160b220085813d8021611be008583358021608160085817f802160b2e008581e4802160d26008583548021610ca008580d7815b200eb0533003ac002400eb0503003ac011400eb0183003ac0c8400eb0505003ac014c00eb0ad7003ac1dd400eb053d003ac178c00eb05a5003ac0a3400eb028f003ac0aa400eb02a3003ac2a5c00eb0a9b003ac061c00eb0181003ac05f400eb085d003ac041400eb0019003ac13fc00eb04fd003ac288400eb0a1b003ac1fb400eb0419003ac168400eb05d5003ac224400eb05c7003ac164400eb05c3003ac16fc00eb05c1003ac16ec00eb06c3003ac22dc00eb06ff003ac2b8400eb06c1003ac1afc00eb08df003ac19ac00eb05a3003ac175c00eb0597003ac164c00eb0693003ac1aa400eb0171003ac27cc00eb05e9003ac16c400eb05fd003ac17e400eb00750042c0d84100100758380801d60dfe0075833f801d609fe0075827e801d614360075820c801d61122007582e3801d60b2200758192801d60a0e0075833a801d614ca007582f3801d60bea007582d5801d60bda007582f7801d60be20075822a801d6089a00758373801d60dd600758321802e2008b03210022c014c008b00090022c0064008b04ff0022c13f4008b04fb0022c1414008b05030022c13e4008b0045003ac2b7400eb0ae9003ac283c00eb0407003ac177400eb0a59003ac0cac00eb0775003ac288400eb0a29003ac234c00eb0319003ac0a8c00eb02a9003ac142c00eb0419003ac14cc00eb0401003ac0e6c00eb05df003ac19d400eb0063003ac055400eb007b003ac0f6c00eb06c3003ac22dc00eb032d003ac1afc00eb08d5003ac01d4010b05d70042c023c0ba1007b827f801ee09fa007b80c6801ee031e05da803ac006400eb032d003ac1b0400eb08b102074018e0012006382818018e0656006382828018e0eea006381518018e0802006381548018e07360063833a8018e15d2006382e38018e0b220063829e8018e0632006382ee8018e080e0063827c8018e09f6006385078018e15ba006382838018e11ae006381f18018e0d8a0063845b8018e0cfe006385328018e0a62006381788017a00a704fb0029c13e400a7059d0029c11fc0b9d0033826b800ce0306003380c8800ce03120033842e800ce0a6600338004800ce020a00338009800ce0612003382a1800ce065600338190800ce003200338192800ce0a0e0033827f800ce09f600338282800ce1426003380198014e15a60053820c8014e1122005382ae8014e0aa2005382e38014e0b32005384828014e0b22005382e18014e1292005382df8014e0b82005384358014e0b760053850b8014e0d9e0053839e8014e0bc60053813d8014e04f20053843e8014e00f2005382d28014e05fe005383dd8014e05fa005384fb8014e15c2005382d38014e05c6005381428014e04c6005381308014e0982005383e08014e0f6e005382d48014e0526005382e28014e0b7a0053818f8014e13ea0053818e8014e1536005383858014e0d36005381948014e0e4a005383e98014e129e005382f58014e05060053818b8014e0b5a005381798014e0be6005382fb8014e0bf6005382d78014e0b66005380298018e06e6006381ab8018e075e006383258018e002a061c8029c1a6c00a706a50029c1c2c00a700090029c0c9400a705010029c141400a705030029c13e400a707090029c070400a700530031c01ec00c7044f0031c01b400c706490031c191c00c70a430031c06ec00c7047f0031c26540bc9) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5b5002ac22b400ab0aa1002ac0eac00ab03b1002ac0154015705cb0055c19d4015701570055c11b4029500a1800480286076600a184b48028606ee00a1820c80286112200a182ae802860b8e00a182c8802860b8600a182df802860b7600a181a08028611a600a18456802860b6a0a1e804dc002401370a17004dc0c0c0137087d004dc09c4013706cf004dc1cbc1075009380298024e010a009385108024e00ea009382c48024e065e009382568024e008a0093827f8024e09fa009384cc8024e012a009380bf8024e030a009380498026e0bb6009b82ec81752012b0999004ac0024012b05c1004ac0f54012b0911004ac0d9c012b03a3004ac170c012b0661004ac16ec012b0591004ac105c012b) (ReplayFast.packedGroup 2 0xab8004802ae0b1200ab83fe802ae13ee00ab8173802ae0f6200ab84fe802ae062200ab8197802ae003200ab827d802ae09f200ab8241802ae084600ab823e802ae090200ab8446802ae06da00ab853c802ae14a600ab84cf802ae124200ab833a802ae02b2014a802ac006400ab0801002ac287c00ab))))
def a14 : List (Nat × Nat) := [(25,0x1e60f106481fc0de04f), (34,0x7983c00e006f), (41,0xdd80f3), (42,0x5d02aa83f01e60e0064027810007102f011c05a012), (49,0x4781fe0f307803b80e000e), (58,0x7983c00de04f), (61,0xe8471707981bc09e02f), (66,0x7983c00de065), (73,0x7983c015c06f), (74,0xe383cc15c02e), (77,0xf307702ec15e08b), (80,0x7f03cc0fc04e), (85,0x1e60e005d0278100066032017809c03c01d80a8026004)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x518028801c6081a00718050801c60556007181f5801c60bb200718510801c60baa0071803d801c607ba0071850b801c60e7a007180388020604f60081803a8020615c2008184a280206057607c0803ac27f400eb0009003ac00dc00eb0a13003ac0c8400eb04fd003ac13e400eb04bf003ac0a2400eb08c90149401c60766007184b4801c6083200718448801c60b8e007182c8801c60b86007182df801c60b7600718456801c60b6a0071850f801c6001200718029801c6081a00718510801c60142007182ec801c60baa0071803d801c607ba0071850b801c60e7600718299801c6008a007184fe801c6006e00718509801c6064600718190801c600320071827e801c609f20071837e801c60e26007183e0801c6125600718275801c60576007181ad801c60526007181e6801c60d5e00718464801c6124a007181718146200a300130028c011400a309fd0028c00dc00a303230028c0c8400a300090028c006400a305050028c140c00a307750028c1adc00a30a9b0028c14f400a302e10028c0c3400a307110028c1b1400a306c30028c28ac00a3031f0028c13dc00a302bb0028c1e9400a300510038c14cc00e300610038c198400e304170038c01d400e304ab0038c0fa400e303e10038c0f6400e303c90038c0d5400e308530038c22fc00e306b10038c164400e300710040c2494010305c30040c1464010305bf0040c16ec15b100758299801d6002600758022801d600a60075800c801d6064a0075827f801d609fa0075803a802060b8e008182c8802060b86008182cb802060b8a008182df802060b82008182dd802060b26008180c68020614e6008180c78020614fe0081835880206010200858462802160b420085834480216124a0085832580216102e0824803ac14cc00eb0013003ac011400eb0019003ac13fc00eb04fd003ac224400eb0aa1003ac106400eb059f003ac29cc00eb0675003ac170400eb03d1003ac244400eb03cf003ac0efc00eb034f003ac170c00eb05bb003ac1abc00eb0591003ac22b400eb0925003ac040400eb05b5003ac287c00eb0a49003ac146400eb0067003ac000c005d0061827f8018609fa006182a88018608c6006181ea801861122006185398106200a300370028c002400a305030028c004c00a303210028c141400a307750028c2a6c00a3053d0028c27f400a303230028c1adc00a302e10028c1c4400a30a2b0028c13dc00a307a50028c0aec00a304eb0028c0c7c00a306c30028c0c3400a300450028c0c4400a300190028c13ec00a304f90028c162400a3032f0028c1ff400a304ad0028c2a4400a300550028c19d400a300510030c11ec00c304630030c11e400c308190030c0f1400c303fd0030c294c00c302050030c1ab400c306910030c12e40afd005182c48014600aa0051833a80146012a00518004801460ffa005184fb8014605ce0051800f8014613fa00518188801461522005181978014600a60051827f8014609fa0051802880186081600618555801860bae006181e58018606b200618510801860832006182ea801860d5a0061835880186010200618448801860aba006182ed801860b960061848f80186101a006182a58018601b2099e802ac002400ab07fd002ac27dc00ab02e7002ac167c00ab0acf002ac224400ab08db02e5401460b120051804a801460012005183fe8014613ee0051817380146003e005184fe8014606220051854880146065e0051800c801460cea005183488014600a2005582c980156069a005582df801560d1a005582b3801560b86005580808164200a302e70028c13fc00a300810028c014400ab08a9002ac0bcc0455001f84118007e003e0ac68028c020400a306910028c19d400a306930028c0bdc00a300190028c0c9400a308c50028c018400a300b10028c037400a301550028c199400a300d10028c221400a304390028c07840c790045801b80116064200458282801160a060045853b80116068200458361801160d6e08b6801bc0c84006f0009001bc13fc006f04fb001bc1414006f0503001bc0114006f0075001bc1624006f07b1001bc1ff4006f09fd001bc27dc006f0311001bc024c006f0303001bc285c006f009b001bc004c006f00a1001bc1dd4006f06c3001bc22d4006f0319001bc0a8c006f08b7001bc19ac006f0701001bc1afc006f027b001bc0bfc006f0051001bc10ac006f0429001bc107c006f042f001bc1194006f0535001bc1474006f033b001bc1484006f0335001bc0cfc006f0661001bc19d4006f06ad001bc1aa4006f0171001bc105c006f0987001bc025c006f0037002ac2a4c00ab009f002ac16d400ab0a7104c74014600ea00518190801460012005182c4801460ffa005184fb8014601260051804d80146002600518050801460a0a00518281801460d860051845b801460d7e00518196801460eea005181518014606320051850b80146116a005180428014605ce005183d88014613fa0051818880146065e00518256801460032005181928014609f60051802a801460b22005182e380146020200518448801461542005180418014608ae005184068014611b60051823680146083200518548801460c7a005182c7801460c96005184b38014603c20051848a8014609760051802882b0a00ab0321002ac002400ab0093002ac285c00ab0075002ac162400ab07fd002ac27dc00ab009b002ac004c00ab00a1002ac1b0c00ab0303002ac141400ab0503002ac22dc00ab0701002ac09ec00ab02ff002ac1afc00ab032d002ac19ac00ab0775002ac0a8c00ab0319002ac22d400ab0085002ac0b9c00ab07b1002ac27f400ab0311002ac0cbc00ab04ad002ac011400ab0325002ac13fc00ab04fd002ac170c00ab0597002ac16fc00ab05bb002ac164c00ab06ad002ac02ac00ab0801002ac0154016f073b005bc1464016f08db005bc10d4016f0437005bc172c016f0891005bc1064016f059f005bc286c016f0967005bc19d4016f093f005bc12ec016f053f005bc014410c5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa3d004bc29c4012f0093004bc150c012f0189004bc0644012f03d9004bc0e8c012f03bf004bc0d3c012f064b004bc1abc0eed009380298024e081a009382ec8024e07ba009385108024e0baa007a8042c0c8c010b02bb0042c1d4c05a100818184802060a0e0081827f8020609f6008182828020612b20081857e8020611fa0081836b828f200e300090038c00dc00e30a130038c0c8c00e303210038c13ec00e305050038c140c00e304f90038c285c00e3073d0038c026c00e306cf0038c27dc00e30ae10038c26fc00e308b70038c1f0400e302ab0038c13ac0525005184fe8014605ee0051800480146006e00518509801460646005181908014600a60051827f8014609f60051827c801460026) (ReplayFast.packedGroup 2 0x10309990040c0c24010302f70040c0024010300370040c284c010303210040c0064010303250040c141c010304ff0040c13ec010305050040c27dc01030ae10040c0b8c010307fd0040c1624010305330040c0214010309590040c0204012f08fd004bc0c34012f0711004bc0bcc012f))))
def a15 : List (Nat × Nat) := [(15,0x1e6090017807c01e00a), (27,0x3cc1e006f), (34,0x7981f80de005), (40,0xfc07983801900ba037817803e012), (42,0x38e0f307003200c0012), (48,0xf305701bc0aa04f), (56,0x79838019a0bb05782780de05e), (58,0x3cc1bc0c8047022c0de04f), (64,0x1fc0f306682ec15c08a037817803e012), (66,0x2000f1077034019a0ad), (73,0x1fc0f305701f80de04f)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x518173801460136005184cc80146012a005180c58014600a2005f820c8017e1122005f82ae8017e0aa6005f82e38017e0b96005f84698017e123e005f82c88017e0c96005f82e18017e071a005f82df8017e146e005f81288017e112a005f82dd8017e130a005f84b28017e1526005f82dc8017e008e005f81378017e0e9e005f82db8017e1432005f81d08017e1136005f80088159200a303210028c004c00a300090028c1ff400a309f70028c026c00a300950028c015400a307050028c0cbc00a303090028c27f400a303110028c00ec00a300190028c13fc00a304fd0028c29d400a304a10028c116400a303990028c040400a302510028c1b3400a308950028c164400a309650028c15a400a30a930028c1efc00a302ff0028c0c2c00a307250028c1d3c00a306b10028c219400a309670028c055c00a3013500a6400f60642003d8004800f609fe003d827e800f609f6003d827c800f60a9a003d82c4800f60142003d8197800f60f62003d83fe800f600aa003d8009800f60276003d8247800f613ee003d804d800f60ba6003d82e8800f6012a003d848e800f614ea0418801dc0c8400770009001dc141400770503001dc00ec007b0319001ec1534007b0589001ec1ec4007b0055001ec050c007b07750050400ee05ee003b801b800ee0642003b8282800ee0a06003b8028800ee0076003d801e8017e0d6e005f835e822da007b0037001ec0024007b07b1001ec1624007b0033001ec2174007b04d7001ec284c007b0321001ec13fc007b04fb001ec13e4007b02ab001ec024c007b0a17001ec026c007b09f7001ec1394007b02850149400ee00a2003b801b800ee0012003b83d8800ee0b12003b8019800ee008a003b8299800ee061e003b817b800ee0032003b827c800ee00de003b801e800ee07d6003b8202800ee082a003b81d9800ee12d2003b839d800ee0cea003b820c800ee1122003b82e3800ee0b0a003b82c8800ee1486003b8428800ee0b86003b80aa800ee0b7e003b802f800ee105e003b82dd800ee00760061828c80186115a006182da8287a007b0009001ec0c84007b0037001ec135c007b030f001ec1ec4007b0589001ec00cc007b006f001ec0204007b0753001ec01e4007b04ff001ec13f4007b0505001ec140c007b0775001ec1adc007b08b7001ec2a6c007b0a15001ec0c34007b06c5001ec1b0c007b0a6d001ec0adc007b0061001ec00f400f70597003dc0fa400f703d1003dc164400f70a73003dc171c00f7041904484018600a60061827f8018609fa006181ff801860b420061853980f5a007b0061001ec1984007b0417001ec14cc007b02f7001ec0024007b0037001ec284c007b0323001ec0c84007b0019001ec13ec007b04f9001ec19d4007b007b001ec1664007b05c9001ec2874007b0891001ec242c007b0591001ec1064007b05c3001ec1714007b0967001ec1704007b06a5001ec1a4c007b0691001ec1a74007b0997001ec252c007b003d02e9401ee0cea007b8299801ee05ee007b8004801ee09fe007b827e801ee09f2007b822f801ee00f6009782c88025e0b8e009784488025e15420097820c8025e1486009785398025e12ce009785458025e079e009781a78025e076e009783498025e0d22009783738025e007a009783508252a00f70053003dc117c00f70a21003dc006400f705c3003dc171400f705bf003dc170400f705bd003dc01ec012f069d004bc1a94012f05d5004bc175c012f0693004bc1a44012f0851004bc056c0d690081800480206006e00818509802060646008181908020609fe00818282802060a06008180408025e0d6e0097845b8025e0e22009780e68025e063e09f48040c2174010305330040c0bdc010300370040c0024010300190040c13e4010303eb0040c1014010304150040c0ecc010309690040c024c010303cd0040c1cec010306750040c1a44010304190040c1cf4010308910040c161401030a430040c05d4010301330040c15bc010307e70040c0e0401030a6f01ad401be006e006f8004801be0f62006f82c4801be0066006f8187801be1426006f8190801be0032006f827c801be0de6006f84e5801be00de008181f580206080a008181d98020612d20081804980206079a0081839d802060cea0081820c802060e7a008183db802060d5a008184488020600f20081815b802060b0a0081820980206077a00818521802060d320081808f802060d360081834f8202200df03210037c00dc00df03230037c013400df031f0037c272c00df06f30037c0ca400df00090037c1ec400df05890037c217400df05330037c135c00df05070037c140400df04fb0037c141400df05030037c22dc00df070f0037c1c4400df06c50037c1b0c00df02db0037c285400df00610037c0c5c00df09a90037c0adc00df06610037c29c400df05790037c105c00df06f10037c020400df00970037c164400df05c30037c16fc00df05c10037c165400df05c50037c164c00df05bd0037c01b400df006f045f4025e0012009783d88025e0b12009781908025e006e009783798025e0a0a009782818025e116e009783618025e00c2009783308025e082e009783888025e09f60097826b8025e0652009782808025e0e1e0097816d8025e1352009785388025e062e009781918025e009a0097818f8025e13960097842e8025e0a660097827f8025e09fa009782e38025e0b92009784298025e11220097820c8025e0b3e009785398025e0cea009781df8025e0fce034e8040c165c010303e70040c0f04010303530040c1644010306750040c1f9c0b910051801b801460646005181908014613fa005180408014600a20097815c80132010300370040c0c84010305050040c140c01030081004bc1adc012f06bd045b4020605ee008184fe8020600e200818184802060a0e0081827d802060a0a0081827c802060556008180408025e00ea009782688025e09a608fc803ac002400eb09fd003ac0a2400eb0037003ac284c00eb0321003ac01d40521) (ReplayFast.packedGroup 3 0x6181ff8018615a605a0802fc064400bf0189002fc14cc00bf0013002fc0c2400bf0543002fc006400bf005f0030c224400c304190030c291c00c309670030c0f2400c303870030c0d5400c3013503ed4017e00a6005f800c8017e09fe005f827e8017e0aa6005f82e38017e1442005f82c88017e0bb6005f82e18017e1292005f82ea8017e0b7e005f82eb8017e0b76005f82de8017e14a2005f853f8017e0d36005f809a8199a00ab03d9002ac170400ab0ad3002ac170c00ab0419002ac164400ab055d048d40146002600518184801460a86005184fe8014606220051801d80146006e005181908014600120051800c80146064a005182c480146065e005183fe8014600aa005184fb801460e0a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x51819180146064200518029801460026005181848014600a2005f80c88017e00aa005f850b8017e0e7a005f804d8017e0096005f841e8017e0d9e005f80388017e04f2005f84fb8017e15c2005f844a8017e098e005f82608017e0996005f81308017e1456005f82758017e09ee005f81498017e12fa005f854d8017e04b6005f81798017e00be) (ReplayFast.packedGroup 0 0x5184fe80146007a0051801d8014600120051801b801461426))))
def a16 : List (Nat × Nat) := [(29,0xf307001bc03e012), (30,0x1fc0f307001bc0be012), (40,0x3f81e60e006401fc0de012), (42,0x1fc0f305701bc09e02e), (58,0x1e60de064023811606f)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9af0007c003c0c01000b800c8002e0d0a000b8005800f6076a003d835780012001706850005c1c1c0017054f0005c0024001709f70005c1ff4001705890005c0064001703250005c1a84001700050005c0f14001703350005c0f24001703cb0005c0df40017064d0005c1a5412c5000584ae800160a2a0005804f80262000703950001c0e440007038f0001c0d240007039d0001c0de40007070b0001c1abc0007095d0001c1a540007068703c54000600120001801b80006001a0001837d800060a0a00018281800060f6600018190800060142000181d98000612d2000180498000608320001818180006142e0001839e800061122000182e3800060b22000182e1800060b7e000182dd80006115a000182da80006143e0001801e8000604f60001813c800060002000381cf8000e0d920af08000c0024000300370000c1bec000305050000c140c000307b30000c284c000300a10000c024c000309290000c0d6c000302fd0000c0c84000307b70000c0c74000309690000c1064000308910000c1cf4000305d90000c17540003054d0000c14cc0003040d0000c0114000306850000c000c000305cb0000c00ec000300790000c0adc000300670000c01f4000304130000c0ef4000308d70000c1a7c000306a10000c0f94000300770000c098c0003000102c74000e00120003801b8000e0df6000382828000e0a06000383d98000e1426000380508000e0126000384948000e06b6000383428000e05fa0003817f8000e12d20003820c8000e1122000382e38000e0b22000382e18000e0646000383e08000e063e0003850b8000e0bb2000382ea8000e0a9a000382998000e081a000380228000e0642000381878000e13fa000380428000e0572000382798000e09ee000381e68000e082a000383598000e0d5e000380018001600ce0005803e80016013e0005846b800160132000581f28001612ba000580088001600160005812f8001600ea0005826a8001607160005828c80016077a0005854d800160cc60005812980016000a005184d680146048e05948001c0d6c000706850001c0ecc000709690001c1064000708910001c171c000705910001c170c000705bf0001c16ec000708ad0001c16d4000700a10001c0064000708290001c26ac000703bd0001c000c00a3026102c7400f60012003d801b800f6001a003d837d800f60a0a003d8281800f60f66003d81d9800f612d2003d820c800f61122003d82e3800f60b22003d82e1800f60b7e003d82dd800f6115a003d82da800f6143e003d8190800f61426003d8050800f60126003d83db800f60646003d83e0800f60bb2003d82ea800f60a9a003d8299800f6081a003d8022800f6061a003d8389800f60e7e003d838a800f60d9e003d8495800f607ca003d81cf800f607d6003d81ad800f60d0a003d846b800f600ce003d8072800f60076003d8187800f61052003d84fe800f6077a003d8042800f60572003d852f800f6079a003d820a800f60826003d8356800f60d5e003d834b800f60dce06b4801dc25a400770419001dc224400770019001dc172c00770585001dc0adc007703bd001dc1a841101000d801b800360642000d80048003609fe000d827e800360a0a000d8281800360076000d8006800f60656003d8463800f60d6e003d845b800f6008a003d81cc800f6072e003d81c6800f61002003d8361800f60cc2003d848a800f60b76003d81c9800f6082e003d82df800f60b86003d82c8800f60b8e003d854c800f61122003d82c4800f614e604188006c00ec001b00090006c00dc001b0a130006c0c8c001b03210006c0064001b04f90006c00f4001b04d70006c0c3c001b07b10006c1624001b05330006c2174001b00330006c024c001b00450006c1014001b03b30006c25a4001b039f0006c0c0c001b0a170006c1cf4001b04190006c1c54001b00790006c09e4001b08910006c09ec001b04130006c171c001b05850006c1644001b0a430006c170c001b05bf0006c16ec001b08ad0006c16d4001b0a1f0006c0144001b09f70006c2b84001b058d0006c1304001b0a2b0006c003400bf095b002fc00540799000d818f800360766000d84b4800360832000d8448800360b8e000d82c8800360b86000d82df800360b76000d8456800360b6a000d80048003609f2000d8521800360d32000d8509800360032000d84e58003604e6000d84ed80036082a000d856680036001a005f80998185a00a300090028c13e400a303b30028c290c00a303210028c285c00a300370028c1cf400a303030028c1c5400a3027b0028c006400a3066b0028c133c00a303cd0028c005400a3035b0028c1c7c0f490015834c800560d120015800a801460d5e005185668014602a20514801ec00f400a3003b0028c00dc00a303210028c002400a300190028c27f400a30051002fc011400bf00a1002fc101400bf03b3002fc25a400bf039f002fc041400bf0533002fc024c00bf0419002fc28dc00bf0715002fc0c0c00bf073d002fc224400bf027b002fc09e400bf05c7002fc172c00bf02fd002fc164400bf05c3002fc16fc00bf05bb002fc22b400bf05b5002fc287c00bf005f0030c018400df02e70037c12fc00df00750037c19ac00df04d50037c146400df0a9b0037c0f3400df00470037c096c00df035b0037c0bc400df06890037c000c00df05ff04d54018600120061801b801861426006181908018609fe0061857080186010a0944802fc0ecc00bf0969002fc106400bf0891002fc171c00bf0591002fc170c00bf05bf002fc16ec00bf08ad002fc16d400bf0037002fc002400bf0a13002fc0c8c00bf00a1002fc024c00bf004b002fc105400bf0691002fc0c0c00bf0715002fc28dc00bf0321002fc1cf400bf0279002fc14cc00bf0045002fc006400bf0309002fc225400bf009b002fc252400bf038b002fc27dc00bf0ae1002fc1d3c00bf0135002fc130400bf0261002fc28ac00bf051b002fc0ef400bf04f7002fc054400bf069b002fc25f4124d) (ReplayFast.packedGroup 3 0x3813d8000e04f2000383fe8000e137e000381318000e04c20003817f8000e05fa000384948000e0b12000382998000e0a9a0003842e8000e0066000380c48000e13fa000384f78000e06220003815c8000e09d6000382798000e0526000383e48000e1536000381588000e05ae0003814d8000e0d02000381858000e0dae000380018003e143e000f80058003e001e003d822a800f6074a003d81bd800f6071a003d838382aba001f05b50007c243c001f08ad0007c1784001f09190007c0044001f07830007c1abc001f009f004c4002e0696000b850c8002e121e05b68001c27dc000702e30001c000c001707070005c002c001f0ac70007c0d34001f03510007c0d14001f03470007c010c001f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x385098000e0646000381908000e00320003827e8000e06060003850b8000e0e7a000383e08000e0f6e0003804d8000e107a000383678000e063e0003818e8000e13ee) (ReplayFast.packedGroup 0 0x380008000e0026000382a18000e006e000380068000e0df60003818d8000e0012))))
def a17 : List (Nat × Nat) := [(0,0x7981f80de012), (1,0x7982bc0de012), (2,0x2aa02b011406c02800f006002d015008002200e), (5,0x5550798240024010), (6,0x7983800de012), (10,0x3c81840ae05002680b402200e), (29,0x15502200fe07983c41d207e024008002200e)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x74f002ac054c1171005181ba8014606ce005180018014606ee0051844680146109a005182c8801460b2e005183868014606e20051838d8014600120051850b801460106005182138014609020051827c80146090600518522801460b320051800080146003200518280801460a0a005183de8014605b60051847580146063e00518185801460e5e005181b28014604f6005183548014605fe005180d080146036609a08022c020c008b00090022c109c008b04810022c13e4008b04830022c2914008b05990022c29f4008b03190022c04fc008b036d0022c0a741411004381b38010e0006004381bb8010e111a004384268010e0b22004380098010e0b2e004383868010e001a004381b88010e0e36004380048010e142e0043853e8010e089a004382258010e00020043800c8010e03ba004385528010e043e004380d98010e1346004384748010e10b20043818c8010e06c2004381b28010e0e86064e8009c0034002703670009c000c002703770009c002400270a170009c22340027084d0009c1644002700830009c109c002704810009c13e4002704830009c2914002705990009c29f4002703090009c026c002709490009c27dc002700130021c00dc008703750021c00cc008703190021c04fc008701490021c0db4008703610021c284400870a090021c24dc008704e90149400de0f9a0037827981f4a006703710019c1c6c006704810019c13ec006704f90019c120c006705d10019c10640067036f0019c0004006700190019c26d40067022505714004e00120013850b8004e0a0e001382818004e06d2001381318004e12ae0013833b809fa001b03670006c000c001b03770006c0024001b0a170006c2234001b084d0006c1644001b00830006c109c001b04810006c13e4001b04830006c2914001b05990006c0dbc001b04ff0006c13f4001b0a3f0006c1754001b04fb0006c1744001b04190006c29f4001b044d0006c1124001b00010006c0c8c001b0a130006c1cf4001b004b0006c1f04001b00850006c0dd4001b04eb0006c13dc001b08b30006c1e94001b03430006c270c001b000d0009c09ec002702790009c0bf40027000f0009c026c002709f70009c26fc002702630009c0984002702930009c0da4002703630009c0c640027070b0009c1a9400270ae30009c0874018d000f817f8003e06ee000f80048003e084e000f82408003e09f2000f82418003e148a000f80418003e0b0a000f81878003e111a000f84268003e0b22000f82258003e0002000f827f8003e09fa000f82cb8003e114e000f83868003e03ba000f825f8003e128e000f84648003e063202928006c170c001b05bf0006c16ec001b04270006c1c54001b06cf0006c196c001b05970006c1a14001b01490006c077413c9000382828000e0a0600038361822da000304ff0000c13f4000304fb0000c1414000305030000c13e4000303210000c00dc000300010001c120c000704810001c0dbc000705d10001c1064000700030006c1624001b0a730006c2b4c001b03670006c1adc001b06c3045b4000e0002000382408000e09f60003827c8000e0906000382e88000e0832000381b78000e0642000380048000e09fe0003827e8000e065e000383fe8000e13ee00038001800360026000d853a80036013603668001c00040007036f0001c120c000704fb0001c13e4000704810001c0024000701f70001c294c000704bd0001c12e40007088d0001c2134000705910001c170c000705bf0001c16ec000705d10001c10640007044d0001c109c0007044b0001c00dc000703210001c1414000705030001c0ddc000707750001c028c000708c70001c1adc000708b70001c2384000703190001c0db40007065b0001c0c34000705970001c0334000706750001c037410ed0001801b80006001200018006800060df600018001800061332000180008003e0b12000f83d88003e0ffa000f804a8003e001e003384fe800ce13ee00338175800ce10f2003383c0800ce05ce0033803a800ce0b1e0033800f800ce054a003381c682452000300030000c0004006700090019c00dc0067000d0019c1bec006705050019c140c006707b30019c064400a9000f80018003e0002000f82a18003e006e000f80068003e0df6000f80048003e0f62000f804a8003e13fa000f80c58003e0f02000f801e8003e0b22000f82e18003e0b7e000f82dd8003e14fe000f81908003e006e000f80048003e1426000f80068003e0df6000f83d88003e13fa000f80428003e0002000f82a18003e0006000f804a8003e0316000f801e8003e0b22000f82e18003e0b7e000f82c98003e0ffa000f81978003e001e003382dd800ce115a003382da800ce143e0033805e800ce0f02003384fb800ce13320033818d800ce06460033800c800ce09f200338576800ce006609aa801ec13fc007b04fd001ec171c007b0101001ec2244007b0459001ec286c083100338057800ce00ce00338001800ce012a00338346800ce0012003383fe800ce13ee00338173800ce000200338056800ce0f6200338197800ce001e003384cc800ce002600338184800ce006e00338006800ce0df60033818d800ce142600338191800ce0a0e0033827f800ce09fa00338282800ce09f200338456800ce15da003382da800ce143e0033828c800ce11b60033821b800ce0872003382e5800ce015200338448800ce05fe0033820c800ce11fa0033853a800ce05e600338128800ce00ca03988007c000c001f00010007c150c001f00370007c0034001f06fb0007c0c6c001f00090007c284c001f03230007c0c84001f04ff0007c13f4001f04f90007c1284001f04a30007c2a84001f03a30007c286c001f05510007c171c001f01910007c02b4001f04190007c1984001f05910007c1624001f055d0007c170c001f032f0007c1ec4001f07fd0007c29ac001f05bf0007c172c001f09f70007c0214001f07810007c16ec001f05930007c0d2c001f06b10007c20d4001f0aed0007c02bc0a95) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x10006c000c001b03770006c0034002703710009c1c6c002700130028c0c3400a3070f0028c1cfc00a307150028c1b3c00a303690028c196c00a305970028c052400a300430028c2a9400a3021f05714010e0106004380048010e084e004382408010e09f2004382418010e148a004382cc8010e0a02004382828010e06ea0043816e8010e09e602da8009c0d9c002700030009c0ddc0027000d0009c0dc40027071b0009c22340027084d0009c1644002700830009c0024002704270009c1204002704f90009c120c00270a450009c1664002700190009c004c008705970021c010c00a303750028c011400a30051002ac0c5c00ab02a1002ac0a7400ab035f002ac0db400ab0769002ac1f8c00ab) (ReplayFast.packedGroup 2 0x4e111a001384268004e0b22001382cb8004e00120013850b8004e0a0a001384d28004e1342001380ee8004e0ffe001381bb8004e116a03608006c0d9c001b088d0006c2134001b05910006c170c001b05bf0006c16ec001b04810006c13ec001b04f90006c120c001b05d10006c1064001b036f0006c1134001b04270006c112c001b))))
def a18 : List (Nat × Nat) := [(0,0x1e606f), (1,0x10007f83cc1dc0af), (6,0x2000f3077013c05c013), (7,0x1fc0f307703401940ba05602ac11c08003e813c078013), (9,0x9d03cc1dc0be05d02c015e08b03e80f0054013), (25,0x7983c00fe07d02f00dc05a013), (27,0x10007e83cc19a0bb), (30,0x67307983200d4066), (33,0x10007982f00f8013), (34,0x4001fa0f303f817c09e013)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5c30022c16fc008b05bb0022c29f4008b04270022c0004008b08df0022c20ec008b0ae10022c0bfc008b06810022c1e4c008b03070022c02c4008b00e90022c2b94008b035f0022c1d9c008b068b035a400ce00120033835e800ce0a760033846f82b82005f000d0017c004c005f03430017c1a34005f03030017c2ad4005f088d0017c2134005f05910017c170c005f05bf0017c16ec005f00090017c109c005f04810017c13e4005f04830017c2914005f00830017c1614005f00010017c0064005f07010017c1c44005f072f0017c14ec005f00430017c0ddc005f06950017c00cc005f07630017c0d8c005f00070017c1d4c005f03710017c058c005f019f0017c06ac005f01a50017c06cc005f002f0022c0144008b068b0022c165c008b0ae501af400ce060600338446800ce109a003382c8800ce0002003381b2800ce001e003382cb800ce10d2003380718212a002700830009c0024002704270009c1204002704f90009c120c00270a450009c166400270a7d0009c0bb4002700130019c0dd4006700210019c28ec006707010019c1cbc00850021827a8008609ee07bc8009c002400270a7d0009c109c0027088d0009c2134002705910009c170c002705bf0009c16ec002708ad0009c16d4002709830009c0d94002706b30009c008400270a710009c004c06bd002180048008614fa0021821380086111a00218426800860b22002182e1800860b7e002182dd80086115a002182da800861306002181b280086060600218000800860032002183ab80086001e002181b88008610d2002180d9826d2002700090009c288c00270a0b0009c0bb400270a7d0009c0904002702430009c29bc002702e50009c0ba400270a9f0009c0d74002707ad01b14003e0e22000f839782bf2001b088d0006c2134001b05910006c29f4001b044b0006c111c001b00090006c0d9c001b0a170006c003c001b08b30006c004c001b01a90006c0034004303430010c1d0400430a5d0010c29bc00430a3b0010c0d7c0043035d0010c0ba4004306e3002d4003606ce000d844680036109a000d82c8800360012000d800680086058a002181bb80086001e0021800980086036600218028800860b2e0021836780086008a002181618008610860021850b8008614fa0021802a800860a4e00218010800ce0066005f81b08017e06d2005f812c8017e04ae005f81258017e04a209f6802ac0d9c00ab088d002ac213400ab0591002ac002400ab000d002ac0b1400ab0377002ac003c00ab0013002ac06cc00ab0051002ac165c00ab06cf002ac0b0c00ab0371002ac011400ab06a9002ac069400ab01ab002ac170c00ab05bf002ac16ec00ab0427002ac006400ab0779002ac2b9406bd0051822680146089600518184801460e1a0aa48022c0d9c008b088d0022c2134008b05910022c1134008b044b0022c0d94008b09490022c20f4008b070d05524004e001e001381b38004e0012001380068004e058a001381bb8004e0586001381b88004e0e36001382138004e111a001384268004e0b22001382e18004e0b7e001382dd8004e115a001382da8004e09020013827c8004e0906001385228004e0106001382c28004e06de0013827f8004e09fa0013851f8004e14fa0013800c8004e09f6001380288004e06ca001384c18004e0686001383bd8004e1592001380b28294a001f03670007c0024001f000d0007c0b14001f03770007c0b0c001f03710007c1c6c001f0a170007c109c001f04810007c13e4001f04830007c2914001f00830007c1614001f030f0007c2234001f084d0007c1644001f05990007c13ec001f05d10007c1064001f036f0007c0004001f00190007c13fc001f04fd0007c1404001f05030007c0dd4001f00130007c0114001f00430007c00dc001f067b0007c0c2c001f07270007c165c001f03650007c1c34001f06a90007c003c00ab0373002ac23bc00ab031d002ac27c400ab019f002ac089400ab01b3002ac082c00ab09a3002ac268400ab01e5002ac0bfc00ab0a1b002ac1dc400ab01c301b44003e0012000f81b38003e001a000f81618003e06e2000f81ba8003e0026000f80218003e0e4e000f81b28003e0d52000f84468003e109a000f82c88003e0106000f82138003e0902000f827c8003e0906000f85228003e0b32000f801b8003e0b2e000f81628003e06ee000f80228003e0e36000f82c28003e0002000f800c8003e02be000f800780156044a019e8009c0d9c002700090009c0034002702c50009c0ddc002702c30009c0dc40027071b0009c22340027084d0009c1644002704810009c13ec002704f90009c120c002705d10009c1064002704270009c2914002700830009c1614002700010009c0064002706fd0009c1bfc00270ae10009c1d7c002706f50009c237c00270a8b0009c0db4002705970009c048c0027015f0009c04fc0027000f0009c088c002702250009c25040027074d00cf4003e06ce000f80048003e001a000f81628003e06ee000f83868003e0586000f81b88003e0e36000f81b78003e0902000f82418003e09f6000f827c8003e0f8e000f84d18003e03ca0a528006c0024001b03670006c285c001b088d0006c2134001b05910006c1204001b04fb0006c13e4001b04830006c1744001b04190006c109c001b0a450006c020c001b05850006c0004001b00190006c0034001f032d0007c1bf4001f07010007c2b84001f027b0007c21f4001f066b0007c0bfc001f05970007c0d94001f06ad0007c003c002703750009c1bcc002706bf0009c1d7c002703710009c0ddc00270a8b0009c1aa40027070d0009c057c002709a10009c06cc033d000f84468003e109a000f82c88003e0b2e000f81b28003e0d5a000f817f8003e0012000f80418003e084e000f82408003e09f2000f82418003e148a000f82cc8003e15c2000f81448003e0e02000f837e8003e065a000f850b8003e0026000f80d98003e00a2000f85098003e0d6e000e8028c000400a300190028c1aac06e1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5b81b78016e09fe005b827e8016e147e005b82ea8016e0e56005b80198016e00aa005b801b8016e0086005b84e18011200ab06fd002ac237c15c100458006801160066004581bb801160dbe00458009801160686004583468011606060045855a80116084e0045844680116109a004582c8801160b86004582df801160b7600458456801160b6a004582408011609f60045827c801160906004582e8801160832004581b780116083e0045800080116008a00558368801560d9a005581b4801560cb6005580a4801560d0a005584a882b8a008b000d0022c00cc008b03770022c1b7c008b03090022c00bc008b00130022c0d0c008b068d0022c0c0c008b0ab50022c2234008b084d0022c1644008b) (ReplayFast.packedGroup 2 0x2fc003400bf06e1002fc004c00bf0343002fc1a3400bf0303002fc2ad400bf036f002fc120400bf0483002fc000400bf04fb002fc13e400bf0377002fc014400bf01dd002fc038c00bf021f002fc144c00bf00a7002fc029400bf04b1002fc023414a5005b80418016e0012005b82138016e0902005b827c8016e0906005b85228016e0b32))))
def a19 : List (Nat × Nat) := [(6,0x79813c05c013), (7,0xf305d82c415c0ac), (9,0x79824405e013), (16,0x7e83cc19a08d), (23,0x7982c409e013), (25,0xff07982f017604f), (34,0x3cc1780bb04001f409e013), (40,0x13a03f81f4076013), (42,0x8083cc1780bb), (45,0xf305d82b409e013), (47,0x3f81e608003e813c076013)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x550020c0064008302f30020c0a04008307db0020c09ec008303170020c04d4008308430020c28240809002f8283800be0a0a002f8128814a2001b00190006c1e0c001b00af0006c0104001b06af0006c0004001b05070006c140c001b03030006c2664001b08c30006c1714001b05390006c09fc001b02f10006c0bf4001b04c70006c15f4001b07950006c163c001b07350006c1b74001b08c10006c0e7c001b024901c04001e00020007800c8001e111a000784268001e0b22000780068001e0606000780098001e06860007855a8001e0d1a00078003800be06ca002f801780116008a005f836b8017e06be005b8345827aa008b00830022c0024008b04270022c1204008b04f90022c120c008b0a450022c1664008b00010022c2234008b084d0022c1644008b000d0022c0c0c008b00130022c2ad4008b00070022c0d94008b002f0022c00dc008b03750022c0dbc008b04ff0022c13f4008b0a3f0022c1754008b00330022c270c00890055837f80152006f0037002dc1c9400a9002f8181800be0b2e002f8434800be01c6084a8003c2234000f084d0003c1644000f00830003c0024000f04270003c1204000f04f90003c120c000f0a450003c1664000f05010003c1414000f005b0003c165c000f00070017c0dd4005f02bd0017c00bc00bf07270297400be111a002f8426800be0b22002f802d800be0b2e002f8003800be06ea002f84e5800be06e2002f8006800be0606002f8009800be156a002f81a1800be0012002f8213800be0902002f827c800be0906002f8522800be0106002f82c2800be0032002f837a800be0d7e002f81b6800be06ee002f83448239a000f000d0003c1b84000f002f0003c004c000f03430003c1a34000f03030003c2ad4000f00090003c109c000f04810003c13e4000f04830003c2914000f00830003c1614000f030f0003c13ec000f05d10003c1064000f036f0003c0004000f00190003c13f4000f03290003c1a4c000f005f0003c0184000f067f0003c0cb4000f0ae10003c1aec000f06c10003c1adc000f036d0003c2a2c000f03710003c2b7c000f06890003c2b44000f015f0003c048c000f01b50003c06c4000f01a70003c0c64000f01030003c0504000f0a010003c1834000f06b50003c0294000f09df0003c0d84000f07e10003c0b94000f00070032c1b9c00cb02fd0032c0d7400cb02490032c09940771005f81948017e09f2005f81b78017e0902005f827f8017e09fa005f82418017e147e005f82ea8017e1386005e8030c003400c306e10030c004c00c303430030c1a3400c303030030c2ad400c3088d0030c213400c305910030c170c00c305bf0030c16ec00c304810030c13ec00c304f90030c120c00c305d10030c106400c3036f0030c112400c304270030c112c00c300010030c002400c304ff0030c13f400c3053b0030c1f9400c306c50030c196c00c303690030c1a1400c309b30030c02c400c300a70030c029400c3008d0030c01cc1435) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x70f0008c0154002300090008c14ec002307310008c1654002300070008c1dac002306af0008c0044008300190020c1e0c0083009f0020c15d4008305bf0020c16ec008308ad0020c16d400830a1f0020c0034008305c10020c1cbc0083071d0020c0c24008305630020c019c0083068b0020c0c04008305070020c1414008305030020c0d04008305d90020c1754008300410022c2594008b02ff0022c0274008b0045002fc14a400bf006d002fc233400bf08d7002fc27dc00bf03bd002fc171400bf0261013f4011600120045850b80116073e004580178011613ee0045812c8011604b60045842180116098e02788020c1c94008304150020c002400830a170020c1cbc0083071d0020c1c3c0083) (ReplayFast.packedGroup 2 0x4181808010600020041800c801060a0e004182828010612ca004182948010605fe004184fb80106013a0041817d8010600da004182de8010604c2004181338010604d2004184ab8010610220041818e8010605ca00418161801060b8a00418045801060e16004183748010608220041834a81ad2002305c30008c19ec0023))))
def a20 : List (Nat × Nat) := [(3,0x3cc09e013), (6,0x32415501fc0f305f02e006a02f016807402200e), (8,0xc900f305e82ec0fc04f016807402200e), (23,0x1e60be05d82bc13e08b), (27,0x7e83cc19a0bb), (32,0x1920bf014009603f01e60cf05f02ec1700b0057826811c07f01e00e806a030016808002200c), (42,0x4041e60bb), (45,0x4e014006002d00e804c02200e)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1418 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1418 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1418 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1418 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1418 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1418 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1418 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1418 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1418 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1418 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1418 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1418 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1418 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1418 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1418 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1418 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1418 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1418 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1418 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1418 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1418 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1418 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1418 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1418 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1418 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1418 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1418 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1418 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1418 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1418 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1418 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1418 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1418 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1418 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1418 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1418 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1418 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1418 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1418 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1418 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1418 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1418 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1418 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1418 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1418 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1418 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1418 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1418 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1418 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1418 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1418 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1418 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1418 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1418 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 30, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1418 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<3486) : outRef i%2≠0 → outRef i/2<1418 ∧ newAt (outRef i/2)=i := by
  by_cases he0_27 : i<1728
  · by_cases he0_13 : i<832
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
            · have h := routePg12 ⟨i-768,by omega⟩
              rw [show 768+(i-768)=i by omega] at h
              exact h
    · by_cases he13_20 : i<1280
      · by_cases he13_16 : i<1024
        · by_cases he13_14 : i<896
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
      · by_cases he20_23 : i<1472
        · by_cases he20_21 : i<1344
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
  · by_cases he27_41 : i<2624
    · by_cases he27_34 : i<2176
      · by_cases he27_30 : i<1920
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
            · have h := routePg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
      · by_cases he34_37 : i<2368
        · by_cases he34_35 : i<2240
          · have h := routePg34 ⟨i-2176,by omega⟩
            rw [show 2176+(i-2176)=i by omega] at h
            exact h
          · by_cases he35_36 : i<2304
            · have h := routePg35 ⟨i-2240,by omega⟩
              rw [show 2240+(i-2240)=i by omega] at h
              exact h
            · have h := routePg36 ⟨i-2304,by omega⟩
              rw [show 2304+(i-2304)=i by omega] at h
              exact h
        · by_cases he37_39 : i<2496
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
            · have h := routePg40 ⟨i-2560,by omega⟩
              rw [show 2560+(i-2560)=i by omega] at h
              exact h
    · by_cases he41_48 : i<3072
      · by_cases he41_44 : i<2816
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
            · have h := routePg47 ⟨i-3008,by omega⟩
              rw [show 3008+(i-3008)=i by omega] at h
              exact h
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<3486 → wantedMask (newAt (0+i.val))=get4 s21 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<3486 → wantedMask (newAt (64+i.val))=get4 s21 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<3486 → wantedMask (newAt (128+i.val))=get4 s21 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<3486 → wantedMask (newAt (192+i.val))=get4 s21 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<3486 → wantedMask (newAt (256+i.val))=get4 s21 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<3486 → wantedMask (newAt (320+i.val))=get4 s21 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<3486 → wantedMask (newAt (384+i.val))=get4 s21 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<3486 → wantedMask (newAt (448+i.val))=get4 s21 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<3486 → wantedMask (newAt (512+i.val))=get4 s21 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<3486 → wantedMask (newAt (576+i.val))=get4 s21 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<3486 → wantedMask (newAt (640+i.val))=get4 s21 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<3486 → wantedMask (newAt (704+i.val))=get4 s21 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<3486 → wantedMask (newAt (768+i.val))=get4 s21 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<3486 → wantedMask (newAt (832+i.val))=get4 s21 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<3486 → wantedMask (newAt (896+i.val))=get4 s21 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<3486 → wantedMask (newAt (960+i.val))=get4 s21 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<3486 → wantedMask (newAt (1024+i.val))=get4 s21 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<3486 → wantedMask (newAt (1088+i.val))=get4 s21 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<3486 → wantedMask (newAt (1152+i.val))=get4 s21 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<3486 → wantedMask (newAt (1216+i.val))=get4 s21 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<3486 → wantedMask (newAt (1280+i.val))=get4 s21 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<3486 → wantedMask (newAt (1344+i.val))=get4 s21 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 10, newAt (1408+i.val)<3486 → wantedMask (newAt (1408+i.val))=get4 s21 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1418) : newAt i<3486 → wantedMask (newAt i)=get4 s21 i := by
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
