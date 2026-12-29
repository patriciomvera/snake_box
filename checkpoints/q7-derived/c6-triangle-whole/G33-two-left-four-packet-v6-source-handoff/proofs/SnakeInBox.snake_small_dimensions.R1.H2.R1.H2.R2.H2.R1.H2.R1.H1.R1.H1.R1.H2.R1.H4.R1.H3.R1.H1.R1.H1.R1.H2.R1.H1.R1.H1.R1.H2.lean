import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x262898809cc98749d096223441f407d81ca240c1c923f12984a192730c1830715e03170c342a00a9c26e197426c09ac658195c26815641ee07b456b16601bb165059316481dd077828707941e00d901b006b8265098835f0d7025f0b9c2df0b742550948250093c24e0848211084019a else (if page < 2 then 0x328c4a4128ccf81280c9c326d2d54ab03520d5436e30ecc870dc0c8530c428009f0c7f4b6cc370738c2f4ba52d44b292bc4aad27a4b8d2d34b252aa49e4975191063e4b492c84ae927815ec8e312b8af74b192b84a9d2760cd08e80cd43400ce83364add2a649d42ba23502c22630276 else 0x2b48ad13970ab12af8d152abcabf345cabc2af4e672814a00283ccb227fca0e2834caf397496825b0c7439352fc4bbd2ea4b952d64b312ad4a8127c34bc82d20a08241fbcd001fdc7ec340c7f91fb4d0536047f6368c70932ac7111c20caa3684ca918bcc6f18b8d7d31b04a712884a1)) else (if page < 4 then 0x3dfcf7e3d3cf4d3d30f4b4c3530c4c293074bfd2f34bb92e84b692d04ac52a44a00c113040c0e303530b4c252ed4b652cf4b04bf92fdcbf52fd8be02f88be7369cbe12fa0da94c213054bc52c03638b852e08b7b2df4d862de8b7e36213044bf52e64b5d2cd4ab927d34e0ada2b40ad5 else (if page < 5 then 0x45bcadb29e0a8129ed11427a89e5279098026109833f04fbf44c49592558f8923d48f6445cf693d9910e44147b51ed87bc1ee47b71b8c6e71b986533ee50953ed90933ed1091424060b184860c1838f883d7d06941a0450114445211604543fdcff63d58fd83f4cfd13f40f9e3e70239 else 0x456d1fb458114745191e645151e44944e61472512a491ce123838e0c43050c347d523236d0db142b50b242b10b142ad0b048991df36712213640d9142211c335e102740810234088ff133a8d1e347cd2d3254fc647451ca311cc4546a918b2f48bd82f50bd32d90b682d94b162c7cb19))) else (if page < 9 then (if page < 7 then 0x36a8d9a3630d4532dcc753074c042fa4b962dfcb2a2becaed2b00a10264896d24248e7233083e1ff0714199c630168c57412a43770bc428108a0f363cd4f333cc8f313c88f21466cf0d3c2919148b119048ad22e3c10f023bf8f003bfcee745f517f460121d45d8eb53a04e7d39f915c else (if page < 8 then 0x175c5b716ac5523c58efa152ce0314e85301498b2c2c4ca8f14509e7141c8ca150452e14484ea18444d210ac4190fd43e810f84300f78465103c3fd0f043c00f0c3b50ebc39d0e3038a040c16405e0142034017702e91a930a0f3e3ce8f2c3c3ceed3b20e8739e0e5f3904e1c3744dbc else 0x231c8c422fc8b03378cd02294cee32fcbbd2ec089b2f5c8932cb488a298ca592214a932898a1c21e49aa266486d24647911e547901e1c7941d9c7661d947541d4c7521d1473b1e4c7841dc076a1d6872a1d206bb1b246c51b006aa1a846931bb06b61ab86a01a4867019cc66817185e2)) else (if page < 10 then 0x3540d4e0bc0cad0bb8ca43288c84320c22430b8c2c062418a0554d5804e4cae3294c7131acc65222086f219086314584d41314261095825109341cc06f81b1067c0f902984f209c026707101a203e00a44d153444d093414cf0ef238f4ed138c8dfa37c0deb38c4cd23314cc3330490f else (if page < 11 then 0x43a504a40f503c40ecfac3ea4f6c3d84f533d44f4e4108fbb3ec0f643d6cf542be8ed23238e683234e6639909083110907310cc422398e3438b4e2b22ec8b439a48b3394c8b238cce2c38a866619946643688c8a168859f31045a035f8c3e15ccd5e3544d4f151c53414ccd7f14c8d5d else 0x43b4b6a4850fcd45c125c44e9139494911b492110b490523f48f50e843fd0fe49550fd493124943f124048f923c427122541d51b546d121746cd060483d20c40e5056415522d415121c4861053483920b4824fe047891dd31f0c783e391ae46b120d478d1de47151bf46e90f043ad0ea)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x1fc1045410cedb2b04c6a2b6088705ecc661f18e523cb445c3d1505747e4271439d0e147c9000348d066029d1a046791890dc90de466445e4338e060dc459905f417923a482520a4028310116605f02883b00ffb3fd518133e518240e00463ebcff4490cd1334049e249091002e11224 else (if page < 14 then 0x3164c5735b4774092c2c50cec25c3fe91ea47a50214320f4815902030810202235d1b93d08343378c6090ae005a1244aca3ffcc0a303cbd60bf829a0ae433f4184feb068d25f010805533f47f1390cd6a33f88cd2b5c8cf35c8d08468d03040d805c40b90e640dc48306943330bfc34b else 0x3874e463880725218085f1f547d43ce4f2a4d24d7035e4d4935c4d9e4d0cc53325933e3150c64325d33f2db133a2cc8b6e2f653392a5d3382a65337256d33625749ee4cd53344ccd3324cc40274c50f053850e153520cb833c0cf13260c622f6cb2227c0e29353133b00a803947a0cf4)) else (if page < 16 then 0x3534a8635cceac33dc36f12aceae3aa0ea73920d1c1c9ceb63ac430e484ce1e1fb90f638082c32ad87f333f0c583af4e4412c407012ec00c25f064c192c64a16281ff07f01fa080423f0904d423084c162e2497137286381bb86ed1bbc615185c008009037a0dec4c33a2ceca3b2cec2 else (if page < 17 then 0x42f107e42950b7404d19345e91584989263463123a42f525b20389fd27c449627f0a0927e89652590966258095e258cf063cacbdc3864ec41260477124c485126d0c546210d2460d18445ac7dc2ae881a3abcebf28110241bc0ff33cc0aa837fcd2e29bc28615f8071209c3381b94e26 else 0x2dcc7e4306cae242a116c450914342a9144462907a41ed00c40490d1434cec53858ec342ed0d445b519a2f78b773c1c7e638690da45b919d46a123748e125948e525a2ca0b262c909fb1c00b251890b232c9cb701f8c626186461c187ca9d2a78aa11f84a9b42990a9403d0a345e1156))) else (if page < 21 then (if page < 19 then 0x3c9c2c711ecac911f4033021847c01349f939e433c0d0480d20202f207a502640942913cf48d01f210493cdc346401cfe3454cfe60c510804204b1d1bf47011c0cc022e5111f41fd123449112545dd08249850164060ae12b8101a44891411bc86f820d083620ed12044f50194555154 else (if page < 20 then 0x1f2c09f33cc05729c0aa947088261c110411f047cc4648d182fcc71609c89ed3c991fe32cd1592c6ca8d457514c43b8d6c42802c833acfcc47f4eb03ae829846f0f202a946f13dd10e024910db21890dc2aacad401950f93268c99329ca7d0c4cfc93c78f9919146311a3ca063c68299 else 0x34750583a78a873fa03c831b8379202c1d522a8b1e3628ced12b47fe2ba0f713c70f29212846940102890c5903e0c84f9838a07a742b90101f5d0020f304840d28efb0d1d0032120bdf34649fe0d388160bf4ac61f6c6d81d5405e439070b351c72147b445937ece23437501401810df)) else (if page < 23 then (if page < 22 then 0x43ec81f43dca96118512d44f863323387c33fc0c054d18d7b0c6837623243753a947b4390025a0620dcc2c5062b3de4f951fecd4a188061818747e9232c7d03f90b66121c63518c87f518e44640758d6707001ad204c82c12a01cf076104c20e905041447cd014904f41187c93e51089 else 0x2b5804701100431dd8fca3284c680cacab20db0fe51559340156034433e883c44a4ff2383caeb117c2dc0d500450d749e80c4520833c82e14848aaa2ad09f43ddc9611fc90ef3b7d1023c7508a43b07e53cb84863aa4c91360083848442b63f2c7fa00dd0f82544238479c55527a50a7) else (if page < 24 then 0x402ca6a1d08be425d0d0b207896e440481c1c5406f2fc4d6f3b74557190d0fa4814c8843d037305e90f12acca0a278c05818d8c5601b0c3533bd0010d1500a27d906227dc9f227d4b9a2da4e450f1ccf5282c69627cc07807e083d39090f3205031943d449512648170a2ce242674690 else 0x4d2832e3c60509267820720803480d24304087435028a80292dc50f23f9c74c2c707c24038758)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then 0x3fc48f74c7c8db2748f1d19c90730af403507bc7603a1931f341c3584c7ccd813c80000d48a91254d119219d03e2eb888b21a044700e4eeb18b029020a8048014c1f23dec1e644e449220b83db2a741ae0c0c2721b403643aa4f56373440f3180a76096430409a403e12086dd1f150d1 else (if page < 2 then 0x226873d0284d7a38cc45800311301dec7cf1fb11184c7d31f115ccc8319849c1214fa92ed8bf334282802d984633d74ff61f0caf91f5d31f352931f34948994c7c6351f586d11f508693ec4b083a80e9f0280a654c7cce54c7c8d81f8931f07887e93a991783aa80693100a4f39a009e else 0x4c7d31f4c7d31f351d1e54c7d31f4c7d31f4c7cf234c7d31f4c7d31f48593171d104a74c7d31f4c7d31f4c7cfcb388531f4c7cca0114931f0210088353844b30a931f4c7c7993f5531f1d30bd94c7d14e027cbb72f886fd1a947090a612340be4f01028c4f30d8c5572a288d90d3910e)) else (if page < 4 then 0x4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7c23a1fa131f4c7d06314d483a4c7c1784088ba24c7c7c71f2931f4c7d31f031d31f0f8837a3c44f803b9d31f0608fcc117531f4c7d31f4c7c4f54c7d31f4c7c04a4c7cab84c7d31f else (if page < 5 then 0x4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f else 0x4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f25a131f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f31cd31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f))) else (if page < 9 then (if page < 7 then 0x4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f else (if page < 8 then 0x4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7cc6e4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f else 0x4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f)) else (if page < 10 then 0x4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f else (if page < 11 then 0x4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f else 0x4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f)))) else (if page < 18 then (if page < 15 then (if page < 13 then 0x4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f else (if page < 14 then 0x4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f else 0x4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f)) else (if page < 16 then 0x4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f else (if page < 17 then 0x4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f else 0x4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f))) else (if page < 21 then (if page < 19 then 0x4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f else (if page < 20 then 0x4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f else 0x4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f)) else (if page < 23 then (if page < 22 then 0x4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f else 0x4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f) else (if page < 24 then 0x4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f else 0x4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f4c7d31f)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 12 then (if page < 6 then (if page < 3 then (if page < 1 then (0x1ac07602d015eb01780b4057780b405600bec05e02d015ca4223c40d2031014ca015006801c00c00520260124a015006801800a404c0240044a015006801c00c005202600467017809c00f9c06e02f013ee02f013801f701780a404f1f08ec7c2331f088c7813c03e010007c03401600747813c05e010007c03401600747813c05e01f008003e01a00b47813c05e01f008003e01a00747813c05e01f008003e01600747013803c010007403401400647013805c01e008003a01a0065b01d806c0176c07601f00ddb00f806c017d807c03600bb601f00e806fb00f8074037f00e806c0171804c016007002000c80580291804c016007002000c80580111804c016007002000c80500116407201900ad701b807c02f5c03e017003d701b806402f5c03e01900bee01f00c805e20090028008002200e00600222009002800c002200e00600222009002800c004001100700322009002800c004001100700222009002800c00400110060022780bc03e00f9e02f007801ef00f803c00f3c05e00f005de01f007802e780bc02200fbc03e011007de011007802e680b403a00d9a02d0088036d00e804401b3405a00d005da01d006802e6804401a00bb402200d005f402200d005c9014804401324032011004d2019008802648044012007,0xed90eab0e7d0e500e230e0d0ddf0d7b0d170cb30c850c570c2a0bfd0be70bd10bbb0b570af30a8f0a2b09c7096308ff08d108a308750848081a07ed07c1075d06f9069506670639060b05dd05af0582051e04ba045603f2038e03600332030502d702aa027c024f022201f401c60199016b013e011000e300b70089005b002e0000) else (if page < 2 then (0x1c40c2051026f1028813c023840a204f008f1030814409f4409e04d008f1028813c09b840a204f026d3c25f4f08fd380dc05e028013c09404600753819c06e02f014009e04a00767813c08e00fcf037813c08f9e05f027812f3c0a204f007e7814409e04ba204f025811f5816c09600bd604d025802ed813c09a04ba384cf1c0ae04f023e3812408e007c7033812408f4109dd0425f41096d042534108fd042233b09bcec25f3b096cec23f3b088ce817407a01f00f00760320154e817407a01f00f007602a00d4e817407a01f00ec06402a00d4dc25f37096cdc25337088cd816c03e01c00dc06402600b720350198096640b203900d8068033011004bb01b80d40672f096cbc2532f08fcbc2232e05700f806002f015009801d2e05701b807c03001780a804d2e05701b806002f015009801d2e05701b807c03001780a801d2e05701b807c030017809801d2e05701b807c02f015009801d2d094cb423f2d088cb015803c01800b40540240064b015806c01e00c005a02a0124b015806c01e00c005a02a0066b01d80bc057d80bc05600b,0xc8d0c5f0c310c030bd50ba70b790b4b0b350b1f0abb0a570a2809f909ca099b096c093e091008e208b4089e086f0840081107fb07e507cf07b907a3078d07770761074b0735071f06bb065705f305dd05c705b1059b0537050a04a604790463044d0437042103bd035902f50291022d01c901b3019d0187012300bf005b002d0000) else (0x2e00f004001c40dc06802800c2e00f004001c40d806802800c2040e206f034ff037813c05ffc0de06b017ff03781ac09fc40de04f017ff03881bc05ffc0e206f027f1037819c05fc40de06b017ff03881bc0d7f40da04d016f1036813405bf40e206d016fd03881b409bb40d604d016fd03681ac05bc40da06b016f103681ac09b0207903881a7881a4092029f207103480a7c81c40d2049f2071034819ec214fb08506c213bb084dec212fb084b6c211fb08476c2111b0038010006102f01700b0050b0038010006102f01700b0020b0038010006102f01700a0020b0038010006102f01600a0020fe05f027807ff817c0ae04ffe05f02d807ef816c09e01ffe05f02d813ff81840be01fc205f027807ff81840be04ffe06102f815f0817c0b601ffe06102f816f0817409a01dfa06102e8137e81740b601dba05b0268077e81740b604dfa06102e816f081740b604df206102c8067c81840b2049f205902b8067c81840b2057c205902b8127881840a2011e205102680470814409a011,0xbee0b8a0b260af70ac90a9b0a6d0a3f0a1109e309b509870959092b08fd08cf08a108730845081707e907ba078c075e0730070206ec06d606c006aa0694067e06680652063c05d80574051004ac047e0450042203f403c60398036a033c030e02e002b202840256022801fa01cc019e01700142011400e600b8008a005c002e0000))) else (if page < 4 then (0xc904c8244113520990488226a4132089043e48244112087a9048822410f32091044821efe17dbf85e6fe171bf8586fe14fbf8506fe13bbf84defe12fbf84b6fe11fbf8476fe111bf03f810007f03d01d80dc03ebf03f810007f03d01d80bc03ebf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03ebe85e6fa171be84eefa12fbe84b6fa129be03f010007d03d01d00d803cbe03f010007d03d01b00b803cbe03f00fa07a03a01b00b803cbe03f010007d03a01b00b803cf606b02d80eff81ec0b603bfe07b03580eff81ec0d605bfa07b02d80eff81f40f603bfe07d03d816ef2171bc8586f2141bc84a6f00f804001e40ec0740340162f00f804001e40ec07403400e2f00f804001e40ec06802c00e3f81dc0ae037fe07703380dff81dc0ce057f207702b80dff81e40ee037fe07903b815ee2161b8853ee2137b884bee212db8847ee2111b803c010007103701b00d0050b803c010007103701b00d0030b803c00e206e03601a00a0030b803c010007103701b00a0030,0xbe00bb10b820b530b240af50ac60ab00a9a0a840a6e0a580a420a2c0a160a0009ea09d409be09a8094408e0087c0818080207ec07d607c007aa0794073006cc0668060405d605a8057a054c051e04f004c204ac04960480046a040603a2033e031002e202b402860258022a021401fe01e801d201bc01a60190012c00c800640000) else (if page < 5 then (0x5d82dc16a0b3f005882b81580a804800c3b81600af055029811c02eee05f02c015e0aa04700bbb817c0b0057829811c02ebf05782ac14fd80bc05802b41540a40167602f01600ad0550230059d80bc05802b414808c0165d02b81580ab0510228055d40ba05702b01560a20157502e815c0ab0510228055d60bb055822eec15e0ab045f582bc15a0abe805c02c01520a605200a3a01700b00548290110028a90538294113cc0b6054029c1440860137302d815c0a7051021804dce0b7057829edc15e0a7043d782a414e087b705782a414f6a0ad0548296f814009f04d025811c01ede050027c134096047007b7817c0a004f826811c01ede05f028013e096047007b7817c09f04d025811c01ebc05002741340940460073701780a004e826811801cdc05e028013a09404600736817409c04d824811401adb05d826c117b60bb04f826eec13e09b045ed82ec13a09bbb04e826c117b609f04e826eec13e09d04dec028013209604a0220031b00b8050026412c09400c6c02e013209604a0220031b00b8050026412c08800c6c82e4132089b704f825c10fae09f04c825edc13e09904bd8028012208e0460220021a00a004882381180880086802c012208e0460220021a00b0050024411c08c0086802c014009104702200219e0af048823f3c13e091047e7824411e087cd056827411b9a0ad04882373413a091046d6827412208dcd04882341173a091046822f2815409a047023011600a,0x10c7109810420fec0f960f400f110ebb0e650e0f0db90d630d0d0cde0caf0c800c2a0bd40ba50b4f0af90aca0a9b0a6c0a3d0a0e09b80962090c08b60860080a07b4075e070806d906aa067b064c061d05ee05bf0569051304bd04670438040903da03ab035502ff02a9025301fd01ce019f01700141011200e300b4008500560000) else (0x3c41de0cf057ff83c41de0cff107783ac15ffa0ed06682b7c41da0cd056fe83c41da0cded075833415be20ed0758337f41e20ed075fd03b81d80eb06502a80d5f20f10748327c41d20e7054fc83c41d20e78003841bc0dc06c03400c10007083781b80d80500182000e106f03601a00a00307f837c19e09fff06f836c13ffe0e106f833e020fd0708377f01c00dd06d035019805ce006e83681a80cc04e0173f41ba0cd04efe83841ba09de106e833413bfa0dd06d8277741b60cd04ef083741b609dfd07083741b7c20dd06d8337e81bc0dc06d832813405a8083e41c20d9e006c83581a80c804c0163e01b20d606a0320130058f90708364133f20e106c8327d81bc0d806b831812c056f10708344123e20d10668247c41a20cf048f0834419e091ee06f034019e0ca063023bb81bc0d0067832811c04ecf063823c09f9e0cb047813f7c1a20cf027f603701a00cd0650230099b60cf065822fac1b60cf065ed833c19a0cbd7063821c08f920c7043811f5c19e0c9063ff83ec17e0bbbe05e02ec1640aa04d00ebe817c0bc05d82c815403afa05f02f01760aa04d00ebe81780bb05902a813403abe05c02dc1640a604b00dbd817c0b805b82c812c036f605c02dc1640a604b00daf01700b50590290128034f405e02e016a0b205200d3d01780b805a8290128034,0xf460f170ee80eb90e8a0e5b0e2c0dfd0dce0d9f0d490d1a0ceb0cbc0c650c0e0bb70b880b590b2a0afa0aa40a4e0a1f09f009c1099209630934090508d60880085007fa07a40775074606f006c106920663063405de05880559052a04fb04a504760447041803e903ba038b035c030602b0025a020401ae0158010200ac00560000)))) else (if page < 9 then (if page < 7 then (0x36c0b7b2059d702be881473409b92049bf01fde80f6ec07772039b701bda80d6cc06762031af017d680b6ac05752029a7013d280968c047420219f00fce80766c037320199700bca8056440231e00f8d006c5802e240130007f83e81ec0ee05f01fa000ff07d03d81bc0be03f4001fe0fa077037817c07e8003fc1ec0ee06f02f80fdfe0fa07b03b81bc0be03f4001fa0fa076037017807c8003f41e80ec06e02f00f9fa0fb06e82f7f81f80fb07903a817407afc07d83c81d40da05d01ebfc1f60db05dff83ec1d60dbfd07d836c177fa0fb075836ffc1fa0fb06dc001f20f607a03a01b00788003e41ec0f407402e00f1f20f607a03a01b00b803c4001f20f607403601700788003e41e80e806c02e00f1f00f707903981ac0b603b7f83dc1ae0b7ff07b839c16ffe0f907b82dffc1f20f706bfe83e41ea0b58003c41dc0ec06802c00e1fc0f007783a81cc0ce0377803bc1d40e606702b80ddfc0ef075039819c0ae0377f83bc19e0af,0xb560b410b2c0b170b020aed0ad80ac30aae0a990a840a6f0a5a0a450a300a1b0a0609f109dc09c709b2099d09880973095e09490934091f090a08f508e008cb08b608a1084a07f3079c074506ef06980641061205bc05660537050804d904aa047b042403cd0377032002c902730244021501e601b70188013100db0085002f0000) else (if page < 8 then (0x15c0a304c00b80314609e04c00780314609c04c0070031fc0e503f004ff01ca09303e7c0394126078f807281e0027ca0e00498183941c0060009f2833809c013e505d00e8027740b604980e806dca0b404980d39415c0930177282b805c013e5056024c059ca0ac016004f94126023a3032804f3814604e009d7028c05c0139e0328078027ca098049806394130018009f2838012006000872833812004e0087282b012002c0087282a01200280085182400e6010a30480194021ca0900118043541460900085d028c12003a00857028c12002e00878027812007000f00427812006500f00428c13c09000f00427812002300f00428c13809000e00428c13009000c004394120013008518240026010e505400a000b46073002ea828c00b9c0a3027001794130018002f2824c00b4609000800178e0c6e3811a02081ff03ffe81f7ec0f7ee077f1038f781bfb40dbd2069e5032f081877c0bfba05d,0xad90a9d0a610a2509f609c709980969093a090b08dc08ad08710842081307e407b5078607640742071306e406b506860657061b05df05a305670538050904da04ab046f043303ea03ae0372033602fa02be028f02600231020f01ed01be018f016d013e0128011200fc00e700d200bd00a80093007e00690054003f002a00150000) else (0xfe07281f8047f80e503e008fe01ca078011f283800c0023ce05181cc09d9c0a3032813b9419c04e011ea833814604ece051815409d740a303980eae814606501d7282e8074023d505d028c075ca0b601b008ee816c0a301d00db94168034011fe02b814607c01757028c0e602ee505700b8047aa0ae05180bae815c0a301d00bad815c0a301b00bb9415802c011dd02b014603a0165702b014602e0167282a0050023ae054028c05c028fc04f01f00ca01ef304f019403de009e038019403dc009e032818003daa09e032807bc016c09e03800d803d6c09e03280d803dc00b604f018006c01ef005702780e002e00f5702780ca02e00f7002b813c060017007ab013c065016007aa013c065014007a8c13c06500f5182780aa01eba051827807401eb6051827806c01eae051827805c01eae04f00b804601eac051827805801ef304e0154039e00d504e01c0039aa09c0328073801aa09c03000735416c09c01b00735415c09c01700735415809c01600735414609c00e67028c13804e00e5d028c13803a00e57028c13802e00e56028c13802c00e4f02700ca01e00e51827813801e00e4f027004601e00e728260046018ba0518260074018,0xdc80d990d6a0d3b0d0c0cdd0cae0c7f0c500c210bf20bc30b940b650b360afa0acb0a8f0a600a310a0209c6098a095b091f08e308b40878083c080d07d107950766071d06e10698064f061305ca058e0552052304f404b8047c0440040403c80399035d032e02f202b6027a023e020f01d30197015b011f00e300a7006b003c0000))) else (if page < 10 then (0xb6055ae055da04d006ed02e81368813401bb40a204dba051026ed026812ee81340972408e009b2049023d1024811e8c06602b013809004700351818c06602b012008e006ca005ca0559a005ca04daa04dca049aa0499a049cc0475808e7011ca023cc027b009dc027b007802e58034017b006802fc01a00b8e027003c700b801e3803c00f3802400f28017400b1804e3005cc0171801ec00f18016c00bc58e07c08ddfb10d63ac0d3b978c97f80f807281f00f1f80f303e0197e01ca078039f983c00e0065fe07283800fc060f807283800f0060e507001cc0c1e00d50380197cc19c0650277003380e60600277003380ca0600277983380aa04ee505602a0058028,0x81007fc07e807c707a60785076407430722070106e006bf069e064705f005dc05c805b405a0058c057805640550053d052a0517050404f104df04cd04ae048d046e0450042f040e03ed03cd03ba03a9039603830371035e034d033a0329031102f902e102c902b102750246021701e801ac01700141011200e300a7006b003c0000) else (if page < 11 then (0x294147660939b049cb824e541275608f045cd823c1178e0a7043d3825c10f8e089043d3822410f2e089043d1824e8c1172608ba3043c9821e2c10fcc067ec0e7bc0d604bf606f035ed035812fd81b40d7bc0da06bee067013f7033811f7819c04fbc0ce047d2067023e5012f5032ed032e9032f3011eb011f3035e7011f3033e5011f3032eb032e7032fb02d806ef816c037740b601bf605d02ddd02d812fb815c02f5c08e017ee057023d902b805fb81640af640ae047aa015ea055ba055b2055e6013b6013ae013b6057aa013e6055,0x67e06690654063f062a061505f305d105af058d056b05490527051204fd04e804d304be04a9049504810460043f041e03fd03dc03bb039a0379035803370323030f02fb02e702d302bf02ab02970283026f025b02470233021201f101d001af018e016d014c012b010a00e900c800b400a0008c007800640050003c002800140000) else (0x7602f01600ad051fb035417c0b805180dbf81f00f707903981add80b005682a814808cf3059fa83cfec1d60abef07582afec1da0ebe9073829fdc1d20e7e5052fa8397b41cbd20e5f207503981c80a2f3051f5828fcc1d7ce0a3f3073f5839f94147e60e5eb072f383977c1b609bdf06e836f5c18e097f706b831f7c1ae0c7f706c835f641ae0c7d504afa8357741abe40da06b0350125e6093db049f9836f5c127e60d7db06bea824fcc1abb60d5d706aee833411bda0dd066f6834419bd40da067033019604aea06d033019608a02564831c113d20c9063e8832418fca0d5e5066ea833794193aa0c9cd064d9828eac1474e0a3,0x7a30767071e06d5068c067706620640061e05fc05da05b805a3058e057905640528051304fe04e904d404bf04aa04950480046b04560434041203f003ce03ac038a03680353033e032902ed02d802c302ae02990284026f025a02450230021b01f901d701b5016c0123010100df00bd00a80093007e00690054003f002a00150000))))) else (if page < 18 then (if page < 15 then (if page < 13 then (0x362824c0be04f00fdf02e016e0ae054024ef81700b7053024f62824c0e7f008003c81d80e206e02c0124070030e2051024dc010007103701940612e05701b807c030017808f62035000bc702781267812601efe06f033ff024c0fd00070834019e0c9058028012208c0087302b81500a7051021b771b14127c7073833e5806c01e00c005a024005ff83c81de0e4067828a000ff07703901bc0d705f02ec145c706b833f7c19e08f8003fc1e60cf05f013fcc17c0b805b825bc00b0007f83f41d60de06782fa000ff07583781b60cf05f7f03ec1d40d705d6f027803fc81de0e406782bc1450007e83e81e80ec05e6783341600a004e824411c0108003841bc0d80680282000e106f036c1a00cd0500182f813c01ffc08003f81b80c205e02b814007c02000be9c3398017c81b40d605180166c07601f00e006e03201358010006102f01600a0020b002000c205e02e01400415500140060026702b811fc41dc0e506802c34e039400b1002800c00400110070033c01ca070e506782bc12408fe5067824812208f8003e41ca0e106b82e34e03940c2051027c001f20e506c02e3941c20df067824a5c0ae03901b80c803e01d80dc06002f011004801c004e505802bc15a091045f282bc124091047ec4072f1c0ce04fe3815c09f7e01ca0bc058022c059a70ce60e5afc0a3bc03e010007903b0194071fc0fc07d83c81d40da,0xff60fb70f6e0f320f0d0e900e6f0e250dce0da90d860d640d430d210ca30c5a0c350c120bbb0b720b010ade0abc0a720a360a2509ce0977093b091a08d10887082407da0776075506cb06a6066a061305bc05650533051204d604b1045a043803fc03c00376033702fa02be020c01c30187016f014c012900dd00b800a000490000) else (if page < 14 then (0x34d0130091a701ca04c0246c507f03c80fc06402d015b2502e813c03a00f6e02500f806002f016806801c00c005cb00f606b01e00c005a00c9701b807c030017809801d2e03f813c07c03001780b401c00bcf057828812408ff107203501a20cfe407083501a20cfe406a034419e0918003901c20de06e035019e0a0db067832c190086d405a026012a09200a6402a0120089043002320150098044821801190098048022410c008e405a02a014a0a20127203501980c8a2049022810d2e03f813c07c03b01800bc05a00e8003841b80cf050027c0e0060b8050026412608800c4b0078030016808c01955009e01f0078012c00e004001840bc05c027808002370078033c100071032813c061a20cf047df810007f03d01d80ae03ebf02000fe07302f00fbcc17c0bc05d8268075c008003081780a004902380c00400110077002000c205e028012408e03001000440192c03600c005a0230067802b810007103701b00a003e01800bc05400ede05f028013e09a04b6f02f814009f04b023a20047018008002200c003eee36283ceaa044012005001800b4052020008803800955009e0110078013398330190071028813f77024c0be04f00fe9a032e9a02ae9c07281c40a204fe800ea073008f4e05c01e00cc06402000fa07903881b80a0030aa8023ddc6c502d015b7817c09f0007f83e81dc0de05f4001f60f707903c41c20de06a033c140092f2070837c1a80cf04955402780bc01e004f206f835019e09f0497903c41de0e4067828bfc1e40df06a033c12510028013c09a030016808003e0118802400a0030014808002200e003cb815c03e01800bc04600e880240092047018008002200e9702b80ce04701f00c005e00e,0x13a61381134f12f612b7123b11e4118d111c10e010a41068102c0fc80f8c0f430efa0eb10e680e1f0df00dc10d500cec0ca30c590c1a0ba90b450b230acc0a820a3909af092508db084407fb07b2075b073606a9066a061e05df05c705af0570053e04a4048c045a043903ef0364031b02dc0293024a02010190011f00c800640000) else (0x70307503981c806a0330193a11c5c1d40e6035019ba11c0c1cc0e40330192e9169c14409e011007ae916a4144022ba05a7051008ae916a413c01eba05a704f007bb583f80fddac1f807ced4743d8a0da06b01680adbb8d8a0d602b6b106d03500b4054ddc0da06b01680adbb8d8a0da02d6ec362e730660320098048cbe0cc02669c32fe9c0660320098048d340c802469c3398330099a68ce7928c420b601b64a311e4a05d02d8074036c900b601b64a31082e8075920c43888bf20ae0176222fde2005700bb1017e6fd1744150028bf45d3bf00a80145fa2e882b00597e0ba3748b57740b536a0b03698aff5f81140860050018009a60c97b583e00f1c08dda0e00306ef07001835883581a805602a6c406a03380a804ed6069b067013b4e833809da6819804ccbe0c802464805d00eb1002d00697e015802ce2c6ed0720193621a6c1a8054ce4649aa80860030012aa0228014004e3033b8c04e,0xadb0a820a3609ea099e096c093a090808d608b1088c08740835080307c407850753073b06fc06d706bf0680065b0629061105df05c7058805630531051904e704cf04aa049204600448042303f103d903c103a903910379032d031602f102bf029a025b021c01ea01c501a0017b01560131010c00da00a80090005e002c00160000))) else (if page < 16 then (0x35883cc0a98801dc0cf05f02c01540a204900bb7601680ad0007883ac1c80d40678334160070be051027cf025803ee9155414409e01100780250007883b81d80e406a033c1600708003f41e40f1072035019e0b005101c2000fd07903c41c80d4068033c1600a203874038b81a80cd00072833c160070027dd004f008803d0007703941600708003941a00b00384780bc03e010007c02c00eddc6c506d035ba11c0c1c806a03301936283f81e407e032017c09e01fd606703201470007e83c81c80e106f03401400920304b00d604d01e00c005e02d00674038b81bc09e02fdd805f027807f7814409fa70ce604c0244001dc0e506801c3a11c5c19e0c9063824811406a0337203501980c805a02b0150044012e406402d01580a804c02400480094703901680ac0540096402a0130090022009002800c004b083a80f406e03601ac09402aa783680f405e02e016c09401a9d83680f405e02e016c09401a9783680f405e02e016c09401abf83580ec05e02c015c08c016b883200d0058028012408c0089483200d0058028012408c0088c83200d0058028012408c008bf83200d0058028012408c00888822809402a00d003801800b8f822809402a00d003801800b89440d0680142060f841940c6025011be01d182f807dd10de4170038de069a0b005500c005512c1bc05ec9014009a010006ad5160413801cb5057f04e0072d302700396a0afe09800c5a604c0062d5024812008a043004802000a0030012c00248114086009002800c004b005550490240024010afc09204800480215f8aaa09200974107903c00e4070ed474107901cba183c80e5d0c1e0070,0x12da12b51242121d11ac118b116a111110a010220f970f650f1b0ee90eac0e6f0e180de60d9a0d340d050c870c230be40bb20b910b5f0b220aaf0a4009d10987091808b4085007ec0788072406c0065c05f80594053004cc049a044e041d03ec03a1037c033e030c02da02b50283025e01de0178012c00ed00bb007c004a00250000) else (if page < 17 then (0x5f82ec13fc20a104cf0828413bc20a104ff082841230007f83f41ca0bbff05f82dffc17e0af8083fc1f30107f83f7fc17e0bb8083fc1c3fe0bf04fc041fe0f1a0020007c03c01c00c0041f407a02dc405e02dc405a011f407602db803c010007d03881b80a002de2031016f2037014f2035014f901c80a7101780a7101680a7880c40530207d03cc081fc0fbf407a03b8103e8186040fa071c405e0118403a011c2021008c201f008f10188046000be05e02e01600a08082e6e41437a0b9bf05cdc82c70808403fdac2fc0fe03b01b80c205e017d800fa06102e016c0a004f0107883b81d80e106782c00e1d041e00d503874108083c80e406d02680b6000e106a833c1231e04f01780b604f017808003e01dcf051024812208fff07d03c41bc0cf05f01fbb585f81fa0fb05d82000dc05b02780bf77835419e09f04881838e0cf027f702f815e0ad047022c05d1002800bc04001100700332404d816c07601f00c804c016ba01c7051024810c0670090012c007103081780b80500104b807602f016809801db809d04d025011801ce8470307503981c8064,0xcc30ca10c7f0c5d0c3b0c190bdc0bba0b980b750b520b300b0d0aeb0ac80a710a500a300a1009f0098c096b094b092b090a08ea08ca08a90887086508440822080007e007c0079f077f075e071406fe06e906d406bf06aa0689062305bf0569053704de04a1043003f4039e031e02d202af02590202019c013600df0095004c0000) else (0x7e03b01bfe03b00fc080fff018de82d413b7a0b1bd05a82b6f41760adfd05e8277f417a0adfd05e82ee8413a099a104f826684132091a104f8246c41437a0a18103f81c6040e20618103c81c6fc16e09fbf050df82c6fc17bfc07e03bfe03f01bc081fc0f3fc07e01f8103f8186020a18082c6020bd8082fe020f1070c041f20e18083e41e30107e8386020fd078df01f808003e81e80f206c01afd01e80d7c80e406be80d405be80d403be80ec06bc80d4033c80dc06b7807c02000fa07903b016006be4072037fc06e01ff203900cc201d00cc201f00ce10108067f01b80bff01d80bff80fc05ff80bc03fc406202fbd0568276f417609da104e82468413e09dbf05d82defc1760af,0x84b082b080b07f607e307c107ac078a076807460724070206e006be069c067a06650650062e060c05ea05c805b3059e0589056805470525050404e204cc04b604a0048a04670444042103fe03db037703560335031502f502d502b502950231021001f001cf01af018f016e014e012e010d00ed00cc00aa00880066004400220000)))) else (if page < 21 then (if page < 19 then (0x1fa0fa07a03b01b807cf004001c40dc06c02e014009a04a0180032000fe07903500fe07202780c005a01d008dc00fe071032813c0610007f03c814004f01800b403a011a704b80e406e03201780a004f02500f806002f016808802400e0050012aa04b80dc04f01d80c005e02d0024001fc0f205001fc09e0300168074023d00aa81c6097039409e03001780b403e00e0025c00fe071037014009a030016c001fc0e506803380e006e9701fc0dc030017809801d2e03f81b806002f015003bf810007f03d01b80bc03e01e00e0060020fe04001fc0f206e02f00f807803701800822005001480800320110074400a004f014807c0220088003841bc0dc0678246000e106f036019e0918e017007801d00a0044019dac1fc0f8040ca015006801b80c00520260126782e413e09300f58824ffc1f40f607703780fd2e05701b80d603e01780b401d5a09d04982474015a09d048823bfc1e20e505802bfb817c0af053024411d0005e01f00f0070030010007c03400eb905a8266e416e099d505180d3d0168077d01d8077e80f403b0203d8101cd882b4153720a904cdc82d4153720b7054fc82e4153f20b905bfc82e41330107e83e6c4152091b10568247d018f2031f10588247c41620a9f105882b6100f80770808403b88087d010c08086c415e0a9b105782b6c415e091bf05b82bfc41620af,0xf990f500ec60e3b0df10d800c9a0c270ba90b0f0aab0a5409fd09a6091c0892083b07e4079a075006f906c706630627061205c90565053604fa04be047503f803d603b40392037203520331031c030702e502c302a1027f025d023b021901f601d401b2019f018c016a01480126010600e500d200bf00aa00880066004400220000) else (if page < 20 then (0x7282f814009300f5540e3835c09e004d6069b06b813ac0024812004f00f804801e004ee05f02ec1600af047022c05d7e07f02000fe07a02f013c05fc706b8326c007f03881840b805b02800839412603d00eff838413e093ff067824c12201eff067828012601e8003f41e60dc05df1707f03a81cc071037813ef80fc03e81e80e206c02e00f32403cc13403a016008803d2e03700f806002f013002efc03b01780bb05802bc14802c8003f81fa0e506e035c0f90007e83d01d80e106f036c1a1dacbf010007a03b01b60710368136000f1072833c15f8802020f405902500690107703ac19e0b7057824805d0007883b81d00d0057c001fa0f4076036c15bfa0f1056828f6283981c80d603901980c805a02b7e03741b40d40660272000e206e035817009e04d0180033b81c20de0678328144092048813af01600ad05502901190007f83f41dc0e407083781b60d080039419e0b00384001fe0f107503a01c80db06a033c19807088013c09a02f0100044019c70678326000fd07a03b01b60bc03e5c02000e506802c00fa06e034013405f6003881840a004f026808003e01dd005e82441160888003fc1c80d706782f816e0a2c900b901b00a2000f207883901a80cf06482c01520a2d385a7072808bc81e20e406a033c1920bf054828bb585f81fc076037018409e02fe8217007903c010007203701a00a0030afc0900080013681ac0d4051ec406a013809bae0d402d013809baa056026f582f415e0a604700ba3c09e02f00bc04001f00d003bc419e0a00488238119d041e20d505e02b40f9aa0ba04f026c1159202740ba01900bc05a01ade06e036814009d04b025012408e046022803801ad5051823005801ce820d505182740da04d016f4107883b01aa09d03e4400a004f017808002200c,0x147f1443140413d2136c130912a51282121e11ef11c011841148110b10b2104e0ff50f9e0f380ee10e7d0e0a0dcd0d810d1d0cd30c890c5a0be70b9e0b2e0abe0a750a0409c7093c08e508c2086b07ed077c074006dc06aa062c05fa058a052404a404720443041103d503b3036a030602bd0271023501dc013800fc00a300570000) else (0x71c1e00eb06b03200e004fdc05e028013a09a04a7f03c00fc070f2072033c17c0af056828812402ef2072033c17c0af054828812408eb4c0e406a033c1600a004882380c202100871c0ae049afc0e406a033c17e0a20490230024010e004001840bc05802800f807803801800838e057003f4237683800c8060011ed0358146034d360f3067015f4d835019c0a30275d004f0078025c00d6067815809a0220105f8076029013a09103880c78e0cf043f4108003941b609d03e74107e03940f9c80d6067815809a022e406a033c1920ad05102741240910087883901a80cf064828813a092048fe02000fa07a03601700a004d025008002200e0067a02f01700b604a01f008003e01a0077e838413a0938f01780b603b010007c01db40ba04f026c12408aed470307903900c9d041f80f204f01f003d0007903901c20db06a033c13b5a0a304e82473c10007103601780ac050027813409402f011008003fc80d4067832415e0a204e8248123e40e406e03681ac0a203e01680ac04d01100438818409e04d017808003e0118003881b80d605002680f8076030017803ba083e0146078e2e16107f028c10005e02780bc05a00ee406a033c1920b005102741240919c02b01340457e07f02000fe06e02f016c077d08e2e0ea07301c40de04fb801fc0e204f02680b7a11c5c2e014e05182000e206e02f014009e04d02500c001d6003881840b604f0268083300d805c027813409402d010004401db142e00fe07903c01c806c03201680ac05002780c2c007103081700a004f010007fa083f01e409c03e00731117e41e40e406f033c1600a2050027c11c02e00f580072835c19c09000900400090007f83d81e40e406f033c17c0a2b002000c205e02e014003bac41a805a02b0152e803c81a80cf05f0280134092047008803dde0d1067f2035019e0b005102801240910460043a083f81e40e003f01838183c81e00e40380192000f207883901a80cf06482b41450007f83901ae0d4067831817c0a2048dd2070828814202200f00400090007903c41d00e406a033c1600a2,0x17c3176c172316f4168416141587156414e4145a143713eb13bc138a134b131912c3126a124711fb11c91180110310930fef0f730f440eed0ea40e650e190db50d860cd50c650bce0b6c0ae20ab00a3009c00991092d08d4088a07c9077206f5064e05ea059e04f70491042003c9038a02fd02db025e021201c6015500d700710000))) else (if page < 23 then (if page < 22 then (0x38183c81c80a3ddc69c33985801b40d406601c40c204f01071c1b40d4066028eec15e0ad0175800518248120010e505e02c015a0aabf00e505d82bc15b3a01f00ec04601d00d703079008fc81a80cf05f028814009f04e826c12e09200f4001e20eb06802f815e08ebf03f80fe07a038817809e03ee80703ddc6b102b47813c05e01d807c03a00eafc0e0068033c13e08a030003ebf02480475f8114086030003fa083941c20cf04981c38419e093047007b6203500cb1e030817807c03b00f803801774025c09303700f806002f013001b62824c0fe06102fe2007a02f017009301a58010006102b814009e019e805c02c01520a40446602f417608d0454c024c0e206100feb104981539412606102c80880333808002e00f8078035018008003a01a00ccd807c037019009803e019d8809301f807f62824c04701067824c03d9e0cd058027412208ef605b82c814c09601b44009e049014807c0231e064024c12205e02b80f804402000f806a3c09302680f804401f00e806af815c03f3a01f00f007602300d57e049824002126061003ec504981563c05e01b808003e007f803c00f7104001fc0dc06102f015c0a003e01058010006102f01540417004001c40ca061008ec434d035009c047003f1c0ce007fe07c02f81700b7049e782f8126061010fc03801b20c8049fe03801ba0cc049ff833c17c0af049807abf024c03e01100780139819c0c8049db82bc152093cf057828012601ecc056024011a08ad505d828013a09a,0x113e110c107f104210130fd40f980f590f0f0eea0e530dfc0d980d800d5b0d040c9e0c790c3a0bee0bb20b8d0b290ab60a770a2b09d4098b094f091308ee08a5081b07c40792076d073d06f406ab066105d605720551050704d504b3048e0444042503a7035d031302c702a4025b021f01e301a7015e011200e300b40078003c0000) else (0x37685c01e00a303701b00a0030e847173251744b0012e06482c014609103700f805e0120070012c0053823c0a3037016c0a004f01f007c036012007001362960023c0a301f007c03601900b804801c004d8a5d00b004bc1e20cf064828c13a091028013403da00c9058026412208cd505182400a004dc2051024d702000dc03b01c00c005e02d010003bc014606f02780be8c09e02f007e803241520a0048823b770354027b10ce7bb8d8a0139702b80dc03b01780b401da70ce6061028813ee916a419e0a304e023c0430007c83c41dc0e406a033c1534609e048023e8c0c1880146090018f203501a00b005682a414009104700434d036c1780a004e826805a01c00880369c06e034817809e04a024803ba11c5cb001c6097028c0dc03e01800bc05a01f0090038009c7051816809801f008803f3415a0a305080b23c05701f008003e0190076ee3588353771b14d6069c339833c09d7e0afe0ac04e004401bbb01abd042fc0bf05d828c13408002f013c05fd08e2e0a3037813c05fd0425e10007703401600a303f81ac0bc05b02780f805e02dd005f824411c088e2e170078028c100072037014009a030014eee362817c09e01faf051eee36281cfa01bb4147bb41f80a303e5d82c414609afc07803b41580a3ddc6c50bf03f810007f03701840bc05d02c80f803fbb41fc0a303f4001c40dc050027812406002900f80477683c0146070d380a304801c40c20510266102f815e8c1380900308087771b141ab1c030816c07601d0066e02ec14009d04d02336819c0a3030817c03f9c0a300900280099cc19c0a3bf00e8058028c110028d6067028c09c00ad3867306b833b6819c0a3009df806682f01600a30167203841bc0d4067833416209d,0x13e2137c12ae11fa116010b91070103410130f960f5a0f2b0ee20ebd0ea50e800e290dea0d910d2d0cfe0ce90cb70c3a0bba0b560a950a3e0a0209ab0986092d08e108c9084907fd073c070006730634061f05fa05d505a3057405380491045f03e203b00357033602fa02d5028b024201f901bd0198014c011000de00af00630000)) else (if page < 24 then (0x339835c1920a304f8264123de0cf051820405d9cc1780a3048814005e02c00f71736285f81fc0a303701780773a02d80f807803b01900ab62828c0be04fd386730b0028c0fa05e02780825806501e00c005a02add80a3b001f40c205b028013c0414601de847172c0071c14603b01780ac024004dda17c07f83c41bc0db067828c13e05501e6ee06a81680adbb81aa073ddc69b009f1709d028c0de06601f00f007602a00d71606a828f8b1a70ce60e406a6f027812ffc1fa0bb051d1824009e00fd880a3002fb02f81700b7051ff028c0de04f017dc01e008003e81c40dc050016f602b41540a404600b2c0028c09e01f009003c0091e02f013c05e02000f806b770354098048c4011e051817804001f00d0048009b101a8059026011f39828c09dde0cf047e4808003fc1f80de06b03501740b6051827c13407d03d00f807802f016803b5019e0be051827c12c091dda0ff06b02dc14609f01780b7fc1b609f04e825ba083fc1aa0b8051827c07c03601800b77683fc1ac0b9051827c06c02f016eed05180fc05e02dba0518138075fe0d705f02e016e0a301b6ed339828c0d4066d4067832014609f04e824403c010dd804edda170078028c0fa06e02800b6c20d405e82ec14604f01780b4039d08e2e1c7096035414605701e00bc05bd08e2e5800e3058414606e02780bc05a02000f8012500a803400d406002d0148023581a80cf05d828c14009c010e9c33981976c17c0bc05d828e3e0fe04001fc0dc06102b814007c0208f03e81b60bc05d828c0bc03a017808003800eff07d03c41a80cf05f028f501780b005181b80a004d01780b00236003881840bc050027813405e011b001f40c205e02801340412006c030816c0a004f026804401c00ce840a303981935019c0bc051814009a02f0165f8051824405801c,0x14c21469142d13c71361130a12d812721228121011b911a41124109710651040101b0f9b0f760f370f160ee70eb80e930e570e1b0db70d6e0d150cbe0c8c0c190bda0bb50b930a9e0a4809e209a6092608b30874084507ef07b00740072806c2065105d1052a04c60463043e0402038402ec0296021901a8015100d400a2003f0000) else (0x38b9bb8d8a67306f035019e0cd06402e815c0a304f827412006e030817809e04c02480ec05e01000751813c0760200077f83c41a80cf066828c13a07cc9013a05d00bc05a013bf017005182300dc05001800b34e19cc29c06e02f016c09e0110070034016009ce6160076836815a0a302780828c09e03b017003bc014609002780b801da70ce6161078028c12007103701780a00110077801c40dc06102f014009203001000268c12204f01d803afc0fe051817809e03b01758005180ec03e01b003001310028c072037fc07d83681740a3c906382fc12208ec9013a07f835018e0be05182800f403b016807b10028c132034ba00db067828c12201eff06f036c19e09f04e82476c1a80cf051824405c01e,0x88a0747070b06a8065c05f6055c04f604ba047103d7035a031e02c7026e023c020001c4012a00f800ac00560000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1558 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<4938 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.c6MidBank) i else 0x800000000040000000002000000000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004010a10004004008a001000000004002400092000800800000014000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4939 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4939 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4939 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4939 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4939 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4939 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4939 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4939 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4939 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4939 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4939 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4939 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4939 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4939 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4939 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<4939 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<4939 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<4939 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<4939 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<4939 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<4939 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<4939 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<4939 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<4939 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 22, refAt (1536+i.val)<4939 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1558) : refAt i<4939 ∧ rawSeed i=rootMask (refAt i) := by
  by_cases he0_12 : i<768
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<4939, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1558) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4939, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1558
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x32101994035e0bbe00d782b38035e0d1600d782e98035e15fe00d782508035e168a00d781d88035e17d600d783028035e177e00d783848035e0e8a00d7839e8035e0e6600d783978035e0f3200d783808035e0cae00d784ce8035e059600d782b08035e0b0e00d783728035e17de00d783768035e054600d781048035e05fa00d785f38035e16b202aa8054c0dfc01530bef0054c2d5c01530b230054c209c015308c70054c04a4015303830054c07640153042d0054c0e4c0153023101614029e043e00a780418029e03c600a782ef8029e05d600a783c18029e17de00a785968029e0f0a00a781d68029e014600a7842d8029e06c200a780428029e0ba600a780088029e15fe00a782508029e168a00a781d88029e078200a783808029e0cae00a784ce8029e011200a782568029e095200a780608029e17d600a783028029e177e00a783848029e0e8a00a7839e8029e0e6600a783978029e0f3200a783968029e166200a7839f8029e112600a781cd8029e06de00a785ab8029e06ae00a782c28029e0bba00a782ec8029e0ace00a783be8029e09ce00a782a88029e02b600a780ae8029e01ae00a7805c8029e016e00a7858f8029e182200a786138029e180a00a785918029e15ee00a784638029e107600a785b78029e181e00a780548029a07830beb01e0c181407830bbf01e0c1c240783074501e0c1cf40783073301e0c1cbc0783079901e0c2cc40783073f01e0c1c040783039b01e0c2fbc07830b5701e0c1774078305d901e0c2c6c0783062b01e0c146c0783082701e0c1df40783015b01e0c057407830c27058f40ec60e0203b1838b80ec60db203b184db81c6a002303610008c2fac002306050008c2efc002307090008c1d140023073d0008c1ccc0023072f0008c1e6400230b310008c1cfc002307010008c0e6c00230bef0008c2cb4002305d30008c177c00230aff0008c1284002305dd0008c1764002303770008c0044076307d501d8c02140763077d01d8c26140763062b01d8c266c076306d901d8c27cc0ecd03ad80c780eb6013a03ad85df80eb60e1203ad83a280eb60e7a03ad839980eb60e5e03ad839680eb6166203ad839f80eb60e0203ad81cd80eb617d603ad85ab80eb60ace03ad85c080eb615ee03ad841d80eb60d0603ad81cf80eb6020203ad800682032073f0beb01cfc1814073f0bbf01cfc1c24073f074501cfc1cf4073f073301cfc1cbc073f079901cfc1c3c073f088b01cfc2e04073f070101cfc2fbc073f05d301cfc177c073f0aff01cfc1284073f0b5701cfc2f14073f06ff01cfc2d14073f071b01cfc1274073f09b701cfc1b64073f020d01cfc2c0c073f0c2301cfc2454073f0b1d058f40bae031e02eb806080bae17d602eb830280bae177e02eb838480bae0e8a02eb839e80bae0e6602eb839780bae0f3202eb839680bae166202eb839f80bae112602eb838080bae073602eb81b780bae0ba602eb82ef80bae15fe02eb825080bae16ae02eb82b380bae0aca02eb82b080bae0ab202eb828080bae0a1602eb82ad80bae075202eb823b80bae165e02eb85f180bae136e02eb84cd80bae0e1602eb836c80bae153202eb837f80bae0f1e02eb85b880bae010202eb805c80bae123a02eb842d80bae184602eb810681c3a0107021f0041c2efc010707090041c1d140107073d0041c1ccc0107072f0041c1cb401070b310041c1cfc010708930041c1c040107039b0041c2fac010705df0041c1774010705d90041c159c010705650041c158401070b610041c2e0401070b550041c0254010706f30041c1a04010700830175c020405d704bd0175c1df405d707830175c142c05d703a903c74087e17de021f85ab8087e1662021f82ef8087e0ace021f82e98087e182a021f860e8087e1126021f86148087e06aa021f84878087e1076021f84148087e112e021f858c8087e15ee021f81e28087e0782021f81e38087e076e021f81d88087e0e5a021f83868087e0f06021f83978087e1676021f83998087e0e7a021f83a28087e0e12021f85868087e16ca021f86158087e073e021f810f80bae012a02eb817580eb601060ba881cfc30ac073f056701cfc3054073f0b5701cfc30a4073f083b01cfc2bdc073f072d01cfc1cbc073f073301cfc1cf4073f074501cfc1c24073f0b6501cfc2fd4073f05d301cfc177c073f0aff01cfc1284073f03c101cfc2d14073f049d01cfc2d7c073f0bef01cfc0f14073f070d01cfc3074073f03c701cfc1e0c073f0b3b01cfc243c073f090b01cfc224c073f05dd01cfc1764073f0b1f01cfc28dc073f077d01cfc0bac073f00f101cfc063c073f0b7f01cfc13c4144d02eb82e980bae0bbe02eb857f80bae094202eb860a80bae16ae02eb861480bae107602eb81e080bae168a02eb824e80bae0eb202eb824d80bae0e9a02eb83a080bae0e7202eb839880bae17de02eb81e280bae0e1a02eb860e80bae078e02eb83c180bae167602eb81d680bae073e02eb848780bae112602eb859880bae0ace02eb82b280bae0ac202eb804a80bae0de602eb804080bae00da0790810fc0ddc043f0bf5010fc177c043f0567010fc1a3c043f05d3010fc2bfc043f04a1010fc2d5c043f01e3010fc2fe4043f0867010fc2e3c043f0393010fc087c05d70bb50175c1adc05d707610175c0d3c05d700d90175c04440f71021f82ef8087e0ace021f83478087e072e021f84328087e05fa021f84338087e066e021f81c88087e071e021f82e98087e0db2021f82ee8087e0bb2021f81108087e043e02eb84ce80bae062a02eb8175826ea185705670615c305418570b570615c30a41857083b0615c2bdc1857072d0615c1cbc185707330615c1cf4185707450615c1c2418570b650615c2fd4185703c10615c20a4185703b70615c177c18570b0d0615c1a3c185705d30615c2fbc185703c50615c1c3418570c1d0615c0f1c185707830615c2cec18570aff0615c128418570b450615c127418570b190615c0dbc18570b310615c1d4c185707cd0615c161c1855) (ReplayFast.packedGroup 3 0xa78053802a60f8a00a985b8802a609da00a98068802a60efa00a982a8802a6016e00a98608802a6180a00a9801782bda014f05d30053c087c014f00830053c028c014f05df0053c0bac014f07830053c0eb4014f085b0053c0044014f0aff0053c1284014f0b450053c0ec4014f0beb0053c1814014f0bbf0053c1c24014f07450053c1cf4014f07330053c1cbc014f07990053c1c04014f06570053c2674014f02cb0053c1584014f05870053c1b94014f03610053c0214014f038b0053c2fbc014f0b2d0053c1e14014f01e30053c072c014f0b310053c1cfc014f08930053c0e6c014f04d70053c029c0153054b0054c02a4078b00d701e2c2c7c078b016301e2c2cac078b08ef01e2c21b4078b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xa780428029e17e200a782568029e095200a785f78029e165a00a783c28029e03c600a780608029e013a00a785df8029e0e1200a783a28029e0e7a00a783998029e0e5e00a783968029e166200a7839f8029e112600a783808029e073600a781ce8029e06de00a785ab8029e0bba00a782ec8029e0ace00a7832b8029e133a00a781bf8029e0782) (ReplayFast.packedGroup 1 0x29e0ba600a7810f8029e010600a780518029e0bbe00a781758029e0f0600a781d68029e10b600a780088029e15fe00a782508029e168a00a781d88029e06c2))))
def a0 : List (Nat × Nat) := [(8,0x1d08e2e12c051813809a03c01800b405400b), (65,0xe2e12e05181b807600e), (83,0x38b835019e0a303700ec06002a0070030016004), (107,0x5f01fe0f1076035019e0a302a813809803c), (271,0x51813c07600e), (373,0x25e0a303981b809c03b), (463,0xb8028c0dc04e026012006002c), (470,0x97828c0dc04e01800b001c00b), (472,0xd600e406a033009c04c)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6050044c1cac0113021f0044c2efc011307090044c1d140113073d0044c1ccc011307710044c014401130b310044c1cfc01130bef0044c05dc011305550044c0224164501bf8598806fe043e01bf85df806fe0e1201bf83a2806fe0e7e01bf803c806fe10b601bf8041806fe17d601bf8302806fe0e7a01bf8399806fe0e5e01bf83cc806fe0e5a01bf8449806fe0e0201bf81cd806fe17de01bf82e9806fe0bbe01bf857f806fe094201bf85ab806fe0ace01bf82b2806fe0ac201bf85ee806fe0e1a01bf85a2806fe09c601bf826e806fe0d4e01bf823a806fe07b601bf856b806fe17e201bf81d8806fe13f601bf84db806fe0ece01bf83ef806fe011a01bf80f0806fe017e01bf8282806fe163601bf8536806fe0a3601bf8165806fe0dca01bf83c7806fe15aa01bf8217806fe0d1e01bf8118806fe058601bf81c9806fe011201bf8591806fe118e01d68044c2fac011306050044c2efc011307090044c1d140113073d0044c1ccc0113072f0044c1e64011308850044c1c040113039d0044c219c18110051810f80146177e00518384801460e8a00518041801460e7a00518399801460e5e005183968014616620051839f801461126005183808014617de005182e9801460bbe0051857f801460942005182b3801460aca005182b08014600a2008985ee802260e1a008985a28022609c60089829f802260a86008983538022607b60089856b8022613f6008983b38022614da008983c78022601020089804a802260146008980df8022610b6065c8041c2cc40107073f0041c1cf401070beb0041c217c01070b8105aa4014601060051859880146043e005185df801460e12005183a2801460e7e005180df8014600f20051810f801460106005180df8014610b6005181b0801460146005180288022609660089825a80222037f018f00dfc0274037f0bbf00dfc1c24037f074500dfc1cf4037f073300dfc1cbc037f072d00dfc2cc4037f073f00dfc1c04037f039b00dfc2fac037f0b5700dfc159c037f0b8100dfc2bdc037f083b00dfc1a0c037f039f00dfc0404037f0c2300dfc0d0c101900518028806fe0bbe01bf810f806fe010601bf8175806fe0f0601bf80f1806fe018201bf804e806fe17d601bf8302806fe177e01bf8384806fe0e8a01bf839e806fe0e6601bf8397806fe0f3201bf8396806fe166201bf839f806fe112601bf8380806fe073601bf81ce806fe06de01bf85f7806fe0ba601bf857f806fe094201bf85ab806fe06ae01bf82ee806fe0bb201bf82b3806fe0aca01bf82b0806fe10b601bf8612806fe161e01bf83c7806fe0cae01bf84db806fe152e01bf8536806fe01a601bf825d806fe0efa01bf8572806fe14ae01bf83b3806fe178a01bf837f806fe093a01bf81d8806fe133a01bf8385806fe06fe01bf8165806fe0dca01bf80df80cb61646032d846380cb60372032d805b80cb603aa032d81a780cb60706032d809480cb60586032d860280cb6085a032d819680eb615ee03ad844280eb611de03ad841d80eb60d6603ad81a180902037f056100dfc1c04037f09b700dfc195c037f099d00dfc1b94037f0beb00dfc1814037f0bbf00dfc1c24037f074500dfc1cf4037f073300dfc1cbc037f079900dfc0b2c037f036100dfc072c037f018f00dfc028c037f009f00dfc2fbc037f0b5700dfc177c037f056700dfc1a2c037f00d700dfc2c7c037f015b00dfc0214037f0b7f00dfc0d0c037f037900dfc2c74037f02a300dfc221c037f0c0500dfc300c037f0b2700dfc20a4037f005f00dfc23bc037f034f01204035e17d600d783028035e177e00d783848035e0e8a00d7839e8035e0e6600d783978035e0f3200d780538035e0a2200d782878035e01ae01bf817a806fe184e01bf81c5806fa014f0bef0053c2d5c014f08db0053c210c014f0c27058f401460bbe0051810f80146010600518175801460f06005180608014601460051806680146013e005185f5801460c0a005185df801460e12005183a2801460e7a00518399801460e5e005183cc801460e5a00518598801460e7e005184498014606de005185f7801460ba60051857f801460942005185ab801460ace005181d68014610b6005180088014600a200a780058029e098200a7857b8029e016e00a7805380f16168a03c581d880f160b0e03c5805480f160b5603c583ec80f16180a03c581a980f16105203c5856a80f1600be03c5809480f16069603c5859180f16078203c5843180f1611b603c5842180f16184e0b1e81e0c1d140783058501e0c16040783036d01e0c303c0783074901e0c21cc051500a982e9802a60bbe00a9857f802a6094200a985a2802a60e0200a981cd802a6073a00a982ee802a60bb200a984ce802a613f600a9832b802a60d4a00a9837f802a60e3a00a98068802a60ec200a980de81df2014f085b0053c2cc4014f0bbf0053c1c24014f07450053c1cfc014f07010053c0e6c014f039d0053c174c014f05df0053c2bfc014f04a10053c1774014f05d90053c168c014f05a50053c2e7c014f0bc50053c1d8c014f00d10053c06f40ef90051810f80146010600518051801460bbe00518175801460f06005181d68014610b6005180088014606c200518060801461662005185df801460e12005183a2801460e7e00518449801460e02005181cd80146073a005181b7801460ba60051857f801460942005182ee801460bb20051804280146014e005182d1801460b4a005185cf80146178a005183b18014601a200518028802a60efa00a982a8802da014f021f0053c020c014f00a30053c177c014f02eb0053c1e0c014f03ad0053c216c014f00110053c0304014f0b310053c2efc014f07090053c1d14014f073f0053c224c014f07010053c0e6c014f039d0053c0dbc014f05d30053c2bfc014f04a10053c1774014f05d90053c2d14014f03b10053c161c014f00a70054c11bc01530a650054c1c74015307d90054c1bfc015305ab0054c0344015307610054c1df4015301bd0054c0144016d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x39b0046c0144011b05470046c020c011b073d0046c1ccc011b072f0046c1cb4011b08930046c0e74011b036f0046c2fbc011b05d30046c177c011b0aff0046c1284011b03570046c1774011b05d90046c159c011b05650046c1584011b0c250046c2f7c011b02eb0046c1e0c011b077d0046c05dc011b016b0046c153c011b0b230046c2c7c011b00870046c0214011b04b50046c1304011b0b0f0046c1e3c011b06570046c26dc011b0a6d0046c12f4011b00d30046c1d54011b0ae50046c295c011b07670046c2014011b049d0046c2f14011b01cb0046c1d5c011b00d7038540226037e0089859880226043e008985df802260e12008983a2802260e7e0089803c8022610b60089838080226073600898028802260a8e00898449802260e7a008983998022606de008985f7802260c0a00898395802260bbe008982ee802260bb2008980468022601460089805f80226100a008985ef80226097a00898175802260f06008983be8022602ee008982aa8022616460089805c80226065a008983b8802260112039f82d180e7e127a039f85db80e7e014a07488196c087c065b0bbf0196c1c24065b07450196c1cf4065b07330196c1cbc065b072d0196c2cc4065b073f0196c224c065b07010196c0e6c065b05d30196c177c065b0aff0196c1284065b0b570196c0d4c065b08290196c3044065b03a50196c2f4c065b06570196c1d9c065b0b1b0196c147400ad02eb81b780bae0ab202eb82ad802e20113) (ReplayFast.packedGroup 1 0x11b00890046c06fc011b0b310046c087c011b0bbf0046c1c24011b07450046c1cfc011b00790046c216c011b03610046c1c04011b))))
def a1 : List (Nat × Nat) := [(40,0x5181b807600e), (65,0x1880146031), (68,0x12d05180ec05a00e), (70,0x13a05180ec05a00e), (83,0x3fc1a80cf066828c13a081), (84,0x74238b83681a80a303d813809803b), (223,0x71605180ec05a00e), (373,0x27407301f00f007602a), (480,0x64807f828c12c039)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5185208014617020051825f80146098a005185f1801460f06005185ee8014617d20051804180146073a0051849e801461152005184498014606de005185f780146165a005182ee801460bb2005185398014601a2005185f2801460efa005180de80146016e0051805f80146010a005181c58014602b6005180ae8014613060b1e8017c2fbc005f0b2d0017c2fac005f0b570017c0e14005f05d30017c177c005f0aff0017c1284005f0b310017c1774005f05d90017c159c005f05650017c1814005f05610017c087c005f07010017c2efc005f039d0017c0e6c005f07090017c1d14005f073d0017c1cfc005f07330017c1cbc005f072d0017c1e64005f00830017c0144005f05470017c00bc01130b810044c1c3c01130af70044c222c0113083b0044c0224014f03a70053c2d9c014f09870053c2f74014f0be30053c0d0c014f07830053c2fa4014f077d0053c155c014f016b0053c2c7c014f098f0053c210c014f008d0053c2f14014f0b710053c29cc014f00d30053c1a0c014f06bd0053c2f94014f078f0053c149c0f59008d85ab8023602020b728044c2d5c011305670044c087c01130bbf0044c1c24011307450044c1cf4011307330044c1cbc0113072d0044c2fac0113002f0044c2e0401130af70044c20ec011306050044c1e640113070f0044c222c011307010044c0e6c011300510044c151c0113038d0044c2cc40113073f0044c2fbc0113057f0044c160c011305df0044c1774011305d90044c174c011300890046c1e0c011b008d0053c2994014f04750053c1c34014f077d0053c155c014f016b0053c1554014f054f0053c2c7c014f09150053c272c014f0b030053c2704014f0b2b0053c1c5c014f03430053c210c014f011b0053c040414a1008d85f5802360c0a008d85df802360e12008d83a2802360e7a008d8399802360e5e008d83cc802360e1e008d8445802361702008d8380802360afe008d82c1802360ac2008d82e9802360cae008d84db80236133a008d836c802360596008d8372802361692008d8106802360482008d85e5802360b96008d8118802360b3a008d85ac80aaa01130b570044c159c0113021f0044c2efc011307090044c1d140113073d0044c1ccc0113072f0044c1cb401130beb0044c00bc01130b810044c2bdc0113083b0044c1814011307990044c1c3c0113088b0044c020c01130b310044c1cfc011308930044c1c040113039b0044c0dbc011305d30044c177c01130aff0044c1284011305650044c1584011305590044c14040113050b0044c156c011303a90044c11dc01130b2f0044c195c011309b70044c266c0113070b0044c2674011306d90044c2a64011306ff0044c0b2c01130b490044c08340113078f0044c1a0c011302410044c0204011300bb0044c0d3c0169002f810f800be0e02002f81cd800be00a2002f82a3800be071a002f85df800be0e12002f83a2800be0106002f85f5800be0c0a002f839e800be0e66002f8397800be0f32002f8396800be1662002f839f800be1126002f81b7800be17de002f82e9800be0bbe002f857f800be0942002f85ab800be0bba002f82ec800be0ace002f82b2800be0ac2002f842d800be00f2002f80df800be0112002f8046800be017a002f8067800be0176002f8060800be100a002f825e800be0422002f83be800be0f06002f8280800be0a16002f81d4800be08ee002f8597800be17c6002f83c7800be0cae002f84db800be1336002f8385800be133a002f836c800be0dfe002f8165800be0dca002f85b8800be09da002f80178029e01ae00a780058029e014e02f5857b80bd6164602f5860280bd6105202f5809482f0a005f03610017c159c005f05d30017c0214005f038b0017c0a8c005f002f057b40a8e041202a3837480a8a014f0beb0053c1814014f0bbf0053c1c24014f07450053c1cf4014f07330053c1cbc014f07990053c174c014f07010053c26dc014f06d90053c029c05eb05df017ac159c05eb068b017ac158405eb0657017ac267405eb06e5017ac1cb405eb00d7017ac002c05eb0af7017ac1ba405eb039f01554084606c2021181c680846177e02118384808460e8a021180418084617d602118302808460e7a02118399808460e5e021183cc808460e5a02118598808460e7e021185f7808460ba6021182ef8084615fe02118250808460ace021182b2808460ac20211829b8084602ee021180b5808460aaa021182a7808460f060211858f80846010e0211804280846096a021181a18084605ea021182dc808460b4a021182de8084616ce02118238808461006021183c78084614920211800580846110a0211857b8084604220990817ac2efc05eb0709017ac1d1405eb073d017ac1ccc05eb072f017ac1cb405eb00d7017ac0d0c05eb0bef017ac2c7c05eb0b23017ac219405eb0083017ac2fac05eb0605017ac1e6405eb0701017ac0e7405eb05d3017ac177c05eb0aff017ac128405eb0b57017ac177405eb0567017ac159405eb0561017ac2d1405eb032d017ac1e3c05eb0011017ac002c05eb03b1017ac2bdc05eb0587017ac0acc05eb0887017ac246405eb0309017ac085c05eb02f501d6c2cac075b084301d6c0e7c075b05ab01d6c170c075b05c501d6c0cac129d039f83a280e7e0106039f839e80e7e0e66039f85ab80e7e0fb2039f84ce80e7e0422039f860280e7e1052039f802f80e7e10c6039f81a580f02065b08650196c2fac065b06050196c2efc065b07090196c1d14065b073d0196c1ccc065b072f0196c1e64065b07010196c174c065b05df0196c2bfc065b04a10196c2d5c065b03570196c159c065b04c70196c0f64065b0b630196c2f84065b06570196c1a2c065b099b0196c1c5c065b0c270196c0cb4073f07e701cfc20a400bd032d81ca80cb6133a032d85f580cb60c0a032d83a280cb60e7a032d839980cb60e5e032d83cc80cb61662032d839f80cb617de032d811880cb6176e0bba806bc159c01af0565006bc158401af04c9006bc13040f1d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb650028c1e0c00a307850028c1c0400a307090028c0e6c00a307450028c12e400a3073d0028c020c00a307330028c1cbc00a3072d0028c2fa400a3078f0028c007c00a300190028c131400a307710028c2bdc00a30b810028c0144010b0bc50042c0044010b09970042c0784010b00bf0042c2c6c010b062b0042c146c010b098b0042c2f7c010b00a50042c209c010b0bb105d94014617d600518209801460ace005182e9801460bbe0051857f8014609420051858b8014616ca00518384801460e8a0051839e801460e6600518397801460e5a005185988014608b200518017801460c9e005185b38014616d6005183808014607360051825c801460aca005182b0801460f1e0051800c8014615ee) (ReplayFast.packedGroup 2 0x28c00bc00a3064f0028c0dbc00a30bef0028c2cb400a30beb0028c174c00a305df0028c2bfc00a304a10028c181400a3072b0028c2d5c00a30b310028c159c00a305650028c158400a305a30028c116400a3093d0028c2c5c00a30b670028c2f7400a30be30028c2dac00a308930028c22a400a3))))
def a2 : List (Nat × Nat) := [(23,0x28c07600e), (40,0x35414603b), (70,0xd5051824009a011), (337,0x1d80e406e035019e0cd065027412204c)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x198397800660e5a001983cc8006615ee001984458006600360019800c802160ee2008583c780216110a008581ec8021616c6008585f0802160cae008584cd802160e2e008584ce80216041a008581658021604620240803fc004400ff05d3003fc177c00ff0aff003fc128400ff0051003fc2d1400ff049d003fc1d6400ff049b003fc1d3400ff002f003fc2fac00ff0b31003fc2dac00ff0bd5003fc1d0c1701001182e9800460bbe0011857f8004609420011802880046168a0011824e800460eb20011824d800460e9a00118017800460c9e001185f580046166200118008801fe00fe008585b58021617aa0085839f8021607ae00858206802160e86008581a3802160e8a00858399802160e120085839780216161a008583a9802160e5a008582c3802161792008585d38109a00ff05df003fc004400ff007f0042c1e0c010b085b0042c174c010b0aff0042c1284010b00510042c2d14010b002f0042c193c010b03450042c0dbc010b0bef0042c2fac010b06050042c1cac010b0b570042c2cc4010b05dd0042c1764010b07010042c2efc010b039d0042c0e6c010b07090042c1d14010b073d0042c1cfc010b07330042c224c010b00790042c1cbc010b07990042c0214011305ab0044c27ec011305c30044c195c011305c70044c1a94011306ff0044c2c1401130b0f0044c1c74011307610044c1a9c011300d10044c007c011304c50044c1c340113077d0044c1dc4011300a90044c2214011302470044c02dc011308670044c079c01130b230044c231c011301770044c047c1459008585f5802160c0a008585df802160e12008583a2802160e7a00858399802160e5e008583cc802160e5a00858598802160e7e0085844980216010600858017802160e02008581cd802160972008582e9802160022008582ef8021615fe008582508021600a2008585a2802160762008582c38021610b60085832780216068a008581b78021617de008585ab802160ace008582b2802160ac2008584ce802160fb20085804280226068e008984438022604120089837480226156e00898602802260436008984c88022612420089841480226003e0089819f802260dbe0089858f802260e6e008983c780226180e0089846d80226184a0089842980226019e08628042c0144010b099d0042c0dfc010b05d30042c0044010b05df0042c2bfc010b04a10042c2d14010b03b10042c161c010b07d90042c2fac010b06050042c2efc010b07090042c1d14010b073d0042c1ccc010b072f0042c1e64010b072d0042c020c010b0b310042c1cfc010b002f0042c1c04010b039b0042c12e4010b064f0042c0d14010b036f0042c1cac010b0b570042c0d5c010b05670042c1594010b05610042c2bdc010b083b0042c2d2c010b00190042c1dc4010b078f0042c2214010b02310042c2f84010b0c250042c2844010b06ff0042c02ec010b08d10042c2dc4010b04ed0042c2d440051007f8028801fe005e007f8327801fe17de007f82e9801fe0bbe007f857f801fe0942007f8598801fe0ace007f82b2801fe0ac2007f8280801fe0a16007f8299801fe0a6e007f822e801fe165e007f85d4801fe16d6007f8385801fe0e12007f8380801fe0e3a007f837f801fe0e8a007f81ce801fe0736007f832b801fe01a6007f839e801fe133a007f8399801fe0e5e007f8396801fe0f1e007f800f801fe0032007f860282bda002300510008c00bc002305d30008c177c00230aff0008c128400230b310008c004400ff0783003fc117400ff0b2f003fc2dac133500118028800460ba6001181bb800460db20011826e800460bbe0011857f800460942001185c2800460022007f803f802160736008583068021613e600858315802160ece099a803fc174c00ff0bef003fc137400ff070d003fc014400ff0377003fc1b6400ff05df003fc2bfc00ff04a1003fc2d1400ff049d003fc1d6400ff049b003fc1d3400ff002f003fc193c00ff0345003fc2fac00ff0b57003fc2cc400ff05dd003fc159c00ff0565003fc1c0400ff0703003fc2dac00ff0647003fc1fd400ff0bd5003fc038c00ff063b003fc1cfc00ff03d7003fc103400ff0743003fc221c00ff06e9003fc2da400ff0745003fc1ccc00ff044b003fc1c2400ff072f003fc213400ff0b65003fc1cb400ff0bc9003fc109c00ff0c01003fc1a3c00ff099d003fc1d8400ff0599003fc0a5c00ff0bff003fc044400ff02ad003fc0ffc00ff0bfd003fc225c00ff062f003fc07b400ff0195003fc304c00ff02fd059a400460ba6001185f78004609ba001183868004600a2001181bb800460db2001182ef8004615fe0011825080046168a0011824e800460eb20011824d800460e9a00118017800460c9e001181a28004616ae00118598800460bba001182ec800460ace001182b2800460efa0011803f8004602be00118008802160e02008583818021616d600858323802160fea008585ea8021601c60085831d802160e7e008581eb802160e8600858374802160e8a00858399802160e12008583978021616ca00858396802161792008582138021618020085834780216133a008583b0802160b320085814b8021617fe0085808880216037a008581568021607fe008583df8021617fa0085844b818ba002305d30008c2fbc002304dd0008c1c34002305d90008c17740023077d0008c01fc00230b2d0008c177c00230b850008c1e14002300510008c0ddc002306d90008c216c0023002f0008c0d1400230beb0008c2bfc002304a10008c18140023072b0008c2d5c00230b310008c159c0023039d0008c0e6c00230afb0008c27cc002309b70008c2c34002307090008c1d140023073d0008c1cfc002300830008c1ccc00230b6b0008c224c0023072f0008c266c002304110008c2c240023072d0008c1d9c0023001f0008c0064002304c50008c0044010b0b1b0042c146c010b07710042c2bdc010b01e10042c02fc010b08850042c08c4010b0c0b0042c2f7c010b02490042c0b74104d) (ReplayFast.packedGroup 3 0x2f85c0800be0e66002f8397800be0e5a002f857b800be0c0a002f83cc800be0022002f85d6800be0e1e002f8478800be1662002f839f800be0e02002f82e9800be0bbe002f857f800be0942002f85ab800be0b0a002f82c1800be1652002f8149800be1606002f846a800be1502002f85a2800be0db2002f81d8800be136e002f808082e0a00330011000cc161400330583000cc21fc0033022f01494004617d6001182e9800460bbe0011857f80046094200118302800460e5600118598800460ace001182b2800460ac200118017800460c9e001180288004600220019803f800660e02001985df80066073600198384800660972001983a2800660e7a0019839f800660e66001985c0800660e1e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5670028c1cf400a307330028c1cbc00a3072d0028c2bdc00a30b310028c1cfc00a3001b0028c2d5c00a3083b0028c020c00a3039b0028c174c00a305df0028c2bfc00a304a10028c0e9c00a30b670028c023400a30bc50028c29cc00a306830028c2f9400a300610028c04841785002f82b3800be17d6002f85df800be0e12002f83a2800be0e7a) (ReplayFast.packedGroup 0 0xa3))))
def a3 : List (Nat × Nat) := [(8,0x14603b), (12,0xbc05d828c13e09d), (23,0x51826809c02c), (40,0x188038e0d5051824003e01a)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7f802b801fe010a007f809a801fe00fe00a5828c81a6a011300510044c00bc011300110044c0234011305830044c1614011302930044c2d5c01130bef0044c0a34011302950044c2c8c011301250044c2cb4011308c70044c2cf4011301ed0044c21fc011303570044c2fec011307e70044c0edc011307330044c20ec010900518017801460022005185f7801460ba6005182ef8014615fe005182508014616ae00518598801460afe005182c180146069e00518028802260e7a008983a2802260e12008985b280226162e0089859780226168a008983c180226093a008983ac8022616be008985ed802260936008983a6802260e8e008983a18022616d60089859d8022600c2008980468022617f60089804480296010a00a5809e80296029a00a580ca80296014a00a781178029e084600a781db8029e107e00a784068029e068600a785e58029e138200a781c58029e122a0b7e8052c0d3c014b00610052c0224014b05d30052c177c014b0aff0052c1284014b0b650052c2c5c014b0b450052c1274014b07590052c126c014b074d0052c1d04014b07390052c1cc4014b0bdb0052c2cbc014b07830052c2cec014b0b6b0052c18dc014b0b570052c2d7c014b0bf50052c1d44014b0be10052c2fac014b03570052c159c014b05650052c1584014b079b0052c101c014b03b30052c08e4014b083f0052c2034014b099d0052c1d84014b002b0052c0dec014b0c210052c28bc014b078f0052c00040f99008d85f5802361112008d84788102a01130b570044c20ec01130b190044c08bc076d008582e9802160bbe0085857f8021609420085839e802160e8a008583848021616ca0085858b80216168a0085824e8021617b600858597802160f0600858598802160eb20085824d802160e9a008583a1802161676008585b5802160022008583a38021616ae008585af8021617ea008585f780216070a008585f9802161656008585eb8021616460085846380216026a0085831780216010a008980448023603d6008d8046802960ec200a58088802960a4200a583e68029609d600ec8046c23ac011b00110046c2fac011b032505c84022616ae008985f780226164600898463802260ba6008982ef8022615fe00898250802260e7a008983a2802260e12008985b280226162e008985a280226093a008985ed80226165e008983c1802261662008983ac802260936008983a6802260e860089859d80226165a008983c28022617ea008984d18022613ea0089828b802260a46069a8042c2cc4010b05d30042c177c010b0aff0042c1284010b073d0042c1d14010b07090042c2d94010b0b170042c2d14010b049d0042c1d64010b049b0042c1d34010b07430042c2fbc010b0b230042c2244010b0b570042c231c010b0bdb0042c2cbc010b07830042c2cec010b0b5f0042c2fd4010b01df0042c2e4c010b09f50042c148c0d35006182e9801860bbe0061857f801860942006185b280186162e006185a280186093a006185ed80186165e006183c1801861676006185ab8018616be006185fa8018617de006181c28018610520061844780186178e006180a08018603be006185f9801861656006185eb8018616460061846380186026a00618592818ba00a3034f0028c004400a30beb0028c174c00a305df0028c2bfc00a304a10028c0d5c00a306050028c1ccc00a3072f0028c1e6400a300610028c2c5c00a304670028c2d9400a3022f0028c1c2400a307e70028c1d1400a1006180178018616ae006182b38018617d6006185c0801860e6600618397801860e5a0061857b8018601f60061841d801860c0a006183cc8018617aa00618387801860022006185f7801860ba6006182ef8018615fe00618250801860e5600618598801860afe006182c180186168a0061824e8018600c2008583b880216045e008581188021608ae008583898021608d600858236802160e1200858386802160f06008585b2802161676008585fa802160ec20085803f80216122a0085858f8021618320085860f8021615fa0085810682f2a00c305d30030c177c00c30aff0030c128400c30b450030c127400c307590030c126c00c30beb0030c181400c307330030c1cbc00c307990030c1c3c00c30b810030c0d3c00c3002f0030c004400c300510030c1d1400c307470030c1c2400c302350030c2d9400c30bdb0030c1d8400c3007f0030c0d9400c1007f8017801fe16ae007f82b3801fe17d6007f85c0801fe0e66007f8397801fe0e5a007f857b801fe01f6007f8387801fe0c0a007f83cc801fe1116007f85ea801fe0afe007f82c1801fe1606007f84e0801fe0bfe007f83a9801fe0686007f81c582e1a00c305df0030c174c00c30aff0030c128400c30b650030c2cbc00c307830030c2d5c00c301270030c159c00c307330030c1cbc00c3072d0030c2bdc00c300fb0030c2f5400c30bef0030c177400c305d90030c245400c309310030c2c7c00c30c1b0030c1cdc00c308db0030c28ac00c30c190030c2e2c00c30b2103e64014616ae0051801780146024e005181a9801460ace005185f580146170200518399801460e5e005183968014615ee0051807d80146107600518387801460c0a005183cc801461116005185ea801461662005182bf801460b060051839f801460106005184c98014600c2005180c5801460c4a005181a18014613820051861180146122a0b6c8017c0044005f0bef0017c2fac005f0b570017c0e14005f05d30017c177c005f0aff0017c1284005f0b310017c0d5c005f05670017c1814005f07010017c2efc005f0bad0017c0e6c005f07090017c1d14005f073d0017c1cfc005f00830017c1ccc005f0b810017c1c3c005f072f0017c23c4005f072d0017c1e64005f0af70017c20ec005f00190017c1f9c005f001b0017c00bc00a3034f0028c08d400a30051003fc2d1400ff0afb003fc267400ff0377003fc2c0c00ff09fb003fc195c00ff0915003fc1bfc00ff0b11003fc2c7c00ff0b71003fc236c0d7d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xb57003fc2fbc00ff028d003fc0a5400ff0b23003fc049400ff0b2d003fc231c00ff0b3d003fc07bc00ff01db003fc2f3c00ff087f003fc2fac00ff0605003fc1cac00ff0567003fc01fc011307090044c1d140113073d0044c020c011307330044c2e0401130c230044c1cbc011307710044c0d0c0113072d0044c20a401130981057b401fe00a2007f8017801fe0022007f8046801fe0b06007f82c2801fe0526007f85ab801fe17de007f8146801fe052a007f8591801fe024a007f8596801fe118e007f859e801fe03da007f80ef801fe16d6007f843f801fe06e6007f8594801fe070a007f82e9801fe0bbe007f857f801fe0942007f85b2801fe162e007f85a2801fe093a007f8044801fe1052) (ReplayFast.packedGroup 2 0x8980178022617d6008982e9802260bbe0089857f802260942008985ab802260ace008985b88022601e60089807d80226178a008985a280226093a008985af802260e12008983a2802260e7a0089839980226170200898397802260e5a0af6803fc014400ff002f003fc004400ff008d003fc160c00ff0585003fc0a4c00ff))))
def a4 : List (Nat × Nat) := [(23,0x28c09c02c), (40,0x28c13602c), (48,0x19cc1760a302780bc03e01a), (63,0xbb051814005e02c), (66,0x5f90b0028c09e020), (68,0x28c0a202c), (70,0x5e82ec14602c)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7850053c2fd4014f0b0d0053c2d5c014f03b70053c1ba4014f02090053c029c015308bf0054c234c0153086b0054c220c01530b3d0054c085c01530b230054c268c015304290054c08d401530bbd0054c067c015307610054c2ce4175100a785df8029e028a00a780288029e011a00a783998029e010a00a784868029e121600a782e98029e0bbe00a7857f8029e094200a785b28029e162e00a785a28029e093a00a785ed8029e165e00a783c18029e167600a780f18029e039600a780c78029e16ae00a785af8029e17de00a785968029e0f0a00a785868029e005e00a780088029e0b0a00a782c18029e0bba00a785ca8029e052200a783b08029e072600a7840a8029e165600a783008029e022600a785d18029e10ca00a780e18029e071e00a7848c8029e05fa00a781c581fc2014b0b570052c225c014b03550052c174c014b05df0052c2bfc014b04a10052c2d94014b0b170052c2c34014b0beb0052c0064014b087f0052c2c64014b0b990052c0fec014b022105dc4023617d6008d81ab802360c0a008d8397802360fce008d800c81e6200a301e30028c051400a305d30028c177c00a30aff0028c128400a30b650028c2c5c00a30b450028c127400a30bbf0028c2fd400a300110028c2fbc00a30b2d0028c2d5c00a305850028c160c00a308290028c018400a30bf30028c0d3c00a30b2b0028c0a4c00a30bd70028c2cf400a308c70591400160ba6000582ef8001615fe000582508001616ca0005858b80016168a0005824e800160f9a000581ba800160ea6000585df8001617ea000580088001617d6000585ab8001616620005822b80016081e000585b580016000a00518028802360112008d804f80236013a008d800080236077e008d803f802360412008d81a9802361052008d84c980236069e02408044c174c011305df0044c2bfc011304a10044c2d9401130b170044c2d140113049d0044c1d640113049b0044c0044011307470044c1cf4011307330044c1cbc0113072d0044c2efc01130bdb0044c2cbc011307830044c2cc4011304570044c2cec01130bef0044c00bc01130baf0044c217c01130b6b0044c18dc011307510044c2f84011305dd0044c1764011305670044c1594011305610044c2534011306f30044c02540113077d0044c01b40113007b03c74000616ae0001841d80006068e000182e9800060bbe0001857f800060942000185b280006162e000185a280006093a000183ac80006093600018008800060e8e0001839e800060e6600018397800060e5a000180178000616620001822b8000610be000185df8000616d60001831b8000616be000183a88000617c2000182b3800060aca000182b080006005a000180158000600160001800081e3a00a305d30028c177c00a30aff0028c128400a30b650028c2c5c00a30b450028c127400a307590028c126c00a300110028c1d1c00a3073d0028c1ccc00a3072f0028c1cb400a30bbf0028c2f6c00a30b2f0028c1e0c00a30b310028c115c00a30b3b0028c2fac00a3040f0028c1f3400a303750028c1d4c00a306370028c2fd400a30b0d0028c204400a3002f0028c2fbc00a30b570028c0e0400a302d30028c0b2c00a30b2b0028c303400a300510044c01fc011308290044c2e7417e5007f8008801fe077e007f82e9801fe0bbe007f857f801fe0942007f85b2801fe162e007f85a2801fe093a007f83ac801fe0936007f83a3801fe0e7a007f8399801fe17d6007f8207801fe161a007f81ab801fe174e07e68028c2d5c00a308430028c174c00a305df0028c2bfc00a304a10028c2d9400a30b170028c2d1400a3049d0028c1d6400a3049b0028c004400a307470028c1cf400a307330028c1cbc00a3072d0028c2efc00a30bdb0028c2cbc00a307830028c2cc400a304570028c2cec00a30b6b0028c18dc00a30b5f0028c2fd400a30b0d0028c204400a3002f0028c2fbc00a303850028c0d5c00a305670028c20ec00a306cb0028c065400a30b9d0028c28cc00a30ba30028c1f9c00a303970028c1a2c00a30867040b400160ba6000582ef8001615fe000582508001616ca0005858b80016168a0005824e800160eb20005824d800160022000583a3800160e7a00058399800160e5e0005839680016177e000585ed80016165e000583c18001616620005822b800161676000585f780016005e000585d78001610be000585b58001617d600058207800160c6e000585ab8001616be00058586800161022000583a88001617c2000581aa80016110a0005847480016110e00058215800160802000581df80016169a0005800280146013a002a8017c0044005f0beb0017c174c005f05df0017c2bfc005f04a10017c15fc005f05830017c0144005f007f0017c119c005f07130017c103c005f04510017c2d14005f07090017c222c005f049d0017c00bc011307530044c2d240113020d0044c2f2c0113059f0120400be005e008980088022600fe00898389802260e12008985b28022617ea008985f580226081e00898228802261482008981df802260ba6008985f78022608d6008983868022616620089822b802260bbe00898236802260f060089859d8022615fe008982508022608ce008985a280226093a008984458022616d6008980448023616ae008d85c680236122a008d858f8023618320b8a803fc022400ff0051003fc00bc00ff0011003fc2fbc00ff0beb003fc174c00ff05df003fc2bfc00ff04a1003fc2d5c00ff0b31003fc161400ff057f003fc160c00ff008d003fc0a3400ff0b29003fc0a4c00ff0393003fc0a5400ff0373003fc220c00ff087f003fc2c8c00ff08c7003fc049400ff007f0052c1cfc014b04590052c1034014b044f0052c109c014b04550052c1d14014b0b450052c2904014b09c10052c17fc014b08290052c1c24014b049d0052c2f54014b03bd0052c306c014b03430052c0834014b038b0052c2d94014b09cb0052c1d4c014b0b2b0052c2e1c014b0bf30052c1a6c014b01ed0052c06840d89) (ReplayFast.packedGroup 3 0xa583e68029616ae00a585df8029616be00a585fa8029617de00a585f580296070a00a5859880296013e00a580a280296014a00a782068029e003200a782138029e105200a785f98029e08be00a785eb8029e164600a784638029e119200a783178029e026a00a7802c8029e0a4a00a7808381a6a014b01450052c2efc014b0b570052c0144014b008d0052c1ccc014b00850052c20ec014b0beb0052c0144014b0bbf0052c0514014b008d0052c1ccc014b00850052c0294014f04070053c242c014f03550053c174c014f05df0053c2bfc014f04a10053c2d94014f0b170053c2d14014f049d0053c2f6c014f0b2f0053c1e0c014f0b3b0053c2fbc014f002f0053c2ebc014f01e30053c2cb4014f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xb5f0053c2fd4014f0bef0053c0e14014f0bf30053c117c014f0bd70053c2c8c014f08c70053c2324014f062f0053c04d4014f01070053c13ac014f069b0053c1494014f05210053c0164014f00ef0053c03b4014f06690053c05d4175100a58002802960ba600a582ef8029615fe00a582508029616ca00a5858b80296168a00a5824e802960ea6) (ReplayFast.packedGroup 1 0x53c2d5c014f0b310053c109c014f08290053c2efc014f05d30053c177c014f0aff0053c1284014f0b650053c2c5c014f0b450053c1274014f))))
def a5 : List (Nat × Nat) := [(0,0xce611005d028c092011), (2,0x67305e02e814604c), (23,0x14602c), (40,0x19cc25e0bc05d828c05e01f), (63,0xce60c805d028c03c010), (68,0x33984b81740a3), (70,0x5d005e02ec14601e), (82,0xce612f05e028c09800e), (83,0x33985801760a304f012405c00e)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x74d0028c18dc00a307510028c2f8400a30bbf0028c2cc400a30051002ec2dac00bb0bc9002ec1d0c00bb072d002ec1ccc0e5d0051800280146014a005182e9801460bbe0051857f801460942005185b280146162e005185a280146093a005183ac8014609360051831b8014617b600518597801460f06005185df80146161a00518408801460ea2005185f080146005e005180088014617de00518598801460b0a005182c1801460bba005182ec8014600a2005d802e8018610be006185d780186167600618030801fe129a007f85a6801fe0de6007f81a7801fe0efa007f8396801fe0526007f8035801fe0e5e007f8441801fe0e66007f83a781cf200bb0b57002ec20a400bb0005002ec029400bb0001002ec2efc00bb05d3002ec177c00bb0aff002ec128400bb0b65002ec2c5c00bb0b45002ec127400bb0b5f002ec2fd400bb0bef002ec01fc00bb0bd7002ec017401130b2b0044c05041711007f85ab801fe1052007f85df801fe0ba6007f82ef801fe15fe007f8250801fe16ca007f858b801fe168a007f824e801fe16be007f85fa801fe17de007f81c2801fe1646007f8463801fe1192007f803f802260282008980ef802260c5e0089809a80226164a008983348022602ea0ba8803fc2fbc00ff0b23003fc232400ff0b57003fc231c00ff0829003fc0d4c00ff0005003fc029400ff0001003fc2efc00ff05d3003fc177c00ff0aff003fc128400ff0b65003fc2c5c00ff0b45003fc127400ff0b5f003fc2fd400ff0011003fc2cc400ff0585003fc160c00ff00a9003fc016400ff01ed003fc0d3c00ff0bf3003fc18bc00ff028d003fc117c00ff0111003fc0c940ec1005181a980146000a005180528014617de005185ab80146013e005180f18014600a2007f802e801fe1646007f8463802a2000b05d30002c177c000b0aff0002c1284000b0b650002c2c5c000b0b450002c1274000b07590002c126c000b06370002c2f6c000b0b570002c2efc000b0b5f0002c2fbc000b0b2d0002c2cbc000b07850002c1e0c000b0bf50002c1d44000b0be10002c00bc000b00110002c2cc4000b05850002c1604000b04570002c1d1c000b00890002c2dac000b0baf0002c2cec000b073d0002c027c000b00f10002c078c000b07330002c1cbc000b072d0002c001400ff0353003fc20a400ff0993003fc1f8400ff0b7b003fc0d2c00ff0b79003fc1a6c00ff0401003fc00ec00ff051f003fc118c00ff0827003fc21cc00ff093f01454001601120005804e80016005e000580088001616620005822b8001610be000585df8001616d6000580008001616ae000582e9800160bbe0005857f800160942000585b280016162e000585a280016093a000585af80016000a007f803f8029e077e00a7800a800b200ff0005003fc174c00ff05df003fc2bfc00ff04a1003fc2d9400ff0b17003fc2d1400ff049d003fc1d6400ff049b003fc004400ff0747003fc1cf400ff0733003fc022400ff0145003fc2fac00ff040f003fc000400ff0377003fc1b6400ff0b57003fc2efc00ff0b5f003fc2c3400ff0bef003fc301400ff0b77003fc2bf4163d00058008800160856000582e9800160bbe0005857f800160942000585b280016162e000585a280016093a000583ac800160936000583a3800160e7a00058399800160002000581bb800160db2000585868001616ae0005841d80016112e000581df800160802000586028001617fe099c8000c174c000305df0000c2bfc000304a10000c2d9400030b170000c2d140003049d0000c2efc00030bf50000c004400030bef0000c2fac00030b570000c1f34000303750000c0014000300a50000c103c000300890000c23bc0003009d0000c051400030b2b0000c000400ff0bf3003fc20a400fd00a5846f8029611a200a582e9802960bbe00a5857f80296094200a585b280296162e00a585a280296093a00a583ac80296093600a583a6802960e8200a5839c80296177e00a585fa80296161a00a580178029617de00a585f58029616ae00a58598802960ace00a5830280296111200a5847580296081a00a583cc80296165600a585d08029617e600a5841480296112e00a585cc8029616ba00a583b98029607f600a58110802960d1e02468002c174c000b05df0002c2bfc000b04a10002c2d94000b0b170002c2d14000b049d0002c1d64000b049b0002c1d34000b06370002c1d44000b0be10002c2efc000b0beb0002c2cc4000b00050052c0294014f0b6b0053c1034014f07430053c0064014f07330053c109c014f072f0053c1cb4179100a58002802960ba600a582ef8029615fe00a582508029616ca00a5858b80296168a00a5824e802960f9a00a583ac80296093600a583a6802960e8200a5839c802960e6200a5831b8029617b600a58597802960f0600a583a88029617c200a585df80296005e00a580088029617de00a585f580296166200a582c2802960b0600a582ee802960bb200a582b3802960aca00a582b080296014a00a78053802ee10be00bb85d7802ee167600bb84a6802ee0de600bb804a802ee0efa00bb8036802ee00f600bb8035802ee0f1e00bb8396802ee0f3600bb8397802ee003200bb8399802ee0ee600bb839e802ee00c200bb83a7802ee069e00bb844180a4a014f0bef0053c2fac014f0b570053c2cc4014f040d0053c0064014f04270053c029c01770141005dc07b40177005d005dc2c8c017708c700544017616ae005d85988017617d6005d8206801760032005d8213801761052005d85df8017616ca005d85fa801760ba6005d82ef8017615fe005d825080176162e005d8008801760b0a005d82c1801760b02005d843580176172a005d814980176133a005d81a78017600b2005d802e802ee113e00bb81a5802ee08aa00bb818982ad201530b570054c20a401530bbf0054c2d9401530bf50054c004401530bef0054c1614015305830054c2c8c015308c90054c01640153034f0054c0a34015303930054c0754015306690054c05d41751) (ReplayFast.packedGroup 4 0x183c1800060f0a0001824e800060eb2000185ed800060c6e0001824d800060e9a000183a0800060e72000180008001606ee0005836c80016000a005180528014600a2005d8046801760e66005d83a18017616d6005d842f80176175e005d859d8017600ba006183b9801860e5a00618030801fe11a6007f8435801fe1106007f8591801fe0852007f8463801fe1466007f8042801fe121a007f841d801fe112e007f857b801fe07fa007f8374801fe16fa007f85ba801fe0146007f80f1801fe0686007f8413801fe0faa007f80cf81df200c30bbf0030c174c00c305df0030c2bfc00c304a10030c2d9400c30b170030c2d1400c3049d0030c2f6c00c30b2f0030c1e0c00c30b310030c1d6400c3049b0030c1d3400c300050030c029400c300510030c023400c307330030c1d0c00c30b3b0030c2fbc00c3002f0030c2ebc00c3085f0030c2dac00c300010030c18dc00c30b970030c2d5c00c30b5f0030c2fd400c307510030c2f8400c300110030c0d5c00c305850030c160c00c30b950030c0a4c00c302910030c1d8400c3034f0030c0e4c00c300d90030c044400c307bd0030c1ee400c309750030c01ec0129005d800280176014a005d8000801760ba6005d82ef8017615fe005d82508017616ca005d858b8017606ae005d800c8017610fe005d851780176172a005d81bd8267200a305d30028c177c00a30aff0028c128400a30b650028c2c5c00a30b450028c127400a307590028c126c00a3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1857f800060942000185ab800061662000182ee800060bb2000182b3800060ea2000185868000616ca000185df8000617c20001858b80006165e000185fa80006168a) (ReplayFast.packedGroup 0 0x6005e000185f780006165a000182e9800060bbe))))
def a6 : List (Nat × Nat) := [(0,0xce60a3)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb2d0028c049c00a30bc70028c031c00a30051002bc2f5c00af0b2b002bc218400af0863002bc0db400af0c0f002bc1d2400af0bd1002bc2eac00af030f002bc29a400af08af051a4014616ae00518000801460e12005183a2801460e7a00518399801460022005183898014617d600518302801460e5e005183cc8014611120051804680146105200518093801460b06005182c280146000a0051814980146069e00518598801460e7e005185e38014603be00518021801460522005181c98014617de005184fa82c8a008700110021c0004008707090021c1c4c00870bef0021c2d5c008708c70021c210c00870b230021c2f5c1655000585ab80016000200058384800160e8a0005839e800160e6600058008800160e26000585f5800160c0a00058397800160f320005844480016011a00058414800160032000585f780016005e00058598800160e7e000585d7800160106000585968001610d600058441800161646000583a480016118e0005809480016181e000580288001600860005802b8001600b20005801980016069e000583ca80016180e000584568001610c6000580f480016167a000585ab8001617de0005800880016000200058384800160e26000584358001616460005846380016005e00058598800160e8a0005839f80016175e0005839e800160e66000585f5800160c0a00058397800160f320005844480016011a0005809480016105200058441800160e92000586078001601060005800c8001600a2000580218001600ae00058019800160f2a0005860380016115a000584318001603d2000583618001602960005854e800160b06000582c28001600b2000581a780016051a000581c98001612ca000583348001602ee0005801d80016154600058030800160e5a000582e9800160bbe0005857f800160942000581ab800160ace000582b2800160ac200058380800160736000580028018e00ba006383c78018e009a0063834d8018e15ae07c6802ec1c0400bb05d3002ec177c00bb0aff002ec128400bb03a5002ec2f4c00bb065703b34010e0002004383848010e0e8a004380088010e0e26004384418010e0e92004386078010e16ae004385f78010e10d6004385918010e118e004384168010e0e7a004383998010e17d6004383028010e0e5e004383cc8010e1112004380468010e1052004380178010e16620043839f8010e175e004380418010e165a004382c28010e0afe004380318010e018e004384318010e10c2004384568010e1656004383888010e180e004381428010e0506004383ca8010e0692004381858010e00660043851a8010e021e00428002c0144000b00610002c001400bb0b57002ec000400bb0709002ec1d1400bb073d002ec1ccc00bb0011002ec1c4c00bb0beb002ec181400bb072f002ec1e6400bb0889002ec023400bb0bef002ec21ac00bb0b23002ec04a400bb08c7002ec20a400bb0019002ec2cc400bb073f002ec0e1400bb05d3002ec177c00bb0aff002ec128400bb04c9002ec2d8c00bb0be1002ec264c00bb0bc1002ec1bfc00bb0141002ec2dc402690051846a8014611a600518000801460e12005183a2801460e7a00518399801460022005183898014617d600518302801460e5e005183cc80146111200518046801460e5a00518598801460e7e005182e9801460bbe0051857f801460942005182b3801460aca005182b080146068a005183278014616d60051800d80146003e00518011801460e020051857b801460f1e005181ce801461816005181ec8014616ce0051832081b62000b00010002c1c24000b07450002c1cf4000b07330002c0044000b07130002c2fac000b06050002c1cbc000b07990002c2224000b008d0002c1cb4000b0b310002c1cfc000b05670002c1594000b05610002c137c000b00050028c2dac00a3001f0028c008c00a3005103c74001606ee000585ab80016000200058384800160e8a0005839e800160e6600058008800160e26000585f5800160c0a00058397800160f320005844480016011a000585f78001610d60005859180016025200058441800160e9200058414800160032000580178001616620005839f80016175e000582e9800160bbe0005857f80016094200058002801760e02005d8030801760db2005d84cd8017613e6005d802e801ae0ece006b804f801ae007600568030c000400c307090030c1d1400c300110030c1c4c00c308830030c1d2400c30c0f0030c2d5c00c3073d0030c1ccc00c30beb0030c181400c3072f0030c1e6400c308890030c023400c30bef0030c21ac00c30b230030c04a400c308c70030c235400c308290030c00bc00c30b310030c1cfc00c30baf0030c020c00c3093d0030c2a0400c308ad0030c0d3c1285005d838080176073a005d8000801760e12005d8008801760e26005d8441801760e92005d84698017617de005d8017801761662005d83a2801760e7e005d85d7801760106005d839e8017613e6005d84db801760b2a005d82cb801761612005d85858017600f6005d80338026a00a305d30028c177c00a30aff0028c128400a303570028c142400a305070028c0f6400a30b670028c266414ad000582e98001617de0005826e800160e1a0005826f8001600020005838480016002200058389800161106000583a48001610d600058591800160e8a0005839e800160e6600058397800160e5a000580178001616620005839f80016175e00058041800160bbe000582ee800160bb2000582b3800160aca000582b080016179e0005800280146129a00518379801460de2005180348014600d6005183c7801460efa0051828581e0a000b0b570002c0004000b07090002c1d14000b073d0002c1ccc000b00110002c1c4c000b0beb0002c1814000b072f0002c1e64000b08890002c0234000b0bef0002c21ac000b0b230002c04a4000b08c70002c20a4000b00190002c00bc000b0b310002c1cfc000b0baf0002c2cb4000b009f0002c078c000b00590002c0d3c1679) (ReplayFast.packedGroup 3 0x5610011c250c0047064f0011c007c004700230030c1e3c00c304c7002d4015e00a2005783808015e073a005780088015e0002005783848015e0e26005785f58015e0c0a005783a28015e0e7a005783998015e0e5e005783cc8015e1112005780028015e172a005785f78015e165a005781b68015e181e005781e08015e0e92005782e38015e17a2005785348015e061e00578457828d200a300430028c004400a300010028c1c2400a307130028c2fac00a306050028c1d1400a3073d0028c1ccc00a3072f0028c1e6400a308890028c160c00a305850028c001400a302930028c0d3c00a30b950028c2d5c00a3008d0028c20a400a30bef0028c00bc00a30b310028c1cfc00a30baf0028c020c00a3))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x73d000cc1ccc00330011000cc1c4c00330beb000cc18140033072f000cc1e6400330889000cc023400330829000cc00bc00330bef000cc2f5c00330b2b000cc218400330083000cc2cc40033073f000cc2ebc00330057000cc218c003300c7000cc160c00330585000cc001400330293000cc0d3c003300190011c1cb4004705670011c15940047) (ReplayFast.packedGroup 0 0xcc010c00330b57000cc000400330709000cc1d140033))))
def a7 : List (Nat × Nat) := [(2,0x17e0a3), (12,0x3fc14605e), (33,0x146081), (40,0x14604f), (46,0x51815809c005)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd781c38035e0a6200d782708035e0a7e00d782a18035e088e00d782208035e089200d783f38035e0dda00d7845a8035e0e6600d783f68035e0e7a00d784708035e11ea00d781b28035e120200d7848c8035e122a00d783a28035e086e00d781dc8035e086600d783848035e00f200d7842d8035e172e00d780438035e093a00d780518035e0eca00d780698035e0bc200d7832f8035e0e0200d7800e81b5201a700010069c10cc01a704490069c22d401a703870069c110401a706ed0069c111c01a7068d0069c0bbc01a7029f0069c0ccc01a702ed0069c0b3401a705c90069c09b401a704090069c15d401a709770155402ee037200bb805d8034e0ba200d382eb8034e0bb600d383588034e0efe04a0805dc06e4017707eb005dc06cc01770559005dc1e0c01770a45005dc02ec01a705cd0069c173c0ef900bb8000802ee116a00bb82ac802ee0f0600bb80d9802ee037600bb80dc802ee072600bb83af802ee119e00bb81cb802ee0fba00bb8250802ee162e00bb85b1802ee168a00bb83b0802ee0fde00bb8531802ee093a00bb8470802ee11ea00bb81b2802ee120200bb848c802ee122a00bb848b802ee0e6600bb83ac802ee0e7a00bb824d802ee0e8a00bb83a6802ee0e1200bb83a0802ee0e8600bb85a1802ee0e6a00bb839d802ee02f200bb803c802ee10b600bb805d8034e099a00d381da8034e0ce200d384b88034e014600d382028034e010e00d381668034e07160332805dc000401770179005dc128401770b45005dc127401770759005dc126c0177074d005dc1d0401770739005dc298c01770733005dc1cf401770745005dc1c2401770637005dc0e5c01770779005dc1fcc0177072b005dc1a4401770973005dc267c0177009d005dc25c401770797005dc290c01770723005dc2d7c0177083b0357402a610fe00a9846b81d2a0113074d0044c1d04011307390044c0dcc011308710044c219c0113086b0044c21cc011300890054c10e4015303bb0054c1be40153043f0054c1f4c0153083f030a4029e0f0200a782eb8029e0bb600a783588029e092600a7840081282014b0ae70052c2824014b052f03c3402360b66008d82d8802360b1a008d846a80236117e008d834980236058a06e68044c0004011308710044c219c011304390044c1fcc0d210085845f8021611a6008584de802160ebe00858386802160a6a0085829c802160fd600858041802160bae008582ed802160d62008583bf81282010700010041c22fc010708d30041c26f4010707870041c1a340fe100378000800de11a6003781a3800de068a0037846a800de0dd20037810a800de141a0037836c800de040a0037836b800de03ee00378105800de067e00378071800de01d2003783a0800de0e720037801b8020e0e5e008383bb8020e0e6a0083839d8020e099a008382678020e10ae008380aa8020e0f660070801bc0004006f08d3001bc0d14006f06d9001bc2adc006f08d5001bc1d04006f0739001bc00dc010707990041c0014010707970041c1e2401070adf0041c1ccc010707790041c1a440107068f050d400de000200378469800de068e003781a2800de11aa00378374800de042a00378506800de0db200378102800de0dae003780fa800de117e003782d0800de00fe003781bd800de057e003780fb800de067e00378071800de01d20037831d800de0c8e003783a0800de0e7200378042800de0f120037856f800de0d220037801b8020e0f26008383ba8020e0ef2008383998020e0d1e0a1a801bc0e5c006f0373001bc226c006f0083001bc18e4006f00370044c2b84011304350044c240c08750085800080216072e008581b9802160e56008583ca80216113600858041802160c720085828f8021614d6008580e9802160eea008583d78021602aa073a8041c0e5c0107037b0041c0dcc010708bf0041c20b40107006b0041c0e24010701510041c1c94010703190041c0e44010707b700e9401fe0d26095c8035c0dd400d7038f0035c1ec400d707b50035c010400d7091b00bf4018e16ca0063858b8018e168a0063824e8018e0e06006385838018e0c1607668030c154c00c301590030c2d3c0f99005d833a8017601ea07cc802bc062c00af00ef002bc061400af0181002bc2d3c00af00f503e640146122a002e8021c267c008700fd0016400be0002002f81c7800be0b5a002f82d1800be116a07ee8011c0004004705af0011c16b40047073f0011c0044004707130011c1c24004706070011c29e4160d001981ce800660536039a8008c2be40e7d00058000800160e5e000583cc800160f2e0005856f81dd2000306050000c160c000305850000c2d5c000303850000c2fac000300110000c0004000b07090002c1d14000b07130002c1cf4000b07330002c1cbc000b07990002c2224000b008d0002c20a4000b0005000cc2e5400330293000cc0d3c00330043000cc014400330701000cc0e6c00330023000cc0064005f05a30017c0dec005f06570017c2bec005f005d0017c0f64005f0a650017c0ddc005f0bc30017c1bfc005f01410017c2dc4005f04eb009a4006617de00198011800660032002f8591800be0086002f8008800be0002002f8384800be0e26002f85f5800be0c0a002f83a2800be0e7a002f8399800be0e5e002f83cc800be1112002f82c2800be0b06002f8002800be0522002f81c9800be0526002f81a7800be172a002f85ab800be011a002f8414800be005e005785988015e0e7e005785d78015e0106005782e98015e0bbe0057857f8015e0942005784ce8015e14d20057831a8015e16ce005784568015e1786005780638015e03be005784318015e03ae005781b68015e181e005781c8817f2004700510011c1c04004700110011c0004004707090011c1c4c00470beb0011c1814004707450011c1cf4004707330011c1cbc004707990011c2224004700050011c2e540047008d0011c174c004705df0011c2bfc004704a10011c2d5c00470b1b0011c2c44004701210011c195c0ec5) (ReplayFast.packedGroup 3 0xe3803c8021a01af0543006bc14fc01af0365006bc240401af0915006bc10dc01af0433006bc01e4010d00d380008034e088200d382238034e0a5a00d381c38034e071e00d381b78034e0cd600d381cb8034e072a00d3845a8034e0fde00d384708034e11ea00d381b28034e120200d3848c8034e122a00d3806b8034e086e00d381dc8034e086600d383808034e00f200d3832b8034e0cbe00d382db8034e0bc200d381918034a01af0543006bc14fc01af0365006bc240401af0919006bc245401af0437006bc0ee401af0433006bc05e401af001d006bc01e401af085b006bc2d8401af00a30043402ee000200bb8467802ee06de00bb81cb802ee072600bb80dc802ee037600bb80d9802ee0176))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xef806b803be0fe200ef8074803be086600ef8500803be0a8600ef829f803be0a7a00ef8335803be01c600ef8043803be086e00ef81af803be0dde00ef813c803be04f600ef8481803be06b600ef82f6803be087a00ef82f0803be05e200ef836c803be134a00ef84aa810c201d300010074c0bdc01d30a07036c4038e0a8600e3829f8038e0866) (ReplayFast.packedGroup 0 0xef8000803be070e00ef8223803be088200ef81c7803be0d1a))))
def a8 : List (Nat × Nat) := [(0,0xa3), (2,0x2e8027012401c), (8,0x31002ec15a02e), (12,0x71c1ae087), (17,0x1a70c400d705f02b407402e), (23,0x1fa0f1072035c19e0b0), (27,0x3b59d08dda62207903901a80cf06402fc12409104001fc0e206402c015c09e04900f004801e004), (33,0xafc11004801c409e0300100038018004), (40,0x1fa0f1072035c19e0ad), (43,0x69c339847c1e008003881b80d805e027812806000e), (46,0x69c33981c40a204f), (48,0x1a70ce614e03881b80da06b034817809e00e), (49,0x37719cc19c04f), (53,0x9804001c40dc06802c0140092046010006402c008), (63,0x8003c81c20dc06a033c124091), (65,0x3a083c81d80d406782fc0e4070), (66,0x6c5076035019e0bf03901c00c8023), (68,0x3a01c5cc9412e07f83c017e09003901c00c804f0110078024004), (70,0x1c80e106d833c19a0bf), (82,0x70307903c01c8070), (83,0x6c507983c01c8070), (84,0x64a05f827c074036), (93,0x1c5cd8a0f106782780fe07b038019807601e), (105,0x7e83c419e09e03f819407601e), (107,0x9603c416209e03280f007601e), (113,0x12c05602780ca03c01d80c005e01e), (116,0x8003c81e20ed072035019e0ad), (119,0x4b0250100078833c13c06501e00ec06001e)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb450090c22dc024309230090c1c84024307250090c047c024301bb0090c284c024301970090c048c03a5011f81cb8047e03b2011f80ea8047e032e011f808f8284a01af0441006bc14c401af07e7006bc1ccc01af073d006bc1d1401af0709006bc2e5c01af049d006bc2d1401af04a1006bc2b9c01af0447006bc150401af053f006bc291401af01b300e24034e000200d384618034e117e00d3807a8034e01de00d382238034e0a8600d3829f8034e0a7a00d381c38034e0cd600d3821b8034e0c8a00d383778034e14f200d3813b8034e04f200d3853b8034e086600d381ad8034e06be00d382188034e10b600d380438034e011e00d384aa8034e087a00d384e88034e04ae05e0805dc0004017700f5005dc03bc0177052f005dc111c01770441005dc14c4017707e7005dc1ccc0177073d005dc1d1401770709005dc2e5c0177049d005dc2d14017704a1005dc2b9c01770785005dc128c017704e1005dc1a9c0177070b005dc150c01770541005dc14fc0177053d005dc14ac01770387005dc19ac0177038f005dc1a34017700d7005dc10c4017700d3005dc0e64017708bf005dc230c01770865005dc22d4017708b9005dc04840177076f005dc291401770725005dc10dc017700bb0092c2114024b08510092c1bbc024b02770092c0714024b035b0092c071c00e500d380008034e070e00d382238034e01de00d383468034e088200d383768034e0a5e00d382988034e0fce00d383998034e0e7a00d383a28034e0e1200d385cb8034e093a00d385a28034e094200d385738034e0f0a00d383358034e01a6012583b780496024a014b821b8052e1202014b83778052e139e014b84388052e04ee014b85758052e0bda05e08092c0004024b00ef0092c111c024b04410092c19ac024b052f0092c14c4024b07e70092c1ccc024b073d0092c1d14024b07090092c2e5c024b049d0092c2d14024b04a10092c2b9c024b07850092c034c024b076f0092c1a2c024b00d70092c10c4024b00f50092c150c024b053d0092c0e1c024b012500a5c234c029708e100a5c24540297081700a5c285c0297043300a5c0e4c0297069500a5c216c0297072100a5c038c0297008f00a5c07240297014b00a6c1784029b031100a6c10f4029b006704aa4052e01de014b82238052e0882014b83358052e0d16014b82988052e0fce014b83998052e0e7a014b83a28052e0e12014b85cb8052e093a014b85a28052e0942014b85738052e0a82014b829f8052e09c2014b83258052e0c9a014b83b28052e148a014b808980702024b00010092c03bc024b04470092c1104024b066b0092c14bc024b05310092c1f9c024b07330092c1cf4024b07450092c1c24024b0b970092c1274024b0b450092c1284024b0ae70092c1e14024b00d30092c1dbc024b068b0092c035c024b04310092c0e1c024b068d0092c0e3c024b00f50092c150c024b05410092c14fc024b053d0092c1fbc024b0a010092c1fc4024b01010092c2914024b08450092c038c024b008f0092c0724024b012500a5c1784029705ef00a5c0ce40297087300a5c10f40297006704aa404960ede012582f58049605ce012584a7804960e4a012581c980496109201c4806bc000401af038f006bc03bc01af0441006bc111c01af0387006bc245c01af00d70092c10dc024b01210092c2804024b09a90092c0ba4024b06d90092c1fe40bc10121844980486071e01218077804860a5e0121822380486088201218298804860fce01218399804860e7a012183a2804860e12012185cb80486093a012185a280486094201218573804860f0a012182518048609c201218353804860e16012182a0804860a7e012182958048607320121845e8048610ca0121845a804860e42012183b780486148a0121805d80486108a012180e28048603e601218083804860e02012181cd804860cae0121838f804860a3606c48083c049413e901018000804060d1a010181c78040601d207f0807ac000401eb00ef007ac110401eb0447007ac0e1c01eb066b007ac0d9401eb00f50080c217c0203088d0080c213c0203083f0080c10cc020304450080c10c4020303b90080c1bb40203068d0080c206402030b530080c2314020300e903f8403d6000200f581b2803d601de00f58220803d6088e00f581c3803d60cd600f5821b803d60dde00f5807a80406088a0101842b8040610960101841b804060866010182188040607720101853c804060dd20101846a82d4a01eb0001007ac10dc01eb00ef007ac110401eb0531007ac1f9c01eb0733007ac1cf401eb0745007ac1c2401eb0b97007ac127401eb0b45007ac128401eb0ae7007ac111c01eb052f007ac0e1c01eb066b007ac0e3c01eb00d7007ac10c401eb084d007ac10cc01eb0a79007ac22fc01eb00e90041403be000200ef8298803be0fce00ef8399803be0e7a00ef83a2803be0e1200ef85cb803be093a00ef8220803be07aa00ef8270803be09b200ef8271803be0e0600ef838c803be0c1600ef838f803be13e600ef84fe803be0e2a00ef83f9803be093600ef839c803be0e9a0740806bc000401af052f006bc111c01af0441006bc14c401af07e7006bc1ccc01af073d006bc1d1401af0709006bc2e5c01af049d006bc2d1401af04a1006bc2b9c01af0785006bc0e1c01af066b006bc1bbc01af0a77006bc22fc01af0871006bc1dbc01a700010069c110401a705310069c1f9c01a707330069c1cf401a707450069c1c2401a70b970069c127401a70b450069c128401a70ae70069c111c01a700d3006bc291401af0845006bc150401af053f006bc211c01af052b006bc0e3c01af04e1006bc1a9c01af070b006bc128c01af00bb006bc071401af01c9006bc035c01df01d10077c071c01df052f0077c1e1401df03870077c1a3401df053d0077c19ac01df07f10077c03a401df04330077c03bc01eb091b007ac217c01eb084d007ac10dc01eb0431007ac1bbc01eb0b5b007ac29dc01eb0725007ac069401eb0903007ac06640879) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xd7832d8035e10da00d783458035e10de00d784348035e148a00d783928035e0e4200d7806b8048e0d92012380be8048e1536012383808048e06f2012381dc8048e0cae0123852e8048e136e0123840c8048e0b6e0123837280aaa01af0845006bc06bc01af01cf006bc071401af0393006bc06d401af094f006bc284c01af0391006bc0424034d00d380698035e073200d7805d8035e088a00d7807a8035e0a5e00d782238035e088200d782988035e0fce00d783998035e0e7a00d783a28035e0e1200d785cb8035e093a00d785a28035e094200d785738035e0f0a00d782708035e02e200d783398035e03de00d780e78035e024200d785228035e108a00d68090c233c024303970090c0e640243) (ReplayFast.packedGroup 2 0x34e000200d3805d8034e088a00d3807a8034e01de00d382978034e088e00d382208034e0a6200d383f38034e0e6600d3839e8034e0e8a00d383848034e172e00d3824e8034e168a00d382508034e15ce00d383c28034e0a8200d3829f8034e0a7a00d382708034e070e00d383358034e073200d380698035e0ede))))
def a9 : List (Nat × Nat) := [(93,0xf104f019407601e), (105,0x10104f019407601e), (119,0x6702780ca01e), (122,0x9e03280ec06201e), (128,0x8003c81e20e406a033c1600ad), (131,0xbf03f810007f03d018409e02f), (143,0x1ac42fc0d404001fc0f407903701840a803e), (144,0xed66b10bf04041fa0d403f81b80a803b)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xfd839e803f60e660a62807cc16b401f305b1007cc175c01f305db007cc1ac401f30769007cc128401f3019d03bf403d6000200f58529803d6123200f5832081b6201c700010071c241401c70a3d0071c19040db100d381c28034e0a1e00d38286804ea01770b45005dc1284017707ff005dc284c01770783005dc06740fb900698000801a60cd6006981c3801a60a6200698271801a609c200698223801a607aa00698220801a60fce00698399801a60e7a006983a2801a60e12006985cb801a6093a006985a2801a601de0069807a801a6017600698222801a602960069824d801a60e9a006983a0801a60e72006983bc801a60fe600698040801a60e02006980348034e12f200d380b78034e119e00d3846e8034e03de00d380c68034e01ae00d385098034e026200d380698038e0d2600e381528038e0caa00e383908038e01f200e3854f8038e06aa00e384868038e107600e384888038e077200e382048038e14ea00e384a48038e120a00e38071810da01a700010069c14bc01a704470069c110401a705310069c1f9c01a707330069c1cf401a707450069c1c2401a70b970069c127401a70b450069c128401a70ae70069c1e1401a704e10069c138c01a700ef0069c0f5401a7014b0069c126c01a7074d0069c1d0401a707390069c1fcc01a700810069c1c0401a700690069c02ec01a704450069c05bc01a708dd0069c03d401a709790069c07bc01a700d70069c284c01a703970069c233c01a701310069c074c01a701970069c1c9401a705170069c2ba401a701b30069c0e4c01a707650069c063401a701950069c1de401a700d3007ec0e1c01fb00fd0095c04ac029b038500a6c03e4029b013500a6c0d54029b090d00a6c20ec029b091100a6c0ee4029b040900a6c1ba4029b0a7500a6c2524029b090500a6c038c086d012b8000804ae0892012b81cb804ae09c6012b8270804ae0882012b8298804ae0fce012b8399804ae0e7a012b83a2804ae0e12012b85cb804ae093a012b8077804ae07aa012b80a5804ae0936012b83a6804ae0e82012b839c804ae0fe6012b8040804ae0e02012b8223804ae0a5e012b81c3804ae0cd6012b8221804ae0dd6012b8521804ae058e012b83eb804ae0812012b8172804ae11be012b8501804ae12f6012b815c804ae0666012b8219804ae05f206d8806bc0e5c01af012b0516401a6000200698271801a609c200698220801a60a62006983f3801a60e660069839e801a60e8a00698384801a6172e0069824e801a601de006981ea801a602960069824d801a60e9a006983a0801a60e72006983f9801a6010200698380801a601a60069805d801a6088a00698297801a6088e006985a2801a6094200698573801a60f0a006981c3801a60cd6006983b7801a60cb600698345801a600d200d7846d8035e11b200d784208035e088600d783928035e089200d783758035e137e00d783eb8035e0b6e00d7846a8035e061a0a168040c195c01030123038f401a6000200698335801a6088e00698220801a601de0069807a801a6017600698222801a60a5e00698298801a60fce00698399801a60e7a006983a2801a60e12006985cb801a6093a006985a2801a6094200698573801a60f0a006983b7801a601ae006980c7801a60d16006981c3801a60cb600698069801a60102006982db801a6029a0069819c801a610e200698439801a600d2043c80a6c19ac029b044700a6c1104029b00ef00a6c03d4029b00bb00a6c1114029b00d700a6c073c029b053100a6c1f9c029b073300a6c1cf4029b074500a6c1c24029b0b9700a6c1274029b0b4500a6c1284029b0ae700a6c1504029b053f00a6c0e4c029b032100a6c2914029b084500e24020600020081833580206088e008182208020601de0081807a802060176008182228020601ae008180d780206031e008183458020601a600818297802060a62008183f3802060e660081839e802060e8a0081838480206172e0081824e80206168a008182508020615ce008183c280206070e0081809280206087a00818034802060dde008184388020614ee0081850b802060862008181c880206061a0081842a802060c0607248034c000400d308ff0034c0f5400d305310034c052c00d3049b0034c1d3400d307410034c1ce400d307f30034c02ec00d304450034c03d400d304e30034c10dc00d301730034c1a4400d300930034c025400d300690040c02040c59014b826e8052e09b2014b838a8052e0b0e075a8092c0004024b087304d6403f6000200fd8077803f60cd600fd8377803f6086e00fd8449803f6103200fd81dc803f6068a00fd80c7803f6031200fd8069803f6017600fd8222803f601ea00fd8220803f607aa00fd8223803f609ba00fd8271803f60a6200fd81c3803f6024a00fd82c3803f6136e00fd83ad803f60e0200fd824d803f602e600fd807e8052e0e9a014b80498052e012a014b83a08052e0102014b839c8052e0fe6014b83168052e096e014b80158052e1076014b841e8052e0886014b852181022024b00010092c1104024b04e10092c14c4024b07e70092c1ccc024b073d0092c1d14024b07090092c2e5c024b049d0092c16ac024b071f0092c03bc024b066b0092c1bbc024b04370092c224c024b08190092c0ee4024b06c70092c0d14024b018f0092c0624024b00d30092c02ec024b04450092c03d4024b03d50092c1364024b04e30092c0e1c024b06d90092c1c54024b049b0092c1d34024b07410092c1ce4024b07f30092c048c024b07010092c05cc024b00fd0092c024c024b00950092c0204024b062d0092c12dc024b002b0092c0d54024b083b0092c18f408850123852e8048e14da0706806bc000401af068b006bc0e1c01af065b006bc14fc01af053d006bc14b401af06c9006bc05f401af0701006bc0de401af0657006bc297401af065f006bc26dc01af05b7006bc1b5c01af06e5006bc178401af06d9006bc0dfc01af02ab006bc0c9c01af0575006bc15cc01af02ed006bc167c0585) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x26700d2c08cc0401019d800080676110e019d80a6806760cb6019d8345806761186019d832c806760d2e019d8194816da02ef04db00bbc135c02ef075b00bbc161c0e2900f385b8803ce01e607c080bac163402eb058900bac1d6c02eb04d5038a4057e0b16015f82c78057e0e2a015f826a81d6a02bb0b1705a24016e06a6005b82648016e098e005a8018c0d44006303470018c00c402bb002b00aec0d0c02bb085d00aec090402bb088b03874056e0256015b8347804c2029b000100a6c0d1c029b064100a6c28c40db101318000804c6110a01318123804c615da0248808ec04741429006d81b1801b60d22006d8316801b600da00928095c1094025707430095c1ccc0fcd00fd83a2803f6184a) (ReplayFast.packedGroup 2 0xe0c138c0383066f00e0c1c340ebd001d832780076003a01c183c681a42037f068b00dfc170c037f039d0381406f60e2601bd811980a3a0373088f00dcc21840373036f00dcc013c037301b500dcc01e4037300b700dcc0734038501a782f88069e0be6094e80d2c0d04034b))))
def a10 : List (Nat × Nat) := [(14,0x160012409002780bc02400f), (24,0x17e02200dc0500274134050010004401c008), (45,0x23c05e01f008003e013), (52,0x4f019407601e), (54,0xaa812e037019c09e03e01800bc014004), (64,0x1ac4aa81c706a033c0a8004), (93,0xd620e406a01fc0ee07203501900b4054), (105,0x2c008003081780aa050), (107,0x5f810007f037016c09e03b), (113,0x1c80d406782bc14009d049024411c010), (121,0xc806102a014409e022009002800c004), (122,0x1e20e406a033c14009d049024411c010), (124,0x36283cc1c807f03b81a80c805a), (126,0x19202740ba04f00bc05a01e), (142,0x58010006102f014009a01d), (145,0x5540e3833c0ae004), (146,0x2000ff072035c19e0b7), (149,0x622057027805c01e), (152,0x1e40de06a033c17c09f04e824811c01e), (165,0xcbe065), (166,0xe406a033c1600a004e824812208e), (173,0x18881e40d406782f815c09d049023805c01e), (174,0x1bb8d8a6b1), (175,0xcbe0e5), (186,0xcbe0d5), (187,0xcbe055), (206,0x3fc1e40e406a033c17c0bb04e824812208e), (210,0x3ac1940bb04e823811808b), (211,0x1fe0f6075837815607e), (220,0x1f808003e81b00b805b01d80bc05a01f), (222,0x32403e817c0bc055027411603a), (223,0x1fe0f206f835c1a8092), (224,0x38b03901a8005)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8e900a7c26f4029f0ac701f84036e07ba00db83078036e154a00db85628036e093a00db84d38036e0f2e00db83958036e0cc200db82508036e15ce00db82518036e0ba200db833c8036e0f0600db82e68036e0b1600db85448036e12a200db82bb8036e0ac600db82d98036e0abe00db82bd8036e0b5e00db82c78036e14fa00db81218036e070200db81a18036e01b6014f83118053e137a014f856d8053e116a0a8e806dc0d4c01b7060f006dc173c01b705cd006dc0e3c01b70185006dc054401b7014f006dc1bf401b7077d006dc056401b700db00e6c25f4039b09c500e6c03fc039b070100e6c2b74039b039b00e6c1f84039b005900e6c1474039b004d03b44072e0c1e01cb833c8072e0ba201cb83308072e094201cb85738072e0f0a01cb83b78072e154a01cb85628072e093a01cb83038072e0e1201cb83a28072e0e7a01cb81ee8072e134e01cb83958072e094601cb83c18072e0b9a01cb82c58072e151201cb82e78072e0b1e01cb81aa8072e121a01cb85498072e13fe01cb81f88072e039e01cb841c8072e122601cb856d8072e03a601cb85548072e0f2e01cb81c78072e03c201cb80f78072e03e601cb84a58072e149a01cb80c28072e0e1e01cb81fb8072e02a201cb80a78072e02c601cb834f8072e0dfa01cb83be8072e09ee01cb82798072e0dea09e28066c183c019b0aa50066c2b14019b049d0066c181c019b07090066c1d14019b073d0066c0f74019b09a70066c1cac019b06790066c1744019b06610066c1284019b0ae70066c1e14019b03f50066c1734019b058b0066c2a24019b05e70066c1794019b05910066c20b4019b03730066c2344019b08d50066c020c019b0acf0066c072c019b01cd0066c2364019b00cd00e8c1cfc03a3088100e8c2a1403a3087100e8c240c03a3071300e8c1dbc03a3074900e8c22a403a3019900e8c073c03a3096300e8c074c03a3083900e8c226403a301ef00e8c2aa403a3079300e8c061403a306d100e8c07f403a30153039b4073e0b6601cf82d78073e155a01cf809781da2036f012900dbc20a412c500cd8416803360c1e00cd855280336158a00cd824e803360c0e00cd8384803360e8a00cd839e803360afa00cd82bc803360b5e00cd82e8803360b9a00cd8066806de06b601b7803e806de0e9201b78439806de0bf602868066c1644019b05cd0066c162c019b0a890066c183c019b06790066c1794019b05d10066c1984019b04a10066c2b9c019b00830066c0734019b01cb0066c0dcc019b0aa50066c2b14019b049d0066c181c019b07090066c1d14019b073d0066c1ccc019b03f50066c073c019b07490066c0334036f06f300dbc009415a500cd82f38033611a200cd830780336154a00cd856280336093a00cd8303803360e1200cd83a280336105a00cd856780336110600cd838980336115200cd81ee803360e7a00cd83998033611ae00cd83f38033607ea00cd8457803360b2200cd82e6803360b1600cd8544803360cf200cd82f2803360ba200cd833080336094200cd857380336010600cd846c80336039a00cd80e58033606e600cd8066806de036e01d184148218a039f036300e7c2364039f060700e7c1c24039f074500e7c1cf4039f036b00e7c0264039f007900e7c054c039f018f00c2407360c1e01cd855280736158a01cd824e807360c0e01cd8384807360e8a01cd839e8073611a601cd846880736105a01cd82f4807360bca01cd82f180736111a01cd84258073610ae01cd839f807360e6e01cd81f08073604c201cd813a809ca0397060f00e5c2a9403970ac500e5c12740397060700e5c1c240397074500e5c1984039704a100e5c128c039705d100e5c19e40397078300e5c173c039705cd00e5c28ac0397070100e5c0e6c0397054700e5c1df40397016b00e5c05a40397073f00e5c21c40ccd01b780f1806de031e01b7804f806de0abe01b781ee806de0c1e01b78552806de158a01b7824e806de134e01b78395806de0ac601b7856e806de07e201b78303806de0e1201b783a2806de0e7a01b7833c806de0ba201b78330806de094201b78573806de0f0a01b78251806de0f0601b781fa806de0b9a01b782c5806de151201b782d9806de0b5e01b781c7806de11a601b781b9806de117e01b78416806de0bd201b782f1806de0b9e01b780c2806de02a601b780a8806de029e01b7839b806de04be01b7837e806de0efa01b780ac806de030201b78081806de155201b780fe806de07a601b780e4806de12b601b781c1806de0caa01b7816d806de15b201b783b7806de03aa01b7844c806de168e01b780db81da20393059100e4c162c0393037d015e40616071e018580bf80616030a01c9833a8072609ea06fc80c8c131c032304cb00554026600020099846980266105a009982f4802660bc6009982e6802660e6e0099812f8026604c2009982b58096200fb08d3003ec20b400fb05e9003ec178c00fb035b003ec019c00fb0261039b401e606e6007981b1801e60ce200798469801e611a200798399801e601260079804c801e606be0079857a801e60e1e0079803c801f600fa0191801280646033e0191828480642004b002500e4c12e40393039b03804067e0002019f81b18067e0126019f83278067e13be019f83388067e0eea019f83958067e0c5a019f856981e22032308d300c8c0dcc032308bf00c8c183c032305d100c8c173c032305cd00c8c16440323050b00c8c131c032304cb00c8c2d8c032301c700c8c0fac0323078300c8c12840323049d00c8c21ac0323087f00c8c128c03230ae700c8c181c032303f900c8c1f9c0323077d00c8c1c240323002700c8c067c0323070100c8c0fb40323080b00c8c0e740323039b00c8c26f40323019100e4c1514039300d100e4c0e3c039308dd00e4c26840393018500e4c13d40df901c782818071e0a0e0a1280e2c0004038b058f00e2c162c038b077500e2c269c038b073300e2c1274038b073d00e2c1d94038b074500e2c136c038b04d700e2c1d740e11) (ReplayFast.packedGroup 4 0x87c183c021f06790087c1744021f06610087c1284021f0ae70087c1e14021f076f0087c2a94021f0ac50087c1274021f06070087c1c24021f07450087c128c021f07830087c1734021f058b0087c2a24021f09510087c15f4021f05770087c179c021f05cf0087c19a4021f077d0087c1554021f01690087c153c021f06230087c26f4021f08b50087c2ae4021f09d30087c0fdc021f01cf0087c22cc021f01f300eb4036e0c1e00db833c8036e0ba200db83308036e094200db85738036e0f0a00db83b78036e033200db84668036e114200db85528036e158a00db824e8036e0c0e00db83848036e0e8a00db839e8036e0e6600db81ee8036e134e00db83958036e0b9a00db82c58036e151200db84a88036e0bce00db80e58036e01b6010f83f38043e1572010f84ff8043e12a6010f84de8043e11be010f84428043e11c6010f843c8043e11ce010f85678043e0f2e010f85548043e07e2010f81e98043e1156010f80828043e15a2010f8087829ba01b7060f006dc19e401b705d1006dc198401b704a1006dc2b9c01b70785006dc1dbc01b70199006dc233401b703dd006dc2a9401b70ac5006dc127401b709a7006dc1cac01b703a1006dc173401b7058b006dc2a2401b70951006dc158c01b7055f006dc073c01b70963006dc074c01b70371006dc27bc01b701df006dc07bc01b70797006dc2a8c01b70729006dc036c029f08c500a7c21ec029f))
def a11 : List (Nat × Nat) := [(18,0xbc01e007), (60,0xbf012e07282fc16c06e01b80c005e026), (62,0xbf00e505f80dc05e027), (76,0x17e01ca0bf05b02b8050026), (102,0x7c039417e093), (109,0xfe07282f812608003c81b806e030), (135,0x7f039412608003c81d80de03e), (194,0x34e05c01ca08003881b80d0030), (200,0x4d816c03e01c00dc04c013), (207,0x5d009701b807c0300178098024006), (219,0x3f810007f03c81b80c203e01e00dc06001f), (226,0xb4e0e506d03500b4022), (227,0x35883500b4013), (228,0xf807283641ac098), (231,0x6c504981fc0be01f)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x72b0062c2aa4018b05cd0062c162c018b0a890062c181c018b07090062c1d14018b073d0062c1ccc018b01050062c20e4018b089f0062c043c018b03970062c179c018b00c500acc0fc402b302db00acc0cdc02b30a0f00acc0b8402b302e500acc20c402b308df00acc21ec02b3087d00acc0e0402b30acf00acc1e5c02b303d300acc22ac02b30049056040416072e010582bc804160af6010583f38041615720105816f80416066e010585de80912018f00db0063c0e5c018f03f50063c2284018f036b0063c0334018f060f0063c2a94018f0ac50063c1274018f06070063c1c24018f07450063c1cf4018f07330063c1734018f058b0063c2a24018f03dd0063c15e4018f057b0063c16bc018f05d10063c0c54018f010f0063c031c020b01590082c0fc4020b0a910082c2a4c020b00c50082c1f9c020b0ab90082c0b7c020b03370082c2ef4048900c581ee803160c1e00c5855280316158a00c5824e80316134e00c5839580316155200c58082803160c0e00c58384803160e8a00c581d0803160af200c582bb803160abe00c582f3803160b1600c5844f80316151600c5856380316069a00c580628066610620199849780666045a0169819f81b82018b034d0062c1cac018b0aa90062c15e4018b05770062c08ac018b02290062c237c018b08e90062c0cfc018b0acf0062c1e5c018b002b0062c22ac018b00c504314056607ba0159830780566154a0159856280566093a015984d3805660e5601598063805661552015980668056601b6015982e88056606d6015982e6805660b5e0159818a80566021e015981cb8056607ea01598450805660c0e01598384805660e8a0159839e805660e66015982c5805661512015982d9805660bce015982c8805660b1e015981c28056610d2015984f68056605b6015983f380566066e0159844f805661072015981c680566141e015980ac805a607a6016980e4805a605c201698172805a610620169846f805a610f6016981c0805a6159e016983cb805a6138e01698455805a610ea01698560805a6008e071280acc157c02b303dd00acc183c02b30aa500acc2b1402b3049d00acc269c02b3072b00acc158c02b3038500acc2b7402b30aa900acc0e3c02b300cd00acc181c02b3070900acc1d1402b3073d00acc0fd402b3087d00acc18fc02b3037d00acc19dc02b306fd00acc040c02b300c900acc24bc02b3073700acc054c02b3017f00acc06bc034500c981a68032612a200c9841a803260da200c981b880326067e00c9843180326018a002a8063c0334018f00db0063c1744018f036b0063c1734018f05af0063c0c54018f010f0063c0e5c018f03f50063c2284018f058b0063c2a24018f09510063c158c018f05b30063c173c018f058f0063c0d1c018f09eb0063c227c018f014f0063c031c019308770064c0abc019302db0064c2574019303370064c18fc0193033b0064c2ef4019301c90064c0e4c019302170064c0854019302250064c20d401930ac90064c0cbc065500c783078031e154a00c785628031e093a00c783038031e0e1200c783a28031e0e7a00c781ee8031e134e00c781fa8031e0af200c782bb8031e0b1600c781f88031e152200c784148031e158e00c781a68031e11ca00c781158031e045a00c784a08031e125e00c7819f8031e07ce00c7839b8031e02a600c78063803260f2e00c984a5803260e1e00c9845680326173600c980648218a018f03dd0063c183c018f0aa50063c2b14018f049d0063c269c018f072b0063c157c018f03a10063c158c018f0aa70063c1ca4018f08290063c0fd4018f00450063c22ac018f08630063c031c02b301ab00acc2abc02b301a300acc04340df9014f82bc8053e0aee014f82c58053e1066014f84628053e10d2014f81f88053e1522014f85638053e069a022a8087c183c021f0aa50087c2b14021f049d0087c181c021f07090087c1d14021f073d0087c0f74021f09a70087c1cac021f05cd0087c162c021f0a890087c2544021f05b30087c17a4021f05e50087c178c021f088d0087c212c021f08370087c215c021f073f0087c1cdc021f0aa90087c0f84021f03010087c2a34021f0a5f0087c2be4021f010f00a7c20cc029f086900a7c097c029f03f100a7c07f4158d010f81cb8043e0bce010f82f28043e0ba2010f82e78043e0b22010f82c78043e067a010f819b8043e0726010f81958043e05b6010f81ca8043e11da010f81988043e070202d4806dc033401b7060f006dc2a9401b70ac5006dc127401b70607006dc1c2401b70745006dc1cf401b70733006dc0f7401b709a7006dc1cac01b70679006dc174401b70661006dc128401b70ae7006dc1e1401b703f5006dc173401b7058b006dc2a2401b70951006dc255c01b7076f006dc233401b70199006dc043c01b700db00a7c053c02b307e700acc2ae402b309ff00acc26f402b308e300acc20dc1551014f81fa8053e019a014f83078053e0cf2014f82e88053e0cc2014f82508053e15ce014f83c28053e12ae014f83b78053e119a014f80cc8053e021e014f806d8053e121e014f85528053e158a014f824e8053e0c0e014f83848053e0e8a014f839e8053e07ba014f84d38053e0e56014f81d08053e0ac6014f82d98053e0abe014f82d78053e0bd2014f82f28053e0b16014f81a98053e039e014f80e98053e03be014f80ee8053e03e2014f85518053e0e52014f80a780566111a0159841b8056610ae0159839f805661552015981f08056614be0159857c805660f2e015983898056615c6015980238056615ba0159825f8056615620159858a81da2029f060f00a7c2a94029f0ac500a7c1274029f060700a7c1c24029f074500a7c0f74029f09a700a7c1984029f04a100a7c2b9c029f03f500a7c1734029f058b00a7c2a24029f095100a7c15f4029f057900a7c15dc029f05e700a7c188c029f09bd00a7c2b6c029f083300a7c2314029f08b500a7c274c029f03f100a7c2a44029f03f700a7c228c029f0ac300a7c08ac0f25) (ReplayFast.packedGroup 3 0x6780c78019e00ce00928062c036c018b03dd0062c1734018b058b0062c2a24018b060f0062c2a94018b0ac50062c1274018b06070062c1c24018b07450062c1cf4018b07330062c0334018b00c70062c0e44018b01050062c053c018b089f0062c16bc018b05b30062c0fd4018b019b0062c1da4018b010f0062c0e3c018b03970062c2284018b09a70062c1cac018b03a10062c2aa4018b0a8b0062c20e4018b00c50064c2a44019301c90064c0b6c0193087d0064c0cdc0193038d0064c0c04019303e50064c0564019300c900ccc24bc0333073700ccc054c0333006700ccc05fc0333018f0379405660cea0159808181bf2018b03dd0062c183c018b0aa50062c2b14018b049d0062c269c018b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x10f0026c0e5c009b09a70026c1cac009b03a10026c158c009b055f0026c019c009b03370026c0e0c009b02db0026c0fc4009b0a610026c2a9c009b06fd0026c1ca4009b010d0026c0134019300590064c05040193067503184019e0c1e006785528019e158a0067824e8019e0b9a006782c58019e1512006781c68019e0602006780c28019e07ca) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0xa890026c183c009b0aa50026c2b14009b049d0026c181c009b07090026c1d14009b073d0026c1ccc009b01050026c227c009b03530026c16bc009b05b30026c1da4009b) (ReplayFast.packedGroup 0 0x9b01530026c0f74009b05cd0026c162c009b))))))
def a12 : List (Nat × Nat) := [(38,0x2000ff07b039417c09304001e40e205601b80a404000e), (51,0x7f83bc1ca09304001c40d003e01b80c005200e), (98,0x3e01ca09304802000e2037), (99,0x3e01ca09304001d80e2037), (109,0xfe07c0394126037), (130,0x2e803fc1ec0cf05f024c04401e), (135,0x3fc1ec0e505f024c0e2031), (167,0x4041fe0f8072824c0e201f), (172,0x69c07281c40a2011), (180,0xc80540240112086)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x70300b3c174402cf0aef00b3c128402cf047300b3c182c02cf076700b3c006402cf06d700b3c164402cf0b4500b3c127402cf066d00b3c1bf402cf04cd00b3c134402cf061300b3c251c02cf045300b3c188c02cf086100b3c059c039708570043406be075601af806480e8a035705e900d5c178c0357058b00d5c0f2403570acb00d5c09840357033f00d5c15ac0db901a98000806a60ba201a98307806a6021601a9824e806a602ba01a98250806a615de01a9839e806a60e7e01a98399806a605fe01a983ba806a60c5201a98395806a60562078a8085c181c021700cd0085c1c24021702b10085c1d14021706290085c0bfc0e7d004181cc8010611b209bc801fc1434007f010b038f400d6113200358020800d6007e0035801a806a60a26071e80d1c183c034705d100d1c11ec0347072500d1c1254034709a700d1c1e140347049d00d1c2b9c034704a100ae4066e075e078c80ccc06640337078900cdc0fcc0337089d01e840666000201998397806660e56019983ca806660eea0199844e811ea0313096f03804053e0002014f832b8053e0736014f85b18053e021e014f83b38053e0f12014f828e8053e0e56014f83f08053e0eea014f804f81a12012700fb0049c05e40127002b0049c02740125012983a2804a60bd2012982f3804a6116201298422804a60e2201298389804a604fe02828087c195c021f012303b34043607f2010d80948016a01b7033f006dc05a401b70a5d006dc1c0401b700fb04af403360c4e00cd84cf80336078600cd84d381caa018f08290063c20e4079d00c582f4803160bce00c5814081c4200df06710037c028c0d9d004d8307801360b9a004d82c58013612a2004d8552801361512004d856280136093a004d8303801360e12004d806680136009a006f83a4801be00de00c584de8031600ce00c5841982a5200df00010037c183c00df0aa50037c2b1400df049d0037c181c00df07090037c013400df07490037c033400df03dd0037c269c00df072b0037c0fd400df05cd0037c162c00df0a890037c254400df057d0037c15e400df05630037c157c00df05af0037c174400df00c50037c2a5400df05fb0037c0db400df08310037c24ac00df093f0037c26ac00df0ab50037c27fc00df0ac70037c0f4c00df01530037c0d6c00df06630037c0fc400df0add0037c226400df006f0063c2aa4018f02130063c0abc018f02150063c0cfc0dbd006f8425801be02b2006f8001801be12c2006f803b801ba018b060f0062c2a94018b0ac50062c1274018b06070062c1c24018b004d0062c1d24018b00cd0062c1d14018b073d0062c1ccc018b05cd0062c162c018b0a890062c0f74018b09510062c157c018b05e90062c178c018b00c50063c1f9c018f09e90063c27ac018f09530063c2a34018f08e70063c19f4018f0acb0063c0cfc0db900c5830780316154a00c5856280316093a00c58303803160e1200c58026803160e9200c580668031607ba00c584d3803160e5600c581d08031612a200c582be803160af200c582f4803160bc600c580628031e125600c785438031e051600c785658031e07ca00c781ad8031e067e00c784468031e111e00c780638036e01b6010d85548043602b2010d8545804361072010d801580436013a06f2806dc031401b70951006dc0324021900c783078031e0cc200c782508031e094600c782e88031e0cf200c783c18031e0b9e00c782e68031e02da00c780b581df2018b00cd0062c0134018b00c50063c031c01b70391006dc0fd401b708d9006dc183c01b70aa5006dc2b1401b7049d006dc181c01b70709006dc1d2401b70745006dc1cf401b7057d006dc15e401b70577006dc157c01b7058b006dc1cdc01b7084b006dc054c01b700db0087c0d34021f093f0087c0a2c021f035b0087c0414021f087d0087c2394021f0a910087c05a40451010581a68041610a2010582bc804160aee01058115804160da2010581be80416067e010580d1804160352006e806dc0fd401b7060f006dc2a9401b70ac5006dc127401b70607006dc1c2401b70745006dc1cf401b70737006dc214401b70153006dc212c01b708d9006dc0e3c01b703dd006dc269c01b7072b006dc198401b704a1006dc128c01b705d1006dc19e401b70783006dc158c01b7055f006dc173c01b705cd006dc2b1c01b703d3006dc043401b70add006dc226401b70aa9006dc056401b70003006dc258401b70077006dc062401b7006f006dc061401b7017d006dc152401b7054f03be4031e000200c781cb8031e0c1e00c785528031e158a00c7824e8031e0c0e00c783848031e0e9200c782e68031e0b1600c785448031e0afa00c782bc8031e0abe00c781448031e156a00c784958031e127e00c783318031e158e00c781808031e07e200c7816d80cda018b05cd0062c162c018b0a890062c053c1571004d81fa8013601b6004d80338013611b2004c8033c173400cf058b0033c2a2400cf09510033c188c00cf086504de4013601b6004d81cb80136019a004d830780136154a004d856280136093a004d8303801360e12004d83a2801360e7a004d83998013607ba004d84d3801360e56004d81fa801360b9a004d82c5801361512004d84a8801360ac6004d82af80136018e004d81c8801360336004d808780136020a004d844f80136029e004d806280136021a004d8064801360e6e004d80268019e02a6006785498019e07e20067856e8019e05b60067803380cda021b014f0086c1734021b058b0086c2a24021b05af0086c2b1c021b01c90086c0fc4021b02db04ad4032606ba00c982f4803260bc600c980fe80326125e025e8026c0004009b03dd0026c1734009b058b0026c2a24009b060f0026c2a94009b0ac50026c1274009b06070026c1c24009b07450026c1cf4009b07330026c0414009b036b0026c269c009b072b0026c0e84009b05630026c157c009b07370026c0134019303450064c2a84019307290064c007c0193073f0064c0c04019309450064c0d6c04b5) (ReplayFast.packedGroup 3 0xd900b3c1d9c02cf0b3300b3c181c02cf070900b3c1d1402cf073d00b3c1ccc02cf072f00b3c1cb402cf0abb00b3c12c402cf04a700b3c163c02cf011500b3c059c039b016100e6c0f0c039b09f900e6c20e4039b0a4b00e6c288c039b002302294072e000201cb80a28072e028201cb83078072e157601cb83818072e0ba201cb85778072e094201cb82398072e0c1601cb83b38072e003201cb836b8072e0d3601cb85998072e0b2201cb85a28072e093a01cb83038072e0e1201cb83a28072e0e7a01cb83998072e099e01cb82688072e06a601cb822d8072e111e01cb80138072e103601cb804d8072e149601cb80028072e10be01cb83898072e1112060880b3c000402cf060f00b3c2aec02cf))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x16782688059e08b6016784388059e02ce01cd852c8073610da01cd843a80736067601cd823480736072601cd847e80736009e00b480b3c116c02cf094700b3c188c02cf087100b3c050c02cf014100b3c11cc02cf05d100b3c2bbc02cf04a100b3c183c02cf070300b3c182c02cf069b00b3c164402cf0b4500b3c127402cf066d00b3c1bf402cf) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x16783818059e073a016783078059e0ba2016785778059e0942016782398059e0c16016783b38059e0b86016782e28059e0d36016782e68059e0b9e016783508059e09a6) (ReplayFast.packedGroup 0 0x16781cb8059e0292))))))
def a13 : List (Nat × Nat) := [(26,0xd6211806b035013005801c007c032008), (31,0xd620d606a01e40b2019), (32,0xe506782c0102079), (38,0x3e01ca093), (51,0x7f8394126070), (55,0xae03700f807803001780b404600c), (73,0xae04801fc0c204f01f00c005e026010004401c008), (98,0xc400e505e02e0128034), (99,0xe5070024004201f), (100,0xe505802a4132091), (102,0x34e0394120010), (109,0x2200cf06402a012008903080a403e011), (130,0xf805c02a014009904982000f207603400c0052026), (133,0x1a701e20e506782c005c010), (134,0x8f03f81ca06101f008003e013), (135,0xddc6c52aa071c19e004), (148,0x19201ca0bc05c02dc0fa03d), (167,0x1bb8d8a5d00e3833c15c09202f00f806002f010007c01c004), (179,0xb083fc1ca0ce05800b804601f), (196,0x1d00aa81c6097039406002f016807c01c004), (204,0x1740aaa0f80728260124039), (205,0xb005550728248120010), (209,0x2d383e01ca078), (212,0x620078839419e0b004900b8024010), (213,0x3941700b004c0240050010), (215,0x1ca0b004880a0030005), (229,0xb0839419c0b0057008c04001f)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1783998005e0e5e001783968005e0962001782538005e095e001780ee8005e03ce001780f58005e039a001780758005e002e013f81a2804fe03a209f8808ac179c022b05e3008ac232c022b031f04ab403c6012e00f18088803c608fe00f1808b803c608e600f182e8803c615de00f18250803c60c1e00f18381803c60c1600f1834d803c60b2200f185a2803c6093a00f18336803c60dfa00f1806c803c6166600f18268803c60b9e00f182e6803c6071e00f180b7803c6060e00f1808a803c608b600f18013803c6111a00f184b3803c601e200ea808ac0004022b0473008ac05bc022b060f008ac2aec022b0703008ac1744022b0aef008ac1284022b060b008ac1d9c022b0019008ac1b5c022b069b008ac1644022b0b45008ac1274022b066d008ac1bf4022b00d9008ac181c022b0709008ac1d14022b073d008ac0d8c022b0881008ac2bcc022b09f7008ac114c022b0345008ac28a4022b019300754014e00020053804b8014e02220053823f8014e11920053808b8014e00a60115830780456157601158381804560ba20115857780456094201158239804560c16011583b38045600320115836b804560d36011582c880456168a0115824e804560cda0115837e8045601b201158599804560c0e01158384804560e8a0115839e804560e660115826780456096201158255804560b9e011582e680456117e01158460804560c120115808a804fe0c46013f8514804fe02de013f842b804fe031e013f80c9804fe060e013f80cf804fe01d6013f822d804fe068a09f6808ac1644022b05d1008ac2bbc022b04a1008ac2d14022b049d008ac22d4022b08bd008ac11f4022b0479008ac045402cd01118239804460b22011182e88044615de0111825080446168a0111824e8044606f201118351804460c36011183e78044612d60111831180446117a0478804bc014c012f0591004bc1744012f0aef004bc1284012f0b45004bc1274012f0703004bc11cc012f066d004bc1bf4012f013f004bc025c022303790088c1a8c0fc5009782c88025e0ba2009785778025e0942009785a28025e093a009782398025e0c1e009783818025e0c160097834d8025e00a6009780888025e022e009783368025e0dfa0097809f8025e10ea0097823e8025e02ce0097823c8025e073a009783b38025e0b8a009784358025e072e009782e18025e066e009781c68025e01b2009785998025e0c0e009783848025e0e8a0097839e8025e0e66009783978025e0e5a0097855d8025e099e009782588025e094e009782688025e02c2009783118025e0fc6009784a38025e056a0097822d8025e0786009784fc8025e107e0097804b806d601e200ea80b0c0e3402c3059100b0c174402c30aef00b0c128402c30b4500b0c127402c3070300b0c11cc02c3066d00b0c1bf402c3060700b0c1c2402c3074500b0c1cf402c304cd00b0c134402c305cf00b0c173402c3038f00b0c210402c3016100dac0c14036b0af300dac114c036b085700dac2184036b085900dac0634010d016784148059e0c360824809fc183c027f05d1009fc2bbc027f04a1009fc2ccc027f0591009fc2d14027f049d009fc2194027f086d009fc21a4027f0623009fc11f4027f0479009fc1a8c027f082905c44045e0e06011781ce8045e0c1e011782e88045e15de011782508045e08e6011783058045e0ece011782e18045e0b8a011782d58045e0d36011782c88045e168a0117824e8045e0cda0117837e8045e01b2011785998045e0a76011782e68045e0b9e011783508045e0f0a011782f38045e0bca011782348045e11fa011780278045e027e011783b78045e02220117805a8045e0726011780da8045e14b2011784368045e0676011784688190a016b04d3005ac1344016b07bb005a404460e06011181ce804460c1e011182e88044615de011182508044608e601118305804460ece011182e1804460b7e0111834d804460b22011185a280446093a01118336804460dfa01118303804460e12011183a2804460e7a01118399804460b9a011182e7804460d420111855d8044607020111808a8044602220117808b8059e14b20167823c8059e000a016784368059e10f602e2809fc11a4027f05ab009fc1734027f05cf009fc1a84027f04d3009fc1344027f05e7009fc1794027f0397009fc06ec027f0649009fc02d4027f07bb009fc0e04027f0115009fc25fc14b1005382e88014e15de005382508014e0c1e005383818014e08e6005383058014e0d36005382698014e09a2005380a48014e0396005380b38014e08fe005384648014e00a6013f81b7804fe0376013f8027802d200a700010029c052400a701cb0029c116c00a701670029c11fc00a708c90029c073400a701950029c04fc00a701ed0029c183c00a70abb0029c1c0c00a705d10029c2bbc00a704a10029c11cc00a7060b0029c1d9c00a700190029c1b5c00a705ab0029c1a6c00a705910029c2d1400a7049d0029c19b400a706fd0029c2ccc00a706070029c1c2400a707450029c1cf400a707330029c173c00a707130029c220400a702650029c004400a704530029c28a400a706230029c005c00a708890029c06f400a703930029c180400a703950029c22d400a707e50029c276c00a7038d0029c0b4400a701d50029c231c08f1001780028005e12760017800b8014e022e005380248014a03a3023300e8c080c040101cd8000807360c1e01cd855d807360e0601cd82e88073615de01cd82508073608e601cd8305807360ece01cd800c807360dae01cd834d807360b2201cd85a280736093a01cd8336807360dfa01cd806c807360b1e01cd82e7807360b5601cd82cd807360c0e01cd8384807360e8a01cd839e807360e6601cd82698073609a201cd825780736121a01cd841c80736122601cd85fb80736078601cd8002807360e2601cd830880736046601cd81018073604ca020080e5c05140397047300e5c133c039704d100e5c0d8c0397088f00e5c009c039701cb00e6c243c0135) (ReplayFast.packedGroup 3 0x785000bc2bbc002f04a1000bc183c002f05e7000bc1794002f0703000bc11cc002f039d000bc2ccc002f060b000bc1d9c002f069b000bc1714002f05bf000bc045c002f0097000bc11fc002f08c9000bc0444002f0053000bc03c4002f07e5000bc0e34002f0303000bc0454002f0017006cc075401b30393006cc06c401b30a59006cc23ac0c85001780008005e022e001782c88005e0ba2001785778005e0942001785a28005e093a001783038005e0e12001783a28005e0e7a001785798005e08a6001783078005e1576001783818005e08e6001783058005e0ece0017800c8005e0dae001781328005e0d36001783368005e0dfa0017806c8005e0b1e001782e78005e0b56001782cd8005e1666))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x53824e8014e0c1e0053855d8014e15be005383958014e0b9a005382e78014e0d42005382f38014e0bca005380d88014e0a460053852c8014e11d6005384bf8014e0c860053816c8014e12460053823c8014e0346005384148014e13e2005380ca8014e1452005380bf8014e02a206fc800bc14ec002f05d1000bc1734002f05cf000bc1a84002f) (ReplayFast.packedGroup 0 0x5383118014e10ae005381c98014e0b22005382e88014e15de005382508014e168a))))
def a14 : List (Nat × Nat) := [(11,0xe506702c004601f), (41,0xf007282ec10007f03d81b80b605002780b404601f), (90,0x36817407a02f01700b604a01f00ec04601a), (232,0x6502ec15409d048823811600a)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xeb830d803ae17da00eb809a803ae0212069a8048c2324012305910048c174401230aef0048c128401230b450048c1274012306a30048c00b4012300eb0048c114c012308f10048403ae0b2200eb82e8803ae15de00eb8250803ae168a00eb824e803ae0d4600eb81c7803ae0b9a00eb82e7803ae0d4200eb8307803ae157600eb82f3803ae0bc600eb8514803ae10ae00eb85e6803ae0dfa00eb80bf803ae14b200eb80aa803ae02a200eb8226803ae08f600eb8494803ae124600eb818b803ae063a00eb8088803ae0b8205b68016c1644005b05d10016c2bbc005b04a10016c2d14005b049d0016c181c005b07090016c1d14005b073d0016c1ccc005b072f0016c1cb4005b060f0016c2aec005b04d30016c12c4005b04a70016c1344005b05e90016c1794005b04690016c02e4005b03710016c2434005b091d0016c216c005b09390016c114c005b00050016c09bc005b03430016c081c005b03c30016c27e400590053823f8014e1192005382c88014e0ba2005385778014e0942005385a28014e093a005382e68014e0b9e005383508014e0c1e005381c98014e00a600eb80e9803ae03c600eb80f0803ae03ca00eb80f3803ae03da00eb80f7803ae01d600fb8380803ee01f601158234804560376011580d9804560ec20115852c8045601e20115845a80456026e011583518188a01f70393007dc232401f70017007dc164401f705d1007dc2bbc01f704a1007dc2d1401f7049d007dc173401f705cf007dc1a8401f7060f007dc045c01f70761007dc1a6c01f70115007dc024401f70097007dc0d8c01f700fb009fc2754027f09bd009fc0444027f06a3042c403ee002e00fb82c8803ee0ba200fb8577803ee094200fb85a2803ee093a00fb8307803ee157600fb856f803ee0e5600fb809f803ee0c4600fb845e803ee117200fb8085803ee08f200fb80d1803ee107200fb807d8058602120630809fc1644027f05d1009fc2bbc027f04a1009fc2d14027f049d009fc0e3c027f06a3009fc2f34026d009182c8802460ba200918577802460942009185a280246093a00918303802460e12009183a2802460e7a009182678024609a2009182f4802460bca009182298024613ba0091800880246004e0090809bc1734026f05cf009bc1a84026f05e7009bc1794026f0a59009bc25fc026f02d9009bc0e04026f0479009bc20a4026d011781c98045e0b22011782e88045e15de011782508045e168a0117824e8045e0b9a011782e78045e0d42011782f38045e0bca011780d88045e0a460117852c8045e11d6011784bf8045e0c860117845a8045e05b2011783118045e08f2011783518045e105209f0808ac1644022b05d1008ac2bbc022b04a1008ac2d14022b049d008ac1734022b05cf008ac1a84022b08c1008ac23c4022b09bd008ac0444022b0453008ac0e3c022b06a3042c403ae000200eb81c9803ae119200eb800b803ae0b2200eb82e8803ae15de00eb8250803ae168a00eb824e803ae0c0e00eb8384803ae0e8a00eb839e803ae0a7600eb82e6803ae0b9e00eb8350803ae0f0a00eb8307803ae157600eb8269803ae099e00eb8266803ae09a200eb82f3803ae0bca00eb81cd803ae14ba00eb832b803ae0dae00eb82db803ae0ece00eb828e803ae14e600eb8405803ae0dfa00eb807580456137a011584eb8045601e2011583898045611060115808a8045e06e2011784788045e08a60117842b8021a022b0591008ac1744022b0aef008ac1284022b0b45008ac1274022b0607008ac1c24022b0745008ac1cf4022b0609008ac0364012d011182f3804460bca0111852c8044611d609b48078c232401e305910078c174401e30aef0078c128401e30b450078c127401e306070078c1c2401e307450078c1cf401e307330078c173401e305cf0078c1a8401e3060f0078c2aec01e301b30078c296c01e300050078c011c15e100eb81c9803ae0b2200eb82e8803ae15de00eb8250803ae168a00eb824e803ae0c0e00eb8384803ae0e8a00eb839e803ae0b9a00eb82e7803ae0d4200eb829d803ae099a00eb8268803ae117e00eb8460803ae0c1200eb81b0803ae103e00eb804b803ae01b200eb8234803ae036600eb842d803ae14b200eb8043803ae116a00eb842b8188a01b3036f006cc08ec01b3026501474025e08b60097842f819c200a700170029c174400a70aef0029c128400a7060f0029c014c012f0701004bc0e6c012f0657004bc146c0ecd005382c88014e0ba2005385778014e0942005385a28014e093a005383038014e0e120053804b8014e0e260053800b8014e00a600d98351803660c3600d98311803660fd200d9845e811e2012f0391004bc1744012f0aef004bc1284012f05cd004bc173c012f06a1004bc183c012f05e7004bc178c012f01bb004bc06cc012f069b004bc2964012f01a1004bc065c012f0465004bc11ec012f0927004bc248c0639005381c98014e1192005382e88014e15de005382508014e0b9a005382e78014e0d42005382678014e09a2005383078014e0bce005382f28014e00a60097822d8025e004e009780488025e013e0097804b803660d3600d980d8803660a5200d9852c80366178e00d984758036612fe00d98414803660c8600d9816c811e2012f0391004bc2324012f05e7004bc178c012f01a1004bc147c012f0197004bc1194012f07e1004bc11ec012f0829004bc249c012f031b004bc11e4012f02c1018e4014e0b22005382e88014e15de005382508014e168a0053824e8014e0c0e005383848014e0e8a0053839e8014e0c1e0053855d8014e15be005383958014e15e6005382298014e00a6009784ea8025e116a0097845c8025e08fa009780d18025e0362009780cb81a6a00a703910029c232400a705d10029c2bbc00a704a10029c183c00a705e70029c178c00a706230029c014c012f069b004bc0684012f0197004bc1194012f047b004bc249c012f031b004bc0c74012f02c1004bc248c012f0479004bc11f4012f0829004bc2a7c10b1) (ReplayFast.packedGroup 4 0x5382f48014e0bce005382f28014e0bc600538029801d603aa007580ed801d603c6007580f0801d603ca007580f3801d603da007580f7801d603e600758048801d60e02007581cd801d614ba0075832b801d60dae007582db801d60ece00758539801d60a360075828e801d60a2a0075837e801d61016007581b5801d601d6007581c7801d601f6007584eb801d60206007580c3801d603020075803a80456111a011582268045613560115822d8045604a202608081c14ec020705d10081c1734020705cf0081c1a84020707850081c179c020705910081c2bbc020704a10081c2d140207049d0081c181c020707090081c1d140207073d0081c1794020709d70081c1ccc0207060f0081c2aec020703790081c03fc02070103008ac13cc022b0479008ac0f0c022b0617008ac2574022b09d9008ac0b24022b047d008ac070c022b09370002403ee0b2200fb82e8803ee15de00fb8250803ee168a00fb824e803ee0c0e00fb8384803ee0e8a00fb839e803ee0b9a00fb82e7803ee0d4200fb829d803ee118200fb8304803ee10ae00fb840f803ee12da00fb827b81aea01d700170075c188c01d709bd0075c22f401d708b50075c11e401d7047d0075c20a401d7011b009c40246002e009182c8802460ba200918577802460942009185a280246093a009183078024615760091856f802460e5600918048803ae0c4600eb83f4803ae117a00eb845c803ae116a00eb823c803ae034600eb823e803ae1052))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5382508014e168a0053824e8014e0c0e005383848014e0e8a0053839e8014e0a76005382e68014e0b9e005383508014e0f0a005383078014e1576005382698014e099e) (ReplayFast.packedGroup 0 0x14e00020053823f8014e11920053800b8014e0b22005382e88014e15de))))
def a15 : List (Nat × Nat) := [(22,0x4e82200e505d02c00f405002780f804601f), (41,0x7f0394160080037017804601f), (75,0x4b81ca0ae03700f805a023), (108,0x3e81b60be05e02ec15e08b), (120,0x13a08003941b607f03d80ec04601f), (136,0xe82100072836c17607c)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d10023c183c008f004f0023c014c008f0047004bc114c012f00b9004bc216c012f0873004bc0264012f0465004bc2154012f0097005fc02cc017f00c1005fc02ac017f0bf7005fc00ec0d35009780008025e08b6009784468025e002e009782e88025e0b22009783078025e1576009780118025e0d16009785778025e09420097804b802fe0d0a00bf81c6802fe02e600bf81a2802fe003600bf8380802fe078600bf81cd802fe0cae00bf82db802fe0ece00bf8150802fe155a00bf828a802fe055600bf84e1802fe06f200bf823c802fe105200bf846d829ba008f045b0023c2234008f08fd0023c1644008f05d10023c2bbc008f04a10023c2d14008f049d0023c181c008f07090023c1d14008f073d0023c1ccc008f060f0023c2aec008f03610023c1824008f03710023c23b4008f088b0023c23cc008f047d0023c0014008f04610023c2104008f09130023c011c017f0af1005fc033c017f00c1005fc218c017f0685005fc214c017f08a7005fc006c017f044d005fc100c017f00c901e1402e6000200b9822d802e6111a00b98234802e60ba200b982c8802e60c1e00b9855d802e60d1600b98577802e6094200b98269802e609a200b98257802e60b9e00b98229802e6009200b98135802e610b600b981c6802e6177a00b98037802e60ce200b981a1802e6018200b98555802e617ee00b981a7802e60ec200b981508080200a7045b0029c223400a708fd0029c008c00a705910029c174400a70aef0029c128400a70b450029c127400a706070029c1c2400a707450029c1cf400a707330029c183c00a70abb0029c2b7c00a7072b0029c1a7400a704cd0029c134400a703990029c230400a7086f0029c21b400a708690029c182400a701a30029c11f400a704790029c0d8400a7085b0029c058c00a708290029c021c00a700cb0029c028c00a708630029c1a1400a708510029c066400a7001b0029c113400a700c901e14013e08d2004f847e8013e002e004f82e88013e0b22004f83078013e1576004f80118013e0d16004f856f8013e0e56004f82668013e09a2004f81b18013e0c42004f81808013e10e2004f813b8013e101e004f82298013e10ae004f842d8013e0092004f81cc8013e10de004f84368013e10d2004f80d18013e08fa004f823c8013e02c6004f84148013e010e004f80658013e10c6004f84288013e1142004f82268013e04a204648024c11a4009304530024c216c009308570024c0e5c0093060f0024c2aec00930adf0024c1cac009305cd0024c173c009306a10024c134c009304cf0024c1334009304d10024c1744009305910024c0cdc009306970024c0e44009303930024c02e4009300bf0024c030c009300870024c058c00930a590024c0c84009305b70024c0c34009303130024c068c009304650024c22840c65002380008008e002e002382c88008e0ba2002385778008e0942002385a28008e093a002383038008e0e12002383a28008e0e7a0023829d8008e0b9a002382e78008e0d42002383c28008e0c1e0023855d8008e099a002382688008e0bce002382f28008e08fe002384648008e00ea002380488008e00a6002381c68008e0046004981bd801260b6e004980248013e02de004f80b88013e0e02004f822d8013e0736004f852e8013e14e6004f83108013e0a36004f828e8013e0dae004f837e8013e009e00eb84eb803ae010a00eb8234803ae01d600f18407803c608a600f1842b803c610b600f18043803c603c200f1805f803c601e201d68075c164401d705d10075c2bbc01d704a10075c2d1401d7049d0075c181c01d707090075c1d1401d7073d0075c134c01d704cf0075c133401d704d10075c234401d709030075c182401d7080b0075c0d8401d708570075c216c01d700b1004340216110209f68027c0004009f05910027c1744009f0aef0027c1284009f0b450027c1274009f00230027c11fc009f00170027c01d4009f060f0027c0244009f00530027c0124009f016f0027c1c04009f0a730027c1bf4009f0abb0027c2974009f06d70027c0e6c009f051b0027c05c4009f045b0027c1884009f037b0027c16dc009f038d0027c2324009f06070027c1c24009f07450027c1cf4009f07330027c1734009f05cf0027c1a84009f053b0027c1334009f04d10027c179c009f05e50027c22fc009f08c10027c27dc009f080f0027c1824009f04690027c215c009f081f0027c216c009f00870027c0784009f00bf0027c075c009f0aab0027c0e4c009f01b30027c011c009f0a590027c0014009f02cd04bf4012600460049800b8012608fe0049803a801260c1e004982e88012615de004982508012601220049802980126071a00498464801260b22004985a280126093a00498303801260e120049855d8012615be004983958012609a600498267801260bd2004982f3801260bca0049831180126137a004984118012611720049845a801260c52004984198012611820049823c8012603460049823e8012606f200498414801260212004980cb80126026a004980f680126028e004980d68012603ae0049845180126036600498230801260e26004981418012604fe0049823280126114206328011c0004004700170011c11fc004700750011c183c004705d10011c2bbc004704a10011c0244004700530011c0e34004708c90011c164400470b450011c1274004706070011c1c24004707450011c1cf4004707330011c2aec0047053b0011c0e1c004705e50011c163c004707670011c1a6c004705ab0011c195c004707010011c05e4004707cf0011c191c00470bd90011c05bc0047045b0011c188c004700850011c1fa4004708230011c22d4004706290011c042c004707fd0011c2314004704790011c11f4004702b10011c20e4004701130011c06c400470bed0011c293c004702d70011c04f4004701490011c0d3c0047004f0011c01240047002d0011c008c01d700050075c099401d70a83058940246155a0091809781a6a00eb0399003ac23741379) (ReplayFast.packedGroup 3 0xa5d0027c1c04009f0b330027c11a4009f08fd0027c008c009f05910027c2d14009f049d0027c181c009f07090027c1d14009f073d0027c1ccc009f04d10027c0d4c009f05cf0027c116c009f02690027c2234009f00270027c1a14009f009f0027c028c009f00c10027c2b8c009f00050027c013c00a7088b057a4013e0ba2004f85778013e0942004f82e68013e0b9e004f83508013e09a6004f82668013e09a2004f83078013e08a6004f842d8013e010e004f85fb8013e02c6004f83b08013e14b2004f84368296a008f04690023c23f4008f00230023c005c008f05910023c1744008f0aef0023c1284008f0b450023c1274008f06070023c1c24008f07450023c1cf4008f04d30023c133c008f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5382e88014e0b22005383078014e1576005380118014e0d16005381cb8014e15de005382508014e09a6005382678014e0b9e005383198014e0156005381c88014e00760053819b8014e066a005383b38014e10da005381c98014e0b56032a8027c0004009f060f0027c1744009f0aef0027c1284009f00170027c2aec009f00470027c1b5c009f) (ReplayFast.packedGroup 0 0x5382328014e08d20053847e8014e002e))))
def a16 : List (Nat × Nat) := [(17,0xfe07282c004601f), (35,0x3941740b004581c404601f), (36,0x4001fe0ee072837817c0ba05601c407c023), (39,0x3941740b005701c404601f), (41,0x26c0ee07282f81740b605800e004601f), (58,0xe506782c010207f), (66,0x3b81760b0057823811602e), (72,0x6ee36281fc0be01f)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4780008011e0076004782268011e008e00ab8027802ae08b600ab8446802ae005a00ab81c7802ae004600ab800b802ae0b2200ab82e8802ae15de00ab8250802ae168a00ab824e802ae0c0e00ab8384802ae0e8a00ab839e802ae0c1e00ab855d802ae09a600ab8267802ae0bd200ab82f1802ae0b1e00ab82c5802ae014600ab80c7802ae00a600ab843a802ae08fa00ab8420802ae015a00ab8229802ae11e200ab8304802ae0dae00ab852e802ae0e0200ab8351802ae02e600ab8055802be0d3e00af8232802be08f600af855f802be125200af8201802be03f60aca8056c1334015b04d10056c0d84015b08610056c058c010d005380008014e089a0053822d8014e111a005382c88014e0ba2005385778014e0942005385a28014e093a005383038014e0e12005383a28014e0e7a005383078014e1576005382678014e099a005382688014e0bd2005382f18014e0b9a005384198014e1182005384368014e1596005381308014e08fa005382b58014e0dae0053812c8014e0c12005380948014e06c2005380b18021a0077004f001dc116c0077088d001dc00b40077038f001dc008c00770591001dc174400770aef001dc128400770b45001dc12740077060f001dc2aec00770adf001dc1cac0077003b0029c119400a700530056c1a8c015b00270056c05cc015b06850056c063c015b00ab0056c0e64015b086f0056c05fc015b015300d1402ae071e00ab82c8802ae0ba200ab8577802ae094200ab85a2802ae093a00ab82f3802ae0bc600ab82c7802ae0b1600ab843a802ae08fa00ab8420802ae0d3e00ab823d802ae124e00ab818780c7200a700010029c00ec00a704650029c013c00a7045b0029c223400a700230029c00b400a7086b0029c005c00a705d10029c164400a7060f0029c2aec00a7068b0029c0e5c00a70aef0029c128400a70b450029c127400a70adf0029c1cac00a705cd0029c173c00a706a10029c1c0400a7039b0029c297400a706570029c1b5c00a705b70029c1d9c00a7023b0029c0dfc00a703290029c0a8400a70aad0029c29cc00a705150029c0b0c00a706fd0029c0e0400a700530055c05140157018f0055c025c015703390055c0cec015701110055c0e3401570a0f0055c0c3c015709b30055c054c0345009781cc8025e10d20097823c8025e105201388029c000400a707010029c0e6c00a7060f0029c174400a70aef0029c128400a700170029c195c00a707670029c145400a70aad0029c2aec00a70a5d0029c1b5c00a705910029c16dc00a702a10029c116c00a700230029c1a2c00a70b450029c127400a706070029c1c2400a707450029c1cf400a707330029c2b7c00a7072b0029c133c00a704b10029c12ac00a7019f0029c1a1400a7038d0029c0d1400a706970029c0aac00a703990029c230400a7086f0029c21b400a708690029c0de400a706090029c068c00a7047d0029c11e400a708510029c218400a7082905374011e0002004780278011e08b6004784468011e0046004780168011e10d60047800b8011e0ba2004782c88011e0c1e0047855d8011e0d16004785778011e0942004785a28011e093a004783038011e0e12004783a28011e0e7a004783998011e099e004782588011e0956004780598011e028e004780cf8011e0d0a004781c68011e02e6004781a28011e0036004783808011e0786004781cd8011e14ba0047832b8011e0dae004782db8011e0ece0047811d8011e06fe004781948011e0542004785568011e0a2a0047834b8011e0556004784e18011e0586004781cc8011e06f20047823c8011e0702013a801dc00040077035d001dc013c0077045b001dc22340077002d001dc008c00770017001dc1644007705d1001dc2bbc007704a1001dc2d140077049d001dc181c00770709001dc1d140077073d001dc1ccc0077060f001dc2aec007704cf001dc12c4007704ab001dc00ec008f00b30023c011c00a7019f0029c0d8400a708f10029c05cc00a706090029c1c0400a70a5d036b400ee10aa003b81b5800ee06ba003b8027800ee08b6003b8446800ee0046003b800b800ee0ba2003b8577800ee0942003b8269800ee099e003b8266800ee0c1e003b82f3800ee0bc6003b855f800ee0c66003b8055800ee0806003b81c8800ee0076005383b38014e0cae005383808014e004e005383428014e0142005384aa8014e02a60053823d8014e10de0053849280c72009f00010027c008c009f002d0027c21ac009f00170027c1744009f05910027c183c009f0abb0027c1a2c009f03970027c2bbc009f04a10027c2d14009f049d0027c181c009f07090027c1d14009f073d0027c134c009f04cf0027c0d8c009f06210027c0c04009f00850027c2bcc009f02770027c1b5c009f04530027c094c009f05710027c15bc009f02550027c2974009f08570027c1cdc009f04650027c1c04009f08550027c2ccc009f06a30027c011c009f06330027c02ac009f03910027c00ec009f03370027c1d9c009f03990027c21b4009f08690027c0adc009f047d0027c11e4009f037d0027c2184009f082905374011e0b22004782e88011e15de004782508011e168a0047824e8011e0c0e004783848011e0e8a0047839e8011e0e6e004782298011e10ae004782678011e099a004782688011e015e004780588011e12aa004780a98011e02aa0047823d8011e0dfa004784378011e02ca0047843a8011e010e00478430811f2005b00010016c005c005b05d10016c1644005b060f0016c2aec005b00230016c1a2c005b03970016c2bbc005b04a10016c2d14005b049d0016c181c005b07090016c1d14005b073d0016c133c005b04cd0016c11a4005b08fd0016c011c005b06d70016c2974005b07010016c1a8c005b004f0016c0d8c005b06210016c0c04005b08710016c09dc005b02530016c0954005b07370016c1194005b084b0016c2154005b00530016c02b4005b00af0016c2554005b01530016c11ec005b086f0016c030c005b002d004bc0e4c0671) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x3b8461800ee0b22003b82e8800ee15de003b8250800ee168a003b824e800ee0c0e003b8384800ee0e8a003b839e800ee0e66003b8307800ee1576003b8253800ee0c46003b848c800ee122a003b848b800ee1202003b81e1800ee08a6003b839b800ee08b6003b841c800ee0036003b8447800ee0d0a003b804e800ee0046003b81bc800ee0f96003b8016800ee05fa003b823f800ee0122003b80a7800ee0e02003b8559800ee01ee06fc8016c1644005b05d10016c2bbc005b04a10016c2d14005b049d0016c1c0c005b04730016c19b4005b00f7037e4008e101a002380158008e002a0023800381bf2002f00170011c008c005b002d001dc188c0077086504de400b60002002d8011800b6002e002d8307800b61576002d8016800ee10d6003b801d8011e111e0047844f8011e08b6004782328011e0c42004781808011e010a0047813b8011e04aa06d6801dc000400770023001dc00b40077086b001dc005c007705d1001dc16440077060f001dc2aec0077068b001dc0e5c00770aef001dc128400770b45001dc127400770607001dc1c2400770745001dc1cf400770733001dc133c007704b1001dc12ac0077004f001dc116c0077088d001dc00ec008f00470029c067c00a7038d0029c05cc00a707010029c0e6c00a70a5d0029c195c00a706d70029c16dc00a707670029c0dfc00a703290029c0a8400a7023b0029c2ab400a705150029c0ce400a702c30029c014c012f0381004bc050c012d) (ReplayFast.packedGroup 0 0x3b800b800ee06ca))))
def a17 : List (Nat × Nat) := [(11,0x7282c004601f), (17,0x34e04401ca09002800c005e02d014808002200e), (22,0xe50670144046011), (29,0x7281c004601f), (86,0x25807d03880c005a023)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x738395801ce0f32007383ba801ce0e6a00738445809ba00e309250038c0aec00e308bb030c4014e071e0053846c8014e02a6017c801dc00040077015f001dc126c0077074d001dc1d04007703df001dc1cd400770789001dc1dd40e55002b8000800ae02be002b824d800ae0e9a002b83a1800ae07c6002b8399800ae0f12002b83ba81caa001b03470006c137c001b06250006c1a1c001b000d0316400a609020029849080f2a004f05cf0013c1734004f016d0013c05ac0ef9001b847a8006e1186001b84158006e0bce001b82f28006e11ba001b846d8006e1082001b846c8006e002e001b830e8006e0932001b816880cc2002f08c3000bc20ac002f05e7000bc178c002f0491000bc123c002f030d018e400560e06001581cd80056073a0015826d8005609be001582c880056019a001581d780056079a0015824e8005614320015806a81c7a0007060f0001c179c000705e30001c1744000705910001c1334000704cf0001c2aec00070aef0001c128400070b450001c1274000706070001c1c24000707450001c1cf4000700170001c20ac000708c30001c234c000703650001c00ec0007038f0001c006c0007045b0001c2414000709090001c241c000703c30001c1cdc000704530001c0564000708390001c009c000707010001c11cc0007039b0001c195c000705b70001c1d9c00070aad0001c29cc000705150001c1bf4000701650001c0054000706bb0001c022c0007008f0001c050c0007018d0001c00a4000700030015c100c0057002b0029c014c00e306310038c05f400e304790038c054c00e3047b0038c0aec062d005384998014e02f600728015c114c005701650015c0e3c0057053b0015c1744005705cd0015c173c005706a10015c1e140057060f0015c2aec005705910015c25b4005701810015c1dbc005708fb0015c1a2c0057030100244009e002e0027800d8009e08b6002784828009e07860027841c8009e0b22002782e88009e15de002782508009e168a0027824e8009e0076002780ac8009e120e002782298009e0c0e002783848009e0e8a0027839e8009e12120027839b8009e06ca002782678009e099a002780038009e0dfa002780b28009e002a002783448009e011606ba8003c0554000f00070013c2acc004f007700384006e0076001b81c78006e002e001b81b28006e11ea001b84698006e1186001b82c88006e0ba2001b85778006e0942001b85a28006e093a001b83038006e0e12001b83a28006e0e7a001b82e68006e0b9e001b83508006e0c1e001b855d8006e15be001b82f38006e0bca001b82c78006e06c6001b84478006e004e001b82268006e1262001b84908006e08a6001b81e18006e02b2001b841c8006e0036002b8029800ae0d0a002b837e800ae0e2e002b804e800ae0146002b8043800ae101a002b80158025e015a009785998025e02e6009785a08025e182e0097852c8025e08f20097816880cc2004f088f0013c0d8c004f003b0013c005c004f03650013c1644004f05d10013c2bbc004f04a10013c2d14004f049d0013c181c004f07090013c1d14004f073d0013c1ccc004f060f0013c2aec004f04a70013c162c004f035d0013c025c004f04d50013c1d54004f00ab0013c247c004f03c30013c20e4004f001b0013c009c014301730050c1c04014304730050c27ec0143014f0050c2ab40ecd0027804b8009e002e0027801d8009e111e002781ae8009e01560027848f8009e07860027800d8009e1072002782c88009e0ba2002785778009e0942002785a28009e093a002780ac8009e06ca002781b18009e0d0a0027804e8009e101a0027827d8009e031e002782c58009e09aa002783aa8009e0c1e0027855d8009e004e00a18050802be13f605b68055c0d8c0157038f0055c0d94015708d30055c230c015704530055c09f401570047002940286071e00a181b280286118600a182c8802860ba200a1857780286094200a185a280286093a00a182f3802860bca00a1848f80286139a00a181e18028608fa00a180ac80286108201808013c223c004f03630013c005c004f03650013c19c4004f018f0013c0274004f009f0013c025c004f003b0013c0e3c004f08e10013c234c004f08c30013c20ac004f05910013c1744004f0aef0013c1284004f0b450013c1274004f060f0013c2aec004f0adf0013c1cac004f04d10013c2ccc004f06a30013c009c014300530050c114c0143091f0050c0f0c014308390050c26e40143095f0050c258401430a390050c1f84014304fb0050c0cfc014304030050c11e40143034b0050c1ae4014301830050c089c014302bb0050c055c0345009781ae8025e111e009781b18025e00760097800b8025e06ca009782c88025e0ba2009785778025e0942009785a28025e093a009782678025e099a009783078025e0b1e0097837e8025e0e2e009780aa8025e010e009780138025e02e6009783428025e0142009780c78025e00e60097849980612010f07010043c27ec010f0a7303b34014e06c2005382c88014e0ba2005385778014e0942005385a28014e0a76005382e68014e0b9e005383508014e0f0a005383078014e1576005382c58014e09aa005380b28014e0eaa005380278014e071a005380b88014e02e6005383b78014e13f6005382db8014e009200538345811ca0093053b0024c1744009305cd0024c173c009306a10024c1e140093076f0024c012400a70329019c4013e06c2004f81b18013e071e004f82668013e09a2004f83388013e0146004f80c78013e010e004f849a80602008f00010023c1644008f05d10023c2bbc008f04a10023c2d14008f049d0023c181c008f07090023c1d14008f073d0023c1ccc008f060f0023c2aec008f04cf0023c12c4008f04ab0023c0de4008f06a30023c19d4008f07010023c11cc008f06fd0023c2974008f06570023c2064008f00ff0023c0594008f04f70023c1b5c008f05b70023c11e4008f06bb0023c0a84008f06170023c028c008f02ab0023c0e34033d) (ReplayFast.packedGroup 3 0xb10059c1b5c016705b30059c16d4147500b18443802c6068e00b18101802c6135e00b18120802c60ae6021a8057c20a4015f0aad0057c14540c6100ab81a3802ae10ee00ab81578085a0147060f0051c1c84014703ef0051c1e24021d00a1830f80286042603e4804ec183c013b075f004ec1744013b05cf004ec1734013b0723004ec1234013b04a3004ec1e0c1455009784148201a011f05e70047c178c011f03990047c0104011f08db0047c123c011f04910047c0c34011f03370047c20b40639008b82f38022e0bc6008b81cc8022e11b2008b818f81c9200ef05e9003bc179400ef088b0137401ce0002007380af801ce0936007383a6801ce0e820073839c801ce0eee007382f4801ce0bca))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x30065c0d1c01970a3d0065c28c401970a550065c1cfc019703650065c1c3c0197088f0065c05cc009d00c380008030e0b2e00c380588030e0dae00c383e48030e053200c381cd81c0a017f05b7005fc1d8c017f05d7005fc176c017f077f0250402e60b5e00b982d9802e60b6a00b983b1802e615de04a08059c0004016703470059c28bc0167) (ReplayFast.packedGroup 0 0x19700010065c1cf40197))))
def a18 : List (Nat × Nat) := [(1,0x39404601f), (3,0x1500710278124060029013009003e011), (6,0x554088014009a030014808002200e), (10,0xb000e5067024009a010), (11,0x3941c00d705881f80f0060), (13,0x1ca0d70588274102071), (19,0xe8471707281c40de02f), (20,0x1ca0b105600b0050010), (21,0xaaa0e5057024805c022), (29,0xaaa0e50560248058022), (35,0xe504881c40a203e01800bc05a023), (36,0x4001dc0e506f036c17c0ac03f01c407c023), (39,0x7103701b00a003e01800bc05a023), (41,0x5c00f20710360140060029), (56,0x7c83941c2099), (57,0x15fc1ca0b004600b004401c), (59,0x1ca0b0056827411802c), (67,0xddc6c53581a6c09c049), (69,0xed60f60728360102071), (71,0x1dc0e507003781ae0cf05802040fc071), (75,0x5800e206102f01700a001f), (78,0x1ca0e003881bc0c004f), (80,0xe5067824411e02e), (81,0x2bf071c1ca0e006782480c0004), (85,0x1c20cf058024411c08c), (87,0x58010006102b814008e01f), (88,0x3701a009d048822c11001c), (89,0xe406e03581a009104402180f805a02b013404401c), (92,0x4981680ac023), (95,0x1c80da06b035012406a03301900b4056), (97,0x3a11c5c1b80d0064831c13a09204881a80cc01c), (101,0x62006a033c19209d04902440e206c028013c04601f)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7a28032c000400cb01790032c05cc00cb038d0032c221c00cb055f0032c083c00cb09910032c188c00cb0a7b0032c015400cb014d0032c29c400cb06e90032c011400cb08c30032c04e400cb06530032c15b400cb068b0032c281400cb02ad0032c0a740b6d005580b9801560c460055859f80156091600558410801560fa6070c8022c083c008b06d90022c1ba4008b01f9009c4007e00f6001f81a98007e0042001f81a08007e003e0045834c8011617b2004583d58264a001f03530007c01ec001f03410007c003c008b0045002ac007c00ab0699002ac2f6400ab07ab04c94007e003e005584478015600f60055804a801560dee0055804f8015601ca0058801ec223c007b0993001ec250c007b0065001ec0504007b0055001ec00f40269014585d2805160bb6014582ea80516090a0145839180516090e014583c181dea0287000100a1c247c0287036100a1c0d8c0287026300a1c09c4028705f900a1c237c0287099500a1c23cc0287035900a1c1b6c0287025d010e404fe0e7a013f82c3804fe06ca013f809e804fe14fe013f842b804fe106e013f8446804fe0e1e013f84cf804fe0e7e013f8179804fe0416013f84ca804fe04c60270809ec0d94027b073d009ec04f4027f083f009fc2174027f073f009fc1c3c027f02fb009fc098c04f5013d81b2804f60e7a013d84cf804f60566013d810c804f6042a013d859b804f60416013d8462804f615d6013d8387804f610be073e809dc1754027705cf009dc127c02770a13009dc1404027704e104e4404e604360139847080862026f06d9009bc1d5c026f05a5009bc1274026f0769024f404be10fe012f81a9804be110a012f81178093201c3048303ff403760e7a00dd841f8037610ba00dd800881c3a01a305db0068c175c01a305a70068c16c401a305ad0068c174401a307010068c0e7401a3039b0068c297401a302990068c122401a304830068c1b6401a307ff0068c1c7401a303770068c1c6c01a307df0068c1bfc01a304a10068c29cc01a300d1006ec1da401bb00dd03bf4037e002600df83808037e073a00df81cd8037e14ba00df814c8037e09d200df82418037e0eaa00df83ff81c6a002700df0009c03840027039b0381400260002000983a2800260e7a00098399800260d3a000983ba800260e2600098025800260f2e000981a980026002600098004804be13c2012f811b81c1202330115008cc1c8402330879008cc1744023300a7008cc22f4023304a1008cc176c023305d7008cc16c4023305ad008cc0e04023306d3008cc279c02330a67008cc1da4023301190097c1db4025f04970097c1dac1001004b843f8012e045e004b844481b02007305b1001cc16b4007308fd001cc292c00730059001cc1f8400730769001cc012c0073003903164046e0b6a011b80028046e0842011b83998046e0ffe011b839e8046e093a011b83a28046e0f9a0708808bc144c022f050f04ac404560b4e011582d8804560b5a01158358804560e160115827f8045609fa07628089c0d24022705f70089c17d4022705b50089c169c0227034d0089c2584022706e30089c1cdc022703690089c093c0227092d01414042e0c9e06ac8084c16c4021305ad0084c14240213050703b44040e1122010380a28040e03da010384b48040e0a9a01d2807fc169c01ff05ad007fc16c401ff0769007fc2b5c01ff05b5007fc14d401ff0539005f403ee000200fb85b2803ee0e1200fb83a2803ee0e7a00fb8399803ee073a00fb81cd803ee14ba00fb84db803ee01a200fb8404803ee0eaa00fb828181c2a01ef05a7007bc1c0c01ef060d007bc120c0e3900f184808251a017f00bf0078c1da40c1d00ed82d7803b60b6600ed83b482af201d7000304d34035611f600d5847c80356071e01808067c0e3c019f091b0067c24cc030100cb82bc8032e0aee00cb81a6808b201870aad0061c15e4018705770061c20a4018708db0061c2b1c018706310061c2b34018708e50061c07fc0187037d0116402ce000200b38414802ce143e00b38277802ce09f200b381c0802ce024e00b385c4802ce136200b38512802ce068e00b3846d802ce09b600b3826e802ce132e00b38509802ce093a00b38061802ce145e00b38065802ce016600cf82d78033e0b6600cf82da828ea0197038f0065c1734019705cf0065c1744019705e50065c179c019705e90065c183c019706070065c1a6c019707090065c1284019707450065c128c01970ae70065c1cf401970a590065c297c019708ef0065c25fc019703310065c0e4c0197086d0065c2794019706fb0065c0604019708c90065c07bc03a900b384cb802ce06ee00b3836c802ce019600b38381802ce073a00b381cd802ce13e600b382cb802ce0b2600b3814c802ca019700010065c265c019703770065c1b6401970a2f0065c136c01970a130065c1274019707590065c126c0197074d0065c049c019708db0065c0e3c019708290065c0e14019704d50065c1374019704df0065c2984019702970065c28fc01970a3d0065c28c4019705ad0065c1cfc019707430065c230c019708d30065c0d94019707450065c1ccc01970a050065c1c24019707750065c2d940197072b0065c2884019706fb0065c062c019701ef0065c064c019708c90065c05bc019706c30065c074c0197005b0065c1f0c019707890065c1b34019707e10065c03b4019704bb0065c152c09c900c384cb8030e105200c385128030e09b600c385098030e093a00c3850f8030e09f200c381c08030e136200c3826e8030e06ee00c380018030e0db200c3805c8030e018600cb82d58032e0b5a00cb84f98032e15de00cb83818032e094200cb857e8032e0e1200cb83a28032e0e7a00cb80658033e0e6600048061c02e4018707fb0061c000c0187070d0061c14ec018705390061c14d4018700bf0061c16c4018707830061c2bbc018704a10061c1d9c01870b650061c1c24018707450061c1cf4018707330061c0014018700cb0061c1c0c0187039d0061c164c0185) (ReplayFast.packedGroup 3 0x6583ba80196004200658007801960f2e00658252801960e560065800f801960016006584cf80196110e006582618019606860065803d8019606c2006584478019606a6006581a080196095a006581c6801960f9e006580b9801960d32006580738019602f2006584c980196013e0065805e801960136006581ad8019600ca00b7836b802de0af600b782d4802de0aee00b784a8802de0cce00b78033802de0f3a00b78374802de048600b78393802de042e00b78417802de118200b78468802de06e200b78444802de11ee00b78154802de054e00b7832a802de0cf600b78136802de0e2200b783cf802de0d2e00b783d0802de0f5200b781c9802de0f4e00b7805b803960f4a00e581f480396114a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x338573800ce166600338019802de16ca00b78384802de0e9200b78145802de0ca200b781b3802de141600b780ce8262a01370127004dc221c0137057b004dc16a401370577004dc25440137067f004dc1aa401370803004dc090c0137060f004dc1c84013708c1004dc1ba4013702cf004dc19940db10065800080196095e0065839e801960e66) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x3383e8800ce070600338443800ce0e5600338374800ce029a00338538800ce008a0033809c800ce105600338580800ce03ea003382b5800ce0e4600338390800ce0f26) (ReplayFast.packedGroup 0 0xce00020033840c800ce069600338093800ce0266))))))
def a19 : List (Nat × Nat) := [(4,0x32415501e609f01d004401a004), (7,0x33c15c04f01800bc05a02000f807401c00b), (9,0x14409e04b), (15,0x33c15c04f01800bc05a02000f806801800b), (25,0x16982740e406a033c13a092048823010e05f02780bc05a01f00d005c024010), (28,0x1b14aa811e07982780bc03b010007c01c004), (30,0xe004f027010006102f0140078030017808003e01d00d006401c00c), (34,0x72035019e0cc048823010e010), (37,0xf305d827c13a03a), (42,0xf006a81bc09e02f), (50,0x310033c15c06f02780c005e02d010007c03400b), (77,0x19e09d049824411805f027807c038010), (89,0x16004881c40c2056028013c09a01f), (95,0xda06b035012406a03301900b4056), (97,0x2c00c904982440e206102b814009e01f), (101,0xd80500264126088), (103,0x2e007103701b00a0039), (104,0xf3043813809600b), (106,0x2e007103701b00a003f), (110,0x31002ec062011), (111,0x79821c0a204b), (112,0x35883cc19c04e), (117,0x34e169c1ca01f), (118,0x9302d015807e01f), (120,0x7f83c41ca0af), (123,0x36203cc19c067), (125,0x1b1038e0d406782480ce004), (127,0x7981680ac023), (129,0x2c20fe04001fc0dc06702f00c005e00e), (132,0x1b141e6013), (133,0x2aa013c02200f), (137,0x17e02200f305e02b412a050010006402200e), (138,0x1bb8d360f3), (139,0x23805501e007402200c), (140,0x6c534d83cc17609f03801800ba01d), (141,0xf304e013009001c), (151,0xbb04f827412c08e), (155,0x7203581980c802d0158098048), (156,0x1a00910470230110010), (157,0x1ac41d60d606a01980b4056), (158,0xc4057e07883ac19a0a60470220062004), (159,0x31015f838e0eb06b033414c08e044013c062004), (161,0xec075839015e0ad0488238118010), (162,0x3ac1c80e006701980c004e)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x5f81528017e0ede005f810b8017e1122005f84618017e11ea005f835c8017e0716005f80b18017e06620a1c802cc107c00b308e3002cc157c00b30005002cc1ccc00b3073d002cc1d1400b30709002cc2d9400b30b17002cc128400b30ae7002cc217c00b30363002cc16ec00b305a7002cc16e400b30347002cc15a400b30223002cc087400b30419002cc230c00b308f5002cc225400b306b9002cc0e2c00b30163002cc0cc41439003381a9800ce049600338123800ce069e0033843f808f2003f05bd000fc16e4003f0a5d000fc1c04003f020f000fc1574003f0347000fc221c003f0803000fc08fc003f08d1000fc23d4003f0889000fc085c003f021d000fc2634003f02a5000fc15a40d69000b80008002e095e000b839e8002e0e66000b83ba8002e0042000b80078002e0f2e000b83958002e00f6000b84478002e06a6000b81a08002e095a000b82528002e003e000b81a18002e0016003384cf800ce110e00338032800ce012a0033804f800ce0182003380c7800ce00b20033802f800ce0706003381a5800ce01360033836b800ce103200338019802de0b7200b782d2802de0b7a09888019c0004006708870019c2064006709910019c1fdc006701270019c04b4006701330019c2ab400670033005bc1744016f0387005bc183c016f0623005bc1f6c016f069b005bc1284016f0721005bc2b9c016f00ab005bc21a4016f007f005bc0b24016f02d1005bc16dc016f0a59005bc006c10b1) (ReplayFast.packedGroup 2 0x21839e800860e8a002183848008616ca0021858b800860942002185238008615ce0021803d8008614ba002183808008600420059842f8016606c6005982dd801660b12005982c6801660b4a005982dc80166041e005982ae80166068e00598471801661026005984c880166083e0059802a801660d560059846d8016600b2005f80198017e05be))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x415002cc106c00b3088f002cc01ec00b308db002cc1ae400b3038b002cc058c00b30331050e400860b22002182d380086003e0021820e800860abe00218002800860e66) (ReplayFast.packedGroup 0 0x2cc0d9400b30905002cc247c00b3081d002cc105c00b3))))
def a20 : List (Nat × Nat) := [(5,0x188019e0ae02780c005e02d010007c03400b), (15,0x35419e09d048823010e01c), (16,0x1aa0cf04f824411808701780b403800b), (25,0xde06d028013e09c04b024811c08a), (44,0x1d042000f407903c01b80d506782f016209c04881c40dc05000f807001c00b)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1558 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1558 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1558 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1558 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1558 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1558 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1558 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1558 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1558 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1558 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1558 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1558 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1558 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1558 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1558 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1558 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1558 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1558 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1558 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1558 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1558 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1558 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1558 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1558 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1558 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1558 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1558 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1558 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1558 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1558 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1558 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1558 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1558 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1558 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1558 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1558 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1558 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1558 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1558 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1558 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1558 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1558 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1558 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1558 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1558 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1558 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1558 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1558 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1558 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1558 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1558 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1558 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1558 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1558 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1558 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1558 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1558 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1558 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1558 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1558 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1558 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1558 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1558 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 64, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1558 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg64 : ∀ i : Fin 64, outRef (4096+i.val)%2≠0 → outRef (4096+i.val)/2<1558 ∧ newAt (outRef (4096+i.val)/2)=(4096+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg65 : ∀ i : Fin 64, outRef (4160+i.val)%2≠0 → outRef (4160+i.val)/2<1558 ∧ newAt (outRef (4160+i.val)/2)=(4160+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg66 : ∀ i : Fin 64, outRef (4224+i.val)%2≠0 → outRef (4224+i.val)/2<1558 ∧ newAt (outRef (4224+i.val)/2)=(4224+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg67 : ∀ i : Fin 64, outRef (4288+i.val)%2≠0 → outRef (4288+i.val)/2<1558 ∧ newAt (outRef (4288+i.val)/2)=(4288+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg68 : ∀ i : Fin 64, outRef (4352+i.val)%2≠0 → outRef (4352+i.val)/2<1558 ∧ newAt (outRef (4352+i.val)/2)=(4352+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg69 : ∀ i : Fin 64, outRef (4416+i.val)%2≠0 → outRef (4416+i.val)/2<1558 ∧ newAt (outRef (4416+i.val)/2)=(4416+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg70 : ∀ i : Fin 64, outRef (4480+i.val)%2≠0 → outRef (4480+i.val)/2<1558 ∧ newAt (outRef (4480+i.val)/2)=(4480+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg71 : ∀ i : Fin 64, outRef (4544+i.val)%2≠0 → outRef (4544+i.val)/2<1558 ∧ newAt (outRef (4544+i.val)/2)=(4544+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg72 : ∀ i : Fin 64, outRef (4608+i.val)%2≠0 → outRef (4608+i.val)/2<1558 ∧ newAt (outRef (4608+i.val)/2)=(4608+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg73 : ∀ i : Fin 64, outRef (4672+i.val)%2≠0 → outRef (4672+i.val)/2<1558 ∧ newAt (outRef (4672+i.val)/2)=(4672+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg74 : ∀ i : Fin 64, outRef (4736+i.val)%2≠0 → outRef (4736+i.val)/2<1558 ∧ newAt (outRef (4736+i.val)/2)=(4736+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg75 : ∀ i : Fin 64, outRef (4800+i.val)%2≠0 → outRef (4800+i.val)/2<1558 ∧ newAt (outRef (4800+i.val)/2)=(4800+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg76 : ∀ i : Fin 31, outRef (4864+i.val)%2≠0 → outRef (4864+i.val)/2<1558 ∧ newAt (outRef (4864+i.val)/2)=(4864+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<4895) : outRef i%2≠0 → outRef i/2<1558 ∧ newAt (outRef i/2)=i := by
  by_cases he0_38 : i<2432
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
    · by_cases he19_28 : i<1792
      · by_cases he19_23 : i<1472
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
            · by_cases he26_27 : i<1728
              · have h := routePg26 ⟨i-1664,by omega⟩
                rw [show 1664+(i-1664)=i by omega] at h
                exact h
              · have h := routePg27 ⟨i-1728,by omega⟩
                rw [show 1728+(i-1728)=i by omega] at h
                exact h
      · by_cases he28_33 : i<2112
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
            · by_cases he31_32 : i<2048
              · have h := routePg31 ⟨i-1984,by omega⟩
                rw [show 1984+(i-1984)=i by omega] at h
                exact h
              · have h := routePg32 ⟨i-2048,by omega⟩
                rw [show 2048+(i-2048)=i by omega] at h
                exact h
        · by_cases he33_35 : i<2240
          · by_cases he33_34 : i<2176
            · have h := routePg33 ⟨i-2112,by omega⟩
              rw [show 2112+(i-2112)=i by omega] at h
              exact h
            · have h := routePg34 ⟨i-2176,by omega⟩
              rw [show 2176+(i-2176)=i by omega] at h
              exact h
          · by_cases he35_36 : i<2304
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
  · by_cases he38_57 : i<3648
    · by_cases he38_47 : i<3008
      · by_cases he38_42 : i<2688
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
            · by_cases he45_46 : i<2944
              · have h := routePg45 ⟨i-2880,by omega⟩
                rw [show 2880+(i-2880)=i by omega] at h
                exact h
              · have h := routePg46 ⟨i-2944,by omega⟩
                rw [show 2944+(i-2944)=i by omega] at h
                exact h
      · by_cases he47_52 : i<3328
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
            · by_cases he55_56 : i<3584
              · have h := routePg55 ⟨i-3520,by omega⟩
                rw [show 3520+(i-3520)=i by omega] at h
                exact h
              · have h := routePg56 ⟨i-3584,by omega⟩
                rw [show 3584+(i-3584)=i by omega] at h
                exact h
    · by_cases he57_67 : i<4288
      · by_cases he57_62 : i<3968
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
            · by_cases he65_66 : i<4224
              · have h := routePg65 ⟨i-4160,by omega⟩
                rw [show 4160+(i-4160)=i by omega] at h
                exact h
              · have h := routePg66 ⟨i-4224,by omega⟩
                rw [show 4224+(i-4224)=i by omega] at h
                exact h
      · by_cases he67_72 : i<4608
        · by_cases he67_69 : i<4416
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
        · by_cases he72_74 : i<4736
          · by_cases he72_73 : i<4672
            · have h := routePg72 ⟨i-4608,by omega⟩
              rw [show 4608+(i-4608)=i by omega] at h
              exact h
            · have h := routePg73 ⟨i-4672,by omega⟩
              rw [show 4672+(i-4672)=i by omega] at h
              exact h
          · by_cases he74_75 : i<4800
            · have h := routePg74 ⟨i-4736,by omega⟩
              rw [show 4736+(i-4736)=i by omega] at h
              exact h
            · by_cases he75_76 : i<4864
              · have h := routePg75 ⟨i-4800,by omega⟩
                rw [show 4800+(i-4800)=i by omega] at h
                exact h
              · have h := routePg76 ⟨i-4864,by omega⟩
                rw [show 4864+(i-4864)=i by omega] at h
                exact h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<4895 → wantedMask (newAt (0+i.val))=get4 s21 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<4895 → wantedMask (newAt (64+i.val))=get4 s21 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<4895 → wantedMask (newAt (128+i.val))=get4 s21 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<4895 → wantedMask (newAt (192+i.val))=get4 s21 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<4895 → wantedMask (newAt (256+i.val))=get4 s21 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<4895 → wantedMask (newAt (320+i.val))=get4 s21 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<4895 → wantedMask (newAt (384+i.val))=get4 s21 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<4895 → wantedMask (newAt (448+i.val))=get4 s21 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<4895 → wantedMask (newAt (512+i.val))=get4 s21 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<4895 → wantedMask (newAt (576+i.val))=get4 s21 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<4895 → wantedMask (newAt (640+i.val))=get4 s21 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<4895 → wantedMask (newAt (704+i.val))=get4 s21 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<4895 → wantedMask (newAt (768+i.val))=get4 s21 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<4895 → wantedMask (newAt (832+i.val))=get4 s21 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<4895 → wantedMask (newAt (896+i.val))=get4 s21 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<4895 → wantedMask (newAt (960+i.val))=get4 s21 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<4895 → wantedMask (newAt (1024+i.val))=get4 s21 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<4895 → wantedMask (newAt (1088+i.val))=get4 s21 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<4895 → wantedMask (newAt (1152+i.val))=get4 s21 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<4895 → wantedMask (newAt (1216+i.val))=get4 s21 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<4895 → wantedMask (newAt (1280+i.val))=get4 s21 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<4895 → wantedMask (newAt (1344+i.val))=get4 s21 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<4895 → wantedMask (newAt (1408+i.val))=get4 s21 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<4895 → wantedMask (newAt (1472+i.val))=get4 s21 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 22, newAt (1536+i.val)<4895 → wantedMask (newAt (1536+i.val))=get4 s21 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1558) : newAt i<4895 → wantedMask (newAt i)=get4 s21 i := by
  by_cases he0_12 : i<768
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
