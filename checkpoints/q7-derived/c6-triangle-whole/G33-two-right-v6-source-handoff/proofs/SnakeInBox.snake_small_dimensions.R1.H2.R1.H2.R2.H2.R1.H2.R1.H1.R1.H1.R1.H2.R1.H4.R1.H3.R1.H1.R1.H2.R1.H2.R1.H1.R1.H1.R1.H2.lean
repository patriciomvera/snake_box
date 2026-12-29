import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x42510681f581d907f41a920081a606941a31ff07e24221078419c2f10bc85190c082f70a1c4fd0a30289173c2c7093024b17345cc09201cb073c1f907d015d14cc19514b852d064450c06f01c50d7024109003540d4c23c00982c80b042c00afc22e08b022b08a41f807c417905d0173 else (if page < 2 then 0x2c3cb0e426c3470d90ab02ab8aa82a9caab09902632bd82610980af2097caf02bbd0752ac41af2a90a9e433d0c042d909a41b90bf426506d16cc85c16f05ba42f9098148852014dc53614e109726450b2429509641a83221fac32f0ca436242550690a7c2a70a9020b09708720968258 else 0x25b08e82534b82252cb842dfcb8132f50b141d888922288c72340b222338b1f32ec8502150ae6213cae432990e643650d443410c242e109c42410702e787341cfc73a1cd87351bf47061c206fa2dcc705195c64c2c6c6533034b19437c56d16885a81684ae11680ade115cb142d8044e)) else (if page < 5 then (if page < 4 then 0x3710d94364d0f643d50f343c10e843490cd43190a0424d0742a14a842a04a8043d10f243bd0d7427d09241cca6629910e5286ca1c294ca57304ca562960c1533010ee4278a0127f8a0b27cc9f527e0bf427d0bf327e4bf626e50ed439d0da430d0b942b109d42450712e9897425c096d else 0x3b14ec13f38bab2ea0e6c3988e642d40b942e60b9b3f00b08381cfd62b48abb29a8a40290cf4227989e926b09a93de4931248891d22dce21380ce023804e0037fcf3d3c88daf1b1c6cd1b28586161c58d1620406100c401370434f0d40ded0004deb3864e17378cde1377c2113730dc5) else (if page < 6 then 0x19645aa14f84f7116836b0b482650814d7f35f4d7c35e8d7935a8d683e78fa23e910504080d363e24f88411cd3134c8f8034150513348cd33da8f643318cc73d44fec3faccb732c4fd23f44c6f31b8c2e30c0ffd307cc1c3078c1d3b98eeb3b94fe83ba8ee43ba4c012ff8c002ffcec2 else 0xfd43ef0fa43e30f783d50f143bf0ee03a40e3413c04d413404cc12904a012c04180e3051c13f04200f3034c0aa02b8fb82a74d863608d723564d5334ecd333470cdc3334cc132d8caf31f0c3c3098c17301cbfb2ed0b242b9ca9329d8a5928449fa26e898725688d121e08091d3470d))) else (if page < 10 then (if page < 8 then 0x339c4eb3394ce3139cc9031644e03154c5031284df3110bcf1360a3328aca2628609d927509d027309c326f09a12674997240c8f823c08de22a08a3228489b2250886220483320c882d20ac827208c7cb1f1c7c21ee87a41e747911de4618185061118345ff17f05fa17bc5eb0f3c39d else (if page < 9 then 0x65818a05f00eb026c098128025409181a1063c0ea44a112744951243390ce23384c8f3160c523180c4e3120c4d3118c5b3108c412f20b472d38b4a2d24b382cc8b312cc0b352caca292880a16274c9ca267090223d88f423ac8901f047b81edc7b11ea87ae1de06b01a9c6a434f8d23 else 0x3248c8a17685d6175cc0e14f453a2ad8ab414ecbec2acc5142f30bc12efc4ed30504db2fd4bed1368bcb2f00bbe0b44b1d0b3cb130b38af42bcc20f080cae20804aa52a88166059c13a2f1c1242c78b16048cae32b74ad51e5477b1dc87711204473094024d091023f08b422a0898198)) else (if page < 12 then (if page < 11 then 0x3f10fc33f08e7c3a54e9340a8e924058e253890fe9388cfe53f8cfda2bb4dd33748fcf3740fbc3eecfea3f40fc93a24e813a00e7f37b8de536c4daa3684d9b3664df33688d9c2650d253484d2021d88752bf8cbc20148082ae4ab82018ab732a07e8324cc8d322c7c51efc7be32b07bd else 0x4008e482e4009c3eb8f470da0ea53e980af3dcc0c70d9c116056012f04940b204dc7ed1cdc73b0084ab509b4d1000f4a7a39cd03d2e00b6c40f0b112801021402cec841610573d18f454138f444130f283f1cfc63c98fc54108f1940e5037413d04340e903840d8ed64090fdc4088eb2) else (if page < 13 then 0x3ae8f0331ac50514182bc141cfc839f86b21614e700cb40520b8c2fa2594a8329102e50a002ab0c0c03c18a46ff2d0c06e04c4c9d2f5c7d42f80b753ecce7439e4de839c8e7a10bc9e50c7c4110b981b80cf0e872cf8d5e3a10d2b2b709f025c8cda007c15624bcad732ace3035cce97 else 0x2b4cad42c2912227ac9c027b0a474478935234c93626c511c210c80d21108bc4469118445d1160080d844451112443910d43ed0f943dcd4f3100c7531d8bb72c94b572d60b0b29209b222f4c892ef1120008c02f3fbcb5c2b2cac904c0bdb1150c622ed46962980f6d3fc4f123fc0e67)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x1fc05c414902b507881e107801de086816c2ebcbae2eb4a962a54a9c2968a892a2098f263898d25e097725e8c331f68cb41d10cd834d4352151462d18b8590163c5910db836f11c40063378cdf3478d1d347cd11327cc8132e0c80328cca41b60d413600d7044a8bde2ee4bdf2fa5126 else (if page < 16 then 0x31e4d712924c7a345043e10c84473c00f923c2cf8e3e3c6df248cd0005fc71a18bc26800c4941081862423284e42f84cfb2d7c36533f8ca130f466839b82f84044c7e2e1c06d2e5894f1c04aca197c751118006c00307621d78064002c47011a44650024083006c86407687f21fcc7f4 else 0x3950f0c3458c77344cef23c34f773e9c6ed31ecf103de0fa83edd03040c505341509b826d864526d49b326dc59d27b46e916586e724e0edf3b88e573b70f823d80c723aecede3bc0e5b3e0cf61417505e3e610333bd50551c848c422f8442230c8cb230459a213084b2134847211484a)) else (if page < 19 then (if page < 18 then 0x1d389600cacc2920786c52a481ca0b7ce6b39a8d8511582de2334e8829c029008c4d7535f81101c5cfe13944e2c3974f043ad89210c00ebd3af863f1918a732840ebc3e04ebf4170e5c397897c25ec9863980f4d18c463b1d147471d28f48397cf5f1ba8a9125f4a6d3df4ee33e58eb8 else 0x184eda21f0a1e3bb82700140ef72510d6600cc05133cc2823d5c4292988a7e33e825618e4b1824c09ad3624fd33b2c08c09d09262f68ed93b6cd0a384cd393fd0f6c3f28d673d2c6611b0c630329cb8e36e4f023ca876e24e496f0168b0d2c309633834e6d09fcd6d109865e3208428) else (if page < 20 then 0x16643963854ae031a09502d8c71f06cc0951650ac73644acd11740041c409823588d6f1d683970c04eed0608e830c2cb8830687243220ee8317043c357c43033b0c8733a07582940cf02e18759398c2f52de86850c442e409f40411b7806200b80541938bb6198cff32588c831b703e8 else 0xc20713104830f2e803091c487260d78c78309c1b42f5019c061c1c606d402b2e947272f981b01cf8459330819f06b473c27c41b63a28f1a2084cf13a40e8b3a44e8c19449a733d87322e7c176013498124b4e8e22e0ac63a149e43d7040a37587c32f8815a3a64dab3680cee145ce26))) else (if page < 24 then (if page < 22 then 0x3ff829a3964ee037509333cf0e860bb05ad1f4cdda29dd1290c1436a28f0d2c3268c1108d0165269873d278cad01c2c8df0078bba1b746f3168ca4a28eca752610b531bc0518146d00d0c487d1163054d0c3875c394cb7738a8c3f2d783421d549e70d1853210d45ab1c106e125506db else (if page < 23 then 0x38a049e1a08e271b1064a1a2040c102cbb80240a4f29ec9473d289bd3438cdd393cb9a0d38b6700c8db724d06272c2485d2c1073013e500c2be06504038306193c5af2aa8e4939bc1db2984c9c1cb0bbb2b681d438ac6cf448cf362ab500a10381ec0d2d00f0b107250c503150c28434 else 0x1b40068105c9bb33fc00733f445b019468024a0e3f1dc076f199ce444000e783d890013640d8c40d07f63628462091c3fc2cbcbdd100044a1ed00943d9cbd91bb0a8d2824dbe1bd87b31bc8e0e1c0cd1822d084925604331e202130db05a9074c1c4361c709057c4dc1d7415539f4a38)) else (if page < 26 then (if page < 25 then 0x358ca821ca826f0ba0e060c101b2275840238f408f27d8b8c4040eca1e1c3200b7003f25789661cc42e93ed063423887333ebc06919980563934e2f19906d13700e4c24a4f6e38f036d330c05701640721a60e4b105470f198841a3984418245892a260044839384081058f993cb4faa else 0x94823218e06f12cdcaa31bd0c3b1bf834d3a0825d18a816105805d928fcfb03844b7016fca3a180c63c0b6c15b2de43163a3c4530570b893928e8d03fc24e2138b681c30a4b33d0a2a1690c490bf0ffa3e506da3a58c842120840446511b447511f448459f1be0c161bdc9830d28658) else (if page < 27 then 0xc7031a23907500bb855f1d6c59b29f436923b4e500ce097e30b445530b07b51c54b5428e4a550d046413840c9e2dc461518a074b2f942fd394840500dca4e2a98002238ca8f2a38a903a506d224b8cf22b382eb3a60c66319cb7d2ae8b422c08d2a24f0b340700b522c0ccf528f8a15 else 0x44b4b45346896701003442da8b722564b3f28f4a4108e874c06a0030162c9e20cc4d1b2614bb3)))))
  (v >>> (14*(i%64))) &&& 16383
noncomputable def outRef (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank) i
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then 0x3fd8ff60ff0ff6183c2d819c41e8297061a10aca83339006007b4082016c0001ba4ac728ec56c2c0cc0632ace872ff0dac2b00c780f2c2223c2c8cc0fccd4631e443915584df352003e00d4ccd009c5e32574d1910a427e2eac690015822e0b442141ae0e8329742f90fe0be91790d6a else (if page < 2 then 0x3fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd82173fd8ff6107cff63fd82f43fd8ff63fd8ff63fd8ff63fd86b539fcff63fd8ff63fd8ff60fdc6df3fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd82d33fd8ff63fd8ff63fd8ff60868ff6 else 0x3fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff61b0cff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff6)) else (if page < 5 then (if page < 4 then 0x3fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd82f13fd82183fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff639c0ff63fd8ff63fd8ff6 else 0x3fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff62c7cff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff6) else (if page < 6 then 0x3fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63578ff6133cff63fd8c2830a4ff63fd8ff63fd8ff63c04ff63fd8ff63fd8dab3fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63a70b39359cb3b3fd8ff63fd8ff63fd8ff63fd8b3a2c70b1e2c74b3c else 0x3fd8ff63fd8ff63fd8ff63fd8ff63fd8ff62de4ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff61334ff63fd8ff61338ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff6))) else (if page < 10 then (if page < 8 then 0x3fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8d533fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63630dd53fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8d883fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff6 else (if page < 9 then 0x3fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63758ff6 else 0x3fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8d633fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd88e53fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63ad0ff63fd8ff63fd8ff63fd8ff63b0cff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff6)) else (if page < 12 then (if page < 11 then 0x3fd8ff63fd80653fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff6 else 0x3fd8ff63fd8ff63fd8ff63fd8ff63598ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff638fcff63fd8ff63fd8ff63580ff6051cff63fd8ff63fd8ff63fd8ff63fd8ff63b14ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff6) else (if page < 13 then 0x1e58ae02dc891e2138ff6250098d3fb86163fd8add3fd8ff63fd8ff63fd8ff63fd8ff63fd8ff62b6cff63fd8ff63fd86803fd8ff63fd8ff63fd8ff63fd850c19d8d6919886443fd8ff63fd8ff6356cff63364ff63fd8ff63fd8ff63574ff63fd8ff63fd8d653fd8ff63fd8ff63fd8ff6 else 0x3fd8ff62fdcff601904213fd860d3fd860c18d4ff61bb4ff618c06ef3fd84ad3fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd85dd2978ff63fd8ff63fd8ff63fd8ff61544ff63fd8ff63fd8ff63fd8ff63fd8ff63fd88a23fd89121c286881ea4ff61f1c837)))) else (if page < 21 then (if page < 17 then (if page < 15 then 0x3fd8ff63fd8ff63fd83db1840ff63fd8ff63fd8ff6374cff63fd891c2d54ff63fd8ff63fd8ff63fd8ff63564b8f3fd8ff63fd8ff63fd8ff60fa43ec3fd80043fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff62fe4ff63fd8ff63fd8ff62fecff63fd8ff6 else (if page < 16 then 0x3fd8ff63fd8ff63fd8ff63fd8ff63870ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd88a63fd8ff61ffcff637f8ff62910ff6301cff63fd8ff63fd8da93fd8ff63fd8ff636a8a433fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd86743fd8ff61a04ff62260ff6 else 0x3fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63b3cff63fd8ff63fd8ff63fd8ff63fd8ff6)) else (if page < 19 then (if page < 18 then 0x3274d163fd8ff63fa8d3d3fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff60f3c3da015cff63fd805538f0ff63fd8ff63fd8ff637ecff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff630c0dc83fd8ff6 else 0x184c68236e4ff63fd8ff63fd83683fd8ff63fd8ff634ecff63fd8e403fd8ff63fd8ff63fd8ff63fd8ff634b0ff63fd8ff63fd83403fd8bcb012c04d3fd856401a46483fd8ff634e80480f64d4f36c4ff63fd86112dd8ff63538ff63fd83dc2224ff63fd8ff63fd8ff622708e91038ff6) else (if page < 20 then 0x3fd8d1728e8ff61bdcff63fd8ff63fd8d3e3fd8ff63fd8af93fd8ff63414ff63fd8ff63fd8ff6017cff63fd8ff63fd8ff63fd8ff63fd8a073fd81943fd8ff63fd8ff63fd8ff63fd8ff63fd8ff62e9c6153fd804a3fd8ff63fd8ff63fd8d3c3fd8d203fd8ada1848ff63fd8ff63fd8ff6 else 0x18c8ff63fd8ff63fd8a403fd8ff63fd8ff63fd8ff63fd8ff63fd8ff635a0ff63fd8ff63fd8ff63fd8ff63460ff62b78ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff6022008c3fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8be43fd8ff63fd83c3))) else (if page < 24 then (if page < 22 then 0x3fd8ff63fd83d419d4ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff60f44ff60f48e1b3fd8ff63fd89e93fd8ff63fd8ff63fd8ff63fd8adc06dc4a53fd8ff63facff63fd8ff63fd85693fd8ff63fd8ff63fd8ff62798ff63fd8ff62bf4ff618d8ff63fd89bc3fd89923fd8ff62474ff6 else (if page < 23 then 0x3fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8e073568eeb3c08ff63fd81443fd8ff63fd8ff63fd8ff6 else 0x3fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff6)) else (if page < 26 then (if page < 25 then 0x3fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff6 else 0x3fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff6) else (if page < 27 then 0x3fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff6 else 0x3fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff63fd8ff6)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 14 then (if page < 7 then (if page < 3 then (if page < 1 then (0x94847e521119402a00d003801800a404c0249402a00d003801800a404c008e4052027004e701b809c00f9c06e02f013ee02f013801f380a404e007bc052027003ee02f014809f501680a404b1f08ec7c2331f088c7813c03e010007c03401600747813c05e010007c03401600747813c05e01f008003e01a00b47813c05e01f008003e01a00747813c05e01f008003e01600747013805c010007403401400647013805c01e008003a01a00a47013805c01e008003a01a00647013805c01e008003a0140065d01e80740377403a01b006db00f806c017d807c03600bb601f00e806fb00f8074037f00e806c0171802c00e004001900b00500111804c016007002000c805801164072019004d900c80540131604b015806c01800b804800d5c06e01f00bd700f805c00f5c03e01900bee01f00c805fe01900b801f500e806402b100480140040011007003001110048014006002000880380113c05e01f007cf00f803c0177807c01e00b9e01f008803ef00f804401ff008803c0170c04600b003801000680280093405a01d006cd016804401b3403a011006da01d0088036680b401a00b9a01d006802ed00e80340173402200d005c9014806401324052011004c900c802400f48044012007c8044012007,0xe880e720e5c0df80d940d670d390d0b0cde0cb00c830c560c290c130bfd0be70b830b1f0abb0a5709f3098f092b08c708630835080707d907ac077e0751072506c1065d062f0601059d056f0541051304e604ba048d042903c503970369033c030e02e102b50251022301f501c7019a016c013e011100e300b500870059002c0000) else (if page < 2 then (0x1c40a204f026e1028813c09b4f08fd380dc05e028013c09404600767813c08e00fcf037813c08f9e05f027811f3c09e04b023df027812c08f9e051027811f5813c09600bb604f025802f5816c09e04bd604d025802ed813409600bd605b026812e7813409600bd604f026812ed813c09a04ba3845f3c18e04f023e3813c08e007c7033812408f5c09e049023d0426f41097d0425b4108fd042233b097cec23f3b088ce817403e01e00ec06402a00d4e817407a01f00f00760320154e817407a01f00f007603200d4e817407a01f00f007602a00d4dc25f3708fcd816c07601f00e006e03200b4d816c07601f00e006e02600b7701b809c02fc80dc04e017e406e03300bcd423fd80dc06a0339784b65e12997847e5e1119702b807c03001780a804c00e9702b80dc03e01800bc0540269702b80dc03e01800bc05400e9702b80dc03e01800bc04c00ede02f015803e5a11f968446580ac01e00c005a02a0120032580ac03600f006002d0150032580ac03600f006002d0120032540aa03500e805802b011002b580ec05600bd603b01780afb01780ac017d80b405600b,0xce50cb70c890c730c0f0be00bb10b820b530b250af60ac80a9a0a6c0a3e0a1009e209b4098609580942091308e408b508870871085b0845082f0819080307ed07d70773070f06ab06470631061b05b70553052504f804cb04b504880472045c0446043003cc0368030402a00272025c024601e2017e011a00b60088005a002d0000) else (0x2e00f004001c40d806802800c2dc0ee03f01bc0d406602700bbf81bc09e02ffe06f035813f881bc09e02ffe071037813f881bc0ce04fe206f035813ff81c40de06bb684aeda117b603b00e006d035019009802cb603b00f806d035019009802ce206d02680b7e81c40da02dfa0710368137881b40d602de206d0358137e81c40da06be206902480a7c81c40d2029f207103481274819c092029e20690338127c81c40d2067b0853ec2141b084eec2137b084bec212db0847ec211db08446c00e004001840bc05c02c0142c00e003081780b80580280082c00e004001840bc05c02c0082c00e004001840bc05c0280082c00e004001840bc0580280082c00e004001840b80580280083f817c09e01ffe05f02d807ff81840be01fc205f027807ff81840be04fc205f02d807fe81840ba01dc205d0268077e81840ba04dc205d02d8077e81840ba05bc205d02d8136b2147ac03600f005902b0150090018f20590248067c81840b2019c20590248067c81840b2049b20570248067081640ae049e20610288047881840a204de2061028813e8813c09a011,0xcb20c4e0bea0bbc0b8e0b600b320b040ad60aa80a920a7c0a1809b409860958092a08fc08ce08a008720844081607e807ba078c07760760074a0734071e070806f206dc06c6066205fe059a053604d2046e0440041203e403b60388035a032c02fe02d002a202740246023001cc019e01700142011400e600b8008a005c002e0000))) else (if page < 5 then (if page < 4 then (0x548264122089a9048822410f32091044821efe17dbf85e6fe171bf8586fe14fbf84defe135bf84befe11fbf8476fe111bf03f810007f03d01d80dc03ebf03f810007f03d01d80bc03ebf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03ebe85e6fa171be8586fa13bbe847efa11dbe8446f80fc04001f40f407402e00f2f80fc04001f40e806c02e00f2f614bbd03e80f807b03901a80b403abd03e80fc07b03901a80b403afe07b02d80eff81ec0d603bfe07b035816fe81ec0d603bfe07d03d80eff81f40f605bfe07d03d81aef2161bc847ef00f804001e40ec07403400e2f00f804001e40ec06802c00e3c81d40b2039ee06702b80dff81dc0ae037fe07703380dff81dc0ce057f207702b80dfc81dc0ce057fe07903b80dff81e40ee057fa07903a80d6e2161b8853ee2141b884bee212db884a6e211fb88476e2111b803c010007103701b00d0050b803c010007103701b00d0030b803c010007103701b00a0030b803c010007103701a00a0030,0xba70b780b490b1a0b040aee0ad80ac20aac0a960a800a6a0a540a3e0a2809c4096008fc08980882086c08560840082a081407fe079a0736072006bc0658062a05fc05ce05a0057205440516050004ea0486042203f403c60398036a033c030e02e002b2028402560240022a021401fe01e801d201bc01a60190012c00c800640000) else (0x7c83841b2099e106c8324133f20e106c8327c01c00d10670330190050f006883381980c80480143c41c20d1048e8833c192091d10678334123dc0de068033c19408e0276f833c18e04fdf067832c09fbe0d1067813f7c1a20cf063f603701a00cd06502300999e0cd065822fac19e0cd065f403601a00c90630220091920c7043811ff017a0ba05a02b013803cbe05e02ec1640aa04d00ebe817c0bc05d82c813403afb05e82ec1577c0b805b82c814c09601b7b02f81700b7059025806de80bc05c02d416409401a7a02e016a0b20520250069760b705a82cfb817c0b005782a814c02eee05f02c015e0aa04700bbb817c0b0057829811c02eec05e02c015a0aa04600b3b415a0ab046f582ec15608beb05782ac117760af055822fac15a0ab045dd82b415608beb05782b4157ce0b7057829edc15e0a7043ef028013e09a04b023803dbc0be050027c13408e00f6f02f814009f04b023803d700a004c825812808800c6c028013209604a0220031b00b8050026412c09400c6c02e013209604a0220031a00b0050024411c08c0086802c01400910470220021a00b0050024411808800848823c11a089ae04f024011e08a043003b3815c09e048023c10c00eaf04f823c1179e0af048823ebc12208f045e682b412208dcd04e824411b5a09d046822f3412208d045ce824411a08bca055026811c08c045802b24152099044e48264122089,0x102b0ffc0fcd0f9e0f480ef20ec30e940e650e0f0de00db10d820d530cfd0cce0c9f0c490c1a0bc40b6e0b180ae90a930a3d09e709910962090c08b60860080a07db07ac077d074e071f06f006c106920663060d05b70561050b04b5045f040903b3035d030702d80282022c01fd01ce019f01700141011200e300b4005e002f0000)) else (if page < 6 then (0x4e8076640332e01793009c880463c01f1a00d8b005c48026000ff07d03d81dc0de03f4001fe0fa07b03b817c07e8003fc1f40f606f02f80fd0007f83e81dc0de05f01fa000ff07b03b81bc0be03f4001fa0fa07a037017807c8003f41e80ec06e02f00f9fe0fb06d82effc1f60eb05dff83f41f60bbff07e83ec1d7f20f707a8367e01ee0f2073035816c076ff07b839c16ff20f707382dffc1f20f7073fc03d41e40e406a02d00e9f80f507903901a80b403a7e83e41ea0b5f107703b01d00d005801c2020ff07883bfc01de0ea073033815c06efe07783a81cc0ce05701bbfc1de0eb057f883bc19e0affc07683a81c80cc05601b3f01e00ed072033015806ced075833415bfa0ed0758337c41da0eb066fd03b81d80eb06502a80d5f00e907303901900a80347c83a41ce0c9f1074839c1930007083781b00d00500182000e106e03601a00a003070037c1b40d606702780bdfc0e006f83681ac09e02f7f83841be0cffc07003741b40d40660173801ba0da06a033013805cfc07003741b40d404e0173f01c00dd06a033013805cfd06e833413bfa0e106e8277841ba0cd04efe83841ba0cdfd06e836c13bba0db0668277841ba0db04efc03801b20d606a03200b1c00d906b035019009802c7c03801b20d606a02600b1f00d906b035019009802c7c8364192099,0xf4b0f360f210f0c0ef70ee20ecd0eb80ea30e8e0e370de00d890d320cdb0c840c2d0bfe0bcf0ba00b710b420aec0abd0a8e0a5f0a0909b30984092e08fe08a80852082307f4079e0748071906ea06bb0665060f05e005b1055a050304ad0457042803d2037c032602d002a102720243021401e501b60187013100db0085002f0000) else (0x7e024c12007c0084982400e6010f004982400e0010930480194021c009304801800212609002a8042e812609001d0042d812609001b0042b812609001700424c1200230084e024c12001c0087e03c00f8070002fe03800f8060002f001cc0c0005f007001c00c0005ce039813800be00ce038013800bca0ce0270016b80e602e002cf01cc03c005930398017c0126070002d7024c05c005a804980a000b3809300e0016400e6010002c98240020005e3831b8e046808207fc0fffa07dfb03dfc81e7dc0efea075f1038f781bfb40dbd606be9034f3819f840c3be05fdd02eed816f640b3ae057d1028e68137240937e03fbd01edd80eee40736e037b501ad880c6bc05f5a02dab015d3809e840433e01f,0x8830847081807dc07ad07710742070606ca068e065f062305e705ab057c0540051104d504a604770448042603f703c80399036a033b030c02f602e002ca02b502a0028b02760261024c02370222020d01f801e301ce01b901a4018f017a01650150013b0126011100fc00e700d200bd00a80093007e00690054003f002a00150000)))) else (if page < 10 then (if page < 8 then (0x3f01e009303e01c3f01e007c038004fe01e009303c01c3c01260730387e01f00ca013f004981c00cbf80e004981f00c1f80e003e0180027f00e004981e00c1c00930398183c01c00930380183c01c0070030004f801260650307e024c0f8055e50670138027f80ba04981f0075e00ba04981c00757409303280eae812605501d5b024c0e6036f005b024c0e0036b6049819406dc00b6049818006d6c09302a80dae816c09301d00dbf016809303e00d38016809303000d2e816809301d00d3c015c09303800bb8015c09303000bab81260550175d02b812603a01756024c0e602cf0056024c0e002cac0498194059c00ac04981800595809302a80b2e815809301d00b2d815809301b00b3e015009303c00a2a01260730147802a012607001454024c0ca028e0054024c0c0028a80498154051f809303e008fe0126078011f8024c0e0023e004981800477409301d008ed8126036011d7024c05c023a804980a0047380930398073c013809303800727012606500e70027012606000e5d027012603a00e5b027012603600e5a027012603400e54027012602800e4e024c04601cce04801cc09c010ce0480138046010,0xd7a0d3e0d020cc60c970c680c390bfd0bc10b850b560b1a0ade0aaf0a800a510a1509d909aa097b094c091008e108a50876083a07fe07c20786074a070e06df06a306740638060905cd059e0562052604ea04bb047f0450041403e503b603870358032902fa02cb029c026d023e020201d30197015b011f00e300a70078003c0000) else (if page < 9 then (0x4e017003c7007801e3802400f28017400b20058c0271802e600b8c00f3003c6005e2c703e046efd886b1d6069dfc07c03c00f80780387e03c00f80730387c03c00f00730387e03c00f8070032ff03f01c007e03e0183f01f00e003e01e00c1fc0f307001f80c1f80e003e01cc0c1f80f007001f00e0060f307803800e0060f007001cc0e0060fc07283800f8060fc07001f00ca060f007001c00ca060fc07801f00e0055fc06701f00e604efe07283380fc04ef807283380f004ee506701cc09de00ce038019409df80e006701f00c004ee006701cc0c004ef007003380e006002772838019c0600277283380aa04efc07802e80f807001d7e038017407c03000eb9419c0ba02700ebf01e00b603e01c006df80e005b01f00c0036f007002d00e006001a7e03c015c07c03800bbf01c00ae03e018005de00e005701c00c002ee506702b809c02ee506702b009c02cfc07801f00e0023fc07001f00c0023f007001c00c0023f00380154047e00ce0380138047ca0ce027008fc0150070014008ff01e009e03e01c003df80e004f01f00c001ef007002780e006000f7e03e012607c03c7c024c0f0073,0xd430d230d020ce10cce0cbd0cac0c990c860c740c610c4f0c3c0c240c0c0bf40bdc0b930b570b1b0adf0a960a4d0a1109d5098c0950091408d8089c0860082407e807ac07700741070506bc0680063705fb05cc0583053a04fe04b5046c042303da03910348030c02d002940258021c01ed01b10182014600fd00b4006b002f0000) else (0x73032e7032fb02d806ed812c037740b601bf605d02df702b805eb811c02fdc0ae047be057023d902b805fb81640af640ae047aa015ea055ba055b2055e6013e605bae013e6057b6057aa013e6055b6055ae055da04d006ed02e81368813401b740a204d9a04b006ed026812ee81340974a06501a80b404c025802ac8124013a40b204992047004e9024811ec812408f46033015809c048023801a8c0c6033015809004700365002e502acd002e5026d5026c9002e5024d5024cd024e6023ac0473808e5011ec0277009cb00d802eb00d802e5803c017b007802eb006802f600d005f80340171c02e007,0x74b07370723070206e106c0069f067e065d063c061b05fa05d905b805a40590057c056805540540052c0518050404f004dc04c804b40493047204510430040f03ee03cd037603550334031302f202d1027a0223020f01fb01e701d301bf01ab01970183016f015c014901360123011100ff00de00be009d007e005e003f00210000))) else (if page < 12 then (if page < 11 then (0x1ee0d7063ef835c18fb20d7063f903681ac0d404979824f6c127e60dbd7049ed835fb419a08ddd0668237b41ba0cdd10668237b41a20cddd0688337b419a0cbea06d03381980cb025748324113b20c9044f48364193920c7044ec832418fa20c9063f28337941939a0c9b3049cd824e5c1272a093ab047822eac11a08bc7053821f1c12e087c7047821f1c112087a7044821e4c117260878b043f3019fb039f7039f5039ef03580af681ac057b40d604bf606d035e7023809fb819c04fdc0ce047de067023e9033809f4819c08fdc0d2067ca025ea065da065d2065e6023d6023ce023e6067ca023,0x73d071b06f906d7069b06860671065c06470632061005ee05cc05aa05880566054404fb04d904b7049504730451042f041a040503f003db03c603b1039c037a03580336031402f202d002ae02990284026f025b02470233021f01fe01dd01bc019b017a01590138011700f600d500b400a0008c007800640050003c002800140000) else (0xe3839c19fbe0cf047c001fe0f306782f809fe0058003fc1fa0eb06f033c17de00ed07503901980acde04f007fb02f81700b7059025a000fd07d03d01d80bcda06b02400200058003c41d80e806802c23806102d808003a01a002df027803f681ac0b601b00174e19cc00bc80d406602d015800bc80d406602b013800bc008003081780b80500180080022005e006d03580c00059b01d807c03801b80c804d6004001840bc0580280082c008003081780b805001055400500180099c0ae0478801400600200088038019e00e50384b815c072037019007c03b01b80c005e02200900380097e07f02000fe07a03b013c07de40e106f835013e092d880e5e3819c09fc702b813f4e19cc1cb7007802000fa07103701a009e04dbc03e010007903b0194071fc0fc07d83c81d40dafc07c03d41e40e406a7d02f81760b2055026bec1e7ee0f3fb07582afbc1d60abfb07783afb41d60abfb07683afdc1ce0a7f7073831fbc1ce0c7e9073829fa41ce0c7f7074839f9414bda0e5e9072f983afac1cfe60e5eb072f38397741b609bfb06e836f741b60cbdf06e836f5c18e097,0xce40cc10c9f0c550c440bed0ba40b830b3a0af00ab40a6a0a1309f209b60991094909010884084807f1079a0743071106f00699067705c505610518050004dd04ba0495042403cd0384033b02f202dd02c802a6028402620240021e01fc01da01b8019601740152013d0128011300fe00e900d400bf00aa00880066004400220000)) else (if page < 13 then (0x4001c80e106b835019e0a004cc001c80e106f03701a80cf0504001c80e106f03701a80cf05001835013809804a8248029a80b404c0254124014cc056027011a08a0066a02d01380950490053901a80cc0647c83c81c80e106e83641a8092e106a034419e0a0038007ae014009904982200310007903901c20dd06a033c1900a004c824a5c07f02780f806002f015003aaa013c03e00f0027e02000fa074030814009a03c01800b40400110074f02000c205e02b814007c02000f806401d70078033c100071032813c0617e04001fc0e605e01f7982f81780bb04d00eb8010006102f0140092047018008002200ee004001840bc050024811c06002000880325806501e00c005a00ca083b01d60ca05d02b815403e01e00ec06002f015006801d55022009002800c005a029010004401c004d8809c049807377024c0be04f00ff8024c0e004ed620d403501980c80540260120044004da06b01680ac005d34065d34055aa8023ddc6c502d015b7817c09f0007f83e81dc0de05f4001f60f707903c41c20de06a033c140092f2070837c1a80cf0497903781a80be05b828013e092047022fc81be0d4067827c125fe0f206f835019e09288014009e04d01800b404001f008ff839c17c0b805b824c06d2e05700f806002f011803b3812609000844012004902380c004001100767024c00f2e057019c08e03e01800bc01dd40ae05602ac1279c093035019809df80ce04981f2f81700b7053024f62824c0e7c40a2049bf03f810007f037015c09e03e01bdc010007103701940615c09303f81c40df2606a03301540140060026c406a00176202b812602ee3813c093fc0de0678003c41c80cf05f02c015e0930477f024c0fdbb8d8a093,0x13af134b12e71276122d11e4119b1152112310c0106a10210f960f320ef30e4f0dc50d610d170cce0c440bba0b700ab10a2409f209b30984090408c808b008980880084e082d07e30758070f069206490600058f053904e204b3044f042d03c9038d0351032202e602c102a0022f01e501a90153012e00fc00d900b8004700250000) else (0xd3867306401234d0320091a70ce60cc02669a339e4a31082d806d9281740b601d00db2402d806d928c420ba01d648310e222fc82b805d8881680ae01a00bb1002b805d888bf20b401a6202fcdfa2e882a00517e81580a801600a2fc02a00517e8ba20ac0165f82e8dd02d4da82c0da62bfd7e04502180140060024d708002026a12b656121642112641111f4a191e442fbbe85a7dac1f0078e2c0e407001900c1c08dda0e00306ef07001835883581a805602a6c406a03380a804ed6069b067013b4e833809da6819804cc900ba01d62005a00d2fc02b0059c58dda0e40326c434d83500a99c8c9355010c0060025540450028009c606771809da68098048d380e50260123f00f806a03301680ac005d8a0fe07901f80c805a02b69a028813c0230007903841a80d006382f814009f04902280c1c006503001680ac054c940ba04f00e803d7c07e02000fa07a02a80f2000f107703a01c80d406782c3c41c80d4068833eb01500a5e407083501a20cfe406a034419e091,0xbb80b860b610b2f0b170ae50aa60a810a4f0a370a0509c609a1096f0957092508e608c1088f0877085f0847082f07e307be07a6078e0776075e07470730071906f406b50683065e061f05e005ae05890564053f051a04f504c3049104790447041503ff03e903c40392033c02e302b1021901d00191013a00d6009a0078003c0000))))) else (if page < 21 then (if page < 17 then (if page < 15 then (0x47c1cc07603701a00ce0460135841b407a02f01700b604a00d47c1ac07602f01600ae04600b58419806c02e014009a04a0065c419006802c014009204600458419006802c01400920460044bc19006802c014009204600447c19006802c014009204600447c11404a015006801c00c005c7c10c046013005801c008003c4820583400a11188120d002844420383400a10287be0ca063012808d0207ba0ca063012808d0187ba0c60237b839d05f02f007c03cf787420be01f7b839f05f00fba01bb82c8065cf0dd4164032e706e60b20196ec34d05800c3741a582c0061b902c006120888a0de02f698323052009256120c1d0068c881400209ac4ad07701ba6a84001ec08003b5a408e0075aa2bf827013001c00c5aa2c0827003969813801cb5458104c0062d415fc130018b4c09800c5802aa824812001200857e0490240024010afc555049004ac00240114086008002800c004ed473f07903c00e4070e820f207801c80e1da8e820f203976839f83c80e5d0c1e4072ed474107801c3a11c5c1d40e6035019ba11c0c1d40e40350193a01c5c1d406ae8470307303900cc064e80717073019b9f03980cd748b5209e00f76907e03e00f8078ed60fe03f76b07e01f39f1c5f6283681ac05a02b6b106d03500b4054ddc0da06b01680adbb01ac056dd86c5,0xf2b0ec70e630dff0d9b0d370cd30c6f0c0b0ba70b430b110adf0aad0a610a1509e3099809670936090508d408a308720841081d07eb07ba07880764073206f306cf06830651062c05fa05c805a30557051804e60480043403f503c30391036c033a02ee02a20270022401f201cd019b015c0137011200fa00bb007c003d00180000) else (if page < 16 then (0x4081e40c30207f03efd01e80ee040fa0618103e81c7080840230807c023c40620118002f81780b80580282020b9b9050de82e6fc1738404201fee05d82bc15a08e0177883b81d80e106782c00e110028011c040011006001fc00e206c03081780b805002780bc0411e04f01780b604f017808003e01d88014005202000880380195500dc05e02800bc04001f0088038018004ed664807582b413e08b01f80be5c12a05501b80d402f0160098044011007002b7013a09a04a02300397003881b80d806802800b74d83f81e40d403f0190027bb00b40568003c41d60e406a033c19a0b00385f028813e7812c01f0007883b81d80e406a033c160070e80717035019b7683c81c80d4068833c0e40700320182e8027804401ed405a027012a0928f017807c02000f805801dbb8d8a0da06b74238183900d406603274038b81c40de04fe506a01a80cc06402a013009002200274038b871c19204fe80717037813c05fbb00be04f00fe9c3398130091748b4e0e004f018004401ec445a707002b80c002e0117203501980c805a02b0150044012e406a03301900a804c0240088009c80d4066032008802400a00300125607203501980c80228481c80d4066032008b901900b405602a01300900120027202d01580a8022009002800c004bd81c80b405602a004a8e07202d01580a80128681c80b405602a004b20150098048011004801400600251c0c805402601200096f01100480140060025c41d407a03701b00d604a0157303200ec06e034019c0b0050024811804c008b883980ec06e034019c08c026be83980ec06e034019c08c026bf83980ec06e034019c08c026,0x12df12bd129b127a12581236121511f511d4118a1174115f114a1135111410cb1075101e0fa10f300ed90e4c0de60d4e0d050cae0c550c300bbf0b9e0b7d0b0c0ada0a5a0a2809ec09950963091708d8085b081c07dd07ab0779072006c7065805e9057a053004e60477040803be0374032a02bb0271022701c3012c00c800640000) else (0xa104c8246f41430207f038c081c40c302079038df82bc13f7e0a1bf058df82f7f80fc03f0207f030c0414301058c0417b0105fc041e20e18083e41c30107c83c6020fd078df01f808003e81e80f206c01afd01e80d7d01a8077d01d80d7901b80d6f00f804001f40f207602c00d7901b8067c80e406ff80dc03f0807c033f80bc03fc406202fbd0568276f417609da104e82468413e09dbf05d82defc1760afe106f03601a00b1030708284133c20a104ef0828413fc20a1048ff82fc16ffe0bf057c041fe0f98083fc1fbfe0bf05dc041fe0e1ff05f827e020ff078d0010003e01e00e0060020fa03d016e202f016e202d008fa03b016dc01e008003e81c40dc050016f101880b790148067901b80a7901a80a7c80e4053880bc053880b4053c4062029,0x92008fe08e908c708a508830861084c08370822080107df07c907b3079d078707640741071e06fb0697067606560636061605b20592057105510531051104f004ce04ac048a04680446042403db03b90397037503530331030f02ec02c902a702840262023f01e801c701a701870167010300e200c200a200820061004100210000))) else (if page < 19 then (if page < 18 then (0x2fd169c1dc0be05782a811c02e014008ae00f003f81c40ce05002480c25c07f03700c005e0260075f81fc07f03981b80bda702000f107703901a80d006601c0098028f207083741b20d406782f814009f049023803d9201740b601fc400a004f014807c02200888014005a01d008803a000e106f037019e0918003841bc0d80678247b583f81f0081b803c010007f03881b009e01188014006002d00e804401df808003e81d00e206e034017005b62093bf03f80fe076037017807b1c04e017007602000f8074019780a003e01800b403e01a0088038017fe0fa077039c1bc0b703f7f83e81ec0ee06f01fa6803b01b80d400b5c08003700f807803701800bc0540290104041fe0dd06d03501995a09d0498247b817c0af053024411ddc0cf05f02bc154091ff07203841b80d40678283841bc0dc06b03501a00c80500263b81ce0be05782a411c02e8002f00f8078038018008003e01a0075c82d4133720b704cfa02d00efa03b00ec080f604073720a904cfc82e416ff20b904cc041fa0f9b10548246c415a091f4063c80c604063e20b1048f882c415b0807c03b8404201dc4043e808604043620af056d882bc1237e0b7057fe03b00fc080fff018fe03dbd05d82d7f417a09dfd05e82ee8413a099,0xe820e020d9e0d470cfd0c700bd90ba70b500b060abc0a720a4009dc09850915090008a9084507c90773072a06ed0663061905ea05a1055805020492043c03bf039d037b035b033b0326031102ef02cd02ab0288026602440231021e020901e701c501a501840171015e01490127010500e300c300ae009b00880066004400220000) else (0x17482020e506b833804401e0090012020e407083681ae0d406602731117441dc0bb04700b80590107f03801b40930380180075fc0df06d035819c09e8802400e2050010004401c00cb00092048013c03e0120078012000e4070835c1a80c904fdf81fc08003f81e80bc04f017c001fa0fa076037017607cafc11004502180e2050023808003e0110060012bf022810c04f00f803c0090007883b01c80d4067824c0e11007f833c126071028013c0400110064001fe0fd07603ac1b80ad8003f81e40d403f81c80c804f01680740237c07e01f40f407103601700797e07f02000fe079033817807d0007883b01a00cf05781c25c06e01f00c005e026005d800fe061027813404001de801c707203580ac04dee05782a814c0a101762008083d016409401a67027812008f045021b8e0e7064ff83ac1760b2057826aaa071c19204f0024f01780b803b010007c03a00e0064001fe0f207583781ac0d406782bc11c02ed8a0e607203580e406603201680ad0107083781b40d806a034019809cfc06e83681a80cc04e4001f80f1075039c1c80d406783300e1780b005682a814808c8003fc1d60e106d83581a80cf03b4001fe0fd07583841b80d4067c001f20f107703901a80cf06482c38e0cf064c001fa0f4076036c17807c8003c41d60d406782c015b7401e40db06a033c17c0a0047022c04401ef206a033c17c0a004f826812408e00f5800e2061028013c09a02000f8077b597e0172071034819f4019e0c906382c0140091027e802c01400910458222000e4070835c1a80cf0648283c81e20eb072035019e0c905802b4153a70b4e0e50117412fd17441e40eb072035019e0c903900c405fd042e00f207802000e406e03401400615f81200100026c406a013809bae0d402d013809bd08e06170078039010007103601900a004f01878833c1400910470233c41dc0e807082462005002780bc0400110067e83e81e80ec06e01f2000fe07903500fe07202780c005a01d008f0206a02840c005a02b015004401edda10007e03c81a80d006782c010207f03901c00c90007f03c814004f01800b403a011,0x182d17ba175616fd1699165015ec1586152f14cb147413da1381131d129f124811bd115910f5109e10470ff00fa40f5b0f0f0ec60ea30e5a0e1b0dab0d200cad0c3c0bf30b750b2c0abb0a5709e609c3096c09150888080b079a074e06eb06a2063e05c1058f04f504750443041103d5033b02f202b6025f0216018b011800710000)) else (if page < 20 then (0x34d02700c20590110066d303901a80cf058028012208e03080840210007903901c20d706a033c14009204882378e057024c001c80e106f036c1a80d006382800c1cf80de04f017e9a030814409fc008003081780b005001f00f007003001071c0ae007aa808a0430012c006102b813c09a01d00ce7306d015c098048e506b033810d9cc1e40e606a032013806603201580a8048ba009e00f004a10047014006001200600270035819e05602680880417e01d80a404e82440e2031e82100072836c13a07ce820fc07281f3901ac0cf02b0134045c00c905c024c1200210087a02f01700b604a01f008003e01a0074001fa0f307602765c11003f814009e02f010004401c007fd07082741271e02f016c07602000f803ba01c5c0fe06f027df01f808003e81cc0d805ce060fc07903c01c808003081780a004f02680c0041da8e060f20720192000f207203841b60d40678277a083f01e40e003e01833c0fa0710278134096020008f4107e03c812607ce2061027813405e02000f80479f83f81e40f003f01c3b51c0c1e40e607201939f83f01e40f003e01c2700ac04d0115f81fc08003f81b80bc05b01dc001ca0cf04881c3a11c5c1d40e603881bc09fc80cf04e015809a0228003901c20d706a033c192091e8470307201c40d806402f014009e04a02300c004001f00b003ba11c0c1c8071037819009fe40f106a033c15e0a004f824805c01eb883f810007f03701780b602000f803b300d805c027813409402d010004401d00071036013c09a02f01000440195f82c209e04901b80bc030017808003e00e0025800e206102e014009e02000fdfa072835c19c0ac0160088024004afc0ce0498218014004b000da06a033819209000900400096004001840bc05c02800775883500b405602a5d0079035019e0be050026812408e011007bbc1a20cfe0617007f03c01c808003881b00c805002780c38183c81e00e40380193c00e206c03081700a004f017808003f600aaa0f004902400e0010,0x16d6168a15fd1572154f14d1149f146d13e313c0138e133712f812c9123c120a11b3115d110410b81086103d0fe70f6b0f2e0eb00e810e2a0deb0d940ced0cae0c4a0bfe0b9b0b5c0afa0aae0a620a1609e70983094608ed08a4084007720719069c061e05a105310497043303c00374030102aa026b01de01bc012200d600590000) else (0x6c5339824c0ec07103701840ae04f02300dc04001f0076c504981e40c205702780880415f81260900085840dc05e02b814009e04a01f008003e00ebc05c010007903b01c40dc06802c014362847812605702780dc04001f0076c504981c00c205702780880417907f02000fe07603081780b004f01f0082bf024c09e01f007f41072033c1260810390186fc0fe067828012608003b01b80c205e93030801f62824c0ab1e02f00dc04001f003fc01e0078802400e2061018008002200e004742381871c1c80cf032001ec20ca04001c80e206e02f01680a8050027811806002200700280097004001c40dc0650285c410007f03701840bc05702800f8041ac4126056ae047003d8010006102f01540417004001c40ca061008f410be03ac17c0bb057824c1000740366c434d0380126047010001f621a681a804e023801f7705801780a004982000c205e02800838185f81fc0f807903a81c808003f81900bc04f01f00df8e067003ff03e017c0b805b824fb817c0b005782a814d0007f02b015009c049824009e0288003c419e0a904981c3e01c00d9064024fa41ce0be05b824ff01c00dd066024ffc1f20b7049eee34d024c0c205d02c80771003f41f209301a4001f20f1077033c126070b001840bc05502800838185801c00cf050824c0e406102f01600a1700af050024c022009003d7e049807c02200f00271c1fe0eb066824c122071018f1c1cc0cd057024c05dcc0ce064024fb01d60bb05802b411802cce609302a01300916e0af054824f6202d81260368003fc1ec0ee075833c1600afe406782bc1400930488230021980ac0480234115c5c1e00eb038008f4d83c01d60d603801980c8056ca05a02b0048014006dc05e028013a09a04a4001fe0f207703a81ac0d406782bc14c087af047821ff81e007e0384600b00490148080032016f206a033c17c09f04b024812208e,0x158714d3146d143b13b0133212bf125911ce118f113610b810961071102710080f970f3e0e650e1b0d9d0d780d570d0d0cc30c430bea0b9e0b1e0a6a0a4709fe09b5094408fa08be08820846081707be077f072806de065105fb05af054b050104d2047c043d040e03dc0378031502d9029a023401ec01a3011800f600c700700000)))) else (if page < 24 then (if page < 22 then (0x3bc1be0cf8e01840b603b00e80335c18e0af050027c123c80e106f035019e0cd0588276b0138090046822aec15e0ad0177982f81780bb0555f02f01760aa049cb807c02f011804401d3a01f00ec04601d00d703079008f6813c09c04d82481157e07f01fc0f407102f013c07dd00e071e04f017807601f00e803abf022810c060007e4807e83ac15e09301d6ee04981cf6203500cbc0cd880e6072024c0cc05b8f01840bc03e01d807c01c00bba012e04981b807c030017809800d8801e80bc05c024c069f80eb06682e815409304001e80c205e02a80839019c0c905b024c06d9cc13809302b012260126071030807f2403fc1d609301d00bb9012605602a01380900220050018009ac4126054d8a16004981c40c205802700f804001fd8a093030817c08e01fd8816006a01c40c205e02600676203ac19a0aa04980f407792017c0bc055024c0759201d60af05580f6fc15f8aaa0ee075833c17c0af03880c762033812604ed8809301f807e6c03e01b80c804c01900b4d815e09303880f806202300b6c43398352c20fe04982000dc05e02d808003e00ed8a093011cc024c031300930108063a11c0c2220e403881900bc057027813409403e010007c01db141e20e7072032412605701172037819e0ca06302bc126091d8a09302f813f3c19a0b004e824411dbbc1e20e6072037819e09303901900c19cc12607102a014409fd08e061700a703900e206e03401900bc04f026811806000ece60e4049819c0a804f023808bd816e0b2053025806dd08e0614e07201c40c805e02781340940460076c5064826412609102b813c04401f00bc4009e049014807c0231e049813407c02200f80740357c0ae01f9c04c024c04201fe8470307201c40de064017ec507f024c0c2057027808804001f,0x146a144813fe13b51352131612e712ab126f122511db11b6116d110910f1109a105b100f0fea0fc50f6c0f080e950e490db20d690d2a0cee0ca20c250c000b800b340ace0a750a2909ea096a0938090608af084b082607a80783076107320671060b05a80576052d04ad046103a0033a02f1025701d7018d0129010800cc00730000) else (if page < 23 then (0x3fc1e40e406a033c17c0bb04e824812208e8f017807c02000f804f1103c81a80cf05f02b813a09204700b803dc80d406782c014009d049024411de40de06a033c17c09f04e824811c01eb002000c205e028013403b88815c09e017007bc41c80d4067828013a0920488238021c80d406782bc14009d049024411c010d620e406a01fc0ee07203501900b4054d625540e3835019e05400276b35885f82020fd06a01fc0dc05401deb10bf035010007f03d01e40dc06102a00fafc0fe04001fc0f406102780be000f207883901a80cf05802b72502fc13e03a01b70307903c01c8070e820f2076035019e0bf03901c2000f207083701a80cf04902477719cc19c04fd386730a701c40dc06d03581a40bc04f00769c33981c40a204fafc11004801c409e0300100038018004e3835c10f8801760ad0175d004e0248039d80e406e035019e0cd065027412204c9d01cc07c03c01d80ab5803901a80cc0270132c007d030816c0a004f0106ee34d804f8b1a70ce60e406a6f027812f76058010006102f014003bbb0d360d4ba011e04f017807602200e803b761a682c008003081780a001d8f017809e02f010007c035b101a8059026011fbc19e08fd4050827c12a0929402a00d003501800b4052008be03f010007d0328170079a70ce6065b001f40c205e0280134041bb01ac0d4067015308144093e00cf06401c40dc068030816009e0490180080011a00c9054828012208ef206b035019e0bb050027c11c01ed886738003e41e20ee072035019e0a9ddc67306a03200b404f023fb83a41c00d906a7203501a00b005682a414009104700429c06e02f013c09404900700269c06e034817809e04a024803b771ac41a97e0afe0ac04e004401bfc0f803f81e40ec06803081780b004f01f00e0041fc07f03881840bc057028013c07c01f00744410006102f015c0a003e00f803bf810007f03701780b603b010007c01d00071037014009e04901800a403e011,0x165a15d0158614f91489140c13b5137612f9127c11fc11a31123109610320fce0f8f0f500eea0e860e540dc70d880d080ce50cb30c810c040bba0b6e0b170af20ab30a920a390a1409ae094808f108b20890085407f007990774071d06de06bd061905d00560054804e4048b044f03d2036e030a02e5029901f5016b00fa007d0000) else (0x101079035019e09f04d024803d7e02000fe07902c415e04f0110074009c80d4067832415a0a004902440219282000ff072035c19e0be03f00e806d0007e83c81e20e406a033c160070f2072035018e07203301900a8048023808802400a0030012000fd07903c41c80d4068033c160070ba455504f008803c012ba01c704902180ce01200264a2fc83b819e0be0580278074036017007b1003b819e0be05802a812402ecf049024411f748b52022ba05a70115d22d3827804401ecf057824811fe40f1077839019ffe0fb07b83c81c80d4065824bc81de0e406782bffc1e40ef072033fac19e0cb064021a7c13a09b0437903a81cc0e4e605b02a014e08601349022810d74025c07f03700c005e02600962006782b809e03001780b404001f00d002f901a80cf06602441180870087583901c00ce033018009dac41d60d606a01980b4056d0048823811808800862005d80c4023e605a02b008f62071c1a80cf049019c009fe0f107282bf681ac0d404901a80cc06402d015a4c0b405601f807ee007103701b00a003fb801c40dc06c02800e7601400990498222c00c904982440e206102b814009e01f9302d01580476004001840ae050023807f8419e0b004882381196003881840bc05c028007fb583d81ca0d804081c7941600ad04e82300597003c81c40d805001800a7a11c5c1ca07103780bea00e204f02480c0052026012007c0232c03e81c406002d011e502ec15409d048823811600ac400f1072833c1600920170048021ac41ac0d403c8164033ac42300d606a02600b003800f80640115c09003f818409e03e01800bc04c0200088038011900a8048022410db1412607f02f807ee804b80dc03e01800bc04c0120036b106a016802769c1ca0da06a0168045c581c80d4002ff83c81be0d706a024b2403e817c0bc055027411603a,0x150514a1142113b1133112c012021184113810df10520fec0fbd0f980f730f340f050ec90e660e2a0dee0db20d830d540d0b0ce90c830bf60b930b3d0ae40a9b0a690a3a09e109b20942090608bc0872083607b80789073206e90692064605fd05a6055a04dd0493043003bd037102f1024d021101d2015f012d00e100af00660000))) else (if page < 26 then (if page < 25 then (0x10007e83e81b80cd05681f3b585f81fc08003d01b80bc03eb002000c205e02b8140092020e206102f01700a004f010004401c00cfe071030814009e049010004401de60be05e02ec1177409e03d017807c03c01d80c803e01d00771c0920079303f01e00e6036ad050027412208e04400427c124091047ec42aa03380a8004bc03e010007f03c81a00b0037e606b033c1900c7043013f57e817c0bc05d82a81352c05601b0078030016808e5c0ae03700c005e023007554088024009e049018008003a01100755408f02780ae02f010007c03a00e0027802000fa07103281700a003c01876b31005e02e00f8056829410007d03b01c40d805802800c2c007103081780b804f0107103701840bc050024808002200e8003fc1f40f607702fafe0cf04f02000c205c02780ec03e01dc9007d01e80bac008003c81840ae0500104001fe0fa07903901c20cf05f69a2aa03901a80cf06602c0124091044818409e0220100012e803fc1e40d606a033c13a02200f5d2050827404401e0080013c41c80d4067832413a092048c001fe0f2072036c1a80d0067832417c0920475d0079036c1a80cf05f028013a092011007bc81b60d406782f814009f04e824803de40e406782f81600af049024411c08d044f2035019e0c90580274124091f2072033c17c0af056824805d0007903c41d00e406a033c161e40f107203781a80cf065031811d5f81c80d406782fc12408c0090042000f207883901bc0db06a033c1980b004701b2e9038414202200f00400097e01c80d406783241400920160088020004bf00fe07903b81a80cf05f02bc14009f049013c044004c945f908083b819e09e03f80fc03dc80d4067832415e09d0490247901a80cf06482b413a0920488043c81c80e006d035819e05a02b0134044020ba45a706d833c17c0a0047022c04401ee406b833c17c0af05002440210007f83901ae0d4067831817c0918003c81e20e406a033c1920a00490244021888bf20f2072033c17c0b0056824811c02ec445f9079039019e0be056824805d888ba20f2072033c17c0b004902380e2031c445d1079039019e0be0580248062011ee07203781a80cf0650318124091e406a033c1600a00490244118010f2072035019e0be058027c1240910084001fe0e406b833c1770007903c41c80d406783241600a98003fc1d40e406f035c19e0be,0x1aed1a961a3019cc195018e118a5181b17f817bc1766173716f81694163e163615ed1596153f14bf143f13cf130e12b7124811fe1180114e10f710930fd20f5f0f060ea30e0b0d7e0d010c770c140bb10b4d0add0a6a09d2097908ec083807c5076206f2066805e805850514048903fc038902fc027c020c019c011f00d500640000) else (0x2fc033412603b01580700179201ce0cd057024c0b604900d00380176004001840b604f024808003bc00cd04e824c0e2061027012408e01fe846b034d8390126066032013b3812408fc00cd0500274126073038818408e01fe0066828413a09302ff0024c0be04f00ff703781b80cf066832815c09e04e824c09c00ee106f033c19a09d049df8076033416009d01d80ac017da0cd04e824c039c0c1fe0ba049816c036006ff05d024c0b603a011006c00d26081038816c037fe0fd05d824c075fe0fd075838419e0bebc050027412608cfe050824c0e206102d813e8413c09303881840bc05c02780f80359201f40a104980eb6215f819e0a104f024c100061028013c09801cd880fc050824c0c205e027813004401dba057e050824c0e2061027807c03a01100757e049807402200d003508274126071030813ee81698afc0a104981c40aa04f00f803b770338190093e0049814409e011ba009c049812002200d00367307f833c126070027de02b014009d0498242000ff07c03c41dc0ed075833c17c0b8049cb015806c01e00c005a0059602b00d803c01800b403600bf807a0290126039014e9b07f83c419e093038015009f9cc2000f807883a41c80e0067824c0e006c00ffe02b012603d01dff83c41bc0cf04981c3fc1e20df067828012607001d7f833c1260700268066000ee072038019e09304081c00c1bb81f009304001e40ec04f02480f806e01f00c803a000ff07e03d81e40ea07203781b40cffc07d83c81d40da05d64807f833c17409c049824010007102f013c07c038011008003fbb8d36093d360f807903901260780327c02000f207603881b80b005001c00c00537e01d00b80580298110028b5774efde23c976004001840bc0500248066000fe07a03701840bc05c028013c03fdac2000ec06e02f00fe07b02ddc410007f03881b80c205e02d814009e01fba20ac05401c40634e03d81ac0bc050027811801ddac2f80fc03d01b00c201d,0x166e16151595153114b4144e142d13b01367132b1294124b11e511a9115010ed10b11075102c0ff00f9a0f1d0ede0e440dc40d370ceb0ca20c220bf00bb40b5b0b0f0ac60a3b09e40980093708d1083707fb07b2074f0706069505ee057005270459043403db035102f802ed02e202d702cc02c1026a01ed018700fc00bd00590000)) else (if page < 27 then (0x6ee0b883f8126080037017804000ee84703070824c0e206a03201780b6049010003b8412607102f015809002ee840e104981ec0e206d02b012007402e01149824010007f03981a40bc05002600c002200eb883841760ac049824010006e02f014009e03001700624c120071028813c045c20cf05d82b012607102f014009e02e00cf4238185f81fc0e404001fc0dc06d03481900bc03eb00093048013c01fc20cf05d82b0126091038817809e02ea90500264126091d38673070833c19209304881fc0e205002780f806002d00770833c12607102f013c063fe0e1049817ae00f004001c40dc06c0278047fc1cc0e1049817b8412605e011ff02b812605e027808c041b101ce0930277f03a81c20be05d827412603ae10498178077bb825c0b804981fc0ee06e02d00f806000ed3457e088024c12004f01800778419e0b00578244119d08d3867304981a80cdc0c2fc0fe07c024c10007a03901900bc04ffd070833c12607000e57f04e024c0395f81c20c9050024c0439cc19e0cc049815a3c05701f007c03200ee10668274126091afc0d006782bc14009304400433995f822009302a014009e030016804401a004bf03f812607d038817809e03be84703072031c0d4049023d80088024c120071028008001800a0040018009c0c1fe0e6070833817c0ac049815809e03e01749817807f2606002b80fe4c0e006101ff2824e4c03d69c15c0930174001e20e4067024c0e19c0a004e824c12006102e81580913809303881840bc05602781200440110076ec049f00338126060dda0e0067024c0c1d00ddc0e4067024c0c804fdda0f807303901900c704981e008f00072024c0e004ee404981900ae04e02669b04981cff81c809303901c40dc066030815809c04c02400ec05fc80e0067824c0c004e9004001c40dc06803080c002200c004703072033813809302772033812604e02670308003f41c80cf04981c33817409301d5d024c09c03a,0x163f15cc153214dc144f13b8130612bd1233118c114d10d010940fd30f7d0f4e0eea0eae0e7f0e290df70d940d650cd80c720c290bdd0b500b070ad50a890a4a0a0009c4095e08c408600807076d06d306b106820653063e062905f705ad053d04b3049b046c042d03d40361032402db02b6020501bc013f00f300b7005e002f0000) else (0x7423a09c0cc905d02bf03fc1e40eb07303901c20cf06382c815e09e04e026812608f03901c40be05b02a0130090047017008804001f00e803b8419c093038813b9c1c2093038f0308f83f812607203881b80c805e02800c36295f823c09302f008003a00e0025c41fc08003f81b80d605e028013c08c03e0077082ec15809303881780ae04fe3838412607102f013f84126071017c001fe0de05f024c0ee06a0277d03d81760b704980ebe81760b2055026807592025c0ff04981b806002f007002ed30384126021c900ff04980bc04e007c905a607f824c0e204f017808003600e00580138419209304880632403d814c09301b70307f024c0e206402f014009e02f015003b770384126071c400bb03880c7621a680e2051,0x8c306fe06c206930606059304fb0498044e041f03bb0372032902b602840238019e016201230096006400320000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1750 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<4397 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6MidBank) i else 0x6000000000000000800000000000000000000000000000000000000000000010000000000000000000000000000010000000000000000000040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000080040852000080800004800054088000000600008810118000004005a0004000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<4398 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<4398 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<4398 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<4398 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<4398 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<4398 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<4398 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<4398 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<4398 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<4398 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<4398 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<4398 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<4398 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<4398 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<4398 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<4398 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<4398 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 64, refAt (1088+i.val)<4398 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg18 : ∀ i : Fin 64, refAt (1152+i.val)<4398 ∧ rawSeed (1152+i.val)=rootMask (refAt (1152+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg19 : ∀ i : Fin 64, refAt (1216+i.val)<4398 ∧ rawSeed (1216+i.val)=rootMask (refAt (1216+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg20 : ∀ i : Fin 64, refAt (1280+i.val)<4398 ∧ rawSeed (1280+i.val)=rootMask (refAt (1280+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg21 : ∀ i : Fin 64, refAt (1344+i.val)<4398 ∧ rawSeed (1344+i.val)=rootMask (refAt (1344+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg22 : ∀ i : Fin 64, refAt (1408+i.val)<4398 ∧ rawSeed (1408+i.val)=rootMask (refAt (1408+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg23 : ∀ i : Fin 64, refAt (1472+i.val)<4398 ∧ rawSeed (1472+i.val)=rootMask (refAt (1472+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg24 : ∀ i : Fin 64, refAt (1536+i.val)<4398 ∧ rawSeed (1536+i.val)=rootMask (refAt (1536+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg25 : ∀ i : Fin 64, refAt (1600+i.val)<4398 ∧ rawSeed (1600+i.val)=rootMask (refAt (1600+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg26 : ∀ i : Fin 64, refAt (1664+i.val)<4398 ∧ rawSeed (1664+i.val)=rootMask (refAt (1664+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg27 : ∀ i : Fin 22, refAt (1728+i.val)<4398 ∧ rawSeed (1728+i.val)=rootMask (refAt (1728+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1750) : refAt i<4398 ∧ rawSeed i=rootMask (refAt i) := by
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
    · by_cases he21_24 : i<1536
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<4398, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1750) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<4398, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1750
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbb85a9802ee124e00bb8514802ee0fde00bb84208330a015705770055c3614015704650055c2bac015700570055c355401570a9d0055c2c6c015706a50055c1bbc015706e50055c1b6c01570be50055c34ac01570da70055c2f4c01570d9b0055c182c01570d290055c04bc015706030055c0afc015708290055c2384015703290055c20840157063b0055c16bc015702470055c2a1c0157088f0055c0c04015705350055c14cc015700ab005dc1cec017700bb0060c34cc018308cf04a7402ee1a5200bb8543802ee065200bb8695802ee0ae200bb84eb802ee19d606b08055c318c015705770055c3614015704650055c2bac015700570055c355401570a9d0055c2c6c015706a50055c1bbc015706e50055c1b6c01570be50055c3644015706d50055c366c01570ae50055c34ac01570da70055c2f4c01570d290055c04bc015706030055c182c015708290055c0ca4015702bf0055c20840157063b0055c0b64015709bb0055c312c015705af0055c0cfc015705350055c14cc0157060d0055c27b4015705e70055c1f1c0157063d0055c2a1c0157088f0055c0c54015703010055c0bfc015700450055c26c40157069b0055c0c6c01570a210055c232c01570ab70055c29ec01570d510055c2c04015700630055c031c015700c10055c1b7c015700610055c206c015700bb0055c286c015700ab050c4015e18c6005782bb8015e1a56005786d38015e17a6005781988015e1b36005786c28015e08ca005785758015e15ca005781958015e1a520057817c8015e0a960057829a8015e0a66005782a48015e0d3a005781a38015e1b52005783418015e1266005783388015e17ae0057818e8015e1446005785ed8015e03a60057858d8015e15b6005785598015e0d4a005786898015e0dde005783728015e0db6005785f28015e0daa005786c88015e15c2005785278015e0652005786758015e04de005783278015e04260057853d8015e0fe20057802b804b61042012d8564804b61052012d866e804b61296012d8623804b6008a012d845d804b61376012d819f804b60fee012d802a804b60d4e012d834d804b619ea012d8313804b615b2012d83d1804b60182012d8297802ea00ab04e5002ac138400ab068b002ac074400a9005786318015e0aee005786c28015e08ca005785758015e03a60057858d8015e0d4a005783778015e0dca0057836d8015e17ca0057836a8015e1b52005786cd8015e0d3a005786d38015e1a56005784998015e0ce2005785118015e17a6005782998015e17ae005783418015e17b6005785278015e0652005781378015e04260057853d8015e0fe2005786758015e0c9e005786c88015e063a0057856d8015e1a26005786948015e1566005783068015e068e005781988015e15ca0057819b8015e0a6a005783018015e10f6005780968015e0d36005786888015e0d4e005783918015e09ca005782708015e0e320057852f8015e0a320057828d8015e0a2a005783698015e1986005780218015e00ae018580f3806160316018580f180616030a0617819f8185e0666061786bc8185e0562061780dd8185e046a061784dd8185e15ee0617814880992025b0c630096c21ec025b0a4f0096c34a4025b012d030bc15dc0c2f0d85030bc11940c2f0aeb030bc074c0c2f0b1b030bc1a940c2f06ef030bc1b940c2f06db030bc2f940c2f06d5030bc36a40c2f0d9b030bc1a740c2f0da7030bc34ac0c2f0933030bc19c40c2f0a23030bc2f4c0c2f0533030bc2f5c0c2f0683030bc2f6c0c2f0329030bc09bc0c2f0213030bc29ec0c2f07f1030bc33ac0c2f064f030bc14d40c2f032b030bc2b840c2f0d91030bc0c740c2f0adb030bc344c0c2f0ab3030bc18340c2f0347030bc0cc40c2f0337030bc0be40c2f049f030bc185c171b0c7105c6c33d4171b04b505c6c189c171b06d305c6c1e8c171b00c105c6c0624171b004305c6c14b4171b052f05c6c05fc171b0b8d06d5c34041b5708bb005d42e3618c60b8d80e982e3616360b8d835282e360dde0b8d837282e361b360b8d834e82e361b4e0b8d869582e361b520b8d849982e360ce20b8d851182e360aee0b8d85e982e361b0a0b8d823282e3615ca0b8d818a82e3615ea0b8d856f82e360d560b8d80b1826ea149f0c630527c074c149f0b1b0527c1a94149f06ef0527c1b94149f0d2b0527c1a74149f0da90527c24cc149f06710527c0c74149f0adb0527c344c149f0d290527c2acc149f0d9b0527c369c149f0a230527c0d1c149f03490527c15dc149f0bd30527c0cc4149f0d850527c1194149f0ae50527c3554149f0d630527c35ec149f0d010527c2b7c149f06030527c34dc149f08370527c2bd4149f09bb0527c21ec149f07230527c1aac149f05290527c1974149f01630527c07e4149d01d386318074e1b3601d3834e8074e1b4e01d386958074e1b5201d384998074e0ce201d385118074e063a01d381a38074e069201d382bb8074e17a601d381988074e1b0a01d382328074e15d601d385728074e065601d386948074e0a6a01d382998074e14ce01d3830c8074e0e4601d3869b8074e143a01d383528074e0dde01d383728074e0db601d385f28074e0daa01d386c88074e15c201d385c68074e1a6201d386aa8074e1ac601d386bd8074e1a0201d383018074e1a2601d382788074e106e01d3843d8074e0a1a01d382878074e0f7201d380e98293a171b0c6305c6c14d4171b032b05c6c14cc171b057705c6c3614171b046505c6c2bac171b0d2b05c6c1a74171b0da905c6c24cc171b067105c6c0c74171b0a6705c6c0d24171b0da705c6c2f4c171b033105c6c0d1c171b061905c6c1c8c171b0d3705c6c2874171b06a505c6c1bbc171b06e505c6c1b6c171b0be505c6c1b54171b0ae105c6c3644171b0d9b05c6c288c171b0bdb05c6c2f5c171b068305c6c2b94171b0d2905c6c0c04171b054b05c6c15d4171b054905c6c15c4171b032905c6c2a1c171b0b8d06d5c33ac1b57026f06d5c1c241b57060306d5c36ac0e75) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xab86cd802ae1b0a00ab8232802ae15d600ab8572802ae066e00ab8694802ae11c200ab829a802ae0a6600ab86aa802ae065200ab854e802ae0c7a00ab83e3802ae0bce00ab8097802ae163600ab8306802ae15b600ab8305802ae0c0600ab8352802ae13da00ab84e1802ae104200ab8414802ae057e00ab8377802ae05ca00ab831d802ae0dca00ab819d802ae067e00ab82d7802ae05b200ab836d802ae049200ab84dd802ae17ca00ab8182802ae189600ab836a802ae1b2200ab8055802ee1a2200bb8353802ee0e4600bb824f802ee199200bb8345802ee0e3200bb80e7802ee03b200bb82e1802ee102200bb834f802ee0d5600bb8079802ee119600bb855b802ee0f0600bb853d802ee0052) (ReplayFast.packedGroup 2 0x3061a5200c1854e80306025e00c1858d803060c0600c1835282b2201770057005dc15dc01770d2b005dc369c01770bd3005dc366c01770d29005dc152c01770549005dc13340177049f005dc0f0c017703db005dc35ec0177094b005dc04bc0c0500ab8631802ae00ae00ab82bb802ae1a5600ab86d3802ae17a6))))
def a0 : List (Nat × Nat) := [(42,0x1f809c04001f40f405501e008003a01a), (43,0x70824c0e204e), (85,0xe104982000e203b), (93,0xe104981c40aa03a), (96,0x1d609302f813c07402e)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc186948030619de00c180558030614d200c182b880306150e00c182ba80306024a00c1832380306175a00c1834e80306068e00c1856080306163600c18352803060dde00c18372803060db600c185f2803060daa00c183698030614ae00c1869580306122a00c185a3803061ab200c1856580306025600c1830180306156a00c1849980306030a00c1809680306144600c1801180306108600c1859980306176e00c1843c803060fca00c1802480306010600c183fd80306031600c18066803060dbe00c186b48030614f600c1808380302019b006b0066c202c019b009d0066c03341035018b86318062e0a6a018b82998062e00ae018b86948062e19de018b80558062e14d2018b82b88062e150e018b82ba8062e024a018b83238062e175a018b834e8062e068e018b85608062e1636018b83528062e0dde018b83728062e0db6018b85f28062e0daa018b83698062e14ae018b86958062e122a018b85a38062e1ab2018b85658062e0256018b83018062e156a018b84998062e030a018b80968062e1446018b80118062e1086018b82bb8062e17a6018b81308062e17b2018b83828062e08ca018b856d8062e176e018b843c8062e0fca018b81948062e0602018b86798062e19da018b83918062e0ac6018b85418062e04de018b84698062e0432018b86b481b7a030b02fd00c2c151c030b054500c2c1fb4030b086900c2c209c030b0a3b0112404b618c6012d802b804b61a52012d8677804b60d3a012d81a3804b60156012d8560804b61636012d8352804b60616012d8543804b60ae2012d82ba804b6024a012d8382804b608ca012d8572804b60aee012d8194804b60256012d8301804b6156a012d8695804b61ab2012d85e9804b61052012d805d804b61376012d8625804b60a6a012d8299804b614d2012d8323804b6175a012d8377804b60dca012d836d804b617ca012d836a804b60da6012d8564804b60092012d82a4804b60a96012d84a5804b617b2012d848a804b61666012d852b804b6168e012d856d804b6176e012d843c804b611c2012d817c804b605ce012d84a2804b6067e012d82d3804b60426012d853d804b6020e012d8060804b619f2012d8678804b619e6012d8674804b60f32012d805c804b603aa068a8060c34a4018307e50060c29a40183064f0060c048c01830ccd0060c04c40183013f0029402ee104a05f68055c34ac01570d0d068e4015e1a56005782bb8015e1b0a005782328015e15ca005786cd8015e1b4e005785e98015e00ae00ab8055802ee068a00bb843d802ee0fee00bb8301802ee137600bb86af802ee05b200bb8194802ee153a00bb8305802ee105200bb815f818ea015700570055c15dc01570d2b0055c369c01570bd30055c0cc401570d9b0055c3614015704650055c2b940157032b0055c0cdc015705450055c14d4015705330055c1524015700ab005dc02ec01830ac50060c1184018300c10096c34c4025b0d630096c3674025b06030096c1a7c025b01750096c3594025b012d00c2c1864030b072300c2c0614031706a500c5c2a5c031705e300c5c2ca403170d4d00c5c3694031701d100c5c062c03a70d2700e9c1b5403a70d9100e9c2b8403a70da300e9c1cec03a709cd00e9c20c403a7083f00e9c26ec03a70a0b00e9c0a4c03a706fb00e9c350c03a7016100e9c069403a7018300e9c07d403b901d186478074618c601d186c28074608ca01d1802b807461b3601d182bb807461a5601d186d38074617a601d1805580746018201d186b1807460c0601d180ba80746017601d185628074608c201d180c2807460d4a01d1859480746025a01d1830c807461b3a01d1834f807461aca01d1854b807461b4a01d182f1807461a6201d1857580746065601d1829a807460a6601d18378807460dca01d1836d8074617ca01d1836a807461b2201d18570807461b4601d1839d8074603a201d384678074e1a7e01d381da8074e1ace067080e8c323c03a30d8500e8c119403a30ae500e8c15dc03a30aeb00e8c02ac03a306f100e8c1b9403a306db00e8c2f9403a30d9b00e8c34ac03a30da700e8c2f4c03a3005700e8c030403a300bb00e8c2b1403a3046100e8c061403a306a500e8c178c03a30d9100e8c1b5403a30d6300e8c180c03a3017500e8c2ca403a3012d00e8c186403a30d9d00e8c1a7c03a30d6500e8c2a5c03a30da500e8c14d403a3032b00e8c14cc03a30ae100e8c368c03a3073b00e8c273403a309bb00e8c20c403a3072300e8c34c403a30d2900e8c151403a3054900e8c0dcc03a301d100e9c0ed403a7084100e9c282c03a70cdb00e9c0a4c03a702f300e9c1bec03a70d4300e9c2d4c03a709bd055140746158a01d18230807460bc601d1854b80746066e01d1840880746031201d1869d82d4a0317057700c5c34ac03170da700c5c2f4c0317033100c5c04b40317061900c5c1c8c031700ab00c5c02ec03170ac500c5c11840317018500c5c1a9403170d4d00c5c015c03170a9700c5c366c031700c100c5c36740317069f00c5c359403170d6300c5c180c0317017500c5c0cdc03170af500c5c367c03170d6b00c5c35c403170d7b00c5c35d411f90185864a806160aee01858096806160c32018583918061600ae018586cd806161a56018586d38061617a601858055806160182018586ce806160d3e01858198806161b0a018582328061615d6018585f3806160dae018582ba806160ae201858377806160d5e01858372806160dd20185857a806160db6018586cf806161ad6018585f2806160e12018586bd806161ada018586c88061609420d7c8096c318c025b0d9b0096c15dc025b0d2b0096c369c025b0bd30096c015c025b00ab0096c0304025b0d9d0096c1a7c025b0d650096c358c025b06030096c05d4025b00bb0096c3614025b04650096c2b94025b03370096c2c6c025b060b0096c1a9c025b06a50096c3604025b06ef0096c1abc025b0adf0096c1b94025b0af50096c26ec025b06ab0096c35ac025b0d710096c35d41021) (ReplayFast.packedGroup 3 0x1d383d18074e04a603d880e8c15dc03a30d2b00e8c2f4c03a3033100e8c180c03a3057100e8c1f9c03a308bf00e8c22c403a30d9900e8c0b5405c900c186318030600ae00c186948030619de00c1819480306015600c18095803060c0600c182bb803061a5600c1834e80306068e00c18560803061ab200c185e980306156a00c185ec80306159600c1849980306030a00c180c5803061a0200c18543803060ae200c182ba80306024a00c183828030608ca00c185728030614ae00c1848a80306168e00c1851d80306146a00c1850c80306018201d184dd8074605b201d1815a807460bee01d1846b8074610de01d1816b817ba031702dd00c5c208c0c7500c18631803060a6a00c182998030600ae))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x618198801860ae2006182ba801860e0a006182328018615ca006185d6801861a52006185db8018606020061817c801860a96006182a3801860176006181738018613760061819f801860b4e006182d7801860ff60061805c801860ca60061806180186018a006180ea80186103600618030802b60c4600ad804e802b60d1600ad8182802b6015a) (ReplayFast.packedGroup 0 0x1860c06006182bb801861a56006185ec801860316))))
def a1 : List (Nat × Nat) := [(43,0x384126071), (48,0x2000eb06f033c1940be05c02b812608003f01900b405602380ec06002f015008003400e), (85,0x70024c0c004e), (93,0x1fe0fd075837819e0be), (96,0xd9050024c0e205f), (102,0x2b810003e01e00dc06002f01500a404000e), (150,0x100057824c0e205f), (194,0x2020ff0700320132093), (197,0x2000ff07703ac1bc0bb), (232,0x10007703981bc0b904c824c0fc04e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d183fd8074600c601d1806180746017201d182438173a029b0c6300a6c34a4029b005700a6c15c4029b057500a6c1edc029b06bb00a6c1f94029b0a6900a6c1194029b0ae500a6c15dc029b061900a6c1c8c029b0aa900a6c299c029b033f00a6c0c74029b006100a6c34c4029b0d2b00a6c14d4029b053300a6c1a74029b034900a6c0d1c029b05ff00a6c2f4c029b033100a6c062c029b00bb00a6c16bc029b0d3700a6c3404029b09bb00a6c2874029b07fb00a6c1a94029b06ef00a6c1b94029b06db00a6c2f94029b06d500a6c04b4029b030b00a6c2514029b08cb00a6c0bd4029b0a7b00a6c041c029b07f100a6c053403a306d300e8c2b5c03a3004900e8c018c03a300c300e8c02e403a3048702e7405360fe2014d802b805360ae2014d82ba805360f6e014d835d80536020e014d843c805361a52014d83f28053600c2014d869580536095a014d82ee805361a26014d808d81c22025b0aa90096c0c74025b0a670096c34ac025b05770096c1864025b07230096c1a74025b03470096c15c4025b05750096c1edc025b04650096c0d24025b0bd30096c0cc4025b0d370096c2874025b06a50096c1bbc025b06e50096c1b6c025b0be50096c1b54025b0d010096c34a4025b00570096c1aec025b07e50096c29a4025b00610096c34c4025b05350096c14cc025b0a230096c210c025b00d30096c020c025b06d30096c12b4025b0d130096c1c64025b07090096c188c025b00a104e54020e15ae008380248020e0106012d8061802e201a70d290069c14d401a705330069c17e401a7002303694031618c600c58695803160ce200c5818e803160c0600c5817e8031600c200c586988031600ae00c58694803160aee00c582a3803160a8a00c5829a803160aea00c58299803160ae200c583f38031610e600c5841480316104600c5841580316044a00c5833580316064600c5851d8031605de00c58060803160f6e00c58533803160c3200c585548031608ca00c5835d803160e4600c58534803160fca00c58042803160d3a00c5868080316158600c581a480316068e00c582ff80316028200c585e980316144600c58198803161a6e00c5850e803160d4a00c58377803160de600c58372803160db600c585f2803160daa00c5804b803160bf200c5801181b4a012f0d31004bc34a4012f0301004bc15d4012f0571004bc0164012f09cb004bc00dc0e110085853380216158a008582308021600ae008582b8802160aea008583db802160d760085843c802161a52008583f28021614d2008582328021615ca00858554802160c3200858030802161a620085819b8021605f2008582bb802160206008582eb802160282008580a280216029a008580cc80216010a009783578025e0782009781e78025e07ba009783528025e1086009780138025e02ee0097859a8025e03060097848c8025e012e00c5853a8031619c600c5828b8031616ae07a28042c040c010b08790042c29a4010b00610042c34c4010b0d290042c14d4010b05330042c0214018b03530062c349c018b06d50062c25a4018b0ad703694021615ca008582bb802160e4600858030802161a620085819b802161a5600858694802161086008580138021602ee0085832f8021612320085804c80216012e0085828b80216010a07b48060c318c018306030060c018401830d310060c015c01830d2b0060c34a401830d1f0060c0be4018305770060c15d401830b1b0060c183401830adb0060c182c01830a190060c1a94018308430060c1bbc018306af0060c034c018305910060c3564018302cf0060c009c018301770060c3294018308d70060c0304018b0a310062c0cfc018b039f0062c0fb4018b06bd0062c214c018b00a70062c1c8c018b05cb0062c1c74018b00c50096c0214017900d386318034e0c1600d384218034e15b600d383068034e1a5600d383388034e063a00d380308034e1a6200d3802b8034e1a5200d3868f8034e05f200d382bb8034e012a00d380138034e02ee00d380608034e073e00d3835d8034e07da00d3835e8034e193e00d383918034e0b9600d386c08034e0d3600d3838c8034e02a200d3867a81dca01830c630060c2c6c018306a50060c1bbc018306e50060c1b6c0183060b0060c210c0183060d0060c018401830d310060c34a4018305350060c14cc01830a690060c1f94018300ad0060c0504018301450060c2b5c0183062b0060c1b4c01830be5036a4025618c6009582bb802561a56009585e98025606620095858d802560d4a00958377802560dca0095836d8025610860095856d8025600c2009586988025600ae009586948025605f20095834e802560156009581a38025614d2009583f280256015a009580a080256028a009580a48025603320095804a80306193e00c186888030608ca00c18391803060e3200c18541803060a3e0b8a804ac318c012b0057004ac02ac012b0879004ac29a4012b069d004ac0d1c012b0349004ac210c012b0adb004ac1834012b031d004ac0184012b0d31004ac0cdc012b0d29004ac0c04012b02f9004ac3604012b069b004ac034c012b04b5004ac33e4012b0181004ac193c012b0ae3004ac0114012b08bb004ac008c012b00950060c2bb401830b4903cf402b618c600ad843c802b614a600ad82eb802b60d4e0d808030c318c00c300570030c34ac00c30d290030c15dc00c305470030c151400c305350030c15d400c305330030c15c400c303290030c2a1c00c30cef0030c295c00c3069d0030c0d1c00c300ab0030c29a400c307e50030c2b2c00c308790030c04ac00c301250030c2b0400c302fd0030c180c00c30bad0030c191c00c30b1b0030c2b6c00c30d590030c245400c30ab50030c1a9400c30bd30030c2d1c00c309330030c2f6400c306ef0030c098400c306e50030c1b6c00c30be50030c1b5400c306d30030c061400c3012d0030c288c00c308430030c008c00c3018b0030c340400c300490030c020c00c301d10030c0184015b08730056c03040449) (ReplayFast.packedGroup 4 0xe9c318c03a7005700e9c15c403a7057500e9c1edc03a706bb00e9c040c03a7061900e9c15dc03a7046500e9c2b9403a7072700e9c21e403a70d2900e9c1f9403a70a6900e9c1c8c03a70aa900e9c299c03a7033b00e9c0cfc03a70d2b00e9c19c403a7031d00e9c018403a70d3100e9c0c0403a7053500e9c14cc03a7096900e9c1b4c03a701d300f1c26ec03c702d900f1c0b6c03c70bd300f1c0cb403c702cf00f1c0b4c03c705a300f1c1b0403c70a7d00f1c1c2403c70ce500f1c03a403c7005b00f1c03ec03c7014100f1c06cc03c705d700f1c043403c70a1d00f1c1a9403c706f300f1c212c03c705bb00f1c268c03c7078d00f1c12bc01f101d3830c8074e0aee01d382b88074e0aea01d383db8074e08ca01d385728074e0e4e01d385338074e158a01d382308074e1a5201d3802b8074e0d7601d383f28074e0e4601d385548074e00c201d386988074e1a5601d382998074e03aa01d383848074e14fa01d383608074e146a01d384588074e059e01d385e98074e18ca01d380c58074e17ae01d380428074e14f601d383f88074a010b02fd0042c34ac010b05470042c1514010b087f0042c2a7c010b02250042c0c8c010901d583f280756009601d5807480756023609d280e9c040c03a70d2900e9c1f9403a7006100e9c34c403a70d2b00e9c074403a706af00e9c0f7403a706a500e9c268c03a70c51037f407460fca01d1856b807460092))
def a2 : List (Nat × Nat) := [(48,0x24c0e205f), (65,0x2e80f406102f00f807803b017807c01c00b), (66,0xd8a0ff06f033c1940c605d02e016c09904982440e204f), (74,0x6c4073033412607102c013807602f), (75,0x362847812605e01d80dc04000e), (86,0x1b102c007103081780b0020), (96,0x1b102000f9077037819e0c805d02d815c09303f01c40b0008), (98,0x2000ee06f033c1900bf04c824c0fc071), (105,0x57e04980bc01e006), (150,0xd8a0e606682e815c09303d01c409c03c), (166,0x36284001fe0fb077037819e0cd05f024c0e204e), (232,0xba03e81e80c205e02800f807603000f804401c00b), (233,0x1b14afc10007f83ec1ee0ee06f033c19009904981c409e004), (234,0xfa07a03081780b604f01f007c01c00b)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x77f00f1c2ce4071d014d86318053600ae014d81f78053610ee014d82bb8053607da014d8391805361a3e014d835e805360dde014d819f80536066e014d8695805360a96014d82a2805360d5e014d816e8053619be014d86c1805360e3a014d81f9805360b6e014d80c08053602b6014d80ec8053610b2014d81e580536110e014d84608093a01530c630054c021401530b1b0054c1a94015306ef0054c1b94015306db0054c18340153033b0054c0cfc01530d2b0054c19c40153031d0054c15dc01530a690054c040c015300a900a6c1bcc029b01e300a6c1abc029b02dd00a6c337c029b0d8300a6c2f4c029b032d00a6c0b3c029b05a500a6c0754029b0be500a6c11c4029b050700a6c05340433060f010cc1a9c0d3501d5863180756020601d5843c807561a5201d583f28075614d201d5858d807560d4a01d583068075600c201d5869880756060201d58470807560a6a01d58299807560daa01d584b4807560da601d580ea808660bae021980a080866027a0219802d808661b1a02198242808660c16021981228086604260b5280eac318c03ab053500eac14cc03ab0a6900eac183403ab06d300eac34a403ab096900eac2b6c03ab0d3100eac34ac03ab057700eac15d403ab057100eac137c03ab06a700eac1a6c03ab010900eac043403ab040300eac1b0403ab01d5010cc270c0433046503824078e18c601e3858d8078e0d4a01e383798078e020601e3843c8078e1a5201e383f28078e14d201e383778078e0dca01e3836d8078e1a3e01e386958078e15b601e383548078e0c1a01e3819d8078e063a01e380308078e1a6201e382bb8078e0a6a01e382998078e0ae201e380f18086617ca0219836a8086612d2021983698086615ae0219807d80866028202198529808660bae0219835380866064602198599808660d36021980868086604320253816a8094e0d82025382008094e065a025383938094e0f66025383e08094e01d600f8810cc2c6c043306a5010cc1bbc043306e5010cc1b6c04330be5010cc1b54043302fd010cc34ac04330d29010cc0c0404330577010cc151c04330545010cc22c4043302cf010cc089404330bd3010cc334c043300bb06684078e18c601e3818a8078e020601e3843c8078e1a5201e383f28078e14d201e383068078e067601e3819f8078e063a01e380308078e1a6201e386958078e0aee01e382ba8078e0ae201e382388078e093201e3824d8078e0a0a01e382838078e15d601e383078078e08ca01e383538078e0d3601e380a68078e059e01e385e98078e017601e382d78078e074a01e3855e8078e017a01e380a48078e18f601e385a281c12029b087900a6c34a4029b07e500a6c0184029b03a300a6c0434029b015500a6c212c029b05d700a6c06d4035d00a98631802a6163600a98352802a60dde00a98372802a60db600a9836c802a60dae00a98695802a60ce200a9818e802a605fa00a98030802a61a6200a9802b802a61a5200a98180802a60aee00a982a3802a60a8a00a9851a802a605a600a9845f802a6147600a985e9802a6044a00a980c5802a6017600a98440802a610fe00a98357802a60c9e00a986b6802a615c600a98022802a619a200a9806182bb2010b0c630042c34ac010b06710042c0bf4010b00610042c015c010b0d290042c15dc010b05470042c1514010b05750042c15c4010b07b70042c299c010b06190042c2aa4010b04650042c1aec010b0ac50042c2b94010b07e50042c1184010b07270042c0534010b00850054c128c015304ad0054c17e4015305e30054c1a94015306ef0054c1b94015306db0054c2f94015306d50054c074c015300a900f1c1bcc03c70a3500f1c22fc03c70a3b00f1c1b0403c7022500f1c29f403c7088100f1c21fc03c70d21053d4074e0dde01d382bb8074e0c3201d383918074e0ae201d382ba8074e0f6e01d382328074e1a5601d384d18074e00ae01d3835d8074e020601d385728074e0e4e01d3843c8074e1a5201d383f28074e155201d3819b8074e0d5e01d3816e8074e19be01d386c18074e17a601d3838e8074e137601d381678074e02b601d383608074e030601d3853e8074e033201d385a281c2201530a670054c2b14015304610054c178c015306a50054c1bbc015305f90054c11dc015300570054c15c4015305750054c1edc015306bb0054c040c015308790054c34a4015307e50054c0bf4015300610054c151c015305450054c025c015300630054c02a403a7014100e9c259403a708d500e9c175c03a7034b00e9c1ab403a7032300e9c21fc03a708c101124021618c60085802b802160ae2008582ba802160f6e0085835d802161a560085833880216029a00858081802160c32008582bb8021608ca00858572802160e4e0085853380216158a00858230802161a52008583f2802160e460085855480216067e00858030802160a66008580e9802160daa008585f2802160db600858372802160dde008583528021616520085837f8021603c6008585e98021618ca0085838c8021617ae0085805d802161526008580a88021613760085810c8021603160084810cc15dc04330ae5010cc1c9c043302fd010cc018404330057010cc151c04330545010cc28d4043308bf010cc28ec043306c1010cc089404330223010cc043404330a2b010cc0bbc0ee90085864a80216191e00858533802161a5600858554802160dde0085835280216158a00858230802161652008582bb802160c3200858391802160ae2008582ba802160f6e008582328021600c20085802b802160d7600858694802160fca00858572802160e4e008580818021603c60085838c802161526008584d18021617ce0085836b8021614d20085819d802161a620085829a802160a660085816a802160dee0085845880216010a021986b68086618a20219853f808660e5a021980ea81c2203c70c8f00f1c21e403c7033b00f1c0b3c03c702d300f1c1b0403c706f700f1c043403c7015500f1c212c03c705d700f1c06d4035d) (ReplayFast.packedGroup 3 0x2d30129c168c04a7059b0129c1bcc04a707490129c212c04a7074d0129c086404a702250129c2ec404a707e90129c22d404a708c10129c0ea404a70b8f0129c0f2c04a708010129c326c04a706810129c214c04a700a70129c1d3c04a70b330129c1d9c04a707550129c1d840ebd02198030808661a6202198694808660606021984408086610fe0ca080f1c015c03c703ef00f1c055403c7053500f1c14cc03c7039f00f1c2f9403c706d500f1c2b8403c7057700f1c0fb403c7072300f1c347c03c706bd00f1c0cec03c702fd00f1c018403c70d2b00f1c34a403c7030100f1c151c03c7054500f1c15c403c702d500f1c1c6403c708bf00f1c33d403c7061b00f1c089403c7030500f1c220403c7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xd8100a6c15dc029b03ed00a6c1c8c029b0adb00a6c347c029b06bd00a6c268c029b039f00a6c2c6c029b06a500a6c1bbc029b06e500a6c1b6c029b033b00a6c0bf4029b006100a6c34c4029b08e100a6c152c029b054700a6c1514029b053300a6c0fbc029b0a3b00a6c21dc029b015500a6c1b44029b074500a6c053403c7031500f1c078c04a7) (ReplayFast.packedGroup 1 0x29b0c6300a6c34ac029b067100a6c0c74029b005700a6c02a4029b06bb00a6c327c029b069b00a6c0214029b))))
def a3 : List (Nat × Nat) := [(66,0x6c508003fc1f60f7077037819e0c805f0264126071), (84,0x2000ff07d83dc1dc0de067832017c09904981c40c204f), (166,0x2000ff07d83e01ee0ee06f033c1900be04c824c0e204f), (233,0xd8a64807f83ec1ee093038819009e03a), (234,0x36216981fe0fc07c03b819e0be053024c0f4071030813c098030), (268,0x32403fc19e0ba0508264126080038813c070022)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3770129c0ea404a700590129c018c11e101d580cc80756066e01d580ae8075601ba01d580c18075611360a7880e9c021403a7093300e9c1a7403a7054d00e9c180c03a7033700e9c34ac03a70d2900e9c15dc03a7057500e9c15c403a707e500e9c21e403a700c500e9c0c5403a70cdf00e9c208c03a7018b00e9c329403a702e700e9c2f4c03a7033b00e9c0cfc03a702cf00e9c169403a702d300e9c094c03a7014100e9c051c03a7019900e9c075403a707b700e9c186403a70aa900e9c119403a70ae500e9c1c9c03a706c100e9c29f403a70d4300e9c1a9403a706ef00e9c074c056b0d83032f40756104601d5818a8075619be01d58694807560fca01d58030807561a6201d5802b807560ae201d5858d80756143201d58352807560dde01d58372807561b0601d5836d80756056a01d585f2807560daa01d58537807560f7201d580ea80afe006e09de815ac125c056b049b015ac0e8c056b084b02ec4094e18c60253802b8094e146e025380818094e10f2025386948094e0fca025380308094e14a6025381248094e012a0253835381ac204930d290124c1f94049305770124c15d4049305710124c1edc049306190124c2aa4049304650124c2b94049307270124c26ec049306c10124c2d1404930a7d038440316192a00c58499803160d3a00c580818031610f200c58694803160fca00c5853480316063600c58030803161a6200c58180803160aee00c582ba803160ae200c58062809260f6e02498533809260c32024985548092608ca024983918092617ce0249836b809260492025386298094e0bae025381938094e0646025380548094e04a602b5815a80afe0d4a02bf837780afe0dca02bf836d80afe17ca02bf836a80afe0e7602bf853780afe023a02bf857180afe0e1202bf803180afe175e02bf865080afe14f602bf845380afe199a05ce815ac0184056b0933015ac1a74056b0103015ac34a4056b07e5015ac21e4056b05d7015ac314c056b0ac5015ac1184056b031b015ac1534056b0d2b015ac2ca4056b0d43015ac2874056b0bab015ac2ebc056b04eb015ac24a4056b04c9015ac12fc056b0d6d015ac0dac056b07f104d24094e0d5e025381c68094e0d4a025380908287204930c8f0124c031404930aa90124c34a4049307e50124c24cc0493069d0124c153404930d2b0124c15dc049301410124c092404a706af0129c0f7404a706f10129c1a9404a706e50129c1be404a70d430129c1b6c04a70a7d0129c2f9404a70c9d0129c1b5404a70a350129c29bc04a70a7501e74092614ce024985628092608c202498554809261a52024983f28092612660249834e809260636024982a68092605fa02498030809261a6202498695809260aee024982a3809260a8a024981248094e0daa025385f28094e0db6025383728094e0dde025383528094e0df2025385948094e1a860253850e8094e14fa025380608094e193a025386a38094e1162025381408094e199602248124c04f4049301410124c2aa4049309330124c1a74049301030124c34a4049307e50124c018404930d310124c0c04049305750124c15c404930a6f0124c078c049309cb0124c0164049304770124c1c2404930a8d0124c25940bd900c5863180316126600c5834e80316020600c5843c803161a5200c583f280316063600c582a68031600c200c5802b803160aea00c5858d803160c1a00c58352803160dde00c58357803160dca00c5836d80316029a00c5834d80316018a0249819380926146e024982ea80926053a024980a080926027a024980a180926110a024986658092619b6024981798092612ca024980f1809260daa024985f28092609320249824a8092606da024986b480926119e0249836f809260d5602498400809261026008e80f1c29a403c70d3100f1c34a403c7053500f1c14cc03c7096900f1c2b5c0da5014d8631805361636014d8352805360dde014d8372805360db6014d8306805361a52014d83f28053614d2014d8698805360aee014d829a805360a66014d864f805360d4e014d823280536145a014d8575805360282014d85f2805360daa014d84b48053615ae06d28062c0bf4018b00610062c34c4018b05450062c1524018b00950062c0304018b064f0062c332c018b0a0b0062c02a4018b07e90062c156c0cd500c180a480306028200c1869480306008a00c1857682a22015302fd0054c151c015305450054c152401530ccb0054c282c015307e901124025602060095843c802561a52009583f28025605fa00958030802560a8e009582a2802560a92009582eb80256125200958191802560c9e00958665802561416009583f480892010b0c630042c180c010b00610042c015c010b0d2b0042c34a4010b03010042c2384010b05770042c19c4010b031d0042c0314010b02e70042c0b94010b033f0042c0214012b00a9004ac1a74012b00ab004ac3564012b0347004ac1f94012b0879004ac2f4c012b0b33004ac062c012b00bb004ac16bc012b00ad004ac3404012b0ad1004ac0504012b00950060c1a9c0183060b0060c091c0183069b0060c0bd401830cf90060c2b8c0c9d00a98631802a60c0600a98062802a605ce00a98172802a6010a00a9858d802a60d4a00a9856d802a6067600a98695802a60ce200a9818e802a605fa00a9802b802a61a3e00a98470802a60aee00a982a3802a60a8a00a98054803060d7600c181f6803060d7a00c1864f803060e4600c184d1803061b0200c1834d80306029a00c1851a80306116200c18167803060de600c185e9803060e3200c180c580306017600c182d78030619ea00c180a88030607e600c183fb8030603c600c18112803060cd600c181918030605de00c183c3803060182024981828092600e6024880f1c1abc03c7053500f1c14cc03c706ef00f1c1b9403c706db00f1c015c03c7039f00f1c2f9403c706d500f1c2b8403c7006100f1c0cdc03c70d2900f1c0c0403c7088100f1c086403c7038f00f1c229c03c70ae300f1c06340301) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xc63046340dae18c6067a81a9c318c0cf1034b8631819da05af0c6302e340b4e18c606728142c318c05090283863180a0a050f0c63014340b3618c602cc8165c318c059502bf8631816da056b0c63049f40a7618c6029c814fc318c0ce1029b8631815e205330c63014d40a2618c602988140c318c053d0253863180a22040705350101c14cc040700570101c0e7c040706bb0101c180404070b1b0101c1a94040706ef0101c1b94040706db0101c2f94040706d50101c2b8404070c9f0101c3604040702fd0101c018404070d310101c34a4040703010101c151c040705450101c28d4040708b10101c0a04040703d30101c088c040702250101c00dc040702ef0101c0804040702030129c0c0c04a7) (ReplayFast.packedGroup 2 0xc470c63031a4185e18c606328306c318c0c6d05ef8631818c20b8f0c630344416ee18c6063882dbc318c0c1905a3863181a1a0af30c6303244139618c60bdc8257c318c11a1049f863181a0a08070c63046440f7618c6068081e1c318c0cfd03c18631819f2074b))))
def a4 : List (Nat × Nat) := [(66,0x100077037819e0c804c824c0fc071), (74,0x6c40b00370132093038818409e04d), (84,0x6e036013a09904981c40c204f), (96,0x2c209302680f807601d), (98,0x7f833c1920ba04c824c0e2061), (166,0x3621a6c12606102f014009e03b), (233,0x100077037819e09904981f80e2061), (234,0x16104001c40dc06b02f015c0a004f02680f803e00e), (241,0x2bf047812606102f013c076004), (257,0xff07c832413209303881800ae04f), (292,0x36285801f80f804981840a004f), (297,0x1f00e006c8358190058), (320,0x1f80e006e836819805c), (321,0x1f00d906b0320130058), (322,0x1f00e006c8358130058), (323,0x1c00d906b0320130058), (324,0x1f80e006e833013805c), (332,0x1f80e006e836813805c), (333,0x7903681ac092), (334,0x1c00dd06d033013805c), (335,0x3901980c8), (346,0xfc06e836819809c), (351,0xfc07c03d41e40e4), (357,0x1f80f50790390168074), (358,0x1f00f50790390168074), (361,0xb404e0254124014), (363,0xf2070837c13e092), (421,0xb404c0254124014), (425,0x9c04c0254124014), (437,0x8003901c20de06e033c140060), (466,0x7083781b80d60680320140098), (480,0x4001c80e106f037019e0a0), (481,0x4001c80e106b833c140099), (494,0x72034419e091), (513,0x1fe0e4070837019e0a0), (591,0x7203841a20cf), (599,0x10107f83741b40cc), (626,0x3fc1f60f70790390196092), (700,0x6b103501980c80540260120044004), (721,0x7883901a20cf), (731,0xd88005), (733,0x2000fb07b83c81e20e106f033c140092), (739,0x4001e20ee074039019e0b0), (759,0xff079037c19e092), (774,0xf2070837c19e092), (779,0xf206f833c13e092), (785,0xf206f02f816e0a004f824811c08b)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6e500e9c1b6c03a70be500e9c1b5403a70ae100e9c360403a7057700e9c0fb403a7072300e9c34ac03a70d1f00e9c1af403a703e700e9c268c03a7087b00e9c0d0c03a7006100e9c34c403a7033700e9c34a403a7015100e9c12d403a7015900e9c1ed403a70da100e9c0ea403a70d6900e9c0ddc03a707f300e9c1fc403a708e700e9c00a403a701e506b74053e0a6a014f82998053e00ae014f81cf8053e0d76014f83008053e1636014f83528053e0dde014f83728053e0db6014f85f28053e0daa014f85708053e193e014f86c08053e1a3e014f835e8053e15ca014f82bb8053e07da014f83918053e1a56014f81f38053e1346014f843d8053e0686014f80308053e1a62014f819b8053e0606014f84408053e10fe014f86bf8053e071e014f81bb8053e0fe2014f84738053e1232014f86a88053e03ca0d6e8042c0bf4010b05470042c1514010b02250042c156c0cd50015802b80056066e00158695800561a3e001582bb800560a96001582a3800560ae20015830180056010a0015818d8005612660015834e8005603a6001581cf800560d76001581f68005607ce0015835e80056193e001583918005613460015834d8005613ae001581018005607de0015843b80056002a014f81888053e1056014f845f8053e0c36014f81288053e0c5a014f81828053e0676014f85e98053e0e32014f82fb8053e0ba2014f80a78086607e6021983c2816f2002b0057000ac074c002b0603000ac0214002b0933000ac1a74002b0571000ac0e7c002b0d2b000ac0c6c002b06bb000ac327c002b069b000ac275c002b0203000ac0fbc002b0877000ac14d4002b0533000ac1804002b0b1b000ac1a94002b06ef000ac1b94002b06db000ac2f94002b06d5000ac2b84002b0d81000ac347c002b06bd000ac2b94002b0577000ac0fb4002b0723000ac0f9c002b09a3000ac0184002b0337000ac0f4c002b084b000ac068c002b0015010cc1f9c043308b5010cc0b94043303a9010cc0b5404330801010cc055c04330c9b010cc164404330919010cc139c0433071d010cc065c043300dd05474005605fa0015802b800561a520015800a808660606021983f98086613aa02198100819aa002b0571000ac015c002b039f000ac34ac002b031b000ac1aec002b0c9f000ac1a6c002b09d7000ac24cc002b069d000ac080c002b03ef000ac0f4c002b01a3000ac34a4002b0037000ac212c002b0877000ac14d4002b0533000ac1804002b0b1b000ac1a94002b06ef000ac1b94002b06db000ac2f94002b06d5000ac2b84002b0d81000ac15dc002b03ed000ac1c8c002b0d1f000ac1af4002b03e7000ac268c002b0061000ac34c4002b0301000ac2384002b0059000ac018c002b00b5000ac0634002b01b3000ac02c4002b0305000ac005404330323010cc156c04330559010cc29dc04330157064c4005600ae00158499800560d3a001582b880056073e001586958005606360015835d80056193e0015834d8005613ae001581018005607de0015843b800560a6a00158299800560c020015858d800560d4a00158377800560dca0015836d8005617ca0015836a8005615c2001586c08005605fa001582a3800560a8a0015811180056044a001581008005611020015810c8005606ee001581c7800561b060015800a8173a162b0c63058a42c6618c60b18858bc318c165d0b13863182d02161b0c6305c242be618c60b12857bc318c16ed0adf863182dba15b70c6305b842b6618c60b628568c318c162d0ac1863182db2157f0c6305c942af618c60b88855bc318c16750aad863182e52153f0c63059942a5e18c60bc48549c324416e50a8d863182d9a15130c6305b442a0e191e0b60853fc324414ff0c6305bd429d618c60b4a852fc318c17050a4f863182dfa14970c630592428ae18c60b6a8514c318c17790a09863182d7214030c6305e4427f618c60b7884fdc318c168d09f7863182e1a13db0c6305ad4279618c60bb884efc318c13f509d386318311213830c6304f2426f618c60a4a84d3c318c15b5098d863182632134b0c6306214262e18c6098a84d0c3254188109958631830fa13230c63061e425fe18c60c3a84bec318c1871097b86318270212e30c6304fe4259e18c60c3484b0c318c1861094f8631830ba128b0c6306164250618c60c2a849fc32541851093d86318309a12730c63055f424de18c60c24849ac323c1845092f863183082125b0c6304c8424ae18c60c1e8494c318c134d0927863182be212430c95060d4247e18c609f6848dc318c182d091586318305212270c9106094241e19220c108482c3244181d090386488303211ff0c630504423f618c60a00847bc318c155908f586318302a11a70c6306044234618c60c068467c324c132908c9864a825fa118f0c63049a422ee18c6091e8443c318c127108858631825c210270c63049b41fbe18c6092e83e6c324c0f9b0c63048d41f2618c6096683e3c324412f507c386318300a0f7f0c63048a41eee18c6093c83d8c318c128107a78631825f20f4b0c63048941e3618c6092a83c3c318c17fd07838631825120eeb0c6305fd41dce18c6092c83b3c318c12410761864782fe20ebf0c6303df41d5618c60bf683a7c318c0f75074d86318240a0e7f0c63048341cf618c60960839cc318c17e90713863182fca0e0f0c6303e141bee18c607c8837bc318c0f6106f5864a82fc20de30c9503d341bb618c609048375c318c134106e78649823fa0dc70c8f05f641b86192207a4836ec318c0f9906b7863181ada0d730c97039e41a9e192e07388348c32440dd9068d864881b9a0d170c9505f341a26192a07128343c318c11ed0683864981b8a0d030c93036e419fe192606e0833ec318c0d4d067b863181a420cf30c8f037a419de192206ea8339c323c0ded0671864781bc20cdf0c630586419b6192a0be28334c318c0e0d0653863181ae20c930c63058e418e6192e073e831bc318c11e906358631819ba0c670c630336418c6191e068c8313c318c0cd1) (ReplayFast.packedGroup 3 0x6a500e9c1bbc03a706e500e9c1b6c03a70be500e9c1b5403a70ae100e9c327c03a70d8100e9c347c03a706bd00e9c2b9403a7057700e9c0fb403a7072300e9c34ac03a703e700e9c268c03a7087b00e9c0d0c03a702fd00e9c018403a70d3100e9c0cdc03a7054700e9c151403a7022500e9c19ac03a7008500e9c0c8c03a702ef00e9c1bf403a701d302adc24640ab7019302adc07d40ab7077702adc077c0ab701dd02adc33d40ab70d5302adc06fc0f690219802b808660fe2021984008086606ee021986b480ea203a7005700e9c1aec03a70c9f00e9c053c03a7008500e9c1bf403a702fd00e9c19ac03a702ef00e9c14d403a7053300e9c0e7c03a7060100e9c2c6c03a706a500e9c1bbc03a7))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x14f81f38053e0d7a014f86868053e0c02014f864f8053e0e46014f84d18053e15ca014f86c08053e029e01d3810c8074e03a6055b845f8156e1162055b845a8156e07a6055b81f78156e0752055b80cf8156e02ae055b80ee8156e03ea091880e9c053c03a7021900e9c14d403a7053300e9c015c03a7039f00e9c1aec03a7060100e9c2c6c03a7) (ReplayFast.packedGroup 1 0x53e10f6014f81a18053e00c2014f86988053e00ae014f819b8053e1a56014f868f8053e0aee014f835d8053e07da))))
def a5 : List (Nat × Nat) := [(10,0x8003b81bc0cf04c824c0fc071), (66,0xc905c0280132093), (167,0x19e09904981fc0e2060), (268,0x14009904981c40c0031), (787,0x2000f207203841ba0cf0640280132092), (792,0x5d027807401e), (793,0x1c20d106782800e001e), (794,0x3e41e40e407083741b2092), (795,0x3c81c20dd06c833c17c0a004f824811c01e), (796,0x57f04e0260038018), (804,0x79035819e0bb050027c11c01e), (809,0x35883580ac054), (820,0x35883680b4054), (822,0x2d3827804401e), (823,0xddc6b1), (824,0x188417403a), (825,0x188416c036), (827,0x5a02b806802e), (828,0x5d02d8074036), (829,0x4001e40e1068031c17c0a004f8248114060), (830,0x1b10d36054), (831,0x5602a0058028), (832,0x174415802c), (833,0x1744150028), (835,0xd3810007883b81c80d006601c0098028), (836,0x16a413c01e), (837,0xb52022), (838,0x17e4168034), (840,0x17e415c02e), (851,0x1604130018), (859,0x36203380a804e), (860,0x160413801c), (878,0xd360fe07901f80c8013), (880,0xb4e0e0057018005c022), (881,0xbf20ee06782f816009e01d00d805c01e), (883,0x5a707702f815e0aa04700b8050022), (885,0xf2078833c15e0a004f824805c01e), (886,0x38102840c005a02b015004401e), (888,0xb4e0e004f018004401e), (890,0x55504f008803c012), (891,0xe503501980c80540260120044004), (893,0x8003c41d60e40678334160070), (899,0x8003c41dc0ec072033c160070), (905,0x10007e83c81e20e4068033c160070), (924,0x1e40e406381c80cc06402a012008e022009002800c004), (926,0x2000fe07901fc0e406402780b403a011), (927,0x2000fe07901fc0e404f01800b403a011), (934,0x37684001f80f2068033c16008103f81c80e0064), (935,0x5a027012a092), (938,0x8003f41e40f1072033c160070), (943,0x6ed07903901a20cf03901c00c8060), (944,0x10007f83901ae0cf05f01f8074036), (947,0x4001c80e106b833c1920a0), (953,0xba00f206d833c17c0a0047022c04401e), (954,0x72033c1920ad0500248122010), (961,0x2000ff07903ac1bc0d606782bc11c02e), (963,0x4041e40cf04f826812401e), (966,0xf206782f814009f04d024811c01e), (978,0x6b816809c04d), (979,0x4041c80e106d035c19809c), (984,0x8083841bc0da06c034019809c), (989,0x10007e03c41d40e7072033c198070), (991,0x1b1009c04d), (993,0x8003c81e20e406783241600a9), (995,0xba20ee05d823805c02c), (996,0x4001e20ec072033c126070), (998,0xe825d107903ac1c80cf06481c806202f), (1015,0x2000f1075833c1600ad), (1033,0x4001fe0fd07583841b80cf), (1090,0x2000e4070835c19209f), (1091,0x8003fc1d60e106d835819e076), (1117,0xf207883ac1c80cf06482c015a0a9), (1123,0x8003e41e20ee072033c1920b0), (1124,0x8083941ae0ce0110078024004), (1127,0x72835c19c0ac0160088024004), (1128,0xf2072033c17c0b004f8248122010), (1129,0x72033c1600a00490244118010), (1146,0x7703901bc0cf0650318124091), (1147,0xd88673), (1150,0x79033c17c09f04b024812208e), (1151,0x2000ff07903b81d40d606782bc14c087), (1153,0x5d1079039019e0be0580248062011), (1154,0xba20f2072033c17c0b004902380e2031), (1155,0x2fc83c81c80cf05f02b412402e), (1161,0xbf20f2072033c17c0b0056824811c02e), (1162,0x2000f2078839019e0c90500248122010), (1165,0x8003fc1c80d7067831817c091), (1167,0x10007203841bc0db068031c140060), (1168,0x5a706d833c17c0a0047022c04401e), (1171,0x3901c20de067833416209d), (1172,0x4001c80e106b833c192091), (1173,0x72033c1920ad04e8248122010), (1174,0x2c0036819c0c90480048020004), (1175,0x39019e0c90578274124091), (1178,0x2fc84041dc0cf04f01fc07e01e), (1179,0x5f807f03c81dc0cf05f02bc14009f049013c044004), (1180,0x1b102c00710308178098019), (1182,0xbf00e406783241400920160088020004), (1183,0x1c20a10110078020004), (1184,0x4001e40f107203781b60cf06602c011c06c), (1186,0x2bf039019e0bf0490230024010), (1191,0x7903c41c80de067832818c08e), (1200,0x4001e40f1074039019e0b0), (1203,0x39019e0c90580274124091), (1208,0xb4c0e406782c01400910470184042010), (1213,0x4001e40e4070836c19e09d), (1214,0xf206d833c17c0a004f827412401e), (1215,0xba00f206d833c17c0a004e824804401e), (1221,0xba00f206782f814009a049023804401e), (1222,0x35881680ac054), (1224,0x4001fe0f2072036c1a00cf06482f812408e), (1226,0x3c41c80cf0648274124091), (1232,0x14209d0110078020004), (1234,0x2e803fc1e40d6067827404401e), (1235,0xd88065), (1246,0x6c434d013808e007), (1248,0xce60f2073032013806603201580a8048), (1257,0xd34554072033c1980b004902441120610278088040004), (1263,0x2000f207203841ae0cf050024812208d), (1266,0x6d035812406a03301900b4056), (1270,0x4001e40e106e033c124091), (1275,0x5a707283680b4022), (1277,0x6b0072033009c04c), (1278,0x72033c1600a004e824812208e), (1280,0x39019e0cc048823010e010), (1284,0x1d041e40ec06782fc0e4070), (1300,0xd881c706782480ce004), (1301,0xd625540e3833c0a8004), (1317,0x376035819c054), (1319,0x1fe0f2072033c17c0bb04e824812208e), (1327,0xff079037c1ae092), (1338,0xec072037019e0cd065027412204c), (1343,0xf206782f815c09d049023805c01e), (1345,0x5f827c074036), (1348,0x76b35885f82020fd03f81b80a803b), (1350,0xd6217e04001fc0f407903701840a803e), (1353,0x57027805c01e), (1355,0xd620eb06b01980b4056), (1359,0x3620164098047), (1366,0x6b106b01e40b2019), (1371,0xdd869b), (1374,0x1ac40b4013), (1375,0x6b108c035813005801c007c032008), (1376,0x6b107201fc0ee07203501900b4054), (1384,0xddc673064016809e047), (1388,0x4001e40f1072033c1600ad), (1389,0xf1072033c14009d049024411c010), (1391,0xe406782bc14009d049024411c010), (1403,0xf206f033c17c09f04e824811c01e), (1404,0xe406802c015a0a9050024411c010), (1414,0x1c581c8005), (1417,0x38b1a70ce60e4), (1418,0x7b83a41c00d9), (1419,0x50827c12a092), (1420,0x4001f20f1077039019e0a9)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15782898055e0e46015780e08055e09de015782798055e0352015780b58055e033a015781a38055e0f72015780ab8086e0d3a021b82fc8086e14de021b80128086e1002021b80138086e0daa021b80c18086e1a4e021b82908086e0f3e021b81d18086e0736021b84598086e112205f080b5c34ac02d70d6900b5c22d402d7008500b5c0a7c02d7031d00b5407060aee01c1803080706068601c1847c807060e4601c1843d807061a6201c180ef8070614b601c1819b807061a5601c182ba807060ae201c18384807060e0a01c1858d8070608ca01c18352807061ade01c183da80706030601c180e08132202d70d3100b5c34ac02d70d2900b5c13cc02d701a900b5c344c02d707b900b5c009c02d7002100b5c0dbc02d70a1b01b84055e1a52015783f28055e1a56015782ba8055e0ae2015781d38055e0dbe015781cb8055e158a015783728055e0dde015783528055e0df20157858d8055e19ee0157854081c2202330d29008cc053c023307e5008cc21ec023302fd008cc018402330057008cc34ac023302f9008cc15dc02330547008cc151402330575008cc15c402330a53008cc175c02330323008cc12e402330225008cc1fa4023308b1008cc22d402330a49008cc119402330aeb008cc270c023306c1008cc312402330157008cc191c02330c1d008cc0ebc0f3100af8694802be029e00af83f2802be10f600af817e802be00c200af8695802be0aee00af82a3802be0a8a00af82a4802be015e011980f9804660bae011985d38046606460119825c80466064e0119808c805ae023a016b8112805ae0d36016b83f4805ae1162016b845a805ae1416016b864e805ae02ae03868057c133c015f0ac50057c1184015f05770057c136c015f07230057c347c015f0d2b0057c1aa4015f0d290057c1f94015f087b0057c0d0c015f00610057c34c4015f03010057c0be4015f054b0057c1524015f0a6b0057c077c015f09af0057c0cec015f05130057c0cfc015f01bf0057c13ec015f01b90057c13d4015f07b50057c1f04015f0d4d0057c1754015f04650057c26ec015f06a50057c0504015f01450057c1804015f06ef0057c1abc015f04c90057c0174015f06e50057c365c015f08830057c1b6c015f0a190057c095c015f00af00b5c20dc02d70bcd03744059e10f60167852d8059e1a52016780a78059e0fca016785348059e06860167817e8059e00c2016786988059e066e016781808059e05f2016782bb8059e0a8e016780c08059e030e016784218059e101e016784008059e06660167810d8059e0282016780f98059e028e016785358059e11f2016780ef8059e0e46016782908059e07620167852b8059e06a2016782308059e135e0167827d8059e03720167802e8059e0992016783528059e1a86016786a68059e063a016780d38059e02ce016b80b5800e2099306ef0264c360c0d5d03b181a180ec600c203b1869880ec61a5203b1817c80ec609de03b1827980ec6034a03b181a380ec60f7203b1834e80ec60bf203b1801280ec60f3e03b185578356a06a30d2b01a8c15d406a3057101a8c1c2406a3070501a8c2c6c06a3060b01a8c119406a306a501a8c1ed406a306ef01a8c069c06a306e501a8c286406a30a1b036f4086e1a52021b83f28086e05fa021b80308086e05f2021b82a38086e0a8a021b82a48086e14a6021b82eb8086e174e021b81918086e064e021b82648086e044a021b83f48086e1162021b845a8086e1416021b81a88086e0762021b81d78086e070e021b86248086e021a021b808e81e6203870d2900e1c053c038707e500e1c29a40387087b00e1c0d0c038702fd00e1c018403870d3100e1c34ac0387030100e1c15dc0387054700e1c15140387053300e1c0c7c03870b2300e1c040c0387010500e1c1a6c0387069d00e1c327c0387093300e1c17fc0387046500e1c2f4c03870ae500e1c2bac03870bd700e1c09bc038702f500e1c17dc038704cf00e1c135403870aab00e1c070c0437067d010dc077c04370ac3010dc07a404370323010dc016c04370225010dc2ec40437004b010dc011c043707e9010dc22d404370b8f010dc086c0c5b0ac70316c336c069d05f782bb817de020a05f78591817de0d3605f78688817de0e4605f78081817de0d3a05f781a3817de1a5205f783f2817de00c205f78698817de1a5605f78180817de0aea05f782b8817de0b7a05f780a0817de03e605f7802c817de14d605f78278817de0a3605f7852b817de0e1205f784d3833da0b7b010302dec1a740b7b034702dec04140b7b0b2302dec1a6c0b7b0d2902dec1f940b7b006102dec34c40b7b057502dec15c40b7b0a5302dec19f40b7b0ac302dec139c0e1101c3819f8070e1a5201c383f28070e10f601c381a18070e05fa01c380308070e00ae01c382bb8070e0a9601c382a38070e0a8a01c382a48070e038605bd80dc816f609ea05bd8555816f61a0205bd84dd816f6026e05bd8441816f6064605bd812b816f60fce022482adc34a40ab7014f02adc1f940ab70a6902adc21ec0ab7034302adc01840ab70d3102adc34ac0ab702f902adc15dc0ab7053302adc07d40ab7019902adc29ac0ab708f902adc077c0ab70a5302adc02a40ab7069d02adc0d1c0ab7093302adc17fc0ab704ef02adc146c0ab7029f02adc2f4c0ab7031d02adc2f5c0ab701d302adc0c7c0ab70b2302adc09bc0ab704b102adc0bd40ab7099f03c94074e1a5201d383f28074e00c201d382ba8074e0ae201d382eb8074e174e01d3854f8074e09ea07088054c01840153087b0054c0d0c01530d310054c07d4015301df0054c0cfc0153014f0054c34a4015307e50054c066401530a530054c23e40153018d0054c29a4015300570054c34ac015302f90054c15dc015305750054c15c4015301030054c321c01530c530054c2964015305d70054c0c9c015307090054c191c01530bad0054c3074015307950054c1e5c015303230054c02a403a70a9f00e9c009403a70ad700e9c193c03a70da100e9c048c038d) (ReplayFast.packedGroup 3 0x1c381a38070e10f601c386948070e0aea01c382b88070e02d601c384d38070e0e1201c385d58070e033201a98286806a60a1601a9819b806a614a201a980bf806a606f201a98400806a61ad203aa80b5c1a7402d7034700b5c34a402d707e500b5c21ec02d7006100b5c34c402d70d2b00b5c15dc02d7057500b5c15c402d70d1300b5c1c2402d7070500b5c2a7c02d7046500b5c02b402d707b500b5c07cc02d7065d03914055e1a52015780a78055e0fca015785348055e10f6015781a18055e00c2015786988055e066e0157817c8055e0aee015782a58055e0a8e015782ad8055e03860157852d8055e02ce015780578055e0232015780a08055e03e6015785358055e11f2015780ef8055e0676))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x347001cc34a4007307e5001cc29a40073087b001cc0d0c007302fd001cc018400730d31001cc34ac00730301001cc0be400730547001cc1404007304a1001cc06a4007304b1001cc2b1c0073018d001cc07d400730199001cc036400730117001cc012c007305d7001cc074c0073005d001cc0c8c007301e1001cc00e4022b019f008a4070e0d3a) (ReplayFast.packedGroup 0 0x1cc1354007304cf001cc1a740073))))
def a6 : List (Nat × Nat) := [(28,0xa004c824c0fe07103301940c205b0280138098004), (84,0xb8833c13209303f81c40dc04f), (87,0x33c14009904981fc0e206e03481900b6050), (140,0x58019e0a004c824c0fe07103481900b4050), (171,0xee06f033c14009904981fc0e206e), (179,0x2e00cf050026412607f03881b80d0050), (181,0x12607f03881a80cc064030816809c04c), (212,0x170050026412608003881940c2050), (224,0x5f82e009303f81c40dc06903301680ac050), (225,0x50026412607f03881a80cc06102d014009c04c), (612,0x32401c4074031), (734,0x58012608003881840b4051)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x230054c055c015304fd0054c053c0153087b0054c0cd4015300610054c040c015300a90057c059c015f00af0069c144c01a701190069c07cc14d5002382bb8008e1a56002385ec8008e0c06002380a78008e10f60023819a8008e004600d380818034e015200d3852d8034e01a600d9866c80366015e01668069c15c401a700610069c34a401a705770069c34ac01a70bd90069c180c01a7014f0069c1f9401a70bdb0069c008c01a70d5b0069c034c01b309d7006cc0cd401b3087b006cc040c01b300a9006cc296c01b30337006cc15d401b30709006cc1c1401b3060b006cc119401b30843006cc009c01b30987006cc060401b30d87006cc070401b30525006cc07cc01b307b5006cc046401b30723006cc21fc01b30d7701be4034e00c200d386948034e0fca00d386ad8034e020600d383018034e1a6200d385838034e150200d380138182a004705770011c34ac00470bd90011c180c0047014f0011c21ec004709890011c2cc400470bdb0011c0cd4004700610011c23840047069d0011c24cc004705ff0011c0a7c00470bd30011c0c7400470a230011c0cc4004705ad0011c16ac004708430011c0364004701170011c008c01a702f70069c2a6c01a702210069c0bcc01a700d3008ac05ac022b01c3008ac184c022b019902de4034e1a5200d383f28034e14d200d383018034e160600d384d78034e01a6011580f38045615fa0d468011c180c00470023008a4045e0a96011782a48045e1b2a0d00808ac05ac022b01c3008ac041c06f100d98421803661a5200d983f2803660c0600d9843d8036600c200d98698803661a5600d982a5803660a9200d984398036610fe00d982da803661a0200d980118036602d600d9827f80366094200d981bc803660c2600d9868780366020e0a588011c34a4004707e50011c29a4004706030011c21ec004700610011c34ac004702f90011c1354004704db0011c2c0c004705df0011c343c0047001f0011c008c01b304a1006cc0db40f3d00158030800561a52001582ba800560ae20015800a8036610f600d980a780366007200d984408036610fe00d9808a8036602ae00d9806c8045e0a02011784d38045e06f2011781c88045e022e01d380838074e14a201d3834e8074e033201d381a38074e175601d385d38074e023a070880abc21fc02af088100abc1fac02af0d2900abc053c02af07e500abc21ec02af034300abc0bf402af006100abc34c402af054700abc151402af057500abc15c402af050500abc181c02af011700abc1a7402af034700abc24cc02af051b00abc33d402af05d100abc077402af06fd00abc2b3402af01e500abc079c02af01f300abc1a9402af0a5300abc1bbc02af067d00abc1b9402af070900abc2b0c02af06db00abc0c8c02af0be500abc088c02af06d500abc1cec02af02ef00abc29ec02af004700abc17a402af0a2700abc1fc414c1011783458045e0dae011781a18045e00c2011786988045e1a52011782ba8045e0ae2011780818045e19b2011786b68045e160e011783848045e1636011783278045e0d4a011783778045e0dca0117836d8045e17ca0117836a8045e199e0a7a808ac0d0c022b0061008ac34c4022b0d2b008ac34a4022b0577008ac15d4022b0571008ac0cc4022b0507008ac2f4c022b068b008ac17fc022b06d7008ac1a74022b0d6d008ac040c022b0cd9008ac2c1c022b0709008ac2c6c022b064f008ac1a94022b06ef008ac1b94022b06db008ac2f94022b06d5008ac333c14f500d9843e803661a5200d983f280366068600d9802b803661a5600d982bb803660aea00d982b88036601b2011580818045619b20115808a8045e0a120117826b8045e1a22011781be8045e00420117863b8045e183a069a808ac040c022b0a69008ac0d0c022b0061008ac34c4022b0d2b008ac34a4022b02f9008ac15dc022b0575008ac15c4022b0723008ac1ed4022b0465008ac1804022b0705008ac16dc022b0b07008ac0094022b0021008ac0db40f3d00d9868f803661a5600d98354803660f8200d98694803660fca00d98030803661a6200d98180803660aee00d982ba803660d3a00d981a380366126600d982ff80366053e00d985e980366063a00d98130803661a2600d980b58036614ae00d9826d8036608c200d98391803660e4e00d982ef803661a9a00d9867b803660f6a00d98352803660d3600d9823280366164600d9825b80366096600d9830080366015a00d9832780366028200d9809e80366029200d9808e80366008e00d9802d8036605ea00d98137803660ac600d982b2803660ace00d9864480366002600d9824581df20073014f001cc34ac00730577001cc055c00730607001cc05d40073016f001cc18440073069d001cc24cc007305ff001cc0a7c00730bd3001cc098400730039006cc0c7c01b30107006cc2c8c01b3026f006cc1bf401b30213006cc327c01b30d11006cc0de401b30465006cc1c8c0f6900398695800e602ae003980ba800e60d3a00398499800e6053e003982bb800e60bfe003985e9800e604c20039818e800e6068e003980b7800e60c0e00398694800e6029e003983f2800e600c200398698800e600ae00398180800e6038600398267800e609aa0039826d800e6158a003982ef800e60e4600398230800e61a9a00398352800e60dde00398372800e60db60039801c803660f6a00d9867b8036608ca00d9834d803660c0200d9825b80366096600d9867c80366015a00d9832780366028200d9809e80366029200d980238036600b600d9817a8036604de00d982b2803660ace00d9813880366002600d9823880366003a00d985f2803660daa0a7a8009c15dc002707230009c34ac002707b50009c1194002706010009c193c002706ef0009c1b94002706db0009c1b64002706d70009c34a4002707e50009c29a4002700610009c34c4002708e10009c0be4002705350009c14cc002706d30009c1e7c00270d350009c1cb400270aed0009c004c01b30b0b006cc287c0d5d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x5450054c14cc01530a530054c19f401530ac30054c0c8c015302250054c2ec4015307e70054c22fc015308b10054c22d4015302d50054c2e3c01530c4f0054c285c015302f70054c08840153033f0054c0b74015302d90054c083c0153012d0054c32c41a01002380308008e1a62002386958008e1a52002382bb8008e066a002385ed8008e17b2002383018008e10f6002380a78008e14d2002383f28008e004600a98196802a60a0a00a980ab802a6015200af834e802be068e00af8499802be0a3600af867a802be0ba200af828f802be053e00af8535802be144600af80f5802be03e600af8421802be12b200af847d802be14a600af82fc82b1a015305770054c34ac01530bd90054c180c0153) (ReplayFast.packedGroup 2 0x54c34ac0153069d0054c24cc0153029f0054c0c74015303470054c33d40153069b0054c146c015305770054c17fc01530bd30054c008c015300150054c0d24015302670054c015c015300ab0054c21e401530d290054c1f94015305fd0054c15d4015303010054c15c4015300610054c0a8c015302fd0054c34c4015308e10054c151c0153))))
def a7 : List (Nat × Nat) := [(9,0x32404e82200ec075827012609004601c80e206a03301900c205000d0028010004), (10,0x4001dc0de0678264126071), (17,0xef0678264126071), (28,0x77037819e0a004c824c0fe071), (84,0x160080033c14009904981c40ce04e)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x52f000fc0d5c003f0619000fc3444003f037d000fc2c6c003f069b000fc0084003f07f1000fc1a94003f0741000fc3144003f0659000fc1bbc003f06c3000fc05dc003f0b3f000fc1b94003f06c5000fc1ba4003f06db000fc1b1c003f0829000fc091c003f0245000fc2f94003f0751000fc1b54003f0757000fc1b4c003f075b000fc1d8c003f0769000fc1b24003f001f0054c2f4c015308c50054c16940153059f0054c0ebc015307430054c0564015306cf03a44007e060e001f83778007e0dd2001f86988007e1a52001f82a58007e0a92001f85648007e1296001f855c8007e15ae001f8061802f2002705750009c34a4002703010009c15c4002700610009c015c002700230009c0054002702a30009c0d0c002705fd0009c34ac002702f90009c15dc0027069d0009c02ac002703490009c0d1c002709330009c17fc00270a690009c1f94002708790009c099c0027029f0009c2f4c0027031d0009c0cc4002700a90009c1464002700d90009c0454002701070009c1fc400270013000fc1c8c003f0509000fc0d5c003f0d11000fc1a6c003f0659000fc007c015f001d0057c1e2c02f90013818e8004e1a560013802b8004e01560013808a8004e10f2001382bb8004e17a6001381988004e015e001385288004e1a260013852b8004e08c2001383f88004e020e001386948004e0fca0013834e8004e068e001380308004e066e001382ba8004e0ae20013838c8004e19ee001386a68004e08ca0013834d8004e0d4a001383008004e15ba001383828004e09460013825a8004e19f20013832c8004e096e001382598004e0cae001380568004e0c9e001380238004e02fe0013800e8004e05e60013809e8004e0292001381998004a01b30d2b006cc1a7401b30933006cc0a7c01b3031d006cc15dc01b305ff006cc2f4c01b30057006cc02ac01b30879006cc34a401b307e5006cc0d1c01b30343006cc0bf401b30061006cc34c401b308e1006cc151c01b30545006cc0bdc01b3087f006cc35a401b30221006cc289401b30a9b006cc0bcc01b3020f006cc0364025b07230096c04b4029f09a700a7c0e44029f03bb00a7c22f4029f065500a7c032c029f014300a7c206c029f0ac300a7c0c4c029f03230112404b60aee012d8695804b617a6012d8198804b61a52012d802b804b60156012d83f2804b60d3a012d81a3804b600c2012d82ba804b60ae2012d8689804b614ae012d8230804b60e32012d867b804b61a9a012d8232804b60d36012d8352804b60c02012d8382804b60966012d8377804b6015a012d8327804b6023a012d8023804b60dca012d809f804b600a6012d845e81aaa01b30879006cc34a401b307e5006cc018401b30d31006cc186401b30395006cc0ebc01b303bf006cc2a7c01b300ad006cc22f401b3014b006cc206c01b30807006cc202c18dd00a982bb802a61a5600a9834e802a60bfe00a985e9802a6066200a98499802a6053e00a9818e802a6004600a9800a802a6069200a98133802a600ae00a98055802a610f200a98694802a60fca00a981a3802a60bfa00a982ba802a6060200a982b8802a600c200a98151802a611c200a980548036601b2012d808a804b610fe012d8110804b6144a012d854d804b605e6012d8107804b6022e012d834d804b6193e012d8232804b60232012d8688804b60e4607b4808cc184c02330391008cc0eec02330191008cc22f40ca90117843c8045e066e011785918045e096a011782598045e0302011780cc804ca022b0d2b008ac15dc022b037d008ac0de4022b0a7b008ac0db4022b0375008ac1c8c022b06d5008ac2b14022b0cf7008ac2f94022b06f9008ac1b6c022b06a5008ac1bbc0dc900d9802b80366015600d9843c803660d3a00d981a380366066e00d98695803660aee00d98083803660fe200d980578036614b600d980c0803661a2600d9825a8036614ae00d9834d803661a2200d98391833da015f00570057c02ac015f01070057c21e4015f0d290057c1f94015f0a690057c1a74015f03470057c0184015f0d310057c34ac015f03010057c15d4015f05710057c0634015f01990057c294c015f0bab0057c175c015f0ba70057c12cc015f0a9f0057c1864015f0aa90057c1c24015f05df0057c13dc015f0ac70057c007400b500a98695802a60d3a00a98499802a6053e00a9818e802a600ae00a98055802a610f200a98694802a60fca00a98534802a6068e00a982bb802a60a6a00a98299802a60a0a00a98281802a60a2a00a9867a802a60ba200a9834d802a614ae00a9864f802a608c200a98232802a60dfe00a98572802a60d4a00a98377802a60dca00a9836d802a617ca00a9836a802a6015200af8440802be10fe00af839d802be14f600af8666802be020e00af83f8802be01a600af8685802be031200af823a825aa015305050054c1a74015303470054c33d4015309330054c174401530a570054c1184015306ff0054c1a94015306ef0054c1b94015306db0054c2f94015306d50054c34ac0153029f0054c0c740153069b0054c327c015304650054c2b940153051f0054c1454015305030054c15dc015305ff0054c2f4c015300230054c0054015303490054c099c01530d290054c015c015300ab0054c1f9401530a690054c17f4015305750054c0c04015305710054c0184015302a30054c34c4015308e10054c0be4015300a90057c0514015f013f0057c0664015f00d30057c29ec015f02210057c2894015f0a9b0057c02bc01b302f3006cc2e2c01b3073b006cc1c2401b30ac9006cc237401b304e1033e4034e10f200d3819b8034e020e00d383f882462015f05050057c0d1c015f0cf50057c24cc015f05d10057c295c015f04610057c1bfc015f06a50057c1bbc015f06e50057c1b6c015f0be50057c147c015f05770057c34ac015f05ff0057c2f4c015f029f0057c29a4015f00610057c34c4015f08e10057c0be4015f02f70057c0884015f0a250057c2a6c015f02f30057c2e2c015f073b0057c2bf41591) (ReplayFast.packedGroup 3 0xcf863d81c12017b081b005ec033c0bb100af83f8802be173a06de8054c29ec0153036d0054c2f940da9007d858d801f61a9a007d8533801f6158a0460803dc1fc400f70177003dc0cdc00f70d2b003dc34a400f708e1003dc1bbc00f706e5003dc1ba400f70829003dc091400f708c5003dc0c1400f70233003dc1b7c00f706f3003dc202c00f70007003dc1a6c00f70c9f003dc119400f709a3003dc142c00f70511003dc197c00f7018f003d4001e0fe2000785458001e000e007d80ac801f600fa0078800fc040c003f0879000fc34a4003f07e5000fc29a4003f0061000fc34c4003f0057000fc34ac003f08e1000fc15dc003f054b000fc14d4003f0533000fc14b4003f0509000fc14ac003f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xcf80308033e1a6200cf86958033e1a3e00cf82ba8033e0ae200cf82388033e08d200cf824a8033e093600cf82808033e155200cf85758033e0c1e00cf83548033e0cfa00cf82328033e0f8200cf834d8033e0e4e00cf80578033e143600cf83798033e05aa00cf805e8033e10a200cf85188033e0e1a00cf85cd8033e012600cf80a18033e1396) (ReplayFast.packedGroup 1 0x33e067600cf83f88033e0aee00cf83918033e00fa00cf83528033e0dde00cf83728033e020600cf843c8033e1a5200cf83f28033e14d2))))
def a8 : List (Nat × Nat) := [(3,0xa8038813c092038014809803e011), (9,0x2000cf04c824c0e204e), (15,0x2000ff07703401940c6049824011c073038818409e04c), (61,0xe8464807f83b81ce0cf0498238100071037813c098011), (62,0x742339824c0d4066), (84,0x2e8024c120010), (87,0x5f805401c409e049013009003e011), (94,0x10007601f00f007003701900c004c020), (103,0x1ee0e6057824c0e407103501980c204f02600f007602d013008c02200e), (105,0x7410b803c80e407103701a00c2011), (139,0xe003881b80c205e024811c060020), (140,0xac04e024c100071037019406000c)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6e5004fc1b6c013f0be5004fc1b54013f0d29004fc0ddc013f0021004fc1fcc013f0c9f004fc0bf4013f0029004fc3544013f02ef004fc0e3c013f08810335402560636009583f8802561a52009583f98025605fa0095802b80256066e009582a3802560a8a0095819e8025602aa0095851d8025603020095811180256031200958177800a2012300570048c007c0123039f0048c1aec012306010048c2c6c012306a50048c1bbc012306e50048c1b6c01230be50048c1b5401230d290048c004c012303770048c0084012307f30048c15dc012303ed0048c1c8c012303e70048c34ac01230d1f0048c1af4012309a30048c327c01230d730048c15c4012305750048c176c012300230048c0054012305fd0048c0c04012300610048c0a8c01230d310048c0c74012309d70048c0a7c012302030048c0fbc012308770048c01ec012303b90048c0244012b0095004fc132c013f04c1004fc2a8c12c900958694802560042009583f9802561a56009584d18025600c20095802b80256066e0095829a802560a66009584cd802561ac200958005802560986009580cb802560da60095852682a3a012305770048c015c012303ed0048c1c8c012303e70048c34ac01230d1f0048c1af4012309a30048c0cdc012308e10048c0f14012308290048c091c012302450048c0c1c012302350048c2f4c0123071d0048c16940123015d0048c037401230c4f0048c35840123033f03c4401ee0fe2007b83f9801ee066e007b80b2801ee0c5e007b80c483582003f0023000fc0054003f0013000fc09a4003f026b000fc09b4003f05fd000fc15d4003f0d29000fc0c04003f0571000fc0184003f0057000fc0a8c003f0337000fc34ac003f0577000fc1f94003f0879000fc040c003f001f003dc0c7400f7029f003dc031400f70315003dc337c00f70a37003dc01ec012309b90048c1fc4012309c50048c1194012306010048c2c6c0123060b0048c0254012306a50048c2bd40123013d0048c1bbc0123062f0048c1b940d55007b8254801ee0206007b8694801ee0fca007b8534801ee00c2007b8698801ee066e007b8180801ee0a6a007b8299801ee06da007b8054801ee06fe007b8345801ee164e007b808f801ee02c2007b836b801ee0282007b80a1801ee1306007b8396801ee1ada007b802d801ee06de007b83f1801ee0f8e007b8246801ee090a007b8407801ee1032008c800fc040c003f0879000fc34a4003f07e5000fc29a4003f0061000fc34c4003f0301000fc15dc003f0535000fc15d4003f0533000fc15c4003f001f003dc1c8c00f7007b0048c0244013f036d004fc0dd4013f05ed004fc02a4013f068b004fc2b14013f06db004fc1b5c013f0461004fc1b94013f072d004fc35b4013f06ef004fc1a94013f0b1b004fc1ea4013f009f0067c016c019f004b0067c123c019f07090067c29e418f5009f86948027e0fca009f82ba8027e0ae2009f807d8027e0282009f863d8027e0bae009f83848027e0966009f8074803e2012301030048c34a4012307e50048c0184012300210048c314401230091004fc1a94013f0b1b004fc299c143900918067802460aee00918694802460fca009180818024600c2009180108024618a20091834d80246193e009182328024615d600918534802461a5600918470802460a8a009182a4802460dde00918372802460db6009185f2802460daa009180488027e17a6009f804f804560dd20115841480456048e01158122804560466011582d2804560de60115862780456022a012d8031804b60282012d84b2804b618a6012d8179804b61986012d8666804b6064e07d0808ac14d4022b0533008ac29a4022b0577008ac1a6c022b0c9f008ac1194022b0aeb008ac1bbc022b06e5008ac1b6c022b0be5008ac1b54022b06d3008ac34a4022b0021008ac040c022b0879008ac1f94022b0061008ac34c4022b0301008ac15d4022b0571008ac078c022b0059008ac016c022b06af008ac00dc022b004b008ac010c022b0b4f008ac0954022b0d21008ac1c24022b0cd3065f4033e0fe200cf86948033e004200cf80818033e10f200cf83f28033e00c200cf86988033e00ae00cf81808033e0aea00cf82b88033e08ee00cf82db8033e0bba00cf84b28033e00c600cf85828033e00b600cf827b81c22013f06d5004fc1fc4013f0d29004fc0084013f07e5004fc29a4013f0061004fc14d4013f0533004fc1b4c013f0d8d004fc364c013f00a1059a402460aee00918575802460dde00918372802460db6009185f2802460daa009183f8802461a5200918010802460fca009185348024600c200918695802460a6a00918299802460b2200918067802460e32009180488027e013e01158369804561b1a011586c98045601420b34804fc1fc4013f0103004fc21e4013f0d29004fc1f94013f0a69004fc0184013f0d31004fc11dc013f0475004fc2594013f0d0b004fc027c022b0517056a402460dde00918372802460fe20091869480246004200918081802460fca009185348024600c2009186988024611c20091829a802460a66009183748024615920091841480246048e009181838024615720091811a802460d560091806c802460da60091823b8024608f2009184b2802460122008e8067c1fc4019f0d290067c0084019f08790067c29a4019f00610067c14d4019f05330067c12b4019f06130067c1b4c019f018d0067c064c019f01e30067c364c1591007b82bb801ee0e46007b8081801ee10f2007b8694801ee0fca007b8534801ee00c2007b8698801ee1a56007b8470801ee0a6a007b8299801ee02e2007b80bb801ee02e6007b82f9801ee00fa007b8352801ee0dde007b8372801ee0dd2007b836d801ee1052007b8123801ee048a007b8054801ee060e007b8182801ee0fe2007b803d8033e17a600cf85648033e142e00cf855c8033e046a00cf83558033e019e011585f2804560daa0115806c804560da60115823b8045608f2011584b2804560122008e806cc012411b5) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xa35004fc22c4013f03d3004fc027c018b00630062c0164018b005b0062c00dc018b0ce103824025600ae009581cf802560d760095830080256163600958352802560dde00958372802560db6009585f2802560daa009581bb802560fe200958694802560042009583f9802560aee009581f6802560e46009581f3802561a560095868f802560d7a009584d1802561ae6009582b8802560aea009582ed8025600c2009586988025606020095829a802560a66009585808025607520095845a80256012a00c581f780316146a00c581e980316013e00c580318031600b200c5802d8031614ca00c5801b803160da600c5802581c12013f039f004fc1aec013f0601004fc2c6c013f06a5004fc1bbc013f) (ReplayFast.packedGroup 2 0xfc004c003f0575000fc34a4003f0301000fc15c4003f0061000fc015c003f0023000fc0054003f02a3000fc34c4003f001f0010c0e7c004306bb0010c0ddc00430d730010c327c004307f30010c0084012307f10048c0244012b069b004ac0254013f0877004fc0fbc013f))))
def a9 : List (Nat × Nat) := [(15,0x2000cf04c824c120071), (61,0x8003881b80a004f02680b403e011), (108,0xbc05001f00ec06002d00f804401c00b)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x91853380246158a009182308024615520091843c802461a52009183f280246069200918180802460ae2009182ba8024600c200918152802461a56009182bb802460a8a009182a48024605fe0091866580246003e0091814f8024614420091837f802460b22009182d0802460d4a00918377802460dca0091836d8024617ca0091836a8024614de00918048802560fa20095866d80256064e0095814b8025610de0095841f802560baa0095830e802561946009586818025603e60095831d834e2012300570048c347c01230d1b0048c332c012301030048c1a7c012306090048c170401230d290048c1f94012300610048c0bcc0123020d0048c18a401230d23063c400560d3e001581a48005600ae0015868f800561a3600158030800561a56001582a2800560a920015855a800560c120015808180056002a0091866580246003e0091814f802460dfa0091833e80246029a009181ed80246107e00918505802460ad60cda800fc155c003f055505d840056163600158352800560dde00158372800560db60015802b800561a3e0015868d80056156a00158081800560d3e001582e0800560b6e0015843c800561a52001583f280056068e001583128005600c2001586988005606020015829a800560a660015832780056002a001f85f28007e1362001f836a8007e153e001f84b48007e0da6001f80998007e0086001f80a08016a002b069f000ac1704002b0349000ac015c002b0d1f000ac346c002b0061000ac34c4002b0d29000ac0c04002b0577000ac2bac002b0bad000ac1194002b0047000ac0474002b0cc7000ac335c002b0557000ac15541761001380308004e1a620013802b8004e1a56001386948004e0602001384708004e0a96001382ba8004e0ae2001380118004e002a001381518004e0bfa001380098007e04da001f81358007e04d2001f800f8024605ee0091843f802461ad20091810f802460442009181778024604020091817980246053e0091854d80246041e00918342802460122009583f28025610f200958081802560e8e0095836880256012a00cf8067803de0bf200f783e2803de0be600f78537803de004a00f7807b80426004e010983a2804260daa010986a3804261a4e0109836680426105201098365804260ed6010983b2804260eba0109808480456163601158352804560dde01158372804560db60115836f8045617ca0115840080456092a0115824d804560e96011583ac81d4a021301030084c21e402130d290084c1f9402130a690084c34ac0213029f0084c0c74021303370084c0be4021305750084c15c402130a670084c2aa402130be50084c1a0c02130c850084c04640213078f0084c056402130b210084c060402130109008ac0664022b0cfb03844033e020600cf843c8033e1a5200cf83f28033e14d200cf817e8033e00c200cf86988033e00ae00cf86958033e060200cf82bb8033e0a8e00cf82a28033e0aea00cf82b88033e00b200cf802d8033e013e00cf806780456044a011581918045614760115809980456146a011580cc8045603520115808a804b60f6e012d8533804b60c32012d8554804b60e12012d8232804b60e46012d801b804b609e2012d84d1804b60766012d81c5804b60bca012d8407804b600860a5c808ac34a4022b0b1b008ac16dc022b064f008ac2864022b06a5008ac0084022b0037008ac1bbc022b06d5008ac2eb4022b06e5008ac1b6c17c900cf85348033e1a5200cf81808033e00c200cf86988033e0fca00cf802d8033e013e00cf802c8033e0aea00cf82b88033e062600cf845f8033e116200cf8067804560df20115837e804560d4a01158251804560dde01158379804560dca0115801b804560db6011585d6804560e12011585f2804560c9e0115836a80082019f01030067c21e4019f0d290067c1f94019f00610067c34c4019f00570067c15dc019f0c9f0067c3444019f04650067c2b94019f0aeb0067c1c9c019f06c10067c0314019f0b1b0067c19f4019f014d0067c193c019f06a50067c137c019f03b70067c1324019f08bd04f8403161a5200c583f2803160aea00c582b88031614fa0708804fc34a4013f0535004fc14cc013f0047004fc012c013f034f004fc351c0da500958009802560aea00958694802560602009582b88025600c20095802b8025600460095800a8025605460095800f8025610fe009586b4802560bfa009584708025605ee0095813480256043e009581778025604020095869580256053e0095854d80256044200958107802560122009580818025610f2009583f2802560ada009582b580256063a0095817e802560aee009582a3802560a8a009580a080256031a00958529802560bae009580d480256064600958112802560fd200958458802561182009585248025608ca009584e1802560d8200958086802560d360095833e802560492009581a08025605c20095819c80b32012302fd0048c0184012300570048c34ac01230d1f0048c15dc012305470048c1514012305350048c15d4012305330048c15c40123039f0048c1aec012303ed0048c176c012303e70048c1af4012302190048c0ea40123038f0048c0ee4012306010048c327c012307230048c268c01230b1b0048c1bf4012306a50048c0564012306ef0048c1b94012306db0048c2f94012306d50048c2b8401230091004ac0894012b08bf004ac2304012b03d3004ac0f2c012b0021004ac01fc16590091829a802460a660091802b80246073e0091835d802460c020091858d802460d4a00918377802460dca0091836d8024617ca0091836a8024615c20091864f802460dfa009186c0802460aee009181f6802460e460091868f802460d7a009181f3802460ae2009182ba802460bb600918030802461a56009181918024614760091851a8024607a60091801080246031a009183b8802460f9e0091867a8024602be07b48010c34a40043089f0010c34c4004303010010c14d4004305330010c016c00430a650010c010c0da5) (ReplayFast.packedGroup 3 0x2a3000fc180c003f0023001c4004e1a56001382ba8004e0ae2001380098007e0d3e001f81a48007e002a001f83db8007e14ce001f82328007e158a001f80488007e1a0e001f86848007e0d6a001f824e8007e1102001f800f81bf2012300130048c005401230aa90048c015c01230d1f0048c346c012308790048c34a4012307e50048c18940123069f0048c018401230d310048c0c04012305750048c15c4012305c10048c1824012301030048c1c2401230091004ac2b34012b009f004ac1a94012b06ef004ac1b94012b06db004ac2f94012b06d5004ac1cec012b0a6f004ac0474012b005b004ac05040ba90091802b802461a3e00918009802461a3600918081802460d3e0091830480246002a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x15811280056053e001580c28005614760015818e800560c060015845780056003e0015868d80056002a002386838008e0c3a002383f28008e1552002385408008e0206002380ba8008e0e120023808d8008e03720c8a800fc15d4003f0d29000fc0c04003f0571000fc0184003f0057000fc004c003f0869000fc1fb4003f0085000fc0614003f) (ReplayFast.packedGroup 1 0x4e00c20013802b8004e1a56001386948004e1a3e001382a38004e0a8a001382ba8004e0ae20013817e8004e0026001583f680056068a0015843480056010a))))
def a10 : List (Nat × Nat) := [(9,0x264126071), (16,0x2bf047812605e01b807401c004), (79,0x9c049816c036006), (98,0x1b14126079030816809e022)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x398352800e60dde00398372800e60db6003985f2800e60daa00398570800e61a3e0039835e800e60aee003981f6800e60e4600398002800e61a6200398553800e60ae2003984eb800e61a820039807d800e601be00398547800e600c60039864f800e61b02003982ba800e60bb600398423800e60016096a800fc34a4003f0061000fc34c4003f0013000fc2a9c003f0535000fc2b2c003f0533000fc015c003f039f000fc1aec003f0601000fc2c6c003f06a5000fc1bbc003f06e5000fc1b6c003f0be5000fc1b54003f0ae1000fc15c4003f0d1d000fc34ac003f0005000fc275c003f0d41000fc0634003f00fb000fc00cc003f031d000fc0a7c003f049d000fc327c003f0d81000fc15dc003f03ed000fc1c8c003f0d0d000fc347c003f06bd000fc0f9c003f0847000fc2384003f0a4d000fc2a3c003f00dd000fc1ed4003f0015000fc0cbc003f0517000fc144c003f076d000fc1dec003f02ef000fc0004003f0323000fc0ddc003f03dd000fc249404bd00158547800560982001584d180056066e0015854a80056114a01868002c14d4000b0d290002c004c000b0acb0002c14cc000b00570002c0e7c000b06bb0002c1804000b0b1b0002c1a94000b06ef0002c1b94000b06db0002c2f94000b06d50002c2b84000b0c9f0002c3604000b0d1f0002c1af4000b0d1d0002c34ac000b0d0d0002c15dc000b03ed0002c1c8c000b03e70002c268c000b05710002c15d4000b05db0002c2a9c000b08470002c0184000b069b0002c0054000b06030002c007c000b07050002c00e4000b00650002c03ec000b018d0002c00140097004b0037c024400df00f10037c039c00df00e90037c1c7400df07b50037c1b4c00df05910037c054400df077f0037c01bc00eb0d8f003ac01d4012b03a9004ac0f14012b0a1b01e940246161e0091807c8024616220091801180246153e003e8025c015c00970d290025c004c00970acb0025c1aec009705710025c15d400970c9f0025c1a6c0097001f0025c1c14009700390025c0014009701b30025c0634009700fb0025c0054009706030025c14d4009705330025c0e7c009706010025c2c6c009706a50025c1bbc009706e50025c1b6c00970be50025c1b5400970ae10025c360400970d1f0025c1af400970d1d0025c34ac00970d0d0025c15dc009703ed0025c1c8c009703e70025c268c009705db0025c2a9c009700610025c00bc009700310025c1b4c009703d30025c03a400970a350025c2c3c009700f90025c0fbc009700230025c2a7c0097087700d7400e60a6a00398694800e6002600398565800e60a660039802b800e6073e0039835d800e60c020039858d800e60d4a00398377800e60dca0039836d800e617ca0039836a800e615c2003982b8800e60aea003982ed800e6154e00398423800e600c200398698800e606020039802c800e600b600398017800e6009606d28002c0cec000b00570002c34a4000b00130002c2b2c000b06bb0002c15c4000b05750002c327c000b069b0002c007c000b07050002c1ac4000b05350002c14cc000b039f0002c1804000b0b1b0002c1a94000b06ef0002c1b94000b06db0002c2f94000b06d50002c2b84000b0d810002c347c000b06bd0002c3474000b0d2b0002c3434000b05770002c0fb4000b07230002c0f9c000b09a30002c176c000b0aa70002c211c000b00650002c0634000b0005001cc293400730a9f001cc12d4007304b7001cc33d4007306d3001cc1c640073004b001cc33f400730023001cc00fc00730031001cc0f4c0073023306c44008e066e002384538008e116e01808002c03ec000b00570002c34a4000b00130002c2b2c000b06bb0002c15c4000b05750002c007c000b07050002c14d4000b05330002c0e7c000b06010002c2c6c000b06a50002c1bbc000b06e50002c1b6c000b0be50002c1b54000b0ae10002c327c000b0d810002c347c000b06bd0002c3474000b0d2b0002c3434000b05770002c0fb4000b07230002c0f9c000b09a30002c176c000b0aa70002c0184000b00f90002c039c000b00e90002c1ed4000b06d30002c1474000b002f0002c00140ed9001f800a8007e0c06001f829a8007e1a52001f80098007e1596001f82998007e00ae001f81cf8007e0d76001f83008007e1636001f83528007e0dde001f83728007e0db6001f85f28007e0daa001f85708007e193e001f86c08007e1a3e001f835e8007e1a3a001f86958007e1a1a001f82bb8007e07da001f83918007e07ce001f84d18007e0ae2001f82ba8007e0bb6001f85538007e108e001f80308007e1a62001f80198007e1a82001f80688007e0216001f80328007e01f6001f80c68007e0ef6001f807c8007e003e002383da8008e0a46002380758008e1766002383698008e000a003e800fc34a4003f0013000fc2b2c003f0057000fc0684003f01ab000fc0fbc003f0a3501e9400560a6a0015869480056002600158565800560a660015802b80056073e0015835d800560c020015858d800560d4a00158377800560dca0015836d8005617ca0015836a8005615c20015864f800561b02001582bb8005607da00158391800561a3a00158695800561a1a0015868f800560d7a001581f380056154e00158030800561a62001582ba800560ae2001581a180056002a001f83828007e0066001f86a08007e01a2001f80858007e01f6001f80f48007e0ef6001f85738007e034a001f864181ed2002b087b000ac0184002b0535000ac34a4002b0013000ac2b2c002b0533000ac015c002b039f000ac1aec002b0601000ac2c6c002b06a5000ac1bbc002b06e5000ac1b6c002b0be5000ac1b54002b0ae1000ac347c002b06bd000ac3474002b0d2b000ac3434002b0577000ac0fb4002b0723000ac0f9c002b09a3000ac2a9c002b0847000ac0d0c002b0d7f000ac327c002b0d81000ac34c4002b0337000ac0c04002b0b03000ac1324002b0987000ac3694002b0181000ac35bc002b005b000ac12d4002b01f1000ac13e401f1) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0x398030800e61a6200398009800e6154e0039829a800e6159600398299800e600ae003981cf800e60d7600398300800e6163600398352800e60dde00398372800e60db6003985f2800e60daa00398570800e60ae20039868e800e61a5600398002800e613ae003986a0800e60aee003981f6800e60e460039864f800e61a1a0039868f800e60d7a003981f3800e60aea003982ed800e6108e00398526800e601e2003982e8800e60da6003983da800e60072004b81bb8012e107a004b83278012e0086004b80078012e0ede004b81838012e010e0aba800fc34a4003f0061000fc34c4003f0013000fc2a9c003f0535000fc2b2c003f0533000fc015c003f039f000fc1aec003f0601000fc2c6c003f06a5000fc1bbc003f06e5000fc1b6c003f0be5000fc1b54003f0ae1000fc15c4003f0d1d000fc34ac003f0005000fc275c003f0d41000fc0634003f00fb000fc0284003f0065000fc00cc003f0c9f000fc3604003f0d1f000fc1af4003f0d0d000fc15dc003f03ed000fc1c8c003f03e7000fc268c003f0575000fc176c003f0847000fc007c009706d30025c037c00970a8f0025c1744009704e70025c1ed40097015d0025c2ecc0097003f0025c0bbc009700390025c0ddc009703dd0025c34f4009706e90025c210c00970d9306d2400e600ae00398694800e6002600398565800e607ce0039868e800e61a5600398686800e600c20039829a800e60a66003981cf800e60d7600398300800e61636) (ReplayFast.packedGroup 0 0x39800f800e610fa00398439800e61a52))))
def a11 : List (Nat × Nat) := [(2,0x24c0e204c), (10,0xe847030b805381c807103401900bc050027813408c00e), (15,0x280126071), (17,0x2e007103701a00a0039), (28,0x24c0e2047), (72,0x6c40b8053823009803881b80bc0500278130094049010006402c00e)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1010015c2a9c005700010015c34a4005705470015c1514005700630015c05040057003b0015c00ac009705cf0025c242c009707d90025c0bbc009708a50025c012c00c303ad0030c355400c308b50030c0fac00c302230030c0c8c0265001f86948007e150e001f86988007e0002001f82b88007e10fe001f81008007e010a001f85d88007e117e001f84588007e0646001f81eb8007e07f6001f801b8007e0346001f83bd81ee200270d2b0009c15dc002700010009c2d7c002704650009c327c002705710009c0d1c0027069f0009c11c4002709d70009c135c002707290009c34a400270a870009c34c40027069d0009c037c00270d1f0009c129c002706a90009c0c740027029f0009c32ac002700330009c3504002706030009c0194002700670009c0324002700fb0009c07a4002709c90009c03e40027031f0009c27cc002706930009c131c002704c50009c004c003f001f0030c018400db07ed0036c0d1400db08630036c217c00db0a430036c185407ad006180008018606f60061841680186195600618301801860ae2006186958018608e2006184eb801861a52006180198018605fa00618543801861a620061826b80186063a0061814f80186094e0061868f8018611c2006182bb801860552006182fe80186043e0061858f8018605de006181d680186101a0061801f8018609d2006180ee8018611be006183a680186139a006186a48018600860052801cc34a400730571001cc1a7c00730d2b001cc11c4007309d7001cc2a1c00730d31001cc135c0073069d001cc29bc0073031d001cc0a7c007304a7001cc168c007300390030c29ec00c300150030c015c00c30aa70030c350400c300c90030c07a400c300130030c03f400a1005786958015e11c2005782bb8015e10fe005781008015e010a005785d88015e0fda005782ac8258200a30d290028c2a1c00a30d310028c000400a303010028c32ac00a306610028c21ac0c0500398694800e60ae20039834f800e61a5600398238800e613ae00398543800e61a620039826b800e60d3a0039818e800e6053e00398253800e6060200398470800e60aee00398080800e600720051856c801460fda005181a28014610d20051843080146010a00518553801461a8200518330801460192005180f48004a0073069d001cc0404007302f7001cc34a400730571001cc1a7c00730d2b001cc11c4007309d7001cc2a1c00730d31001cc135c0073031d001cc0a7c007304a7001cc000400730301001cc151400730535001cc152400730a13001cc00e400a308150028c00ec00a308db0028c018c00a300c70028c04f400a301e50028c010c00a300590028c350400a304eb0028c014400af0013002bc29cc00af0139002bc193c00af032703e840146154e005186958014611c2005182bb801460a8e005182a28014610c2005184198014604fa005184b0801460aba0226801cc15dc0073069f001cc34ac00730bdf001cc34a400730a87001cc1a7400730001001cc23840073054b001cc1524007306ab001cc1b94007306ef001cc1a94007306f9001cc2c6c00730c9f001cc2a8400730a73001cc1aec00730bd3001cc3554007307e1001cc16a4007305a7001cc36540769000386948000e068e0003834e8000e14de0003834f8000e094e0003818e8000e0002000386958000e1a3e000384708000e0aee000382b88000e08da000385348000e13ae0003826b8000e150e000386978000e006a000383af8000e0f72000380318000e0142000380648000e03d2000380098000e1aaa000386b18000e0c060003801c8000e14f6000380808000e139e0003801d8000e0096000384308000e147a0003856c8000e0cfe00038001823c2009700010025c0f7c009703c70025c2bd40779003b8080800ee102a062e801cc34a400730a87001cc358c00730d55001cc00d400730a69001cc0d1c0073069f001cc34ac0073029f001cc000400730577001cc15d40073082d001cc0054007303df001cc2d7c00730465001cc180400730b1b001cc1a940073001f001cc00e4007702a9001dc218c00770865001dc1ec40077000506ab400e605ee003981a3800e60d3e00398000800e611c200398299800e615fe003982fe800e6043e0039858f800e605de003981d6800e60eda00398182800e600da003981e3800e6106e0244800fc34a4003f0a87000fc358c003f0603000fc0004003f0571000fc0c8c003f027b000fc1dec003f019d01fd40056105a0015817b800561a5600158470800560aee001584308005617be00158486800560aba001582ac80056043e001582fe823aa0027069f0009c1a74002700010009c347c002705750009c0fac002706bd0009c004c002b03f3000ac0054003f0345000fc2174003f081d000fc180c003f0979000fc06ec1a95001580008005607d60015868f800560d7a001580098005607e60015835d800560c020015858d800560d4a00158377800560dca001582bb800561a56001585ef8005611c20015851e80056145e0015856c8005619520015836f800560d0a0015815f800560d560015840180056196e0015840c8206a002700010009c34ac0027085b0682400160a96000582a4800161576000582d78095a00030d2b0000c34a400030d1f0000c15dc000305350000c15d4000305330000c15c4000303370000c015c000300610000c34c4000300130000c2a9c00030acb0000c211c0003039f0000c1aec000303ed0000c176c000303e70000c3474000306bd0000c3434000306010000c327c000307230000c2c6c00030d810000c1a94000306ef0000c1b94000306db0000c2f94000306d50000c2b84000300050000c275c000300330000c3504000300670000c03ec0003018d0000c007c000300390000c2a3c000300150000c12fc000300dd0000c130c000304c10000c037c000307b50000c1b4c000305170000c144c0003076d0000c1dec00030001001dc00ec009703770025c20f40097064f0025c0144009708a90025c22e41221) (ReplayFast.packedGroup 4 0x3f0003000fc15c4003f069f000fc34ac003f0535000fc14cc003f04a9000fc004c003f06d3000fc11c4003f09d7000fc13bc003f04f1000fc1a74003f00f3000fc34c4003f0d29000fc29bc003f031d000fc0a7c003f0001000fc2a9c003f001f0015c00ac00970a7b0025c0f7400970d8b0025c21fc00970d690025c0804009703eb0025c0214009703ad0025c34f4009707e50025c0c4c009708bf0025c0f1c009707b90025c0f5c009700b50025c01ac0161002b8698800ae1a52002b817b800ae0fe6002b8005800ae005607b8800fc14d4003f0533000fc12a4003f0003000fc1a7c003f0013000fc1b4c003f0d2b000fc0c74003f029f000fc34a4003f0057000fc00e4003f07f3053d4004e1a56001382b88004e08da0013852a8275a00070d2b0001c0c740007029f0001c000400070d290001c0d1c0007069f0001c000c002703030009c1fcc002707e50009c211c00270aa50009c351400270a7b0009c015c07d5000386948000e068e0003834e8000e14de0003834f8000e1a560003818e8000e053e000382548000e0002000381808000e0a6a000382998000e0ae2000380018004e0da6001382388004e13ae001385438004e1a620013801c8004e0026001f85538007e003e004b853d8012e0016004b80158012e00b2004b802d8012e006e004b80218012e07ae004b81c98012e117e004b8440802120057))
def a12 : List (Nat × Nat) := [(0,0x126071), (1,0x2bf024c09a046), (2,0x19201d60be05e02ec12603a), (9,0xcf049813408e007), (10,0x3c41c20d00678324126091), (15,0x57e0e3024c09a018), (28,0x15f838c0f1049813404000b), (29,0x44009e04d016808003e011), (40,0xcf04981840ae050026808003200e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6d5000fc0324003f00cb000fc32ec03c500158439800560fd6001582bb800561a56001580008005611c2001580258005617be0015851780056057e001583e4800560666001584b080056065e0015856c800560006001582a6800560d620015815d80056193e00158688800560b4e0015865e8005608ca0015830180056148600158572800560e4e001584dd800560d820015847480056002600158352800560dde0015866a800560de6001585698005603760015842580056033e001580cd8005610b2001580ed806c20027031b0009c1534002700030009c15d4002709e906a14000e0002000386958000e1a52000384708000e0aee000382998000e063a0003814f8000e00060013836a8004e00260015834e800560d3e0015801c8005617be0015800a8007e0fd6001f84348007e10e6001f81818007e10fa001f84b08007e0f92001f851e8007e145e001f81558007e17a6001f82d48007e197a001f85788007e0c06001f85218007e025e001f80158007e0dca001f836d8007e17ca001f824b8007e1ab6001f85e88007e06160952800ac15dc002b0013000ac1a7c002b0d2b000ac0004002b08e1000ac000c002b06d5000ac00e4002b004b000ac168c002b031d000ac0a7c002b0545000ac14d4002b0549000ac007c002b003f000ac336c002b0a0b000ac28dc002b0861000ac005400a30ad905094012e10b60754801fc007c007f0577001fc004c007f069f001fc34ac007f0003001fc1b54007f0039001fc2f7c007f069d001fc0c74007f029f001fc0004007f0d29001fc2384007f0533001fc1fa4007f0865001fc21bc007f083f001fc0214007f0961001fc1f24007f0a3d001fc28bc007f0aa7001fc0aac007f0847001fc32ac007f0bd3001fc180c007f0a43001fc16a4007f012f001fc00ac007f06e5001fc1b6c007f0be5001fc125c007f0d5b001fc2f441481002b8009800ae0d3e002b8000800ae0006002b836a800ae0072002b8695800ae0f92002b8199800ae0aee002b85ef800ae145e002b8470800ae12c2002b8694800ae0dde002b8338800ae0d4a002b86aa832ca003f0577000fc004c003f069f000fc34ac003f0003000fc1b54003f0039000fc2f7c003f031d000fc0004003f08e1000fc152c003f0545000fc1524003f001f0015c1fa4005708650015c21bc005703170015c1d54005707c90015c28f400570a2f0015c2b64005702bf0015c0ccc005706850015c0aec005705a90015c169c005705b50015c096c0057030f01264007e0006001f836a8007e0072001f80098007e0d3e001f818e8007e0002001f86958007e11c2001f82bb8007e0aea001f80158007e003e003f815a800fe10c20754801cc000400730d2b001cc15dc007303a1001cc2d7c00730be5001cc1194007306db001cc1804007306e5001cc2c6c007306a50377400ae0026002b834f800ae1a56002b818e800ae053e002b8470800ae0aee002b82d1800ae003e002b8195800ae10c2002b84b0800ae0ab202a6800fc34a4003f0003000fc351c003f089f000fc004c003f069f000fc1a74003f06d5000fc34ac003f031d000fc0a7c003f04a7000fc0004003f0301000fc15d4003f0571000fc33bc003f001f0015c135c0057002b001cc2f94007306db001cc1b94007306ef001cc1a94007306f9001cc2c6c00730cc1001cc327c00730aa1001cc29cc007302a3054c400ae0aee002b8391800ae0026002b834e800ae1a52002b8677800ae1a62002b844f800ae0d3e002b868f800ae1a56002b8253800ae0d52002b818e800ae053e002b8470800ae0a96002b82ba800ae0a92002b8282800ae0a0e002b81cf800ae00fa002b83e0800ae01fa002b8090800ae0d4a002b8536800ae026a002b8060800ae073a002b8015800e6000a0039812b800e617a600398155800e612c20039840e800e610b605b88015c208c0057083706ad4007e0026001f834e8007e1a52001f86778007e1a62001f80018007e1a8e001f844f8007e0d3e001f868f8007e1a56001f82538007e0d52001f82a58007e0aea001f82a48007e0ae2001f84eb8007e08da001f82828007e0a0e001f82848007e073e001f85d68007e0f82001f807e8007e0242001f806d8007e013e001f85368007e026a001f83be8007e0282001f80608007e067e001f859a8007e073a001f81cc8007e106e02568009c000c00270d2b0009c0c740027029f0009c000400270d290009c347c002705450009c1524002709330009c007c00270d250009c1fb4002708630009c2194002708690009c21840027085d0009c20740027085b0009c021400270d1b0009c290c002706030009c28dc00270aa70009c1f9400270d2d0009c2b3c00270a0b0009c00c400270d470009c004c005705c10015c255c005709b10015c051c005704970015c126c1561001386958004e0aea001382b88004e1a120013855a8004e08ca07b68001c34ac0007031d0001c0a7c000704a90001c0004000705770001c1514000705330001c1524000700030009c004c005709330015c2534005709930015c2f4c005704710015c0cc40057001f0015c3494005708650015c21a4005708610015c216c00570a370015c282c005709b10015c1704005705d1030f4007e1a3e001f86958007e094e001f83548007e063a001f814f8007e0002001f82bb8007e0c96001f81fc8007e0e5207ae8009c000c00270d1f0009c34ac002704a70009c1aa40027070b0009c0c740027029f0009c1274002704a90009c000400270d290009c15dc002705350009c14cc002705710009c1a740027069f0009c03cc002700f50009c29bc002700d70009c03b400270d310009c004c003f06d3000fc11c4003f09d7000fc135c003f04f1000fc1744003f04e7000fc13bc003f001f0015c0bf4005708470015c32ac00570d410015c0144005700390015c180c005700650015c07a40057075f0015c0fac005707290015c1cac005701dd0015c1c5c005708b70015c23a40057003f0015c09ec005702ad0015c0bbc04bd) (ReplayFast.packedGroup 3 0x5fd001fc328c007f0605001fc188415e1002b8000800ae147a002b8377800ae0dca002b836f800ae11c2002b82bb800ae1a56002b856c800ae0d56002b8401800ae0db6002b83e4800ae0ac2002b837d800ae0606002b8199800ae1a2a002b8025800ae0b46002b8694800ae0602002b868f800ae0a6a002b82ba800ae0a66002b82b8800ae0686002b8097800ae0b72002b866a800ae1aaa002b8151800ae129e002b817a800ae003e002b8300800ae15ba002b82db800ae134e002b83a6800ae1036002b8461800ae0192002b8024800ae008a002b8532800ae0da6002b86738351a003f0d29000fc04bc003f0d55000fc15dc003f0465000fc1aec003f0aeb000fc21ac003f0be5000fc206c003f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2b82ce800ae0fd6002b815f800ae15b2002b8377800ae0de6002b866a800ae15a6002b8428800ae1962002a801fc34ac007f0577001fc2384007f0961001fc0004007f0a3d001fc2f7c007f0a2f001fc0cbc007f0015001fc0abc007f059b001fc0a7c007f06fb001fc21cc007f0ad9001fc012c007f0575001fc180c007f02e5001fc313c007f) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x2b837d800ae0aee002b8025800ae007e002b81a1800ae0b72002b8694800ae10da002b8439800ae12c2002b851e800ae17be002b8517800ae065e002b8157800ae1472) (ReplayFast.packedGroup 0 0x2b82ba800ae0002002b8470800ae1a56002b800a800ae053e))))))
def a13 : List (Nat × Nat) := [(1,0x12604d), (9,0x339833c192093), (10,0x4001e20cf06482f0142093), (15,0xdde5d0056024c0fe06c02780f807803b01c00c005a020), (21,0x19202000f106782f0142093), (28,0x169c1e0093), (31,0x4001e20cf05e028412607e), (37,0x3f41e40f1072033c160070)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6ef0015c1abc0057070b0015c2544005707250015c029c0057002b001fc0fbc007f06c1001fc1c44007f09f3001fc043c007f05d7001fc1c9c007f01bb001fc07cc007f09c900ef400ae1a52002b8300800ae1432002b8018800ae109a002b8001800ae193e002b834d800ae0c06002b8436800ae033e002b8653800ae0166002b82f9800ae03de01dc800fc21a4003f07ed000fc151c003f0545000fc0894154d001386948004e10da001384348004e10ca001380018004e1a56001381808004e0aee001382a58004e0a8a001382a48004e053e001383588004e146e001384998004e0026001f864f8007e1416001f834e8007e0d4a001f82328007e19de001f83778007e0de6001f83578007e15ca001f85758007e0dca001f84a88007e1376001f836d8007e014e001f80dd8007e008a001f85f28007e18e6001f836a829ba002b0577000ac34ac002b0001000ac2384002b004b000ac2f7c002b0003000ac34a4002b054b000ac1524002b0d15000ac1f24002b0a3d000ac28bc002b0ad9000ac0ccc002b0015000fc1fa4003f086f000fc21f4003f0317000fc00ac003f029f000fc1ac4003f02bb000fc004c003f0085000fc327c003f05a9000fc169c003f0cbd000fc1a94003f0aa7000fc16d4003f0603000fc290c003f06ef000fc1bcc003f08f3000fc211c003f084d000fc1abc003f06e5000fc1b6c003f06df000fc1aac003f0803000f400ae0aee002b8695800ae0002002b8470800ae0096002b85ef800ae145e002b815f800ae147a002b856c800ae0d0a002b800a800ae0fd2002b801f800ae062e002b843e800ae10de002b83e4800ae0666002b84b0800ae1a2a002b8694800ae0a96002b82ba800ae0a92002b837d800ae0ad2002b80158015e0b72005780288015e04b6005782da8015e0c42005783028015e0426005782fe8015e147e005781e08015e1966005783528015e0dde005783728015e0db6005783558015e008a005780548015e100609008028c0bfc19cd003f82a5800fe0a8a003f81878093200570d2b0015c15dc005708e10015c2584005700010015c28f400570bdf0015c28bc0057032f0015c1534005702af0015c166c005706fb0015c00540057087d0015c21bc0057004b0015c15d400570caf0015c313c00570cad0015c0c54194500158470800560aee001586958005615b20015800080056147a001583e4800561a2a001586948005606020015800a800ae0056003f8352800fe0dde003f8372800fe0db6003f836f800fe0d56003f836c800fe1006003f836b800fe007e0051830180146195e00518194801460bfa0051815080146195a005180288015e0ada0057866d8015e121e005780228015e1ada005780548015e15c6005786628015e00c608e48028c238400a305770028c34ac00a30ad90028c000400a3004b0028c00fc00a306030028c005400a30caf0028c32b400a30cb10028c0a8400a303290028c1f2400a303330028c258400a30d150028c000c00a30d290028c151400a305490028c0a7c00a306b10028c28dc00a3055d0028c156400a30c9f0028c344400a30cb50028c282c00a30bb10028c119400a306bb0028c138400a304df0028c138c00a303e50028c2a1400a30ae50028c29b400a301370028c075c0395003f8000800fe147a003f8015800fe0d4a003f8377800fe0dca003f836f800fe11c2003f82bb800fe1a56003f856c800fe0d56003f8401800fe0d0a003f8025800fe17be003f8517800fe057e003f865b800fe0db6003f800a800fe0f92003f8199800fe12c2003f868a800fe0006003f8694800fe0a96003f82a4800fe10da003f801f80146053e00518358801460576005182ae801460ab20051864f801460b52005182d38014617620051823280146154e0051857280146108e005184dd8014610320051800f801461b2a06ae801fc34a4007f0001001fc34ac007f0d15001fc04bc007f0343001fc28f4007f002b001fc1a94007f06ef001fc1b94007f06df001fc2384007f0577001fc2b64007f06ab001fc200c007f0685001fc012c007f0bdf001fc28bc007f02bf001fc32dc007f06db001fc0054007f0961001fc0cbc007f07c9001fc168c007f0301001fc15d4007f0571001fc1534007f056d001fc15a4007f0561001fc0abc007f0cdb001fc166c007f059d001fc167c007f0d89001fc00fc00a302a30028c253c00a302f50028c011400a309010028c02a400a3021d0028c285400a302ef0028c1ba400a3017b0028c01ac00a300790028c028c11f5004581c28011617ca073a801fc34a4007f0001001fc34ac007f0d15001fc04bc007f0343001fc2384007f0577001fc3574007f03c1001fc2f94007f05fd001fc1b54007f073b001fc2ea4007f0901053d400ae002a002b8000800ae1a56002b83e4800ae0666002b82bb800ae11c2002b84b0800ae065e002b856c800ae17be002b8517800ae147a002b868a800ae0096002b82d1800ae0006002b8694800ae1a3e002b82a5800ae0a8e002b837c800ae1636002b8660800ae1966002b8009800ae193e002b8688800ae14ce002b854e800ae0c06002b8195800ae053e002b8157800ae08ca002b8391800ae143a002b8698800ae0ada002b82b4800ae065a002b82cd800ae0b3e002b8572800ae00fa002b8250800ae19b6002b81e0800ae054e002b84dd800ae0e4e002b80bc800ae036e002b864e800ae0e9a002b82fe800ae0646002b863e800ae1752002b80f2800ae03ee002b851f800ae1516002b8633800ae15220370800ac0004002b0d2b000ac1f24002b0333000ac2384002b0577000ac2b64002b0bdf000ac28bc002b0961000ac3454002b004b000ac000c002b0d29000ac152c002b0575000ac1524002b0873000ac00540057029f0015c1bec0057003f0015c0d0c0057012f0015c16e40057002b0022c1a94008b06f90022c2c6c008b0cb30022c3444008b0a670022c20c4008b082d0022c3554008b0a1d0022c095c008b04a10022c0e34008b03b50022c1cf406e5) (ReplayFast.packedGroup 4 0xae002a002b842e800ae10c2002b82bb800ae1a56002b8000800ae11c2002b8025800ae057e002b840e800ae0c06002b83f6800ae10c6002b8521800ae0026002b82a6800ae1476002b800f800ae068a002b8694800ae0a96002b82a2800ae19de002b80158011608ca0045835d8011615ca004585758011613760045801f80116008a005181ea8014607b20051850c801460ce6005181e780146018a005184a88014603760051808d801460336005186a58014603f201cc8022c0054008b085d0022c2184008b054d0022c28ec008b001f0022c15dc008b0d2b0022c0004008b08e10022c012c008b081d0022c00ac008b06bb0022c1194008b0ae50022c00fc008b01110022c26ec008b0d290022c33bc008b08470022c180c008b086d0022c0afc008b08650022c0d14008b07ed0022c2f7c008b05a30022c0c04008b054b0022c1514008b084d0022c067c008b0b090022c29c4008b050b0022c0cbc008b084f0022c0b1c008b024f0022c0f24008b02b30022c0144008b03890022c291c008b01230626400fe0aee003f8200800fe0d8207268015c34a400570cef0015c211c005706030015c21b4005707ed0015c218c00570a430015c34ac005705770015c0afc005703450015c000c00570d1f0015c152c005705450015c180400570c9f0015c2b7400570b1b0015c269c00570a190015c1a6c005706a50015c1aa40057))
def a14 : List (Nat × Nat) := [(9,0x4041f80f4070033c1980ba05b024c0fe03c), (10,0x8003c419e093), (15,0x808360126018), (21,0x1e20cf05d024c09e03c), (31,0x3a083e0126078)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb1b0016c1a94005b0d290016c2acc005b00390016c1b54005b0a6f0016c1934005b03550016c2f4c005b07170016c0014005b01a70016c20fc005b01dd0016c193c005b01e90010400ae0002002b8009800ae0c96002b868f800ae1a56002b81fa800ae0d52002b82bb800ae07f2002b8394800ae1a52002b85af800ae08ca002b8326800ae1ac6002b8301800ae1392002b801c800ae1b22002b800f800ae002a002b8001800ae193e002b834d800ae0c02002b8559800ae0daa002b8537800ae06aa002b8180800ae0a96002b82a3800ae0a6a002b82ba800ae0a66002b82b8800ae0622002b841c800ae1166002b8128800ae0c36002b819d800ae05a2002b8182800ae03ba002b838b800ae03d2002b80f8800ae19ea002b83c0800ae00b2002b802d800ae161e002b827c800ae091e002b8382800ae006a06d2800fc0054003f0315000fc34ac003f0577000fc0004003f0013000fc2d7c003f0465000fc1804003f0b1b000fc1a94003f03f9000fc347c003f03f5000fc1aa4003f070b000fc1cac003f064b000fc1ca4003f0d19000fc34a4003f064d000fc2384003f054b000fc151c003f0345000fc007c0057075f0015c0fac00570d630015c180c005708e90015c1d34005708830015c00ac005b03d70016c20e4005b08b30016c0944005b00050016c0b4417a5002b8009800ae0002002b800f800ae07d6002b8001800ae1a56002b82bb800ae16be002b8232800ae193e002b8358800ae07ea002b868f800ae07f2002b8325800ae0e52002b868c800ae0ebe002b81a2800ae11c2002b8694800ae0c9a002b86b1800ae0c06002b83a6800ae0522002b86a4800ae0c02002b858d800ae0d4a002b8377800ae0d52002b8385800ae0e56002b8474800ae1462002b845b800ae114a002b844b800ae0072002b836a800ae14de002b81aa800ae0042002b8031800ae00ca002b86a8800ae05ee002b8416800ae11da002b8153800ae0bfa002b8191800ae04fe002b810f800ae154e002b8177800ae0062002b801680102003f0015000fc0c54003f0013000fc0004003f086b000fc1fe4003f0603000fc337c07fd00158695800560aee00158000800560026001585af8005608ca0015830080056163600158352800560dde001583728005600060015864f800560d6200158694800561566001583258005600720015836a8005614de00158326800561a3e001581fa800560d52001581fc800560e52001581aa8005606020015829a800560a66001581ef800561aaa001581f58005614d2001583f28005603c6001583698005601860015802480056002a001f81ff8007e003e002b81a2800ae1172002b8435800ae0ffe002b8301800ae07f6002b851a800ae1462002b81eb800ae014e002b805f800ae19fe002b8243800ae010e002b8040800ae128e002b838d800ae0d56002b8193800ae056e0962800fc0004003f0013000fc192c003f0d29000fc34ac003f0577000fc2d7c003f0465000fc1934003f0039000fc1b54003f0355000fc3554003f03eb000fc078c003f0141000fc327c003f09f3000fc1f94003f0003000fc1a6c003f03f5000fc0fe4003f0729000fc3464003f0601000fc0c04003f0547000fc1514003f0133000fc04d4003f0c8d000fc0c8c003f010d000fc28cc003f0aa7000fc0fec003f0cd3000fc22c404490015800080056002600158325800561a5200158695800560aee001585af8005608ca001583268005600720015836a8005606aa001586aa8005607d6001580f18005602820015864f8005613e6001583f28005600060015834d800560aea001582b8800560ff2001585a28005618f607048009c000c002700010009c34ac00270d290009c347c002705770009c152c002705450009c004c002b069f000ac341c002b0d25000ac1704002b0609000ac1fb4002b0345000ac218c002b0861000ac2174002b081d000ac216c002b0a57000ac1a6c002b0d1b000ac33bc002b02bf000ac180c002b0a43000ac1874002b0461000ac327c002b0d2d000ac1ea4002b0465000ac1a94002b0ae5000ac2bac002b06ef000ac1bcc002b003f000ac1b94002b0951000ac067c002b06db000ac2f94002b06d5000ac0054003f0d03000fc06ec003f05c9000fc07a4003f01ed000fc235403c500158009800560d3e0015869580056000600158683800560c12001582e08005614ae00158230800560f5200158352800560002001586928005610b60015840e8005610ca00158431800560aee001582a5800560aea001582a480056062a0015812b80056000a05b88009c000400270d2b0009c2384002705770009c152c002705750009c15240027004b0009c0054002708630009c21940027081d0009c004c003f0315000fc2bc4003f0257000fc16bc0b71001382bb8004e1a56001380008004e11c2001380258004e002a0013842e8004e057e001384328004e0fda001382a58004e0a8a001380098007e003e002b83fd800ae10a6002b812780f32003f054b000fc1514003f0671000fc0f84003f085704a84004e002a001383f68004e10ba001384318004e103a001385218004e0c06001382bb8004e1a56001380008004e11c2001380258004e057e001384308004e068a001385ef8004e0b46001386948004e06020013868f8004e0aea001382998004e0ae2001380098007e0a9a001f851d8007e003e002b8423800ae00560045834e80116015600458680801160692004581a3801160bfe004580958011617a60045868b801160546004581988011617ae004581598011602220045813780116058e0045817a80116065e004580228014614a60051809980146158a005185918014608c20051837e801460dfe0051833e801460d4a005183798014618ce005180d98025a008b01110022c180c008b0d290022c04ac008b0a690022c211c008b086d0022c0be4008b01410022c07cc008b01b50022c272c008b0ad70022c3504008b065d0022c2574008b0c670022c177c008b0bad0022c0f440f2d) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xab30018c1934006305750018c15c4006301df0018c1854006301bf0382400b60002002d8009800b60c96002d868f800b61a56002d81fa800b60d52002d82bb800b607f2002d8394800b61a52002d85af800b608ca002d8326800b61ac6002d8301800b61392002d800f800b6002a002d818a800b60c02002d8559800b60072002d836a800b614de002d81aa800b60aea002d82b8800b6005a003182c8800c60e36003186ab800c60c9e00318010800c603d2003180ef800c60c2a003180df81c12005b00010016c004c005b064b0016c347c005b0d2b0016c0fd4005b06a90016c15dc005b03f90016c1ca4005b06030016c2724005b001f0016c0054005b03150016c2d7c005b04650016c1804005b) (ReplayFast.packedGroup 2 0x3f8439800fe10de003f8001800fe1a56003f82bb800fe0002003f8009800fe16be003f8232800fe193e003f8358800fe0a8a003f82a4800fe05260a0a8018c0004006300130018c192c00630d1f0018c34ac006303f50018c1aa4006305770018c0fe4006307290018c180c006309c90018c007c00630d290018c2d7c006304650018c18040063))))
def a15 : List (Nat × Nat) := [(9,0x1e2093), (10,0x174093), (15,0x126081), (21,0x7c838416e093), (22,0x7082f8126037), (24,0x17e07f024c0d6037), (31,0x7082fc13a093)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d0016c11fc005b002d0017c0bdc005f0bc10017c1f5c005f0b910017c0cd4005f0a050017c17bc005f02db0017c209405cd002d8000800b60616002d8131800b61636002d8352800b60dde002d8372800b60b8a002d8398800b617d2002d81ee800b610fe002d8104800b60042002d8469800b6040a002d8132800b60d56002d8186800b6060e002d8199800b6013a002d805280232001b03150006c2c6c001b06a50006c16dc001b00030006c174c001b01290006c2274001b0a650006c1bcc001b08390006c196c001b06ef0006c1b94001b06db0006c1904001b0be50006c1b54001b06a10006c1994001b03010006c269c001b05c50006c04f4001b01450006c0034005b005b0016c0164005b00470016c0bec005b047f0016c00bc005b00350016c1f2c005b06a90016c0094005b030b0016c00b4006303070018c08dc0063009d0018c205c0d55002d8000800b60b6e002d8332800b60006002d8350800b61636002d8352800b60dde002d8372800b60db6002d8320800b617ca002d836a800b61072002d818a800b60cb6002d809e800b6004a002d8185800b60e6a002d845f800b6001a002d80eb800b6028a002d80a5800b60252002d82e9800b6000a002d8235800b60602002d844e800b605fe002d84d3800b618c2002d812c800b6067e002d8125800b60e9e002d8356800b6005a00318355800c6003e003184cc800c6013a003180bd800c60f5a00318293800c6140a00318390800c601120031816d800c61902003180b6800c6066601688016c0004005b08550016c23bc005b08170016c1cc4005b081b0016c21fc005b08090016c08a4005b01ff036f40096163600258352800960dde00258372800960b6e002582e2800960dd2002585a7800960476002585ed800960d56002584658009611de09168006c2c6c001b06a50006c1bbc001b06e50006c16dc001b05c50006c21b4001b08450006c2814001b06e90006c2d3c001b0bd90006c08ec001b06ab0006c232c001b08ef048b400160002000583208001606020005844e8001605fe0005858d800160d4a00058377800160b6e0005818a8001616ea000584d88001602820005819080016006a0005862c800160f7200058374800160632000584368001604760005832d80016140a000586308001605be029a8001c0004000701290001c0c040007089d0001c2c6c000706a50001c1bbc000706e50001c1b6c000709a70001c16dc000705c50001c11bc000704710001c0bc4000700250001c010c00070be50001c2f3c000706d50001c1cbc000700030002c1384000b01230002c31a4000b00050006c2cf4001b06a90006c1c2c001b000d0016c016c005b00630016c0484005b00010016c16dc005b046f0016c2c6c005b06a50016c1bbc005b06e50016c1b6c005b04710016c2f94005b06d50016c1cbc005b00030016c1384005b0c690016c19f4005b02f10016c2f3c005b00430016c0094005b01290016c2274005b05c50016c1ac4005b069b0016c3234005b07350016c004c005b030b0016c0054005b06ab0016c007c005b002b0016c2fa40041002b862d8245a004302f70010c0f740043087f0010c22ac0043020f01104007e0002001f858d8007e0d4a001f83778007e0dca001f82e28007e061a001f85e08007e100a001f83988007e0dbe001f85f48007e07ba001f843f82be2002b081705e54004e00020013858d8004e0d4a001383778004e0dca001382e28004e0dd2001385a78004e140e001383558004e11de001383988004e07ba001384498004e10fe001380fd8087a001b00010006c2c6c001b06a50006c1bbc001b05c50006c0c54001b03190006c21b4001b08490006c2114001b065b0006c2814001b06f30006c1ba4001b05ef0006c26cc001b0bd90006c08c4001b00bb0006c2094001b0c01047f4001606020005858d800160d4a00058377800160dca000582db800160b8a0005818a8001602820005809e8001600b60005859a80016063200058424800160dd2000585a7800160cb60005837980016140e000585ed800160d560005811880016119a000584778245a000700430001c0094000701290001c0c040007089d0001c0bfc000706e50001c1754000701410001c04fc0007005b0001c2cd4000708890001c2d3c000700530001c00340d5500018299800060a6a000182bb800061a5200018180800061a56000180008000e0026000383258000e16be000381aa8000e0072000382328000e0daa000383008000e193e000383268000e14de000385598000e003e000380028000e0656000385348000e0fca000384f98000e0da6000380018005600860015802d8005602820015809980056146601348001c0004000700130001c192c00070d2b0001c15dc00070b5f0001c119400070c9f0001c0014000709f30001c007c000700150001c000c004306b10010c0fd4004303f90010c1ca400430d190010c1804004300390010c1b5400430d290010c0c04004305450010c1524004303930010c334c0043083f0010c336c0043056b050540016002a0005818a80016000600058695800160aee00058000800160026000585af8001608ca0005864f800160d62000582a6800160c020005858d800160d4a0005834d800160c96000581fa8001607f200058394800161a3200058694800160c9a0005868f800160a96000582ba800160a92000582b8800160ebe000581f5800161ac6000580108001607ae0005841c800160056000581fd800161486000583f4800160fd6000583f680016117e0005812b80016000a002d8553800b60b72002d8089800b60522002d814180a9a004300010010c004c0043064b0010c347c00430d2b0010c0fd4004306a90010c15dc004303f90010c1ca400430d290010c2d7c004304650010c193400430d630010c180c004309c90010c007c004306010010c2acc004300390010c1b5400430a6f0010c0d540043002d0010c00fc0043064f0010c0084006301e90018c0774006300310020c069c0f81) (ReplayFast.packedGroup 3 0xd8372800360db6000d83208003617ca000d844e8003605fe000d84d3800360b8a000d818a800360656000d8532800360de6000d841c800360cb6000d8006800b6167a002d8529800b60266002d809a800b60d52002d833e800b613fe002d8091800b60e16002d8358800b60d36002d839a800b61366002d825d800b6005a002f8374800be0476002f85ed800be18c2002f85f5800be05b6002f843382ff2005b00010016c0c9c005b0b1b0016c1a94005b05b70016c174c005b01290016c2274005b0a650016c1bcc005b08390016c1bbc005b06e50016c1b6c005b06410016c2f94005b06d50016c11ac005b06a10016c1994005b03010016c0c2c005b08450016c2cd4005b00590016c013c005b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x6ab0017c205c005f009d0017c199c005f00990017c01c4005f0a050017c0cd4005f06f30017c17bc11b1002d819f800b605b6002d84b7826da004b0b1b0012c1a94004b06ef0012c1ba4004b023b0012c20dc004b0af30012400360002000d8094800360b6e000d8332800360006000d8350800360ba6000d8002800361636000d8352800360dde) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x10017c0c2c005f0b1b0017c1a94005f06ef0017c1b94005f05c50017c0c54005f065b0017c26cc005f002d0017c3184005f03070017c08fc005f02370017c2f4c005f) (ReplayFast.packedGroup 0 0x5f))))))
def a16 : List (Nat × Nat) := [(0,0x93), (1,0x6c407802f017609a04001c00c2050027807c03a00b), (2,0x6c42aa03c01780bb04d022c10007003081780a004d00f807401c007), (6,0x1b10aa811e078033c1780bb04d02000e0061028013c03e01d), (9,0x36215f82200cf05d826410e050017007402400e), (10,0xc400cf057013c05e02d010007c03400b), (15,0x6c42bf033c1760ad04c80c405e012), (16,0x39019e0cd056826412208e), (18,0x1b10afc11006782f017608b02800b803a00e), (21,0x15f8aa8110048013c092030010007401c004), (22,0x39f85f81fa0fb07903c0176080038017809e02f), (23,0x39f9b102fc12e078033c17c0bc05d826811608003e01c00bc04f01f00bc01c007)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f7001ac2f84006b030b001ac0cdc006b0b97001ac168c006b095b001ac0af4006b090f001ac087c006b05c7001ac15b4006b055d014f400660002001984498006605ee001985f0800660df200198352800660dde00198372800660282001980498006600ca0019844b80066068a001984398006610fe0019841e800660e6a0019839d80066006600198018800660d360019837e80066063a001982a780066126600198139800660d3a001984f58006600320035801a800fe12b6003f815e800fe1196003f82e3800fe0aba003f85e1800fe05e6003f8120800fe0a820674800cc0d140033087b000cc0064007f05fb022940066000200198185800661172001984528006617b6001986198006611960019835580066060e0019800c800fe02ca008c801ac0004006b0897001ac0194006b087f001ac1cd4006b0033001ac00c4006b06fd001ac153c006b0645001ac0504006b069b001ac20f4006b073b001ac24cc006b069d001ac27ac006b06bf001ac1c2c006b0273001ac21cc006b0be1001ac0c2c006b04d7001ac0c84006b06f9001ac1a94006b06ef001ac1b94006b0345001ac1134006b072b001ac2f6c006b0c33001ac0a6c006b0991001ac232c006b06ab001ac2814006b08e9001ac0c1c006b07fd001a400e6000200398449800e607ba0039817b800e617c200398110800e6186e021e801ac113c006b0093001ac0194006b08b9001ac2294006b0897001ac0d14006b087d001ac21fc006b083d001ac1cd4006b073b001ac00cc006b0031001ac1a6c006b0019001ac0234006b008f001ac0ccc006b0069001ac24c4006b02c90211400c602160a028004c0004001302f70004c03ec0013007f0004c22dc001308a50004c1354001304db0004c0c94001307290004c0a6c001309c90004c30640013087f0004c20f4001307350004c26a40013069b0004c0024006300790018c2c3c006301530018c039c0f81002f8000800be1126002f817b800be17c2002f8416800be1a9e002f810f800be0a82002f829b82f3a005b08a50016c225c005b09170016c1a4c0ca1000d80008003617b2000d82f7818ea000700010001c1714000700030006c0d14001b086b0006c2814001b0c050006c17ec001b029b0006c2f64001b05ef0006c0b7c05cd000380008000e113e000380948000e0282000385168000e0cfa000381958000e004e000384228000e06020003817f8000e134e000382e28000e131e000380998000e167a000385ba8000e064e000380918000e0d52000383588000e0d36000383858000e191a000380868000e0006000d8006800b60ae6002d863a82ba2001b00010006c07a4001b00c90006c024c001b00630006c2c6c001b06a50006c1bbc001b06e50006c1b6c001b05b70006c1714001b09b30006c00b4001b00050006c22bc001b0c7f0006c25b4001b02e30006c1aac001b03330006c15b4001b02c90006c22f4001b08ef0006c205c001b0c5f0006c1ab4001b081b0006c2f94001b08090006c1b54001b07350006c1b7c001b09170006c21fc001b08ad0469400160d820005822d81caa000700010001c269c000705c50001c0504000701290001c2cf4000706a90001c1c2c0007089f0001c28b40007067d0001c2dd4000706b10001c263c000701230001c07a4000700a10001c009c000708450001c0c5400070b1b0001c1a94000706ef0001c1b94000706db0001c1b64000706d70001c0014000700030006c196c001b0bcf0006c26cc001b002d0006c3184001b03070006c0034005f0bc10017c205c005f08050017c2604005f06ab0017c1b7c005f0be90017c0f74005f020f0017c07f41785000d8000800360616000d8333800360132000d850280036066a000d82f780036104a063a8001c0004000700270001c21140007030b0001c0014000700030006c04a4001b089d0006c2c6c001b06a50006c1bbc001b06e50006c269c001b05c50006c0c54001b032b0006c0034005f065b0017c0094005f00a10017c0504005f01e90017c2cf4005f01350017c1aa4005f01230017c1c2c005f09b30017c00b4005f0c610017c0c1c005f02370017c1aac005f08170017c199c005f00990017c2814005f03350017c17bc005f0825031d4009600020025801380096108a002581858009602520025818080096113a0025858d800960d4a00258377800960dca0025836d800960db20025836b80096134e002582e28009616fa002583ed800960e5e0025836a8009617ca00258282800960a0e0025828480096082200258394800960cfa002583e0800960d52002583e580096166e002586a080096028a0025839b8009615de00258315800960e660025818680096100a002585f48009607ba0025843f80096043e002580ff8102a001b00010006c009c001b08450006c04a4001b03010006c2274001b0b1b0006c1a94001b06ef0006c1b94001b06db0006c269c001b05c50006c0c54001b08230006c20e4001b0a050006c1bcc001b000d0012c2df4004b07db0012c0164004b072f0012c00dc004b06d50012c1f2c004b0be50012c1aa4004b05050012c141c004b05090012c2efc004b072903e04003602f6000d844e800360656000d807d800360282000d80f48003614a6000d84ab800360266000d809a800360cba000d85b2800360cfa000d854f800360246000d808e80036067e000d864180036038e000d83588003601f2000d80e48003604c604bc8002c000c000b01290002c2274000b0b1b0002c1a94000b06ef0002c1b94000b06db0002c269c000b05b70002c1714000b03150002c0cac000b06410002c1994000b06a10002c174c000b0be50002c11ac000b06d50002c0014001b000d0012c018c004b00a10012c03ec004b01410012c07a4004b0b3d0012c294c004b01330012c04d4004b06a90012c19f4004b0a9f0012c048c004b011d0012c1c2c004b069b0012c31ec004b00250017c2114005f002f0018c208c00630a050018c197400630b650018c1e540063033f0018c320c038d) (ReplayFast.packedGroup 4 0x2bc000400af08b7002bc229400af088d002bc0d1400af028f002bc0a3400af0583002bc161c00af0573002bc15bc00af086b002bc1fe400af07ff002bc21e400af0369002bc105c00af03fd002bc117400af05cd002bc116400af045f002bc281400af09b3002bc1a2c00af029f002bc2f6400af000d002bc1c2c00af06d7002bc24cc00af02ed002bc21c400af081f002bc208c00af0829002bc20ac00af06a9002bc1a7400af033b002bc0b3c00af0967002bc102400af042d002bc108400af0427002bc1c0c00af0715002bc25cc00af09f5002bc00dc00af0073002bc172c00af00b700584014e0d3e005382b98014e064a005380288014e0b820053831f8014e0f96005384d38014e0d7a005384da8014e130a005383fb81c3200a304370028c1fdc0865004f819980ae2009b0343017440126064e004982d8801260b66004982b9801260b26004982fa8012613a200498140801260656004981548012612ee004981a18012605d60049819a80b0a008f04630023c170c008f05c10023c194c008f04cf0023c1344008f04ab04a1401160002004582328011615ca004582c780116068a004584d68011610f2004583fb801160d76004584ec80116052a09ec8021c000400870be90021c09c40087020d05e1400ce006600308020c05c4008300eb007c400fe0a9e003f82a8800fe0dfa003f824e81ac2006b0001001ac224c006b))
def a17 : List (Nat × Nat) := [(1,0xd8811f078033c17c0bc05d81c00c205002780bc03e01d), (2,0xe7e0f807903c00f0070), (4,0xe2e69a2d3047c1e40f0072033c17c0af054024410207f03801780b604f014809804400e), (6,0x4001fe0fa079039019e0be), (12,0x34d169823e0e006782bc142091040815c05201f), (18,0xd8855508f03c81e00cf04001c00c205002780bc03e01d), (22,0x1a68afc554088024010204f01680a401c004), (23,0x3841a00cf05782ac14e091), (24,0x4600ae0490148080032016), (25,0x4600ae049014808003e019), (26,0x31004001e20cf0578280122012), (28,0x3c81c80cf05f02bc140091), (31,0xd340e5), (32,0x14e03881ac0bc050027811801c00b), (33,0x19e0cd04e8244110010), (34,0xdde0e50678274122081), (35,0xd621c707303901ac04f), (36,0x10007983c01cc0e406e83601ac0d0067033017c0ae056028013c09d), (38,0x2000ff07d03d81bc0be), (39,0x1f80f007683901980ac), (40,0x3f01e00e006702040c004e), (41,0xddc0fc07803981c80e006d8338102060), (43,0x3c01ba0db0678274102061)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1b81588006e0e1e001b80e28006e0ef2001b815c8006e1052001b831d8006e11ae001b84478006e05e6001b81848006e1082001b844a8006e104e001b819d8006e0036006d849d801b60d82006d83f8801b618aa006d80d68206a00d700010035c060c00d70d610035c0c3400d707330035c20f41245006983df827ea00c705e10031c1a7c00c703470031c0d2400c707a30031c1e7c00c706430031c03540d69003d858d800f60d4a003d8377800f60dca003d836d800f60662003d834f800f6068e003d8235800f60926003d8239800f60922003d8269800f61686003d83cd800f60f3a003d83d0800f60d6e003d86c0800f602c2003d801e8018e00c6006980a0801a6033200698032801a60fba00698374801a600ce006983de801a600be0069802e801a60be60bb48033c0c0400cf083b0033c085400cf08750116401960002006585f2801960daa006583f2801960fea006583de80196122e006581038019618d60bc28031c000400c70be50031c1b5400c70b270031c2e9c00c707f50031c1ef400c709170031c081c00c70c6b05e1400f60002003d8377800f60dca003d836d800f617ca003d836a800f602c2003d8178800f60662003d8094800f60c7a003d82f3800f6024e003d8077800f60f7a003d8387800f61076003d840f800f6045a003d8635800f60a86003d810a800f6122e003d8374800f60fe2003d83fa800f6133a003d86b0800f60d56003d80ca800f60312003d80c9800f60332003d8420800f60faa003d8530800f60fa6003d8098800f61702003d83fd800f61036003d801e8018e00ee09e08030c000400c304610030c1a7c00c303490030c0d1c00c3028d0030c0a7c00c3025d0030c2f3c00c302f10030c15cc00c3094d0030c2f4c00c300510030c00dc00c3028f0030c0a2c00c305870030c0c9c00c303250030c140400c304a70030c12ac00c3050b0030c143400c3050f0030c269c00c30b290030c27ec00c3068f0030c18fc00c306a50030c035400c301030030c119400c306ef0030c283400c30ae50030c1b9400c303f70030c1c9c00c306db0030c016400c3005b0030c175400c309970030c18f400c301270030c1ef400c301870030c238c00c3070f0030c207c00c301d90030c1aac00c30b2b0030c210400c302390030c1fec1701005b844c8016e11360c56802cc143400b3050b002cc066400b301d7002cc05fc00b308a905954015e00020057834f8015e0692005781a38015e051a0057814f8015e04ba005781478015e0516005782c48015e0b0a005781938015e0ae6005782b78015e09ae0057826c8015e099a005782e08015e13de005782738015e09da005782788015e1496005783598015e00ae0059828080166095a00598594801660d4600598352801660e5e00598377801660daa00598372801660db60be4802bc000400af069f002bc0a7c00af094d002bc2f4c00af0bc7002bc1c8c00af0349002bc0d1c00af025d002bc2f3c00af02f1002bc0cc400af0553002bc155c00af07b5002bc1aa400af0465002bc1c5c00af066f002bc1c9c00af06b5002bc27ec00af070d002bc1be400af04a9002bc041400af06a5002bc1e7c00af013b002bc1bbc00af0141002bc051400af0143002bc1b9400af0057002cc20f400b30923002cc22ac00b3030d002cc2e6c0d55005780008015e0dde005783728015e0db6005785e78015e05e2005781c08015e0fe2005783fa8015e1736005783558015e04160057811c8015e040a0057817a8015e00ae0059818580166042a0059857a8016613c60059802c8016e111e06ae802bc000400af02f5002bc1bbc00af0bcf002bc1ba400af0217002bc1f540c5500518000801460d3e005181a3801460692005182b9801460b9a0051814f80146129a0051812e8014617a6005185e7801460662005181788014600a2005780298015e09ae0057826c8015e0b82005784f78015e06be005782078015e0872079e8029c000400a705cd0029c15cc00a70bd30029c2d7c00a704650029c0c9400a7056f0029c18fc00a707cb0029c2c6c00a705b70029c269c00a706a90029c1a9400a70a0f0029c284400a707170029c1bbc00a706430029c1ca400a706e50029c31a400a704dd0029c1b6c00a7072f0029c2f940da9005182e6801460ae6005185af8014608ca0051833780146068e005182b7801460a06005182e8801460b86005183948014612aa09fa801bc0a3c006f028b001bc0a34006f0573001bc15bc006f00370028c014400a707f90029c21e400a704430029c116400a705cd0029c26cc00a70a4b0029c1c2c0d510051834f80146064a0051835d8014600a2005382e08014e0c7e005382e28014e053e005384a68014a006f028f001bc0a2c006f028d001bc015c006f0037002dc1a7400b70933002dc0a7c00b705cd002dc1fdc089100378000800de00ae0037845b800de114a00378446800de068a00378147800de051600378146800de0b06003782c3800de0ae6003782b7800de00b60037843d800de0fee0037843b800de137e003781f8800de082a003781b3800de088e00378228800de08ae00378224800de08aa00378572800de0d160037835f800de17b200378006800de053e0037835e800de0dae003783d9800de05da00378438800de103e00378411800de105200378415800de0e060037819d800de059e003784b3800de080e00378215800de083e00378212800de0e2e003784b9800de006e00618039801860b960061805b802c200b70001002dc229400b70897002dc223400b70345002dc15cc00b7056f002dc173400b70b5f002dc0d8c00b70445002dc113c00b703e9002dc104c00b7044b002dc0a7c00b706bd002dc1afc00b707fd002dc1a2c00b70729002dc1c0400b70703002dc281400b706d7002dc2c6c00b7000d002dc1a9400b70871002dc207c00b70823002dc20a400b7082b002dc1abc00b706f3002dc259c00b70405002dc107400b70037002dc25cc00b707ab002dc1eb400b707b9002dc02840b95) (ReplayFast.packedGroup 4 0x331000dc154c00370557000dc0c6c0037028f000dc0a2c00370589000dc161400370583000dc161c00370327000dc1c8c003705e1000dc0184003707b5000dc1aa400370943000dc1194003706bd000dc1c5c00370b1b000dc1c9c003706a5000dc1c34003706ef000dc1b94003706db000dc1b64003706d7000dc00f400370063000dc190400370069000dc040c0037001b0013c278c004f083b0013c019c004f06e90013c05dc004f08430013c009c00df006d0037c029400df01930037c2e6c00df006b0037c1aac00df01610037c082c00df02390037c2a7c00df02050037c04c400df0c6b0037c1fd40e65006d824b801b60932006d862e801b60136006d817a801b60632022c8013c1bbc004f06e90013c210c004f04970013c1264004f06e50013c0514004f01430013c026c004f0b9b0013c1f540d55001b80818006e0c82001b83778006e0fca001b84cb8006e028a001b800d8009e0dd200278013801b602ee006d842183172003701d7000dc1bbc003706e5000dc1c340037029f000dc0c6c0037030b000dc08f400370c4b000dc006c00db07990036c138c00db01cb0036c0ccc00db01630036c1aac00db08410036c082c00db089501214006e047a001b80eb8006e0332001b80da8006e0296001b83728006e0db6001b836c8006e0dae001b83868006e05e2001b81988006e05fe001b82528006e02c2001b83c88006e0f2a001b80e58006e12be001b80358006e066a001b80ba8006e167e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x28d000dc0a7c0037094d000dc2f4c0037056f000dc0c9400370037000dc014400370057000dc2a5c003707cb000dc0d2400370347000dc097400370bcf000dc0bc40037) (ReplayFast.packedGroup 0 0xdc000400370573000dc1a7c0037))))
def a18 : List (Nat × Nat) := [(13,0x7803901ba0db06702740e4066), (27,0xf006e836c13a081), (40,0xf006d8338198070), (41,0x3c01cc0db06701c00cc056), (43,0xe406e836c19c09d04001c40cc057), (44,0x16107e03c010007d03881940b8050), (45,0x7802000fa07103281700a0021), (49,0x1ac019c07203501980c805a02b008802400a), (50,0x5d006802741160880308088042004), (51,0x1bc0af04f827413408b), (52,0x6c4358039019804e), (53,0x1600aaa170078034013a08b04402000e206e036014009e012), (54,0x4b81bc0ae050027c13406e01800bc04601e)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29840082e82002f0001000bc2474002f06d5000bc245c002f072f000bc0d1c002f0321000bc2d44002f06a3000bc11f4002f0c71000bc11ec002f07df000bc00a4002f0699000bc0bcc002f00170039c0c3400e709b10039c2e8c119d00718000801c60d3a007181a4801c607c600718206801c60d660071848e801c60daa00718397801c606ba00718350801c60a62007184f3801c60afe007182be801c60af6007182c6801c60b1e0071821d801c60e460071801f801c60d6a00718337801c608ca00718233801c60b16007182e9801c6148a0071838f801c613de007184d8801c605e6007182a8801c60a9e00718195801c600de0071848b801c6002e00718467801c617460071841a801c6114202768037c165c00df05950037c01bc00e308a30038c09d400e3086102f5401be0876006f82c7801be007e006f835a801be0cde006f8232801be15ca006f8393801be0d66006f82df801be0d4a006f8377801be0dca006f8233801be0e46006f82cc801be0b2e006f82e6801be174a006f84ee801be0306006f819a801be173e006f80b7801be0836006f821f801be1052006f841080b9200c3066f0030c119400c304670030c0d1c00c3058d0030c162c00c300610037c174c00df09ef0037c291400df098d0037c03840e3d006183378018608ca00618233801860b1a006182c58018601c60061807280186131a006182e881c7a0023040d0008c1acc0023091d0008c1b540023035d0008c004400c3000b0030c106400c30c6d048b4009e0682002782e68009e0aa2002782a78009e0656002780828009e023e0027813c8009e0276002783bc8009e0332002781798009e0906002780058009e17860027848b8009e020e002783f88009e0d3e002782b98009e064a002782b78009e004e0061802b801860b8200618304801860d3200618230801860ca60061801e8018609a20722801ec1714007b05c1001ec18fc007b0465001ec119c007b058d001ec162c007b003d0030c060c00c3015b038f4015e007e0057834f8015e0d660057835a8015e085e0057834c8015e13f206528013c0004004f09170013c1fd4004f01070013c1fc4004f056f0013c279c004f05310013c00fc004f069f0013c0d1c004f05730013c0c94004f04a50013c0584004f01830013c009c00af0723002bc00f400af06b5002bc0f8c00af0653002bc1cbc00af04e7002bc13b400af06a1002bc04e400af000b002bc04f412e9003d82e2800f60b1a003d82c5800f60b82003d84d5800f60c7e003d823381192004f043b0013c271c004f063d0013c075c0ba9001b80008006e051a001b80288006e0d3e001b81a38006e0692001b801b8006e051e001b81458006e0b0a001b82c38006e064e001b82b98006e064a001b82b78006e053e001b84a68006e04ba001b82ab8006e0aa6001b85e98006e179e001b81788006e00ae001b854b8006e0036002782848009e09ba002782948009e004e003d821a800f60d6a003d84fd800f606c2003d8220800f60df2003d8082800f602c2003d8352800f6138e003d8377800f6039e003d80ec800f60dca003d836d800f617ca003d8032800f60daa003d8397800f60ba6003d823e800f608f6003d801e80186009e006181c1801860fe200288027c20f4009f08ab0491400f6020a003d8198800f6009e003d8355800f6101e003d840c800f61022003d8331800f6066a003d848b800f60562003d8103800f60a860bc28013c0004004f001b0013c13fc004f04dd0013c1424004f05730013c1a7c004f028d0013c0a7c004f094d0013c2f4c004f056f0013c0c94004f00370013c0144004f00570013c2a5c004f04610013c0cc4004f028f0013c009c007b070d001ec1a5c007b09c3001ec2524007b0465001ec1cbc007b0b59001ec1b54007b06a5001ec2f94007b06ef001ec1b940db5002780008009e0a52002782968009e0d3e002781a48009e068e0027812e8009e179e002782a98009e0aae002781468009e00a20027801b8009e051e002781458009e064e00278013800f6007a0061823b801860bf2006181ac8018606ca006182f1801860206006183f28018602520061835280186132e0061863c801860dde006180eb80186069a0061837280186039a0061841e8018612460061840c80186115606aa801ec0004007b069f001ec0d24007b0347001ec0354007b0509001ec1a2c007b06d7001ec13fc007b04dd001ec1344007b025d001ec2f3c007b02f1001ec154c007b0557001ec0c6c007b0949001ec1e3c007b072f001ec1bd4007b00ff001ec0584007b06d5001ec271c007b0be5001ec075c007b01d9001ec1b6c007b006b001ec1b94007b063d001ec1bbc007b0ba7001ec1a94007b06bb05ac4009e00020027826e8009e0a120027834f8009e0692002781a38009e04ba002785e78009e0b12002782c18009e00ce00278013800f60d22003d81ad800f60db6003d84a4800f617ca003d836a81cba004f00010013c1a7c004f03490013c0d1c004f00d50013c1424004f068b0013c1b5c004f04dd0013c0974004f0bcf0013c154c004f05570013c0c6c004f028d0013c0144004f00370013c0a3c004f03270013c05dc004f0027001ec1b54007b0be5001ec1b6c007b06e5001ec1bbc007b06a5001ec1ea4007b05e3001ec2d54007b0161001ec2524007b09c7001ec076400d5002780008009e1086002780bb8009e0a520027827f8009e09ba002782968009e05e20027801b8009e0516002783978009e0ba60027823b8009e08f2002781b28009e0bc6002780818009e0d4a002783778009e0dca00278013800f60d56003d840c800f602c6003d8045800f6032208108013c0004004f01030013c16dc004f05f90013c11dc004f02f10013c0a3c004f028b0013c1624004f05850013c161c004f03270013c15cc004f03250013c2104004f020b0013c08e4004f02050013c31ac004f07310013c1fd4004f05dd0013c25d4004f01270013c073c004f06950013c0734004f081f0013c1fec1701) (ReplayFast.packedGroup 3 0x54f0014c20f4005300110014c1de40053011f0014c1c34005309db0014c219c0053085b0014c09e4043d000b80008002e0332000b809e8002e0d66000b82df8002e0d4a000b83778002e0dca000b836d8002e0876000b82c78002e007e000b835a8002e0cde000b82328002e15ca000b83938002e07c6000b82068002e123a000b836a8002e0e5e000b83918002e06ba000b82178002e0d3a000b81a48002e0b2a000b82a88002e122e000b83fa8002e002e000b814d8002e13ce000b802b8002e0a62000b829c8002e0a7e000b80308002e0d42000b8005800a60ef200298090800a6023e002985a6800a60e1a002984ed800a60fda00298433800a610b600298457800a61932002982e6800a6087a))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x10014c0f8c0053040d0014c1acc0053091d0014c1b540053072f0014c0d74005309e70014c14c4005306a10014c1a740053003f0014c1ad40053042f0014c163c0053043b0014c1c8c005300570014c0184005303490014c14ec005305390014c0a6c005304310014c002c005302f70014c19bc005304650014c2b94005307270014c15440053) (ReplayFast.packedGroup 0 0x53))))
def a19 : List (Nat × Nat) := [(5,0xb0839419c09003601840a004e), (8,0x1ca0ce050027411c088027013401a00b), (11,0x34e071c2200e506b83381200500110080024004), (13,0x3c01c80dd06d833813a066), (19,0xafc0f0072836c19c08e04402000fa06c03301840bc0580268128016004), (20,0x16107283801ac0ce04e81b00a004e), (30,0x7420e385c01e00e504001f40e206602d014009e030), (39,0x1a00ad04e8244116088), (43,0xe506b033809c04c), (48,0x742358955038e0e502a0134096004), (55,0x17007b03941c20de06c033813a09103601ac0a004e), (56,0x2e00e507083380d8050027013401a00a)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xf81a48003e00f2000f81808003e00fa000f80078007605ea001d8531800760ba6001d835180076003a005d8244801760a72005d829f80176122e005d802e801fe105a007f8449801fe0632007f8445801fe111a007f810f801fe048a007f813a801fe066a007f80c18173200fb0001003ec002c00fb0199003ec04f400fb06b3003ec16fc00fb06a5003ec1bbc00fb06e5003ec1b6c00fb003f003ec1ad400fb066f003ec119400fb0467003ec0f8c00fb040d003ec247400fb06d5003ec1cbc00fb058f003ec10ec00fb0723003ec0d7400fb042f003ec1a7400fb0349003ec163400fb058b003ec0ca400fb0a87003ec194c00fb0b51003ec15ec00fb057f003ec005c00fb06a3003ec2fbc00fb0c71003ec1c7c00fb0699003ec01bc136100798000801e60b7e00798352801e60dde00798372801e60db6007981a4801e60b1e007983de801e605ae00798417801e610ea00798039801e613ce0079857d8005a00e7053d0039c14ec0455005f81a38017e09e2005f82408017e0ca6005f85a881a8a001f03010007c106c001f000b0007c0664001f01430007c0504001f06b30007c16fc001f06a50007c1bbc001f06e50007c00fc001f06b50007c19bc001f04650007c119c001f058f0007c10ec001f07230007c1a74001f03470007c1634001f058b0007c1ee4001f005f0007c2224001f088b0007c2234001f086d0007c223c001f043f0007c1abc001f0bbb0007c2bd4001f05cd0007c05fc001f06ab0007c32e4001f0bb50007c12d4001f05150007c1a64001f071f0007c01c4001f052700464002e0002000b80a08002e0d66000b82df8002e0d4a000b83778002e0dca000b836d8002e007e000b835a8002e0cde000b82328002e08ce000b81f18002e081a000b848e8002e0daa000b83978002e0b1e000b821d8002e0e46000b81ae8002e085e000b834e8002e068e000b81a48002e0b1a000b82c58002e0aa2000b82188002e0016000f8007801ce0ade00738190801ce16a2007382be801ce0b0200738334801ce179e00738351801ce17de00738178801ce08fa00738638801ce09020073838f801ce0d3200738070801ce1362007382af801ce107a00738039801e600ee007983f2801e6024a007984e5801e600ea00798357801e608360079811d82e6200ef07bd003bc2f54045d0075842281ee200e700010039c1acc00e705bf0039c1a9400e706ef0039c1b9400e706db0039c103400e70c6b0039c084400e707bd0039c106c00e707e50039c049400e7084503dc400a6066e0029817b800a60b2e002982ca800a60b1a002982c5800a6044200298163800a60bd600298108800a6066a0029816280b02001f00010007c10c4001f03e30007c1034001f06b30007c2474001f06d50007c1cbc001f058f0007c10ec001f07230007c0d74001f042f0007c00fc001f06b50007c1a74001f05510007c279c001f00570007c14c4001f00610007c1a84001f00290007c1cec001f000f0039c04840ef1) (ReplayFast.packedGroup 2 0x1760852005d805c80176067e005d80de801761212070c800ec226c003b0899000ec02340d55000f80008003e0836000f80058003e0332000f809e8003e0282000f834e8003e007e000f835a8003e085e000f81ae8003e07c6000f82068003e0d66000f848e8003e0daa000f83978003e00be))
def a20 : List (Nat × Nat) := [(5,0x5841ca0e006701b00a004e), (7,0xb0839419c06c028013805c020), (14,0x17e02580ac03600a804200c), (20,0xf1072834019c0b0050024411808b), (46,0xed613a07a03b01ca0dc06702e80d604e01f00f005401a), (47,0xd625540e3815002e004), (57,0x37818e0be050027c10e01e), (58,0x4780bc02f010007c02c00e), (59,0x5d006f028013a096047021804401e)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)%2≠0 → outRef (0+i.val)/2<1750 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)%2≠0 → outRef (64+i.val)/2<1750 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 64, outRef (128+i.val)%2≠0 → outRef (128+i.val)/2<1750 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg3 : ∀ i : Fin 64, outRef (192+i.val)%2≠0 → outRef (192+i.val)/2<1750 ∧ newAt (outRef (192+i.val)/2)=(192+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg4 : ∀ i : Fin 64, outRef (256+i.val)%2≠0 → outRef (256+i.val)/2<1750 ∧ newAt (outRef (256+i.val)/2)=(256+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg5 : ∀ i : Fin 64, outRef (320+i.val)%2≠0 → outRef (320+i.val)/2<1750 ∧ newAt (outRef (320+i.val)/2)=(320+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg6 : ∀ i : Fin 64, outRef (384+i.val)%2≠0 → outRef (384+i.val)/2<1750 ∧ newAt (outRef (384+i.val)/2)=(384+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg7 : ∀ i : Fin 64, outRef (448+i.val)%2≠0 → outRef (448+i.val)/2<1750 ∧ newAt (outRef (448+i.val)/2)=(448+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg8 : ∀ i : Fin 64, outRef (512+i.val)%2≠0 → outRef (512+i.val)/2<1750 ∧ newAt (outRef (512+i.val)/2)=(512+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg9 : ∀ i : Fin 64, outRef (576+i.val)%2≠0 → outRef (576+i.val)/2<1750 ∧ newAt (outRef (576+i.val)/2)=(576+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg10 : ∀ i : Fin 64, outRef (640+i.val)%2≠0 → outRef (640+i.val)/2<1750 ∧ newAt (outRef (640+i.val)/2)=(640+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg11 : ∀ i : Fin 64, outRef (704+i.val)%2≠0 → outRef (704+i.val)/2<1750 ∧ newAt (outRef (704+i.val)/2)=(704+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg12 : ∀ i : Fin 64, outRef (768+i.val)%2≠0 → outRef (768+i.val)/2<1750 ∧ newAt (outRef (768+i.val)/2)=(768+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg13 : ∀ i : Fin 64, outRef (832+i.val)%2≠0 → outRef (832+i.val)/2<1750 ∧ newAt (outRef (832+i.val)/2)=(832+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg14 : ∀ i : Fin 64, outRef (896+i.val)%2≠0 → outRef (896+i.val)/2<1750 ∧ newAt (outRef (896+i.val)/2)=(896+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg15 : ∀ i : Fin 64, outRef (960+i.val)%2≠0 → outRef (960+i.val)/2<1750 ∧ newAt (outRef (960+i.val)/2)=(960+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg16 : ∀ i : Fin 64, outRef (1024+i.val)%2≠0 → outRef (1024+i.val)/2<1750 ∧ newAt (outRef (1024+i.val)/2)=(1024+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg17 : ∀ i : Fin 64, outRef (1088+i.val)%2≠0 → outRef (1088+i.val)/2<1750 ∧ newAt (outRef (1088+i.val)/2)=(1088+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg18 : ∀ i : Fin 64, outRef (1152+i.val)%2≠0 → outRef (1152+i.val)/2<1750 ∧ newAt (outRef (1152+i.val)/2)=(1152+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg19 : ∀ i : Fin 64, outRef (1216+i.val)%2≠0 → outRef (1216+i.val)/2<1750 ∧ newAt (outRef (1216+i.val)/2)=(1216+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg20 : ∀ i : Fin 64, outRef (1280+i.val)%2≠0 → outRef (1280+i.val)/2<1750 ∧ newAt (outRef (1280+i.val)/2)=(1280+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg21 : ∀ i : Fin 64, outRef (1344+i.val)%2≠0 → outRef (1344+i.val)/2<1750 ∧ newAt (outRef (1344+i.val)/2)=(1344+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg22 : ∀ i : Fin 64, outRef (1408+i.val)%2≠0 → outRef (1408+i.val)/2<1750 ∧ newAt (outRef (1408+i.val)/2)=(1408+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg23 : ∀ i : Fin 64, outRef (1472+i.val)%2≠0 → outRef (1472+i.val)/2<1750 ∧ newAt (outRef (1472+i.val)/2)=(1472+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg24 : ∀ i : Fin 64, outRef (1536+i.val)%2≠0 → outRef (1536+i.val)/2<1750 ∧ newAt (outRef (1536+i.val)/2)=(1536+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg25 : ∀ i : Fin 64, outRef (1600+i.val)%2≠0 → outRef (1600+i.val)/2<1750 ∧ newAt (outRef (1600+i.val)/2)=(1600+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg26 : ∀ i : Fin 64, outRef (1664+i.val)%2≠0 → outRef (1664+i.val)/2<1750 ∧ newAt (outRef (1664+i.val)/2)=(1664+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg27 : ∀ i : Fin 64, outRef (1728+i.val)%2≠0 → outRef (1728+i.val)/2<1750 ∧ newAt (outRef (1728+i.val)/2)=(1728+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg28 : ∀ i : Fin 64, outRef (1792+i.val)%2≠0 → outRef (1792+i.val)/2<1750 ∧ newAt (outRef (1792+i.val)/2)=(1792+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg29 : ∀ i : Fin 64, outRef (1856+i.val)%2≠0 → outRef (1856+i.val)/2<1750 ∧ newAt (outRef (1856+i.val)/2)=(1856+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg30 : ∀ i : Fin 64, outRef (1920+i.val)%2≠0 → outRef (1920+i.val)/2<1750 ∧ newAt (outRef (1920+i.val)/2)=(1920+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg31 : ∀ i : Fin 64, outRef (1984+i.val)%2≠0 → outRef (1984+i.val)/2<1750 ∧ newAt (outRef (1984+i.val)/2)=(1984+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg32 : ∀ i : Fin 64, outRef (2048+i.val)%2≠0 → outRef (2048+i.val)/2<1750 ∧ newAt (outRef (2048+i.val)/2)=(2048+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg33 : ∀ i : Fin 64, outRef (2112+i.val)%2≠0 → outRef (2112+i.val)/2<1750 ∧ newAt (outRef (2112+i.val)/2)=(2112+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg34 : ∀ i : Fin 64, outRef (2176+i.val)%2≠0 → outRef (2176+i.val)/2<1750 ∧ newAt (outRef (2176+i.val)/2)=(2176+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg35 : ∀ i : Fin 64, outRef (2240+i.val)%2≠0 → outRef (2240+i.val)/2<1750 ∧ newAt (outRef (2240+i.val)/2)=(2240+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg36 : ∀ i : Fin 64, outRef (2304+i.val)%2≠0 → outRef (2304+i.val)/2<1750 ∧ newAt (outRef (2304+i.val)/2)=(2304+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg37 : ∀ i : Fin 64, outRef (2368+i.val)%2≠0 → outRef (2368+i.val)/2<1750 ∧ newAt (outRef (2368+i.val)/2)=(2368+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg38 : ∀ i : Fin 64, outRef (2432+i.val)%2≠0 → outRef (2432+i.val)/2<1750 ∧ newAt (outRef (2432+i.val)/2)=(2432+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg39 : ∀ i : Fin 64, outRef (2496+i.val)%2≠0 → outRef (2496+i.val)/2<1750 ∧ newAt (outRef (2496+i.val)/2)=(2496+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg40 : ∀ i : Fin 64, outRef (2560+i.val)%2≠0 → outRef (2560+i.val)/2<1750 ∧ newAt (outRef (2560+i.val)/2)=(2560+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg41 : ∀ i : Fin 64, outRef (2624+i.val)%2≠0 → outRef (2624+i.val)/2<1750 ∧ newAt (outRef (2624+i.val)/2)=(2624+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg42 : ∀ i : Fin 64, outRef (2688+i.val)%2≠0 → outRef (2688+i.val)/2<1750 ∧ newAt (outRef (2688+i.val)/2)=(2688+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg43 : ∀ i : Fin 64, outRef (2752+i.val)%2≠0 → outRef (2752+i.val)/2<1750 ∧ newAt (outRef (2752+i.val)/2)=(2752+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg44 : ∀ i : Fin 64, outRef (2816+i.val)%2≠0 → outRef (2816+i.val)/2<1750 ∧ newAt (outRef (2816+i.val)/2)=(2816+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg45 : ∀ i : Fin 64, outRef (2880+i.val)%2≠0 → outRef (2880+i.val)/2<1750 ∧ newAt (outRef (2880+i.val)/2)=(2880+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg46 : ∀ i : Fin 64, outRef (2944+i.val)%2≠0 → outRef (2944+i.val)/2<1750 ∧ newAt (outRef (2944+i.val)/2)=(2944+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg47 : ∀ i : Fin 64, outRef (3008+i.val)%2≠0 → outRef (3008+i.val)/2<1750 ∧ newAt (outRef (3008+i.val)/2)=(3008+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg48 : ∀ i : Fin 64, outRef (3072+i.val)%2≠0 → outRef (3072+i.val)/2<1750 ∧ newAt (outRef (3072+i.val)/2)=(3072+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg49 : ∀ i : Fin 64, outRef (3136+i.val)%2≠0 → outRef (3136+i.val)/2<1750 ∧ newAt (outRef (3136+i.val)/2)=(3136+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg50 : ∀ i : Fin 64, outRef (3200+i.val)%2≠0 → outRef (3200+i.val)/2<1750 ∧ newAt (outRef (3200+i.val)/2)=(3200+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg51 : ∀ i : Fin 64, outRef (3264+i.val)%2≠0 → outRef (3264+i.val)/2<1750 ∧ newAt (outRef (3264+i.val)/2)=(3264+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg52 : ∀ i : Fin 64, outRef (3328+i.val)%2≠0 → outRef (3328+i.val)/2<1750 ∧ newAt (outRef (3328+i.val)/2)=(3328+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg53 : ∀ i : Fin 64, outRef (3392+i.val)%2≠0 → outRef (3392+i.val)/2<1750 ∧ newAt (outRef (3392+i.val)/2)=(3392+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg54 : ∀ i : Fin 64, outRef (3456+i.val)%2≠0 → outRef (3456+i.val)/2<1750 ∧ newAt (outRef (3456+i.val)/2)=(3456+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg55 : ∀ i : Fin 64, outRef (3520+i.val)%2≠0 → outRef (3520+i.val)/2<1750 ∧ newAt (outRef (3520+i.val)/2)=(3520+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg56 : ∀ i : Fin 64, outRef (3584+i.val)%2≠0 → outRef (3584+i.val)/2<1750 ∧ newAt (outRef (3584+i.val)/2)=(3584+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg57 : ∀ i : Fin 64, outRef (3648+i.val)%2≠0 → outRef (3648+i.val)/2<1750 ∧ newAt (outRef (3648+i.val)/2)=(3648+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg58 : ∀ i : Fin 64, outRef (3712+i.val)%2≠0 → outRef (3712+i.val)/2<1750 ∧ newAt (outRef (3712+i.val)/2)=(3712+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg59 : ∀ i : Fin 64, outRef (3776+i.val)%2≠0 → outRef (3776+i.val)/2<1750 ∧ newAt (outRef (3776+i.val)/2)=(3776+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg60 : ∀ i : Fin 64, outRef (3840+i.val)%2≠0 → outRef (3840+i.val)/2<1750 ∧ newAt (outRef (3840+i.val)/2)=(3840+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg61 : ∀ i : Fin 64, outRef (3904+i.val)%2≠0 → outRef (3904+i.val)/2<1750 ∧ newAt (outRef (3904+i.val)/2)=(3904+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg62 : ∀ i : Fin 64, outRef (3968+i.val)%2≠0 → outRef (3968+i.val)/2<1750 ∧ newAt (outRef (3968+i.val)/2)=(3968+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg63 : ∀ i : Fin 54, outRef (4032+i.val)%2≠0 → outRef (4032+i.val)/2<1750 ∧ newAt (outRef (4032+i.val)/2)=(4032+i.val) := by
  unfold outRef
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.c6OutRefBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<4086) : outRef i%2≠0 → outRef i/2<1750 ∧ newAt (outRef i/2)=i := by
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
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<4086 → wantedMask (newAt (0+i.val))=get4 s21 (0+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<4086 → wantedMask (newAt (64+i.val))=get4 s21 (64+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<4086 → wantedMask (newAt (128+i.val))=get4 s21 (128+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<4086 → wantedMask (newAt (192+i.val))=get4 s21 (192+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<4086 → wantedMask (newAt (256+i.val))=get4 s21 (256+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<4086 → wantedMask (newAt (320+i.val))=get4 s21 (320+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<4086 → wantedMask (newAt (384+i.val))=get4 s21 (384+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<4086 → wantedMask (newAt (448+i.val))=get4 s21 (448+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<4086 → wantedMask (newAt (512+i.val))=get4 s21 (512+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<4086 → wantedMask (newAt (576+i.val))=get4 s21 (576+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<4086 → wantedMask (newAt (640+i.val))=get4 s21 (640+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<4086 → wantedMask (newAt (704+i.val))=get4 s21 (704+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<4086 → wantedMask (newAt (768+i.val))=get4 s21 (768+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<4086 → wantedMask (newAt (832+i.val))=get4 s21 (832+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<4086 → wantedMask (newAt (896+i.val))=get4 s21 (896+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<4086 → wantedMask (newAt (960+i.val))=get4 s21 (960+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<4086 → wantedMask (newAt (1024+i.val))=get4 s21 (1024+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 64, newAt (1088+i.val)<4086 → wantedMask (newAt (1088+i.val))=get4 s21 (1088+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg18 : ∀ i : Fin 64, newAt (1152+i.val)<4086 → wantedMask (newAt (1152+i.val))=get4 s21 (1152+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg19 : ∀ i : Fin 64, newAt (1216+i.val)<4086 → wantedMask (newAt (1216+i.val))=get4 s21 (1216+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg20 : ∀ i : Fin 64, newAt (1280+i.val)<4086 → wantedMask (newAt (1280+i.val))=get4 s21 (1280+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg21 : ∀ i : Fin 64, newAt (1344+i.val)<4086 → wantedMask (newAt (1344+i.val))=get4 s21 (1344+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg22 : ∀ i : Fin 64, newAt (1408+i.val)<4086 → wantedMask (newAt (1408+i.val))=get4 s21 (1408+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg23 : ∀ i : Fin 64, newAt (1472+i.val)<4086 → wantedMask (newAt (1472+i.val))=get4 s21 (1472+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg24 : ∀ i : Fin 64, newAt (1536+i.val)<4086 → wantedMask (newAt (1536+i.val))=get4 s21 (1536+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg25 : ∀ i : Fin 64, newAt (1600+i.val)<4086 → wantedMask (newAt (1600+i.val))=get4 s21 (1600+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg26 : ∀ i : Fin 64, newAt (1664+i.val)<4086 → wantedMask (newAt (1664+i.val))=get4 s21 (1664+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg27 : ∀ i : Fin 22, newAt (1728+i.val)<4086 → wantedMask (newAt (1728+i.val))=get4 s21 (1728+i.val) := by
  unfold wantedMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6MidBank).1, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.c6BankIds, Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.c6SharedCatalogue]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1750) : newAt i<4086 → wantedMask (newAt i)=get4 s21 i := by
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
    · by_cases he21_24 : i<1536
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro f h i hi e
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi e
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
