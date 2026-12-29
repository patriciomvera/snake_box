import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2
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
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0x26f427a26f01f907ec223062c1cf24c01ce24a81cb24a490c4bc12ca0c6059b0ca031e4b242a815f02af0aac23109cc68009c427019f467c09bc57b07cc1c216f41c006f85b806f058c0a381ea0dcc268099c36b09900300bdc2ef0bb82ed0968258095c2550950253087c216068819f else 0x4c112d20d803643344c7f0dfcc81333cc7c4bac2830a04cca33241d7074cc7a31e01d231d4c744d0532c4c893144bd92e44ced32b4c852f5198c9aa19a46671a186894ca85a424c458216445944b604c62cd12ff4bcd2cd24543440d3c3494c3d2cc0b189010b382cb0bec27e270427d) else (if page < 3 then 0x2c4cb102bb8ae92bacafc3584aec2bf4d5e2becd603ae52c22790a3f28e4a4733f0a382918cfa2914cf93adc9a032f4cbc4d513474d0932e4c913054be12e64b4c84f216885121407a220a881e3548d4f1cf873633d473b37c8cf319686531960dcc32d842812f84ba3514ce64cb5323 else 0x18d85b043250c243050b411a846b11c446d0d9905240c0fdf3f94fe03f74fdc4d993634d7d3574d193324c252fc4b5cc59316135e4d293454ce53314c212fb4b58c433108c4130c0c3430bcc3337dcc353af13494c992e82f2cbc92f20dd537512c32cf8b694d713554cbd2d43618b17)) else (if page < 6 then (if page < 5 then 0x47b92843d70f4147511d749ccf0e3b492533b18ec3467523e3aa917d488511c447911a4930e04380d10d48e0ded362507e41d521234e0d6c416cd6b481cce0336cc97307cc253080baa2ec4b562d5ca28288103b2618990261c8011fac7e81f990c71c5071319d90f043b90ec43ac63b else 0x108c41a10404060fdc3d30ef43ab05c817e0518137047010e03d00ba4800c733e70f983e20f6a3d1cf3d3c84ed93b28eb139b8e223838dfb37a4ddb364cd0231a0c4f30d8bdc2f14b6a2ca8a4823e486a20b473f1a3865b172059713003850c0422b3e44f904ab8f7f3df8f7d47a11e7) else (if page < 7 then 0x2928a192854a0c2814a0128989ec27809d9273c97825c498e257c958254094824f07d71f487c91f107be200c7af1e9079b1e5478b1e107741da87061c046f71bc86ed1c646d41b3c6c51ae069a18a4623186863e181c5fc17705d0150852f148c51714284f8117c455113844511f842d else (if page < 8 then 0x9d0269099825b096425607441c307041b606981a403e80c3029939d4e6d39a4e593953dacf4b3cc4f2e3bc0eeb3b88e8d3e28f7836c4f0034d0d3034a8d23346cd3c3428c143040c062ffcbf73090be62f80b9d2e50b892ebcb742db4b4e2d18b3c2a88a9e2a50a8e2a14ace297ca55 else 0x4531146451514442710193f08f253ae89c5335ceb83ad8c8f3238ea124d0e8539f8ebb3a8ce7d1a28cd61710c8c1714dcd322459636b0d9e36705661548df91544dd637385503674d9b0c002ff33dc2fe33b82fd3338ccd08e822a32e8c7b31e413d33e0cef32eccaf13b44de1374276)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x2c5418032c0ea2204427808fc02a492905d029d19247011bf16f8718060911d02fc856322c28f010cc54357cd4e4a691562f2927a4520bb02ea102a4399155455115300050f948b10f849fd0f749f50d2433d20b42e9265498926049b9261497d03f48d4fef3fb1205480d236485d211 else 0x264938f250499428b138e4e3538c4e2d38a3dc0f6037c0d03338cc282d88a2e39e8d994e512403508ca330f434a46e924241f0fa61614209081c2e848402a601ec21b0d4448d12a832142f4c55316848f0d390bb07d88453a50dba4a6cdc135551fa422109106ac3582c289172bfcbba) else (if page < 12 then 0xb40d493288b5c003888213440980254090022c014247491b19d467419c867019b41f516b05aa0b882e40b842e00b7820306601961c6c71a18fc0080090f233c88f243a58e9720188053e5cf864e88dc83700dc937bd39c32b539732b8ce24e60bb24e4cbb430993922b493912b51390 else 0x441506843fd1cf445d1d14ae51e344612b120fca3628bc4ae28d4a4328cc64d267099b26749972668e6930a4e6a12c04ac12c9120477d12d47691c12034af80b3084920e071d3e382942128d7c28e828a0a34cc80c688540c103471c492283708d443c1c7520ae8dbb0c7d15849a514e)) else (if page < 15 then (if page < 14 then 0x45ed1c847390dc41c10722c9d07445e11971c90861218886321a0c662190b1f2f4cc481d8d10447251c24661199441919a47850d4435506641ad12c44b8e67445912f470d1f130b081739ad13547111f44abd2b0334ca341cb464f2d8cb671940814194464a2b60ad92b748122b59102 else 0x1cf429545242bd40a52473c4c2a046e472b0af872a0b092140b043230d049542ba0b124544ce533c404f0c90291409cf7a0b50ff719a03201ad8a4033fc28c2b6c8483b042500a84494125c49612243030c283090ad43540c940d343691c7436cb5d1ca472e1cc0c4d28a5175436517a) else (if page < 16 then 0x16650401930cb8352083b20f01da190d06709b86452d78d3b178057a21dc327212c3300a8cdff1d31069129849d12943573d583550f0c3593e3086f33d8f0221d0c2d359435c0c0846f0c3829f1c1044810103d71ce074b4914fa119acd410a483052b982cf4868c001cbc2b31260722 else (if page < 17 then 0x451c32f3e2cd3f2edd24e3c04ead373c865499cdec2010dda2ee42c008cceff39b009d00d5150263c315261423c15d8a2743a91523fd0577453514f11e8ff53140dca0ca859c3a4825f1958ff3190833130ecbac08981c506c81eb0cf81d821641dd3f4c84e06b0ff2438d0b206b831d else 0x4e8c03d32c89d32bdc33b2bbc37b0f487ed1fb85784e645792b94f451b8035630ac35319fcd4715f50fa479086945fc35e320d0fe39807322ca098c019030c01b804201940440c8925e35002f13fc4c1e49a0ae72bc099809b114a3ce51573de4ca00cf4339452d0e4)))))
  (v >>> (14*(i%64))) &&& 16383
def outRef (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 1 then 0x31203fc0ff814d02aa0024053805b01a6011400b800100ea01fc18681f100de00d401d80bf018e01341b480e300ce00440c080e50036034409380a3000a03a40b08085002a0144081807d00c20124006815103d6011c144805303da003c017827f014a0cac040804300c6008c012821b0096083404f802d else (if page < 2 then 0x20201dc066817100f201c404680bd015e032409280e702b202ac05a80730182081c13081b706b6026c08d800b019603d40108059002603ac08b812b022a095c05680b1053a046400e81dd0082047c100806b0062006404c813f00ca00f400180d50126001c0278027011200cc00f8039016609a402e80f7 else 0x18600ac1228087058a00a40b5818d))
  (v >>> (15*(i%64))) &&& 32767
def newAt (i : Nat) : Nat :=
  let page := i/64
  let v : Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then 0xc8018022007b01f803301c007a00bc0880150088009c04f001c017022004100e00640220088004001a012402a000c01600480360020057022004e00b4044022002e011805300340000218082012000500180650114059008c05200d401b018c026003801501a003a012801f0134034 else 0xf80880220088010006602200880220088018801e01d002400a008802200880220088022004c00dc022022007d019c07600ac088021c06f00b007802200880220071010c05c01dc05d01c808800e400b0080088000408801a80510220088012c08802200790220047021001c0220009) else (if page < 3 then 0x22008802200880220088022007c022008802040880220088022001d02200880220073022003b0220014022003c02200880220088022008801400880220088022008802200880220088018008800840750220088015808801a405a018405f0220088022008802200880220088006407f else 0xf4088022008802200880220030022000f004c08802200880220088022005802200880220088022008802200880220088022008802200880220088022008801b00880220088022008802200880220088022008802200880220088022008802200880220080022003f02200880220025)) else (if page < 6 then (if page < 5 then 0x30088022008802200880220088022008802200420220088022006d022008802200880178088022008802200880220088022008502200880220088022008802200880220088022008802200880220088022008802200880010088022008802200880220002022008801b80880220055 else 0x22008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220083022008802200880220088022008802200880220088022008802200880220088022005b0220088022008802200880220088022001102200880220088) else (if page < 7 then 0x2200880220088022008802200880220088022002902200880220088022008801ac0880220088022008802200880220088022008802200880220088022008802200880220088022008800280880220088022008802200880220088022008802200880220031022008802200880220088 else (if page < 8 then 0x2200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088 else 0x2200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088)))) else (if page < 13 then (if page < 11 then (if page < 10 then 0x2200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088 else 0x2200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088) else (if page < 12 then 0x2200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088 else 0x2200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088)) else (if page < 15 then (if page < 14 then 0x2200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088 else 0x2200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088) else (if page < 16 then 0x2200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088 else (if page < 17 then 0x2200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088 else 0x88022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088022008802200880220088)))))
  (v >>> (14*(i%64))) &&& 16383
def seedCode (i : Nat) : Nat :=
  let page := i/64
  let pair : Nat × Nat := (if page < 9 then (if page < 4 then (if page < 2 then (if page < 1 then (0x6b01780b4057780b405600bec05e02d015ca015003801800a404c0240044a015006801c00c00520240047202901380264c0a603300d8050027011001b380bc04e007ce037017809f7017809c00f9c05e029013de029013801f701780a404fa80b40520258f84763e1118f02780bc02000f806802c00e8f02780bc03e010007c0340168f02780bc03e010007c03400e8f02780bc03e010007c02c00e8e84463809c01e008003a01a00a00323809c02e00f004001d00d00523809c02e00f004001d00d00323809c02e00f004001d00a00323409a02d00e803c01b009002ad807c03600bb603b00e806ed807403600bec03a01b005db00f8074037d807c03a01bf807403600b8c02600b0038010006402c0148c02600b0038010006402c008ae03700b801eb80dc03e017ae01f00b801eb806402e007ae01f00c805fe01900b801f500e806402b100480140060020008803801910048014006002000880380113c05e01f007cf00f803c0177807c01e00bbc03e011007de011007802e1808c02600b002000d0050012680b403a00d9a02d00880366807402200db403a011006cd01680340173403a00d005da01d006802e6804401a00bb402200d005f402200d005c9014806401324052011004d2019004801e48044012007,0xeb70e890e5c0e2f0dcb0d670d3a0cd60ca80c7a0c4d0c1f0bf20bc50b980b820b6c0b080aa40a4009dc09c6096208fe089a083607d207a407760748071b06ed06c00694063005cc059e05700542051404e604ba048d042903c503970369033c030f02e2027e0250022201f401c70199016b013e011000e300b70089005b002e0000) else (0xa7847e9e111a701b80bc050027812808c00ea703380dc05e028013c09400ecf02f813c0979e04f025811f3c0a204f007e7814409e047cf028813c0974409e04b023d2c237ac09a04b005cf026812c017ac09e04d025db02781340978e04f023801f1c092047003e3819c092047c702b812408f3c092047003e7027812408f5c09e049023d0427741097d0425b41094d0423b4108ccec26f3b097cec25b3b08ece817403e01e00ec06402a00d4e817407a01f00f00760320154e817407a01f00f007603200d4e817407a01f00f007602a00d7b01d80ac037ec07e03b00dcdc25f3605b01d807c03801b80c802dc80dc0660279a02d00e803c01c00d4048014ea0350128057a80d4066015998456640b203900d8068033011004bb01b80d40672f08fcbc23b2f088cb815c06e01f00c005e02a0134b815c06e01800bc0540260074b815c06e01f00c005e02a0074b815c06e01f00c005e0260074b42532d088cb015803c01800b40540240064b015806c01e00c005a02a0124b015806c01e00c005a02a0064b015806c01e00c005a0240066d01680ac01bac05e02b005eb01d80bc057d80bc05600b,0xd3c0d260d100cac0c480c190bea0bbb0b8c0b5d0b2f0b190aeb0abd0a8f0a610a320a0309d409a509770949091b090508ef08d908c308ad08970881086b0855083f07db0777071306af06810653063d05d905ac0548051a04ec04d604720445042f04190403039f033b02d70273025d024701e3017f011b00b70089005b002d0000)) else (if page < 3 then (0x2e00f004001c40dc06c02800c2e00f004001c40dc06802800c3f81bc09e02fde06702780bf781ac09e02ffe06f03580bff81bc0d604fe206f02780bff81c40de02fe206f033813f881bc0d602fe206f035813ff81c40de06bb68436d80ec03801b40d406402600b3e81b409a02de206d02680b7e81c40da02dfa0710368137681ac09a02dfa06d03580b7e81b40d604de206d03580b7881b40d604dfa07103681afc81a4092029f20690338127881a40ce049b0853ec2141b084eec212fb084b6c211fb08476c2119b08446c00e003081780b80580280082c00e004001840bc05c02c0082c00e004001840bc0580280082c00e004001840b80580280082bc0de03f017c0b4056027007bf81840be01fc205f027807ff81840be04fc205f02d813fe81840ba01dc205d0268077e81840ba04dc205d02d8077e81840ba05bc205d02d8137c81840b2019c20590248067081640ae019f206102c815f081640ae049a803400e00510270130090010e206102880470814409e011e2061028813f0814409e04da784be9e12d,0xc460be20b7e0b500b220af40ac60a980a6a0a3c0a0e09e009b20984096e090a08dc08ae08800852082407f607c8079a076c073e071006e206b4069e06880672065c06460630061a060405ee058a052604c2045e03fa03cc039e03700342031402e602b8028a025c022e020001d201a40176014800e400b60088005a002c00160000) else (0x1b00b8050026412808800c6b0278130097049021802dae0b704f825f5c13e09904bdb827c132097b504e826412ba00a004882381180880086802c012208e0460220021a00b0050024411c08c0086802c014009104702200219c0ae048023c11408600767827c12208fcd056824411b620a9048822724152099044e482a4122089c904c8244113520990488226fe17dbf85c6fe161bf853efe13bbf84befe11fbf8476fe111bf03f810007f03d01b80bc03ebf03f810007f03b01b80bc03ebe8586fa141be84eefa135be84befa11fbe8476fa111be03f010007d03d01d00b803cbe03f010007d03d01b00b803cbe03f010007d03a01b00b803cfe07b02d80eff81ec0d603bfa07b02d80efe81ec0d603bfa07b035816ff81f40f603bfe07d03d81aef2141bc84b6f2119bc03e010007903b01d00d0038bc03e010007903b01d00b0038bc03e010007903b01a00b0038fe077033815fc81dc0ce057ba8436e80f403c01d40e406402a00d3e81e40ea035b88586e214fb884bee2111b803c010007103701b00d0050b803c010007103701b00d0030,0xc9d0c470bf10bc20b930b640b350adf0a890a3309dd09870958092908fa08cb089c086d083e0828081207fc07e607d007ba07a4078e0778071406b0069a0684066e06580642062c06160600059c053804d404a60478044a041c03ee03c00392037c0366035002ec0288022401f601c801b2014e0120010a00f400de00c800640000))) else (if page < 6 then (if page < 5 then (0x1fe0fd07d82effc1fa0fb06dc001f20f607a0360170078fe07b83c81cc0d605b01dbfc1ee0d705bff83e41ee0b7ff07c83dc1af0007883b81d80d005801c3f81e00ef075039815c06eff07883bc19ff80f007683a81c80cc0367e03b41d40e406602b00d9fa0ed06682b7f41e20ed066fc03c01d20e607203200d1e20e906482a7e41e20e9064ff837c19e09fff06f836c13fbe0db067827ffc1be0db067fe03801ba0da06a02700b9f80e006e835019809c02e7e83741b609dfd06e836c19bf40de06e036c19409a02d7803801a20cc06402400a1e20d106782474419e0c9048f8834419e0c9ee06f034019e0ca047013bbc19e08f027f7833c18e08fcf065823c09fde0cf065831fb01b80d0066832811804cdb067832c097ae0cf063811ef81780bb05902a813403afa05f02f01760b205500ebe81780bb05902a813403abe05c02dc1640a604b00dbd817c0b805b82c814c036bc05c02d41640a404a00d3d01700b50590290128034ec05e02c015a0aa05200b3b01780ad055029011802ced05e82b411b700b005482981480880147402e01600a90530290051d00b005482981480880146f02f814009f04d025803dbc0be050027c13408e00f6f02f814009f04b023803dbc0be04f826812c08e00f6f827c136097dc05e028013a09a0460073701780a004e825011801cba04f0270136092045006b6c17609f04ded82ec13a09bdb04f82741377609f04e826f601700a004c8258128018,0x10c9109a106b10140fbe0f8f0f600f310eda0e840e550dff0da90d7a0d4b0cf50cc60c970c680c390c0a0bdb0b850b2f0b000ad10a7b0a2509f609c709980942091308e408b508860830080107d2077c072606d0067a062405ce0578052204cc049d044703f1039b034502ef02990243021401be0168011200e300b4008500560000) else (0x2e814609001d0042d814609001b0042b81460900170042b01460900160042a014609001400428c13c09000f00428c13809000e00428c13009000c0043f014607c002ea828c00b9c0a30270016e814603a002d7028c05c005ac05180b000b4609e00f00168c120010002f1c18dc7023404103fe07ffd03efd81efdc0efea075f1038f781bfb40dbd2069e1030ef817f740bbb605bd902ceb815f440a39a04dbf01fde80f6ec07772039b701bda80d6c40635a02da3011d080867c03f3a01d9b00dcc80665c02f2a01591008c7803e3401b120098003fc1f40ee06f02f80fd0007f83d81dc0de05f01fbfc1f60f7077c001fa0fa07a037017807c8003f41f40ec06e02f00f90007e83d01d80dc05e01f3fc1f60db05dfe83ec1b60bb,0x8d6089a085e082207e607aa076e073206f606c706a506760647061805e905ba058b0575055f05490534051f050a04f504e004cb04b604a1048c04770462044d04380423040e03f903e403cf03ba03a50390037b03660351033c0327031202fd02e802d302be02a90294027f026a0255024001e901920163010c00b5005e002f0000)) else (if page < 7 then (0xb4057028c06802efe056028c0fc02cfc056028c0f802cac05181cc059e00ac05181c0059580a303280b3541580a30166702b014604e0165d02b014603a0165b02b01460360165702b014602e01654028c0e6028f0054028c0e0028d5054028c0519c0a80518138051740a805180e80516c0a805180d80515c0a805180b8051580a805180b0051fc0a304f01f803df80a304f01f003d4609e039807bc014609e038007a8c13c06500f6a828c13c01ea304f015403d9c0a304f013803d740a304f00e803d6c0a304f00d803d680a304f00d003d5c0a304f00b803d580a304f00b003d500a304f00a003dfc0a304e01f8039f80a304e01f00394609c0398073c014609c03800728c13806500e6a828c13801cba051827007401cb6051827006c01cae051827005c01cac051827005801ca304f027003c01cfc05182600f8018a304c01cc0314609803280635414609800c5d028c13003a00c57028c13002e00c51827813001e00c51827013001c00c5d028c074013ae05180b8027580a3016004ea0146028009d1827803c013a304e0070027f80a304801f0021460900398043c014609003800428c1200650086a828c120010ce051824009c010,0xdc80d8c0d500d140ce50ca90c7a0c4b0c0f0bd30b970b5b0b2c0af00ac10a850a490a0d09d109950959091d08ee08b208830854082507e907ad0771073506f906bd06810645060905da059e056f0540050404c8048c0450041403d803a9037a034b030f02d30297025b022c01fd01ce019f01700141010500d6009a006b003c0000) else (if page < 8 then (0x5601b005d600f005ec01e00b9600d005d600d005ec01a00b8e027003c700b801e700b801e3803c00f1c0120079c0120079400b5002e8017811bbf621ac7581a7739197f2f192ff81f80a303f01f3f01f00a303e01e3f814607e039fe028c0f8073fe078028c0fc070fc078028c0f8070f005181cc0e1f80a303e0197f81aa0a303f7e035414607cfc05181f00abe00d505181c3f819c0a303f013bf019c0a303e013b3814607302778033814607002767028c0ca04ed5067028c09d9c0a302a813bf81740a303f00ebf01740a303e00eae814607301d7802e814607001d5d028c0ca03ad505d028c075740a302a80eb381740a302700ebf016c0a303e00dad814607301b5b028c0ca036d505b028c06d9c0b6051813806d740b605180e806dfc0b405181f8069e00b405181c0069740b405180e8069fc0ae05181f805df80ae05181f005d5c0a303980bbc015c0a303800bab81460650176a82b814602eba057028c07402eb6057028c06c02e,0xb630b430b230b040ae30ac30aa40a830a620a420a210a0009e009cd09bb09aa0992097a0962094a093208f608ba088b085c082007e407b507860757072806f906ca068e0652062305e705b80589055a051e04e204b304770448041903ea03ae03720343031402e502a9026d023101f501b9017d0141011200d600a70078003c0000) else (0x1660a3ab051d3828e9414746093a3045d1821fa81cfd81bc0d7b40d602bda06b025fb03681af781b40d7dc0ce047de067023f7037819f4819c04fd40cbb40cbcc0d7cc0cfac0cb6c09601bf605b025d7023805fb815c08f640ae017ee05902bd902b811ea8057a8156e8156c81579804ed804f9816eb804f9815ed815ea804ed8156b81576813401b7409a00dda05d026d102680376814409b3409600dda04d025dd026812e940ca035016809804b00569024802748164093a4092047b2049023cd002e5026d5026e5024cd024ec0277009d40272c03600b,0x6bd06a80693067e06690654063f062a061605f505d405b3059205710550052f050e04ed04d904c504b1049d0489046804470426040503e403c303a2038e037a03660352033e032a0316030202ee02da02c602b2029e027d025c023b021a01f901d801b70196013f011e00fd00dc00bb00a70093007f006b00570045003300210000))))) else (if page < 13 then (if page < 11 then (if page < 10 then (0xb802000e206e03280c362035000bc70278127f81bc0cfc609701b80d602f016807e5806c01e00c005a024005d602280d804a01e00c005a02a00d003801800be381c80c805a02a013002400700271c1ae0cfdf067823fc00be00ed07503901980ac8003c41dc0e806802c2000f107603a01a00b0fe04001fc0dc06102f015c0a003e010005f541780a004e8268039a70ce6005df06b827f8010006102f01700a0030010004400b6004001840bc05c02800833815c08f1002800c004001100700325c0ae03901b80c803e01d80dc06002f011004801c004bf03f810007f03d01d809e03ee3819c09fc702b813fa01c5c1d40e6afc0a3bc03e010007903b0194071fc0fc07d83c81d40daec05e02c015a0a3f606a82f81700a301b6a82f81700a304b00dbb01600ad0550290119f40be05d82c815409af3051f5828f9c147ca0a3fb06d826fec1b60cbdf06d826fec1be0dbdd06d826fec1ba0dbf706b825f5c18e097df06b831f5412bea0d5dd06aec83576c1afb60d5d706af6833411bda0d1066f48324113920c7044f4832418fa20c9063ea8337541939a0c9,0xccc0c820c5d0c3a0c190bc20b6b0ad40a630a400a1e0a0d09c4097a093008a6085d0838081607990742072106ca061805b40591056e053c052404cd0484044803ff03b6036d0324030f02fa02e502d002ae028c026a02480226020401e201c0019e01890174015f014a01350120010b00e900c700a500830061003f002a00150000) else (0x17e8ba20a80145fa2e9dfa05602a0058028bf00a80145fa2e882b00597e0ba3748b57740b536a0b03698affda41fc0fc03f01f3b583e00f1bb01b405ad880d4067015009da6819804cc900ba01d62005a00d2fc02b0059c58dda0e40326c434d83500a99c8c93c606771809da68098048be03f010007d03d01540792e03700f806002f013003a000f107703a01c80d406782c3c41c80d4068833f901a80d106782476c19e0cb064021b5013809804a8248029900a804c022410c008c804c02401120860046602b013808d0450033901a80cc06447007802000e804c0197e07f02000fe06403081640ae054027813007c0220024500a803901a0054013fc08003f81e80bc04f01f00ec06002f016803a3809c02e00f005a02000e80680236007002000c205e02e013c0400119e04001840bc05702800f804001f00c803bd817c0b805b829812d7e04001fc0f407602b80fafc08003f81cc0bc03eb002000fa06102f013c04001d008f802b810007103701b00a003e01800bc05400ede05f028013e09a04b4600ae03801a808003a0190047f038010007f03d01b80c205e02e016007c020d34065d34055e7c0ea0736ee36281680adbc0be04f8003fc1f40ee06f02fbc81be0d4067827c125fe0f206f835019e0928802400a0030014808002200e003cb815c06702380f806002f0075c01e007103701940a00309b01cc07c03801b809be010007903b01c40dc05802480e00617e07f02000fe06e02b813c07c037,0x110110cf10b710781053102110090ff10fd90fc10fa90f6a0f450f200ee10ebc0e970e720e4d0e1b0de90dd10dbb0da50d800d290cd20c6e0c320bf60bba0b710b280adf0a960a670a1d096b0921088a081907a8071e06d5067e063405c3052c04e3047f03e803d003b803930361034002f602ad026401f3018f013800ee00710000)) else (if page < 12 then (0x9601ac09a03c01800bc05a00cde051027e9c3398130091b101680a301a7203501980c8022009002800c004a581c80d4066032008a3607202d01580a8012af81900a804c0240012a206402a01300900049381900a804c02400121a06402a01300900048d808802400a0030012c20e603b01b80d0067023009a5e0e603b01b80d0067023009afe0da03d01780b805b025006afa0da03d01780b805b025006ac20da03d01780b805b025006a760da03d01780b805b025006a3a0da03d01780b805b025006b5819007603401780b0057028012408c0160045841ac07602f01600ae04600b5041ac07602f01600ae04600b5c419806c02e014009a04a0065f419806c02e014009a04a00658419806c02e014009a04a00653c19806c02e014009a04a0064bc19806c02e014009a04a00658419006802c014009204600458410c046013005801c008003cbc10c046013005801c008003daa2c082700396a0afe09c00e5a82bf82600316a81240900450218024010005001800960012408a043004801400600276a3a083c80e5da0e7e0f203974307901cba11c5c1d40e6035019ba003a81cc06a0335d22d4827803d740b4e09e00f76b07f01fbb583f00f9da8e87bb8d8a0d602b6ee06d03580b4056dd80d602b6ee36283680b5bb0d8ba70ce60c802469c32fe9a06401234e19cc19804cd34673c9462105b00db25188f2402d806d928c420ba01d648310e222fc82b805d888bf788015c02ec405f9,0x10c81064104310110fdf0f700f260edc0e920e480dfe0db40d6a0d060ca20c3e0bda0b760b120aae0a1709b3094f08eb0887082307bf075b06f70693062f05fd05cb0599051904b30481044f042a03de039f036d033b031602f102d902a702680243021101f901c701af018a01580140010e00f600d1009f00870055003d00180000) else (0x5e82ec13b4209d048d0827c13b7e0bb05bdf82ec13ffe0bf05bc041fe0fdff05f82effc17e09f8083fc1e34004000f80780380180083e80f405b880bc05b880b4023e80ec05b7007802000fa071037014005bc406202de4052019e406e029e406a029f2039014e202f014f101880a6040f2061fa03d01dc081f40c3880bc02384042011e2031008c0017c0bc05c02c01410105cdc8286f4173720b1c202100ff6b0bf03f80ec06e030817805f5806c02e014009a04a01e00c005a02a0065800fa06102e016c0a004f0107801c40d806102f01700a004f01780823c09e02f016c09e02f010007c03bfe0fa078837819e0be03f5c02d813c07802f010007c03a00e00658010006102e016c0a004f01071c19e04fe820ea06a833c14609103901b409a02d88014005202000880380191002800bc0400110070033c81aa0cf027013409774023c09e02f008804001a00b003ac007103081780b80500105c02800c005a01d00d004401d2e01d80bc05a0260076e027413409404600738e0f206a833c197bb00b4056be051027c001e20ee07603901a80cf05801c2e8027804401e8e016c09603c0100074019bb00ab1e02f00f804001f00b003ba01c5c147bb8d8a0da06b6b03381900a3,0xe3f0e1d0dfb0dd90db70d950d730d500d2e0d0c0ce90c920c710c510c310c110bad0b8c0b6c0b4c0b2c0b0b0aeb0aca0aa80a870a650a450a240a0309b909a3098e09790964094308dd085307ef0772070106ab062f05cb05a8052804d1047a043103be0367030502bb02720235021001ef017e014c00f500dd00860061002f0000))) else (if page < 15 then (if page < 14 then (0x7c82e4153f20b905afc82e416ff20b904cd882a4123620ad048c080c7c4162091f105882a7c41620adc202100ee2021e4043e8086040430203ffc043f80c7f01cfe03de806782f817a0a301700a003d7a0b504ede82ec16b7a0b1bd05a82b6f41760adfd05e8277f417a0adfd05e82ee8413a099a104f826684132091a104f8246c41437a0a1810388186fc16e09fbf050df82c6fc17bfc07e03bfe03f00fc081fc0c301050c041630105ec041f20f18083f41e39e0cb027812fd01a80b7d01a8077901a8067901b80d6f00f804001f40f207602c00d7901b8067f01b807fc80e403384042019fc06e02ffc07602ffe03f017fe02f00ff101880bef415a09d,0x7f707d507b30791076f074d072b071606f406d206b0068f067c066906560641062c0619060605f305e0057d055b05390524050204e004be049c047a04580436041403f203dd03c803a60384036f035a03450324030302e102cb02b5029f027c0259022a020a01ea01ca01aa01460126010600e500c400a400840063004300220000) else (0x17c07e02000fa07302e0076780bc05c01d808003e01d0070033f41e20ad051f1707f03f01e40ea07301c80cc05c027813405e01d0065e02c015a0aa0520233fc1f40f807903c41cc0de06b033e000ff07883a81d00e406d835019e0cc03844009e04d017808002200c8003e41e20ee072035019e0c905876b07f01d80dc061027813405e01de82101079033c0d8067030813c09a02f00e8033b584041e2067030813c09a02f00ef412fc03c819e0b104881c80dc06102e013c09a02f01000338e0cf064e781c40dc06c030817009e04d01780800193c06702f014009e04a01800bc04001f00d003bb5992025c0d705902980dc030017809804400ec900b901b00a3b585f81fc076037018409e02fe8217007903c010007203701a00a0030da06b0350147b101a804e026ea815809b60012408a043013c02401100780123c09e02f00bc04001f00d003a400d806102e016c0a004f026808002200e00678833c1400910470233a083c41aa0bc05681f32404b017a09d03600c005e00cd505d027813608ac9013a05d00c805e02d00d6480b0827413606e02f00bc05a022010005801daa0a304600b0039d041aa0a304e81b409a02de820d505e02b41540a40368137601700a004d02500bc0400110070033c41de0d5067828c0fa06c03081700b603c017d800e206102e016c0a004f0107883b81d40e807203401980b005601b36017005e02d010007403400c005c400a004f017808002200c8003f81e40d403f81c809e03001680740230007f03c814004f01800b403a0118003f81f80f2050013c06002d00e80463805c016807402801188014005202000c804401d1002800b403a0110074400a0030016807402200e8e02700b803b010007c03a00c9702b80dc06b01f00bc05a00e8002f00f8078038018008003e01a00747007602000e806800b720b504cdc82dc16b720b704cea828c069e80b403be80ec03bf407a01d8101ef602e415a0aa05200b2c415a0a9b90548266e416e0a9,0x16b5165e15ee15bf150b14c2145213c7137012ff128c11f2117f10be109b10110f7a0ee00eae0e480dc80d990d670d450cd20c6e0bd70b8e0b420adc0aa00a4709ad0971091808b20836079f073b06be064f05f8056d04fc047e043403dd0393033c02d8027401f701ad018b016901470125010500e500c400af0066004400220000)) else (if page < 16 then (0x23005802480a404001900b79035019e0be04f825812409104769a04e01840b202200cf1c0ae049d34061028813f800e206102f01600a003e01e00e0060020e004001840bc05802800f807803801800838e057003d801c006102b814009a02000e80677819e0be04f82681236105d028c13805c028013c09a02000e806801760030815c09e04d00e8067681ac0a301a69b06a033814604eb500de06782dc14009f04d0078031bb0027e40e406b033c0ac04d0117a02f01700b604a01f008003e01a0077690b003f81f808103081700b605002780823c05e02d80ec04001f0075840d805c02781340600200088032f80fc04001f40e606c02e5d007f83781b60cf04e824404401ead0518274123fc0e2061027813405e020008f1030813c09a02f010007c0230007102e813c09a02f0100046000e206e035814009a03e01d80c005e00ee820f805181e38b85841fc0a3040017809e02f016803ae8036c1a00cf06482c013a0910110078021c5c2c20fe05182000bc04f01800bc01dd041fc0a303f64807903c41c80cf05f02c00fe03f01176b08003e81e809d030817409bd041e00a30384e015809a022bf03f810007f03701780b603be8471707503980e206f027f4238b85c029c0a304001c40dc05e028013c09a04a018003ac004401e20a304e02480a004d0180080038012008803b4019e0b004f8244110010cc036017009e04d02500b40400110074001c40d804f02680bc04001100674107e03c813807c00e4001c80d4067833015a0a3050024411806c0085e02c014609004600b0021e00a304801b00c205c02d814009e02f0100042c008003081780b805000edd0079035019e0be050026812408e011007bbc1a20cfd605b026012e0920434740fe07d02e016c09e04a00d6b034d835c09d1004801c40a00200088038019700a002d00e806802200ebf03f810007f03d017809e02fec06602e814609c03e00e805800ce3835c193fe0f2077839019e0ba03800ebf810007f03701780b805b02500f807601d9c03e81840b805b028013c04001d00d0032000fe07903500fe072032013c05a01d008d800fe061027813404001d,0x187e182717b7176b17481716168c160215df156e1525148d1436140713c81355133d12e7126b11de1187111610bf104c101d0fbb0f590ef60e6c0e3a0dba0d2d0cad0c7b0bfb0b950b630b340ad00a7709b6090208ac082f07bf077306db068505ee0597050a04e8049f043b040903a5035002ec027c025901f6016c00e200570000) else (if page < 17 then (0x7e03c01da0ac051ff02000fe06e02f016c07602000f803b7683f814607edd80d4067813b7605f81fc08003f81b80bc04f01f00ec06fde0df067eed078028c0e1d08e2e5f805602a014607103681a70817c0af4609c0480184043bb8d8a0d5d881c707803501900a3038016b62028c13c01ed386730e3833c0afdace847170bf03f814607f030815c09e03e01bc700c205b01d8074019ac0ce0518048015e00ce064828c0e1fc0f005182040c3d0019c0c8051815009e004ce0518048014004ce60ce051e4831c1600a905180a3771b14d3416007002000c205e028011c0600110075f807402c01460880146b033814604e0056d0338146013bf00cd05e02c014602cda05d028c13809be060f2072028f541780ac050027412008addc69b06d0350027aa0ce063828f8e0da06a033014760014609204800436813c09c04d82481157e07f01fc0f407102f013c07dbb8d620568f02780bc03b00f807401dfc08003f81d80dc05e010007c034016d880d4032c780c205e01f00ec03e00e005d8010006102b814009e019cc05e82ec11a08a9c040017007c03c01a80c004001d00d00669c11e03701780b6050027811807c02000f803af80fc04001f40d605c02580f3d816e0b2053025806d7004001c40a004901800bc0131e02f00dc04001f003fc01e0078802400e2061018008002200e00458010007f03701840bc057028013408c03e010003ab811c00f6004001840bc05501071c0ce007d0058028012208c0445800c205e02a81400411f057013c07c03001780a8040011007001f30158090046822b541760a004e826b701780a004e8268129bb023c05e01d808003e01b007001f76047809e03e010007c02c00e,0x1377133b12be128c125a11cd11ab1179110610e510a91084101e0fec0fad0f130ec90e8d0e510e150dbc0d800d5b0d120c6b0c1f0be30bb40b680b2c0afa0aa40a650a3609f909ba0971090d08e80891081407ef078b073406f8066e05d60572052904c5047b045c03eb0346032502db02b8026f0225019a015e012200d900660000) else (0x5f82f814e0a004b01f80d5051824410007d02e015c0a004d01e00838b960029c0a302b814009a02f016804801a004c2051024df807883501a00cc051827c130091038015c09e02f0166802c414609f04c024409e02fae04001b807603801800bc05a02000778028c0de04f017d1813c05e00fd4067832014609f04e824411c01e0086a033c1760a3050027c13a08e00f7903581a80cf05d828013e08e00f6ee06a804f6219cf771b14027c5cd8a16107f03c419e0a304e81b80bc04f017f17362828c0fe07d03d81df6299cc2c20f106f036c19e0a304e013c039c5cd8a6210b083c41bc0db067828c09e02f016803b7685f81fc0a303e81b80bc03e01dcb815c06e01d80bc05a00ed8a67308003f01e20ee06f036c19e0ca051826810007a02780ec03a01bd38673030814409ff809c04001f40f406c03080f003a01a00a4001fe0fa07883781b80db06a033c14609cff07883781b60cf05ddd22d4833c14609c0478086000f907883b81c80d406782a72402e816c0b405702b015007a01e003b7719cc1a80c802d013c08f0007f83f01e20ee07003781ba0d406802728c0c1f80ba05180f403b880146090018f883241600a90518244051a682200a3048013c06002f00c8048022004bf011005c02a414609c048014009e03001780a004001100774238b960014603701780ac04e01200274238b960038c12e05181b807c03001780b403e0120070013761a681c00be05182780dc04f01f00c005e01f0090044009d08e2e580097028c0dc03e01800bc05201200700123c05701f008003e0190076ee3588353771b14d6069c339833c09d7e0afe0ac04e004401b9809c0480234115aa0be05e028c13403add80d5e8217e05f82ec14609a040017809e02fe8471705181bc09e02fe2e170078028c100072037014009a030014eec08f03501a00cf058028c138091044013405e02000e80400175e0a3ddc6c5039f40376828f7683f014607cddc0d50640130091b1414607103081780ac04f02680c004000efe03f81c40c205e02b814009e03e00f803b6c1760b1051dd82c414609a,0x17e3170a1670164f159b153814bb147f145013d3136312f312ce12b6129111f7119e1111106a0ff70fa00eb80e790def0d640d1b0cc20c5e0bde0b850afa0ae50aa90a770a21099408d30853079206d1062a05d305ae0555050904cd0484046c03ec03a0031302450230020b01e601b4017500e8005e002f0000))))))
  let k := i%64
  let a := (pair.2 >>> (16*k)) &&& 65535
  let b := (pair.2 >>> (16*(k+1))) &&& 65535
  (pair.1 >>> a) &&& ((1 <<< (b-a))-1)
def rawSeed (i : Nat) : Nat := mkLits 64 (seedCode i)
def seedValue (i : Nat) : Nat := rawSeed (if i<1148 then i else 0)
def build4 : Nat → (Nat → Nat) → Store4
  | 0,v => .tip (v 0)
  | n+1,v => .node (build4 n (fun j => v (4*j))) (build4 n (fun j => v (4*j+1))) (build4 n (fun j => v (4*j+2))) (build4 n (fun j => v (4*j+3)))
def s0 : Store4 := build4 6 seedValue
theorem buildClaims (n : Nat) (f : Nat → Bool) (v : Nat → Nat) (h : ∀ i, Replay.Sat f (v i)) : Claims4 f (build4 n v) := by
  induction n generalizing v with
  | zero => exact h 0
  | succ n ih => exact ⟨ih _ (fun j => h (4*j)), ih _ (fun j => h (4*j+1)), ih _ (fun j => h (4*j+2)), ih _ (fun j => h (4*j+3))⟩
noncomputable def rootMask (i : Nat) : Nat := if i<5027 then (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank) i else 0x500000000000400100001000000000001000000000200000000000080002000120000000108120001000000100000000
noncomputable def wantedMask (i : Nat) : Nat := (Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank) i

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg0 : ∀ i : Fin 64, refAt (0+i.val)<5028 ∧ rawSeed (0+i.val)=rootMask (refAt (0+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg1 : ∀ i : Fin 64, refAt (64+i.val)<5028 ∧ rawSeed (64+i.val)=rootMask (refAt (64+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg2 : ∀ i : Fin 64, refAt (128+i.val)<5028 ∧ rawSeed (128+i.val)=rootMask (refAt (128+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg3 : ∀ i : Fin 64, refAt (192+i.val)<5028 ∧ rawSeed (192+i.val)=rootMask (refAt (192+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg4 : ∀ i : Fin 64, refAt (256+i.val)<5028 ∧ rawSeed (256+i.val)=rootMask (refAt (256+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg5 : ∀ i : Fin 64, refAt (320+i.val)<5028 ∧ rawSeed (320+i.val)=rootMask (refAt (320+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg6 : ∀ i : Fin 64, refAt (384+i.val)<5028 ∧ rawSeed (384+i.val)=rootMask (refAt (384+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg7 : ∀ i : Fin 64, refAt (448+i.val)<5028 ∧ rawSeed (448+i.val)=rootMask (refAt (448+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg8 : ∀ i : Fin 64, refAt (512+i.val)<5028 ∧ rawSeed (512+i.val)=rootMask (refAt (512+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg9 : ∀ i : Fin 64, refAt (576+i.val)<5028 ∧ rawSeed (576+i.val)=rootMask (refAt (576+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg10 : ∀ i : Fin 64, refAt (640+i.val)<5028 ∧ rawSeed (640+i.val)=rootMask (refAt (640+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg11 : ∀ i : Fin 64, refAt (704+i.val)<5028 ∧ rawSeed (704+i.val)=rootMask (refAt (704+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg12 : ∀ i : Fin 64, refAt (768+i.val)<5028 ∧ rawSeed (768+i.val)=rootMask (refAt (768+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg13 : ∀ i : Fin 64, refAt (832+i.val)<5028 ∧ rawSeed (832+i.val)=rootMask (refAt (832+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg14 : ∀ i : Fin 64, refAt (896+i.val)<5028 ∧ rawSeed (896+i.val)=rootMask (refAt (896+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg15 : ∀ i : Fin 64, refAt (960+i.val)<5028 ∧ rawSeed (960+i.val)=rootMask (refAt (960+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg16 : ∀ i : Fin 64, refAt (1024+i.val)<5028 ∧ rawSeed (1024+i.val)=rootMask (refAt (1024+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedPg17 : ∀ i : Fin 60, refAt (1088+i.val)<5028 ∧ rawSeed (1088+i.val)=rootMask (refAt (1088+i.val)) := by
  unfold rootMask
  rw [(Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1.c6MidBank).1]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem seedEq (i : Nat) (hi : i<1148) : refAt i<5028 ∧ rawSeed i=rootMask (refAt i) := by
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
  · by_cases he9_13 : i<832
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
        · have h := seedPg12 ⟨i-768,by omega⟩
          rw [show 768+(i-768)=i by omega] at h
          exact h
    · by_cases he13_15 : i<960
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
theorem seedOk (f : Nat → Bool) (h : ∀ j<5028, Replay.Sat f (rootMask j))
    (i : Nat) (iok : i<1148) : Replay.Sat f (rawSeed i) := by
  have e := seedEq i iok
  rw [e.2]
  exact h _ e.1
theorem seedInit (f : Nat → Bool) (h : ∀ j<5028, Replay.Sat f (rootMask j)) : Good4 f s0 := by
  apply init4
  apply buildClaims
  intro i
  unfold seedValue
  by_cases e : i<1148
  · rw [if_pos e]; exact seedOk f h i e
  · rw [if_neg e]; exact seedOk f h 0 (by decide)


set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p0 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3c7825c80f1e0b6a03c780ac80f1e112e03c7808080f1e083a03c783b180f1e078203c7812480f1e08ee03c7817680f1e108a03c781f080f1e11c203c7843580f1e11be03c782ab80f1e0b1203c782c080f1e0aea03c782b880f1e0ade03c7823a80f1e08e603c7807380f1e0b7603c7825a80f1e01ca03c782d980f1e00e203c783b380f1e01ea03c7847480f1e0e2203c7834e80f1e11ee03c7833380f1e055203c7824280f1e08fe03c7823e80f1e054203c7829e80f1e078e03fd80a080ff6027603fd846880ff60a9a03fd802880ff60ac203fd815b80ff6053e03fd8363808ca078f04b301e3c226c078f040f01e3c156c078f04b901e3c1d4c078f043501e3c16d4078f089101e3c0e14078f089701e3c23a4078f002101e3c22ec078f086f01e3c0b1c078f047301e3c1fa4078f04d901e3c04d4078f032101e3c1b84078f044b01e3c1b04078f054d01e3c203c078f029102e24040609660101844d80406081e010182ad804060972010183a980406086a010182da804061122010181c28040602b20101844b8040611d20101825b80406092601018241804060c0201018446804060042010183138040611760101843780406090a0101816380406020203c7809080f1e0b9a03c782e780f1e01f603c78223804d2020304b30080c226c0203040f0080c156c020304b90080c1d4c020304350080c16d4020308910080c0e14020301590080c225c020308e90080c1c440203069d0080c0084020308f70080c12dc020304930080c120c020306010080c2234020306270080c199c020308450080c0f840203086b0080c237c020305570080c1624020305810080c15d4020305710080c15bc020308bb0080c21bc020308e10080c0bb4020304b50080c11dc020304750080c1324020304730080c17040203067d0080c1b2c020304e10080c0a7c020302890080c16ec020308150080c03ec020301030080c0404078f08d101e3c17fc078f056101e3c16cc078f020301e3c1d84069d0289833380a2605520289803e813ca02b3071100acc1a7402b3002100acc23dc02b304b700acc124c02b3048300acc180402b3089b00acc223402b3075300acc10d402b3062700acc224402b3038500acc199c02b302a900acc12cc02b304b900acc211402b303e100acc21ac02b308df00acc155c02b3058900acc160402b3057500acc15c402b3056f00acc16e402b305b500acc22ec02b3086f00acc103c02b3055b00acc238402b302ed00acc127402b302c700acc12d402b3047700acc11d402b304c900acc11cc02b3055300acc188402b302dd00acc1fc402b3044700acc135c02b305bb00acc16cc02b3007d00acc17fc02b3063700acc030c02b3013f00acc048402b3013100acc170402b302db00acc1b8402b306ab00acc19f402b306cb00acc1eec02b307bf00acc138402b302d500acc09fc02b3029f00acc02e4074d00218259800860972002184228008607c2002184358008611be002182ab800860b12002182c0800860aea002182b8800860ade002183a980086086a002182da8008611760021843780086113600218207800860ab600218249800860906002183008008611c2002183888008605da0021844880086070a002182428008608ee0021823a8008608e60021818180086116e002183248008600420159809080566002e0159834d805660512015982ae8056602b203c781e380ff60aa603fd831080ff60fe203fd831b80ff60e7203fd81fe816ea078f08bb01e3c1924078f02c701e3c12dc078f04b501e3c11dc078f047501e3c11cc078f08e901e3c225c078f072f01e3c1f5c078f07ab01e3c0274078f052f01e3c039c078f00e501e3c1b84078f05bb01e3c16cc078f007102a6405661176015983248056609720159821a805660b6a0159843780566096e0159825a80566083e015980ac80f1e0b6603c7826b80f1e05ba03c782a980f1e11d203c7844b80f1e0e5e03c7807e803ea051304750144c1214051300210144c0a840513089f0144c226c0513088d0144c11e40513047d0144c0a24078f02cb01e3c1cec078f06d1025e40a2606060289801080a26002e0289845d80a2602420289832480a260ea60289843780a2609260289824180a260c020289844d80a261122028981c280a26090a0289825c80a2611f2028981e280a260ef60289843980a260d72028983d480a260c3a028983108173a004303030010c0084051302930144c00640e7d00218259800860972002184228008607c2002184358008611be002182ab800860b12002182c0800860aea002182b8800860992002182e080086117600218181800860c92002182b7800860ea600218437800861136002184468008611c200218176800861122002181c280086058e0021823c8008608fa0021823b8008608ea00218239800860042028982ae80a260d020289839d80a2611f2028983a480a2610e60289835c80a260f52028982a980a2605ba028983f880a26088e028982dd80a2602620289800f80a26026e06228010c12cc004304b90010c2114004303e10010c21ac004308df0010c155c004305890010c1604004305750010c15c4004304c90010c1704004308bb0010c0c0c004306490010c1d4c0043086f0010c226c0043088d0010c2244004303850010c127c0043049d0010c12140043049b0010c11d4004302a90010c1cf4004308090010c185c004308f90010c0f14004306cb0010c0834004306a90010c19ec004306c50010c0a240043034f0010c1d14004305bf0010c09fc004306850010c0084078f052d01e3c1aac078d08f9845d823e6060608f98324823e6096608f9825c823e6108a08f981f0823e610d608f9846f823e60aae08f982c4823e6116e08f983a9823e610de08f98249823e6090608f98300823e6090a08f98326823e6023e08f9826c823e60b9e08f983eb8188211ef08bb047bc1d4c11ef086f047bc0f1411ef064d047bc047c11ef04d9047bc071411ef013f047bc051c11ef01d7047bc051411ed) (ReplayFast.packedGroup 3 0x3983b1800e60ece00398038800e6078200398124800e6078e003982e0800e60cfa00398365800e609c20039801c8022609b20089809a802260dc200898355802260892008982a6802260f7e008982f28022604da0089816481cca00730711001cc1a7400730891001cc0e1400730667001cc0aa4007308bb001cc21bc007304b3001cc12e400730845001cc0f840073086b001cc237c00730557001cc0a9c00730141001cc04fc00730741001cc153400730089001cc0a6c0073003901fec0adc07fb006501fec1d74097d03c7824980f1e090603c7830080f1e004203c7845d80f1e096e03c7844d80f1e111a03c783a980f1e086a03c7831380f1e112203c781c280f1e096603c7820780f1e0ab6))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x39846f800e60aae003982c4800e60b02003982ba800e60ae2003982b7800e60b6a0039845d800e610de00398207800e60ab600398470800e605da00398242800e6058e0039825a800e608ee0039823a800e6099200398239800e611ee003980ac800e611d20039844b800e602020039807a800e601ce00398072800e6083a003982dd800e60b66) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x398446800e60ea60039821a800e6004200398313800e60e220039834e800e61122003981c2800e60cce00398154800e609660039825c800e6108a003981f0800e610d6) (ReplayFast.packedGroup 0 0xe6096e00398249800e6090600398300800e61136))))))
def a0 : List (Nat × Nat) := [(16,0xd505182400a004d), (28,0x35414605002680b404000c), (324,0x11406c02500f005e02d00d003801800b), (1147,0x7e03541460910280134078020)]
def s1 := carry4 6 s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits4 (runProg 6 (evenMask 34) (s0,get4 s0 0) p0).1 a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step0 {f : Nat → Bool} (h : Good4 f s0) : Good4 f s1 := splice4 h ok0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p1 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20d8259808360572020d829d80836054e020d8150808360f6e020d8266808360aaa020d8123808360f5a020d847480836057a020d83ab808361176020d8437808360242020d8375808360b3a020d846f8083610ce020d82ab808360efa020d82b080836118e020d810080836027a020d83cf808360f02020d832680f5a040302970100c12cc040302b90100c14ec040302470100c1eb40403059d0100c219c040306850100c22ec040302a70100c0a84040307b70100c21bc040304370100c1bac040304110100c11dc040304750100c11cc040308930100c181c0403003502dd407fe059e01ff8259807fe057201ff829d807fe054e01ff8150807fe0f6e01ff8266807fe0aaa01ff8123807fe11d201ff845d807fe10de01ff821b807fe057a01ff8090807fe0dd601ff8207807fe082201ff8163807fe08ee01ff823a807fe08e601ff814e807fe0fde01ff8089807fe027a01ff82e7807fe01ea01ff8073807fe01ca01ff82dd807fe006601ff82eb807fe032601ff82ad807fe0b3a01ff846f807fe0aae01ff82c4807fe0b0201ff82ba807fe11e201ff8306807fe0d0a005880c9c0b3c032702a700c9c0a84032707b700c9c13340327055500c9c12e40327043500c9c16d4032702bd00c9c1d5c032704b300c9c0ae40327053b00c9c22ec032704b700c9c12d4032704cb00c9c16cc0327076b00c9c06540327019300ffc1efc03ff07c700ffc097c0ee501f18153807c6054201f183db807c6099a01f182aa807c6048e01f18474807c60ade01f1825c807c6086a01f182da807c6086e01f1845d807c6024201f18375807c6081e01f18208807c6057201f18163807c6096e01f1825a807c608ee01f1823a807c6099201f18239807c6096601f182ae807c60a7a01f182c0807c60b1201f182ab807c611be01f182ce807c60ab601f1844b807c60ec601f181bb807c60de201f180a8807c601ea01f18073807c601ca01f182dd807c60b6601f18038807c602b201f182df807c60fde01f18019807c60b8e01f18001807c6116a035a80acc077c02b306c104074054610de0151815c80546058e015182e7805460b9a0151809a80546088e00fa8061c0a9c018702a10061c1edc018704350061c22ec018701210061c12e4018704b70061c12d4018707690061c19b4018706a103bc4024e0de2009381238024e052e009383078024e09ca009381208024e091a01f08044c12cc011302b90044c14ec011302a70044c0a84011307b70044c1334011305550044c091c011304b90044c10d4011305b50044c22ec0113086f0044c0484011306eb0044c103c011308450044c0f84011308a50044c0f74011305990044c0f640113058f0044c1614011302cb0044c01e40113055d0044c1604011305890044c155c011308df0044c16740113055b0044c225c011300890049c0aac012706f10049c1bdc012703770049c15ec012706b90049c18740127018b044a40226059600898153802260542008983db80226099a008982aa8022611760089843780226024200898375802260966008980448024e0f3e009383c08024e0c3a0093816d8024e06fa009381bb8024e04da060e8044c12e4011304350044c16d4011304b30044c103c0113055d0044c1604011305890044c155c011308df0044c16740113055b0044c225c0113088d0044c16e40113041f0044c0b2c011304cd0044c1554011308e90044c22ec0113086f0044c12dc011304b50044c075c011301470044c03ec0113044d0044c135c011306390044c16cc011301510044c0554011303770044c0dec011306a10044c09b404e10079837a8130a007304b9001cc0a9c007302a1001cc1edc00730435001cc16d4007308bb001cc21bc00730437001cc0af400730121001cc1bac007304b3001cc0ae40073053b001cc103c007302c7001cc11e40073047d001cc12dc007304b5001cc154c00730755001cc0b7400730765001cc167400730447001cc135c0073085f001cc0dc40073055b001cc04d4007305b3001cc03a4007306f5001cc173c007302cb01124004e1176001384488004e09660013825c8004e108a001381f08004e08f20013823e8004e0992001382498004e090a001382418004e070a001383888004e10d60013844d8004e1112001383008004e11be001384468004e0ea6001382ab8004e10de001382c48004e0b02001382ba8004e0ae2001380108004e0026003982ae800e60dea003983e8800e60b8200398375800e602420039834d800e611ee003983bd800e60d9200398439800e60eee0039839d800e60c3a00398149800e60c66003983108173a002700210009c12cc002704b90009c2114002703e10009c21ac002708df0009c155c002705890009c1604002705750009c15c40027056f0009c1d4c002704350009c16d40027089b0009c103c0027055b0009c2384002702ed0009c2244002703850009c127c0027049b0009c11dc002704750009c1324002704730009c00e4002702930009c006c00270013003cc23d400f305c1003cc16ec00f30103003cc19f400f307f1003cc083400f30553003cc19fc00f308e9003cc225c00f308d101d3400e6096e00398249800e6090600398300800e6113600398446800e60ea60039821a800e6004200398313800e60e220039834e800e609660039825c800e6108a003981f0800e610d60039846f800e60aae003982c4800e60b02003982ba800e60ae200398448800e6070a0039824f800e609320039845d800e60992003982b6800e6007200798152801e60dce00798375801e60c7600798346801e60b82007982d6801e6064200798044801e6012600798061801e60202007981d3801e600f20159831f805660e2601598270805660b1a0159814f8056601460742803cc199c00f30589003cc160400f30201003cc07fc00f301f7003cc0a4400f301dd003cc163400f30579003cc019400f30067003c40406040608068044c199c011302a90044c022c011307470044c01ec011304e10044c080c0ac1) (ReplayFast.packedGroup 4 0x19c15bc006708bb0019c0a9c006702a10019c1edc0067086f0019c10dc006701210019c1bac006704b30019c0ae40067053b0019c1044006704b70019c12d4006704770019c11d4006704c90019c11cc006700390019c23a4006704cd0019c1554006700890019c07c4006706f50019c07fc006708eb0019c18cc006701510019c21cc006707b90019c03d4006700e70019c0394006705b10019c16ec006700710019c00cc041b07e90106c1e7c041b05bf0106c1b84041b06f30106c077c041b054d0106c02840401003382b7800ce054e00338150800ce0f6e00338259800ce05720033829d800ce099200338239800ce027a00338100800ce0522003380ef800ce0b8e00338019816fa03ff04b300ffc0ae403ff053b00ffc07c403ff06f500ffc0a9c03ff02a100ffc1edc03ff04cd00ffc155403ff024700ffc23a403ff056f00ffc12e403ff043500ffc16d403ff08bb00ffc21bc03ff043700ffc048403ff06eb00ffc0a5c03ff040f00ffc104403ff04b700ffc12d403ff047700ffc11d403ff04c900ffc11cc03ff077b00ffc07fc041b05bf0106c077c041b06c10106c07b4041b02410106c13b4041b020d014ec2234053b055b014ec222c053b05b9014ec225c053b064d014ec030c053b0151014ec1e7c053b054b014ec03d4053b00e7014ec0394053b02c9014ec16ec053b05b3014ec064c053b007102f340836052e))
def a1 : List (Nat × Nat) := [(9,0x6a828c0a0048), (25,0x16a01a80bc05182440a004d01780b003a00c), (28,0x1a80bc05182440a004e02680b003a00c), (60,0xec05e02b4146091), (73,0x4001e20ec072035019e0c904882300e004f), (97,0xed671708083c414604f02680bc03a00c), (128,0xd505d828013e09d), (168,0x3701b00c205c02b814009e04d025008001c00c), (172,0x1a00c9058026412208c), (201,0x38b83c41a80a303b81b00d404f02680bc03a00c), (256,0x6ec2c004781a80cf058028c12208802680bc03a00e)]
def s2 := carry4 6 s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits4 (runProg 6 (evenMask 34) (s1,get4 s1 0) p1).1 a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step1 {f : Nat → Bool} (h : Good4 f s1) : Good4 f s2 := splice4 h ok1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p2 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f183db807c60b8601f18186807c6059601f182b8807c60aea01f182c0807c60b1201f182ab807c611be01f182ce807c603e2032b818980cae0f4e032b83bd80cae10e6032b814e80cae0d72032b80c380cae1056032b810d80cae0632032b834280cae03be032b83d6816ba062708bb0189c0a9c062707d10189c1edc0627086f0189c1324062705c10189c1bd4062707650189c154c062702470189c0a5c0627064d0189c047c0627082b0189c1364062703190189c0a94062708c50189c077c03d9029d845d80a7610e6029d835c805fa0437058f010dc1614043701f1010dc15d404370581010dc224404370479010dc11ec0437054d010dc025c043708a9010dc22bc0437057f010dc1644043701e1010dc1c04043d01f182ba807c60b0201f182c4807c60aae01f1846f807c60b3a01f1832a807c60d0601f182bf807c6116a087280c9c12cc032702b900c9c14ec0327076500c9c154c032708e900c9c1044032704b900c9c2114032703e100c9c2294032703dd00c9c1664032703d900c9c163c0327058500c9c15740327057700c9c0cac0327058100c9c15c4032701f100c9c16240327056f00c9c155c032708df00c9c16740327021b00c9c0a740327065500c9c1a0c03270193043940a760626029d844880a7608f2029d823d80a760a9a029d804b80a761152029d845780a7606b6029d81b680a7603c2029d837b80a760e02021e810dc157404370581010dc162404370557010dc237c04370571010dc15bc04370313010dc1d9404370553010dc23a404370411010dc22ec043704b3010dc12e404370845010dc0f8404370477010dc11d404370473010dc028404370103010dc061c043700c3010dc07fc043702a3010dc18ec04370129010dc1d3c04370607010dc012c04370515010dc00d40437044f010dc16ec043700e7007d4012e1176004b831d8012e0252004b83038012e08ee004b823a8012e08e6004b80258086e104a021b81f8816ea041b08bb0106c18ec041b04b30106c12e4041b08450106c0f84041b04770106c11d4041b04730106c229c041b002f0106c1454041b004b02dd407fe0de201ff833e807fe0ae201ff83b2807fe0aa601ff8123807fe052e01ff815c807fe117601ff8259807fe097201ff8422807fe07c201ff8264807fe0ada01ff8153807fe0b5a01ff83e1807fe03d201ff83d6807fe0b3e01ff83a5807fe03be01ff8246807fe023201ff8071807fe024a01ff8149807fe0b7e01ff82e5807fe0d1a01ff8165807fe09b201ff816d81392011304b30044c0ae40113053b0044c1d94011305530044c23a4011300330044c103c011304110044c12e4011304c90044c05040113018b0044c022403ff056f00ffc170403ff07d100ffc157403ff037900ffc0c4c03ff058100ffc16d403ff058900ffc155c03ff08df00ffc167403ff055b00ffc225c03ff00c300ffc064c03ff01f100ffc1954115101f18259807c6097201f18422807c607c201f18452807c607ba01f182cc807c607b201f182c7807c60b0a01f183e8807c60aee01f1833e807c6099201f182b6807c60d0a01f18344807c60b5a01f181b7807c603d208e480c9c1bc4032708b501ad4030e096600c382078030e0aba00c382c08030e0b1200c382ab8030e11be00c382ce8030e0ab600c381bc8030e117600c3823c8030e08f600c381bb8030e0d0600c3835c8030e02fa00c3844a8030e059200c381ad8030e03c200c3837b8086a0113018b0044c12cc011302b90044c14ec011307650044c154c011300330044c103c011304b90044c2114011303e10044c2294011303dd0044c1664011303d90044c163c011305850044c22ec011302a70044c15c4011305750044c15dc011305810044c1f44011300790044c1624011303390044c1edc011302cb0044c155c011305b50044c237c0113059d0044c156c011308970044c00e4011308730044c1a0c011306b900bf400e60ae2003982ba800e60b02003982c4800e60aae0039846f800e60b3a0039815e800e60eae0039845d800e610de0039809e800e611d200398259800e6097200398422800e607c200398452800e607ba003982cc800e607b2003982c7800e60b0a003982be800e608ee003983bd800e611ae0039819d800e60a1e00398286800e60c9a003982d7800e610f600398342800e60c76003982718181a0067040f0019c0ae4006704b30019c12e4006708450019c0f84006708a50019c0f74006705990019c0f640067058f0019c1614006708bb0019c0b1c006702a70019c11e40067047d0019c11dc006702a10019c1bac006701210019c1edc006702bd0019c10d40067086f0019c1d5c006705b50019c00cc00730571001cc15d400730577001cc1604007306f5001cc01e400730589001cc1ddc007302cb001cc155c00730293001cc2154007308df001cc00e40113059d0044c23a40113088d0044c156c011305b90044c225c011307630044c0544011308730044c03940113077b0044c030c011301930044c094c0113088b0044c1db40113064d0044c1c2c0113050d0044c1e7c011308c90044c0714011302d500d9400ce097200338153800ce0542003383db800ce086a003382da800ce057a003383ab800ce117600338437800ce086e00338259800ce05720033829d800ce081e00338208800ce096e0033825a800ce08ee0033823a800ce08e6003382b7800ce006600898149802260856008982108022600220089842b802260b76008983b280226102a008982a98022611d200898044807c6027a01f180a3807c601f601f180bd807c602e201f180bb807c602f201f18475807c6112e01f182d8807c60de201f182ad807c60f7e01f18100807c60cda01f1824681dca011304b30044c0ae40113053b0044c1d94011305530044c091c011308bb0044c0a9c011302a10044c1edc0113086f0044c0484011306eb0044c0a5c011304c90044c1fa40113079f0044c1874011305bf0044c0b6c011306c10044c0564011307a50044c1bc406ed) (ReplayFast.packedGroup 3 0x30d0044c1604011305890044c155c011308550044c12cc0113040f0044c00cc0113030d0044c1604011305890044c155c011308df0044c16740113055b0044c12e4011301f10044c16d4011302b90044c14ec011307650044c154c01130897004440c360992030d82ba80c360aba030d82b880c360fa205c080f8c0de403e307d1019c40226096e0089825a80226099600898044807c6096601f1815c807c60a7601f183b2807c60aa601f18474807c6048e01f18019807c6052e01f18208807c6097201f18422807c607c201f18452807c607ba01f182cc807c607b201f182c7807c60b0a01f182be807c60ae601f1845d807c6054e01f18264807c6032601f1837a807c60fa201f1803c807c60b82))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4cd0195c133c065705a10195c16cc065704590195c0394065705b90195c0224065706ed0195c220c0657085d0195c1584065706b90195c1a240f910089845d802260c92008982ae8022608f20089823e802260eee0089811280226109e0089814980226059600898312802260e72008980c280226023e0089814e802260ef605a88019c00cc0113) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4b70195c12d4065704cb0195c2154065705570195c1624065705810195c1574065705550195c0b7c065704890195c122c0657078b0195c22ec065704b90195c23a40657) (ReplayFast.packedGroup 0 0x657))))))
def a2 : List (Nat × Nat) := [(25,0x6a02f0146091028013405e02c), (28,0xb52161078835019e0ad05182700dc057028013c05e01c), (37,0xb0014e08f028c0dc05b028013c07c01f00d804801c004), (68,0x76b37697e01d00bc058028c11006e028013409403001780b002200e), (97,0x5c01e00c9056028c12206e028013405e02c), (201,0xe847170b0035019e0ac05182440dc05002680bc05801c), (248,0xa304881cc05801c), (255,0x6c52e8058025e0f1067832414609d048814009a01e), (262,0x362960023c0a301f007c03601900b804801c004), (269,0x3a11c5cc945d12c004b81920b005182440dc03e017804801c004), (334,0x37685c01e00a303701b00a0030), (390,0x5f8051824405801c), (393,0x17482c00cf06482b414609103e814009a01c), (405,0x1d08e2e0db06703241780a3037014009e04d01800bc058011)]
def s3 := carry4 6 s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits4 (runProg 6 (evenMask 34) (s2,get4 s2 0) p2).1 a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step2 {f : Nat → Bool} (h : Good4 f s2) : Good4 f s3 := splice4 h ok2

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p3 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe380c28038e01ee00e3808c8038e0b3a00e3807180b1611be02c582b780b160aae02c582b880b160b1202c582c0815d20233029d008cc1dec111500f78326803de023e04d88071c12cc01c702b90071c14ec01c707650071c154c01c708bb0071c192401c7072f0071c04dc01c700fd0071c027401c700610071c192c01c702bd0071c1d5c01c7086f0071c10dc01c708e90071c104401c702c70071c224401c704c90071c15b401c704b90071c12dc01c704b50071c11dc01c704750071c11cc01c7059d0071c237c01c705570071c162401c705810071c15d401c700e3007bc107401ef00fb007bc113c01ef0447007bc205401ef04d7007bc04c401ef05bb007bc1b8401ef06b9007bc1aac01ef0097007bc200401ef0085007bc020401ef05ad007bc16c401ef0561007bc143c01ef07b9007bc231c0f7d00e382c48038e0b0200e383b28038e0aa600e3845d8038e0c9200e383978038e026e00e3804e8038e0c9600e384378038e086e00e384748038e082200e381638038e08f200e3825b8038e096a00e3823b8038e08ea00e3823d8038e08e600e380a88038e0ec600e382978038e01ce00e380728038e0dc200e382dd8038e0a9a00e380388038e00d200e380368038e0b6200e382bc8038e0eba00e383dc8038e04c2021c8059c12cc016702b90059c14ec016700890059c1d94016705530059c23a4016700330059c22ec016704790059c11f4016704770059c02cc01c7059d0071c184c01c708df0071c155c01c705890071c160401c705750071c157401c705710071c1ddc01c702250071c15bc01c702930071c0b2c01c701eb041d402ce011200b3825c802ce054e00b38259802ce0fbe00b3824b802ce006600b3815c802ce0a7600b383b2802ce0aa600b380598038e11d200e382088038e108a00e381f08038e114a00e381ee8038e0b3200e381ec8038e0b1e00e382c28038e117600e381638038e08ee00e3823a8038e08e600e384468038e01ee00e382c48038e0aae00e382c98038e11be00e384208038e0a2a00e3808c8038e01c602c5809280b16058a030982bb80c2605f2030982b880c260c920309832580c260ade0309844380c2610e60309812280c2606120369800680da60b760369819580da60a5e0369816d80da60d560369832880da610f6036983e380da604da076e8195c04dc065701470195c00a4065703eb007d40c2611760309832480c26024a0309808c80c2611d20309816380c2603d60309839780c2605960309809b80c260a5e0309816d80c260ca20309827280c2604be07c68162c22ec058b01250162c038c058b01190162c12cc058b040f0162c156c058b08e90162c0ae4058b08910162c11e4058b047d0162c12dc058b04b50162c1ddc058b02250162c0a4c058b02cb0162c174c058b05cd0162c1744058b05cb0162c173c058b00fb0162c07ac058b02c50184c1b7c061306e30184c1b94061306e90184c0a74061305090184c1dec061305b30184c0c2c061301a700d940b16117602c5831a80b160f4202c583bd80c2a03d7011900f5c19240e9900f78474803de117600f7823c803de08fa00f7823b803de0b0200f7845b803de0aea00f782ae803de0ae200f783bb803de044a00f782b7803de052600f78165803de107600f78324803de0e5e00f7809b803de030a00f7814e803de0ef600f78445803de0c9a00f7808f803de0e7200f7807b81362036f04b700dbc12d4036f04b300dbc10e4036f043500dbc115c036f045900dbc184c036f05b302ad402ce117600b38153802ce08f200b3823e802ce097200b38259802ce0b4e00b382da802ce087200b3821a802ce061200b381bc802ce0fbe00b38309802ce0c9200b38325802ce016601b783bb806de044a01b78149806de059601b78397806de030a01b780db807ae053a01eb83bd807ae111601eb8326807ae023e07d48059c12cc016704b90059c2114016703e10059c223c016708df0059c155c016705890059c1604016705750059c192c016708bb0059c1924016708e90059c13240167056d0059c0a9c0167047f0059c11ec0167063d0059c1acc016706ed0059c1c14016703cb0059c0da4016707cd0059c1f3c016705ad0059c0f4c0167016b0059c16340167068b0059c196c016700670059c1d7c016700b30282405ae03f6016b813b814aa011300330044c12cc011302b90044c14ec0113040d0044c22ec011308910044c13240113056d0044c0a9c011304b90044c11dc011304750044c11cc011305550044c2154011302df0044c20f40113078b0044c155c011304870044c122c011304890044c1624011305810044c22dc011305750044c1574011305710044c15bc0113083b0044c19240113035b0044c05ac011305a70044c16d4011304350044c10f4011303bb0044c217c011308e90044c039c0113000d0044c07ac0113072f0044c03f40113032b0044c0224058b00f90162c1acc058b06bd0162c0b1406db012901b6c16b406db021701b6c08140f6d032b816680cae02f6032b847580cae07a6032b837680cae0cda04e680b5c12cc02d7040f00b5c103402d702b900b5c14ec02d7055500b5c1e2c02d7035b00b5c156c02d7085500b5c155c02d7058900b5c160402d7055d00b5c0b7c02d7048900b5c121c02d702dd00b5c12dc02d704b500b5c0cac02d702cd00b5c118c02d7089700b5c16cc02d7016b01b6c05d406db03b901b6c0efc06db06ed01b6c19b409cd035b82aa80d6e0b3a035b82d080d6e099a05648195c22ec065704770195c00cc065708550195c155c065705890195c1604065705750195c15c40657056f0195c20ec065706490195c22dc065704b30195c0ae40657053b0195c15540657078b0195c20f4065702dd0195c0b1c065708910195c12e4065708450195c0f84065704b70195c12d40657032b01adc1d5406b7084d01adc1f9406b705a501adc007c06b7000d01adc21bc06b704d701adc188c06b705b301adc027406b7013701adc021406b7085101adc1b84012d) (ReplayFast.packedGroup 3 0x42101bcc0cac0b75036d845d80db60c92036d843780db6057a036d825980db60572036d829d80db60eca036d82a980db611d2036d816380db601ee036d81bd80db606d2036d81bb80db6058a036d81be80db60d56036d834380db6102e036d8223804c206d3064901b4c1ae406d307cb030e40c2611760309843780c2606fa0309831c80c260d560309834380c26089a08168162c1a84058b07570162c12e4058b04b50162c11dc058b04b30162c1434058b026d0162c09f4058b076f03ba4038e0c9600e3845d8038e0c9200e380598038e10de00e382598038e057200e3829d8038e011200e383b28038e0aa600e3823c8038e08fa00e383bb8038e044a00e381498038e059600e383978038e026e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4370071c12cc01c702b90071c14ec01c700890071c1d9401c705530071c23a401c700330071c104401c704b90071c211401c703e10071c229401c703dd0071c166401c703d90071c163c01c705850071c11dc01c704750071c11cc01c706490071c192c01c700e301b6c15dc06db057101b6c15bc06db036d01bcc04dc06f3077101bcc003406f3) (ReplayFast.packedGroup 0 0x71c22ec01c700b30071c21bc01c7))))
def a3 : List (Nat × Nat) := [(68,0x6a03381780a3028013405e02c), (89,0x1a80bc058028c0dc056028013405e02c), (113,0x1a80bc058028c0dc05002680bc058011), (123,0x5800fa06102f014009a020), (140,0x6ed0b802b414607c03701b00a0030), (181,0x3fc1ae0be05c02dc14c09f), (219,0x3a1028c0e6064), (245,0x12006c030816c0a004f026804401c00c), (354,0xff07e83c41ac0d406783241600a3), (388,0xed617e0b003f81580a3037015c0a004d01780b004000e), (405,0xb082400dc05e028013c094030010004401c007), (429,0x6ec06b035019c054), (436,0x16003881840bc050027813405e011)]
def s4 := carry4 6 s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits4 (runProg 6 (evenMask 34) (s3,get4 s3 0) p3).1 a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step3 {f : Nat → Bool} (h : Good4 f s3) : Good4 f s4 := splice4 h ok3

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p4 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1df82b78077e040201df81488077e03be01e180f080de60b7e037982bc80de60cba051e81b6c22ec06db064d01b6c1ac406db063f01b6c21bc06db047f01b6c11ec06db068701b6c071c06db050101b6c1e3c06db02d301b6c069406db022b01cb40c4e0d620313831f80c4e11760313823f80c4e08f6031381eb80c4e1116031381d780c4e0d560313834380c4e10ee031380e380c4e074203138169808aa04c308bb0130c048404c304b70130c12d404c305170130c12e404c304350130c16dc04c3086f0130c03dc04c304d90130c1e0404c3085b0130c0df404c3077b02b54030e052e00c3815c8030e096600c382048030e002600c3829d8030e0eca00c382a98030e032600c380198030e117600c384378030e057a00c380b88030e044200c380908030e01860261807b809860c3a026181bb809860d9203cc8061c0ae4018704090061c004c018702bd0061c00cc018701710061c0884018704b90061c11dc0187050d0061c0a5c018704b30061c14ec018707650061c154c018700e70061c064c018708e90061c1b44018708bb0061c21bc018704c90061c04f4018701390061c04ec0187018b0061c030c04c306cd0130c1b3c04c306c90130c0984062708730189c0e4c0627059d0189c237c062705570189c1624062705810189c15d4062705710189c15bc062702010189c0a44062701df0189c0784062705bf0189c0d9c0627065d028f409861176026180908098605420261815c809860966026182048098600260261829d809860eca026182a98098600660261815a809860d6202618319809860596026182158098602b6026183c68098600a20261838f80986053e026183f680d5a044302970110c0ae4044304b30110c1024044300130110c14ec044307650110c154c044300e70110c064c044300330110c12e4044304350110c16d4044308bb0110c21bc044300e50110c062c044300c30110c1f44044306c90110c0cec044303370110c047c0443015b03194064e0812019380098064e0066019380738064e099a019382aa8064e11d20193825c8064e086a019382da8064e1176019384378064e057a019382078064e0572019382598064e0dc6019383748064e0dd6019381868064e0b02019382c48064e0aae0193846f8064e0b3a019382ad8064e01ca019380a38064e0316019383e08064e02e2019384398064e053a0193820f81ec201cb04b30072c103c01cb030d0072c160401cb05890072c155c01cb08df0072c167401cb055b0072c102401cb00130072c00cc01cb00e500c9405c6059e01718368805c60d7601718352805c609660171829d805c6048e017183ab805c6096e01718136805c60ee601718162805c60c1e01718246805c6059601718134805c60442080e8073c133401cf05550073c12e401cf04350073c16d401cf04090073c004c01cf02bd0073c1d5c01cf08bb0073c21bc01cf02b90073c12cc01cf053b0073c103c01cf02c70073c12dc01cf04b50073c11dc01cf08970073c05ec01cf01710073c23ac01cf01770073c05e401cf055b0073c16c401cf059d0073c16e401cf07bf0073c237c01cf050d0073c231c01cf066d0073c1dcc01cf05570073c098401cf025f0073c162401cf05610073c1f1c01cf07750073c160401cf06890073c194401cf01110073c09f401cf05750073c15e401cf05a90073c15c401cf06550073c195c01cf064f0073c15bc01cf07f30073c20ec01cf06eb018640396096600e5825c80396108a00e581f080396081200e5800980396114a00e581ee803960b3200e581ec803960b1e00e582c2803960afa00e5815c803960a7600e58364803960d0200e58179803960626033a8042c12cc010b040f0042c11dc010b083b0042c15bc010b05710042c15d4010b05810042c1624010b05570042c237c010b059d0042c156c010b06e90042c1b8c010b06df0042c23a4010b04b90042c10d4010b05b50042c22ec010b086f0042c10dc010b08450042c0f84010b04090042c004c010b08a50042c0f74010b05990042c0f64010b058f0042c1614010b057d0042c15cc010b04110042c2244010b04b70042c12d4010b04750042c11cc010b03070042c0a74010b05230042c061c010b01890042c1534010b00850072c03ec01cb00e70072c039406db05bd01b6c01c40b650085825c80216086a008582da80216086e0085825b80216096a0085823b8021608ea0085823980216102a0085826b802160b7a00858042816ca02a3047700a8c20ec02a3056f00a8c15c402a3057500a8c160402a3058900a8c155c02a308df00a8c167402a308bb00a8c21bc02a304b300a8c0ae402a3053b00a8c1d9402a3055300a8c23a402a302c700a8c054406db00f701b6c0c2c06db077b01b6c0c1c06db068301b6c1ae406db076301b6c046406db013101b6c107406db018901b6c111c01f50151825980546081e0151823b805461076015182b7805460ae2015182ba805460b02015182c4805460aae0151846f805460b3a015182ad80546057a015183ab805461176015184378054605720151829d805460eca015182a9805460972015184228054607c2015184528054607ba015182cc8054607b2015182c7805460b0a0151823c80546096e0151823d8054602a2036d832a80db60d06036d82bf80db6060e036d813080db6043a036d846d80db60c86077280a8c062c02a3014100a8c12cc02a3040f00a8c11dc02a3083b00a8c15bc02a3057100a8c15d402a3058100a8c162402a3055700a8c237c02a3059d00a8c156c02a302bd00a8c1d5c02a308bb00a8c21bc02a3043700a8c0ae402a3053b00a8c1d9402a3055300a8c23a402a3041100a8c12e402a3084500a8c0f8402a308a500a8c0f7402a3059900a8c0f6402a3058f00a8c161402a3057d00a8c15cc02a304b700a8c12d402a3047500a8c11cc02a3011900a8c0a7402a3011f00a8c236c02a3015101b6c143406db08c701b6c039c06db00e501b6c0bfc06db05bd01b6c16cc06db068901b6c01c40a99) (ReplayFast.packedGroup 3 0x19380c98077e006601df845d8077e10de01df825c8077e108a01df81f08077e114a01df81ee8077e0b3201df81ec8077e024201df81308077e027a01df80eb8077e027201df80f08077e0d9a01df83648077e03be020181898080606da020181e78080602b6063280f0c1ac403c3063f00f0c22ec03c3086f00f0c11fc03c3047b00f0c157403c3037d00f0c160403c306ab00f0c1a1c03c301c700f0c140403c3059100f0c0b4c045501df815c8077e096601df829d8077e0eca01df82a98077e11d201df83688077e117601df84378077e099201df83bd8077e0d9a01df83678077e062601df81b68077e10f601df81ca8077e0b3a01df846f8077e0aae01df82c48077e0b0201df82ba8077e0ae2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5b5001cc12cc00730845001cc0f84007308a5001cc0f7400730599001cc0f64007302b9001cc14ec007304c9001cc1d9400730553001cc039c007300c3001cc064c007300e5001cc0884007301d7001cc0784007307d1001cc00e40b81019380618064e052e0193815c8064e0966019382048064e00260193829d8064e0eca019382a98064e01ce) (ReplayFast.packedGroup 0 0x730409001cc004c00730033001cc0a5c007304b9001cc10d40073))))
def a4 : List (Nat × Nat) := [(28,0x67828c122057028013405e02c), (66,0x78028c12006e036015c0a004f02680bc042010), (114,0x3a1058019e0a304881b80a004d01780b0038010), (168,0x74206a033c1600ad051827412006e036015c0a004d017808002000c), (184,0xff07883581a80cf06602f4146091), (240,0x19282fc0fe05e82b014606e02b813c05e02c), (393,0x5f81fc0fc05e82e814607c037017809e02f), (438,0x5f81fc0bd05d028c0fe07d037015c09e02f)]
def s5 := carry4 6 s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits4 (runProg 6 (evenMask 34) (s4,get4 s4 0) p4).1 a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step4 {f : Nat → Bool} (h : Good4 f s4) : Good4 f s5 := splice4 h ok4

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p5 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1df82aa8077e048e01df814b8077e112201df84748077e11a201df83338077e097201df84228077e07c201df84528077e07ba01df82cc8077e07b201df815e8077e0eae01df82078077e082201df821a8077e0b6a01df821b8077e054e01df82c58077e0ac201df81988077e0b0201df82ab8077e0aea01df846f8077e0ae201df83e18077e0b3a01df82b78077e0d0a01df84568156a0207047f0081c11f40207022f0081c0a7c020702070081c08240207074f0194401be1122006f8468801be0cce006f823f801be08fa006f825c801be096e006f825a801be0676006f8445801be0b52006f81d7801be0cfe006f8103801be0b3a006f82dc801be0466006f846f801be056e006f833c801be0aae006f82a6801be0e3a006f82c6801be00de05b0807fc133401ff0555007fc23a401ff02bd007fc102401ff0013007fc1d5c01ff02b9007fc12cc01ff053b007fc22ec01ff086f007fc0b1c01ff0891007fc12dc01ff00f7007fc136401ff0131007fc20ac01ff02c3007fc048401ff0427007fc10a401ff041d007fc112c01ff0111007fc112401ff0447007fc03ec01ff00ff0081c03f40207010300efc075403bf072f00efc064c03bf02a900efc234403bf018900efc091403bf01df00f0c1bc403c301e10100c0f54040302690100c097c040306a3027240786099a01e182aa8078611d201e1815e807860eae01e1845d8078610de01e1821a80786054e01e1823f8078608fa01e1825c80786058a01e183ad807860b7201e18446807860b3a01e1846f807860aae01e182c4807860ac201e182c0807860d8e01e1814080786045e01e182ba80786053e01e181048187a03bf047500efc202403bf02f100efc0bcc03bf02ff00efc1b1403bf067f00efc081c041d0193801c8064e05f20193803580c2a031308e900c4c0af40313040900c4c004c0313075700c4c22ec0313089100c4c11fc0313047d00c4c199c031308d100c4c0214031303ab00c4c0f340313033700c4c1b1c0313028100c4c081c045d00e98437803a6058e00e980c4803a6031600e9826c803a6026200e9820e803a6088e00fa8042c21bc010b02c70042c1ae4010b017f0042c18cc010b01890042c062c010b041d0042c04c4010b0447007d401ae099a006b82aa801ae11d2006b815e801ae0812006b8009801ae0eae006b815c801ae0972006b821a801ae0b6a006b823c801ae08fa006b823a801ae0552006b8364801ae0ef6006b801c801ae01d2006b8475801ae00d6008583d180216044a0085844f8021605960085814980216010a01508035c12cc00d7040f0035c11dc00d7083b0035c15bc00d705710035c15d400d705810035c162400d705570035c237c00d7059d0035c156c00d708bb0035c0c1c00d706b90035c1a0c00d704b90035c16d400d704b70035c12d400d707050035c220c00d702f70035c0bfc00d708950035c1a2400d707c90035c061c00d7054d0035c01ac0b6500e9815c803a6096600e98204803a6002600e9829d803a6003e00e983b2803a60aa600e980748064e0ef6019384758064e11d20193815e8064e0eae019382078064e08220193845d8064e10de0193821b8064e086a019384488064e054e019383248064e0c96019380718064e0d660193835e8064e0e0a019384418064e032601df83b88077e013a01df809b8077e06d201df81d58077e06ce01df83448077e0a9a01df804b8077e00d201df80358077e010201df8041817da0327064b00c9c22ec0327064900c9c23ac032702bd00c9c10240327001300c9c1d5c0327041100c9c21bc0327042d00c9c10dc032702c700c9c0a4c0327042900c9c10ac0327001700c9c18cc0327087300c9c0cdc032703ab00c9c16740327025100c9c1a240327055900c9c083c0327020500c9c22ac06a500e98259803a6097200e98422803a607c200e98204803a6002600e98452803a607ba00e982cc803a607b200e982c7803a60b0a00e9815c803a60a7600e9800f803a60eca00e982a9803a611d200e9815e803a60eae00e9801c803a6081e00e98208803a6086a00e982da803a6117600e98437803a6086e00e9823b803a608ea00e98239803a60aba00e982bb803a605f200e982c0803a60ae200e98324803a60c9600e982c4803a60ade00e982ab803a611be00e982ce803a60ab600e9844b803a601c600e98359803a6110600e981b7803a60d1200e980748064e0e5e019380148064e0842019380068064e0b760193840a8064e07d20193807d8064e0206054c8074c0ae401d304b30074c102401d300130074c14ec01d3001f0074c1d9401d305530074c12e401d304350074c16d401d3040f0074c157401d305810074c162401d305570074c237c01d3059d0074c156c01d308970074c223401d305b90074c22ec01d300390074c0be401d306490074c23a401d302bd0074c1d5c01d3086f0074c04dc01d301cb0074c0da401d303090074c0ddc01d3027d00614039e0b5600e780bd8039e03c200e7836680db2018704b90061c11dc018702d90061c14340c5d001f801c8007e0972001f821a8007e0b6a001f821b8007e057a001f82048007e0026001f82068007e081e001f845d8007e096e001f825a8007e0966001f82aa8007e0112001f81ad8007e10be001f816e8007e099a001f84468007e0ab6001f826b8007e0602001f81b88007e0b72001f82d98007e0c92001f800f8030e001a00c383648030e0b5200c380748030e02aa00c3808f81ce2007304b9001cc10d4007305b5001cc10dc007302bd001cc0ae4007304b3001cc102400730013001cc14ec0073040d001cc103c007308bb001cc12dc007304b5001cc00cc007306bb001cc0ad4007306d1001cc00e4018705550061c0d6c0187085f0061c0b7c018702dd0061c13340187088d0061c156c018704870061c122c018704d70061c0dc4018705b90061c16cc0187080f0061c1b34018706c90061c16a4018700e90061c0554018702930061c0e8c0187064d0061c047c018705d10061c06a40365) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x6f0049c0584012501e18266807860aaa01e1847480786057a01e1820480786002601e183ab80786057201e18259807860a7601e1845d8078610de01e1823f8078608fa01e1836380786050201e1816280786020601e1811780786027a01e181038078601fe01e1835580cf2012704090049c004c012706f10049c077c012702cf0049c2244012708e90049c2344012702a90049c1334012705550049c0af4012707570049c0ae4012704b30049c14ec012708bb0049c21bc012704350049c12dc012704750049c09a40127006f0049c1934012706690049c047c012700f70049c04f4012701c50049c06cc012702d50049c040c012706a50049c20a4012501df815c8077e096601df829d8077e099a) (ReplayFast.packedGroup 2 0x1df845d8077e020a01df84488077e11d201df84688077e10de01df821a8077e00de01df83268077e0cd201df808f8077e02c201df807b8077e0c6601df809e8077e038a01df819b8077e036601df833f8077e05aa01028049c2244012708e90049c2344012702bd0049c1024012700130049c1d5c012704350049c1bc4012701df0049c07840127))))
def a5 : List (Nat × Nat) := [(15,0x338146057028013405e02c), (28,0x28c122057028013405e02c), (53,0x7e82b4146057028013c09a02f), (55,0x4b81f80db05181f00e406e01780b403800e), (66,0xf003881b80d806102b814009e04d01800bc04000e), (73,0x12e078828c12206e02b814009e04d01780b404001c), (97,0x3fc1f40f106a033c17c0a3), (115,0x1dacc9417e07f02f414607d02b813c05e02c), (116,0x2e208003701840ae050027813404000e), (127,0x2c00a304001b80ae050027813405e020), (129,0x8f03e81b60bc05d828c0bc03a017808003800e), (196,0x25c0f005181f00dc06c02b814009e04d01780b404001c), (201,0xa303e015c0a004f02680bc058010), (239,0x25c0fc078036c1760a3037015c09e04d01780b404001c), (240,0x1fa0f105d82c014606e02b814009e04d01d00bc04001c)]
def s6 := carry4 6 s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits4 (runProg 6 (evenMask 34) (s5,get4 s5 0) p5).1 a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step5 {f : Nat → Bool} (h : Good4 f s5) : Good4 f s6 := splice4 h ok5

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p6 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x55f00eec15d403bb055d00eec15c403bb05ad00eec199c03bb056f00eec1c6c03bb083b00eec196403bb069900eec07b403bb057900eec07740b7d027f8343809fe1176027f8355809fe11d2027f8437809fe10ea027f8166809fe054e027f8259809fe0312027f8271809fe0e9e027f830f809fe10ce027f81a8809fe0682027f8194809fe0aea027f82ce809fe0246027f82c0809fe0ab6027f846a8136204af08bb012bc21bc04af03dd012bc224404af04b3012bc12e404af0845012bc0f8404af0583012bc0e3404af038f012bc0d0c04af0589012bc193404af06ad012bc155c04af08df012bc228c04af08cd012bc062404af04e3002e408860d62022183528088604ae022181418088604da05108107c10d4041f04b90107c2234041f05b90107c1b1c041f088b0107c12cc041f08450107c0f84041f08a50107c0f74041f05990107c0f64041f02bd0107c1d5c041f06b10107c1a94041f011f0107c039c041f02570107c0a0c041f026d02884039e11d200e780eb8039e117600e783268039e10de00e783e28039a023f0435008fc12e4023f05b9008fc0804023f04cd008fc1554023f08e9008fc16d4023f08bb008fc21bc023f02bd008fc0b1c023f04b3008fc2114023f03e1008fc12dc023f04b5008fc1ee4023f0683008fc1ae4023f0221008fc083c023f06bb008fc1b1c023f067f008fc081c023f05a9008fc1604023f0589008fc155c023f08df008fc21ac023f08a5008fc0f74023f0261008fc156c023f011f013fc043c04ff00d5013fc09a404ff0131013fc051c04ff018b013fc03ec04ff0759013fc0a7404ff046b013fc05240b650269845d809a6097202698375809a60c7602698436809a60652026980f48238a023f04b3008fc12e4023f0845008fc0f84023f08df008fc21ac023f08a5008fc0f74023f067f008fc1b44023f08bb008fc11d4023f05fb008fc166c023f02b9008fc047c04d3015b0134c20a404d306330134c1bac04d3068d0134c21b404d303190134c151c02b10261820580986081e05fa8107c0884041f08bb0107c1ee4041f06b90107c1a0c041f02010107c12cc041f020f0130c078404c3055b0130c091404c305070130c0adc04c306710130c19e404c301d90130c21ec04c3050101ce408860866022182ce80886044205668107c22ec041f07b90107c1ae4041f06830107c0804041f08e90107c12e4041f04350107c16d4041f086f0107c0af4041f02b30107c0b1c041f047f0107c11f4041f04b70107c12d4041f025f0107c083c04c302210130c08cc04c307570130c1f9c04c300130130c043c04c300d50130c098404d306df0134c04c404d301470134c062c04d300fb0134c1d6404d3029d0134c11ac04d3014902d940986053e0261845d809860d72026181638098604c2026981a7809a60c760269802d809a6027a01308130c22ec04c302c70130c080c04c303330130c1bac04c3069b0130c1fd404c302b10130c1a5c04c306990130c12fc04c3039b0130c07dc0641025f845d8097e0d72025f83418097e0402025f84748097e0972025f821a8097e0b6a025f84378097e086e025f82198097e1122025f82598097e108a025f81f08097e10d6025f82cf8097e114a025f81ee8097e0b32025f81ec8097e0b1e025f82c28097e0afa025f81228097e056e025f83388097e0cf2025f833b8097e10f6025f84428097e05c6025f81a38097e0b5e025f82808097e0ade025f80e88097e0a9a025f84578025a048b02b30122c11fc048b047d0122c08c4048b04b10119408860f720221821a808860972022182dc8088611d20221845d8088610de022181598088608fe0221823e8088611be022182ab808860b12022182c080886040e0221810780886046202218258808ca041f08bb0107c21bc041f02b70107c19c4041f06770107c1efc041f088504334081e0aea020782b88081e1176020782648081e0d8e020783668081e0cfe020782d48081e0aba020782e08081e02ba020783758081e02460632803ec22ec00fb086f003ec10dc00fb0891003ec12dc00fb04b5003ec11dc00fb0475003ec11cc00fb088d003ec167400fb08df003ec13f400fb0867003ec155c00fb0685003ec18ec00fb005b003ec162400fb00a1003ec160400fb0575003ec157400fb0571003ec199c00fb071d003ec15bc00fb054d003ec025c00fb05b1003ec01f4040f007102dd40806099a020182aa8080609720201821a808060b6a0201825b80806096a0201844b8080602f6020184758080602ee020180bc808060b62020183df8080603c20201812b8231a03c3043300f0c0af403c304b300f0c1d5c03c3056700f0c004c03c3040b02ad4077e056601df823f8077e08fa01df83638077e04fe023080c4c21bc031302c700c4c04f4031301cf00c4c04c40313044900e34058611760161843780586058e01618050805860282016180e8805860262016182258058608920161802c80586038e03588049c12cc012704b90049c2114012703e10049c1254012708a50049c0f74012706670049c1334012705550049c23a4012708bb0049c21bc012702c70049c11dc012704c90049c1704012703350049c15c4012705750049c1604012705890049c155c012708df0049c17ec0127059d0049c043c0127055b0049c04c4012707c10049c143411a9006f8441801be0966006f825c801be108a006f81f0801be092a006f8452801be07ba006f82cc801be07b2006f82c7801be0b0a006f82be801be0ae6006f8448801be11d2006f8468801be0cce006f845d801be10de006f821b801be086a006f823b801be020a006f80c4801be0126006f80f0801be00de01618326805860cd20161808f8058602c201df807b8077e027a01df809b8077e038a01df80d98077e05aa01df80818077e0cfe01df82e18077e0f5e02f280c4c22ec0313010500c4c2244031308e900c4c23440313047f00c4c11f4031301df00c4c0b5c031306c700c4c0a04031301890100c08bc0403015f0100c081c066d) (ReplayFast.packedGroup 3 0x1dd8452807760d8e01dd816680776117601dd81638077610de01dd812b8077603ba027f82a9809fe10f2027f816e809fe1116027f843d809fe089e027f8226809fe088e027f8326809fe0d0e027f80e3809fe1062027f80eb809fe0652027f8091804ca03bb02cd00eec1b1c03bb04b300eec12e403bb084500eec0f8403bb08a500eec1aec03bb067f00eec125c03bb026900eec0a7c03bb020900eec095c03bb08bb00eec21bc03bb043500eec0f7403bb06d300eec1b3403bb079b00eec1b4403bb02b500eec132403bb056d00eec11dc03bb024100eec23a403bb007d00eec16e403bb07bf00eec16a403bb06ab00eec1a1c03bb027f00eec042403bb08cd00eec155c03bb058900eec160403bb))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5d845d8017608ee005d823a8017608e6005d8031801760e9e005d802e804361036010d801180436080a05ba8031c154c00c702dd0031c0b1c00c700630086c04f4021b05310086c04cc021b079f0086c204c021b04130086c17bc021901dd810480776053e01dd835d807760cfe01dd824b8077604d201dd825980776097201dd84228077607c2) (ReplayFast.packedGroup 0 0x1760546))))
def a6 : List (Nat × Nat) := [(46,0x2c0034014609c04001c00c805e02e013809803e01e00bc05a02000f8074034004), (55,0x97036c1760a3037015c09e04d01780b404001c), (62,0xe800d4056028c13c06e02b80bc03400e), (73,0xf106d828c13808002b814009e04c01780b404001c), (115,0x1dace2e64a0b083f817a0a303e815c09e02f), (143,0x3a083c01760a302b814009e02f), (176,0x4bc1fc0a304f02000dc05702800f804000e), (196,0x23e0fe04001fc0dc06102b814007c020), (238,0x3f81e20ef06d835019e0bd05d828c136057), (239,0xff07e82f81760a3), (240,0x71606d028c0ae050), (256,0x2ec14606f02b814009e02f), (259,0x1dacbf00f005e82ec14607102f014009e02f), (263,0x38b9bb42c20d406782f41760a302b814009e02f), (272,0x1fe0f106d833c17a0bb), (290,0xdb05f02f01760a3), (303,0x1c5cdda6c505e02ec14607102b814009e02f), (304,0x1a70ce6065), (308,0x6b035019e0bb0518280138021)]
def s7 := carry4 6 s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits4 (runProg 6 (evenMask 34) (s6,get4 s6 0) p6).1 a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step6 {f : Nat → Bool} (h : Good4 f s6) : Good4 f s7 := splice4 h ok6

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p7 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d8375801760ade005d8120801760c52005d843a80176059a005d809d80176027a005d815a801760d76005d835880176054e005d825c8017608ee005d827e8017600ba01298031804a610ce012983ce804a6042a0129814f804a603f201298029804a6005a05be8031c23a400c701410031c04f400c706670031c22ec00c702a30031c04a400c706850031c1d3c00c7040704564017611d2005d8120801760d76005d8358801761176005d823f8017608fa005d83ab8017600ba00638031806060506018181518060602520181825d80606053e074e806ac0b3401ab018b006ac051401ab06d3006ac19fc01ab06c7006ac199c01ab06d1006ac0ad401ab06bb006ac18fc01ab04b3006ac12e401ab0845006ac0f8401ab0479006ac11ec01ab0553006ac21e401ab02df006ac13bc01ab0765006ac222c01ab023f006ac1d5c01ab0269006ac017401ab05a5006ac0b0401ab026d006ac237c01ab05f9006ac018c01ab0869006ac155c01ab0685006ac057401ab0589006ac19ac01ab0181006ac160401ab0659006ac0b2401ab021d02bc4024e09660093825c8024e108a009381f08024e114a009381ee8024e0cfe009383638024e1176009382648024e012600d582a98035610f200d5843280356111600d582ab80356024600d582c4803560b8200d582c0803560aea05708049c12cc012704b90049c2114012703e10049c2294012703dd0049c11040127067f0049c1b1c012708bb0049c132401270093006ac1fdc01ab08cd006ac156401ab0557006ac167401ab0589006ac222c01ab0581006ac048c01ab0575006ac15c40b81009384748024e0482009382668024e0d760093833f8024e057a009381348024e0eae0093821a8024e0f36009381668024e02820093809b8024e0882009383638024e0cce009383688024e11760093825c8024e096e0093825a8024e08ea0093804980356024200d58091803560e4600d582d480356111600d58185803560b7200d582ce8035603da00d580f7803560ab200d5803180356052200d58414803560aa200d583428035609ee00d5824080356021e00d5806a807760b9201dd82a68077608be05b08049c062c012701410049c0cec0127006f0049c024c03bb0661019b404360f36010d835d804360cfe010d815e8043604d2010d81208043603ba010d845d8043610de010d8259804360972010d84228043607c2010d84528043607ba010d826480436021a025782e08095e0ae2025782ba8095e0b02025782c48095e0aae0257846f8095e119a025782ce8095e04ae04d880eec22ec03bb086f00eec10dc03bb04b300eec12e403bb084500eec0f8403bb08a500eec0f7403bb059900eec0f6403bb058f00eec19fc03bb06c700eec224403bb047700eec11d403bb047300eec160c03bb02e700eec161c03bb032d00eec0e3403bb058900eec15d403bb012300eec155c03bb057100eec233403bb056f00eec136403bb013700eec077404df06650137c1d440e4101dd809d80776117601dd825980776097201dd84228077607c201dd84528077607ba01dd8448807760b0601dd82c4807760aae01dd8466807760cfe01dd8196807760d8e01dd81c680776024601dd815e807760eae01dd821980776059a01dd836880776056a01dd835d807760d6201dd83528077608fe01dd823e80776096e01dd825a8077608ea01dd817d8077603da01dd80f780776052201dd814980776105201dd82488077600a201dd824080776053e01dd82cd80776117e01dd825d80776021e01dd82e480776050601dd81648077609ca026e8086c10d4021b04b90086c1aec021b02cd0086c0af4021b04370086c10b4021b08bb0086c21bc021b067f0086c09a4021b02410086c043403bb059d00eec223403bb05b900eec1d5c03bb04b300eec211403bb03e100eec229403bb03dd00eec1b4403bb06b100eec0b1c03bb02a700eec11dc03bb08e900eec095c03bb013300eec1e7c03bb044b00eec112403bb010700eec233403bb087300eec09b403bb01dd0179c21ec05e706390179c073c05e705570179c1ef405e706070179c162405e7079d0179c16040ae9027f8032809fe0cb20076812bc23a404af06c7012bc222c04af08bb012bc21bc04af02b5012bc12cc04af01c5012bc04ac04af055b012bc083c04af07c5012bc041c04af026d0439404ae08b6012b822e806c2021b08bb0086c2244021b04770086c11d4021b04730086c237c021b04fd0086c1564021b00630086c155c021b07f70086c0a8c021b05890086c1364021b05810086c160c021b013d0086c0504021b05750086c1a14021b08e90086c199c021b074f0086c0164021b054d0086c15c4021b003f0086c0fbc021b056f02dd401760d76005d833f8017604d2005d8366801760d8e005d845d801761122005d8259801760972005d84228017607c2005d8264801760b4a005d82d08017611be005d8417801761116005d843d801760aae005d82ad801760c9a005d82c4801760b02005d82c1801760aea005d82ae801760ae2005d8333801760b82005d80918017600ba010d847480436024e010d83e0804360f3e010d8409804360ab207f6802ec22ec00bb06c7002ec168400bb088b002ec19fc00bb04c9002ec12cc00bb04b9002ec211400bb03e1002ec169400bb08df002ec155c00bb0589002ec160400bb0575002ec15c400bb05c1002ec048c00bb056f002ec1b3400bb055d002ec224400bb0583002ec1b4400bb04b7002ec12d400bb02cd002ec09bc00bb06b1002ec0a9c00bb087b002ec1ef400bb064d002ec13f400bb082f002ec1edc00bb06bb002ec09a400bb02cf002ec1e6c00bb0553002ec0b7c00bb023f002ec018c00bb012b002e4018e0972006384718219a00bb0553002ec0b7400bb0667002ec19fc00bb02b5002ec1ac400bb047f002ec11f400bb0477002ec11d400bb0473002ec017400c7029f0031c101c00c7003f0031c12ec00c705bb0031c0b5400c703ed0031c0fcc00c701c90031c07440a99) (ReplayFast.packedGroup 3 0x510094c18b40253029f03ce4017601aa005d8474801760966005d825c80176108a005d81f080176114a005d81ee80176059a005d80c5801761176005d802e804a60b12012982ab804a611be01298130804a6119a0129828a804a60ab601298092804a60f8a01298136804a60cc20872802ec223400bb00d5002ec23a400bb01c5002ec1b4c00bb067f002ec1b1c00bb02b5002ec22ec00bb04b3002ec12e400bb0845002ec0f8400bb04c9002ec160400bb055f002ec15d400bb0571002ec170400bb0123002ec1dfc00bb012b002ec16d400bb05b9002ec156c00bb005d0094c1454025301250094c1f140253026d0094c21cc025301070103401761176005d833f801760992005d82b8801760b82))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x13b002ec04dc00bb067f002ec1b4400bb02b5002ec1aec00bb06b1002ec22ec00bb02a7002ec12e400bb0477002ec132400bb005d0094c1674025306090094c184c025308df0094c15640253011b0094c155c025307f70094c1624025305810094c15d4025305710094c15bc025305c10094c1bac025307230094c20ec025301ef0094c0a4c0253) (ReplayFast.packedGroup 0 0xbb00d5002ec23a400bb0241002ec1e6c00bb))))
def a7 : List (Nat × Nat) := [(46,0xb083bc1a80cf05e82ec14608003e815805e02d), (49,0x74238b960038c16105181b809e02f016808003e004), (73,0xb083bc1a80cf05e82ec14608002e815c05e02d), (106,0xb083bc1a80cf05e82ec14608002b013805e02d), (134,0x3bc1a80cf05e82ec14608002e015c09e02d), (149,0x5f01f808003e81940b803c), (319,0x9402a00d003501800b4052008)]
def s8 := carry4 6 s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits4 (runProg 6 (evenMask 34) (s7,get4 s7 0) p7).1 a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step7 {f : Nat → Bool} (h : Good4 f s7) : Good4 f s8 := splice4 h ok7

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p8 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5d8445801760ab6005d8326801760246005d802e8049e0efe012782da8049e112e0127804c8049e059e012783078049e0596012780d98049e05aa012780618049e10f60127809381f12013308bb004cc1934013306610439401fe00e6007f827d801fe0aaa007f845d801fe11e6007f8205801fe0316007f833f801fe0d8e007f8259801fe0972007f8422801fe07c2007f8264801fe0672007f819d801fe0b82007f82da801fe0c9a007f82b8801fe00ba007f82ba801fe0b02007f82c4801fe0aae007f82c9801fe11be007f82ce801fe111a007f82ad801fe0b72007f844b801fe041e007f828a801fe0236007f80ee801fe0cc208728039c12cc00e704b90039c211400e703e10039c229400e703dd0039c19fc00e708bb0039c0a9c00e704c90039c01cc00ff05c1003fc0cd400ff0571003fc15d400ff0581003fc162400ff0557003fc215400ff08df003fc233400ff05fb003fc167400ff07b7003fc083c0ab500738474801ce02760073809b801ce0da60073833f801ce0da20073815a801ce117600738153801ce08ee0073823a801ce099200738259801ce0dd600738039801fe0b3a007f8304801fe11be007f82fc801fe0ab2007f82ab801fe0fee007f82a8801fe0b2e007f82c4801fe0e46007f815c801fe0f6e007f800d801fe0242007f82c0801fe1052007f815e801fe009e007f82ba801fe06b6007f8016801fe0ae2007f82df801fe0ade007f841d801fe0a8e01588039c23a400e701c50039c04fc00e701410039c1b4c00e7067f0039c1b1c00e706670039c0aa400e702b50039c22ec00e708910039c0a9c00e704b90039c12dc00e704b50039c11ec00e704b30039c223400e7088b0039c193400e701230039c1dfc00e7012b0039c16d400e705b90039c156c00e708970039c060400e705550039c215400e702df0039c0b7400e704cd0039c133c00e705570039c038400e707b70039c16cc00e705890039c01fc00e701570039c1c7400e7055f0039c023400e700990039c06c400e7068b0039c0f9c00e700650039c110c00e705ed00394060609660181815a806060d8e0181845d8060611160181832680606038a01818095806060ab6018180c5806060cfe018181538060600ba018180c0807b6041e01ed83db807b60aa201ed80ee807b60cc2087280eec12cc03bb02b500eec22ec03bb088b00eec193403bb01c500eec04ac03bb055b00eec075c03bb06d100eec1ac403bb06a500eec0b3c03bb060f00eec0b2c03bb01b300eec06c403bb02d500eec110c03bb00c300eec156403bb087b00eec23640eb50181825980606056a0181845d8060611160181832680606038a01818095806060ab601818474806060da201818358806060d4a01818083806060c2201818439806060f8a01818307806060186018181658060605aa01b28094c07140253067f0094c1b1c025302b50094c1aec025308bb0094c12cc025304b90094c2114025303e10094c11d4025304850094c120c025302ed0094c21ac0253089b0094c0ccc025303c50094c20a4025308df0094c1bac025301230094c04ac025305570094c1dfc0253055b0094c1624025305b50094c1604025305750094c15c40253056f0094c0354025305530094c23a4025308970094c018c0253034f0094c04a40303010500c0c23cc11110129844d804a603160129809b804a60e4601298181804a603d2012983a5804a60cc20872806ac12cc01ab04b9006ac211401ab03e1006ac21ac01ab08df006ac155c01ab0589006ac160401ab0575006ac15c401ab056f006ac22ec01ab0333006ac1bac01ab08e1006ac0bb401ab0483006ac125401ab0493006ac04fc01ab013b006ac0a9c01ab0477006ac11d401ab0473006ac0b7c01ab02dd006ac024c01ab07b7006ac168c01ab0889006ac037c01ab05bb006ac003c01ab0047002840176038a005d80c580176026e005d833f801760d8e005d833380176056a005d845d801760966005d825c80176108a005d81f080176054e005d825b80176096a005d823a80176059a005d802e80356092600d5824a80356090a00d5824180356113600d5819980356078a00d5841480356111a00d5809180356025600d583bf803560ab600d582da803560b7200d5806a804a60f6e012982d1804a6111201298479804a60252018182a98060605be0181816e80606082a0181806e806060eb2018182d98060602ae07368094c1e6c025306d10094c1aec025302410094c23a4025307230094c07bc060500d5825980356097200d584228035607c200d584358035611be00d581ed8035607b200d5844d80356111a00d5836380356078a00d5809f80356056a00d5845d80356012600d582a98035601ce00d5813680356023e00d58083821ca012704830049c199c012704b30049c12e4012708450049c0f84012704b70049c12d4012702dd0049c1fe4012704d70049c004c012708890049c16cc0127042502ff401760f36005d816680176038a005d809f8017603ae005d8363801760cce005d815480176056a005d8358801761176005d823f8017608fa005d825c80176096e005d825a801760966005d802e8024e057a0093821a8024e10de00938049803560eae00d582da80356021a00d582a98035610f200d5816f8035605ba00d583b280356111a00d5844580356047600d582268035609ae00d5829d803560b7200d58095803560c7200d5815c803560ab600d581418035604da00d582d980356097600d5843f8035610e600d5803f8035602a600d5825480356047200d581498022a00bb079b002ec04ec00bb0137002ec19fc00bb06c7002ec1b4400bb02b5002ec1aec00bb06b1002ec22ec00bb02a7002ec12e400bb0477002ec035400bb0241002ec23a400bb005d0094c0f0c0253088b0094c0cec0253059d0094c184c025306eb0094c0474025308df0094c1564025305570094c1fdc025305890094c1c8c025305810094c0c2c025305750094c07bc025302930094c01440253062d0094c0a7c0f39) (ReplayFast.packedGroup 3 0x557009fc1624027f0581009fc15d4027f0571009fc15bc027f083b009fc1924027f0891009fc160c027f0061009fc1cbc027f08b7009fc23a4027f04fd009fc1f84027f0475009fc11cc027f007b009fc002c027f080b02dd4049e1176012782ce8049e10ce0127831d8049e11220127846f8049e0aae012782c48049e0b06012783448049e0b02012782ba8049e0ae2012782b78049e11360127827e8049e0fc20127823b8049e08ea012782398049e0e9e012784168049e100605ba8039c10e400e7043503094017600fe005d80398017609f6005d82aa801761176005d8479801760816005d847480176038a005d80c5801760d8e005d836880176056a005d8358801760d4a005d825c801760966))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x5847480016116e0005845d800160c120005844d800160ab2000583fb8001608ee000582c0800160aea000582b8800160ade0005841d800160c92000580148001609fa000583f08001608ea0005823980016000a000d8285800360aa2000d8006816ea027f08bb009fc1824027f089b009fc1674027f0559009fc1fdc027f0477009fc237c027f) (ReplayFast.packedGroup 0 0x58448800160b3a0005846f800160aae000582c4800160b06))))
def a8 : List (Nat × Nat) := [(2,0x1bb02200a3048013c05200d), (46,0x6ed0b0835017a0bb051813c05e02d), (57,0xdd8073), (63,0x16106a02f41760a302780bc05a01c), (73,0xe847170e384b01aa0a302b80f005e02d), (76,0x37685c01e00a303e81b80a002d), (106,0x1d08e2e1c70b0835414609c02e00f005e02d), (147,0x1bb023c0a304f017807600e), (148,0x16106a833c17a0bb051820005e02d), (159,0x376047c14609002780f807602d)]
def s9 := carry4 6 s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits4 (runProg 6 (evenMask 34) (s8,get4 s8 0) p8).1 a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step8 {f : Nat → Bool} (h : Good4 f s8) : Good4 f s9 := splice4 h ok8

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p9 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1df008ac08ec022b029f008ac222c022b0365008ac0d3c022b06f7008ac1bbc022b0101008ac0c0c022b0873008ac0ccc022b010b008ac048c0f21010d83438043610f6010d8345804360d12010d834280436056e010d823f8043608f2010d825c80436096a010d823d8043608e6010d825980436022a010d8086807f60aa601fd80fe808760eca021d80f18087606ca021d81cd80876069e021d830a808760e02021d812e80876045a021d811580876043e021d810e8088603ee0221813a80886052202218164808860a7e02218131808860492022180f48088604da024280fec154c03fb02df00fec11ec03fb039900fec0d8c03fb034b00fec1c0403fb085300fec05ac0c0101e382598078e097201e384228078e07c201e384528078e07ba01e382cc8078e07b201e382c78078e0b0a01e382be8078e0d0e01e3843d8078e056e01e380ef8078e111601e383428078e0dbe01e381548078e117601e3823f8078e08fa01e3823b8078e08ea01e382398078e09de01e383b28078e0a1a01e383ab8078e0a7601e381608078e048a01e381418078e044201e382a28078e057201e383528078e0cfe01e3825d8078e0a2201e384398078e10fe01e3814f8078e095201e381048078e0f3601e380ae8078e047201e381aa8078e06a201e381718078e065201e381878078e069a01e382d78078e052601e382788078e024601e382b78078e0e6205ba8086c1a1c021b087b0086c0adc021b06850086c1a24021b068b0086c0454021b01df0086c222c021b06e10086c1b7c021b06d90086c22ec021b04b30086c12e4021b08450086c0f84021b047f0086c11f4021b010d00f1c18fc03c7064300f1c1d7403c7023100f1c091403c7055700f1c0b5403c7085500f1c237c03c7086b00f1c223c03c7059f00f1c229403c705b500f1c046c03c703dd00f1c098403c708cd00f1c156c03c7062b00f1c225c03c7018b00f1c071403c7009900f1c06cc03c702cf00f1c152403c7026d00f1c0b2c04e1010d83438043610f6010d815b804360d0a010d8344804360d16010d808a8043603be010d8445804360dc2010d836f804360db6010d836c804360cce010d8446804361176010d8259804360972010d84228043607c2010d823f8043608f2010d823e8043608f6010d80868078e073e01e381cd8078e073a01e382c68078e06be01e382da8078e114a01e382ad8078e0aae01e3810e8078e07ba01e3844b8078e10aa01e3846f8078e119a01e381648078e033601e3824b8078e0b3e01e3808d8078e0c5601e380c58078e038a01e3802e8078e0eb201e381188078e059e01e382a48078e0cda01e381368078e05aa01e381388078e059601b280cdc12cc033704b900cdc2114033703e100cdc1d5c033705a500cdc091403370221008f404361176010d823f8043608f2010d823d8043604ae010d8116804360456010d814d8043605a6010d813a804360f8e010d80868066e0e22019b81b28066e069e019b80c68066e043e019b810e8066e03ee019b81488066e0592019b81908066e033601e3808b8078e033a003a8086c0a6c021b08bb0086c12cc021b04b90086c2114021b03e10086c11fc021b04790086c11f4021b04770086c11ec021b04730086c1d5c021b02450086c0a0c021b06a50086c19fc021b04bb0086c0824021b04ad0086c0ca4021b033f0086c07f4021b08670086c1444021b01230086c087c021b01e30086c1694021b010d030040456117601158259804560972011584228045607c20115823f8045608f20115823d80456074e011582b08045606c2011581cb80456069201158452804560aae011583808045604ae011581ee8045610aa0115846f80456043e0115810e80456045a01158115804560eae01158451804560b4a0115814880456059201158246804560536011580fb8045605a60115816080456119a01158437804560b360115818f80456117e0115808a817620477063d011dc12cc047704b9011dc2114047703e1011dc2294047703dd011dc220c047701df011dc1d5c0477088b011dc095c0477058d011dc08ec04df05570137c1e540b250257823f8095e08f60257813b808aa04770881011dc0a7c047708bb011dc0d1c0477058d011dc0d7c04770203011dc155c047706f7011dc0cbc047708cd011dc0bf404770123030d4081e09660207825c8081e108a020781f08081e096e0207825a8081e11be020784358081e111e020784528081e0b6a020781ee8081e0b66020781308156a03db02ab00f6c1acc03db08bb00f6c0b1c03db047700f6c11d403db047300f6c167403db060900f6c1f8403db089b00f6c237c03db04fd00f6c156403db055700f6c162403db056100f6c160403db088100f6c15d403db020300f6c15c403db086700f6c15bc03db08ab00f6c16ec03db083b00f6c01a403db06f702bc40776117601dd823b807760b3a01dd846f807760aae01dd82c4807760b0201dd82ba807760ae201dd82b780776107601dd8324807760c1201dd844d807760ab201dd8005807760fee01dd800281cba030301e90473400660556001982ce8006611be001982ab800660b12001982c0800660aea001982b8800660ade001980058006611d20019844d8006609fa001983f08006611220019823b8006608ea0019823980066012e001982a68006611a200198040800660aba001982dd800660e0a00198034815e2001b06b30006c18f4001b047f0006c11ec001b058d0006c07ec0459000b844d8002e0c12000b82ce8002e10f205648002c22ec000b04770002c1674000b08df0002c155c000b05890002c1604000b05750002c15c4000b056f0002c20ec000b06490002c22dc000b06090002c226c000b05590002c1fdc000b08910002c160c000b08e90002c13f4000b07e10002c11e4000b04750002c1324000b047b0002c11cc000b08b30002c00a4000b05bf0002c0a44000b00050005c15e4001707030005c087c001707050005c1574001700190005c002c001b05510006c00040b75) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xf58086803d60c7a00f58343803d610f600f58345803d60d1200f58342803d60dc200f5836d803d6056e00f58333803d6111a00f5845d803d6096600f5825c803d6108a00f581f0803d608fe00f5823d803d6022a00f581d3803d6075a00f582b0803d6075200f581b0803d6072e00f581a4803d6114a00f582da803d60aae00f582ad803d60dee00f58377803d604ae00f58116803d6045600f581ee803d610aa00f5846f803d605fe00f58439803d6053600f580fb803d605a600f5813a803d6114600f582d2803d6021600f5818f803d60f8e00f58475803d610de00f58088803d6105600f58281803d6028e00f580c5803d60bae00f582fd803d601ea07b0808ac1af4022b08bb008ac2204022b) (ReplayFast.packedGroup 2 0x78e021a01e383448078e01ea01e384748078e022a01e384418078e0aa601e3831e8078e0d0e01e3843d8078e0d1601e3815b8078e03c601fd83ab807f604ae0398808ac12cc022b04b9008ac2114022b03e1008ac0e9c022b0561008ac0e8c022b08a5008ac155c022b03dd008ac228c11bd))))
def a9 : List (Nat × Nat) := [(2,0xdd8110051824009e00d), (5,0xdd804e), (6,0xc900d7058828c13e036), (12,0x37604b81620a303700f807602f), (122,0x1bb414603f01780b405000e), (134,0x1bb41600a301f80bc05a028), (138,0x5d028c09c03a), (192,0xd4067832014609f04e824403c010), (205,0x3a09b141fe0d606a033c17c0bb051814009e02f), (238,0x6ec088028c12002f), (241,0x1bb41a80a301f80bc05a028), (246,0x1bb01620a304e81b809e03e01d00bc04e00a), (259,0x6ed339828c0d4066), (299,0x3fc1ae0be05c02dc146036)]
def s10 := carry4 6 s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits4 (runProg 6 (evenMask 34) (s9,get4 s9 0) p9).1 a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step9 {f : Nat → Bool} (h : Good4 f s9) : Good4 f s10 := splice4 h ok9

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p10 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x10b82df8042e08b6010b81f18042e0856010b808b8042e0fe6010b80978042e10de010b80968042e0882010b82f88042e000e010b80a6801da01eb08bb007ac194401eb0003007ac199c01eb02c7007ac224401eb04c9007ac23a401eb00f50085c155c021705890085c1584021705810085c198c021708ed0085c15d4021705130085c15c4021707f30085c045c0b7d00f58474803d6117600f58328803d6000600f58333803d6058e00f58448803d6096600f5825c803d6108a00f581f0803d611be00f58130803d6111e00f582d2803d60ab600f582da803d610de00f58088803d6112e00f583f9803d611da00f5834e80e420007088d0001c22ec000704b30001c12e4000708450001c0f84000702a70001c11dc000702b70001c1b6c000706df0001c1b84000706850001c1a1c000706890001c1a2c0007087b0001c03d4000700030085c0e9c021705610085c0e5c021703490085c0454021708a50085c155c021700ad0085c23a4021703dd0085c2154021708df0085c1d5c021705990085c23340217050d0085c1694021703d90085c162c021705810085c15d4021705710085c15bc0217010b0086c18f4021b07130086c1c54021b031f0086c0e44021b082b0086c04dc021b01390086c1c94021b083b0086c151c021b07d30086c1eb4021b03310086c0a440a3d010b82598042e0972010b84228042e07c2010b81d38042e114a010b81ee8042e0b32010b81ec8042e0b16010b82c08042e0aea010b82b88042e0ade010b845d8042e072e010b80568042e0ac2010b82ab8042e11be010b82d28042e10de010b83ab8042e0582010b808a8042e119a010b842a8042e11d2010b823f8042e08ee010b823d8042e045a010b81158042e0536010b80fb8042e05a6010b813a8042e063e010b83e38042e022e010b84158042e026e010b809c8042e0bae010b83928042e0076010b845f8042e1076010b81488042e048e010b847781eb2000700f50001c1a1c0007087b0001c1a2c000706890001c1a14000706e10001c1b7c000706db0001c1b64000702b70001c199c0007088d0001c22ec000702c70001c12cc000704b90001c2114000703e10001c0a9c0007047f0001c11f4000704c90001c077c0007088b0001c000c021708a50085c0f74021705990085c0f640217010b0086c04340237018d008dc1d5c023702bd008dc095c0237039f008dc0e740237058d008dc1644023705b5008dc156c02370557008dc160402370855008dc237c023708a3008dc15d402370515008dc233402370897008dc049402370571008dc046c033704d900cdc04ec0337018b00cdc07140337005d00cdc02640337023100cdc08cc0337054900cdc0b540337029f00cdc080c033705df00cdc06cc033707b700cdc17040337025500cdc1a7c0337060b00cdc0b2c0337059500cdc0a4c0471018d823f8063608fa018d814180636041204ba8086c12cc021b04b90086c2114021b03e10086c2294021b03dd0086c22ec021b04c90086c15b4021b03470086c16b4021b08670086c095c021b05750086c1604021b05890086c155c021b08550086c228c021b08cd00cd4042e0966010b825c8042e108a010b81f08042e111a010b83338042e056e010b836c8042e0db6010b836f8042e0dc2010b83428042e0d12010b83458042e0d0e010b843d8042e01ea010b80ef8042e1116010b80018042e114a010b81ee8042e1176010b81638042e0992010b82b68042e08fe010b823e8042e08f6010b831f8042e0462010b81228042e05aa010b83ab8042e057a010b808580436068e010d82d68043610ce010d8389804360e2a010d837d8043604ee010d82ba804360a2a010d818d80436068a010d83e3804361042010d82c0804360236010d808b80436031a010d8251804360b12010d80da8043605be010d82ab80436038a010d82a980436119a012e8085c2234021706670085c0adc021706d90085c1b6c021706df0085c1b84021706850085c1a240217068b0085c1a1c0217087b0085c03d4021701df0085c222c021700030085c18fc021702450085c1d5c021702bd0085c11f40217047f0085c08cc0217029f0085c19040217063d0085c12cc021704b90085c2114021703e10085c2294021703dd0085c1664021703d90085c22ec021702a70085c11dc021702030085c1edc021700ad0085c0e7c0217039d0085c1634021705910085c0cbc021705b50085c156c021705570085c1604021701230085c164c021708550085c237c021705fb0085c15d4021707950085c1454021708f30085c15c4021708e90085c18ac021708970085c1e14021707910085c15bc0217018b0085c0a4c0217083b0085c0264021702490085c07a403dd00ad823f802b608f600ad813b802b603f608208001c077c000708bb0001c11fc0007047d0001c1c440007039b0001c0d3c000702ad0001c0194000700030056c18fc015b06410056c1c4c015b06fb0056c08c4015b01010056c0c84015b07c70056c0b54015b03330056c0634015b01230056c00b4015b01b50056c06fc0159000382598000e0972000384228000e07c2000384358000e11be000382ab8000e0b12000382c08000e0aea000382b88000e0ade000383888000e00ca000381cd8000e11c2000381768000e09060003845d8000e08ee0003823a8000e08e60003825f8000e09820003814d8000e03ee000381698000e04ea000381908000e0f8e0003808b8000e0d2a000380ce8000e033e0003801d8000e0ffe000380018042e0026010b84448042e0b76010b8211813d201eb0687007ac21ec01eb068b007ac1a2401eb0685007ac0adc01eb08bb007ac0b1c01eb047f007ac11f401eb04b9007ac043401eb063d007ac1b4401eb00f50085c0a54021708e90085c154c021701150085c2204021702310085c078c021704850085c120c021703650085c0d3c021704bf0085c1304021703b50085c1854021706f70085c1bbc021702110085c0a2c021703030085c21cc021702430085c042c0495) (ReplayFast.packedGroup 3 0x8d0086c023c021b02cb0086c108c021b02930086c1544021b07e50086c1d94021b053b0086c1514021b02390086c12a4021b04a70086c1e74021b023f02884042e07ba010b82598042e0972010b84228042e07c2010b842a8042e114608de807ac223401eb06fb007ac1f1c01eb0715007ac1c4c01eb0701007ac0f7401eb02b1007ac000c01eb0667007ac12cc01eb04b9007ac211401eb03e1007ac03d4021701150085c01ec021706630085c042c021b05570086c2154021b08a3046f4042e0562010b845d8042e0ca2010b83358042e028a010b80678042e019a010b81548042e058e010b82648042e0b12010b83ae8042e0b02010b82af8042e0aea010b80328042e0ae2010b80468042e011e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x2bb0086c096c021b04b30086c12e4021b08450086c0f84021b08a50086c190c021b06410086c0ac4021b066f0086c0a8c021b06670086c0aa4021b02a70086c11dc021b04730086c154c021b01150086c0b7c021b007b0086c198c021b066b0086c033c021b010b0086c155c021b05890086c1d74021b05810086c157c021b05750086c0194021b) (ReplayFast.packedGroup 0 0x21b08bb0086c23cc021b))))
def a10 : List (Nat × Nat) := [(1,0x6ed05180fc05e02d), (86,0x1fe0d705b828c13e036), (122,0x3769ac01bc0d605d02e416e0a303f01680a003601780b404001e), (133,0x35819cc14604e), (134,0x7f836c1a80ba05c82d014609f040014409c03e01b00bc05a020), (198,0x1fe0db05f02ec14609f)]
def s11 := carry4 6 s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits4 (runProg 6 (evenMask 34) (s10,get4 s10 0) p10).1 a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step10 {f : Nat → Bool} (h : Good4 f s10) : Good4 f s11 := splice4 h ok10

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p11 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8bb0057c1934015f02a30057c199c015f047f0057c11e4015f04770057c1324015f04730057c1484015f02170057c1e64015f00b10057c1704015f06eb0057c048c015f00cf0057c0b44015f02270057c0a64015f00c70057c032c015f009f0057c0304015f066b0057c1864015f00af005e4031e117600c783758031e08ee00c783938031e009e00c780298031e107600c781f18031e001e00c782038031e03d208568058c11fc016304790058c1b54016301f501144028e0cde00a3816c8028e0d2e00a38051802c6017a00b18069802c6018a00b18063802c60cd600b1804b802c6054a00b18166802c60a4200b18146802c6053600b18169802c201a306ff0068c1bf4118100cf803d8033e0c9a00cf83338033e0dd600cf80918033e036a00cf80e18033e037a00cf80e08033e0cd600cf830c8033e015e00bc8066c0a64019b067b0066c1b0c0a8500c9812d803260cde00c9816c80326054600c9810a80326042600c98354803260962028e8055c1254015708bb0055c1ae40157064d0055c21cc0157088b0055c09f40185008f84748023e0006008f83338023e1176008f84488023e0972008f82598023e075a008f81748023e0752008f818b8023e0b16008f81988023e05fe008f82da8023e0ab6008f82c08023e0212008f83908023e112e008f82ba8023e013a008f82b88023e012e008f82a68023e0ade08ae8046c12e4011b04770046c07a40ff9003d8157800f200ef025b003bc19bc00ef0205003bc19ec0a41003d8446800f60cce003d8001800f6000e003d8032800f60eae003d812d800f60966003d825c800f6108a003d81f0800f6114a003d8337800f61176003d823f800f60992003d823d800f6045a003d8115800f60536003d80fb800f605a6003d813a800f6007a00778375801de0c9200778346801de063200778178801de0b7e00778102801de0ae2007783f6801de0aea0077842a801de0b02007782ab81622007b088d001ec1f1c007b008d001ec19bc007b018d001ec00f400ed008d833780236031a008d812d802360582008d8151802360e1e008d8331802360cd2008d82b080236022a008d8198802361116008d82ab80236040a008d833d8023604a2008d813e8023610aa008d810b80236047a024c803bc22ec00ef0651003bc0f7400ef02c7003bc224400ef04b3003bc12e400ef0845003bc0f8400ef04c9003bc16fc00ef0325003bc0c7c00ef0323003bc15c400ef05b5003bc156c00ef0575003bc160400ef0589003bc155c00ef08df003bc042c00ef05a5003bc23a400ef08cd003bc225c00ef086f003bc044400ef08d1003bc05040261003d845d800f6111a003d83e3800f60ca2003d8001800f60cce003d8163800f60966003d825c800f6108a003d81f0800f608fe003d823c800f6022e003d8347800f60cd6003d8064800f6019e003d8068800f601a6003d80a2800f60342003d801e801de03320077814c801de05a20077803b80236044e008d82af802360bf2008d82c4802360b4a008d82ab8023610de008d82ea8023610aa008d80858023601e20130803bc12e400ef088d003bc1f1c00ef068f003bc22ec00ef0117003bc194400ef0199003bc11c400ef05b5003bc12cc00ef04c7003bc156c00ef0299003bc065c00ef066f003bc063400ef025b003bc000c00ef0667003bc0aa400ef0891003bc12dc00ef04b5003bc1a5400ef002d003bc02a400ef00ab003bc222c00ef0673003bc09f400ef0511003bc0b3400ef00770046c0cc4011b007b0046c02f4011b008d0047c026c011f04690047c117c0b6500778102801de0cf600778365801de04a208048032c19bc00cb02a90032c22ec00cb04b70032c11d400cb04b30032c126c00cb04850032c127400cb07110032c0e6c00cb04bf0032c130400cb069d0032c0a6c00cb01f70032c0b4c00cb02750032c0c8400cb07c70032c1a3400cb01170032c1a6400cb06510032c19ac00cb00c90032c068400cb003d0032c1a5400cb002d0032c0f1400cb03330032c1b2c00cb06730032c0a1400cb067b0032c210c00cb04e90032c1bc40c89000783378001e0006000783338001e11760007823f8001e08fa0007831f8001e000e006581598019603be006580c680196046600658445801960eae006583f380196053e00658101801960c9a0065833480196073600658199801960e26006583758019602460065841380c82000f02b10003c000c000f06670003c0aa4000f088d0003c22ec000f04b30003c12e4000f08450003c0f84000f00f50003c120c000f07110003c0e9c000f039b0003c1a74000f007b0003c1c04000f07130003c1bec000f03650003c0c84000f07c70003c0194000f068d0003c1944000f066b0003c0334000f00cf0003c0234000f008f0003c10ac000f08890003c001c00ef014d003b403d6056200f58337803d6054600f58001803d60cce00f5845d803d6112200f58259803d6097200f58422803d607c200f58452803d60eae00f581ee803d604b600f582cc803d607b200f5807a80436072e010d81cf80436073a010d82c6804360b22010d8331804360b6a010d82ad804360aae010d82c08043610aa010d8085804360aea010d847480436112e010d84688043601a2010d80868046e0cd6011b835c8046e0c9a011b84398046e1116011b813e8030a021b058d0086c155c021b08550086c22ec021b02a70086c1bac021b06490086c0cbc021b07d3017e403d60eae00f5812d803d60cde00f5845d803d6099200f58389803d601ea010d8375804360c92010d8346804360b7e010d818c8043605e2010d82b880436040a010d82ba804360fda010d82c08043610aa010d82ab8162201eb08bb007ac223401eb06fb007ac1f1c01eb0651007ac1c5401eb0757007ac096c01eb02c1007ac12cc01eb04b9007ac211401eb03e1007ac229401eb03dd007ac0ac401eb02a3007ac0b6401eb0003007ac199c01eb0891007ac03d4021b010d008dc23a4023708cd008dc17f402370557008dc23b40ac1) (ReplayFast.packedGroup 3 0xcf82d98033e0ab600cf828d8033e025600cf83ca8033e038a00cf82d28033e088e01328065c12cc019704b90065c2114019703e10065c237c0197010b0065c21ac114900c1827c80306112200c180b78030602ce00c182c180306040e00c182ab81622017b0241005ec08fc017b02df02a9402be05b200af8251802be094a00af816f802be051a00af82a9802be048205548051c22ec0147064d0051c19bc014706670051c2244014704770051c11cc014705890051c1634014705610051c16040147007b0051c15d4014705710051c028c015f055f0057c02bc017b0717005ec1904017b07990290402be08fe00af823c802be08ee00af8057802f60d7600bd8066808a2015f056f0057c01ec015f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xf18422803c607c200f1825b803c6096a00f1827c803c602ea00f182d9803c60ab600f18205803c6081e00f181db803c60eca00f18444803c6114a00f18067820ba01a7077f0069c076c0a4d00cf82a98033e05ba00cf845d8033e111600cf83268033e058e00cf82598033e097200cf84228033e07c200cf825b8033e096a00cf84478033e0b6a) (ReplayFast.packedGroup 0 0xf18448803c6019600f182ab803c60b1200f182c1803c60aa600f18259803c60972))))
def a11 : List (Nat × Nat) := [(3,0x6ed07f83581720a304f80d805e02d), (30,0x37683fc1ac0b7051827c05e02d), (50,0xe820ff06a82e014609f01f00d806002d), (59,0xff06d827c13a096), (70,0x35019e0be051827c12c091), (71,0x1bb4c940ba051827012004f01d00dc05e02d), (81,0x19202000ff07e03781ac0d405d02d814609f04d01f40f403e01e00bc05a00e), (85,0x1bb41fe0db06782f8146081), (87,0x4001fe0de06b82f812e08f), (88,0x1700b50518274132034), (94,0x3bc19e08f), (96,0x6ed05181fc0e206f), (99,0x16002380a304f827011e05c01e00b403a014), (100,0x1fe0ee06d827c12c08e), (101,0x19cc14604e), (102,0xd4050827c12a092), (103,0x3769b14d600fc05181a80cc05e02e0138078020), (104,0xc900f905d02e416c0ae05601e807800e), (105,0xfc04001fc0fa07302f017007c01d), (120,0x1d08dda0fc05181fc0de05e02e0138078020)]
def s12 := carry4 6 s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits4 (runProg 6 (evenMask 34) (s11,get4 s11 0) p11).1 a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step11 {f : Nat → Bool} (h : Good4 f s11) : Good4 f s12 := splice4 h ok11

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p12 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5890097c1314025f06cd0097c1604025f025d0097c1574025f07ed0097c04a4025f052f018140496117601258445804960c9a012580868049605420125808d804960aaa012580978049611be01258092805360aae014d82b7805360b12014d82b8805360b0205748097c12cc025f04b90097c2114025f03e10097c2294025f03dd0097c1664025f03d90097c163c025f088d0097c2244025f047f0097c11f4025f04770097c223c025f05150097c167c025f05b50097c16e4025f012f00a6c0e1c029b034300a6c0e0c029b058700a6c143c029b067700a6c08cc029b07ed00a6c0634029b06a500a6c1b34029b02fb00a6c21ec029b078302ae404be0966012f825c804be108a012f81f0804be114a012f81ee804be0b32012f81ec804be1176012f8445804be0c9a012f8446804be025e014d82c4805360b16014d82ab80536119a014d8130805360f3e014d82ad8053603ae014d810780536113202448097c12cc025f04b90097c2114025f03e10097c2294025f03dd0097c22ec025f088b0097c1934025f06eb0097c1324025f056d0097c11dc025f05810097c15d4025f05710097c16b4025f056f0097c143c025f012d0097c1584025f03a90097c155c025f055b0097c2334025f08970097c1e7c025f01370097c075c025f01470097c1cbc025f00fb0097c20ec025f044d0097c1fb4025f066f03ad404b60b02012d82ba804b60ae2012d82b7804b608fe012d823e804b60972012d823b804b60cee012d8119804b60fda012d80c6804b60d4a012d835d804b60d9a012d845b804b61076012d839481572024b08bb0092c1bac024b08910092c12e4024b04770092c237c024b08670092c1564024b05570092c143c024b07f70092c1624024b05610092c1e7c024b05830092c19dc024b01370092c1cbc024b07ed041d4046e0966011b825c8046e108a011b81f08046e054e011b827d8046e099a011b83db8046e0a2a011b82ac81542021b04b30086c12e4021b08450086c0f84021b04c90086c15b4021b08910086c11fc021b047d0086c154c021b00cb0086c036c021b01150086c155c021b05890086c1604021b05830086c15d4021b05ad0086c19dc021b02330086c1b34021b055d0086c000c021b00f10086c0634021b07570086c167c021b04ef02b2402fe0e1600bf845d802fe0c9a00bf8091802fe038a00bf8095802fe027600bf80a1802fe019600bf82ab802fe0b1200bf82c0802fe0aea00bf82b8802fe0ade00bf8448802fe0b0600bf82a9802fe0dd600bf8150802fe08f200bf823e802fe08ee00bf8029802fe00a200bf8149802fe01be00bf8007802fe001200bf81fb802fe0aba00bf841d802fe0dea00bf83bb802fe097a00bf8366802fe0d9e00bf8165802fe022a00bf82af802fe036200bf8344802fe015200be806fc111401bf0403006fc0f9401bf0477006fc11d401bf0473006fc215c01bf05bb006fc13bc01bf04f1006fc0b040ead002382c08008e0aea002382b88008e0ade002384488008e0b060023823b8008e08ea002382398008e0546002383a78008e103600238011816ea01bb04b3006ec12e401bb0845006ec0f8401bb00db006ec229401bb00cb006ec155c01bb0589006ec160401bb0575006ec15c401bb056f006ec224401bb0583006ec154c01bb02dd006ec22ec01bb088b006ec048c01bb070b006ec193401bb088d006ec1bac01bb02a1006ec0b1c01bb04c9006ec15b401bb02a7006ec11dc01bb0475006ec11cc01bb02b9006ec104401bb07b7006ec1d5401bb083d006ec10d401bb0437006ec1fc401bb0447006ec135c01bb044d006ec16e401bb05bb006ec04cc01bb00cf006ec004401bb01d7006ec04ec01bb01c5006ec055401bb0051006ec06cc01bb0045006ec00fc01bb046f006ec158401bb05ad006ec18e401bb067700c64036e019600db82ab8036e0b1200db82c08036e0aea00db82b88036e0ade00db84488036e0b0600db82a98036e05ba00db845d8036e111600db80918036e0e1600db83268036e0dd600db81508036e058e00db82598036e097200db84228036e07c200db82648036e0ada00db81538036e08fe00db823e8036e08ee00db823a8036e08e600db82418036e05da00db84708036e01b600dd800980376111200dd8207803760f6e00dd821280376084600dd82ad80376086a00dd83f880376088e00dd82da803760b7600dd80998037601aa00dd809d80376038a00dd81b98037600a200dd80d980376008a00dd801f8037605aa00dd81d3803760b5a00dd8366803760cee0230806dc12cc01b704b9006dc211401b703e1006dc238401b702ed006dc125401b70493006dc032c01b70557006dc162401b70581006dc15d401b70571006dc15bc01b70553006dc0b7401b702df006dc22ec01b70123006dc1c2c01b7064d006dc1bac01b702a1006dc12dc01b704b5006dc11dc01b70475006dc11cc01b7040b006dc23cc01b700db006ec037c01bb00dd0086c156c021b079f0086c168c021b05bb0086c04ec021b04390086c011c021b05b50086c0144021b05b30086c0fe4021b01a702ef403c60aa600f1816e803c6117600f18375803c6111600f18385803c6024600f1843d803c6097200f18326803c601a600f182da803c601e2010d8163804360966010d84228043607c2010d825b80436096a010d845280436021a011b84178046e0eaa011b82ad8046e022e011b80998046e0a3a011b80eb8046e0346011b80e38046e08ca05b2808bc10fc022f0413008bc15640aa1010d82a98043605ba010d845d804360dd6010d8445804360e16010d80918043610f6010d825c804360c9a010d8069804360b6a010d8078804360542010d8163804360966010d84228043607c2010d81538043601ea010d8067804360346010d828e80436088e010d8209804360b4a010d83db804360f2a0550807ac154c01eb02dd007ac0b7c01eb04b3007ac12e401eb0845007ac0f8401eb02a7007ac135c01eb00dd007ac169401eb07b7007ac1e540aa1) (ReplayFast.packedGroup 3 0x15581d4805560ab60155844b8055611760155816380556056e01558337805560d6e0155843d80556072e01558355805560a02015580ea8055603ae0155807d80556088e013080a6c12cc029b04b900a6c2114029b03e100a6c11fc029b047d00a6c1b1c029b023300a6c08bc029b067700a6c0a04029b059f0433404be08fe012f823e804be074e012f81a7804be0d8e012f833b808ca024b08bb0092c1bac024b02c70092c12cc024b04b90092c2114024b03e10092c2244024b047f0092c11f4024b04b70092c222c024b010d0092c1934024b01250097c124c025f04950097c120c025f03850097c21ac025f03a70097c0d3c025f06010097c237c025f06770097c155c025f04bb0097c2274025f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x3ad00aac16d402ab04b300aac0ea402ab055b00aac166402ab03d900aac162c02ab089100aac0e0c02ab08bb00aac0b1c02ab08cd00aac225c02ab015500b3c1fb402cf08b700b3c0bfc02cf04d500b3c027402cf00fd00b3c04dc02cf009700b3c03ec02cf06e100b3c111c02610155825c80556075a015582da805561122015581c1805560966) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x12f00aac229402ab03dd00aac053402ab056100aac0d2402ab055700aac215402ab08df00aac143c02ab051500aac042c02ab056100aac155c02ab085500aac12e402ab) (ReplayFast.packedGroup 0 0x97c12cc025f04b90097c2114025f03e10097c11dc025f))))))
def a12 : List (Nat × Nat) := [(17,0x62008f028c0bc02000f8068024004), (95,0x2c20fc06a028c0fa072027013003a01a), (109,0x1bb41f80d5051817809c01d), (110,0x1bb41f80a302f013809a01d), (111,0x5800e38350146072032013002a00a), (120,0x6ed07f03f01a80a302f013807c01d), (122,0xd8a6b005182700ce04e), (134,0x1bb41f80a304d01780b405402700e803c01d), (139,0x6c406a0164098047), (141,0x71c1a80a304e01680a804f), (146,0xdda0fc05182680bc05c02d015009403a00f007401c00c), (150,0x31003f01bc0db06782ec14609f04d013c07401d), (151,0x6ed07e828c13405e02d012807402a010007801c00c), (166,0x3f41760a304d016807401e)]
def s13 := carry4 6 s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits4 (runProg 6 (evenMask 34) (s12,get4 s12 0) p12).1 a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step12 {f : Nat → Bool} (h : Good4 f s12) : Good4 f s13 := splice4 h ok12

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p13 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x47f0073c11f401cf088b0073c1c2c01cf00d90073c049401cf00e700aac154c02ab00db00aac0b7c02ab02dd00aac1d5c02ab04a300aac128402ab023500aac0d2c02ab067700aac148402ab06bb01194049609660125825c80496108a012581f08049608660125841a8049607ba012582cc8049607b2012582c78049605820125844880496054e0125823f8049608fa0125825b8049608ee012582c180496070a012581a1804960b0e012582c4804960eae0125833b804960aea012582ab8049609ba0125825d8049604660125842a80496098a01258352804960d76012583ce80496015e02188073c22ec01cf088b0073c193401cf02c10073c12cc01cf04b90073c211401cf03e10073c132401cf056d0073c11fc01cf047d0073c12dc01cf00e70092c155c024b05890092c1604024b05750092c16b4024b06770092c12ec024b02330092c1314024b06a50092c1aec024b06cd0092c1b4c024b055d0092c157c024b005d0092c1364024b08f30092c03ac024b07570092c1374024b02170092c02bc043100eb82418222200bb0667002ec000c00bb063f002ec223400bb0145002ec017401d7066b0075c1a5c00c900e7845d8039e111600e783268039e111a00e782598039e097200e784228039e07c200e782198039e106a00e781ee8039e0b3200e781ec8039e0b1e00e782c28039e058200e781538039e08fe00e7823e8039e096e00e7823b8039e10aa00e7846f8039e119a00e784358039e0b4a00e783158039e03ae00e7844c8039e097600e781198039e098a00e783528039e0d7600e783668039e00ba00e782868039e0aee00e781a08039e0f3a00e780578086201b3088b006cc1c2c01b308bb006cc193401b304b3006cc12e401b30845006cc0f8401b30433006cc20d401b303dd006cc166401b303d9006cc10e401b305b5006cc0a8401b302a7006cc1edc01b3011d006cc0b0401b306eb006cc0b1c01b30891006cc0e9c01b30115006cc0e0c01b30561006cc0ea401b302e9006cc162c01b30255006cc23a401b30557006cc156c01b30581006cc215401b308cd006cc165401b305fb006cc225c01b30575006cc18ac01b30571006cc04dc01b3013b006cc051c01b3018b006cc071401b3056f006cc036401cf00510073c0a4c01cf00e70075c035c01d705df0075c06cc01d7069f0075c0b2c047100d7845d8035e096600d7825c8035e108a00d781f08035e086600d7841a8035e07ba00d784668035e034e00d782288035e040e00d7806b803ea01cf05610073c155c01cf08550073c224401cf03830073c045401cf08e90073c0e9c01cf08bb0073c12cc01cf05490073c151c01cf08730073c22dc01cf02ff0073c207c103100d9821d8036608ee00d9823a8036608e600d980238036608a600d982dd8036601b200fa8026c011c009b04070026c0a7c009b02a10026c22ec009b02c70026c12cc009b04b90026c2114009b03e10026c2244009b02a70026c11dc009b004d0073c03ac01cf01250073c222c01cf064d0073c1c2c01cf01230073c039c02ab03a700aac045402ab038300aac158402ab03a900aac0eb402ab03a500aac0d2402ab02e900aac229402ab08e900aac155c02ab055b00aac16d402ab05f300aac215c02ab05e900aac0f7402ab08df00aac233402ab089700aac143c02ab081500aac167c02ab079f00aac051c02ab01c500aac03ec02ab069f00aac208c02ab041b00aac0ae402ab041f00aac094c02ab01b300aac0b54049900e7845d8039e053e00e782038039e008e00e780928039e111600e780918039e0c9a00e784468039e096600e7825c8039e108a00e781f08039e112200e781538039e08fe00e7823e8039e01ce0155830680556069e01558433805560686015581a880556069a01558171805560aea01558452805560a2a015582ad80556021a0155842b805560b02015581ee805560b12015582ab80556119a015583cf8055603ae0155810780556113202328073c22ec01cf029f0073c101c01cf00470073c049401cf088b0073c048c01cf064d0073c223401cf04b30073c12e401cf08450073c0f8401cf08910073c11fc01cf047d0073c19dc01cf04bb0073c08cc01cf06a50073c1b3401cf01550073c21ac01cf088f0073c145401cf059f0073c229401cf05b90073c0af401cf042d0073c063401cf04ab0073c0f7401cf085f0073c043401cf087b0073c04b401cf07ed0073c166401cf05890073c0f6401cf05570073c233401cf02610073c1e7c01cf055b0073c039c02cf036b00b3c1e0c05f50155814f8055608fa0155823f805560cee01558119805560d9a0155820380556008e015580928055611220155846f805560aae015582c4805560b02015582c1805560aba015580018055602aa016782a98059e01b6016780868059e0766016780788059e09de016780c681d5a02ab06cd00aac237c02ab055700aac162402ab058100aac157402ab089100aac160c02ab047f00aac0a7c02ab047d00aac19dc02ab04bb00aac22ec02ab088b00aac048c02ab064d00aac011c02ab040700aac1bac02ab04b900aac12dc02ab012f00aac124c02ab049500aac217c02ab04c500aac04a402ab025d00aac149402ab07ed0181404be0d9a012f846f804be0aae012f82c4804be0b02012f82ae804be1122012f82c1804be1176012f802e804be1026012f826c804be0ab207f68092c12e4024b04770092c1674024b089b0092c002c024b05670092c237c024b04fd0092c219c024b05570092c215c024b05890092c1584024b050f00964011e053e004781508011e09720047823b8011e008e012581fd8049607ea0125820080496008a0125801f8049607fe01258092804be0b3a012f8304804be1136012f8005804be0ace012f846f804be10ce012f808d804be0aae012f82aa804be0b12012f82b0804be0a1e012f80a6804b2024b08bb0092c1bac024b02a10092c04bc024b088b0092c1934024b070b0092c048c024b012500aac111402ab081300aac04ec009d) (ReplayFast.packedGroup 3 0x12d845d804b61116012d8091804b60c9a012d8375804b60966012d825c804b6108a012d81f0804b61122012d82c1804b60d0e012d8078804b6025e012d8096805560a2a0155826681552024b02a10092c12e4024b04770092c1674024b06090092c226c024b000b0092c159c024b08df0092c219c024b011b0092c155c024b05550092c1624024b050f00964039e08fe00e7823e8039e097200e7825b8039e086600e781608039e01ce012582ce804960b420125846f8049610ce0125826e804960aae012582b0804960cee0125825d80496046601258262804960d4a0125835d80496042e012580578086201cf02a10073c0a9c01cf04330073c1edc01cf08bb0073c047401cf02c10073c1bac01cf))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x4c90085c19dc021704bb0085c08cc021704ab0085c1b340217012d0085c1624021705570085c2154021708df0085c042c02ab08cd00aac098402ab07ed00aac145402ab079f00aac156c02ab013b00aac083c02ab005100aac161c02ab08a1017d404b60cee012d80c6804b610f6012d823f804b608fa012d825d804b60956012d8119804b6092a) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x4950085c2294021703dd0085c1664021703d90085c163c021708bb0085c222c021701230085c1c2c0217064d0085c1bac021702a10085c22440217047f0085c11f40217) (ReplayFast.packedGroup 0 0x21704b30085c12e4021708450085c0f840217))))))
def a13 : List (Nat × Nat) := [(35,0xa302f007403600b), (38,0x7e028c0bc05a01d007803a01b), (46,0xdda16107f82f41760a304f820009e03c01a80bc05a020), (107,0x37699cc29c0a303e81ec0dc05e02d813c09200e), (108,0x37683f01740a302f016c07401d), (115,0x7e028c13405e02d80e803c01d), (117,0x3770354098048), (133,0x37683f01b60bb051827c13405e02d00e803a01a), (146,0x6ec07e02ec14609a02d00e803c01d), (151,0x1bb4d880d405e82ec14608002f017009e020)]
def s14 := carry4 6 s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits4 (runProg 6 (evenMask 34) (s13,get4 s13 0) p13).1 a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step13 {f : Nat → Bool} (h : Good4 f s13) : Good4 f s14 := splice4 h ok13

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p14 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3b82b7800ee0216003b841d800ee021a003b8448800ee0b06003b833b800ee1176003b8375800ee0542003b8163800ee054e003b8259800ee0b3a003b8304800ee1136003b82b3800ee0ab2003b83ab800ee0a8e003b8046800ee02aa003b808e800ee0fee003b80fc800ee03f6003b814d800ee0f5a003b83c2800ee064e003b82c6800ee0522003b83fd800ee0d26003b801d804d6027201348096c11dc025b004d0096c0a7c025b005d0096c0824025b00d70096c155c025b05890096c1604025b05750096c15c4025b056f0096c042c025b083b0096c07a4025b06bf0096c0434025b08910096c160c025b04b30096c1d2c025b01250096c1574025b012d00b3c226c02cf054700b3c07bc02ab04b300aac151c02ab075700aac07a402ab06bf00aac19dc02ab047f00aac11f402ab04b900aac12dc02ab06d100aac08c402ab04c500aac097402ab021500aac07e411dd012d845d804b60dd6012d8445804b610e6012d8091804b6020e012d80ae818ca024b04790092c11f4024b06cd0092c1bd40eed010b80868042e1122010b806b8042e0aae010b82c48042e0b06010b814b8042e001a010a8086c154c021b000b0086c036c021b04ef03ab4042e1176010b83758042e0542010b80848042e0e5e010b802b8042e026e010b80338042e1116010b82b38042e023a010b826c8042e0e1200508033c1bac00cf064d02924003608ee000d82c4800360b02000d82ba800360ae2000d82b7800361076000d845b800361122000d82c1800360542000d845d8003608f2000d823e80036096e000d8264800360966000d814980036002a000d8450800360d9a000d83bb800360446000d8376800360e0a000d81658003604d6000d82bc80036090a000d83ab8003609de000d80068019e0aa6006783458019e00ce010b84748042e0212010b84758042e0a9a010b804e8042e030e010b814e8077201af0677006bc22ec01af06eb006bc0a8401af02c7006bc12cc01af04b9006bc211401af03e1006bc224401af02a7006bc11e401af047d006bc11dc01af0475006bc132401af0473006bc237c01af00cb006bc167401af086b006bc237401af059f006bc180c01af088b006bc229401af0433006bc047401af070b006bc0f7401af07b7006bc095401af0599006bc137c01af08cd006bc165401af03d9006bc1e1401af0635006bc120401af058f006bc0a4c01af0137006bc039c01af00d70085c161c021702fb0085c15d4021700090085c2284021705710085c1b34021707770085c15bc021702ab0085c1c14021707510085c16ec0217050b01ae4035e038a00d780c58035e028e00d782598035e11be00d782ce8035e097200d784228035e07c200d784358035e114a00d781ee8035e04c200d782ad8035e0bf600d782ca8035e117600d780658035e119a00d784458035e0c9a00d784478035e0b6a00d782cf8035e11d200d7844b8035e01ae010b82ef8042e0366010b834f8042e1046010b81658042e040e010b811c8042e0a92010b84398042e0d06010b80a4805f201cf04730073c12cc01cf02970073c1afc01cf05470073c07a401cf008d0073c07cc01cf01ef0073c07e401cf02910073c07940a81005d814f801761176005d8375801760542005d8259801760972005d84228017607c2005d84488017608ee005d823a80176074e005d845c80176022a005d81c1801760ac2005d81d480176075a005d810580176075e005d8452801760aae005d82da801760c9a005d80918017607ba005d842a8017611be005d8466801760b32005d82ce801760f3e005d81ec801760ab6005d809b801760276005d80c5801760b16005d844b8017600a2005d82c0801760526005d800080176052e005d835f801760a8e005d80f48017603e6005d80f7801760e96005d80f2801760556005d837a8017610e6005d814e8017610e2017c8026c22ec009b06eb0026c0a84009b04b30026c12e4009b08450026c0f84009b04770026c039c009b004d002ec0174021703a70085c22e4021701150085c1584021703490085c0ebc021708a50085c155c0217064d0085c048c021703dd0085c2154021708cd0085c143c0217079f0085c04dc0217013b0085c0144021702930085c0004021702970085c1afc021705470085c1fb4021701e90085c1acc03dd00018259800060972000184228000607c2000181d380006114a000181ee800060b32000181ec800060b16000182c0800060aea000182b8800060ade0001845d80006022a000182b0800060aae00018466800061122000181c18000611d20001818b8000605d2000183758000608ee0001823a8000608e60001845b8000605fe0001800b80006001200018014800060bf600018000816ea00bb00e7002ec22ec00bb06eb002ec12cc00bb04b9002ec211400bb03e1002ec224400bb047f002ec11f400bb04b7002ec11dc00bb0125002ec222c00bb064d002ec1c2c00bb010b002ec167c00bb08df002ec219c00bb0557002ec19dc00bb0589002ec12ec00bb0233002ec160400bb0583002ec131400bb06cd002ec1b4c00bb0575002ec157400bb05f9002ec15c400bb056f002ec043400bb0493002ec120c00bb00db002ec180400bb005d0096c0974025b05250096c1fb41075010d823e8043608fe010d8259804360972010d84228043607c2010d8073804360216010d82cf8043610ce010d833b804360466010d81ef804361176010d8092804361116010d8091804360c9a010d8375804360eae010d8097804360f2a010d828c80432021708bb0085c039c021701250085c222c021701230085c19340217088d0085c0134021702a10085c12cc021704b90085c2114021703e10085c2244021702a70085c11fc0217047d0085c1254021708a50085c0f740217010b0096c1834025b08670096c0d0c025b03510096c0d34025b05750096c1454025b055b0096c0434025b011b0096c1604025b05550096c1624025b05570096c2334025b079f0096c075c025b020f0096c22640465) (ReplayFast.packedGroup 3 0xd780dc8035e0f3e00d784098035e025600d783bf8035e01da00d7808d8035e0ab600d782da8035e0bb600d780d3816ca0077004d001dc017400770209001dc19dc0077029f001dc22ec007706eb001dc0a84007704b3001dc12e400770845001dc0f8400770477001dc04340077012d001dc0a4c0077003b006bc222c01af064d006bc1c2c01af0123006bc014401af013b006bc1e7c01af0813006bc23cc01af0105006bc041c01af07f7006bc03bc01af00eb006bc21cc01af0559006bc143c01af059f006bc176c01af0797006bc0b5401af062f043d400ee025a003b8149800ee08ee003b8026800ee053e003b802e800ee0412003b806b800ee0aae003b82c4800ee0b02003b82ba800ee0ae2))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x84b0004c22ec001306eb0004c0a84001304770004c222c0013070b0004c048c001300d70004c014c001300510004c0f94001302930004c215c0013000f0004c00240217055d0085c0494107500d7845d8035e111600d780918035e0e1600d783268035e099e00d7816e8035e0dd600d781508035e097200d7825b8035e096a00d782598035e0276) (ReplayFast.packedGroup 1 0x1308550004c155c001305890004c1604001305750004c15c40013056f0004c1554001302df0004c20fc0013))))
def a14 : List (Nat × Nat) := [(0,0x4401740a304800e803a00d), (4,0xdda0fc06d03381760a302f013c03a01a), (6,0xc900fc06d033c1760a304f824003a00d), (29,0x7e033c14609f02f00e803c01d), (38,0x3f014609a02f00e803c01d), (46,0x3f01740a304d817807401d), (51,0x5800fa06102f013c03a011), (115,0xd706a033c1900be051827c12208c), (134,0x3f01b40cf051817809c01d), (146,0xbb056828c12208c), (170,0xfc06d035019e0bb058828c13e09102780e805e01e)]
def s15 := carry4 6 s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits4 (runProg 6 (evenMask 34) (s14,get4 s14 0) p14).1 a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step14 {f : Nat → Bool} (h : Good4 f s14) : Good4 f s15 := splice4 h ok14

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p15 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3af001ac0ba4006b0317001ac162c006b0685001ac009c006b0557001ac1934006b0123001ac1604006b08df001ac2334006b079f001ac15d4006b05a5001ac04f4006b0031001ac15c4006b0059001ac011c006b056f001ac00d40b750037824a800de001e0037845d800de0dd600378448800de08fe0037823e800de009a0037802e800de080e00378023800de006e00f381c6803ce111600f382ce803ce005e00f380e7803ce01ae00f3825d803ce05aa00f38141803ce07ae00f3835581e3a01af0891006bc0e3401af08bb006bc11fc01af047d006bc1ac401af0671006bc08bc01af03d7006bc0b5401af06ab03c7400de001e00378026800de00ba00378023800de080e0037824a800de092e0037845d800de0dd600378259800de097200378422800de07c200378448800de0c9a00378385800de02460037801b8035e0f3e00d7809e8035e03ae00d780e28035e025600d783bf8035e0b6a00d780178035e0b3a00d782d28035e111a00d782ad8035e0b7200d7806b803ce056e00f38338803ce0cf200f3844c803ce10f600f3843180e0201af04b3006bc22ec01af064d006bc071401af012b006bc156c01af01d7006bc125401af0891006bc11fc01af047d006bc12dc01af04b5006bc12ec01af0233006bc0b5401af0283006bc1b3401af020f006bc06cc01af087b006bc0dac01af0157006bc1ab401af04d1006bc16cc01af046100e4400be0546002f8448800be08fe002f823b800be08ea002f8264800be08f6002f8239800be11be002f827e800be0aae002f82c4800be0b02002f82c1800be0aea002f8342800be004e002f82b8800be00b2002f82b7800be0536002f82dd800be103a002f80178035e0b1a00d782df8035e0cf200d78389808b2006f04b3001bc12e4006f0845001bc0f84006f0495001bc2294006f03dd001bc22ec006f0891001bc11fc006f047d001bc2334006f07f7001bc03cc006f0557001bc1624006f0583001bc00dc01af0559006bc182401af0813006bc223401af012f006bc075c01af08990119400de117600378259800de097200378422800de07c20037824a800de114a003781ee800de119a003782ab800de0b12003782c0800de0aea003782b8800de1122003782c1800de0d0a0037824b800de05460037823f800de09920037823d800de0b4a0037806b800de114e0037802c800de0b7e0037814d800de006e010b82c68042e0cf2010b8389808b201af04b3006bc12e401af0845006bc0f8401af088f006bc167401af088d006bc16e401af0497006bc169401af0891006bc22ec01af0495006bc229401af03dd006bc233401af0557006bc162401af0583006bc17f401af02c7006bc11fc01af047d006bc04f401af01cf006bc04cc01af0899006bc112401af04bb006bc0a0c0eb5005d8259801760972005d84228017607c2005d824a80176114a005d81ee80176092e005d845d801760dd6005d8163801761122005d823f8017608fa005d802e8035e0c9a00d780918035e006200d780998035e09b200d784098035e119a00d783fb8035e0bfa00d782ab8035e0ab200d782c48035e0b3a00d784478035e0b4a00d782c18035e111a00d782248035e007600d782dc8035e039e00d7844c8035e0eb600d78141812ea00bb0883002ec125400bb02c1002ec0a8c00bb08bb002ec224400bb04b9002ec0e3400bb088b002ec16a400bb03d1002ec0f0c00bb0027002ec00ec00bb059d002ec184c00bb05b9002ec018400bb08df002ec156400bb01dd002ec155c00bb07f7002ec0a5c00bb0589002ec080400bb0581002ec01f400bb02a9002ec1b3400bb0193002ec21240ac5004d844180136092a004d8160801360546004d845d801360dd6004d8448801360972004d814f80136009a005d81c6801761116005d82d48017607a2005d81e180176004e005d801d801760b3a005d8309801760b72005d80308017611be005d82ac8017603ba005d82ab801760fee005d814b801760b12005d8100801760b02005d803e801760552005d8366801760326005d84248158a009b04ad0026c0a7c009b04950026c125c009b08bb0026c1bac009b02c70026c12cc009b04b90026c2114009b03e10026c1934009b01230026c00c4009b079f0026c204c009b01330026c041c009b07f70026c17f4009b05590026c1674009b05a50026c21cc009b04490026c112c009b08c70026c20c410f50031845d800c6024600318385800c609660031825c800c6108a003181f0800c6092a00318452800c607ba003182cc800c607b2003182c7800c6092e00318151800c60dd600318150800c611220031823f800c608f60031809e800c6027600318029800c607ca00318201800c60046003182c4800c60aae0031846f800c60b4a0031801d800c60b0e003182ba800c60ae2003182b7800c6004a0031802f800c600b60031814d800c60062004d801b80136056e004d818e801360702004d8389808b2004b04770012c11d4004b04730012c206c004b002502dd400ee0546003b801381d3a001f08bb0007c1bac001f02a10007c12cc001f04b90007c2114001f03e10007c2244001f02a70007c11dc001f04750007c0134001f005d0007c003c00770357001dc18340077034f001dc219c00770343001dc0d5400770351001dc20e40077064d001dc048c00770575001dc22940077059d001dc16d40077055b001dc125c007704ad001dc1604007703dd001dc2234007705a5001dc1624007705b9001dc155c00770855001dc032c007708cd001dc225c0077011f001dc1364007708c7001dc075c0077087b001dc18e4007708d903c74003e009a000f802e8003e053e000f845d8003e0412000f801d8003e0aaa000f816f8003e107e000f83ab8003e107a000f83c58003e0572000f80048003e077a000f83f28003e0776000f83268003e0246000f82cb8003e017e000f847981e7a001305550004c0b7c0013083f0004c20f4001302b90004c13ec001305510004c0024001f059d0007c18240ab1) (ReplayFast.packedGroup 3 0x59825d8016605aa07dc8026c1664009b03d90026c163c009b00430026c22ec009b011d0026c0a8c009b06eb0026c2244009b047f0026c11f4009b047b0026c2334009b04df0026c18ac009b013d0026c18c4009b05870026c15d4009b05710026c15bc009b00250026c017c009b005b0026c0a6c009b02b70026c1a44009b02330026c0e04009b063f0116400de09660037825c800de108a003781f0800de0ac2003782ab800de11be003782ce800de01b2059e801ac003c006b02a3001ac22ec006b06eb001ac12cc006b04b9001ac2114006b03e1001ac2244006b0477001ac11d4006b0473001ac125c006b0495001ac2294006b03dd001ac1664006b03d9001ac00dc006b0383001ac1584006b))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x27845d8009e0dd6002782598009e0972002784228009e07c2002784488009e08fe0027823e8009e0b3a002784358009e11ba002782cf8009e111a002784458009e114a0027808e8009e0086002783268009e07ba002780268009e0aae002782c48009e0b06002783428009e004e0059831880166027a005980e7801660c6a0059844c8016601de) (ReplayFast.packedGroup 0 0x27801a8009e006e0027823b8009e0542002780078009e05460027823a8009e1072))))
def a15 : List (Nat × Nat) := [(4,0xfc06d03381760a302f013c03a01a), (7,0x1f80a302f00e803c01d), (18,0x160014604f00f804801e004), (19,0x36283f019e0a302f013c07401d), (23,0x1b1023c0d405d828c0bc04f010007c02400a), (24,0x16106d828c0fa05e027807c03a01a), (26,0x7e036c19e0a302f013c07401d), (27,0x3f01b40ba051817807401d), (29,0x4780bc04f017808003e01a), (38,0x69c33982ec14609a04001780b604f01d007c03a012), (107,0x2fc0fc05f82ec14609a03e017809e03a)]
def s16 := carry4 6 s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits4 (runProg 6 (evenMask 34) (s15,get4 s15 0) p15).1 a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step15 {f : Nat → Bool} (h : Good4 f s15) : Good4 f s16 := splice4 h ok15

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p16 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e90027c0a4c0e950043845d8010e0246004382598010e0972004384228010e07c2004384358010e0b3a004381598010e0dd6004381508010e0992004382b68010e08ee004382d28010e0a2a0043824b8010e0fba004384238010e0bc6004382d68010e11a6004382878010e0cde07ec801fc1674007f0873001fc1bc4007f0575001fc15c4007f0009001fc1a24007f000f001fc23a4007f08bb001fc222c007f0123001fc2234007f04b9001fc12cc007f0845001fc0f84007f088f001fc16e4007f070d001fc1bac007f02a1001fc1324007f0113001fc0444007f05bf001fc15a4007f06c1001fc00fc0087026d0021c02f4008708d30021c1d2c008701cd0021c0a4c00a1003f82ce800fe10e6003f8351800fe0aea003f82b8800fe0ade003f845d800fe1116003f8091800fe0c9a003f825c800fe0966003f8422800fe07c2003f8447800fe0b6a003f846e800fe10d6003f8150800fe0c1e003f8461800fe0596003f82bc800fe0366003f8465800fe0caa003f80de800fe07ca08a8801bc1674006f088b001bc12cc006f04b9001bc2114006f03e1001bc21ac006f08bb001bc0b1c006f0477001bc0b54006f01a5001bc06ac006f087b001bc167c006f026d001bc19b4006f050d001bc22f4119100358159800d60582003580d5800d60bba00b88013c22ec004f000f0013c12cc004f04b90013c2114004f03e10013c21ac004f08a50013c0f74004f059d0013c222c004f01230013c1934004f06eb0013c1364004f08cd0013c155c004f05890013c1604004f05750013c15c4004f056f0013c0024004f08910013c160c004f06890013c204c004f088f0013c1c34004f02b30013c0a84004f02dd0013c046c004f00ed0013c0b04004f01ab0013c176c004f05e10013c1774004f00530013c0144004f012b0013c02e4004f03f7006f4003e0012000f83868003e1176000f83758003e0542000f81638003e0966000f825c8003e108a000f81f08003e0aa6000f80058003e0196000f806d8003e01ba000f816e8003e1116000f82ab8003e114a000f83268003e0246000f82c48003e0b02000f82ba8003e0ae2000f82b78003e001e002784478009e01ea002780678009e08aa00278013800d6017e00358099800d6088e00358209800d60b4a003583ca81542004f04b30013c12e4004f08450013c0f84004f08dd0013c223c004f02dd0013c1c34004f08bb0013c1bac004f02a10013c0b1c004f04770013c11d4004f04730013c011c004f00490013c037c004f05150013c111c004f07f10013c04cc004f05bb0013c04ec004f03e300274003e0196000f82ab8003e0b12000f82c08003e0aea000f82b88003e0ade000f845d8003e0016000f84458003e0246000f83268003e0aa6000f816e8003e01ba000f806d8003e0012000f83868003e0dd6000f81638003e0972000f825b8003e096a000f823b8003e08ea000f82398003e0966000f84178003e09fa000f808b8003e0ab6000f80998003e038a000f83bf8003e0b6a000f805f8003e080e000f80238003e0092000f82dd8003e1022000f82788003e0b66000f80d48153a001308bb0004c1bac001302c70004c22440013047f0004c11f40013000f0004c0024004f05530013c002c004f00cb0013c036c004f00dd0013c0454004f02dd0013c222c004f05570013c1934004f01230013c1624004f05830013c1a14004f00f10013c19c4004f0027001ac13f4006b0117001ac04cc006b01c5001ac1dfc006b00bf001ac0a7c006b0407001ac011c006b04bb001ac215c006b028300864009e00120027808a8009e00160027806d8009e001e002784488009e0196002782ab8009e0b12002782c18009e0d0a002780788009e0ce20027845d8009e1116002780918009e0c9a002782a98009e05ba0027806e8009e0dd6002781638009e09660027825c8009e108a002781f08009e08fe0027823e8009e111e00278013800d6021a00358277800d60506003582d2800d6097600358223800d6053e0035805f804ca004f04b30013c12e4004f08450013c0f84004f08dd0013c223c004f08bb0013c0024004f000b0013c222c004f01230013c1934004f00dd0013c036c004f000f0013c1f94004f02eb0013c1544004f08570013c23cc004f003f0013c02fc0f3d0009800780026054200098259800260972000984228002607c20009815380026004e000982aa8002610aa0009816f8002605ba000982668002609f6000982ab80026107e00098070800260f6e000982a8800260b12000982b0800260b02000982ba800260ae2000982b780026006a000982d2800260a2a0009824b8002600860008801ac22ec006b06eb001ac0a84006b02c7001ac11dc006b0475001ac11cc006b04fd001ac045c006b0559001ac1114006b0441001ac10c4006b03c3001ac16ec006b064d001ac1c2c006b003f001ac04cc006b013b00294009e001e002781518009e1176002783758009e0542002784488009e08fe0027823e8009e08ee0027823a8009e006a0027841c8009e006e002780138016e11be005b82ab8016e0b12005b82c18016e00b6005f82b38017e111a005f84458017e0c9a005f80918017e00ba005f809e8017e03ae005f801d8017e1132005f82038017e008e005f81198017e005e005f83668017e02520372802ec22ec00bb0813002ec136400bb0105002c4016e1122005b80138016e11be005b82ab8016e0b12005b82c18016e006a005b801b8016e08ee005b81508016e001e005b81518016e08ea005b841c8016e1176005b83758016e096e005b825a8016e0a2e005b81538016e0972005b82178016e0866005b821c8016e023a005b83188016e0f6e005b82db8016e027a005b80e78016e00b2005b83158016e0c6a005b839a8016e05b6005b83558016e0ca2005b83ed8016e078a005b806b8016e079a005b81ea8016e0a1a005b83ab8016e04da005b813980a3200b304b3002cc12e400b30845002cc0f8400b308bb002cc23cc00b307f7002cc03ac0ab1) (ReplayFast.packedGroup 3 0x3f82c4800fe0b06003f8474800fe0d12003f8468800fe0172003f804080072004f04b30013c12e4004f08450013c0f84004f086b0013c2294004f03dd0013c22ec004f059d0013c222c004f01230013c1934004f000f0013c0024004f070d0013c1bac004f02a10013c0b1c004f08910013c0a9c004f04770013c1324004f00670013c04cc004f04d90013c0aec004f08cd0013c041c004f05fd0013c155c004f08730013c1624004f05810013c160c004f05750013c23a4004f06890013c15c4004f056f0013c20ec004f0027001fc1554007f00ef001fc00dc007f0043001fc112c007f0113001fc00fc009f05bf0027c156c009f06c10027c04ac009f01bb0027c06e4009f061f0027c0144009f))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x1d847480076112e001d802180076003a004f814b8013e0c96004f80148013e0cd6004f82698013e0a6a004f805380292008702cb0021c0b44008701910021c0594008705eb0021c063c008701630021c052c008702cf0021c1a0c02f9003f8149800fe0566003f845d800fe1122003f8479800fe119a003f82fe800fe0212003f82f5800fe0aae) (ReplayFast.packedGroup 1 0x760972001d82da80076096a001d825b800760b66001d8054800760526001d8222800761122001d81538007608fe))))
def a16 : List (Nat × Nat) := [(4,0xfc051817807401d), (7,0xfc051817809c01d), (14,0x1c5c2e0140097044014608003a81c80da06a032014009e04c01f00f007603301780b00400150090034014004), (19,0x36285801f80a302f013003a01a), (26,0xfa05e02e016c09403e01e00ec05401a), (27,0x6c507e03c41a00cf05182700f603b), (31,0x1a7027412e05181e80c8054028813c09803c01d806801a004), (33,0x17008682000ea07203701b40d406703201500a004c01a00bc058004), (44,0xd880a302a014409e04c), (46,0x362058014608002f017009e020)]
def s17 := carry4 6 s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits4 (runProg 6 (evenMask 34) (s16,get4 s16 0) p16).1 a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step16 {f : Nat → Bool} (h : Good4 f s16) : Good4 f s17 := splice4 h ok16

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p17 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x190018c1574006300270018c00e40f6d0027835f8009e052e0027823c8009e08fa002782b18009e0aa2002780f38009e09f6002780278009e0aaa002782478009e03d201ee800dc2244003708df000dc155c00370589000dc160c00370689000dc22ec00370105000dc17f400370059000dc234c0c1100158007800560012001583868005611760015837580056058e00158259800560972001584228005607c200158264800560ada0015825a8005608ee001582ce8005610d6001584478005611ba0015844680056111600158452800560b6a001582dc800560c9a001580918005607ba0015800a8006e053e001b80238006e0092001b80208006e0b3e001b828a8006e092e001b842f8006e003600278013800c60062005b843d8016e0d5e005b802d8017e00ce005f80998017e09b2005f815f8017e0222005f82248017e0226005f84668017e0ad2005f82948017e0aae005f83518017e03b6005f82c48017e036a005f82c08017e05a2005f82ba8017e0ae2005f82d68017e0ade005f82df8017e1076005f83608017e04b2005f83f18017e0df2005f813c809ea00b7087b002dc22ec00b7088b002dc193400b704b7002dc12d400b704b3002dc075c00b701c5002dc072400b7012b002dc13e400b70173002dc16cc0ab500318259800c6097200318422800c607c200318435800c6002a00318023800c611ba00318004800c60092003182cf800c6092e0031842f800c6004e003182a4800c6003600318020800c6053e0031845d800c60b3a00318445800c6024600318326800c6001e00318386800c60dd600318150800c6058e00318264800c60ada00318448800c608ee0031823a800c608e600318286800c60cda00318136800c6117a00318464800c6095e00318467800c60aae003182c4800c60b02003182c1800c60aea00318474800c60d12003182b8800c60b5a003182b7800c60cde003183f6800c6116e0031841d800c6021200318292800c609b6003180a2800c6026e003182dd800c60cd600318285800c6056200318458815e2004f001b0013c0054004f00470013c12cc004f04b90013c2114004f03e10013c2374004f00090013c0124004f059f0013c125c004f085f0013c0104004f029f0013c21ac004f08a50013c0f74004f08bb0013c1674004f088b0013c048c004f064d0013c223c004f05b50013c2234004f000f0013c1c34004f04b70013c12d4004f04770013c21cc004f01070013c1e7c004f01410013c075c004f018b0013c0714004f012b0013c06cc004f055b0013c056c004f014f0013c16cc004f07b30013c0074004f06dd0013c234c004f050d0013400761176001d8083800761122001d825c800760eb2001d80a48007608be001d82fd800760aae001d82c4800760b06001d8474800760d12054c800dc005400370047000dc12cc003704b9000dc2114003703e1000dc237400370009000dc01240037059f000dc125c0037085f000dc01040037029f000dc21ac003708a5000dc0f74003708bb000dc16740037088b000dc048c0037064d000dc223c003705b5000dc22340037000f000dc1c34003706eb000dc0a8400370891000dc12dc003704b5000dc11dc003701a5000dc06a4003700b7000dc02d40037001d000dc21ec00370873000dc143400370107000dc1e7c00370141000dc062c003701c5000dc04ac0037055b000dc16cc003707b3000dc006c0063015b0018c009c006307590018c05240063045f0018c17ec0063009b0018c155c0063058902c14009e1122002783418009e0c8e002781a18009e05f60027833781fb2003708bb000dc041c00370891000dc05fc00370633000dc191c00370343000dc0bec0037066f03f6400561176001582ce80056111600158091800560c9a0015825c800560966001584228005607c200158447800560b6a0015843580056001e00158004800560e1a001583758005605420015815380056096e0015825a80056002a001b82078006e020a001b83db8006e0ab6001b83cf8006e057a001b82668006e0276001b80c58006e038a001b83ab8006e0aaa001b80288006e0062001b81498006e0856001b800d8009e0366002780d28009e003a0027843d8009e10e6002783d98017a002b08bb000ac1674002b088b000ac048c002b064d000ac12e4002b04b3000ac2114002b03e1000ac223c002b05b5000ac2234002b086b000ac003c002b0009000ac1c34002b06eb000ac0a84002b04b7000ac12d4002b0027000ac0514002b0137000ac0504002b0143000ac04ec002b018b000ac0714002b0053000ac0144002b0719000ac04ac002b0445000ac0a4c002b055b000ac005400b701a5002dc06a400b701ab002dc21ec00b705b3002dc167c00b7011b002dc00c400b70555002dc007400b70873002dc1ecc00b70107002dc00dc00b7005f002dc0b2c00b7005b0043c23a4010f06890043c1a0c010f07590043c117c0a99005f845d8017e10e6005f80838017e1122005f823c8017e08fa005f814e8017e0c66005f80c18017e0556005f83298017e0686005f81b58017e0592005f83378017e0dae0776801bc197c006f015d00bf400760966001d825c80076108a001d81f08007610d6001d82a4800da002b04b3000ac1674002b070d000ac22ec002b088b000ac1934002b0123000ac04ac002b055b000ac0a4c002b0445000ac12e4002b0845000ac0f84002b086b000ac2294002b03dd000ac2374002b088f000ac1bac002b0891000ac06d4002b01b3000ac0b2c002b003f000ac0074002b06af000ac1a24002b038f000ac160c002b0589000ac155c002b0855000ac016c002b0015002fc057400bf02fb002fc21cc00bf06f1002fc19b400bf026d03074016e1122005b823c8016e08fa005b81b58013e0446004f8368812f2003b02cb000ec0b44003b0299000ec0acc003b0891000ec11fc003b0479000ec11f4003b00b9000ec02ec003b046d000ec0fdc003b0087000ec02a4003b001d0027c0dac009f037f0027c1c1c044d) (ReplayFast.packedGroup 3 0x5b81eb8016e0d56005b81778016e0792005b84458016e1122005b846f8016e0aae005b82c48016e0b06005b80208016e0012005b83448016e0dd6005b81638016e054e005b80a08016e03a2005b80988016e0f02005b83da8016e0a6e0612800dc003c00370891000dc0054003708df000dc155c00370589000dc160c00370041000dc002400370689000dc23a400370581000dc22ec003706eb000dc0a840037064d000dc048c0037005d000dc04f400370137000dc0504003701d7000dc006c00b708d3002dc182400b7089b002dc049c00b701dd002dc156400610041825b80106096a004180bd8010602ee004180bc801060f7e05b08018c1a24006308e90018c2244006302a70018c23440063))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x583002fc003c00bf0041002fc006c00bf088b002fc002400bf0689002fc016c00bf0019002fc23a400bf08d1002fc0f1400bf03c3002fc156400bf03d7002fc160400bf02b3002fc22ec00bf06eb002fc04dc00bf01cb002fc1e0400bf0313002fc21240ac5005b845d8016e001e005b800d8016e078a005b800a8016e0786005b82ac8016e0fee) (ReplayFast.packedGroup 0 0x2fc224400bf0015002fc237c00bf0557002fc162400bf))))
def a17 : List (Nat × Nat) := [(10,0x6c507e028c0bc01d), (13,0x1fc0fc05181f40bc01d), (14,0x1d04d3817009703c014608003901c40dc0670278130076030), (19,0x69a05802b414609f048813c09802c), (24,0x6ec34d17e025c0a304f827012206e028013c07602f), (27,0xb803c010007d03881b80a002d), (32,0xfe05181bc09e02f), (39,0x1d80ad055029011802c), (45,0x25e0fe07e028c0bc01d), (47,0x2220fe07e028c0bc01d)]
def s18 := carry4 6 s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits4 (runProg 6 (evenMask 34) (s17,get4 s17 0) p17).1 a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step17 {f : Nat → Bool} (h : Good4 f s17) : Good4 f s18 := splice4 h ok17

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p18 : Prog := (ReplayFast.Prog.seq ((ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15845d800560dd6001584488005608ee0015823a8005608e60015841d800560b7600158391800560022001583bd8005606d60015832580056012a001581f4800a2002304b30008c12e4002308450008c0f84002308df0008c21ac002308a50008c0f740023059d0008c22340023088f0008c062c002301370008c22ec002306eb0008c21cc002306b90008c1e4c002306470008c1d64002300170008c00a40023041902fd4003e0316000f80a08003e026e000f845d8003e1122000f823c8003e08fa000f823b8003e0b02000f82c18003e116e000f82ba8003e03ba000f84688003e0ae2000f82ae8003e0ade000f83bd8003e1076000f84398003e0212000f83978003e0d72000f80bf8003e0526000f81658013a001308bb0004c1bac001302a10004c2244001302a70004c12e4001304770004c11d4001304730004c12cc001300090007c0acc001f070d0007c003c002300150008c237c002305570008c1624002305810008c160c002305750008c23a4002306890008c15c40023056f0008c006c0023005f0008c222c0023064d0008c048c0023005d0008c04f4002301450008c04dc002301410008c04ec002301c50008c1dfc0023012b0008c16d40023055b0008c225c002308d10008c157400230011003ac014400eb0053003ac020400eb0045003ac22dc00eb083b003ac029400eb066b003ac025400eb0109003ac00a400eb05bb003ac0ac400eb00750053c22c406210045837a80112014b05810052c15d4014b05710052c15bc014b08910052c160c014b08e90052c22ec014b04770052c22dc014b083b0052c0254014b01090052c0fa40051009f82c08027e0aea009f82b88027e0ade009f84488027e0b06009f84748027e1176009f83758027e0542009f82598027e0972009f84228027e07c2009f823b8027e08ea009f82398027e092a009f84708027e108e009f82dd8027e0fda009f845b8027e1076009f804a8027e0212009f81f4800a2010302ed027e4014e0aaa0053816f8014e00a60081841f8020609fa08568029c12cc00a704b90029c211400a703e10029c10ec00a704310029c238402350051841981832008b02970022c22ec008b06eb0022c0a84008b04b30022c19bc008b06bf0022c0974008b01e90022c1fb4008b029f0022c211c008b00510022c1254008b02930022c151c03dd0011825c8004611760011802f800461116001183268004602460011837580046001e0011800a8004600ba001180e2800460efe001182da8004611220011846f800460aae001182c4800460b060011825980046001200118386800460256001182ad80046112e001180a3800460276001180a18004602820011809e80046111a0011800d8004605b2001183448004611d20011815980046054200118022800460102001184168004600a6001180288004601720011804b8004610ce00118222800460022009f81fc8027e05aa009f83418027e0cde009f802c8027e01f2009f83dc8027e04ba062e802fc006c00bf000f002fc224400bf0015002fc237c00bf0557002fc162400bf0583002fc23a400bf0009002fc0acc00bf08bb002fc1bac00bf02a1002fc12e400bf04b7002fc12d400bf0609002fc1f8400bf089b002fc01cc00bf0559002fc13f400bf07f7002fc017c013f08eb004fc05dc013f0179004fc16c4013f05b9004fc16a4013f064d004fc048c013f005b004fc04f4013f0137004fc049c013f01dd004fc01c4013f0555004fc215c013f04fb004fc0114013f07eb02a8401c60cde0071825c801c608ee00718287801c60186007183f6801c609620846802fc005400bf089b002fc13f400bf0073002fc1f8400bf08df002fc155c00bf0589002fc160400bf0575002fc15c400bf056f002fc002400bf0891002fc160c00bf0689002fc003c00bf08e9002fc22ec00bf04b9002fc12dc00bf04b5002fc11dc00bf0475002fc11cc00bf005f0038c22dc00e3083b0038c077400e3009d0038c04dc00e300970038c025400e300670038c020400e300830038c16a400e305bb0038c16e400e3007102d84017e1176005f80078017e1136005f800a8017e0c12005f82ac8017e0fee005f84488017e11be005f82ab8017e0b12005f82c18017e11d2005f82c08017e0012005f81508017e00be009f83268027e00b6009f809e8027e0282009f80188049a00bf08bb002fc003c00bf089b002fc005400bf0609002fc156400bf07f7002fc13f400bf0073002fc006c00bf0891002fc237c00bf0557002fc162400bf0583002fc23a400bf0581002fc002400bf02a1002fc12e400bf05a9002fc16e400bf0605002fc017c013f0127004fc19bc013f0031004fc027c014b01410052c016c014b06b90052c0f34014b00a50053c0af4014f01e10053c0d6c014f02590053c030c014f04b103f640296113600a5830480296054200a5845d80296054e00a583db802960c2600a582d0802960ac600a5843080296090200a581498029601ce0858804dc19bc0137089b004dc1824013702d9004dc0af4013701e1004dc0d6c01370259004dc09b405190087823f8021e08f600878157808aa00bf08bb002fc003c00bf089b002fc005400bf0609002fc156400bf07f7002fc13f400bf082f002fc01cc00bf07e1002fc006c00bf0009002fc224400bf08df002fc155c00bf0589002fc160c00bf0689002fc23a400bf02a7002fc11fc00bf047b002fc028400bf013d002fc016c00bf06f3002fc194400bf04d3002fc0f5400bf03a1002fc1bec00bf0675002fc09d40455005b83758016e058e005b826c8016e0262005b808e8016e0242005b83098016e021e0550800dc002400370891000dc0054003708df000dc155c00370589000dc160c00370689000dc003c003708e9000dc1604003708bb000dc1bac003702a1000dc01040037001b002dc0f1400b7088b002dc0f0c00b703d7002dc156400b706ab002dc1fdc00b7005b002fc017c010f01dd0043c00c4010f03570043c049c010f087d0043c06240c25) (ReplayFast.packedGroup 3 0xf8007800560b12001582ab8005611be0015843580056114a001581ee80056119a0015800a8006e0d12001b817d8006e0e46001b80088006e0ef6036a800ac12cc002b04b9000ac2114002b03e1000ac237c002b086b000ac2294002b03dd000ac1664002b03d9000ac163c002b0585000ac1674002b088d000ac223c002b018b000ac0504002b02d7000ac22ec002b0891000ac00540037056f000dc15c400370575000dc161c003708d1000dc15dc0037077b000dc21cc003706b9000dc1a0c00370759000dc046400370097000dc02540037045f000dc11b4040d00158259800560972001584228005607c20015846f8005610d6001584528005607ba0015826f8005611ba001580a080056026e))) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x5830002c0bec000b07930002c05b4000b01690002c1624000b0005000ac081c0aad000f809b8003e1176000f83758003e0966000f825c8003e108a000f81f08003e1122) (ReplayFast.packedGroup 0 0x1584488005605f60015839180daa000b05fd0002c2244000b08eb0002c0e24000b))))
def a18 : List (Nat × Nat) := [(2,0x8803c0146090037813c04000e), (4,0x7e028c0bc01d), (7,0x2c20fd05182400dc04f01d807401c00a), (8,0xce6161078028c12006e028007402200e), (10,0x8802b014609002800b803a00e), (34,0x4701fe0cf05d02b414609f048817007801d), (40,0x2e8047813c05e01d808803a00e), (41,0xd880ce051827009e00a), (45,0x3761a682c008003081780a001d), (56,0xff078835019e0ba051827c138091), (64,0x1b10146005), (67,0xf605f02e016e0a3), (77,0xe2c6ec08003fc1ec0f1051827c0ae050), (79,0x31004b82200de06a833c17c0ba051827c0dc04f01f0074014004), (82,0xc4012e088028c12006e02780f8040007)]
def s19 := carry4 6 s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits4 (runProg 6 (evenMask 34) (s18,get4 s18 0) p18).1 a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step18 {f : Nat → Bool} (h : Good4 f s18) : Good4 f s19 := splice4 h ok18

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p19 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x575000bc15c4002f056f000bc20ec002f0109000bc2034002f0049000bc1574002f06c9000bc0184002f0095000bc005c00d300570034c061400d3006d0034c0a4c00d3089f0034c14e400d308490034c16ec00d307050034c01a40af1006d8344801b608f2006d823e801b6009e006d83bb801b60596006d814e80062002f08df000bc155c002f0589000bc1604002f055d000bc22ec002f0477000bc15d4002f0571000bc15bc002f083b000bc0424002f08b7000bc0204002f001b000bc1bac002f04b3000bc12e4002f0845000bc0f84002f0479000bc11f4002f0475000bc11cc002f002b000bc0294002f0293000bc005c00db05bb0036c013c00db08e10036c099c00db055902b14018608f20061823e80186013a006180c3801860056006180ee80186023200618149801860596004e8024c23440093009d0390400fe00be003f8344800fe0e1a003f800d800fe0012003f845d800fe0dd6003f8150800fe1122003f8153800fe096e003f825a800fe08ee003f823a800fe0992003f8239800fe0ef6003f801f8012611be004980408012600a6004982ab801260b12004982c080126116e004982ba801260aba004982b88012600f6004982b780126107600498084801261142004983908012600c20049802b8012601220049804e8012600a20049829c8012601160049804b801260c32004982dd8012608ce004980bc801260082004980368012600d2004982d88012604ba004982c6801260eba0049801480126015a0049803281d5a007f0009001fc1dec007f005f001fc006c007f000f001fc22ec007f06eb001fc12cc007f04b9001fc2114007f03e1001fc1674007f088f001fc16d4007f00a9001fc0474007f0049001fc00fc014305fd0050c225c014304d90050c156c014306f30050c0c140143061b01ba400fe0966003f825c800fe108a003f81f0800fe0152003f8219800fe0b4a003f8150800fe054e003f83db800fe0092003f845d800fe023a003f8435800fe114a003f81ee800fe111e003f82ce800fe111a003f82dc800fe11ba003f8004800fe0d42003f83bd800fe059e003f802f800fe0d12003f800d800fe001e003f8386800fe0dd6003f8163800fe08ee003f801f8028605b200a18050802de021200b78325802de0a5e00b7830d802de0ca200b782ae802de05ca00b782b4802de0b0200b7842b802de04e600b782c4802de0a1a00b78136802de051a00b782ab802de0d6600b782ca802de04ca060e8050c0b64014306890050c0acc014308910050c12e4014304770050c0b84014302f90050c215c0143007b0050c23440143050d0050c0284016f00c5005bc1f64016f00b9005bc0bd4016f02d5005bc19bc0c5d003f8150800fe054e003f8219800fe0f6e003f8024800fe1176003f808e800fe085e003f8386800fe0dd6003f8163800fe10f6003f8355800fe0f6a003f83c3800fe035e003f8297800fe0f3e003f80e8800fe039a003f80e9800fe0c16003f8170800fe060a003e8054c12cc015304b90054c2114015303e10054c223c0153059d0054c2234015305b90054c16d4015308dd0054c00240153077b0054c017c015306890054c006c0153000f0054c0a84015308bb0054c2244015304b70054c12d40153059f0054c1454015304970054c217c015300b50054c0b64015306ab0054c05ec015300a9005bc0c14016f02f9005bc156c016f0667005bc2344016f0533005bc0744016f01ad005bc18e4016f019502d9402a602f600a9845d802a60d5600a9816c802a6096600a9825c802a6108a00a981f0802a610d600a98452802a607ba00a98447802a6001200a98350802a60ef600a98375802a6058e00a98084802a60c9600a98396802a6026200a982ae802a6088e00a982c0802a6015200b782ab81622016b0497005ac12cc016b04b9005ac2114016b03e1005ac21ac016b059d005ac1a84016b04b5005ac11dc016b087b005ac1434016b027d005ac2324016b026d005ac18bc016b0775005ac093c016b06b3005ac1dbc0a7500a98163802a60d5600a9840b802a6026200a98087817ea00bf0009002fc006c00bf000f002fc0a8400bf04b3002fc12e400bf0845002fc0f8400bf08bb002fc224400bf02a7002fc132400bf0583002fc0e1400bf02e7002fc0c5400bf02fb002fc162400bf08a5002fc215c00bf0109002fc155c00bf03dd002fc237c00bf0599002fc0f6400bf058f002fc161c00bf0575002fc029c00bf0389002fc1dec00bf0015002fc0dac00bf08a1002fc018400bf0057002fc218400bf0051002fc017c0b3d00a7846f8029e117600a783758029e058e00a782598029e097200a784228029e07c200a7835c8029e0c3a00a780988029e023a00a780908029e0a2a00a78087817ea00eb0891003ac12cc00eb04b9003ac211400eb03e1003ac0e1400eb08a5003ac0f7400eb0599003ac0f6400eb058f003ac161c00eb0575003ac160c00eb0589003ac155c00eb08df003ac167400eb088d003ac22ec00eb02fb003ac042400eb038b003ac006c00eb0009003ac0a8400eb02a7003ac132400eb0015003ac0dac00eb08a1003ac018400eb0057003ac027400eb0185003ac199400eb0861003ac014400eb059f003ac017c00eb0389003ac0a7400eb06b9003ac057c00eb0153003ac0074040d005f84488017e070a005f825c8017e08ee005f82878017e0cca005f81c58017e0d42005f80148017e0e5a038e8014c1a840053066f0014c09f40053026d02884006e0966001b825c8006e108a001b81f08006e1122001b823b8006e08ea001b82398006e09d6001b84748006e070a001b818a8006e05f6001b84528006e0ea2001b81ee8006e0ade001b82cc8006e0ae2001b81ec8006e0aea001b82c78161a001f01370007c22ec001f06eb0007c11dc001f000f000dc17f400370005000dc1dec00370015000dc077400370177000dc05e400370207000dc155c00370589000dc1604003708b7000dc15d40037055d000dc15c400370721000dc15bc1075) ((ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1070034c187400d306830034c0f7400d308130034c04c400d3011d0034c048400d300a70034c046c00d3059f0034c145400d305570034c155400d304470034c162400d305810034c15d400d305710034c15bc00d3083b0034c012400d3055d0034c018400d300970034c020c00d300690036c00ac00db00a50036c0f8c0b750069845d801a6020e0069835c801a6054e0069807e801a6030a0069807d801a609fe0069800e801a6046e006982fa8106a002f005f000bc00fc002f08eb000bc1a24002f0009000bc006c002f000f000bc1c34002f02d7000bc22ec002f06eb000bc0a84002f0891000bc11dc002f0475000bc11cc002f08df000bc0204002f0557000bc1624002f0581000bc22dc002f) (ReplayFast.packedGroup 2 0x7c006c001f00090007c0b5c001f08bb0007c1bac001f02a10007c0b1c001f04b30007c12e4001f08450007c0f84001f08910007c11dc001f04750007c11cc001f000f000bc017c002f0689000bc00fc002f08eb000bc005c00d3059d0034c21ac00d3088f0034c237400d3088d0034c21cc00d308a50034c1ae400d3))))
def a19 : List (Nat × Nat) := [(7,0x28c12005e02780ec03a00a), (13,0x51824009e00f), (20,0x3fc1fa0f106f036c19e09f), (36,0x15c06e02800ec06002f016807402200e), (48,0x12f056828c12007c037014006002f016008002200e), (58,0x19e0ac05182400dc05e02780ec05c01d), (83,0x34e19cc2c00a303881780a001d), (90,0x36283f41e20db067828c13807e)]
def s20 := carry4 6 s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits4 (runProg 6 (evenMask 34) (s19,get4 s19 0) p19).1 a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
theorem step19 {f : Nat → Bool} (h : Good4 f s19) : Good4 f s20 := splice4 h ok19

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
def p20 : Prog := (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x8450008c0f84002308a50008c0f74002305990008c0f64002300090008c1a840023077b0008c0b3c002302a10008c22ec002308910008c11dc002308550008c237c0023059d0008c223c0023088d0008c16e400230011001fc1aac007f0651001fc21ec007f00b5001fc15a4007f002b001fc1e24007f050d001fc1d5c007f0273001fc0e0c007f036f001fc0a34007f008f001fc19d4072d002b83388077a002308df0008c22ec002301090008c1bac002302c70008c12cc002304b90008c2114002303e10008c14bc002301310008c0474002301210008c14540023010f02fd40006003600018259800060972000184228000607c20001845d80006112200018000800460b06001181c28004605f6001181c4800460b1200118452800460212001182ab8004607ba001180088029a0003001b0000c0024000304b30000c12e4000308450000c0f84000308bb0000c11dc000300010015c0bfc005703030015c20ec005703050015c0c1c005708a50015c15bc005706b90015c041c005706830015c0f74005705710015c15d4005705810015c1624005705570015c237c005700a70015c16740057055b0015c1f040057067100ef40006003600018259800060972000184228000607c20001845d80006021200018000800ae0056003f8391800fe0aba003f81b9800fe06ee003f82c0800fe114a003f82c4800fe07ba003f82ab800fe002200a68015c192c005708bb0015c0424005706eb0015c0b1c005704b30015c12e4005708450015c0f84005701370015c06140057080d0015c005c0057088d0015c21cc005706b90015c0da40057061d0015c05f4005701310015c0474005704170015c004c005705510015c2294005705590015c0f74005705150015c029c0057011f0015c155c0ac10017845d8005e0dd6001784068005e0012001782ce8005e11360017846f8005e0ab2001782ab8005e00b6001782b08005e10b6001783388077a000308bb0000c0424000300090000c1bac00030001000bc04dc002f0185000bc072c002f080d000bc005c0057059d0015c226c005708df0015c1564005705570015c016c005705610015c216c0057067100ef4005e1176001783758005e0212001784068005e0012001783648005e0552001783258005e05ae001781638005e09660017825c8005e108a001781f08005e08f20017823e8005e10e60017808c8005e0d72001781b48005e0c3a0017827f8005e02fa001781658005e0262001781618005e023a001782ad8005e082e001781128005e0026001782a88005e0d4e001782ac8005e050e0017828a8005e0b3e0017816a8005e04fa0017812f8005e0f1e03b08000c0024000306c90000c0aa40003064b0000c22ec000301090000c006c000306eb0000c11fc000304790000c11f40003002b0000c0774000302930000c0004002f0873000bc013c002f0777000bc0b2c002f06b3000bc0a74002f01df000bc08c4002f01d9000bc21ec002f02d5000bc1a1c106d) (ReplayFast.packedGroup 3 0x16c072c005b06ab0016c0b540f1d0011845d80046021200118004800460d42001183bd8004600360011837580046054200118259800460972001184228004607c20011823f8004608f20011823e8004608ee0011823a80046099200118008800b60aae002d82c4800b60ac2002d82c0800b6116e002d8363800b60056002d82ba800b60aba002d8450800b60e56002d82b8800b60e1e002d8390800b60c82002d835a800b600ae002d8119800b6048a002d814f800b61072002d83ab800b60a62002d802a800b60d86002d8066800b6057a002d808e800b60b7e002d828a800b6005a003f8114817e2002304b30008c12e40023))
def a20 : List (Nat × Nat) := [(0,0x78028c12006e02f013c07401d), (8,0x2c00f106a028c12005e02780e803a011), (11,0x37605801e00a302f014007401d), (21,0x7f83f41760a3), (22,0x8883f81f607f030817809e02f)]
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
theorem routePg0 : ∀ i : Fin 64, outRef (0+i.val)/2<1149 ∧ newAt (outRef (0+i.val)/2)=(0+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg1 : ∀ i : Fin 64, outRef (64+i.val)/2<1149 ∧ newAt (outRef (64+i.val)/2)=(64+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routePg2 : ∀ i : Fin 8, outRef (128+i.val)/2<1149 ∧ newAt (outRef (128+i.val)/2)=(128+i.val) := by
  unfold outRef
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem routeNew (i : Nat) (hi : i<136) : outRef i/2<1149 ∧ newAt (outRef i/2)=i := by
  by_cases he0_1 : i<64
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

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg0 : ∀ i : Fin 64, newAt (0+i.val)<136 → wantedMask (newAt (0+i.val))=get4 s21 (0+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg1 : ∀ i : Fin 64, newAt (64+i.val)<136 → wantedMask (newAt (64+i.val))=get4 s21 (64+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg2 : ∀ i : Fin 64, newAt (128+i.val)<136 → wantedMask (newAt (128+i.val))=get4 s21 (128+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg3 : ∀ i : Fin 64, newAt (192+i.val)<136 → wantedMask (newAt (192+i.val))=get4 s21 (192+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg4 : ∀ i : Fin 64, newAt (256+i.val)<136 → wantedMask (newAt (256+i.val))=get4 s21 (256+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg5 : ∀ i : Fin 64, newAt (320+i.val)<136 → wantedMask (newAt (320+i.val))=get4 s21 (320+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg6 : ∀ i : Fin 64, newAt (384+i.val)<136 → wantedMask (newAt (384+i.val))=get4 s21 (384+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg7 : ∀ i : Fin 64, newAt (448+i.val)<136 → wantedMask (newAt (448+i.val))=get4 s21 (448+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg8 : ∀ i : Fin 64, newAt (512+i.val)<136 → wantedMask (newAt (512+i.val))=get4 s21 (512+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg9 : ∀ i : Fin 64, newAt (576+i.val)<136 → wantedMask (newAt (576+i.val))=get4 s21 (576+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg10 : ∀ i : Fin 64, newAt (640+i.val)<136 → wantedMask (newAt (640+i.val))=get4 s21 (640+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg11 : ∀ i : Fin 64, newAt (704+i.val)<136 → wantedMask (newAt (704+i.val))=get4 s21 (704+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg12 : ∀ i : Fin 64, newAt (768+i.val)<136 → wantedMask (newAt (768+i.val))=get4 s21 (768+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg13 : ∀ i : Fin 64, newAt (832+i.val)<136 → wantedMask (newAt (832+i.val))=get4 s21 (832+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg14 : ∀ i : Fin 64, newAt (896+i.val)<136 → wantedMask (newAt (896+i.val))=get4 s21 (896+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg15 : ∀ i : Fin 64, newAt (960+i.val)<136 → wantedMask (newAt (960+i.val))=get4 s21 (960+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg16 : ∀ i : Fin 64, newAt (1024+i.val)<136 → wantedMask (newAt (1024+i.val))=get4 s21 (1024+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newPg17 : ∀ i : Fin 61, newAt (1088+i.val)<136 → wantedMask (newAt (1088+i.val))=get4 s21 (1088+i.val) := by
  unfold wantedMask
  rw [Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.c6FreshBank]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem newEq (i : Nat) (hi : i<1149) : newAt i<136 → wantedMask (newAt i)=get4 s21 i := by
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
  · by_cases he9_13 : i<832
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
        · have h := newPg12 ⟨i-768,by omega⟩
          rw [show 768+(i-768)=i by omega] at h
          exact h
    · by_cases he13_15 : i<960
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

end C6NextNew
open Replay ReplayFast C6NextNew
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R2.H1 := by
  intro f h i hi
  have good := allReplay (seedInit f h)
  change Replay.Sat f (wantedMask i)
  have rr := routeNew i hi
  have ne := newEq _ rr.1 (by rw [rr.2];exact hi)
  rw [rr.2] at ne
  rw [ne]
  exact good _
