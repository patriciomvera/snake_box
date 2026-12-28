import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit000356
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem balance (w : List Nat) (bounds : ∀ x ∈ w, x < 64)
    (pairs : paired w) : 2 * w.countP odd6 = w.length := by
  match w with
  | [] => simp
  | [_] => exact False.elim pairs
  | x :: y :: xs =>
    have ih := balance xs (fun z hz => bounds z (by simp [hz])) pairs.2
    have f := flip x y (bounds x (by simp)) pairs.1
    cases ex : odd6 x <;> cases ey : odd6 y <;>
      simp [ex,ey] at f ⊢ <;> omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem balanceBoth (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w) (b : Bool) : missing w (columns b) = 8 := by
  have no : (columns b).Nodup := List.nodup_range.sublist List.filter_sublist
  have bal := balance w bounds pairs
  have cnt : w.countP (fun x => odd6 x == b) = 24 := by
    have splitCount (l : List Nat) :
        l.countP odd6 + l.countP (fun x => !odd6 x) = l.length := by
      induction l with
      | nil => simp
      | cons x xs ih => cases e : odd6 x <;> simp [e] <;> omega
    have := splitCount w
    cases b
    · simp; change w.countP (fun x => !odd6 x) = 24; omega
    · simp; change w.countP odd6 = 24; omega
  have eq : ((columns b).filter w.contains).length = w.countP (fun x => odd6 x == b) := by
    rw [List.countP_eq_length_filter]
    apply Nat.le_antisymm
    · apply List.Nodup.length_le_of_subset (no.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem] at hx ⊢
      exact ⟨hx.2,hx.1.2⟩
    · apply List.Nodup.length_le_of_subset (nd.sublist List.filter_sublist)
      intro x hx
      simp only [columns,List.mem_filter,List.contains_iff_mem,List.mem_range] at hx ⊢
      exact ⟨⟨bounds x hx.1,hx.2⟩,hx.1⟩
  have part := partition (columns b) w (fun _ => true)
  have trivialFilter (l : List Nat) : l.filter (fun _ => true) = l := by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  simp only [List.countP_eq_length_filter, trivialFilter] at part
  have total : (columns b).length = 32 := by cases b <;> decide
  unfold missing
  omega

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 24 z).toNat +
  (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 24) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,mult] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;> rcases Bool.eq_false_or_eq_true (adjacent 24 z) with b|b <;> rcases Bool.eq_false_or_eq_true (adjacent 40 z) with c|c <;> rcases Bool.eq_false_or_eq_true (adjacent 48 z) with d|d <;>
      simp only [a,b,c,d,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) := ∀ z ∈ columns true, ¬bad w z = true
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,24,40,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) = 16 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0,24,40,48]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 24 (by decide)
  have h2 := bound 40 (by decide)
  have h3 := bound 48 (by decide)
  exact List.countP_eq_zero.mp (show (columns true).countP (bad w) = 0 by omega)
end Q7.Orbit000356
namespace Q7.Orbit000356
abbrev Path := Fin 52 → Bool × Fin 64
abbrev pack (x : Fin 64) := x.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_lt (x : Fin 64) : pack x < 64 := x.isLt
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pack_injective : Function.Injective pack := fun _ _ e => Fin.ext e
abbrev col (p : Path) (i : Fin 52) := pack (p i).2
abbrev Good (p : Path) := Function.Injective p ∧ ∀ i j,
  ((p i).1=(p j).1 ∧ adjacent (col p i) (col p j)) ∨ ((p i).1≠(p j).1 ∧ (p i).2=(p j).2) ↔
  i.val+1=j.val ∨ j.val+1=i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adj_pack (x y : Fin 64) : adjacent (pack x) (pack y) ↔ adjacent (pack x) (pack y) := Iff.rfl
def Ports (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47) :=
  [col p ⟨a,by omega⟩,col p ⟨a+1+b+1,by omega⟩,
   col p ⟨a+1+b+1+c,by omega⟩,col p ⟨a+1+b+1+c+1+d+1,by omega⟩]

def side (p : Path) (k l m n : Nat) (i : Nat) :=
  if i ≤ k ∨ (l < i ∧ i ≤ m) ∨ n < i then (p 0).1 else !(p 0).1


def Shape (p : Path) (a b c d e : Nat) :=
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sides (p : Path) (a b c d e : Nat) (_ : a+b+c+d+e=47) (sh : Shape p a b c d e) :
    ∀ i, (p i).1 = side p a (a+b+1) (a+b+c+2) (a+b+c+d+3) i.val := sh
structure Cuts where
  k : Nat
  l : Nat
  m : Nat
  n : Nat
  kl : k+1 < l
  lm : l+1 < m
  mn : m+1 < n
  hi : n < 51

def Cuts.cross (t : Cuts) (i : Nat) := i=t.k ∨ i=t.l ∨ i=t.m ∨ i=t.n
def Cuts.rank (t : Cuts) (i : Nat) :=
  if i ≤ t.k then i else if i ≤ t.l then i-1 else if i ≤ t.m then i-2 else if i ≤ t.n then i-3 else i-4

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem step (t : Cuts) (p : Path) (ord : Good p)
    (sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val)
    (i j : Fin 52) (ij : i.val+1=j.val) :
    (t.cross i.val ∧ t.rank i.val = t.rank j.val ∧ col p i = col p j ∧ (p i).1 ≠ (p j).1) ∨
    (¬t.cross i.val ∧ t.rank i.val + 1 = t.rank j.val ∧ adjacent (col p i) (col p j)) := by
  have a := t.kl
  have b := t.lm
  have c := t.mn
  have dh : (p i).1 ≠ (p j).1 ↔ t.cross i.val := by
    rw [sh,sh]
    unfold side Cuts.cross
    split <;> split <;> simp <;> omega
  rcases (ord.2 i j).mpr (Or.inl ij) with h | h
  · have nc := mt dh.mpr (fun z => z h.1)
    refine Or.inr ⟨nc,?_,(adj_pack _ _).mpr h.2⟩
    unfold Cuts.cross at nc
    unfold Cuts.rank
    repeat' first | omega | split
  · have cr := dh.mp h.1
    refine Or.inl ⟨cr,?_,congrArg pack h.2,h.1⟩
    unfold Cuts.cross at cr
    unfold Cuts.rank
    repeat' first | omega | split

def Cuts.pick (t : Cuts) (i : Fin 48) : Fin 52 :=
  ⟨if i.val ≤ t.k then i.val else if i.val+1 ≤ t.l then i.val+1 else
    if i.val+2 ≤ t.m then i.val+2 else if i.val+3 ≤ t.n then i.val+3 else i.val+4,
    by repeat' first | omega | split⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.right (t : Cuts) (i : Fin 48) : t.rank (t.pick i) = i.val := by
  unfold pick rank
  simp only
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.bound (t : Cuts) (i : Fin 52) : t.rank i.val < 48 := by
  have := t.kl; have := t.lm; have := t.mn; have := t.hi
  unfold rank
  repeat' first | omega | split

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Cuts.fiber (t : Cuts) (i j : Fin 52) (le : i.val < j.val) :
    t.rank i.val = t.rank j.val → i.val+1=j.val := by
  have := t.kl; have := t.lm; have := t.mn
  unfold rank
  repeat' first | omega | split | intro

structure Trace (t : Cuts) (p : Path) : Prop where
  ord : Good p
  sh : ∀ i, (p i).1 = side p t.k t.l t.m t.n i.val

variable {t : Cuts} {p : Path}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.same (h : Trace t p) (i j : Fin 52) :
    col p i = col p j ↔ t.rank i.val = t.rank j.val := by
  have f : ∀ u v : Fin 52, u.val + 1 = v.val →
      (col p u = col p v ↔ t.rank u.val = t.rank v.val) := by
    intro u v uv
    rcases step t p h.ord h.sh u v uv with a|a
    · exact iff_of_true a.2.2.1 a.2.1
    · have ne : col p u ≠ col p v := by
        intro eq
        have ad := a.2.2
        rw [eq, adjacent,Nat.xor_self] at ad
        contradiction
      exact iff_of_false ne (by have := a.2.1; omega)
  constructor
  · intro eq
    by_cases s : (p i).1 = (p j).1
    · rw [h.ord.1 (Prod.ext s (pack_injective eq))]
    rcases (h.ord.2 i j).mp (Or.inr ⟨s,pack_injective eq⟩) with a|a
    · exact (f i j a).mp eq
    · exact ((f j i a).mp eq.symm).symm
  · intro e
    by_cases l : i.val < j.val
    · exact (f i j (t.fiber i j l e)).mpr e
    by_cases g : j.val < i.val
    · exact ((f j i (t.fiber j i g e.symm)).mpr e.symm).symm
    rw [show i=j from Fin.ext (by omega)]

def walk (t : Cuts) (p : Path) := List.ofFn fun i : Fin 48 => col p (t.pick i)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.mem (h : Trace t p) (x : Nat) : x ∈ walk t p ↔ ∃ i, col p i = x := by
  rw [walk,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩; exact ⟨_,rfl⟩
  · rintro ⟨i,rfl⟩
    exact ⟨⟨_,t.bound i⟩,(h.same _ _).mpr (t.right _)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.nd (h : Trace t p) : (walk t p).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj lt eq
  simp only [walk,List.getElem_ofFn] at eq
  have e := (h.same _ _).mp eq
  rw [t.right,t.right] at e
  exact Nat.ne_of_lt lt e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem paired_fn {n : Nat} (f : Fin n → Nat) (even : n%2 = 0)
    (adj : ∀ i j, i.val+1=j.val → adjacent (f i) (f j)) : paired (List.ofFn f) := by
  match n with
  | 0 => simp [paired]
  | 1 => omega
  | n+2 =>
    rw [List.ofFn_succ,List.ofFn_succ,paired]
    exact ⟨adj 0 (Fin.succ 0) rfl,paired_fn _ (by omega) (fun i j e =>
      adj i.succ.succ j.succ.succ (by simp; omega))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.pairs (h : Trace t p) : paired (walk t p) := by
  apply paired_fn _ (by decide)
  intro i j ij
  have r := t.right j
  have pos : 0 < (t.pick j).val := by
    apply Classical.byContradiction; intro e
    rw [show (t.pick j).val=0 by omega] at r
    simp [Cuts.rank] at r
    omega
  let v : Fin 52 := ⟨(t.pick j).val - 1,by omega⟩
  have ev : v.val+1=(t.pick j).val := by simp [v]; omega
  rcases step t p h.ord h.sh v (t.pick j) ev with a|a
  · have ne : (t.pick j).val ≠ 0 := by omega
    have pick_first : ∀ u : Fin 52, t.rank u.val = j.val → (t.pick j).val ≤ u.val := by
      intro u
      unfold Cuts.rank Cuts.pick
      simp only
      repeat' first | omega | split | intro
    have := pick_first v (a.2.1.trans r)
    omega
  · have eq := (h.same v (t.pick i)).mpr (by rw [t.right]; have := a.2.1; omega)
    rw [← eq]
    exact a.2.2

def Double (p : Path) (x : Nat) := ∃ i j : Fin 52, i.val+1=j.val ∧
  col p i = x ∧ col p j = x ∧ (p i).1 ≠ (p j).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.doubled (h : Trace t p) (i : Fin 52) (cr : t.cross i.val) : Double p (col p i) := by
  have b : i.val < 51 := by
    have := t.kl; have := t.lm; have := t.mn; have := t.hi
    unfold Cuts.cross at cr
    omega
  let j : Fin 52 := ⟨i.val+1,by omega⟩
  rcases step t p h.ord h.sh i j rfl with a|a
  · exact ⟨i,j,rfl,rfl,a.2.2.1.symm,a.2.2.2⟩
  · exact (a.1 cr).elim

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Trace.degree (h : Trace t p) (x : Nat) (dbl : Double p x) :
    (walk t p).countP (adjacent x) ≤ 2 := by
  obtain ⟨i,j,ij,ci,cj,ne⟩ := dbl
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(j.val+1)%52,by omega⟩
  rw [List.countP_eq_length_filter]
  suffices sub : (walk t p).filter (adjacent x) ⊆ [col p l,col p r] from
    (h.nd.sublist List.filter_sublist).length_le_of_subset sub
  intro y mem
  obtain ⟨m,a⟩ := List.mem_filter.mp mem
  obtain ⟨v,rfl⟩ := (h.mem y).mp m
  have sep : col p v ≠ x := by
    intro eq
    rw [eq,adjacent,Nat.xor_self] at a
    contradiction
  have vi : v ≠ i := fun e => sep (e ▸ ci)
  have vj : v ≠ j := fun e => sep (e ▸ cj)
  have close : ∀ u, col p u = x → (p u).1 = (p v).1 →
      u.val+1=v.val ∨ v.val+1=u.val := by
    intro u c s
    rw [← c] at a
    exact (h.ord.2 u v).mp (Or.inl ⟨s,(adj_pack _ _).mp a⟩)
  by_cases si : (p i).1 = (p v).1
  · have := close i ci si
    have eq : v = l := Fin.ext (by simp [l]; omega)
    exact List.mem_cons.mpr (Or.inl (congrArg (col p) eq))
  · have sj : (p j).1 = (p v).1 := by
      cases e : (p i).1 <;> cases f : (p j).1 <;> cases g : (p v).1 <;> simp_all
    have := close j cj sj
    have eq : v = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show j.val+1<52 by omega)]; omega)
    simp [eq]

def cutsOf (a b c d e : Nat) (len : a+b+c+d+e=47) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) :
    Cuts := ⟨a,a+b+1,a+b+c+2,a+b+c+d+3,by omega,by omega,by omega,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem port_double {a b c d e : Nat} {len : a+b+c+d+e=47} {hb : 2≤b} {hc : 2≤c} {hd : 2≤d}
    (h : Trace (cutsOf a b c d e len hb hc hd) p) (x : Nat)
    (hx : x ∈ Ports p a b c d e len) : Double p x := by
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false] at hx
  have after : ∀ i : Fin 52, i.val = a+1+b+1 ∨ i.val = a+1+b+1+c+1+d+1 → Double p (col p i) := by
    intro i e1
    let j : Fin 52 := ⟨i.val-1,by omega⟩
    have cr : (cutsOf a b c d e len hb hc hd).cross j.val := by
      simp only [Cuts.cross,cutsOf,j]
      rcases e1 with e1|e1
      · right; left; omega
      · right; right; right; omega
    rcases step _ _ h.ord h.sh j i (by simp [j]; omega) with g|g
    · rw [← g.2.2.1]; exact h.doubled j cr
    · exact (g.1 cr).elim
  rcases hx with rfl|rfl|rfl|rfl
  · exact h.doubled _ (Or.inl rfl)
  · exact after _ (Or.inl rfl)
  · apply h.doubled; right; right; left; simp [cutsOf]; omega
  · exact after _ (Or.inr rfl)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridge (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : Ports p a b c d e len = [0,24,40,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit000356
namespace Cert000356
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

def pos (i : Nat) := 2^(2*i)
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem resolve (f : Nat → Bool) (a b i : Nat) (u : Valid f a) (v : Valid f b) :
    Valid f ((a ^^^ pos i) ||| (b ^^^ neg i)) := by
  obtain ⟨x,hx,ex⟩ := u
  obtain ⟨y,hy,ey⟩ := v
  by_cases h : 2*i=x
  · by_cases g : 2*i+1=y
    · subst x y
      rw [show 2*i/2=i by omega,show 2*i%2=0 by omega] at ex
      rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega] at ey
      simp_all
    · exact ⟨y,by simp [Nat.testBit_or,Nat.testBit_xor,neg,g,hy],ey⟩
  · exact ⟨x,by simp [Nat.testBit_or,Nat.testBit_xor,pos,h,hx],ex⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem empty (f : Nat → Bool) (h : Valid f 0) : False := by
  obtain ⟨k,hk,_⟩ := h
  simp at hk
end Cert000356
namespace Cert000356
open Q7.Orbit000356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,24,40,48]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

structure Model (f : Assignment) : Prop where
  port : ∀ x s, x ∈ ports → s < 2 → f (slot x s) = true
  sep : ∀ x, x < 64 → x ∉ ports → f (slot x 0) = true → f (slot x 1) = true → False
  upper : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 2 else 3) → f (slot x s) = true →
    (∀ y ∈ ns, f (slot y s) = true) → False
  lower : ∀ x s ns, x < 64 → s < 2 → goodNs x ns →
    ns.length = (if pin x then 6 else 5) → f (slot x s) = true →
    (s = 0 ∧ f (endpoint x) = true) ∨ ∃ y ∈ ns, f (slot y s) = true
  bit : ∀ x i, x < 64 → i < 6 → f (endpoint x) = true → f (digit x i) = true
  conflict : ∀ k, k < 12 → f (193+2*k) = true → f (194+2*k) = true → False
  forced : ∀ x, x ∈ columns true → 2 ≤ mult x → ¬present f x
  filled : ∀ x, x ∈ columns true → mult x = 0 → present f x

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

namespace Model
variable {f : Assignment} (m : Model f)
include m
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pinC (x s : Nat) (h : x ∈ ports ∧ s < 2) : Valid f (pos (slot x s)) :=
  posOk (m.port x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sepC (x : Nat) (h : x < 64 ∧ x ∉ ports) : Valid f (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : f (slot x 0)
  · exact right (negOk (m.sep x h.1 h.2 a))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem upC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 2 else 3)) :
    Valid f (neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · apply right
    apply Classical.byContradiction
    intro no
    apply m.upper x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a
    intro y hy
    exact Classical.byContradiction (fun ne => no (anyOk (g:=fun z => neg (slot z s)) hy (negOk ne)))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem lowC (x s : Nat) (ns : List Nat)
    (h : x < 64 ∧ s < 2 ∧ goodNs x ns ∧ ns.length = (if pin x then 6 else 5)) :
    Valid f (neg (slot x s) ||| (if s = 0 then pos (endpoint x) else 0) |||
      lits (fun y => pos (slot y s)) ns) := by
  by_cases a : f (slot x s)
  · rcases m.lower x s ns h.1 h.2.1 h.2.2.1 h.2.2.2 a with ⟨rfl,b⟩|⟨y,hy,b⟩
    · exact left (right (posOk b))
    · exact right (anyOk (g:=fun z => pos (slot z s)) hy (posOk b))
  exact left (left (negOk a))
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bitC (x i : Nat) (h : x < 64 ∧ i < 6) : Valid f (neg (endpoint x) ||| pos (digit x i)) := by
  by_cases a : f (endpoint x)
  · exact right (posOk (m.bit x i h.1 h.2 a))
  exact left (negOk a)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem conC (k : Nat) (h : k < 12) : Valid f (neg (193+2*k) ||| neg (194+2*k)) := by
  by_cases a : f (193+2*k)
  · exact right (negOk (m.conflict k h a))
  exact left (negOk a)
def both (x : Nat) := pos (slot x 0) ||| pos (slot x 1)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem forcedC (x s : Nat) (h : x ∈ columns true ∧ 2 ≤ mult x ∧ s < 2) :
    Valid f (neg (slot x s)) := by
  apply negOk
  intro yes
  apply m.forced x h.1 h.2.1
  have := h.2.2
  rcases (show s = 0 ∨ s = 1 by omega) with rfl|rfl
  · exact Or.inl yes
  · exact Or.inr yes
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem filledC (x : Nat) (h : x ∈ columns true ∧ mult x = 0) :
    Valid f (both x) := by
  exact (m.filled x h.1 h.2).elim (fun a => left (posOk a)) (fun a => right (posOk a))
end Model
end Cert000356
namespace Q7.Orbit000356
open Cert000356
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (t : Cuts) (p : Path) : Prop extends Trace t p where
  dbl : ∀ x ∈ ports, Double p x
  only : ∀ i : Fin 52, t.cross i.val → col p i ∈ ports

variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physical {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : Ports p a b c d e len = ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x (portsEq.symm ▸ hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  rw [←portsEq]
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.endLayer (h : Physical t p) : layer p 51 = 0 := by
  have e := h.sh 51
  rw [side,if_pos (by right; right; exact t.hi)] at e
  exact if_pos e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.both (h : Physical t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.sameCol (h : Physical t p) (i j : Fin 52) (eq : col p i = col p j) (ne : i ≠ j) :
    col p i ∈ ports := by
  have dif : (p i).1 ≠ (p j).1 := fun e => ne (h.ord.1 (Prod.ext e (pack_injective eq)))
  have cross : ∀ u v : Fin 52, u.val+1=v.val → col p u = col p v → col p u ∈ ports := by
    intro u v uv e
    rcases step _ _ h.ord h.sh u v uv with g|g
    · exact h.only u g.1
    · have := (h.toTrace.same u v).mp e
      have := g.2.1
      omega
  rcases (h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective eq⟩) with a|a
  · exact cross i j a eq
  · rw [eq]; exact cross j i a eq.symm

def color (p : Path) (i : Fin 52) : Bool := odd6 (col p i) != (p i).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem flipSix (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.opp (h : Physical t p) : odd6 (col p 0) ≠ odd6 (col p 51) := by
  have flip : ∀ i j : Fin 52, i.val+1=j.val → color p j = !(color p i) := by
    intro i j ij
    unfold color
    rcases (h.ord.2 i j).mpr (Or.inl ij) with ⟨s,a⟩|⟨s,a⟩
    · have e := flipSix _ _ (col_lt p i) ((adj_pack _ _).mpr a)
      rw [s]
      revert e
      change (odd6 (col p i) != odd6 (col p j)) = true → _
      cases odd6 (col p i) <;> cases odd6 (col p j) <;> cases (p j).1 <;> decide
    · rw [show col p i = col p j from congrArg pack a,Bool.eq_not_of_ne s]
      cases odd6 (col p j) <;> cases (p j).1 <;> decide
  have parity : ∀ n (hn : n < 52), color p ⟨n,hn⟩ =
      if n%2=0 then color p 0 else !(color p 0) := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [flip ⟨n,by omega⟩ ⟨n+1,hn⟩ rfl,ih]
      split <;> split <;> first | omega | simp
  have e : color p 51 = !(color p 0) := parity 51 (by decide)
  have s : (p 51).1 = (p 0).1 := (layer_eq p 51 0).mp (by rw [h.endLayer];simp [layer])
  intro eq
  unfold color at e
  rw [eq,s] at e
  exact (Bool.not_eq_self _).mp e.symm

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 192 then EndAt p (n-129)
                else ∃ x i, EndAt p x ∧ i < 6 ∧ digit x i = n)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem atEnd {x : Nat} (hx : x < 64) : assign p (endpoint x) = true ↔ EndAt p x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),show 129+x-129=x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bits {x i : Nat} (hx : x < 64) (hi : i < 6) (a : assign p (endpoint x) = true) :
    assign p (digit x i) = true := by
  have lo : 192 < digit x i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨x,i,(atEnd hx).mp a,hi,rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.conflict (h : Physical t p) (k : Nat) (_ : k < 12)
    (a : assign p (193+2*k) = true) (b : assign p (194+2*k) = true) : False := by
  unfold assign at a b
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)] at a b
  obtain ⟨x,i,ex,hi,dx⟩ := a
  obtain ⟨y,j,ey,hj,dy⟩ := b
  unfold digit at dx dy
  have eq : odd6 x = odd6 y ∧ i = j := by
    cases px : odd6 x <;> cases py : odd6 y <;>
      cases bx : x.testBit i <;> cases byy : y.testBit j <;>
      simp only [px,py,bx,byy,Bool.toNat_false,Bool.toNat_true] at dx dy <;> simp <;> omega
  have xy : x = y := by
    have neq := h.opp
    rcases ex with rfl|rfl <;> rcases ey with rfl|rfl <;> first | rfl | exact (neq eq.1).elim | exact (neq eq.1.symm).elim
  rw [xy,eq.2] at dx
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.present_iff (h : Physical t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ walk t p := by
  rw [present, cell hx (by decide),cell hx (by decide), h.toTrace.mem]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
variable {p : Path} {t : Cuts}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem adjBound {x y : Nat} (bx : x < 64) (a : adjacent x y) : y < 64 := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => decide ((i.val ^^^ k) < 64)) = true := by decide
  have g := List.all_eq_true.mp (all ⟨x,bx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp [← Nat.xor_assoc] at g
  exact g

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.upper (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 2 else 3)
    (a : assign p (slot x s)) (all : ∀ y ∈ ns, assign p (slot y s) = true) : False := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have close : ∀ j : Fin 52, (i.val+1=j.val ∨ j.val+1=i.val) →
      col p j ∈ [col p l,col p r] := by
    intro j e
    rcases e with e|e
    · have g : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)]; omega)
      simp [g]
    · have g : j=l := Fin.ext (by simp [l]; omega)
      simp [g]
  have sub : ns ⊆ [col p l,col p r] := by
    intro y hy
    have adj := n.2 y hy
    obtain ⟨j,cj,lj⟩ := (cell (adjBound bx adj) bs).mp (all y hy)
    rw [← ci,← cj] at adj
    rw [← cj]
    exact close j ((h.ord.2 i j).mp (Or.inl ⟨(layer_eq p i j).mp (li.trans lj.symm),
      (adj_pack _ _).mp adj⟩))
  split at sz
  · rename_i hit
    have hp : x ∈ ports := List.contains_iff_mem.mp hit
    have xx : x ∉ ns := by
      intro hx
      have ad := n.2 x hx
      rw [adjacent,Nat.xor_self] at ad; contradiction
    have ox : x ∈ [col p l,col p r] := by
      obtain ⟨j,cj,lj⟩ := h.both x (1-s) hp (by omega)
      have dif : (p i).1 ≠ (p j).1 := by
        intro e
        have := (layer_eq p i j).mpr e
        omega
      rw [← cj]
      exact close j ((h.ord.2 i j).mp (Or.inr ⟨dif,pack_injective (ci.trans cj.symm)⟩))
    have b := (List.nodup_cons.mpr ⟨xx,n.1⟩).length_le_of_subset (List.cons_subset.mpr ⟨ox,sub⟩)
    simp [sz] at b
  · have b := n.1.length_le_of_subset sub
    simp [sz] at b

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.lower (h : Physical t p) (x s : Nat) (ns : List Nat)
    (bx : x<64) (bs : s<2) (n : goodNs x ns) (sz : ns.length = if pin x then 6 else 5)
    (a : assign p (slot x s)) :
    (s = 0 ∧ assign p (endpoint x) = true) ∨ ∃ y ∈ ns, assign p (slot y s) = true := by
  obtain ⟨i,ci,li⟩ := (cell bx bs).mp a
  by_cases lo : i = 0
  · subst i
    exact Or.inl ⟨by simpa [layer] using li.symm,(atEnd bx).mpr (Or.inl ci)⟩
  by_cases hi : i = 51
  · subst i
    exact Or.inl ⟨li.symm.trans h.endLayer,(atEnd bx).mpr (Or.inr ci)⟩
  right
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨i.val+1,by omega⟩
  have le : l.val+1=i.val := by simp [l]; omega
  have re : i.val+1=r.val := rfl
  have lr : col p l ≠ col p r := by
    intro eq
    have := t.fiber l r (by omega) ((h.toTrace.same l r).mp eq)
    omega
  apply Classical.byContradiction
  intro no
  have near : ∀ j : Fin 52, i.val+1=j.val ∨ j.val+1=i.val →
      (col p j = x ∧ x ∈ ports) ∨ (adjacent x (col p j) = true ∧ col p j ∉ ns) := by
    intro j ij
    rcases (h.ord.2 i j).mpr ij with ⟨sl,adj⟩|⟨dif,eq⟩
    · right
      refine ⟨ci ▸ (adj_pack _ _).mpr adj,?_⟩
      intro mem
      exact no ⟨_,mem,(cell (col_lt p j) bs).mpr ⟨j,rfl,((layer_eq p i j).mpr sl).symm.trans li⟩⟩
    · have same : col p i = col p j := congrArg pack eq
      exact Or.inl ⟨same.symm.trans ci,ci ▸ h.sameCol i j same (by omega)⟩
  have six : ∀ y, adjacent x y → y ∉ ns → ns.length ≤ 5 := by
    intro y ad ny
    have b := sixCap (x:=x) (List.nodup_cons.mpr ⟨ny,n.1⟩) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|m
      · exact ad
      exact n.2 _ m)
    simp at b
    omega
  have u := near l (Or.inr le)
  have v := near r (Or.inl re)
  simp only [pin,List.contains_iff_mem] at sz
  rcases u with ⟨u,hp⟩|⟨u,nu⟩ <;> rcases v with ⟨v,hq⟩|⟨v,nv⟩
  · exact lr (u.trans v.symm)
  · rw [if_pos hp] at sz; have := six _ v nv; omega
  · rw [if_pos hq] at sz; have := six _ u nu; omega
  · have nd : (col p l :: col p r :: ns).Nodup :=
      List.nodup_cons.mpr ⟨by simp [lr,nu],List.nodup_cons.mpr ⟨nv,n.1⟩⟩
    have b := sixCap (x:=x) nd (by
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl|rfl|m
      · exact u
      · exact v
      exact n.2 _ m)
    simp at b
    split at sz <;> omega
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 24 40 48 = [0, 0, 0, 3, 5, 6] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,?_,?_⟩
  · intro x s hx hs
    have bx : x<64 := by
      simp [ports] at hx;omega
    exact (cell bx hs).mpr (h.both x s hx hs)
  · intro x bx out a b
    obtain ⟨i,ci,li⟩ := (cell bx (by decide)).mp a
    obtain ⟨j,cj,lj⟩ := (cell bx (by decide)).mp b
    apply out
    rw [← ci]
    exact h.sameCol i j (ci.trans cj.symm) (by intro e; subst j;omega)
  · intro x hx h2 yes
    have bx := List.mem_range.mp (List.mem_filter.mp hx).1
    have mem := (h.present_iff bx).mp yes
    apply cut true x hx
    simp [bad,mem,h2]
  · intro x hx h0
    have bx := List.mem_range.mp (List.mem_filter.mp hx).1
    apply (h.present_iff bx).mpr
    apply Classical.byContradiction
    intro no
    apply cut true x hx
    simp [bad,no,h0]
end Q7.Orbit000356
namespace Q7.Orbit000356
open Cert000356
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem physicalSet {p : Path} {a b c d e : Nat} (len : a+b+c+d+e=47) (ord : Good p) (sh : Shape p a b c d e)
    (hb : 2≤b) (hc : 2≤c) (hd : 2≤d) (portsEq : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ ports) :
    Physical (cutsOf a b c d e len hb hc hd) p := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h, fun x hx => port_double h x ((portsEq x).mpr hx), ?_⟩
  intro i cr
  have hit : ∀ j : Fin 52, i.val+1=j.val → col p i = col p j := by
    intro j e1
    rcases step _ _ ord h.sh i j e1 with g|g
    · exact g.2.2.1
    · exact (g.1 cr).elim
  apply (portsEq _).mp
  simp only [Ports,List.mem_cons,List.not_mem_nil,or_false]
  simp only [Cuts.cross,cutsOf] at cr
  rcases cr with f|f|f|f
  · left; exact congrArg (col p) (Fin.ext f)
  · right; left; apply hit; simp; omega
  · right; right; left; apply congrArg (col p); apply Fin.ext; simp; omega
  · right; right; right; apply hit; simp; omega


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem bridgeSet (p : Path) (a b c d e : Nat) (len : a+b+c+d+e=47)
    (ord : Good p) (sh : Shape p a b c d e) (hb : 2≤b) (hc : 2≤c) (hd : 2≤d)
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 24, 40, 48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit000356

open Q7.Orbit000356 Cert000356



namespace ReplayFast

def Sat (f : Nat → Bool) (m : Nat) : Prop :=
  ∃ i, m.testBit i = true ∧ f (i / 2) = (i % 2 == 0)

def merge (x y k : Nat) : Nat :=
  (x ^^^ (2 ^ (2 * k))) ||| (y ^^^ (2 ^ (2 * k + 1)))

theorem merge_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) (b : Sat f y) (k : Nat) :
    Sat f (merge x y k) := by
  obtain ⟨i, h, e⟩ := a
  obtain ⟨j, g, d⟩ := b
  by_cases u : 2 * k = i
  · by_cases v : 2 * k + 1 = j
    · subst i j
      have e' : f k = true := by simpa [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using e
      have d' : f k = false := by
        have h1 : (2 * k + 1) / 2 = k := by omega
        have h2 : (2 * k + 1) % 2 = 1 := by omega
        rw [h1, h2] at d
        exact d
      rw [e'] at d'; cases d'
    · refine ⟨j, ?_, d⟩
      simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, v, g]
  · refine ⟨i, ?_, e⟩
    simp [merge, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow, u, h]

theorem or_sound {f : Nat → Bool} {x y : Nat} (a : Sat f x) : Sat f (x ||| y) := by
  obtain ⟨i, h, e⟩ := a
  exact ⟨i, by simp [Nat.testBit_or, h], e⟩

theorem refute {f : Nat → Bool} (h : Sat f 0) : False := by
  obtain ⟨i, a, _⟩ := h
  simp at a

def evenMask (n : Nat) : Nat := (4 ^ n - 1) / 3

theorem evenMask_succ (n : Nat) : evenMask (n + 1) = 1 + 4 * evenMask n := by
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
  unfold evenMask
  have h4 : 4 ^ (n + 1) = 4 * 4 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
  have hge : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by decide)
  obtain ⟨q, hq⟩ := hdiv n
  omega

theorem evenMask_even (n : Nat) : ∀ k, (evenMask n).testBit k = true → k % 2 = 0 := by
  induction n with
  | zero => intro k hk; simp [evenMask] at hk
  | succ n ih =>
    intro k hk
    rw [evenMask_succ] at hk
    match k with
    | 0 => rfl
    | 1 =>
      have : (1 + 4 * evenMask n).testBit 1 = false := by
        rw [Nat.testBit_succ]
        have h1 : (1 + 4 * evenMask n) / 2 = 2 * evenMask n := by omega
        rw [h1, Nat.testBit_zero]
        have h2 : (2 * evenMask n) % 2 = 0 := by omega
        simp [h2]
      rw [this] at hk; cases hk
    | k + 2 =>
      rw [Nat.testBit_succ, Nat.testBit_succ] at hk
      have hdiv : (1 + 4 * evenMask n) / 2 / 2 = evenMask n := by omega
      rw [hdiv] at hk
      have := ih k hk
      omega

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

theorem res_sound {f : Nat → Bool} {n x y : Nat} (a : Sat f x) (b : Sat f y) :
    Sat f (res (evenMask n) x y) := by
  unfold res; dsimp only; split
  · rename_i hm
    have hm0 : ((x &&& (y >>> 1)) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm
    obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
    have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
    have hev : j % 2 = 0 := evenMask_even n j hmask
    have hj2 : j = 2 * (j / 2) := by omega
    rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
    exact merge_sound a b (j / 2)
  · split
    · rename_i hm2
      have hm0 : (((x >>> 1) &&& y) &&& evenMask n) ≠ 0 := by intro h; simp [h] at hm2
      obtain ⟨j, hj_bit, hj_eq⟩ := lsb_pow2 _ hm0
      have hmask : (evenMask n).testBit j = true := by simp [Nat.testBit_and] at hj_bit; exact hj_bit.2
      have hev : j % 2 = 0 := evenMask_even n j hmask
      have hj2 : j = 2 * (j / 2) := by omega
      rw [hj_eq, hj2, show 2 ^ (2 * (j / 2)) * 2 = 2 ^ (2 * (j / 2) + 1) by rw [Nat.pow_succ]]
      exact merge_sound b a (j / 2)
    · exact or_sound a

/-- Compact sparse clause decoder: packs 13-bit literal indices (supports up to 4,096 vars). -/
def mkLits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

inductive Store4 where
  | tip : Nat → Store4
  | node : Store4 → Store4 → Store4 → Store4 → Store4

def lf (v : Nat) : Store4 := .tip (mkLits 64 v)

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

def Good4 (f : Nat → Bool) (s : Store4) : Prop := ∀ i, Sat f (get4 s i)

theorem put4_sound {f : Nat → Bool} (n : Nat) {s : Store4} (h : Good4 f s) (i : Nat) {x : Nat} (hx : Sat f x) :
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

def Claims4 (f : Nat → Bool) : Store4 → Prop
  | .tip m => Sat f m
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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

def runProg (depth : Nat) (mask : Nat) : Store4 × Nat → Prog → Store4 × Nat
  | st, .w4 a b c d =>
    let st := stepWord depth mask st a
    let st := stepWord depth mask st b
    let st := stepWord depth mask st c
    stepWord depth mask st d
  | st, .seq p q => runProg depth mask (runProg depth mask st p) q

theorem stepTok_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (tok : Nat) :
    Good4 f (stepTok depth (evenMask n) st tok).1 ∧ Sat f (stepTok depth (evenMask n) st tok).2 := by
  unfold stepTok; dsimp only; split
  · exact ⟨hs, ha⟩
  · split
    · exact ⟨hs, hs _⟩
    · split
      · exact ⟨hs, res_sound ha (hs _)⟩
      · exact ⟨put4_sound depth hs _ ha, ha⟩

theorem stepWord_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (w : Nat) :
    Good4 f (stepWord depth (evenMask n) st w).1 ∧ Sat f (stepWord depth (evenMask n) st w).2 := by
  unfold stepWord; dsimp only
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

theorem runProg_sound {f : Nat → Bool} (depth n : Nat) {st : Store4 × Nat}
    (hs : Good4 f st.1) (ha : Sat f st.2) (p : Prog) :
    Good4 f (runProg depth (evenMask n) st p).1 ∧ Sat f (runProg depth (evenMask n) st p).2 := by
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

/-- Chunked splice: transfers ONLY the changed live slots between independent kernel theorems,
    resetting Lean's WHNF cache so peak RAM stays flat across arbitrary numbers of chunks! -/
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

theorem finish_prog {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = 0) : False := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact refute h

theorem finish_target {f : Nat → Bool} (depth n : Nat) {s : Store4} (hs : Good4 f s) (p : Prog)
    {m : Nat} (he : (runProg depth (evenMask n) (s, get4 s 0) p).2 = m) : Sat f m := by
  have h := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).2
  rw [he] at h
  exact h


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s688615 : Store4 := (node (node (node (node (node (node (lf 34630798340) (lf 13167629813984310) (lf 34630798340) (lf 34630798340)) (node (lf 13835193863) (lf 202067) (lf 13835193863) (lf 13835193863)) (lf 34275686047) (lf 58571483)) (node (node (lf 13766479907972) (lf 34023008957) (lf 13766479907972) (lf 13766479907972)) (node (lf 89647) (lf 209275) (lf 89647) (lf 89647)) (lf 28911177351) (lf 34284089039)) (node (node (lf 21378702983) (lf 34560406209) (lf 21378702983) (lf 21378702983)) (lf 48589461) (lf 12771432007) (lf 14119899689)) (node (node (lf 25140475531) (lf 207147) (lf 25140475531) (lf 25140475531)) (lf 49641131) (lf 64336597) (lf 34288819947))) (node (node (node (lf 51714693) (lf 6777925770117427256) (lf 51714693) (lf 51714693)) (node (lf 10418427941898248) (lf 218465) (lf 10418427941898248) (lf 10418427941898248)) (lf 25954185905) (lf 16802691669)) (node (node (lf 44906123) (lf 17076895295) (lf 44906123) (lf 44906123)) (node (lf 25681548943) (lf 80926) (lf 25681548943) (lf 25681548943)) (lf 29180138121) (lf 34553052889)) (node (node (lf 4464141) (lf 205711) (lf 4464141) (lf 4464141)) (lf 5588619561984085014) (lf 32132404879) (lf 122603)) (node (node (lf 24935967) (lf 207155) (lf 24935967) (lf 24935967)) (lf 16794286637) (lf 31239751) (lf 8953355324476622))) (node (node (node (lf 39657095) (lf 17078482539) (lf 39657095) (lf 39657095)) (node (lf 7930664459) (lf 216427) (lf 7930664459) (lf 7930664459)) (lf 13575162373) (lf 58043085)) (node (node (lf 53811851) (lf 9024755801373886) (lf 53811851) (lf 53811851)) (lf 32392961681) (lf 14385190411) (lf 61459684)) (node (node (lf 76309) (lf 213265) (lf 76309) (lf 76309)) (lf 14970409) (lf 28105872017) (lf 66446053)) (node (node (lf 7824008685366414) (lf 222127) (lf 7824008685366414) (lf 7824008685366414)) (lf 49638061) (lf 16263720521) (lf 67494609))) (node (node (node (lf 9802355205) (lf 17488635876538) (lf 9802355205) (lf 9802355205)) (node (lf 8199096845) (lf 201079) (lf 8199096845) (lf 8199096845)) (lf 15696548432516) (lf 17070599711)) (node (node (lf 6312697351) (lf 17346912865) (lf 6312697351) (lf 6312697351)) (lf 41085856820) (lf 12502469133) (lf 31247943)) (node (node (lf 29207) (lf 199973) (lf 29207) (lf 29207)) (lf 33470902965) (lf 46677) (lf 122479)) (node (node (lf 13566757381) (lf 203083) (lf 13566757381) (lf 13566757381)) (lf 17062194735) (lf 30255983305) (lf 34022484693)))) (node (node (node (node (lf 36244612) (lf 33485082327) (lf 36244612) (lf 36244612)) (node (lf 10351222039006726) (lf 210263) (lf 10351222039006726) (lf 10351222039006726)) (lf 34275679903) (lf 58570443)) (node (node (lf 3938827) (lf 67500733) (lf 3938827) (lf 3938827)) (node (lf 14910508559) (lf 215421) (lf 14910508559) (lf 14910508559)) (lf 102985) (lf 8952253661162702)) (node (node (lf 27824824975) (lf 34559353569) (lf 27824824975) (lf 27824824975)) (lf 64322229) (lf 11759152057324614) (lf 16267921993)) (node (node (lf 49624725) (lf 215341) (lf 49624725) (lf 49624725)) (lf 50165403) (lf 58043029) (lf 32409243343))) (node (node (node (lf 6907426824589445) (lf 33485089497) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 10421728490833928) (lf 200035) (lf 10421728490833928) (lf 10421728490833928)) (lf 34544646833) (lf 34016180955)) (node (node (lf 6044260875) (lf 6886012574028577854) (lf 6044260875) (lf 6044260875)) (node (lf 8385998717799566) (lf 98368) (lf 8385998717799566) (lf 8385998717799566)) (lf 14870436743304) (lf 34553051857)) (node (node (lf 23794622089) (lf 209815) (lf 23794622089) (lf 23794622089)) (lf 64844471) (lf 32136601231) (lf 65920747)) (node (node (lf 25677346455) (lf 212283) (lf 25677346455) (lf 25677346455)) (lf 11126790997698604) (lf 56995527) (lf 123505))) (node (node (node (lf 52244103) (lf 16809514555) (lf 52244103) (lf 52244103)) (node (lf 14373639691) (lf 213361) (lf 14373639691) (lf 14373639691)) (lf 11406619797654020) (lf 114271)) (node (node (lf 45425293) (lf 17347443313) (lf 45425293) (lf 45425293)) (lf 25950509713) (lf 31595535051) (lf 30722629)) (node (node (lf 55913093) (lf 220433) (lf 55913093) (lf 55913093)) (lf 16257413685) (lf 30253882057) (lf 66445997)) (node (node (lf 17055249) (lf 209221) (lf 17055249) (lf 17055249)) (lf 8879681321920684) (lf 16265818709) (lf 125557))) (node (node (node (lf 19145225) (lf 16809519709) (lf 19145225) (lf 19145225)) (node (lf 10559440846080012) (lf 209271) (lf 10559440846080012) (lf 10559440846080012)) (lf 10622373383) (lf 30257559247)) (node (node (lf 6316367371) (lf 17343758913) (lf 6316367371) (lf 6316367371)) (lf 48852148) (lf 22827234527244) (lf 64872167)) (node (node (lf 23341577) (lf 208165) (lf 23341577) (lf 23341577)) (lf 17068248624308) (lf 112341) (lf 15195754063)) (node (node (lf 10280715588487684) (lf 212301) (lf 10280715588487684) (lf 10280715588487684)) (lf 5733016294024305694) (lf 15422344243400) (lf 34021419701)))) (node (node (node (node (lf 18094597) (lf 34290388663) (lf 18094597) (lf 18094597)) (node (lf 31050257063) (lf 201055) (lf 31050257063) (lf 31050257063)) (lf 98881) (lf 57513627)) (node (node (lf 19668491) (lf 9024618900863164) (lf 19668491) (lf 19668491)) (node (lf 10633247847107598) (lf 210303) (lf 10633247847107598) (lf 10633247847107598)) (lf 11546531175368712) (lf 25476697)) (node (node (lf 23529856647) (lf 9059872261923040) (lf 23529856647) (lf 23529856647)) (lf 8597930794895508) (lf 11759152057322510) (lf 16270021161)) (node (node (lf 58030733) (lf 210223) (lf 58030733) (lf 58030733)) (lf 65894043) (lf 8600134121523348) (lf 32409231023))) (node (node (node (lf 18619911) (lf 33484550841) (lf 18619911) (lf 18619911)) (node (lf 12117354301576) (lf 209251) (lf 12117354301576) (lf 12117354301576)) (lf 17618139969720) (lf 66435803)) (node (node (lf 10339228165) (lf 34560925407) (lf 10339228165) (lf 10339228165)) (node (lf 23802501801) (lf 114784) (lf 23802501801) (lf 23802501801)) (lf 12234562123) (lf 17622443339984)) (node (node (lf 28089588361) (lf 222127) (lf 28089588361) (lf 28089588361)) (lf 48058007) (lf 8389164252632206) (lf 65918635)) (node (node (lf 29980704411) (lf 201023) (lf 29980704411) (lf 29980704411)) (lf 49641133) (lf 64863959) (lf 49425736302))) (node (node (node (lf 4461063) (lf 13308367840261178) (lf 4461063) (lf 4461063)) (node (lf 23533541003) (lf 219505) (lf 23533541003) (lf 23533541003)) (lf 27567426181) (lf 17071128151)) (node (node (lf 53811845) (lf 17347441249) (lf 53811845) (lf 53811845)) (lf 32397157033) (lf 31595533963) (lf 125669)) (node (node (lf 14429703) (lf 208149) (lf 14429703) (lf 14429703)) (lf 17068585) (lf 32401365649) (lf 60136109)) (node (node (lf 49729) (lf 204103) (lf 49729) (lf 49729)) (lf 8740695599) (lf 31765077) (lf 16271067733))) (node (node (node (lf 27015844487) (lf 17346902589) (lf 27015844487) (lf 27015844487)) (node (lf 45438629) (lf 215971) (lf 45438629) (lf 45438629)) (lf 11477126250794502) (lf 34284617431)) (node (node (lf 10615528967) (lf 34560932545) (lf 10615528967) (lf 10615528967)) (lf 30700085) (lf 58038987) (lf 64868007)) (node (node (lf 9857679020795912) (lf 207143) (lf 9857679020795912) (lf 9857679020795912)) (lf 16546363) (lf 23374405) (lf 15195741743)) (node (node (lf 30783394469) (lf 221517) (lf 30783394469) (lf 30783394469)) (lf 25954184879) (lf 24951387) (lf 126583)))) (node (node (node (node (lf 39129733) (lf 127609) (lf 39129733) (lf 39129733)) (node (lf 15829951401606) (lf 211297) (lf 15829951401606) (lf 15829951401606)) (lf 11267803901884472) (lf 13043545677)) (node (node (lf 44898955) (lf 17347427903) (lf 44898955) (lf 44898955)) (node (lf 25682075279) (lf 219519) (lf 25682075279) (lf 25682075279)) (lf 29178040005) (lf 30257560281)) (node (node (lf 7259957204161670) (lf 199939) (lf 7259957204161670) (lf 7259957204161670)) (lf 16543271) (lf 32132404935) (lf 32298571)) (node (node (lf 29577262220) (lf 197939) (lf 29577262220) (lf 29577262220)) (lf 16794286651) (lf 31240791) (lf 34288291535))) (node (node (node (lf 37556871) (lf 17144231342264) (lf 37556871) (lf 37556871)) (node (lf 87595) (lf 210279) (lf 87595) (lf 87595)) (lf 100933) (lf 34016180941)) (node (node (lf 38083211) (lf 9024756340350174) (lf 38083211) (lf 38083211)) (node (lf 25950510761) (lf 130174) (lf 25950510761) (lf 25950510761)) (lf 12234036747) (lf 47540915300)) (node (node (lf 14313150027912) (lf 200975) (lf 14313150027912) (lf 14313150027912)) (lf 94777) (lf 30253883085) (lf 63297197)) (node (node (lf 15277104901262) (lf 213313) (lf 15277104901262) (lf 15277104901262)) (lf 34007775925) (lf 8670640305179798) (lf 63299249))) (node (node (node (lf 19141127) (lf 34023003835) (lf 19141127) (lf 19141127)) (node (lf 88621) (lf 205173) (lf 88621) (lf 88621)) (lf 30789700229) (lf 17070601807)) (node (node (lf 4165213707) (lf 17347428929) (lf 4165213707) (lf 4165213707)) (lf 8456436047761552) (lf 105037) (lf 118375)) (node (node (lf 28904865431) (lf 206103) (lf 28904865431) (lf 28904865431)) (lf 25952612009) (lf 32405562001) (lf 16524141238444)) (node (node (lf 6050564613) (lf 213321) (lf 6050564613) (lf 6050564613)) (lf 17062723103) (lf 31765065) (lf 16807938613))) (node (node (node (lf 27022135941) (lf 13378874296023100) (lf 27022135941) (lf 27022135941)) (node (lf 46488205) (lf 200059) (lf 46488205) (lf 46488205)) (lf 31060759239) (lf 34284617375)) (node (node (lf 4866635143709463558) (lf 34560926401) (lf 4866635143709463558) (lf 4866635143709463558)) (lf 30698021) (lf 54893197) (lf 15194181193)) (node (node (lf 49102491) (lf 214313) (lf 49102491) (lf 49102491)) (lf 32276027) (lf 30714437) (lf 17074802255)) (node (node (lf 7394316839) (lf 218447) (lf 7394316839) (lf 7394316839)) (lf 34276212399) (lf 32292443) (lf 16271593047))))) (node (node (node (node (node (lf 69253) (lf 34290921191) (lf 69253) (lf 69253)) (node (lf 13838868007) (lf 205139) (lf 13838868007) (lf 13838868007)) (lf 25683648159) (lf 58046155)) (node (node (lf 13766481744518) (lf 66451165) (lf 13766481744518) (lf 13766481744518)) (node (lf 6319525391) (lf 211325) (lf 6319525391) (lf 6319525391)) (lf 31058660999) (lf 29987020447)) (node (node (lf 23526186631) (lf 34560402145) (lf 23526186631) (lf 23526186631)) (lf 64320181) (lf 12771431951) (lf 16270021221)) (node (node (lf 29435442827) (lf 208171) (lf 29435442827) (lf 29435442827)) (lf 49641115) (lf 56994453) (lf 32409245391))) (node (node (node (lf 43330181) (lf 6777679273082794040) (lf 43330181) (lf 43330181)) (node (lf 10421728490834980) (lf 220075) (lf 10421728490834980) (lf 10421728490834980)) (lf 34544647865) (lf 16802691661)) (node (node (lf 53294731) (lf 17074798143) (lf 53294731) (lf 53294731)) (node (lf 32128196267) (lf 86056) (lf 32128196267) (lf 32128196267)) (lf 14871377054916) (lf 34553052881)) (node (node (lf 18693983049736) (lf 206083) (lf 18693983049736) (lf 18693983049736)) (lf 50164407) (lf 32136601287) (lf 128747)) (node (node (lf 12758824463) (lf 208179) (lf 12758824463) (lf 12758824463)) (lf 16793233965) (lf 22842903) (lf 8953355324476590))) (node (node (node (lf 43851399) (lf 17078482523) (lf 43851399) (lf 43851399)) (node (lf 14373115403) (lf 203119) (lf 14373115403) (lf 14373115403)) (lf 11428727301) (lf 66435797)) (node (node (lf 38083205) (lf 8989227831901374) (lf 38083205) (lf 38083205)) (lf 25950509737) (lf 11618139153405450) (lf 117349)) (node (node (lf 11422411269) (lf 215313) (lf 11422411269) (lf 11422411269)) (lf 16255315497) (lf 32405562063) (lf 63294157)) (node (node (lf 15889) (lf 198981) (lf 15889) (lf 15889)) (lf 34006723245) (lf 23375433) (lf 67494577))) (node (node (node (lf 10752517) (lf 17351058240698) (lf 10752517) (lf 10752517)) (node (lf 20623907902500) (lf 203659) (lf 20623907902500) (lf 20623907902500)) (lf 101959) (lf 17070595615)) (node (node (lf 10607664647) (lf 17346912833) (lf 10607664647) (lf 10607664647)) (lf 93877) (lf 22827234530372) (lf 31247911)) (node (node (lf 14953993) (lf 202021) (lf 14953993) (lf 14953993)) (lf 33468803753) (lf 46679) (lf 17075330667)) (node (node (lf 13569907237) (lf 204107) (lf 13569907237) (lf 13569907237)) (lf 17062194719) (lf 33479307989) (lf 34022484661)))) (node (node (node (node (lf 68101) (lf 33485082295) (lf 68101) (lf 68101)) (node (lf 10351222040579590) (lf 214359) (lf 10351222040579590) (lf 10351222040579590)) (lf 6768549873409182) (lf 65912539)) (node (node (lf 11278859) (lf 66448093) (lf 11278859) (lf 11278859)) (node (lf 10633247847109670) (lf 217469) (lf 10633247847109670) (lf 10633247847109670)) (lf 11964550725) (lf 8952184269544606)) (node (node (lf 27829019279) (lf 34559353537) (lf 27829019279) (lf 27829019279)) (lf 47532693) (lf 11758050531118094) (lf 16267921961)) (node (node (lf 49624717) (lf 216365) (lf 49624717) (lf 49624717)) (lf 65896123) (lf 64334533) (lf 32409243311))) (node (node (node (lf 69127) (lf 33485089465) (lf 69127) (lf 69127)) (node (lf 24874666633) (lf 202083) (lf 24874666633) (lf 24874666633)) (lf 34544644785) (lf 59095771)) (node (node (lf 10339228171) (lf 6886012574026480702) (lf 10339228171) (lf 10339228171)) (node (lf 8386960926004366) (lf 102472) (lf 8386960926004366) (lf 8386960926004366)) (lf 14871377054856) (lf 15491736383696)) (node (node (lf 28089589385) (lf 213919) (lf 28089589385) (lf 28089589385)) (lf 50163367) (lf 8389164252632262) (lf 62772939)) (node (node (lf 29972313751) (lf 198973) (lf 29972313751) (lf 29972313751)) (lf 25953662637) (lf 64860887) (lf 25305976986728))) (node (node (node (lf 52252295) (lf 17077950043) (lf 52252295) (lf 52252295)) (node (lf 10492234943190538) (lf 215409) (lf 10492234943190538) (lf 10492234943190538)) (lf 11406619798702596) (lf 13044069967)) (node (node (lf 53813901) (lf 17347443297) (lf 53813901) (lf 53813901)) (lf 32397157037) (lf 27836913291) (lf 30722597)) (node (node (lf 55929493) (lf 198933) (lf 55929493) (lf 55929493)) (lf 14969385) (lf 28105347729) (lf 63281837)) (node (node (lf 25461279) (lf 197959) (lf 25461279) (lf 25461279)) (lf 97855) (lf 25473621) (lf 16808995429))) (node (node (node (lf 9808650761) (lf 16809519677) (lf 9808650761) (lf 9808650761)) (node (lf 20623907899404) (lf 211321) (lf 20623907899404) (lf 20623907899404)) (lf 13847269959) (lf 34284617435)) (node (node (lf 10611334667) (lf 6922076486967017536) (lf 10611334667) (lf 10611334667)) (lf 92725) (lf 54893259) (lf 62770887)) (node (node (lf 29193) (lf 197927) (lf 29193) (lf 29193)) (lf 17067308312744) (lf 112343) (lf 15195754031)) (node (node (lf 24338846373) (lf 215373) (lf 24338846373) (lf 24338846373)) (lf 25954186927) (lf 17072551996628) (lf 17350658476212)))) (node (node (node (node (lf 18098693) (lf 34290380471) (lf 18098693) (lf 18098693)) (node (lf 31052354215) (lf 203103) (lf 31052354215) (lf 31052354215)) (lf 17071677) (lf 65910427)) (node (node (lf 19682827) (lf 130687) (lf 19682827) (lf 19682827)) (node (lf 23802500775) (lf 211867) (lf 23802500775) (lf 23802500775)) (lf 11547630686996488) (lf 25475673)) (node (node (lf 27824823943) (lf 9059872261923008) (lf 27824823943) (lf 27824823943)) (lf 93751) (lf 6020685853350202382) (lf 15194165801)) (node (node (lf 25273378956) (lf 213295) (lf 25273378956) (lf 25273378956)) (lf 8809175004828826) (lf 110167) (lf 34288293583))) (node (node (node (lf 10235399) (lf 17625670871256) (lf 10235399) (lf 10235399)) (node (lf 12667110115464) (lf 212325) (lf 12667110115464) (lf 12667110115464)) (lf 17618139969712) (lf 30257031885)) (node (node (lf 10346570253) (lf 34560925375) (lf 10346570253) (lf 10346570253)) (node (lf 25950510765) (lf 122992) (lf 25950510765) (lf 25950510765)) (lf 14382045771) (lf 17622442815696)) (node (node (lf 28097979021) (lf 210183) (lf 28097979021) (lf 28097979021)) (lf 64843431) (lf 8389164252630158) (lf 61707947)) (node (node (lf 29972311695) (lf 203071) (lf 29972311695) (lf 29972311695)) (lf 66419387) (lf 58568343) (lf 25305976986728))) (node (node (node (lf 5507387911) (lf 34291971819) (lf 5507387911) (lf 5507387911)) (node (lf 31587130027) (lf 221553) (lf 31587130027) (lf 31587130027)) (lf 30791799493) (lf 17071128143)) (node (node (lf 53828237) (lf 17347441217) (lf 53828237) (lf 53828237)) (lf 32392958609) (lf 16108059989642) (lf 117445)) (node (node (lf 9787172571328006) (lf 197911) (lf 9787172571328006) (lf 9787172571328006)) (lf 16257413673) (lf 32405562057) (lf 66427565)) (node (node (lf 25461265) (lf 206151) (lf 25461265) (lf 25461265)) (lf 17062723127) (lf 16265818697) (lf 16271067701))) (node (node (node (lf 27022135943) (lf 16807934525) (lf 27022135943) (lf 27022135943)) (node (lf 49633963) (lf 217465) (lf 49633963) (lf 49633963)) (lf 28911178439) (lf 30257557151)) (node (node (lf 10615537167) (lf 34560930529) (lf 10615537167) (lf 10615537167)) (lf 16017957) (lf 29715961485) (lf 60657319)) (node (node (lf 79387) (lf 208167) (lf 79387) (lf 79387)) (lf 16021035) (lf 30716501) (lf 17074804303)) (node (node (lf 15692244011652) (lf 210255) (lf 15692244011652) (lf 15692244011652)) (lf 25954184863) (lf 24426059) (lf 17077431911)))) (node (node (node (node (lf 43324037) (lf 16271600185) (lf 43324037) (lf 43324037)) (node (lf 15829952974470) (lf 213345) (lf 15829952974470) (lf 15829952974470)) (lf 25954187961) (lf 16802691675)) (node (node (lf 40705675) (lf 17077956207) (lf 40705675) (lf 40705675)) (node (lf 32128197295) (lf 221567) (lf 32128197295) (lf 32128197295)) (lf 27030030985) (lf 30257560273)) (node (node (lf 7259959083474570) (lf 201607) (lf 7259959083474570) (lf 7259959083474570)) (lf 31227447) (lf 27836386959) (lf 32298539)) (node (node (lf 15143558260876) (lf 199987) (lf 15143558260876) (lf 15143558260876)) (lf 16793237037) (lf 24948295) (lf 34288291503))) (node (node (node (lf 39654023) (lf 17625670856888) (lf 39654023) (lf 39654023)) (node (lf 7931189803) (lf 214375) (lf 7931189803) (lf 7931189803)) (lf 11428729413) (lf 59095757)) (node (node (lf 23257750155) (lf 9024756340350142) (lf 23257750155) (lf 23257750155)) (lf 23802499729) (lf 14381520395) (lf 118501)) (node (node (lf 14317311564940) (lf 203023) (lf 14317311564940) (lf 14317311564940)) (lf 8739122729) (lf 28105874065) (lf 66442957)) (node (node (lf 15281266963606) (lf 215361) (lf 15281266963606) (lf 15281266963606)) (lf 50690733) (lf 111193) (lf 34557255377))) (node (node (node (lf 9808646663) (lf 34022995643) (lf 9808646663) (lf 9808646663)) (node (lf 8199099941) (lf 207221) (lf 8199099941) (lf 8199099941)) (lf 14595962014340) (lf 12774579743)) (node (node (lf 6312697355) (lf 17346916977) (lf 6312697355) (lf 6312697355)) (lf 28213) (lf 12502472261) (lf 27577927)) (node (node (lf 24469122694) (lf 220441) (lf 24469122694) (lf 24469122694)) (lf 33470902967) (lf 8459670569720008) (lf 17349581838508)) (node (node (lf 13567808037) (lf 214345) (lf 13567808037) (lf 13567808037)) (lf 8471207455) (lf 30255984329) (lf 13096848483985460))) (node (node (node (lf 27022140041) (lf 13378667733366844) (lf 27022140041) (lf 27022140041)) (node (lf 49633957) (lf 201607) (lf 49633957) (lf 49633957)) (lf 28909604487) (lf 34284091087)) (node (node (lf 21378702987) (lf 34560918209) (lf 21378702987) (lf 21378702987)) (lf 5552520258781464596) (lf 58038925) (lf 15194181161)) (node (node (lf 57491099) (lf 216361) (lf 57491099) (lf 57491099)) (lf 32273963) (lf 22317589) (lf 17074802223)) (node (node (lf 6319001095) (lf 221519) (lf 6319001095) (lf 6319001095)) (lf 34276212383) (lf 32290379) (lf 16271593015))))) (node (node (node (node (node (lf 71301) (lf 34290921175) (lf 71301) (lf 71301)) (node (lf 13836766727) (lf 206163) (lf 13836766727) (lf 13836766727)) (lf 34275684015) (lf 65911515)) (node (node (lf 13766481744516) (lf 66451133) (lf 13766481744516) (lf 13766481744516)) (node (lf 8468059663) (lf 212349) (lf 8468059663) (lf 8468059663)) (lf 15834254773894) (lf 34284088991)) (node (node (lf 27821153927) (lf 34560402113) (lf 27821153927) (lf 27821153927)) (lf 49638053) (lf 12771429903) (lf 15194180169)) (node (node (lf 15005851924106) (lf 211245) (lf 15005851924106) (lf 15005851924106)) (lf 65895099) (lf 58043077) (lf 32409245359))) (node (node (node (lf 51718789) (lf 6777925770114281528) (lf 51718789) (lf 51718789)) (node (lf 10421726476781576) (lf 221537) (lf 10421726476781576) (lf 10421726476781576)) (lf 34544647857) (lf 16801638989)) (node (node (lf 7118946179815563) (lf 6886012574028586078) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 6697148857535630) (lf 88108) (lf 6697148857535630) (lf 6697148857535630)) (lf 7614145052117128) (lf 30257033937)) (node (node (lf 19499129481) (lf 207763) (lf 19499129481) (lf 19499129481)) (lf 48590503) (lf 29984919183) (lf 120523)) (node (node (lf 5155429569463331854) (lf 220469) (lf 5155429569463331854) (lf 5155429569463331854)) (lf 11122667829094444) (lf 6165082517614136342) (lf 8460704723606702))) (node (node (node (lf 52240007) (lf 17078482491) (lf 52240007) (lf 52240007)) (node (lf 7931188747) (lf 205711) (lf 7931188747) (lf 7931188747)) (lf 13576210949) (lf 66435789)) (node (node (lf 23257750149) (lf 131713) (lf 23257750149) (lf 23257750149)) (lf 23801975441) (lf 11618139153929738) (lf 30724709)) (node (node (lf 18977863510532) (lf 216337) (lf 18977863510532) (lf 18977863510532)) (lf 31748663) (lf 30253883025) (lf 63294125)) (node (node (lf 33311) (lf 204101) (lf 33311) (lf 33311)) (lf 66419381) (lf 31765079) (lf 63283889))) (node (node (node (lf 19141125) (lf 17488497194170) (lf 19141125) (lf 19141125)) (node (lf 20621893847052) (lf 205175) (lf 20621893847052) (lf 20621893847052)) (lf 11697689159) (lf 6308423718491692062)) (node (node (lf 10611335695) (lf 17345864289) (lf 10611335695) (lf 10611335695)) (lf 95925) (lf 22825220474892) (lf 27037223)) (node (node (lf 23342601) (lf 204069) (lf 23342601) (lf 23342601)) (lf 33470902953) (lf 45389229140) (lf 15195756111)) (node (node (lf 13567805957) (lf 206155) (lf 13567805957) (lf 13567805957)) (lf 17062190623) (lf 33477208777) (lf 33484548789)))) (node (node (node (node (lf 9703941) (lf 33485074103) (lf 9703941) (lf 9703941)) (node (lf 24607806119) (lf 212315) (lf 24607806119) (lf 24607806119)) (lf 8950050334534830) (lf 58570395)) (node (node (lf 19667467) (lf 66448061) (lf 19667467) (lf 19667467)) (node (lf 10633245832530958) (lf 219517) (lf 10633245832530958) (lf 10633245832530958)) (lf 11964550665) (lf 115297)) (node (node (lf 23529856651) (lf 34559345345) (lf 23529856651) (lf 23529856651)) (lf 64318117) (lf 11759150042745870) (lf 14119375401)) (node (node (lf 58013325) (lf 219437) (lf 58013325) (lf 58013325)) (lf 49108635) (lf 55937685) (lf 34288819919))) (node (node (node (lf 18616839) (lf 33485075129) (lf 18616839) (lf 18616839)) (node (lf 6486041818646664) (lf 204131) (lf 6486041818646664) (lf 6486041818646664)) (lf 13288409755824) (lf 34015131341)) (node (node (lf 10346568203) (lf 6886012573489609790) (lf 10346568203) (lf 10346568203)) (node (lf 8386960926002318) (lf 104524) (lf 8386960926002318) (lf 8386960926002318)) (lf 14871377053832) (lf 17622443342040)) (node (node (lf 28097979023) (lf 215971) (lf 28097979023) (lf 28097979023)) (lf 50163351) (lf 7825252091006094) (lf 62772907)) (node (node (lf 25677346447) (lf 203069) (lf 25677346447) (lf 25677346447)) (lf 50690747) (lf 56995479) (lf 25305976986728))) (node (node (node (lf 6977933276680327) (lf 16536876603) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 10492234943714826) (lf 216433) (lf 10492234943714826) (lf 10492234943714826)) (lf 28642218693) (lf 17071128155)) (node (node (lf 27560059533) (lf 17347443265) (lf 27560059533) (lf 27560059533)) (lf 32392960657) (lf 29447526027) (lf 26511909)) (node (node (lf 28501420676) (lf 205077) (lf 28501420676) (lf 28501420676)) (lf 16255314473) (lf 32405562061) (lf 66439885)) (node (node (lf 33297) (lf 201031) (lf 33297) (lf 33297)) (lf 8740697647) (lf 16263719497) (lf 16808995413))) (node (node (node (lf 19157513) (lf 16809507389) (lf 19157513) (lf 19157513)) (node (lf 46488235) (lf 213369) (lf 46488235) (lf 46488235)) (lf 13843598855) (lf 30257559199)) (node (node (lf 10615528971) (lf 34560932601) (lf 10615528971) (lf 10615528971)) (lf 16020021) (lf 29715961541) (lf 62770855)) (node (node (lf 45577) (lf 200999) (lf 45577) (lf 45577)) (lf 17068248623272) (lf 57257172) (lf 17075330639)) (node (node (lf 23264053893) (lf 216397) (lf 23264053893) (lf 23264053893)) (lf 25954186911) (lf 17071611685064) (lf 17075373451444)))) (node (node (node (node (lf 18106885) (lf 17075642412214) (lf 18106885) (lf 18106885)) (node (lf 31052357287) (lf 206175) (lf 31052357287) (lf 31052357287)) (lf 17071673) (lf 8811378331456666)) (node (node (lf 37558923) (lf 17347440239) (lf 37558923) (lf 37558923)) (node (lf 23802500751) (lf 215423) (lf 23802500751) (lf 23802500751)) (lf 11547632701049864) (lf 33866329)) (node (node (lf 27829018247) (lf 197891) (lf 27829018247) (lf 27829018247)) (lf 14970407) (lf 32136602319) (lf 16267907625)) (node (node (lf 29568346252) (lf 215343) (lf 29568346252) (lf 29568346252)) (lf 96829) (lf 24949335) (lf 34288293551))) (node (node (node (lf 18632199) (lf 17625670871224) (lf 18632199) (lf 18632199)) (node (lf 12668050427016) (lf 214373) (lf 12668050427016) (lf 12668050427016)) (lf 17618139967664) (lf 34016180949)) (node (node (lf 10346568197) (lf 34291445439) (lf 10346568197) (lf 10346568197)) (node (lf 23802501777) (lf 127096) (lf 23802501777) (lf 23802501777)) (lf 10623424011) (lf 52837)) (node (node (lf 28097979017) (lf 211867) (lf 28097979017) (lf 28097979017)) (lf 64843415) (lf 8389164117101710) (lf 66446059)) (node (node (lf 29980704407) (lf 209815) (lf 29980704407) (lf 29980704407)) (lf 25953659565) (lf 56462999) (lf 49425736296))) (node (node (node (lf 9802355207) (lf 34291971803) (lf 9802355207) (lf 9802355207)) (node (lf 16105367230090) (lf 199029) (lf 16105367230090) (lf 16105367230090)) (lf 30791801541) (lf 13044063775)) (node (node (lf 7189451020506244) (lf 17347437153) (lf 7189451020506244) (lf 7189451020506244)) (lf 32397157009) (lf 16109670602378) (lf 117413)) (node (node (lf 24603602567) (lf 200983) (lf 24603602567) (lf 24603602567)) (lf 31752761) (lf 30253879953) (lf 17349581850828)) (node (node (lf 84517) (lf 209223) (lf 84517) (lf 84517)) (lf 8740691487) (lf 25473609) (lf 16271059509))) (node (node (node (lf 22720877189) (lf 13378874296035420) (lf 22720877189) (lf 22720877189)) (node (lf 45438605) (lf 219513) (lf 45438605) (lf 45438605)) (lf 31058662087) (lf 34284617423)) (node (node (lf 4865508142411944966) (lf 34560930497) (lf 4865508142411944966) (lf 4865508142411944966)) (lf 30702133) (lf 53843597) (lf 16936995753126)) (node (node (lf 12229293579) (lf 211241) (lf 12229293579) (lf 12229293579)) (lf 32275003) (lf 24422981) (lf 17074804271)) (node (node (lf 15692245060228) (lf 213327) (lf 15692245060228) (lf 15692245060228)) (lf 34276212407) (lf 32291419) (lf 17077431895)))) (node (node (node (node (lf 51712645) (lf 6777925770117435480) (lf 51712645) (lf 51712645)) (node (lf 86569) (lf 215393) (lf 86569) (lf 86569)) (lf 25954187953) (lf 16801642061)) (node (node (lf 44899979) (lf 17077956191) (lf 44899979) (lf 44899979)) (node (lf 32124526223) (lf 201089) (lf 32124526223) (lf 32124526223)) (lf 29178039945) (lf 34553052893)) (node (node (lf 7259959083209862) (lf 201987) (lf 7259959083209862) (lf 7259959083209862)) (lf 14437911) (lf 32136601291) (lf 28087851)) (node (node (lf 29577259148) (lf 202035) (lf 29577259148) (lf 29577259148)) (lf 8740170285) (lf 31243863) (lf 32138698415))) (node (node (node (lf 43848327) (lf 17625670332600) (lf 43848327) (lf 43848327)) (node (lf 6320051723) (lf 210283) (lf 6320051723) (lf 6320051723)) (lf 13576213061) (lf 66437853)) (node (node (lf 27552717451) (lf 9024756340341950) (lf 27552717451) (lf 27552717451)) (lf 25950510737) (lf 14385192523) (lf 120549)) (node (node (lf 14317311564936) (lf 204047) (lf 14317311564936) (lf 14317311564936)) (lf 17068599) (lf 30253883081) (lf 66442925)) (node (node (lf 15281266963598) (lf 217409) (lf 15281266963598) (lf 15281266963598)) (lf 34007775917) (lf 13042495049) (lf 34557255345))) (node (node (node (lf 4461061) (lf 34291439291) (lf 4461061) (lf 4461061)) (node (lf 6051088909) (lf 209269) (lf 6051088909) (lf 6051088909)) (lf 15695473642116) (lf 17070599759)) (node (node (lf 10607664651) (lf 17346916961) (lf 10607664651) (lf 10607664651)) (lf 30261) (lf 10354461197) (lf 27577895)) (node (node (lf 28770385047) (lf 220447) (lf 28770385047) (lf 28770385047)) (lf 33468804777) (lf 8458639374389392) (lf 17348774959276)) (node (node (lf 7124306437) (lf 216393) (lf 7124306437) (lf 7124306437)) (lf 17062196783) (lf 33479307991) (lf 13097123361892404))) (node (node (node (lf 11564235426948) (lf 13378874294450236) (lf 11564235426948) (lf 11564235426948)) (node (lf 45435533) (lf 203131) (lf 45435533) (lf 45435533)) (lf 31057088135) (lf 29988069023)) (node (node (lf 23526186635) (lf 34560406257) (lf 23526186635) (lf 23526186635)) (lf 49640117) (lf 7754883078391948) (lf 16267923017)) (node (node (lf 57489035) (lf 220457) (lf 57489035) (lf 57489035)) (lf 5660817894048289818) (lf 58045141) (lf 17074789935)) (node (node (lf 13836767783) (lf 197971) (lf 13836767783) (lf 13836767783)) (lf 25684696735) (lf 32290331) (lf 17076899415))))) (node (node (node (node (node (lf 71303) (lf 34290921143) (lf 71303) (lf 71303)) (node (lf 10347922430381574) (lf 209235) (lf 10347922430381574) (lf 10347922430381574)) (lf 34275683999) (lf 58046107)) (node (node (lf 71179) (lf 67500765) (lf 71179) (lf 71179)) (node (lf 8468057615) (lf 213919) (lf 8468057615) (lf 8468057615)) (lf 15834256346758) (lf 34284084895)) (node (node (lf 23529857679) (lf 34560393921) (lf 23529857679) (lf 23529857679)) (lf 49638037) (lf 14923111951) (lf 15194180137)) (node (node (lf 40708749) (lf 212269) (lf 40708749) (lf 40708749)) (lf 50165419) (lf 64338645) (lf 34288819943))) (node (node (node (lf 51726981) (lf 6777925769845846072) (lf 51726981) (lf 51726981)) (node (lf 10421728490834952) (lf 197987) (lf 10421728490834952) (lf 10421728490834952)) (lf 25953661617) (lf 30257034957)) (node (node (lf 72205) (lf 6886012574028586046) (lf 72205) (lf 72205)) (node (lf 8386960926004390) (lf 89134) (lf 8386960926004390) (lf 8386960926004390)) (lf 14320680929416) (lf 34553051865)) (node (node (lf 23794622093) (lf 208131) (lf 23794622093) (lf 23794622093)) (lf 48590487) (lf 32132402831) (lf 120491)) (node (node (lf 21381328527) (lf 214327) (lf 21381328527) (lf 21381328527)) (lf 11126791401141300) (lf 58569431) (lf 8953285932850350))) (node (node (node (lf 43855495) (lf 16809514587) (lf 43855495) (lf 43855495)) (node (lf 14376787499) (lf 211313) (lf 14376787499) (lf 14376787499)) (lf 13578308101) (lf 8881884648548556)) (node (node (lf 27552717445) (lf 17347443321) (lf 27552717445) (lf 27552717445)) (lf 32392960681) (lf 29448051403) (lf 27576901)) (node (node (lf 47524485) (lf 218385) (lf 47524485) (lf 47524485)) (lf 17068597) (lf 32401366673) (lf 66446029)) (node (node (lf 49695) (lf 206149) (lf 49695) (lf 49695)) (lf 66419373) (lf 13042494025) (lf 17624595013808))) (node (node (node (lf 10756617) (lf 129661) (lf 10756617) (lf 10756617)) (node (lf 20623907902476) (lf 207223) (lf 20623907902476) (lf 20623907902476)) (lf 13845172807) (lf 6309479319045975070)) (node (node (lf 10615529999) (lf 17345864257) (lf 10615529999) (lf 10615529999)) (lf 95927) (lf 22827234530316) (lf 6453313995429153830)) (node (node (lf 23360023) (lf 207141) (lf 23360023) (lf 23360023)) (lf 13219017615528) (lf 110293) (lf 15195756079)) (node (node (lf 10280715587439108) (lf 209227) (lf 10280715587439108) (lf 10280715587439108)) (lf 5733016363415923742) (lf 33479307977) (lf 34021427893)))) (node (node (node (node (lf 9705989) (lf 34290388695) (lf 9705989) (lf 9705989)) (node (lf 23532490375) (lf 217435) (lf 23532490375) (lf 23532490375)) (lf 8949980942916766) (lf 65910475)) (node (node (lf 11279883) (lf 66435773) (lf 11279883) (lf 11279883)) (node (lf 10633247847109646) (lf 221565) (lf 10633247847109646) (lf 10633247847109646)) (lf 11547632701049924) (lf 25476701)) (node (node (lf 27824823947) (lf 34557248193) (lf 27824823947) (lf 27824823947)) (lf 64318101) (lf 11759152057324558) (lf 16270021193)) (node (node (lf 58030747) (lf 220461) (lf 58030747) (lf 58030747)) (lf 65894059) (lf 64334485) (lf 34288819887))) (node (node (node (lf 10231303) (lf 34559355577) (lf 10231303) (lf 10231303)) (node (lf 12668050427044) (lf 207203) (lf 12668050427044) (lf 12668050427044)) (lf 9020487664496816) (lf 58046157)) (node (node (lf 6044260869) (lf 6885977045520137278) (lf 6044260869) (lf 6044260869)) (node (lf 8386960790473870) (lf 105550) (lf 8386960790473870) (lf 8386960790473870)) (lf 104011) (lf 17622443342032)) (node (node (lf 23794621065) (lf 218023) (lf 23794621065) (lf 23794621065)) (lf 64847543) (lf 8388202044427406) (lf 65918667)) (node (node (lf 29972313743) (lf 207165) (lf 29972313743) (lf 29972313743)) (lf 34007775931) (lf 58568391) (lf 49421802600))) (node (node (node (lf 70153) (lf 13308230401307706) (lf 70153) (lf 70153)) (node (lf 25144679083) (lf 218023) (lf 25144679083) (lf 25144679083)) (lf 30789702341) (lf 13044067919)) (node (node (lf 45423237) (lf 17347441265) (lf 45423237) (lf 45423237)) (lf 25950507665) (lf 29448050315) (lf 12533621908080676)) (node (node (lf 77335) (lf 206101) (lf 77335) (lf 77335)) (lf 31748661) (lf 30253882001) (lf 66439853)) (node (node (lf 49681) (lf 202055) (lf 49681) (lf 49681)) (lf 17062723131) (lf 23374409) (lf 16808995381))) (node (node (node (lf 22720877191) (lf 17346914909) (lf 22720877191) (lf 22720877191)) (node (lf 23264578189) (lf 214393) (lf 23264578189) (lf 23264578189)) (lf 11477126249221638) (lf 30257557199)) (node (node (lf 6316367367) (lf 34560932577) (lf 6316367367) (lf 6316367367)) (lf 14969381) (lf 53843653) (lf 64868039)) (node (node (lf 45625) (lf 204071) (lf 45625) (lf 45625)) (lf 95803) (lf 109141) (lf 17075330607)) (node (node (lf 30781297317) (lf 218445) (lf 30781297317) (lf 30781297317)) (lf 34276212411) (lf 112219) (lf 17350251358388)))) (node (node (node (node (lf 37032581) (lf 17487959272630) (lf 37032581) (lf 37032581)) (node (lf 31050256007) (lf 207763) (lf 31050256007) (lf 31050256007)) (lf 17070649) (lf 113245)) (node (node (lf 40704651) (lf 17347436127) (lf 40704651) (lf 40704651)) (node (lf 23802498703) (lf 217471) (lf 23802498703) (lf 23802498703)) (lf 11547632701048840) (lf 12393708112099416)) (node (node (lf 27829026447) (lf 199555) (lf 27829026447) (lf 27829026447)) (lf 31224375) (lf 32132931215) (lf 120427)) (node (node (lf 29577262228) (lf 220463) (lf 29577262228) (lf 29577262228)) (lf 8740173357) (lf 23375431) (lf 32139746991))) (node (node (node (lf 4722237929827078151) (lf 9024343486083256) (lf 4722237929827078151) (lf 4722237929827078151)) (node (lf 12668050425992) (lf 216421) (lf 12668050425992) (lf 12668050425992)) (lf 17618139443376) (lf 59095765)) (node (node (lf 9432437527680004) (lf 34288287423) (lf 9432437527680004) (lf 9432437527680004)) (node (lf 32392961709) (lf 129148) (lf 32392961709) (lf 32392961709)) (lf 14385191499) (lf 54885)) (node (node (lf 12114126772360) (lf 203021) (lf 12114126772360) (lf 12114126772360)) (lf 8668436978551958) (lf 28105874121) (lf 63297229)) (node (node (lf 13078081645710) (lf 211265) (lf 13078081645710) (lf 13078081645710)) (lf 50690741) (lf 64859799) (lf 63299281))) (node (node (node (lf 10752519) (lf 34291971771) (lf 10752519) (lf 10752519)) (node (lf 16105367754378) (lf 200053) (lf 16105367754378) (lf 16105367754378)) (lf 28642216581) (lf 17071128095)) (node (node (lf 73231) (lf 17347437121) (lf 73231) (lf 73231)) (lf 8457467243092136) (lf 16109671126666) (lf 64342693)) (node (node (lf 28898569863) (lf 205079) (lf 28898569863) (lf 28898569863)) (lf 31748649) (lf 32401363601) (lf 17349581850796)) (node (node (lf 7125357093) (lf 211273) (lf 7125357093) (lf 7125357093)) (lf 17062723119) (lf 31769177) (lf 16807938645))) (node (node (node (lf 27015844485) (lf 13378874296035388) (lf 27015844485) (lf 27015844485)) (node (lf 49636013) (lf 199555) (lf 49636013) (lf 49636013)) (lf 27835862663) (lf 30257553055)) (node (node (lf 4866634042318787590) (lf 34560926433) (lf 4866634042318787590) (lf 4866634042318787590)) (lf 13912597) (lf 58041037) (lf 16270021223)) (node (node (lf 41760395) (lf 213289) (lf 41760395) (lf 41760395)) (lf 16545323) (lf 30718549) (lf 14926257711)) (node (node (lf 85543) (lf 216399) (lf 85543) (lf 85543)) (lf 25954180767) (lf 24950347) (lf 17077431863)))) (node (node (node (node (lf 39131781) (lf 6777925770117435448) (lf 39131781) (lf 39131781)) (node (lf 7661178405) (lf 217441) (lf 7661178405) (lf 7661178405)) (lf 34544647869) (lf 13043542605)) (node (node (lf 53288587) (lf 17077943871) (lf 53288587) (lf 53288587)) (node (lf 32123999911) (lf 73744) (lf 32123999911) (lf 32123999911)) (lf 29178038921) (lf 30257558225)) (node (node (lf 74257) (lf 204035) (lf 74257) (lf 74257)) (lf 31223335) (lf 29984921231) (lf 12745141264356394)) (node (node (lf 81439) (lf 205107) (lf 81439) (lf 81439)) (lf 16794286645) (lf 24948247) (lf 34288279215))) (node (node (node (lf 52236935) (lf 128635) (lf 52236935) (lf 52236935)) (node (lf 14373640747) (lf 212331) (lf 14373640747) (lf 14373640747)) (lf 10353936901) (lf 34015128269)) (node (node (lf 45423243) (lf 9024756338244798) (lf 45423243) (lf 45423243)) (lf 32397157039) (lf 12234561035) (lf 120551)) (node (node (lf 14317311563912) (lf 211217) (lf 14317311563912) (lf 14317311563912)) (lf 16257413687) (lf 32401366729) (lf 61708973)) (node (node (lf 15281266961550) (lf 220481) (lf 15281266961550) (lf 15281266961550)) (lf 66421437) (lf 25473623) (lf 32409232049))) (node (node (node (lf 5507387909) (lf 34291431099) (lf 5507387909) (lf 5507387909)) (node (lf 8199099917) (lf 198007) (lf 8199099917) (lf 8199099917)) (lf 15696547383940) (lf 12773531167)) (node (node (lf 4165213703) (lf 17346916929) (lf 4165213703) (lf 4165213703)) (lf 30263) (lf 12502472205) (lf 31252071)) (node (node (lf 28770381446) (lf 198949) (lf 28770381446) (lf 28770381446)) (lf 25952610985) (lf 44629) (lf 17349580265644)) (node (node (lf 13569905189) (lf 221513) (lf 13569905189) (lf 13569905189)) (lf 17062196767) (lf 33477209801) (lf 34022484709))) (node (node (node (lf 13763258682500) (lf 66451189) (lf 13763258682500) (lf 13763258682500)) (node (lf 6626779844921484) (lf 207227) (lf 6626779844921484) (lf 6626779844921484)) (lf 31060762311) (lf 34284091039)) (node (node (lf 27821153931) (lf 34560406241) (lf 27821153931) (lf 27821153931)) (lf 48589477) (lf 106063) (lf 16267922985)) (node (node (lf 57505435) (lf 203051) (lf 57505435) (lf 57505435)) (lf 50166459) (lf 56994501) (lf 6597710727469374510)) (node (node (lf 13838864935) (lf 200019) (lf 13838864935) (lf 13838864935)) (lf 34275686063) (lf 6237280849678341146) (lf 13167217497123894))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23397ea2878ee644a8d72411945a3ee924252c57eb06b81ce55387ee3db85595f9c246073954e1df87ee21957e349f928649a925a4f992f24ed845224a892e0ed88ce23488ca5818aca25a81ba5018a1e4908ee65f7d45a35c57c315f85a2165954e551954a0738efa38a8166091927e4a1926a49693e64ed8a2228797c224b57db3f0907a1b086b6174875e3e296395f4c0d22b79572550918e55a97d255190e25f5d63a5bd923f1f986b621a50e315f8596553954a0738efa059824649f928249a92564f9930e4f48a2228788d2232896225a96062b289d250190e249084d648f83b200054575158d715f4c5a21b2886a41e87e61f68fca1744b0f5508cf255c8cda3398ada359962e2c3956e463956a41e90661ad902e35d8d7e3748f8e1658eb95f3ccee55757cb2328a215f1c7da0bc83755f0c8d223297bf258896a58157bb1f988695edc3ee37a529f1d787da2184c7f09d827e07d96a5316cc7e3168ad9492d24a4a757b323880024e694f648c53474d18aca494940d4cfd33e17057af389892d5ead18255c57a71ca90f956cd5b217057935e489962648bbe23e573b07d97394aed2624ae524f00092524934f333cc95715e8d2364e6579f20185d15e6c5c235c933e5e5d48a5165793265899226388fa2f28ad9497d25e4ee55b300095b24cf4557155954d5e3c66a0af578b0bb832959cd25e59c57873b88f655ddc5765dd517745d9571517ca765df5247491942e517578352793ed5dfc21209c577b4a7942e52d5777083826d5dcd4e24ed56272fc90f11eac7961ea87ae5899541106c5621568556106849e174575700097564e1576f3878f695dad00a55c576732991593a9cea6552576359e936d3a5d55a3a59549589d57234296255d7c5c249493455d6d5264f9575753b92293a5ce9655956635988f615d4ceda3d944a7129954d5d3ce4e360574b3e490f95d1ca5a55757430fb85215cfcede3d8573b08080115a9c0de5a94c8332095595cdc5223d897334c89526523572f2be8b0e41e572b15e85aa167954e55995465c9cede5c8ce223d6567f57e86b659f571f5be90265c15113444956d5c6d69a5524e8739b8e853c2d54e3c28f8d5c5ce72360571341f90f15c3caa6555570b2dd8bb23588aaa555565317e86fe5945707338917a1c296895c0d26a49f56ff551841a553523b48e80015bec7de1fa85d13c1cf063c48d815bdc75a1db85d11d4d3561d456f33c787fe15356ef4f995264eb4e873a18d815adcf0e5ad4f1b3c68f8d2abcaae55556eb3a4954948bd22e1b793334cc85c15b9d5b200056e33408f1a29553fb2b2929653b93f93c2cf163c28e8a36056df13d845d5b6cf163c28d815b5d4f650856d34498d115b3cb6e2d883755b2d06a2d590795b1d49e4a2537f498937d5b0d49e4bd56bf41d95695aed22e4fe8ac95adcf0236056b341995695abd07a55a56ab54993215a9c0ea00456a35319339323cace2b58c8d526d49e526569f5578f1a559569b1e0876217456970dd837a08082bd5a4d4465104c775588c76556568f3b09676553855a15381fa39384a95a2cce245e918239490c55a1d4a6113968349892f959fd01a41d567b549952159dcec23b795662ac8f8d59cd49a3d8566f524966b543950903bc0ee55556673da8d2e598d49a527943d597d07e596d17a55c56573248ca60de8212557565319185d1593ce263da564b1e587b2550820e0df5647194864645e564345e905a356563f31b8ad958ec86621b87da1f986c2174563758d8d623578c5257e56373368ce657e962e359563333a8f3e0858a8a299561b13f9549202cfc23f18fbe2b685d23cd8ce2402880a460560f4488fc658687ff1ff960d580cce2580562f31a8c522b6562b33896274029179586cfbe5868f364029175562caaa31e9589588caaa2f389553a7ce9e552561f53b92bd586cfc23ef8ada3cd8cd645f56171e28766174561357e8d3e42a917957ecbba57e517345c918242b960f20285d1582c2fa0ca560721f887656dc00256d8ac9580d00a2dc55ff3578d662d38cd657ecbc62b655eb08181fa004404f02780ce0349546555858e3e38e723a28e9657a8d823758dda25384622bf804e23055f73a08e6a3604f373ca8f3636055f33e5904d4c5d49e4c548fb256895622788a236088fa00455ef43e904e542950e53655eb390895a2558da6579cdd636047f31fc954d578d50e4f455df0ed84c93a3d56e3a39559576d5663c78f8d575c47213355d35178d71573c47614755cb53b94a9571cc4e2b655c336584d556fd2ce56ec002492924556dd40656cd48a48f55af45c957139dd55a39d956d56ac6b21af85d1569cf0e3e355a33c2954d567c6c61ae85d1565ce1e565559b4738e224135597473904d564cbb62f08ad9563ce86556558b2f391fe35955872c7861e3f644235518422553558329b88a229589960044467119954555fc13e26b557b2958a6604f89a918bd04e40e862e400557724b891e01688e1) (ReplayFast.packedGroup 6 0x2dd95fa564956a55587620ca833a0d6834e0d7872a5a687821e3877655b955246f86aa0428ab203a820e0848d5e55186da553955e47b8e2a55c87ae3be88324db937649a925a4c894de148904a0fb8fe219b476303f807200480322b4802e0ca833a1d8830903fcad22b3800a05f924203f8ab2579832a5ce81fe2c18d6635591ee34540ff003800a54f97de03f57e33e590f95f7caa62b495925d8cd665c5d21e5b7c39a554524305f81365798146050800e00286122b496de5648aa649080fa16397622c889460c488ea13f83de5c5576322989363c18a5d5b7c00e00280fd579cab21668275490c2ee2b48ace57991ee345800e002924235555e7003800a35992432a98ab203f48bb3a288b93dbd2425f74e935d88831184cf6e2c78b0218492120ce969a1d88e9235950773e38e725794e934848aa62ac8106163959e41d86665b7410b0e6953d041c10a0018105184cf6e2c7833a1848e914aac2a62b292aa5f6d4f64ff524735c924600057635d897d14b9cc923554fd72ec8e1224b4f6f00b817e004807e0648b022c58fd63db802e05f801201e84fa163845d3dbc02e05f801201f807a1818b023a28e723a48d82484905637a8f6e359525349492e55f5c5c20a9933653d92a95f4d156456908242197c33fa8fe644a57bf23291315e5c49e1525703163921e1dd886656a87120cb4fd70428aa62514e933a48e8a3f5567f24a95cb49794e554eca1e48dc2465c093e5475d53e0e68386554954248785965168d662a9810915bc56e559518300b801133bccee3555133258896644acaca35c979650150674849065437ccf245f4dbb3b88f5d34cd17e55c4a033728dba24a431f550955a54f95520c78a0234c95fa3368d5e5f58f8b3e2956540ac746135500b0fc87c21484f7f11d87ba1474d3355995425548d325538b7655a900a5649556034902a16895461ab8f7e33b8cf2557913255c4f7f559955243785965528166168954638a8d1a3578a863df955e07382464a1925a4bc93b6537845224b83ae366887644c95721fd912944cc5a25518e2a165954a05981ce091928649693b624a88ca5f08cb244c512b55c91d6460953a3f8923641194ae3ee50df165954a05985a25518e2a463957233c87f63578a863df955e46081ce3f882464a09286495925a4f492f24ed94de113892e24a90460fd88ca43797bd40ad56a5509552559902a357912a2a1955e57290ce46395721fd886a21985fa1b585ce19496464608f0243155cb55a954638a86ae0349552550956655b8e9255281665f9928649693b624a88ca57295721fd877e21955cb3be81ce03481665f9927e49a93e644c8cb22588a1d44cd28649693b624b88764bc844e0fd927e49a93223be81ce5f8960644c912f11e851d40ac0d255a8c923398cee33c8ada55795722b781ce4638efa55b97ea5518e921ab8e2a55281665f9927e5f8926a25893e62874d331fb857e2198d3255a902a33c9572463877e55b50e349593d2273502b55a857e1fb886621a85fa44a86d6194877e55b918e55c8f1e460500b2b48ad63368bda2a98d5d34cc86621a85fa57e923e2ee8cda174870634c4a03280831d34cc3760de80820af4b0f1d5876a1744a032be8d3255095525598a0255a8c7a55b918e55c87f62c38ada3028c0e45f917a0dd8f0e19a90292c3c7f634c8ad62d68b565f19689280cc5657e431f550955255695662c38d623568aa62a18c2e555955e03490e20c7857e16885963df954e551954a0738166091927e4a0928649a925649693224f493b6280956a402957244c912e32c8cba147852211e83f65f4500b1fd9009280cbb238a892a28089cd0c7d5422c38d5a5f5831e55a52a70a98fba57292a5438d56655095522c38d622a995560348a865578d5a30b955a5fb956a59f87e61f687ee1fd85d255395721b081ce438963a1849079438c6c21688596551954a41e81663f1824655b9282438925621d93d2274567f55995522c38d5a59f97d95fcc96225a97d358189d159fd5422c38d62356955a5fb956a5fc95722a995560348a865578c2e5f4967e5bd963a15f85a2165954e551954a07390e2059887609189d2578928159fcad659f57d35508d6235697ee55a97f22a995562a1955e5f48c562b657f34028f7e58e923e21a86c2174870a1c1917a58a97f1402d18245f900e4028c0a2b6972e1b085d21c897f30dd837a020978d5fbcf8a0c757bf5ef89cd0c7d12a0c788661fd957246397db31e956d0c7d0320c787e61f687f617495721dc918e55b431f21a85fa1b5864e0c7837544ad03251697ea55b918e55c87f621a95aa1ac87061c2917e45e8f0e5b390292c3d55a5508c923398cee33c8cda2b6955e55c8b0e2a9955603497d255b97da55a8bb25f0912a55197eb51687721d785d256a97b9516c86e21987da56a512b55a956e3a4954a0598e2a1ab95720348bb25f0956e2b797e649f92865f8926a49689624f992f24ed94de114844e24a83b60eb83ee)) (q (ReplayFast.packedGroup 6 0x55b486f21b9551218c862554485f2179551040c91210e81012aec9fe3d4891226c823e2ae4ab734689fe26c8f522448ab524dc93655540e755580e655140f7555953e03d9545092c24a54f4263098953d095c25654f4457115954503bc0ee54f40f355580f2551425f097953d03ad54603a953d037d53e037954509ac26a54f40fb10e823e03e410710e823e244810516cc5023d4823e10e84b216c45af10e882214084b23d485ad0f9c43a0f949db2769559268c9a255749a727f89b226949ab26c89a926bc9fe26b499b2669559277c9de556499f267955d27ac9ea5564997556899655749d7275955906ac4b226c823e06a423314089fe08f823108dc5020cf823e27f823509bc26e54f437b0de95410e0c382550437f0df954109cc27254f427b09e953d298ca6255748c326c88c122fc91222f4bbf5558bbe55a4bbb5588bba55a42af0ab95410acc2b25504ea75568ea655b44e713995491ddd5521dd95491e0c782552478f552878e55b477b55b95521de9549067c19e552419b556953e0669549162d54a551858a54f4563553954a1589545165d54a55485965594593554953e1649549159d54a5548566553418b54f818a552456b552953e15a954d345c9fe449833e345423b14089fe0cf823909dc27654f427f09f953d58ed56a550963a55449ef27b9559068c1a25564a77556953e29d955d29cd55a5588a7255749f327c955905ed55a05e953d063d55a063953d563d58e5594a97555953e2a595592a7d55a5588a9e54f4e8f3a395652a6d55a5598a9a5584aa3559953e2a8955957ed56a57e956127dc9f655649e32789559279c9e65564c6b5588c6a55b4c87321956d31ed56e31e956158bd56e58b9561352cd4a5584c4f5568c4e5584c675568c665584d3b34e9561443d10e55b4d53354956131cd55a5588c7255b4c63318956d317cc5e5564d0355c8d025574cdf5578cde5584ce355c8ce25584d0b55c8d0a5504cd755c8cd65584d3734d956134fcd3e558563734689fe5b44cfb5508cfa5574d075508d065574d0f5579572343954133fd57233f954133cd56255c8cf2550522755897ce5504ce75508ce65584cdb5508cda5584d673599561355cd565584d6335895611e4c82243384b21e4521b433903220891263d4922547ad54255a956e58d956115fd54e554857e559457315c955115ed55254f857a553517f55a957247a95513cbd55255a921a55845a35549566168954516ad56654f85aa5544d133cb8f3a360436f0df836e3068d11064d53e064954941ed1da3f1907945ed4e25374c8b55b8c8a556512345e917e44890063ef8e42360564331590be59045735518572553585b4298f2645f58573588d66337962d614cbce0349555613c1ce3df523748d8a21612c6c21ad85d113fc7961f987ee174954e185851e11c84fd5f6cfea3f988de2b297da4e657534679751611cf9a3e597c1610d20658b8d5d60fc3fa0fd9245296c9962965263498932d39fce7e552583b2648a5960dc8e62965833528928f511928d495cf5a5249256542982f43c90fa60ad08a42198273e68f9e4d1518304a9181571cc6657158232a48d5e3588c4e564581f604808e0db581b09f818e5ce82793f6d1223a68fd94d1d34617058170038386550821a604c36e0de8b660af580f11a845e00d83e9156cd7e10a854e156813a12a580b13384d611d847e0eb83b65e657970db95415cbd72e55a4aa70f586211b4c21a0c087fa0de43771b48aa6193837522ed796553486722e95aa1d587de21956ef21b96ee21a52b749892b5601c6b62c354bf53b94bd501d4062b258033a296b63e357ff13f8e8a17f83e50dcc37255057fb0dd95415fdd21e35857ef46397d103fcc6e03f57e707d82755f7d3da52795155efd08242191295e7d7625e7431f46f831d5eec7ae455579f2c394595d8c6b25ee56ef1f98b0d5b5caca33396d64ff56df2338dfa24a561f21e89d156fca225bb8929438c8ce23291d644c90e24fa522b57893b1475ca1e5ef8a210dad61e52f43670d9836a15648bb21b886a1da96f91b6d12255b4613156954d163d086581430f48a8001042c00a003810103fc0fe0d3953e042861256f88ba475830e2c886da1638386550458f16383160d3953e51696dd475c0fe0d3953e47587765b751d7042802e03f834e0cb8b0647557175538aa71fe979d22ecaa604281a600b88b95c0c8665544aa756f8ad25648aa6359529309192434989291042d2423e08109201c806553410b4908aa603f834e041858e04295521dd88665c083321c495a9042c0fe0d381095c0c77621b524303f834e54f924256f858e3598b060e695521dd970221b569b1638f8d579c0f2039801156fc0fe0d3971654f4553154954d49ad21e48495521aa9569395ca5a2998e5626a525b3e38e8a3c1524303f834e1b69241157c55e55352430d3976254f476356f83d11b6cad256481050d3c19257940ff03f86122b481ae01c801200e802e00c8b22) (ReplayFast.packedGroup 6 0x551446b11a95451afd5461af95511acd5521ac954556ad54656a9551567d56a56795451b2d56a55186ca55455a755995a655c48f723d9555241c90655740e355580e254f43030c095410c1c30655042ef0bb954114ec53a5534a3728d955d0d7c35e5504a4b292955d294ca5255741fb55381fa54f4207553820654f420b557820a54f41ff55781fe54f4a2f28b955d08ad55e08a954d07dd53e07d9541086d54e0869541088d54e0889541080d53e0809541089d55e0899541087d542087955d083d542553820e54f4c6f31b95613f0d56a3f0956d33ad56255c8cea55748e755788e6555499355789925564a3328c955d28eca3a5574a3f28f955d290ca4255748ef55588ee5574903240955d085d55e553821654f4f135578f12559569f5a795713c8d55e5598f22553422f557954e08b9541084d55e54f82125504f1f55c954e3c79565096c25a54f453714d954d094c25254f4577553954615d953d166d54a54f859a55945875529552161954515bd54a15b954d169d56655185a654f4f7b3de9565160d54e559858254f459f554953e1679545215c85655448532149551315cc56558498f556898e5574cf755c8cf65574cd35578cd255849fb27e955957fd57255a95fe5584d5b3569561357cd5e5584bb75588bb6555559355595925584943250955524fc93e555493b24e95552f2d56a2f295552f1d5622f1956924cc9325554bc35588bc25554bcf55595622f395692f4cd1a2448bd12f5cd1a40c8bd53a6d55a3a6956d3a8d54a3a8955939fce7e55644ef13b9549447d11e55b5117445956d441d10655b511b446956d442d10a55b50ff43f956d39ed54a39e956d138c4e255244f713d954939bd56639b955939ad56639a956d3a0d5663a0956d3dccf725594e8b5598e8a5524e735598e7255241a755681a65524197556819654f44eb13a9549137c4de55244fb13e954913cc4f2552417f05f954905dd54a05d953d099c26654f4187061953d093c24e54f417305c953d060c1825564c5355b8c5255855eb55996ea55b4a83555953e2a0955d29ed5625578a7a5554a2b28a955d29bd55a5558a6e5574a9355695622a495552aad5625558aaa54f5587558970e5594a7f559955629f955d2a1d5665588a865574ab355995622ac953d2a2d5625578a8a54f4aaf5598aae54f4a8f559953e2a3955d350cd42558483f20f9551351cd465584f833e095653ddcf765594d4f3539561458d16255c51e755a9562479957147fd56a55b91fe55851df55c9562477956d485d56a55992165545213559956a484956147ed56655a91fa55b51db55c956a476956d480d56a55b920255451e35549572478956d417d05e55a520b559956e482955147cd56655c91f255451ef559957247b9561481d566558920655b520f554956e4839561487d552558921e55951f7554956247d95713e1cf86559502f40c95852f6d0322448bd90fac4b20fa4f5355395ea54f4f4327f8f524498f413d2d12640b490b2448909243c9fe24345031408f5227f8f493d1c5023d491263d155f755995f655b4f3755c8f365534ebf12c90ce3d489b23af4eab4338f5226c8ea93aed0ce12c89b23ae4eaf43384b23d48ead3f7d0ce3f74a5f297955d153c54e55348fb55588fa556557b26c957a5574eb312c89b23d48eb1431d0ce431557f27f957d3d3c50227f91263d350c3433912643050cb44990c93add0ce26c84b23d48eb5461d18655c562b55a957258a956145cd56e55c9172553561355a956e55c961255844ab12c84a9129c4a655244db1369549151c546553452b14a954d128d54a128954d12bc50212b453f14f954d149c526553441f553841e551443310e843114bc52e553442f10b954d10dc50210d442b10a954d109c426551481f140833e449881d0aec33e0ae42b70cf82b51ffd5721ff954d1b3c82210e86cd1b5d03210e86d51d5d54a1d59551127d54e12795491d7d56e1d7955142fd0be55c50b742d956d1fad5521fa95710d8c3625504843210955120ec83a554483720d9551150c54255347df55487de55c453314c954d1f5d54e1f595511f8d5521f8954d459d16655c435b0d69541212c84a55448472119551206c5022089126206481714088220cf8815204d572550881255348072019541200d57220095411fed5421fe954d1fdd55255087f655c47f355487f255c47ef55495421fb954d1f9d5521f995411f6d5521f69541580d56a55c96025584a57295955d299ca665574a6b29a955d58cd56255c953e553963255748b322c9559227d55a2279555560d55a557958255548ab22a9559226d55a226955522bc8ae55648a355688a255548a7229955522dc9b224488b5488d0ce40c8d1a4498f52488446f11b954541bd06e55a485b216955121ac86a554507341c956941ad06a55a49532549555253c94e555495b2569555255c956555562355a955654f9622558494725195553e3cf8e559560f55a9572553956e58395613a7ce9e))) (q (q (ReplayFast.packedGroup 6 0x552871642d98c657e98cb5c08f8a35958c72f4954a1c5910a62fd70239ac39e16a4bd3441910a62f90fe57d8e6a3a38e8257a96ca41a96ae37798c621887164328ad23098bd1631d0fe5ab96ca44295fa21b8c163e292692f4c86e0cc832e16885aa3e2803e23081aa2f4800e03e894d630c3320cb803e44958bf57d8e825ad900662f86da45d8fc65be58bf43f90ae62ed54a41a52f353892f1627c4e2127989d62dcc122974547107849e15195aa11783d60f785d26228d8162bc7d662b58b32998a5e30489a962bc7e217458ab1fc8611629c552184870e12a58a3398871e12b589f56a845d626c0322a9589705f819e004589312784de56a8459460c0724604daf5df8dae117588f45290d241042bb0ae8099622cdd211a866f01d866d621cdda10c58831b08fc648096ad61fc94e2558afe230587b42190f161dcd0e29858730368e261148f664bc94e2525586f2418d8161ad50e4c3586711e983d47ed1fa3e3586330990c9617cb76359585b21c89d1615c1a200455374989535614c33a04b832d612d5a657d584301e843560ecc8660dcc622b658233e3981f3c495f5606c606186845d605c7961eb87b20838611604cad62d39579603c17206180115eecefa5ee460b17e860a11658070bb8379600c46217f84695ffc18a3d457f7128817658657eb46997c73f991595b6c8ca284555f2748876557564338f9492543947d54ad49e4f654df53794e254a557306296a6004841e118556f37e904955ac14e09b533753d9336170555f27489ce21e9131553cdd23d25543108845d2efcbbe2f28ad9449c61e2c78299346c14e0598c8a0cc4d135c0886e1f595a927fd55e344954d0dbd12627f8d1a0db954141ed56a55b907a55c512355a9572448956d558d56a55c96425585567557956e6169571556d55e55b9856558555355a9852558554b55a984a55444ff550954a13f955149ad566558984255b4a5b5568a5a5575033554954a601956903fd56655280fe5584823559926a5584377553882240c837655055e755996da553523f55a954248f9551555d56655497f6558554755595e6551553f554954655b97ea55052e74b995613c1d5525f195410d3d562552953e0d3956526cd55e60d95550c7d55e3c1956508fc23e26c831e5584e5755789b239556b755c96b65595067558956641995693f6d55a40c8fda55b57e760495415f3d81e55057175c595412a9d5462a9954922ec8ba5524b0f5548b0e55250775599076552486755495725518866552579f5529552550979e551525b559954a496955d437d5725599802552455b5509562437957112cd54e12c85595a6d566552969a551443b559954a10e97fd0d9d5420d9954d1b4d54e1b495415e4d5425f9953d5bbd54a55496ee550576355495425d89545516d552550945a551578b605954d5dfc4b260395454a7d55255b929e5505777550955a606953d33bd5625508cee55755c7556983a557491355695c6558410b10e8912042571f55695626089555433d57243395525c79561106d54a553841a55156a754f96a6551576b5e2954131fd53e5518c7e55047ab1ea95695ced56a55695565e4955d5cad53e550977e557570f551954e54f9776550545f556955e54f945e550570b554972a54f4c5b5568c5a55b570754f973a550563f58f95615b8d56655c96e25574e875598e8655656fb55496fa55c56f75bd95515a2d572433968a55856f343395625c195715b3d6ce55056eb54f970a55855db55c95da5534f0b5598f0a552567754f96765584f1b55995723c6955d5a3d56254f84b25a356cb5b295695a5d53e5a59541591d64655c564b553964a54f565754f965655055a3559954e5bc9571323cd1a26c90ce323404f559804e5524f333cc955d3ced55e3ce954d3c3d5663c395713c5d5663c5954d3c9d55e3c995713cad54e3ca957145ad5a25594f0355c8f0255950bb42e957142cd0b255b50a755b90a655c50134049569407d01e55c510345a9571408d02255c50174059569401d57240195690bcc2f255042f70bd9541414d05255a505741595693f3cfce55b4fbf55a8fbe55b5027440956d0d5c35655043530d49541152c54a553501b4099571403d01a55a4fd355a900e55c42ab0aa95411e2c78a55b4fc755a8fc655b4fcb3f4956d1dbcfca55a433f1db95510c2c33e0c24a4f293955d291ca4655748f323c955523ad55623a955d23fc8fe55756d35da956942ad57242a956d3cfd55e5538f3e55c480b55a95725539562202956d45bd16e55c50af55c90ae55b480f55c880e55050634189569416d05a55a46bb55a86ba55146c755a86c655146c355a86c255446b755a86b6554478755b8786552476b552876a554477355b87725545617585956d1dfd56e1df9551213c84e55447671d9956d1d6c75a554558b55a955655b953e56295610f7d54a0f795450f8c3e2551494b2529555117c45e55144631189545116c45a55143d755183d655243db55283da) (ReplayFast.packedGroup 6 0x5638386065827e09d838e4878c763578d66662959224e893e30498f9662c072671823a004803200e832a27e8c2266259c704f813627e93e62c68329579c04e0e18e863c595e608d59c33578d662d38bda66fcad234559bb35789fa30489ad579c196661827e09d81fa3d496a600c833a0c98c5e0c285ca17387d61b588593a0ce825798f8d66dc7f26649176184813a1c784a91c0c70212a59b31ca833154dc47e4208eea455953614759af228894d66ac6ae11359a73f990495e8cd7223797a251459a323784124e9942e4b8599f62f999b0fe83f25e658f721b98f621a5997231894d664c7f2153538b5229389663d00a602598b0ca833a27e875a2658309661d6f61d687e212c57575d58891660cd7e35d8eb95edcfe25ed4f832d38bd5092c75a0c2404f013824a39c859608d99823e096ee5e78776064817e1fb87da1f986d617f86024a25983013824a39c859665e594f336994d65cc27a65c827d65fc0e203b9706004817609d597b1dd819209f8276083970600d8032586928a1c6832565dcc7e4089973062970565ac18a004540b05d81fe09d53b75028ac9092c04e09285430e38ab113dccea299443b19186d6172881d092ce72013929209285961dd819221b970209d843a1c3854204e84ad092d2920138e723a28d82165969a37684f656a875640897021c3824a09f84fa118424b115824a58644f711784f621b52930e3921d430c176062820a0045033273896a2599245408c27a09d81765a9404f39c8e8a36085960e1804e47c87f63c3839e33c97025ea90222c3417f1dd9701013c38616582360e7921e013979e1ab859648796ee5e78e723a28d8236c8e9657a82361dd97021fb87da1f990c217485fe18090324a2814e05f989601592914c8d2260898a654a4d3225618a8665b81ce4a493e14c8d25a65481ce26982464a0950e4f4996e5648c5633682f630a528b58683260bb84ad40cc7964638c2e30e8c4a0ce832e05398960d880563578d5a5618a862dd8e2a3be81ce091928a49f9286527952653894e64c893b61da904a147892e3fa97c212496052f4c2f256a476b38595f1013c04e034958508dd96a08d8e723a28d821658bd248590321da596f27389d2259896a21e887e491443b09f961a00d843940cd03255286ca165921606499321c4870e0c9961a01184391dac76a21b596b08d85964858386652d6ee40c9639363cd9a363476b2c3876a40596be41a8b023f7590b1dd886d641d90255290321f59701640c86e21a87e22c358f71f896f54c7cf163e34237485823615f82b9404ca863c88f8d39ad3824c742bb64c87d61f8954a5bd886d08dd9063a1958e39a8a9a2f492164048bce2f195fa2ee8c4e57f8d5e3368cd263d990a652990206081a2065906a08d80120418de24058dde0ae590b48585a23e38dd2376906a606977d419c3b6386930d404ce862a68bd24858d662448c66404990a419594b31d8d5e3598bce2f195fa30493eb30693e727e832a4bac04a22f50e343898ee56f93ea4f98b8654395264f492ea65259670fe844d658c276657c07208e530f4c384d5619d866147590739a921664183866558f8a656d93264887da552595765495fa3158cda35759533598d6231b8c56653cce62b6590739a9905652c44e0fe955d641c5aa2ac9905651d93e57e99433158cd2357593f3598d6231b8c563378ad964ed9321fa96fa5bd99371b0886d64cc86a5c086b65bd590739a8bd24858f8e3908eba35d8da264c8bc657e8c566418d5e3d38cd164ccd6635896b23008c6e2d88ad964bcbce25640272bd80260a258bf1cd8476133502b0eb902939ad21639a98be55253434d085c164ac946256807e24358bf62f99270e387d962fc75a62f4e6b485838e39a992321b923e5bd591f0bd97f9646d6fa3f496f621859173008c1a0cb59133688fdd643c65e5af590b5af8da21b08fdd641d906552886e21a833e5be5907172875a63c87125c058f71b0954a1d698f5640cfde18785ca171833e0cb886220782f563fcad62d3871756b97aa1c590c563ec94e46089f963dcada31782fe63cc3320cb803e0a658ef4388a2163ad43650f950e52793d24ee892a23388ca557530f114930e54392ed639c682113533353b93310c3d4ee0c358df1fd97a9636c89a2515867148911711f98652f4d21657d911663798da31e8bd25cb886e6308f8a3578d6630695f9638ccd22b658d31f698d15a8c74e4d6c5c25a89359637d11a1d7877241a901617458db44592160e785aa635c77e21b583721b923e4a78772174572f1b696ca5cb9835634c7e617458cb0bd98c1631c9466348955363cd8e1145117631954a57d98ca44592163188c862b690125ac8b4e2d6838e3c158cb552875e48598ca2f486d9632d54a1d798ca63158d300e88c1632d8c20e382f1631d54a1d795f648598ce63298c635986da3e297021c498c1633d06257e8c5242d86d9632d62e44590125ac58c71d791061c598c92f4d1064428bd2)) (q (ReplayFast.packedGroup 6 0x49945c353185c148ed4c648e539f531939d4b1d4c64b1535353d935148cd4f648c400353d8001505d4f653c539753d94ad4b0d4f64b0534f53b934d4e0d4ee4e552d753b92d517dd38217d53df51193dd4fcd4464fc54135279411373d4e237353ff53893fd2d2d4e22d24643538864138fd50e38f4d9f5438d9d2ffd50e2ff46fb54386f9503d526503540354994014ced5264ce406f549806d38fd47e38f54135208e3d503d47a38f4dcf51d8dcd500d4723734d9f5198d9d4ffd46a3674d735188d714d4d45235c534f5138d712ffd41a2ff534b5078bfd2d2d4162d2533b5048b492b2d40e2b252675008ac948cd3fe2b246fb4d486f9190d34e19045f74d285f5170d33a170406f499806d000d23200044ff1f684fd3a4d19a3a4584f463988d558ccd655845473968545433c5c643344db136989d202d1da20251234769121109c426622568b2b596895bccad65bc584b3be984d60dcf622a1560f476960d584d1da584557315d957108fd18a08f57f725098f95fcd97e65c57d316499795e7cb5663f578f48098355ced1fe63356eb29b973955ac16655a565732b96555a3cba66174daf6068dad592c7ae592567732992e512cc5ce12c562b2eb96e9566c6a656653f729e93f5438d1e243853b315c93b1344c57234456031629975408c58a40855ff159990553ac56664042bb15e82b9510cf2e0ae53ef45f9939219c58621951eb47f91e94cbc5865e752fb065945d4bdd1e657f4f0b2ee960115bc56e3c2501f15a97f53c4c1725da4f0f479962925fcb6e5e349071fb85551c5c31e01382363a38e8639b839e16a8aa25dd89062eb81961c5827631f8f0e3c581ae5c186ae00580ee00c803a27a8c2e25f47170c7839e16a89062a8977639b8e863a3804e08d819609d8c7e2eb81ae08397061ab801603b803200e89ea30b8c5e320897e342901e47c871525fce2a46e8ca63be95be2328d2e512943e510938252794464be932e4fb92f653a844e3df900a287904e609897e25e983d27ac32a27e82f655f49072a897763a182123c48276063817a27a890600455e73248ca663755db0eb84c5548c22200441830609855320cc823178ad9547d826413546f1fb822e1845183087801127ac9ea4608a5d4f9cad20bd898e4f952f751b92f63e58e160ed8d8e367550b2b682920ce54db0fc844d0c7c31e0e185a9535d0ae1b653f764f994256453db2c18ad94f4c3ae11450e343887721d796fa56a8869445d11643853bb0fa8461150c6460cc833a1c48602174431f0c7838615053b363d8d121ac96f54c7cb5225352931dc875e174502f2dd8ba635848371b6902e0cb431f20d91f20c79849182cd66357832333595910c7c31e20d91f20e1827a09f980e021860a022820a08195e601382363e396b63618da625380da0c8460b438860a5bd96fa1ac886920dc23620d831e0e1827a09f9292579804e603820667582094c2cb762eb8d6545bc0c60ec930d20dc31e0e1827a09f804e603818602184626008daa0fa431f0c791f220d9849438c86e5c086be5be4ebb234892920dd5e60c791f2576804e027838608d8eba20d810a3e3969e5ad8d8665883230798ec238a86ae2ec814e60380564c2838e48a88764388cb645b8c925c08322357516f3b0879645b8d5e31b8c562b68b26581847a25a851e27395e24c9522b274922a24b530b3b08c2e3118c4a3578c9245b95be5c088ce1ca96f6475862667193f520dd6a605c827604d8836445d6f61ac87ea21a4ebb0c791f20e180e203b980e004827604d838e20d96f60cf87ea21a86523ae8c6e31596f22b64ebb0ca87d6359483721b97020c986025be47d72c182990c7c31e57d92920e18236635877e5c087d6673931d1f5c77e5a980ea56a86be05c87120cc832632182990c7c04e57982366768bb24a4809e0e199d238a87d6053980e015838e3e38ec2390831e3ae8cc66708d8630b8c6e31583222b697022c9879620d90135fc89cd20dd18e4f693d2527950e54b93b25f4843b21d892d0c7c2360138f8e3b0814e38a86ae4638bb264f90120c787ca10e8d861ca83223578c923378bda2b797d2548952653599a64c247d767699d2042823638a8bb24a4809e5798386013827606b80720e3801200580324458cc608e99c263d8c2e31b8c562b68b261f5872a5bd875a20d8626192968e60b95be54588ce4ee47d75c083261f58309445c27606b8e2a1ab918e2ec993e08587ca10e872a5bd875a18999de30b8c6e2f68b2659d982e547950a4e0950e4be932e536844e147876a44559df0ca8d5e3068309674c04e57999824a483865a980ea05c82763d499d207f53bb52793ee4ee93da287892e26e955d676c386038980e0e1827608d92920e180f603b8f52038801207f804e57999d76739982674cf4e3e3582f463982d3d3ce423d3443b10e886d673d8d61df843b10e97014c2d30a535980a672cfee41259c739a9809662c91227e58fb03880ee24f801205e89f9579d5e6) (ReplayFast.packedGroup 6 0x6cdc45211383f66a45b332328b8624a571f5b497a90c8c3225c78ce22445b2f3f98fee105439306583920e682356cac3aa1195b1b3f0994d5edd6d25af4e874bd89123388bba35849f73578d663388bd90e4c1963a19b1a2a69afa27d8d5e33c83920c74f733e590ed0c8d71e0c88d653a1ce8e065839a6ca9afa6c68a9a3dc89f63a1918e05389ea168857e0c780d638a9ac63578b761ab8c924898efa073824656f928623192f245e97b56cac9f66c68a9a6be8d5e35995920e18cd96c9c3ae1a684516c8c1c206d96e56c7cbbe23e5b1b0e781953dccf7227a50bf3e4904d1dbd6d23f48ada1db85d1305d0be30585d23f497a96c5cd0a5ea54db1a194d96c4c2f60dc5b0f3428ad96c2ccfe0bd9b0764780820de5b0333f991d6bfc12a08c5afb3e189e96bdd2de105544f2e0944d2e6cf9a2e6904d54cc8ca3fa8a2245693f254c4e973a593416bcd7ee3bd95d16bbce160ed8d9d6b7c36e2d3837d6b5c47e1335abf3ba9ad56a3d4de4545a4b0ed84d53a5c47a56e49eb27a8e95661d2c24b6448b000848a4cd49eb27a83866a38a9a6619a4a47b8cf231d8d5d661c9ea0e189ea6b7839a1fb97023a18f166615a4b6af9a8e2a689ea6b7839a6b981ce3be8e8639b838636c9ac60348c763578b4e3368ada2bf8b065da814e091928249f986a5aa99ba1ca96f6663976166eda4a5c0576b31d976a66e5aeb5d896f65165ae70e18c766b8d2263575adf27a9a8e0e6921d6b6d37e20c55f338495f16b5c47e4208e3d6b4c46211b864a10d5acf27e8a5622b98e16b2d08243c5ac74878a9a5558d6633989116afc9ea0e69abd24fc93e26689f96b0d94e3555a176858411638ccde6385abf6a38a9a27a921e0e19abb5c78ce633689125648d656adc15e56c40fb002800e03e5ab323189496abd0864525aab5f0903d1bed08a1be5aa711e85196a8c7ca4565a9f5d79a356a6c45211383b660f5a9742191556a4c3b20eb95b16a3c39e27a5a8b0bb83316a1cdfe5ef49b334189b16a0d7161065a7f19c906969ec8ce23495d20ed8452112862a1054daf195865e36b906969dc8ba1745a73200880e17459fb41299fa24a5a6f685841569ad2d24e45a670f6846d698c6ee1335a5f4948415696d38e4b85a575bf8611694cf9e69459c323288d26705a531a6904d693c47e3db48b322c801133eccfa3418ad9692c3620cb5a4714184c9690d3862255a3f3e7979b42290825e65a3b3c8946d68dcc4230d8ac968cd20a54f5a2f364950d68ac896689d38a5015a2310782221845a1f3288c9a4d15a1b000830e4e693862388d6a3f9950e40e5a1700092d9684c76a41395d24e3950d683c8ca44a5a0b2658a6167ecb4240059e745599e645659d35dd80e203b817a5c182755e4caa22448bba3398d612a8cd663578cda57e49eb06599fa2a899d25dd979209d9706084948200c89e9681d26261949eb31d8e6e27a52af0a984164b792ad680c46e0f6970567fc71a12a59fb0e88aa26749776027871561ecc3661e59f73bc97e967cc8c628859ef183829967ad08a45559e75f08e3613359e309f8276677c0ee3d459db31d99d764f8d5e33495f9674c38a0c7556f4ed97c255b95d1673d04e6119049671cfba225938e52d423b001800a08e59c35b98c4230d9405669c3b213553bb60093b965fc47e49157b711397b641252a34a894d165eccf2357597723893a653359635d794d240059070fc990561dc21261d59431d08c8964ec47e13159070fe900107ec27e09d81fa5a959030ec845163fd1b63d858fb47d911563dcce23358ad9345cace2b48afe3458d55637d24e4f3898553ad4ea34486b22c358cf3f496bd627c0d22ec985d623ce225d4588b3598d5e30495f919bc07a19b585f387892d520c072520585715285563768f415ebc09e03880de2ea97ad560ced63b395d155cd6fe4a4885d05ec18e05e80113c9cf323c98d81558d3b65338ffd4cac52211392f24ca53ff0ed93fd549c20a07f8011521d5ba49395d24258ac93bfcefe5069485543caf22254a3729b8a5629989965518a3553dce0a37c8f6d53ccece3d843eb1b292025af98825ab94e23ef8666378843661080060fa846d53bd34e236830d092c33a0928329538cdae5ab54c73cb95fa52754af334898e5d1549f3599446358548b5ae88d64d3548300e801151fc27609f820a07f947b03b801151dc27609f81fe5a9547346d8f964ffcf5a4ff949551ac0123608b5a3768099519cf2e57e8d61518c6ca11b5457462976e3cb54532e2944f3fa9049511ccde2444a3728d8a3e5119582253544702188ee511889e2535447263899236089562538dea2268b562b6542f225900252f938550ad1e655845471598545433d1f6433536b05d957108fd1b608f52a34da92a14b4d36a4b453074da93054edd42e4ed541f50b94294f2d42e4f253a750b93a54e3d42e4e352b350b92b14f1d48a4f153a352293a14b2d48a4b2527b52292794b7d48a4b7541b5319455499d4c6)))) (q (q (q (ReplayFast.packedGroup 6 0x1c0854942ccf5216086113f6ce7e3a88d8128acede3b6822d04cc20e5bf86121528e5a12a84ea04c837a09d8a2a3d08d765df45471fb857a21a402f1df802d14ccfc241b45276cc93b60d9d2e269e435758b8d5900bd0b21fb920e21885260d9857a15c802e31e85320bb8fda0ce854619383563568d5e2d682be5b089f1151d0b231e87ee0d9857215e852648388623f6833a05385320bb80ce19c8e2200b90b60048056088837e33c994e489919e6238ade5299496490968245e8246151844e06e83ae0ec93b942dd0b231e87ee0d9857215e852648388623f6833a05385320bd80ce19c8e2200b801606890b633c994e489919e6238ade5299496490968245e8246151844e01781ba0eb93bb0ed95ba4b894b66cb8fba40f50b70df8d5a357822e2ae95913f6c5320bd82ee0bc8c7a18086d6194864e42d82926538ada0df8d5a357822e14e8bb66c58aba3f68e7643250b744980121b68222391837e4328cf114ccc7a63083320cb86da180803e39186d60a685ce1938ad24328cf214c50b30d9839e15e452f06b824514ac22e0df45270d987ee480852a14b8526218954a1ad87225f345270d9852a14987ee480886261b954914ac7ee48090b2480836615e852a0e78c7a0bc8b6f63086d91c7d2260de452b0d9852a15e90b61c892020e7871e47a95fa31e8aba2d9d2263564b636c68d591c7c39e47a8c7227c833118ec63a01997d514ad2021fb90b214a92021fb85ce2d890ae42d871e1c8855e2db837a2d997952dbcada5538fcd2d8c52a480836615e87ee4ee886241586da2d8839e58b4b632d88b6e0df4bcb2f298933f096ad550ccfe6c353bb0d9857a4808fce14a839e1fb994e0bc837914ad3ba0bc85294eed2021fb90b3552886114ac36615e822e14a853a08881ae480857200b87ee173872642b90b242d8eda2ef8d1a03395425fe8c9248d88c64ee8b623d2963635d91ea3ac8a91550c97e0af8b6a4eed6b237a8fbe3604fcf2f28fc25ac443348e927510bceda3d8442b4a394a23d8436f02880ba56e43671fb9b861fb9b8200b820e2169702478842a56a83665e5837e1c6830215289065a9841e09b827a004818e0108a2a0db9ade2ad8b5e25443671ac95aa1fb82f2083837a5f997ce0d9800601d854a396827a28a8f4235d93b910ac7ee5c09202216820e00b842a10b861239684ea5e5864e10c84aa2a9c00e5f9443319385ca1b5442f10a87ee00b885a083864a10b843235f97e613ac14267f442f003808e5e5871a39384a910ac7ee5c091e2216820e15289061928dda13a402f1fb877a1599b8a00b842a1528906376842e216970219291e213ac432023807a0df827a28a8e42615442f00b85661fb9b8a10a854a2418ec20fb817e46292023888f66529968203399a910ac5661de87ee6e18aa61de87ee159849e1289b8a2169702483842a1848f3a3f3801213a827609b842e0384fcf062827609b80ee10bcab63a9442b10b842a00485d2062860244383392a9c4a63f3454719c80ce114402f6e285661fb802e2a984a200485466884aa715987ee1528906108989100bc5660f6954200b9b8e2a98906624ce423f3ce9e3604aa71fb83da550802e62496fe6e3803e1de849e129853e1748d823f38aa5624c5666248549550c5661de961a3a78e7a1278d8256a95416e3c42215984616e2c20e159877a1fb9b870e79b8348397012a9da8256a8aa56decc0258d5b6f38a80d624b5aff3268ca24ed59ef610845d548c21a548545f087945d622c12a6bf96c300181a9563d6c25394bd72f593414fad4da6cd4bd74e388912a6cafa2f549eb11f8d711a1d6f621646431a183f20e9cfee190439367b958e0e98a9a27a92126db83923578d666228bc64fa95f96becbce3594e8f1a88451187c61e41b4e6f6b28d7127ac9ea39b83a62a69afa6db8e8e16a8d5e0e28cf13a3db7a6be99ee0e98a9a39b9b6e5a389ea16985aa160859a46987ae3be8e8e3248d5d6dfccea3575b7b27a8e6e0e98a9a6be9b6e16a8d5e6ddc38a48959ef0e98a9a0e49afa6db8d5e35995922f08c1230689fa0cc832a22899ed6dcd9523578bc26535ae70bd959139bc39a39b5ac737090494acd2b20f4576b5d19183089918114cd7fa14c83714acd2b24b34e6f0c79ae66db83a64878a9a0e49ac6357994e2bf8b0639b97696dbc3a631d5ae70e9921e2a69ae56c5c8126c55b6b1fd9b156d9c44e11483fa0ed95d16d8cfc669c5b5f1e883f21485b5b42a957d6d5da725ea5b530bc95494c7d31e2565b4f50180a202e96e56d2cd322d891753a4c1e20fd85213a3ce8e38a86a61d088324dd917a1da8b9a3a45b4706b98656d0c72e4d0586f0bc87251c5c2f20cc43a727a83a60e885a90e9c3a627a85a2033871551ec3b6114545f0bb837122cc0e251e48ab22c8ada22b88aa61b801123dc8f60388955240c09e51748b323f890222c8d816cfccfa08982ae0df46fb1ee84761cd86f94d1d08a42193456bbcf966bb5b3b1ee99e9) (ReplayFast.packedGroup 6 0x2b2598b4c78a762998a62239898e26489962b688b22be88f94c7c9de0e38211277ca7675589de756952606388a24c79989756ca7675589de29788ee239817a2449d59277c98e27795922565d5b29889fa22698e1755ca7603b80e222c952605e899629788e624d9989754c8e62524ffb4998ffa50658b762d8a6223b88ea30680123608e4e05254df5379159276c89a2768ada2398a5d753cc8227e5d4b37c95d139ece7a3605d470fe83f23ff5d4343691552e3da362b28b8e34b41df07783f65cc5d3f05381ae09c5d3b1df886174dcfc641b5d3338e847a2615bbb29d9bb974bc66211a5d2b5988d2d749ce263d95d230798a1d658c3f20fe9961718cfba4ed94b53f3d1da3f3507b41e9c61747ce0e37d9131746cc3225889cd243c9663bb8a1d0bec2fa05c83310e0c90e02280920e05d173f4983a4769d0b58586d9721d4f64cf5c8339d9c864019c81721cc5a72190aa7469d09721dc8631691da41a96521b683a231c5c874769d1672196b13a1ca9e3a15d177218c5a74590aa746c3a257e5d174768c5a59683a262eccd657e4c5b72191da316875e62e5d133b888ca3278a21743c896522938569bc7b64d04c5b7439c8647698ba42b87de1b68c5a596411713184d60458e9669b4c5b2d38c59743dc86742d1da5ac5c874019c85741ccf26d55aab1779aa9740c5a221a5cff29c89f973ecdda119529f483929d73dcd763d15cf328b837d73bdcb20cb5ceb3908ea9106c3d60f798ae106599345d87f2664861204e8e6212a5ce713284ce17983cd106c9fe1065ce335c974f3fb975d55cc49a4c18d711c9d0aa34c91763008c1a4018fd21b685d23ef974e1c954e3480857262094e262b9571737ce421065cdb06b85491dbd6ae1db96bd735cfc641a55d715c87e25bf885a152872a5755cd313583aa11641cb07298325d45ccf0c28325732d1b63da4b2f00095ba4e695d22378f963fa8b2e40e5cc705880be091495729e88e62555cc3372806a5e85cbf1dd85662165c8f29e9c8d72eca7a6eb5cb7462842e4875c7f053816671f5cb3315963d66acc5666a5caf27289ce2ba889172ad082453581f2bc889147eca8660791f90efc6960ef84516e4d5ba49395d24ea8e1a6e45ca71ca9809728cf9a43e5aab0f185f26aa40470118459727cb5e2555c9b30b89ce31d5c973fa8cc24565c933fb862a4125c8f6388d55722d20e4fd5c8739d9c833a68d8171fc7760cc440771595d21018dc64d08f9e40f5c7b371904971dd3527105c73280892a4d4939a2385c6f464973d6f6c14e0599bd966fcace66f583360c824510ac42a09152e73d8996a2744c1735598e22b78bc24b997ed202d1fe3058809050c71a050830971acc220c25c6723488ce69b5c6363385d1717d1e63a15c5b4de949a3d65c571a2869e4d05c5323495bd495d1b64955a273e69a265435c4f32f88ca56f5c4b711915959cd6725455c4759c952d710d2da1045c3f0f6845970ec8a227e43232a4832170dcec63d65c334bc917a1139b2e40f5c2f249892a2b8889570ac5661279619709d34e60f92be708485f21798ce2c34db727b8d59016cdb60169245708c44e11285de0f457b33ef96b1236cdca01a97b118bc39238794064ed938a5b994ce22588da364862d707ca6a2758a65706ceda3318a21705ccf23565a0f2339a0d704c09e24a88b1553d08a1cd954e62f5c0f2999c0633e58b300388ee62c5c0b31189d1701c9562bf894d700d80e09d421f08798053e1cf860e45baf3348c563554b3f3fa8b3e4564f8725580fe6314a472918a4e7004a7f29f9bae3e197296d0c73a6d05c030dc865a0de5bff1689a315cac00603b980e5ca5bfb2eb82356fdd4064e288913e1c39e3e15bf31698c7d6ebdbae3e15bef6fa8d563158ad96facc6e3555be731582f60ca4f874fd8a7e4878f860e69b896f8c04a00c894d62dd8b62995bdf0e282116f6c78e0ce5bd7255803a2515bd345e93756f3d3965305bcb5b799f96f1c0b63ae5bc32848a1e01888dd6efcfba6cb92d652a5bbb549827139cce723a28d816edc14e09c5bb34d09a9256e816a1355baf0e5831d6eac73e4d05ba705595b96e8cf9e4135b9f5bf84691c3d70221b86461c35b9b47c85a2445470f1c3881d6e5c87e24b4de737980962435b93238887a2495b8f09e8276038980d6e2d47e60380e208282793baceea5fb5b871ca96f61899a3f5f890f268f90f96c6cc461df5b1707998651bdc6f61cd933e5b9896a05689cd4d9cefa6ce933e5b981da25a8a1d1f3c7ce17093656c3ce9613184ca1cd815a56c5adf17885da43e573314897323d95a7b529926214559ff31295b566accd647d8d594cecb822328fea4ce435747f835565ad3de528586f1ec87ae08357d72ac921235946f713584c643c815a1bd95b133fccfe69c83795b8c17665a56c308483793a5c4763a55667064878e0cc554f43c931654553bb56b8e5e5b8516b30b966542dcbe22ba8ac927dc9f64bd50b33d490b2160916a)) (q (ReplayFast.packedGroup 6 0x4414329d819609c827600e8a5a31d8c66227839232498e25a18fda22b89925ba82922c18296004949e01e9192389972e0cc9c6a05087121578ede1f28f5a523949659e917a45590824218b720e28f2d5cbc4ee21487021e485ae1bf855d5bac33a0ca870671a48af2979cfe01f88ae004568729d819609c8c66042889d51dc4ee35f8ead511cd7e4c7cd763ab49e322783923198e2600e8a763d6931e54982163b78cea47d949e35789122788b52334531f29d8c4e00e82765c28cea47d931e29853e716b8ea5417ccea3374c673198a760658341195c65619997a93ced8a25864f3335f9ad1319c3a23194d3b085857609e4cdf4778c723574c670658a763199bde09c4c6729d9476162803a227839209496a603789962768a5e6388cde319890a27e8d7e35d8b1a2bf8eae52791126144cd36b394462954c5b5d290712dccbb26734a5b2638cd22984a530fb8465279ce0a75249db00e8a7607f9a090adcbe2589418f3f09c8101cc6ca11a403b065839229d889e276803a38980720e8834101cc89e0e489da00e8e2638780723758d7635f8a7631682b657e94ae549818e3cc94750adc89e0e489da00e8e2638780723758dd229d949e3ce90721ae8a522448d3a2dc89e6084820a0ad49e72278392276803a38980723758a7629697465a989e609c4a532278392276803a38980723168d7635f8a762944f3b29d949e316889e0e489da00e8e2601c8d7635f8f3a294cd562948eae4084f3b2278392276803a387905e3168e2601c8dd63768d7629d8c6634e8fde186981a73e825229696a53ccceae1624c5b2278392276803a3879469276c0723cc8a760e48c5a276919246b8cd238d4343167947500ec07235f8a7600e83420e397d23ce803a06580723cc8d7635f889e29d83924be8eae322877e48093e60cc833a0bc8032432954a449972d3cecec2227803a0d0819601c8f323ce8d7e29d838e08492fa5f48276027859e543c3923d9949645e86ae51494a65a08bb25dc892e363904e114802a54393862bc96ba6c994da24a949225383f671c9a1a3a589824258e3d0d0c19601c8d7635f8a760e48c765318eae1dd85920d0833a09f803254954c731d819629d920e1df8e3664f833a2c198e100ec19601c8dd63ce8a760e483a200e838a08492fa48994c500ec39201c8f3200e83a231d8a760e292263578a3b4868ea500ed6860e8819601c8dd629d8c7600e95fa3558a3a29498e273f82762c696e900ecc760658a7626394ae73f952600e804a09f96eb13b83395a1c07235d8d7e0e483a23ab9469531c27629685ae5a9546b29d91fe6764c4f5318f2e3348c4e3574e3731c920e3574ba729088e22cd8b424564a4301a80621484343164827501cc0724be81960d049370fe84450e5c52214783fa693434351a889e38d8ba60e48e1e0e5893627680723b08a7609f9bba09c859215e859e00581ae2908f6623a94a65288c2e498969234b8cae0d08f26361986551ac39624d8a760e394c50e5c39638dc07229d819631d827229088e9276c3923168e3646b89da3c94e374628a760e494c646d919e31c9b7d01cc07238d49db0e491ae2764e3738d92265a14a4f105925235c407329d8e3601c8a3a6388c6606588e901cca4e29d807238d807e57194695a1ca76293807e01c95c638d80760e4837e0658c7609d85363578f46459546b0e4838a0658c7609d8d5e15e8f4647d4fdb29d86a21ab94c538dc38e3b08a4e31683a201f807601c809e29d8a9a28e819638d88e92a6c392571837e1fd8f461fb4a4f3f683a2293899600480320e489923608a3a290817a24d8a762a68e9a09d857a3d1824a0ce832a1fd88521c1837e431897e5964fdb29383922648a3a290817a29d8fda09d857a3d191f64c7c9e23574fdb0e48a4e26596a62648d8228e8a4205e893629d8a9a3f68e9a09d8d5635785ae57e921a3cf4a9b2788a4f2a68c5a29d817a23a8ec20278a4e38dc89e2ea839230b8a7609d8e3638983a21674c5b0e491ca47091aa4748c5a3e0cfbe3c94e373d9949652897725a4892a34b88c6300cc925d14a9b29d817a31d88e9293ca7605e88ea084838e31d4a3301c807e5d149370658935277d4f63d949db0e491c64738fbe72049372638ad629d8c8223ac9fa3908da636048ab36988bd227c8ea29d88aa23b817a2278a4e09c489f23a88ee05e88e62278a7624d9d4d253ce221ab96863d6494738d90a123ac89e29d894654988ea70198da2be97f5251c0ee66b48fb37d996523ac89e29d974633e838e638489f22a8a762638992290899628c88b225388fa70188a2227946a2b648ab29d89de4c788ea264899627688aa22c8a6623e9c063e048eb251931e29d8a5e23b88e605e89fa228889e22698b62b648ab23b817a23a88e629d898e26489962b68d8222a88b20048daa2568b0601449db26588b25ba49474c789de29d998a30089da2a689462398c81756d07221596b12a6cc022d38a9a2ef5d570fd983e493908e) (ReplayFast.packedGroup 6 0x33c8cda483972e0168fca634405b483994e31a8cda33c877e5cb8b023598b1e4899d3a5c0954a56a8266016928e528988e3e24b1f0cc833a0bc8b1e5cbc6da39190c9016c05a15f85a207380ce091405b6538ade33c8c92483802e3b681ce09180a203480ba033905e4cb805a36e94a652392625d6967a3df8a222438a1e258896a49395022b2909e2d0915e452879646786ca74e405b00b8cf2324920e01686ca5cb405b3b6919e3818f62523975a288890e287896a016572f6538d3e624572b6158e42155571f11d879a14749374ed9c6253383ae24d90015bac3fa37f844d5b6c96627356cf5b3965901bc8d202d806d41dd1d632f8cb64ed4f872f38e8a41d8f855b2c59a2ab97f15a1d6d27414ebf117846e19998413adcd5a0de82f657e49173af8d7a3ad462f245862d04cc1321744b2f4638b2d575c6b257555e77298775202cfc620255336e1877d543d18e68f54d732e9531292d19229254c746399cd52bdcb647d47274768725527cd926895473473976d36bc64636b54573819471345d4564874b0b2c28d15522cee2749507b476907951fcb5260454770599bb551ad1926b253e74649c354ceccba4ce46431f08641465d19661e4cab32a95e5433cad64334e874798e851d5c75670a53cb2a09b894c7ca825ca52fb2a79791496d1f665e51732b39b3d43fc57e68e505f2a49ab9405ca7252b4c4f29c8c4d07ec57607e4fdb2a0947d3c9ca966744543594854108fd1ba08f4e7b1c8986137ac87a386892d2e3cca6216879663487ee45585d66ce844a42190820fc93425d793ca2e389865b6444b498968211285160ea8ddf11c9619369d1e633c8d6135fd7065e543e75868daa0f94d035ff8279334ce262aa992d319d0062424aff1668a8e4964a771668ab209f4a4b3b69d2528fd1da1b649e32068379276da7217487060de49973f89071242ce9e39e48ff675955a31495f9227c03a22788fe240d20241a96ca1978f4a35f8d763ac48ff649954922bc6da3918eb1227cfc60e398d11d9cede7119aa1195d83a742462342b9659157c55e47686223f18fbe3f08f260bf97aa56b91725be9a7242990aa42b88163608ada19588fd0bfcfc23ef8fc65b490063f48ada60e8d8239290fe17482fe30a4623157862222b876647690ae2274767476965a41a87660e3880122bd1da5b48fd22b6983a58590aa1b646234768c8607f88ae4018fd258585d21b682964298d823698daa2c8905a18848af4768c8607f889f41a87670e8954919bd1da59686da594906907fc7665354143363889100ec19622783920508c66389803a29d81fe001801619b82122408baa0e8827609c859215e803222b8f6a524949659a977224b892a2318a662978c923438cfa257899245a8ade0ce872a1df987a3ab9abe3619d0d22bc39247088ad23fc8fe37a48bf3f19c8122bc39246291aa47288ae720818e3f18ada5be8d025c748af33d8ad626390aa29595ae377890919bc38e05041ff549889e0e481423198e2600e8a766ee827602781fe19b800e2658a5e2318b5e320890a27e8d7e35d887222f89262c697720ce949613b8f6a3ab91d21df466f6ee81fe3248a765498276050803a004807e297895e264855e0e38d0633e8c822b789da0ce832a0d883a21ca839205091aa2278baa0278c66389859215e96f61df884e3b79d2619b9492525950e61a966a6af9772405987a70497ae3608d8652288ad276cade0e4889e319814229d82760e391aa00e807e29789922578baa01d809e38982960e88f6a164857a634949252394965288ede543979661a967a5dc96920c482f270497ae34b954a174886219b92023f88eae6af8c364528d8652290da22bd38622583b200884d5157c38e34341ff549803a29d89da157414300e8a76065814233a89da07f8a3d157c9e200441ff29d8c760508cea35791f607f80320e292f907fc14229d8c7633a8d5e47d89da0658c660e4833a07f8a4a157821622b827e296c5ae13b4a4b29d8c760508cea355819600e82126f98a662d48ad907fc19631d833a0ca87060018a760508cea35589da417803a22783922b38ad22bf830a73f8212700899229984ee4c78909050c1425319b76065803a29d89da07f8a3f54980126ee89e301f8a6507fc1fe27694c60658c6629d8392157821622b93e609f48af31d948200c96ea73f455f2768c76065803a29d827229880325ba41ff29d8c763558d5e276946a065803a22782124be8a6601f8b522f680120a491120ce414331d819600e8a760e4814208492264be8a5a09d89da2998d5e355807e57e801248680322148339050c19600e8a76050952607f8a4a28f8cd107fc14208281fe5498c76065803a2278a760e48d561578a5673f8b523699482012890a09f94760ce455f29d8c763558d5e05082161f283923b7952600581fe06b91920658c6626389925ba95fa00c921a09f85922788eae5298d86681414331d819600e8a7609c81422768a6229996ea01f8032))) (q (q (ReplayFast.packedGroup 6 0x1f2900a3a481be148851e6a483fa35c8e0e0ef8dba4cc8e966ec94924d5816a222874e5788d9e43989d112dc7b631d83221f2900a06f85220fe8d723839b361ab843b3cb9af90c8d1f60c8424b0428e261d9830a31d84b63598d5e27d8cd62c182490c2ce263388dba0228cd101cc1e601c8ab22a78aaa3b8830a16785920368e2636e94a652394965a092625d6977232f8cb64b68aca2e784394b6c7b641192da1a0975d1edc7b657352db114844e0ed83b20fc98661ed975d411c6964f44cb72588cb62874ce33898dba5259772523975a52992625a080da3b881e61ab8bb26c994da5ba8aa637a9046617430b01c8ab23b88aaa2a781e60c28b5e0368e261d98dba5299496022968249897724fb86ae2ec8aa637a8ce2619815a1ed93e92d7cab22aa8a9e63e8b2f2cb86ca3cb89166354b2f3318ee20798bb238792da02c9c510c2c0722ac8ee22aa8a9e0798776064826e08e830a63e8cc61f2832a387919e289920e35483323d582e6529948e52592ba5d6917a0d2890e28782c22588b71289c776642970256a86be150871231b88b70a683250cac6ca3cb886d0c2c23a06487760c28f2e4fb990a1c386c20f9430b0648776021990a5c085421918c561b585ca180832604d8309021cab24838a2647d407301c8592064827d01cc8b601c80860ca814e0658b2e0c781e63888dba524986a2d7920e47d98be40a87ca1a64b5f3888dba525917a523975a1ab81e62d78d5e359930a32495922438bde33594c64ff50770ed99992cbd80e01581960538bb238a8b2e0c7504721d986641d9a6d338c6ae52494a661a968249896ea536845257983b25c087966194b2f03681e63b887667138dba524948e52595e25d69772404892e30b89b63578c92287432b01c88b602186ae079827e16a8ee2388832a2ec80da7138b2e36e94a65259682498977245e9b265368aa6114844e6f1892e3a583b614787b6658975e412904652e91b62bc8fb92cbce2202297511d9d18a47d808a522432b01c88b6021827e16a8e223b881e60ca918a48391f60a18cc61f2970a54d94a652394961d981de5a092625d6917a3f98f7e1478a221a6847a2cb80c66c9432b2d78d5e35995922f08c1a0cc832a0cf82992d7dcb22ed9c9e35848b7061823a09c40873cb807202185aa22d8bce3598d6272c8b5e58848b722d8cd34bd9cb23158ce251948b738984b736e808b1f28e260368ee207994a6525968249897723df900a3a4852214781be11e9b361a5999a3a588820b7892d021cf2e01c81e64fb827a09f8efa1f2814e603808a588831e0218e2636e886e63594921ca919261a9ad6692973240a999d021cf2e0c7827a09f980e0229622015819605393ee1f28efa64c8072079867255286c2594871253e8c2e72c8c6e22d8b2633480da404932a4f883fa0fc8e6a5a09262602845212d851d01cc59e09e827e603808601c859e09f980e01598fa1f28efa33181e6505831e4678f621d994a65238fea3f98fee498975a14899a27065417167827e6038056065819263e831e4b6cbb21f28efa33181e64678e1e3d887665cc94a652394963f98fee10492625d6967a45e92da3df81be287915650593524cd8962622869e57c54fb35799be63c541b69480da5d7892e21d8ac932fccbe5f2539f3b58dca5cc4e3316793c9289c1e61f28eda33191b638881de5cc8f6a0fe83f2529948e498975a59e851e2888a1e6ce9c964558e3204984964bf939e170923a50688de0ee8882515488f21e9aed1a6d1b63888ede3d694a64989492147852240281be0fd999a3a5888a6bb42873888eda46d8f5a52494a652394965d6967a45e926233187ca0798e926a89b3a725915654d851e4028fe6421982a11e828628997da5e88b2e2239aed0a1c47a6a49d3263793c217092661d1869a0a185f54ffc1e63318e223b7919e1f281de3d99732529948e0fe92625d6967a14781be3df8a1e725915611e8bf64ff4b932e48c3e34b53ff388909e53e923a50692663e8888e4ff41d30749a92691844520dc6da3688835397ce5e29541bf11f8ece14741b306f81b256e59d31df920221859cf11c9cd966bdb9e1a1598f338962d662ce2636e52731ee93413b4c5861e598d220f851e0f58ddd07cc00249395ba49c8d725608ed207c597b5dc985d659c0c200a892d649d5ba3a592ce3fb83ce3659039598cd2e3b6966162dc02a62d58e32ba9ca1589cc365898d2d62dc15e135501b4069b69624c1c202a82453baceea6bc512f048912d622ce32427587b4e68ba5618cfe623858530738245610cf2e21a49132448a9e355581b25789f9604d5e259a89d243a8f9622457ff666844d5fdc22e3c889055ebc96225a95b534ccec23b78d315dbc5b200b574b5ba998d3f2d21e7404c6b00282312c7c79621298d21fb86163b797421164aa73889901016d94e31a922633c8cda483877e2c7805a17387da0bc97020cb82922c18d6627c8f8a13c826600b988a2a981a9016c77e6538c6a) (ReplayFast.packedGroup 6 0x7469bf627445f7411845241d844d16fc1ba4048c3a58143bb165817d030d9526dc8bb672c40ab3bc8be65f08dfa23393b649994fe4f0898626f89b602a89264ef93ae49792425a0967a50094e603098520ee840f07182450eed3b64b891a65eb840e1a99cc6114903e28183ba718982a45240c34698be616f87a619f914e40f90d262240ab02a80c25eb455f00282990b4ce22732411704581d20e382d10d1c16a05695b90bec86263396f50b4c2d24f285aa04581d20628a8208482fa157889e74e86b655282f20de97e633e80e223b9c050bed31e08482d24f285aa04581d200e8a824708c460d180e223b827205386fa52485f65788b760be46fb3d88ec270345f752494a257896922738d2e2578c010d1c03a31185aa470857a60380120bb869a3b783463d894a25a485f634b469b1fd861f343821d0d1c2ee603803a16a91c2084857a3b78f62523967a0d185f7324965651787e620e82be32383310d1cb760d1879620e8842634915a0c98fe218743475e597e619a86b65af42d34f285aa04581d200e857a462917e21288524808ede3118f6252494a257896920e382124c782d234b8b760be980e00482ee08783320c98b1233e42fb2a0803a03888ee09c894a05398590b4d31e0848a8200e8c920be9655074cf2e4fd411700e818a4f285aa15e8e321ab8e2204593f6722918a47d8ede5c29492529948e525986a5a0926259e917a20787ca0d181d206b8f7e148851e402869a0fd847a6a49b266948f9e1d182d217d41d31f28ede4fd918a388803a2a08272217814e6039bae40a98be0158b761a6904a3fb81d10d1c7ca3b78e2202788b2114844e5368aa604383b60fd9a926199b3a0d186f9217d5922a08272255980e72c88ee305894a0ed8872515481f4f293f62128a8200e8212489931e0be871d045ca8200e838e084931e04587f634396c20bec21e0bd801223b8e55045c18a38c93ca15e85aa00e838e0848e224728bae1ab8f6a525917a412904e5289692523967a52992625a0949259a95e261a8a823b794523f9811634b95322078ade3e68af227489c6053895e09c89b222c983a0be8ad9207d13a4508c9a3fb95e200e9afe50193c62078d6e3e98d924d089d22718f7e0448989207d27a5f0839611f8e3e145912e0fd81ed045cfe63fb8c3e30c8c4634796ba4ed94aa0458fba5f083ae17a9939045c6ae35b83b63e99b66111934202b80c604587b71ee86eb1ba91551d9c6663788435062c592062474f39396191c3c0f60f7846d185d17e21744b73e4906d0d2c7e2152864a21a418b3f68a82502818a22c952609e430b23b82bd0b9d6f645f886255286c20bc83320c997e62c480060a642c35e391c23118d2e32993ed050cee20b094064ed938a05089667479b65050c9ce271816a05042c32589d1a28789c6044816a0788d8e5d5428753094ce4e9828625892310a1ca1e2848dc207888dd04fc93616d9c6104ed4a25a4948e59e975a0658f262a5813a30b8c8234b8b762eb813e5c1827222c80e20bb824a1e587f620e884221297660c98fe2449906d092d7065f982b235f413f2a580ee228827225281ae67c413b2a58196523975a52992b604d827206b970628788a260641373c9819602788b203b8f120bb82824498332213883a0cf96f62148d7e0a6829e19a8b0641b86ae2eb82e1022d3f252840870658a9609f40730e3831e01c813e021859209a825e0928072021826a164813e0a18ee202781e627d94a65239682498967a4b68e2237d8e0e334958a10e8cc61f291924029cb20e59aa22c994ca3ff408704f82863b88072027808622c8aaa03b9b8e043817204d813a02282c20cc832631b829a17285c6180868621b881e47d42c31df82c21ab8e2246d894e3d683f6529924e5a08aa50b0d6f63cb99322f386b6643413f0a18ee201c809e079859e03798fa03a96a603d980e331813e043859e1dd8a260ca83e64628bb2387902256f8a9e234924e3d5887e65e94950a1cee201c81e612d828603798fa03a96a603d980e33187ca0c28776289832a462920e2ec8e1e0f990222a78d520cc8f560b994a652394964ae975a45e834a32d890e0b094c50f9c13604e83320c9961a31b83d60a6430b01c828603d84b663e80de60396a603a813f2d7827604f8b2e31d89fa2c288a90a1c4b601c808622c8aaa03b9b8e05c813604e808a0c28c760c8843a0cc82861df430b12d807202180ee22c81722aa9b8e04d813a022810e3b8809e079888a52494a661a968249887b61d387664fb408b1dd83e60c98616586408701c810a0c28a9e098808a1dd870e021990a5c085421918c561b585ca1809ccd1c3c7763cb93ee642870e1b0961a00d83e5022ce263388dba02293ed0c2c072042995e09d81920c2819512dc59e12d94a666289f701c826a167888b3b88dba3d88e22334919256244b701c825e09a85921678ee202781e639a968249887b609288b204384b61d38cd21d9c6ae38893e91d3c1e63b887b6)) (q (ReplayFast.packedGroup 6 0x1ad8fd2217872a589980a0088e9613183b63358c4268a4cd75289692524966a34b90f2324965d1c0c39238980da149839e4708f6a52996822e3803a52597726cc94a25a4948e59e8ee20248ca61c09b3a34b90466a74b8f0fc98e51c0c39247085260e78e263da94a25a4809200e8ca634b8c2e523967a5d694a64988ee206580da16487760cc833a0bc954a2168b8e07684fd149c39e065803a0e491c202480da389857a083827609b810a14986ae0d292221c0964e52994965a0977245e844e2a9892e5b79b321da8b9a412863e50b47031fb9cbe1dd87021b5860227b83391c0c7ee193864a0df916262a434b08387ee15e817e5c085465bd864a0d286123968701149c7ee47080920368e264fb8ca6334916a59394a652594a25a097725a4892a34b8c36310852638b985613a87020cc4cd31fb9cbe55286b632fc2f25f388b92c6c1a60cc833a0bd89ae27e8ea22c692e932dcf2e57f48eb57c88950a4ca6e00e89fa23a889a2288dd60e1829132bc7821d34c6745d965228f4af70098af64fe4c5b0fd80ae1134c2b3b78ee233d90aa34c4c1719c86ae45f88612a8cbce3cb8c762a48d65070c39e0708f6107ccf2e41741c33b88ede47d964e4fd41b35608ece06c81b607081f1269c7a219d8831197d10a44691fe19798ba5858fd259190691a5d2923f487ea596466f1678869197c77e446910a19b8bba58b95fa1ca91fe46b87ae3d894a64df88320e6838a2a896160bd92fa3368a8a30a8e4a2699a7e002866a1978d7d19bcee23b78bba58b8cea57e90aa19b86964149d151a5d1da41a8f8256b466f416906219b45e367b846d177da6600445db3319d2114bd7b672c42c31a385de17885da17586721a7869630598d214b82362658c4647090fa546969234b8c920e7859e4fb82c22169656084821e0c596a609b452f6348f2e21a932e3f285721678166135931a61a93164a394925459c6e05998d23cb8cf23168c2e3568eb6554852d316d0f641f991a5964c171a5869e17586720e38f2e30598ae15c8869305c31e19c869e0e38f2e1a58386167886a17596fa30591923b796726b74c1730b8c460e18f2e4ec80722a299d5300c87a3674b2b2328b2a24a4bff16a8bef58e923e4a449830329b950bacac23ee94aa4d3830e4cc909626082ea2ff4baf31996b12eacad258d83792e5c19609c4b7f064966609b8b5f0bb88b12cbc1626e94b0b3b28f612a0c68e19e975d16ec5ba35b8eca4248fb63d8966e43b4a273b8851d1f4d3364d887d1137d6e24da841e137854927dc7321cf975d265c3a2024498757889ce2718986578966a2718d9243a4987058889125bc7326ea494b10889091d4d3321d448f73b394f2423896e59048c33248cae5da422b158822a107846a118959e0f7849e27f855122ac0f6256488b05a99a5215c1222fb95b50a4d18233e9745050ce9e3cd409700381f65f940932eb809655286b61b08baa5bd809245f885648088460e78116050838e0bc8f263239b7a5a541430e382f222a98f1024c39e2eb80961b0838e634993255282f21ad96f62ea8b7605098f20cb83320a48b1a603825e0998d7e0248949050c8c26fe8bae0ae8baa0458ee202586c20e398d264c859255282f21ad86ca19c8b962df8c2e22291c23d89492529948e57896825d6825232096960b68c9205042532b596d23238d0a5968a960de90ba07d82526c7488b42b983a2228d0a59648c36fe8bae0ae8baa0458ee202586c20e398d264c859255282f21ad96f61b286722e58b7e46a965622a98f230b8f6252494a6523813a57896825d682da05048ab2b38ad258d9695222d0565b48655217c38e1c3c7f621842871fd8d0e55940972eb8b760e3809648098826349d39025c70e6fe91c20a1838e0258baa2e58b7e2eb8b761d98ca63b68f62528949252993de4fc986a59a96820e7813a31182da0b781421fb820e15e868621688aa189872a15290f243e84724d185f2131476745f87f60be470f2ea839e04542870259bfa1c38baa2e58b7e2eb8b760e3839e34a8d22164818a06487764fb8f263b6885a3d88796634885e529948e3f892625d690720a1861a751961a11c85151c3c38e185c7ee72f40970258baa22243eb161870e03d846e11a83d60f6842262b8f527378d81025cb762eb8baa0fa861616189f60f683de261839e03d846a37886661d98f4a0258ace23d89522308a95261c3ea27d83de0f58b762eb8baa26185865af90724808fde2b38b16265846a379895127dcbae2ea83ea1619462265c39e03d4617161917e18596be1fc96fa40183d63af49870fa8baa0e7818924dc5861e598d20f5961a11784720fb9a7a3d843eb2ea83ea222c5720e3839e1fb80f666b43eb6fe83ea4708baa2eb8b760e3888a3b88f62524966a0e78d26348859e03d846e11a88aa634885e186899522ac68621686661ca8c59227c7f645f8869222cbaa0e78e31217c7961fd8ede71243eb2eb8b7653883ea0e7859d207dbd646046fb) (ReplayFast.packedGroup 5 0xae452721a875e552448f0a983920d9c38600b42a70368392389836616e91b62ec86ae0a9803a3da8ee252494a652598725a0977245e8b8e5ba985e6cc9a52413802a5279a2e684908e25e938638f848e4cc42a70e185ba1ab8bb20e491b60d980da38981c20a994a652592425a0977245e96ea2a98c5a627892a1da904a2e688962d093864e0830e1f388e10a9c52616e86ae2ec839246d83660368e2631d81a61dd81c20ce94a652582824ad96825dc917a0b88b8e316845224a9a521da8b460a999664ac45bb0d985263cb85ba00e80724be45bb14983920d985ba16c83863cb995916ec38614984b73cb8c7606987760cc82f60bc95fa5528d5a0d888610d9c526036839238984b646d8bb21ab836600e885e0b494a652596825dc917a2a9844e6178a026f1876a4128b9a16e8895217c57a00e8a9e066827e09d810a5208c7627e8e7e55f8ad62b48c122f6891112dc5263cb82ba0d9c3860d986ae2ec839246d80da38984b60b494a652596825dc917a1138aa624b892a1da904a2e68a02225806a16ec63e14ad3864b5841512dc36614985660e486ae2ec87ee0368e2631d81a61dd9cbe05f833a18091f60a086d6189864e12d988e52994964ad96825dc82e21139bc66cc96de4ab44b748985290d9c5260e483664648cf23cb87ee31d94423568eb657e853a0889b0225f97a90d9c4b60e4852632d8f2e4be8c4e1fb80da389964e52494a6525986a59a92424ad96825dc904624b892a6f19b3231d87021ca96f662d86261f395ba52d83664d085ba4248aea43c47cf05481ba09147032188672552844e1b782f218e832e0a082e112dc3921498f2e5e48b7612d919233c8db512dcb9e2e18b760e4852632d8f2e31387ee0368e265939492529948e59a968259e904631d94423568c9233c8eda1c0872a5bd884e189934645290ee3f884b51c0c52631383922dd8f2e4be8c763568cf23b68c920368e2659394a65a082de11483b2113948e59e92422e78b86218954a1b782f20cc814e060824601581ba4939a922b2863218f908645745270e3839247080920368e260e7803a1498f6a3b89496528977245e969224b9b321c086ae61c904e00a949e30d8c9634b47030e48e2603685260e791c23da94a65a08b8e00e8092525977224a88ce6cc9bc624b92623b881961c087f645f93ee164904631096f60b98c1621781ae5c18d8e55280161b787ce6194c430e793ee164917e5289692524966a61a83924708092))))) (q (ReplayFast.packedGroup 3 0x1c0803a3b8848e1ab8bb20368e2661c948a52994965a0977245e985e4138d8e00a86211c0c2a60e4802e0e7920e1c087f63a985b21d7c77e5c047030e4848e1ab8bb20a980da389919e3b7987274994a652596825dc917a62799664138d8e188c5f216ecaf2671448f123875e00e80720a9920216e87f60639c82550862221890261a54623480954a415862116ec75e0a992024be809216e848e0e4803a3b880da38991aa749819652994964ad96825dc8c8a1df83324119b320bd82f21c0972e3f198d11d7c39212382a648085ba16c83862fb45bb0a98ea5123c2a6480848e) (ReplayFast.packedGroup 2 0x188d1e6705448f29c8ced0a9c48e1c082a6217920e00e8c722a78d5e1888d662d38bda66f8ea639d8e9a360807215e87f23cd886a12c970217e86d5217c38e18847030e1862312382a60e4870218891ca4678c722a79259188c2a60e4802e)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,52750191620),(9,37062207509),(11,8536398519326),(14,20486160),(17,3320853202699618856),(19,29392940),(22,7854649092619276),(27,3810678359985038564359),(28,5437440933392),(33,12112901476368),(34,189263),(36,25473600),(37,6697558347627536),(42,21140828491310070397572968685743907338),(48,17620128534558),(55,18423238672),(56,18423255056),(57,18423255080),(58,18422714384),(59,18422730768),(60,18422730792),(61,18406723600),(62,18692198929),(63,14655665782828),(64,9432588128809),(65,18406986257),(66,18692215337),(69,10487889936),(76,120657509605342064259488808975376),(77,678038644962468332988283920),(78,234040258489755140096018130156560),(79,49222403923738308582064257254838524457),(80,16440898903084),(92,37033488),(93,18961160208),(94,18959865872),(95,17617733582892),(96,37030988),(97,37030416),(98,5369799661584),(99,14654192545868),(100,36984848),(101,37001232),(102,18944645136),(103,37030444),(104,37030476),(105,37001260),(106,4970497489263121),(108,2039539375133695492),(111,5444331545227450894),(112,6633810025019888145),(114,600858610632543642589192),(116,8259242594368),(119,605507136094756843830791),(124,4228731939880990),(125,19229588496),(126,14312453722128),(127,9023996384050300),(128,19228539920),(129,19228548112),(130,19228564496),(131,19205209104),(132,19213597712),(133,19213605904),(134,19229596702),(135,15281261681694),(136,19228548126),(137,19228564510),(138,2454716344339814440),(139,19213605918),(140,5040866502401553),(141,31514688),(142,9844756864543),(143,4547390194596881),(146,3879791311054715920),(147,23794096656),(148,42607150973576927776500669968206019600),(149,28089061904),(150,28097977872),(151,23793570320),(152,28088537616),(153,28097976848),(154,28097974800),(155,12113723592720),(156,14312746848272),(157,14317310777360),(158,14317310775312),(159,14317310251024),(161,4619963021185810462),(164,4313195705771006024),(169,10219716649),(170,24601497118),(171,28896464414),(172,28904861214),(173,13378874288944700),(174,17608308972560),(176,16797430325),(180,25305576432169),(185,1755724313349639405598),(186,135404886476614556227601487753120772),(187,40703518),(188,49100318),(189,57488926),(190,4619298924228309056),(191,8707406007171192),(192,25139418654),(193,29434385950),(194,7543155270130760),(195,52213320708),(199,29392927),(200,8671558930496),(202,6626772711931944),(207,49637952),(208,7327980607000592),(209,27841734646278),(210,9016691144539152),(211,9773223270416),(212,25676295710),(213,7825802765856864),(214,25676291614),(215,29971258910),(216,29980702238),(217,8536398519313),(218,192293),(219,54362641417),(220,15276432759838),(221,2050927599692047211550),(222,15281265646622),(223,15281264598046),(224,2125382308102048095774),(228,57420),(229,1896456403092398052495886),(233,3885331717703725763606),(238,17617716805676),(239,10421734533779976),(245,24336685096),(246,22180812840),(247,30779136040),(248,30783392296),(249,889430793252348438272040),(250,3317187004767162384),(257,501037493705658623043410877991),(259,9575580331675655),(262,2977377303622342696),(263,22449773608),(264,31048096808),(265,2208553940563670404648),(266,2309826404687550472),(267,25305980658255),(268,36375628804),(269,15829951122479),(270,7754871642034240),(274,274679513880833575473102918536200),(277,24873603624),(278,6486041415454760),(279,12668049639464),(280,12116951109672),(281,12666706923560),(282,12668049625128),(283,12668049100840),(290,7081562150051515396),(291,7755418171906078),(295,25143565356),(296,22987693100),(297,31586016300),(298,16105366950957),(299,16105366950959),(300,4295567516517817389),(301,4228731937773598),(310,6027943662344232),(311,1755616227016544636944),(312,44911148),(313,49632812),(314,31451854381),(315,49635884),(316,46471724),(317,4294758820199579726),(318,43325996),(319,374320590958178968101763169294),(320,8425176186527279),(329,4618384060760256576),(330,11441937575333382),(331,4619476632795148384),(332,4620356246004889720),(333,32128197166),(334,32124509742),(335,32122949166),(336,29578064524),(337,9019852240469008),(338,6697148185386030),(339,8386960924691502),(340,8385998045649966),(341,8386960924679214),(342,4620498492219506718),(343,28501420683),(344,23768619048),(345,23773338668),(346,23768619024),(347,17620132715564),(348,23773338664),(349,23768616976),(350,23773338640),(351,23785930798),(352,23785921552),(353,23773337640),(354,23768092688),(355,600895683631225670734854),(356,23773337616),(357,23785930796),(358,23785920528),(359,23773335568),(360,23785930792),(361,23785918480),(362,23785930768),(363,6235407897090601),(364,6235405480645137),(366,2237908868876494852),(367,411298731351203508149523585030),(368,53299670068),(374,6021285087187328543),(375,3320851276808869928),(376,4149798112255303208),(381,1398800031907314767516168),(386,9022345489989704),(388,8386960923630638),(389,12652985735198),(391,13075389914142),(392,7755422209458206),(395,122100262087413861966159301034906628),(398,3029848718851095),(400,7588538510198198806),(405,9024411929242748),(407,3915782860233293871),(411,9020280668180496),(417,13081444442176),(421,2365694664997721927744),(422,9568939180062),(428,24878284840),(429,24878313536),(430,24878313512),(431,24877760552),(432,24877789248),(433,24877789224),(434,24861769768),(435,12737578041897),(436,15280859012126),(437,12737578070569),(438,9024411930818684),(442,3525638437074768525883),(445,63246260265947127541817227288064822276),(446,411238337126320442045938800644),(451,9020143245492254),(453,15143566907422),(455,6695632580418590),(457,2199114396019163986040),(467,8281270367885356),(468,4367061825906732),(469,6590766382079020),(470,49641024),(471,17617733613632),(472,1803272466922474500),(473,7612485697830942),(474,3470298135241756274729),(475,4619371079962524792),(476,25414662208),(477,49578028),(478,25399689260),(479,49608768),(480,49637932),(481,25414662188),(482,49638012),(483,49608748),(484,6662652339454509),(490,4620496902260293167),(493,3525638437074768262703),(499,9575584091084296),(500,2272034820627389470),(501,29172509316),(502,25684639774),(503,25684671552),(504,25683591214),(505,25683591198),(506,25683622976),(507,25652386846),(508,25668649006),(509,25668648990),(510,25684630558),(511,25682836526),(512,25684671518),(513,25683581982),(514,608039939826680365555171374),(515,25683622942),(516,25668639774),(517,6733021336329759),(518,6733021352591919),(519,3898442053112598558),(520,34523365433),(525,4620497255007844473),(526,25685221952),(527,34544122432),(528,25684173376),(529,34544120384),(530,34544116288),(531,25415737920),(532,34543592000),(533,1714399496906738692),(534,13081981837376),(536,17617736790080),(537,17609114277928),(538,17617735737408),(539,17617467301952),(546,10560611091239429),(547,3848402203442170583593),(550,28640057416),(551,6486036035174430),(552,26475796552),(553,30791797320),(554,7614144347918352),(555,1211180437427979695725101),(556,18557997072),(557,7472030344091780),(558,3429327311327484972),(559,12455169290316),(560,1922107267758424374862),(566,3031225658512388),(569,28909018184),(570,238719715492058838638469909344260),(571,26744757320),(572,31060758088),(573,1182847403730360622634),(574,5336244878487343624),(575,9021509580406862),(576,590859471362821655138435117),(577,4293630996131109918),(578,60356652),(579,6020580300234710542),(581,16806877741),(588,29177514568),(589,121293810596197116242337092096030),(590,29177483848),(591,1040944461159858513942600),(592,29180105288),(593,13308367836050475),(594,11492807694376),(595,2310108098312031240),(596,14870033535048),(597,7614617337502792),(598,14871375712328),(603,27779462887990),(607,64827014),(608,11547632702099973),(609,517004985931146165622757953553),(611,29446937676),(612,31594421324),(613,49753),(614,29446968908),(615,29446968910),(616,31594452558),(617,5769115597495098921),(618,16109670306893),(619,16109670306895),(620,3880427929346805790),(629,54892108),(630,4005858846571035678),(631,7236730462519481417),(632,1050084190444613481553438),(633,27777863045705),(634,14362246632987179),(635,58040908),(636,54860364),(637,28123060271670),(638,7754882674137164),(639,32137845806),(640,11547563981557256),(649,5444329621082100750),(650,9843960503838),(651,32132898382),(652,7825251402845774),(653,4295251392805769256),(654,4634177162435396140),(655,4512199757711079544),(656,10633249059003911),(657,8422764707355678),(658,6633775671866593833),(659,1913121927165660678),(660,12666431098919),(661,8389164251319374),(662,6662024855838249),(663,8388201372261454),(664,8389164251290702),(665,8389164250242126),(666,8389163444935758),(667,28071991368),(668,28076710988),(669,4935172998846480),(670,28076710984),(671,17880357960),(672,54912119865),(673,28080914510),(674,28076710928),(675,28080905232),(676,28076709960),(677,28071464976),(678,296424825553621334177631731742),(679,28076709904),(680,8259242070080),(681,2732301844817048244229),(682,28076707856),(683,28080902160),(684,28080914448),(685,7361312107305545),(686,7361309690860049),(690,54784470100),(701,6196313745429),(703,17607238899728),(706,25305976985167),(707,25414893612),(710,566818126058829243692111902),(711,191733853904514244860888523750414),(714,5912388425855308296),(715,27841727306246),(719,3525638437832836807703),(722,7588219999863213078),(727,10669925612560),(728,2365604524491586715678),(729,9022346555857950),(731,9024408701187196),(732,909717852884321555477729848),(735,2032317386957446462480),(739,10421728358191624),(740,6345580203065518669),(741,14312745768976),(742,3470298135242158150200),(745,473682741978965156495147957295),(746,1012554433741839483051550),(747,4620285865568038956),(749,29181657160),(750,29181669472),(751,29316411464),(752,29181132872),(753,29181145184),(754,9021861231915080),(755,29156753480),(756,12733923741726),(757,923852951184507168772),(758,14940904682057),(763,9019310557134878),(767,4616057141952789520),(768,7516092726018085412),(778,4619404469288099375),(787,8259242596416),(788,29719591008),(789,58046048),(790,10421728492409351),(791,58046028),(792,58046076),(793,620152884616830875046836344),(794,5040591490276881),(795,58042976),(797,57983052),(798,57997408),(799,7330462823365648),(800,58043468),(801,58043004),(802,57997388),(803,15215893987917),(810,4620357742240767552),(811,8280789331548204),(813,8259238911020),(815,1755815795193099606046),(820,3175538573444667422),(822,29988012062),(823,7825241198870604),(825,29986963486),(826,29963632718),(828,29963632670),(831,7717767700085790),(832,3753197047171799056),(833,29986954270),(835,29963623454),(836,17617435778088),(837,25323286598208),(838,6625261406921229),(845,29988594272),(846,7327705724375056),(847,29987545696),(848,34552525408),(849,34552521312),(850,29719110240),(851,34552001120),(852,34551997024),(853,15285308465248),(854,17622040162400),(855,17622040158304),(856,17622039109728),(857,17621770674272),(860,54788672612),(867,10421524081168904),(873,7614134965288990),(875,4618418832814397992),(878,25303961345583),(883,7588221101526518822),(887,6626778629036075),(890,5912282390358938120),(908,5369799659536),(909,7825240923084864),(911,14680281729242154),(917,2051523063031773305933),(919,4530004085365115982),(922,221997),(923,1930232716704848182032444),(924,60350508),(925,61667404),(926,33750070911),(927,61642796),(928,9021516560785454),(929,8674785400848),(930,60088364),(931,10421729698793480),(932,5444224067965833735),(933,974610342727126020),(935,60094508),(938,16110992024141),(939,16110992024109),(940,16110988859949),(941,2365190191541578154014),(942,5912387943743623175),(948,374480183000720914548827110414),(954,978617179869389265484938287),(959,2273726975477586990),(960,32139705456),(961,15280861904926),(962,7578266621243488),(963,8810893244166240),(964,15138185559056),(965,32138649646),(966,9021516561309774),(967,32111124526),(968,32107437102),(969,12104847342608),(970,32139705390),(971,34525462592),(972,4239587387498847784),(973,32137870382),(974,2318459291908639841836),(975,32111107118),(976,8425176190214735),(977,8425176190214703),(979,16454858350127),(980,19227761680),(987,53849148516),(988,6849983639571450428),(989,34556715632),(990,34556699248),(991,5444824332192471566),(993,2364936437035677290540),(994,54878832),(995,17624184479856),(1007,32943437944),(1008,32939243640),(1009,32930855032),(1010,6697690138181672),(1011,8670009726398536),(1012,33199815800),(1013,11548802676983816),(1014,12113438871568),(1015,16866929109117),(1022,7156192815390700628),(1025,33212398712),(1026,5444824331655598606),(1027,33208233592),(1028,3063819872193850120198),(1029,7719003027971148),(1030,4620074698266935326),(1031,6625950615230480),(1032,14312721633296),(1034,10563908686598668),(1035,9022482927628873),(1036,1568768260942733755026436),(1041,10421728089231880),(1045,33216098936),(1049,932877741730191120392),(1050,17625267662968),(1051,9024137051861112),(1052,16937797120120),(1054,7612630923016312),(1065,33750318204),(1066,33746123900),(1067,33737735292),(1068,898995844314880080894480),(1069,28050321615941),(1071,6782042823087665208),(1072,9845830342672),(1073,17280052851837),(1074,17280052851839),(1075,3879758118471909440),(1079,9021516561309740),(1080,12111571877928),(1087,5848312833924126),(1088,33753497214),(1089,65911420),(1091,67484284),(1092,67467900),(1093,17615841427496),(1095,58030716),(1096,2309849959326625101944),(1097,64301700),(1098,3736566273453140),(1099,5444223793087928843),(1100,1840993006346082891),(1112,34556722814),(1113,34556706430),(1115,1875612361652705285),(1116,14800224295966),(1117,9024412203973758),(1118,215929),(1119,34527047744),(1120,19227778078),(1121,8813030015597694),(1125,13378805569992252),(1141,808082850404388673848381966),(1142,34527049848),(1143,34527049824),(1144,34527049792),(1145,34527047776),(1146,14310325665822),(1147,34527043680),(1148,34527043648),(1149,34527035456),(1150,6200986838286414),(1151,34526523488),(1152,34526523456),(1153,34526519392),(1154,34526519360),(1155,34526511168),(1156,34525470816),(1157,34525470784),(1158,9051127809368641),(1159,34523365440),(1160,9051127809368673),(1161,29955759134),(1162,960891118021728278536),(1163,52259744820),(1164,52771204180),(1165,1016267061891960412168),(1166,53287062532),(1168,221969),(1169,3736566252440580),(1170,207637),(1171,54897675268),(1172,209703),(1173,307658572059995447152375862),(1174,7754872447336478),(1175,217929),(1176,221999),(1177,53308075092),(1178,7825664521592928),(1180,14223222167332911),(1186,566666807201939366027745310),(1188,25414924352),(1191,6592138632527902),(1192,192277),(1193,300367044032324946204569094),(1194,1624327501544697350),(1197,221977),(1200,201509),(1201,203557),(1202,205605),(1204,209701),(1207,205607),(1209,2309826414770423820),(1212,215849),(1213,15146235261024),(1214,9015458496789520),(1217,209707),(1219,960313529166191400968),(1224,4294758819252182046),(1226,520420662673761623350280),(1227,17600787533854),(1228,52225928244),(1229,52762799156),(1230,7444423326425715222),(1231,53702323252),(1232,54239194164),(1233,2292235121275726900),(1234,7642403933417935898),(1235,52238535780),(1236,52775406692),(1238,42562251828),(1241,124177943911740474885187113502641156),(1247,222017),(1250,205637),(1251,207685),(1253,201589),(1255,1182630914011331845646),(1256,205639),(1257,207687),(1260,34376539176),(1261,54381816916),(1262,317508567655029874993927872590),(1266,23642804240),(1270,29316459669),(1273,12956593109128808),(1274,716256451833788205646484488),(1275,23655411776),(1277,34384944200),(1280,7444105913450662950),(1281,53710728276),(1282,7330462699116560),(1283,14539544240886826),(1284,14961756705952810),(1286,62580239172164981516370777405678709801),(1287,207711),(1290,3951851179678953568),(1296,12110759231534),(1297,31037121069),(1299,3470298205610902852152),(1300,6777926182833794616),(1302,9020142155485214),(1303,15275892972574),(1306,6849948453987727420),(1307,4293630712663268382),(1308,25305037443649),(1309,7328125833992717),(1310,5335928081699066376),(1311,4295674929363328077),(1313,600876859077984407522308),(1314,6633810027039972905),(1318,217969),(1323,25323286601280),(1327,199543),(1329,1776783421872088111689784),(1333,605636461674484937817102),(1334,5336526422049313288),(1335,6795940580942199870),(1338,17600788060200),(1339,7011337445394093060),(1341,27571704615497),(1346,7755571477420165),(1347,3507173608990801164342),(1351,465775531194839373693221105718),(1352,19227761694),(1353,19227778064),(1354,217933),(1356,3508290607666374948928),(1358,1016267062166838319112),(1359,9019310542442526),(1360,29986192414),(1361,18557997096),(1362,25013055552),(1363,1182883853704749668876),(1365,7825801957392448),(1366,9022070611558478),(1367,3064000227766483325452),(1368,2165921782905219126),(1370,6202225927150093),(1371,238477076807479664748014657901112),(1372,1913121927702533642),(1373,1551944902757568103354948),(1374,2199385739962074307661),(1376,27777864353839),(1377,28080914504),(1379,193321),(1380,29316399176),(1381,3470171717241336529464),(1382,6777679135236981289),(1383,25013055528),(1384,3248795885818667054),(1385,9023101417356400),(1386,25013026856),(1387,9024412203990142),(1388,2044411414842372),(1389,3172514639907844),(1390,54360804356),(1392,10563365377169932),(1393,4241208900595522636),(1394,193353),(1396,54251801700),(1397,2770313246568736903180),(1398,10559441920611369),(1399,10562258344628748),(1400,213837),(1402,32563244),(1403,605618015142687440664632),(1404,3470298135241756283448),(1405,60356720),(1406,29316411488),(1408,14299567242256),(1409,1624327023068713990),(1410,15147717433483),(1411,2309812800223061262382),(1412,2272866012150243586144),(1413,49638524),(1414,6626779440683052),(1415,11688164568896012),(1417,3511226954482757447740),(1418,17622014145040),(1419,29718280288),(1420,6975177233030160),(1421,7861124577673807),(1422,9020142170177566),(1423,29719374944),(1424,12991431868978218),(1425,9024408968851070),(1426,7821255587954192),(1427,25305976967721),(1428,50166457),(1429,6695630567423504),(1430,9024412199779454),(1432,1182883431840591425615),(1433,15138986940432),(1434,213885),(1435,195441),(1437,7755433217146447),(1438,211839),(1439,13271666933402632),(1440,221993),(1441,2365478245306527170590),(1442,2365622361189852445280),(1443,9022345488675401),(1444,220001),(1445,4006739005900602384),(1446,9023582436874280),(1447,32111124558),(1448,4367268388039732),(1449,18557980688),(1450,211759),(1451,17624991887480),(1452,17625267679352),(1453,32137870448),(1454,52234333268),(1455,17625260322936),(1457,217873),(1458,7706256620560),(1459,2365694666793026124830),(1460,33208204408),(1461,2273198452367730718),(1462,11688576886282764),(1463,5912987110070850056),(1464,18959849488),(1465,53823933444),(1466,5336526353464054280),(1467,9019867277580318),(1468,2365622361190255098464),(1469,49638464),(1470,25682836544),(1471,24605645864),(1472,17617736785984),(1473,19227753488),(1475,4935164125789200),(1476,13387327195101244),(1477,25682795550),(1478,49638444),(1479,5444223105490508302),(1480,12956661291736105),(1481,6633810994760277545),(1482,1755617212258572344878),(1483,2365586510239123439228),(1484,1182631125185071959054),(1485,2309826410736012302),(1486,3915752013915287648),(1487,25305980658223),(1488,10637171303669262),(1489,7825251418840142),(1490,50275900176778401050421020968460228616),(1491,14399151829447732),(1492,12956592572256335),(1494,211791),(1495,54910282804),(1496,9019798558101534),(1497,3525638437626681007678),(1499,1634774616176614194193),(1500,215881),(1501,7330462295931920),(1502,191253),(1503,4113769177797909032),(1504,217935),(1505,12956660215619119),(1506,6697558347635729),(1507,6486035766738974),(1509,13077409504286),(1510,2292235123427404852),(1511,4620076008523758717),(1513,13383066587555932),(1514,9024136248130686),(1515,1552199198264003588),(1516,9024135038564472),(1518,3525638437899406705199),(1519,2292235123427421268),(1520,2292094111598031956),(1521,3525638437832841018430),(1523,6697560096447518),(1524,8247445321432080),(1525,7755421402054672),(1526,1173552184036528524806),(1527,195405),(1528,6849983639431985212),(1529,6697558348467230),(1530,3525620211571242861118),(1531,1805117620769580325054526),(1532,7330453697608720),(1533,3176523187991108638),(1534,15281265650718),(1535,716185617093220886527103496),(1536,12461891194920),(1537,15281262499358),(1538,2768851194483897029132),(1539,37030928),(1540,264706552796747359498365262895108),(1541,4293630719240207888),(1543,11407790176242180),(1544,9021516560785486),(1545,2256065174988944438),(1547,3507173608989457414198),(1548,25359772293128),(1549,12962228508082254),(1550,58043516),(1551,1913047914542535684),(1552,6697698734424128),(1553,2292234988274635866),(1554,5444822201888692753),(1555,473802808119014196749970747448),(1557,1106789374203755552349742),(1559,5912987797264041992),(1560,3009111378123564813830),(1561,1427171052375204763540484),(1562,213805),(1563,9843947896336),(1564,2309826412214768164),(1565,4294759092917386256),(1566,486197542063615797711706291247),(1567,4114614834301016648),(1568,14867732951104),(1569,16448426413097),(1570,13308230397105722),(1571,12956592572243497),(1572,9575172042659847),(1573,37030956),(1574,2253895970293460260904),(1575,11548804287596561),(1576,33733547055),(1577,2199384117898671316013),(1579,25682804782),(1580,2199385242148355480136),(1581,10560061335413253),(1583,10563909492431372),(1584,32941111450),(1585,4114897281031379528),(1586,16865857206302),(1587,9022067405814904),(1588,25682804766),(1589,17616928307264),(1590,7614489588963400),(1592,6849983639427779132),(1594,1667956259571144465848328),(1595,413738409906937774252933520396),(1596,15146788415642),(1597,29986192480),(1598,12111564537896),(1599,25305576432238),(1600,5335924987845152773),(1601,6741826462602252839),(1602,17616928276524),(1604,32939010173),(1605,29988059284),(1606,4620389226909331520),(1607,15285167402014),(1608,9019867292270622),(1609,32007851429178908934553153744808511540228),(1610,4150926215488773704),(1611,7331836697034824),(1613,9020142855974976),(1615,17621231648846),(1616,15197221976621),(1617,17620134838350),(1618,9019310005573662),(1619,29986177054),(1620,17621231648798),(1621,17620134838302),(1622,17615839854622),(1623,5040866905054751),(1624,1164291619915051061799),(1626,189261),(1627,3064000227285177473030),(1628,7330462287543312),(1629,13201160483147270),(1631,942587044373773945860),(1632,31037102637),(1633,151333),(1635,15354138523744),(1636,317508567239328239902712159277),(1637,14319993524295),(1642,15078589513792),(1644,29568342077),(1645,620133921181593966676565037),(1646,2365208205807219408926),(1647,15353065020959),(1648,1154672178847526163460),(1650,3470298205610903105591),(1651,6697147617007119),(1652,13081429209152),(1655,9845291899920),(1656,7330462831762448),(1657,63568073651977140977810310076635830796),(1658,3525638438107716549691),(1661,3525620211088994632254),(1662,122256433192225159676572125664144392),(1663,1154600016181929184260),(1664,1700276029635921198096),(1667,1913050875261915719),(1669,1839371358076144644),(1671,2291248034436639796),(1672,4294123988712968222),(1675,22280833894916),(1676,6200985751932958),(1677,28054349199958),(1680,13658419612387844),(1682,10562260358681100),(1684,3470298135242158926377),(1685,4294124475277401128),(1686,166695),(1687,14397424830795270),(1688,10559649022237196),(1690,166693),(1692,25682836510),(1693,1755725652835054410796),(1695,17625267630137),(1696,4293769796583968798),(1697,600895684864606467565609),(1698,15143554586142),(1699,6795940581481167934),(1700,1046738167531836422),(1701,3525638438107716564542),(1702,716185616300199566616563716),(1704,3525638437626680204831),(1705,5444221866658503691),(1706,465775540639608860947908942373),(1707,3525638438108794502235),(1708,7614144364712007),(1709,535930188339099210758),(1711,7516481198024580653),(1712,7755433775251486),(1713,3470297993336305258040),(1716,4149515394951437864),(1717,10562672676067852),(1718,15243637947922488),(1720,9022345482116126),(1721,14932955402270),(1722,17615825162270),(1725,14115949854084614),(1727,27848459206228),(1728,15075106159646),(1729,7826005710933534),(1730,15075102227486),(1731,725946498753393391018445828),(1732,15285156912158),(1733,730711579122877517158170116),(1734,13001024641600),(1736,27562822868484),(1737,5336526421780353544),(1738,12666699534373),(1739,5300709908083658246),(1740,11547632568406536),(1741,716175747292366560595022856),(1742,3525638438107716548143),(1744,27771408772141),(1745,1427475605134443266986500),(1746,9024411124202622),(1747,3172514641744905),(1748,12733938434078),(1749,4620357759040289822),(1750,4529861138228770895),(1751,5444223104953635342),(1752,8633313525821470),(1753,1910568090391516993049096),(1754,4620357758086578206),(1755,5912986077262533137),(1756,9022345482113054),(1760,6697973613379648),(1763,14317310742544),(1764,208026167109305403764577669221380),(1766,16940826664),(1768,3470298135242158927925),(1771,15078611009614),(1772,725719668437019327897801734),(1775,157518771098544631402550808070),(1776,1580279209741589348652104),(1777,5912387943743640071),(1778,122256433192225159676078925979610120),(1779,192373),(1780,193345),(1782,7750749005292045),(1784,14320265398856),(1785,15069466378270),(1786,15284770807904),(1787,15284771070048),(1788,7327985164106768),(1789,1804612365604391428),(1791,8536264298526),(1792,14317310774288),(1794,11689814507423756),(1796,5913587583008410640),(1797,9022346563731486),(1799,8389162893352012),(1800,1400515580583087942668292),(1801,366687035970932125503066738692),(1803,1551926455942299268943876),(1804,267204715805460676835105734660102),(1806,3970499921640200264),(1807,3320853200953956392),(1808,13799290503712262),(1813,54255711289),(1814,22076161580136),(1815,14310594101324),(1816,2237908870760015924),(1817,729963943810173768708),(1820,406301117209402751975291621382),(1821,1913121927164087814),(1822,3470297993336305250343),(1823,7751155010511373),(1824,16784496324684),(1825,2039363800371063860),(1826,8534120501312),(1827,7755433745882184),(1828,3470298205610903105063),(1829,3525638437832836807711),(1830,22844553597964),(1832,6849983639429622332),(1834,3525638438108794508862),(1835,3067999705091417315332),(1836,58043488),(1838,15078581640264),(1839,13081413442604),(1840,3736426950725159),(1841,9575446115261445),(1844,1418410221699772192149516),(1845,9024128989591672),(1848,1173552185138463405108),(1849,2772275336956434454532),(1850,16454589407821),(1851,14731241400416),(1852,4313266562281282590),(1853,8425176055996975),(1854,8424963867480104),(1855,3970288403081108556),(1857,4620357753388974110),(1860,3082645306214376037902),(1865,12956660217188905),(1866,2309826415445981272),(1867,6486523790561320),(1869,4620356242111789176),(1870,17617735710784),(1871,14311908974093),(1872,1805126880311150881569853),(1873,6741615356369719847),(1876,3898689038040734792),(1877,302813229870450939914884100),(1878,8672152123666496)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s688615,get4 s688615 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s688615 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x31d82a6489835230d821e33d85d205481a206091820aa837d054c3920a983a60e680d20e78c76464880a33b8e1e2ec8c163b78f66524986a5299242525917a5dc989e62d9262523967a24a8352489821e33d966a63888720ac9cfe06b8e4a25782463ab9abe0548d8653b9a4133dc5d60a3814e624824613584ce06d99250a3c3320ce82f60a34cef0e4880a3b791920e78c760e680d20a986ca3cb8c4e21881ce3d894a6490824605383320bd8362338d5fa356480b0e491920e7839a03483a60a987ee15c93b25108e1e2028bb21dd875a5bd96fe3459492529949661a966a4909772627892a62d98e22318ce21f39b3223496e60c394064e1908668b90ed338c22e4898a7208795c612a8549337cfd25844cd7685851531cc52220c83ee19c84590a3c2960a38ada45c801118eca8235c42b30de837e0bd82f217482aa0ac801232095090e9c3a618e82a6167803a1ca8392065871631f8a9e31c8c8a0d6c3320bb82f25a995aa09b835a2164c731ca89ee3b88092167945a46287363d8948e52594a259e917a5a48c7238792221fd885a19c95aa1ac904e41282f2439809634b96a63258c9e09b982606b863618f973131cc0921ca86ca4fb885a32987967508d2d27bc7ee244970e56a86b25a982f2025463b0e9803a1ca82a60e483a22a796021d0873a1cb99421c08b4606583320ce91ce38786aa3b6975207e82ee0a08bb252994961eb96a64ad926245e8b96513904a06b97063fb9732289801618e8e9602c82e11c5c196580858a1c5826e5a982ee27b83311c5c9d61629602065970607d83da586874e27b871612b49d71629602065820e09b96a60bb84a22758149310c3da1d544b71a2975d0e9c39a1ca82a60e484b60e78b0a46783a52c2cc761fd91f633c8c4221843a71ca839a12d880a0e4839e3058c762ec8e1e03482a63b78f66529949649092625dc892a0e9920e2a681ce2c287ce5b788d209187c205784be68585192a6ca726b843a70e484b6387839a2ec80d21ca880a3b78f66525977224a94a60e78c1631d82a62a692260e98c4330d95a92a6c7461cd92420738b0a1f388d209187c26ad43a71ca839a12d880a0e4839e30587461cd8e1e2ec80d23b78f66525977224a88c66278872523967a5299262490949261a82a64898a720d48a9a05381a206082464609322571837e3d1829e01d8db273e83aa132850a1418ba64e693a64cd9c560e94a9b0e6839e489821e31d848e1ca84b6202839230580d20a983320ce9cfe0bd8b063928ada3ab8b5a45c8daa0df801206b8032091846612f83ee146435329c922623188720e48ede0348796290835205381a20608246460932206d97465718f462578db26af8ba64e6800222093510d4ca724898c760e4833273f835a0d48e4a7078eae35d8a9930dc7da0bc8f060cc837a0208181305cc760a983924cb8586069918a47d83323b782f256a8c1324d8859202cbb20e480d20a98d12244867256a86be0bc89de0e794ae31d94a60cc832e4ad81820a0880a0a782e1277c7ee00b822e1c7837a4888d0d12dc39a034872a0a983921b2891225e8ede277839e3cb84b631d995621887966348b0a5298f62464988257e89f222f4b0b0739242498824612f8a25277c39e313497b45f870d244c7ee15c885922fc2f60cc485f3b6873227d93464cf8aca32c915654b949a2c289dd202d716088979516ecece3b58d710b4d1ce1ec897a5d442a720282d20a988be1a98392473885e30485ba2c689122a78b4516ec392217803a0a988be4738c12522949645e97723b882d21a98e260368bb261c904e61785e6365802a16e4c13217803a0b482a622f86a60e491ce38980da0e88bb22a78b465d48eda529949661c96825dc917a11396de6f1985e4139c92105802a6969a2d2d1ccf23374b2b24a904e41288ca17c99612c6cede1eb897a7494aeb4779c1518cc63218d844e563904925edada52942d3202897a217803a0a988be1a983924738e260b48f6a52994965a0937e5dc917a20c879a1eb80da2ec9b32113904a694996114ad0fa43c8bf660942d3217820e2448a9e25e803a0a988be1a983924738e260658b9609d809e15a82d252994965a0937e5dc917a1138aa620c86322ec9bc661796de413852a68b497b0a9838a21782a61d0819a1ca803a2448a9e31d83320bb8e7e2c649130e882a50adcb2a0ad96d522fc8be202c38a0a947ff3f190ae1ff880922fc2a621788be0e8870122fc2a622f885e065803a03686a20e48e262448ee252294a652394965a0937e59e97722e3844e6cc83a22a78e8631d87ae20c872a27d833253482f675195fa59d9159244c2a622f885e065803a03686a20e48e2608383a22a78e8609d8eda15a8f6661c87420ec83ae0ed94a652596824df977211388321e787a64cf92de4e29c2e23388d210548bf0e4918a47191ae47499563229c8222f8cf20bf9a725848d59217c39a0a9470347f92f9044c11a287811e04484cd046c11a04984cd) (ReplayFast.packedGroup 6 0x3b881ce022418f3b881ce28841470e1822504dc0220518a720518136063839e00e819a0e980721df8c8a07c41370e491c20e9839e00e8ee2051819a45f802201c8f261fd859e3d894a604e92b632481363208c5e5b49b6a5968e5243182f2094413706681460e7803a0e980721fd80223c981962a5917e0a981365bd884e5c18fd263388a25968bbe30789f907cd5420a9419b17383a20518e85022d7860228a19051c19a05185ce00e80720e94147173803a066814630b83a60e48ede07c91aa02484ef3299d29066c1460e88c75051c0221738a962a6843a0e280222a68bce1738a9600e83a60e481f23c98d56336994e22688aa16b819a27e8e4a13b89ae05183312a6c38e0e885ce00e8ca60e491aa0e98ede008817a167813a3d8413705e859e0088a9604d8b95173c3860e6839e07c43a70e980221738aa129cca9271749d75d68a150e9c38a0e947e34bf84990fac6ca0fa408715e80222a59b8e67780851e4c572344886a1f892911c0c7461cd9341173c38e0e9c0220e98bce07c839a173870118bc0222a48392355994e339889a5119929173c0223c9856a0838a9231d81962e59ac222c82ee3c483320a587925c585ce02541f300881f10e9c3a20e7857a05e42a745f870e30d954905ecf26008c62e00883a600e807218b82a60e9859e2758a9e07e817a03789f30818279275c38e008489f47d8865220c6721e59cbd1c5cad62b48bda6eb462f0e28021108c1962a781f90e9c38600842b727d8d710accd6a68541531b1980211b84220f88d81008c2b60a9815216780220658c8a1df8359008c2b60a9815216782b2024803a0e98392470889e3878a722758f6a27c949252594a261a966a5dc917a5a487165898a9a09b809e5a9985e6cc892a5b7810e638862e4ed88820089ad65744a9b38791c23da949259a94a25a496265259772225917a523975a529926261a8ee206b970674480162c292d24938a9a11e85b61a284c657c83cd2c2da367288ac92a6d252493847a046851a28688ce10449d70e482a6054803a0ad859e0ac889e3878a7247080920e9820e3da949252594a261a966a5dc917a5a4819627b89d65c396f602796a657596266179b3224a810e638802218b4a734889ae9227c1520ad82a616786ca227815200e83920a982b629c8ee227c859e0ac91c202483a63298a9a3d8949252394a261a975a5a49aea0448d2e30b8b0a09b80ea03796a60bb8f120cc860e20f829a0928ba92c2c1ae5c18a2200599c12a6c2a605482b61c5c7761c54a730e481331b2854645f891208387ee1678cd21d6833e04c49f305481950adc1520e982a60e482b60e88a9e1c082b22d191ce38785761eb8ede3d994a64df89931aa88310adc15200e83a60a9839247182b638783a22a782b258085763da9492529949661a937e5dc917a1a38bb21aa88961e8883257c87ae1e6933e5d792ca53489920329bc9264c3ce3a584c523ad71e74f98bd225c0b23ae47a33e78692565468f19f87a220c42b70e491c6054803a0e982a60ad8ee20e88a9e71796021eb8f6252992624df88320b782d619e868e0658c7622588ea06b8b965a982ee3c48332183879217386fe02548eb3df81be72148970e48ee23d894965dc948e59e949224a9b3224b88ce21c89fa2578e4a6af8eae3618f6e532933e202cffe422914d0d4c58a680826d0adc1520a985760e882b32a7977631f80de05e415f15c87ee1b29841054c2a60e4839a034839e31d815200b877e4838b0a4cb8a9a3b781ce0ac8e1e2ec919e3d994a65259242498977245e87ce091984a24a8d1a05788d20bd82f256e972e71590bd0acc39a0e78c76054920e0a9877e2c286ca47a929e67489f263483323f181a30bd972d054c39e31d839a03483a60a9839205487f647d8cf22c293b24cb8a9a356833e5bd81ce3b88b7643381a238791b663f8bda52494a652394962b7966a490975a5dc917a0ad87ce091989e6cc892a287815e18b8bf62f990f1068cc7633c8d5a0ac95fa6c28181054c39e0e680d20e98392464880a3b781521dd96f61898f6252494a6525986a59a9242498977245e83523878bb2627892a62d98e206887ce61288d256e9c566e89341068c33e63482a61d695aa1dd8c764898a9a21488960688316460871d225ca7223188720e491923b78f62529926252482a673f895e2649abe3ab8d8635d8daa2258f46117938629983ee53b81ae6a943530e491922028ede0e681521dd8f62523967a5d694a649096f6189833e634839e31d80d23cb8c4e07387ce091814e05782b2324994e2888ade23388d256e96e653388ca5018ffe6ab42b33568eb657e8bc66f9991e0a6808231a41530e4880a3b791920e7839a03483a633b8e1e2ec8c163d99492529949661a966a49092625dc917a627892a62d98e205487ce61288d256e830e715938623a41530e4880a0e6839e33b8c164648ede3878f66524986a0e994965dc989e62d80d22ec892a45e948e59e94a64989242)) (q (ReplayFast.packedGroup 6 0x881ca0e685a20348e1e2ec862e0598f6a52494a6525986a490977245e9892091985e24a898206d887a0c395ba49392be739847611f9c566b18d7118bc0220e68bb21688e1e07280d2161932e1dd98fa4838ede3da9492529948e525966a490926259e977245e985e24a898218b87561b8867230446e3412904e3f98fee3e787d61b886e6290851614781b668547d74d687491d5cede4cb858643e90f251a8f9e422908653186721a2885a4cf9b223b4462f00881ca0e685a263e8ede0348c2e30e89c20cc989209182f207381b656a8002581885a4e688d61e58ba5168c5a24879ae9173c1ce289456f2748021153c5f2135453f073802249f975a4a095e235c896624389ca2738a1a2cd90b5139c78a5859a7233744e331e8d5d136c02261a95e2133901211e8c3a67f448f14785221229c4111bc02221e887644a445f20c9bd25314457008982e3129346453903643b44270f58cad108c74e4a241cb072839a0e783df00883de00b80d21fb8572059815e3878bb246d8f6a4ec98fa52494a6525986a57892425dc917a091989e24a81ae01895d61a1867256a944e0bc85be27743df0e7921e4ec43a75f385490e4d22608b83790e0c02247f837631e99560bd8aba57e8b650ddcc7a0cc432304684990aacd520ce409b15883d60f6809a5c5952269d41cb0aa81ca0e6802d026d6fe5c585620f783da5489a821528f3627f84a2129809a3d042ab072839a094c022158825273a83de1d595aa11796fe14f82a9094c7ee1589a22094890615395225bf83da0aacb0e5864253008856212884a612784e613684e20048eaa56a96fe368846e62685d1026c01237582aa109845602641cb0e6804d069d21215b419b30b8339065d0d645341830088966420940d05ec0222ec887a57c95ca3f5414b316945256d4147716883104ecba2531413722c89f1021cfe673840473b193e6420964100ed03e44d90ed008c02204e8a9204d83920118e2200e814e06581a6060805605180861ab80ce0c8919e3b6988e07294a6523949603092425a0967a45e920e09187ce2a9844e51481ce49395ba4b89c326cb8f9a2b28cb26ab414700e8182065813a31d80222a488ee051901656498da72340870e0803b04e8c760088a92052817a00e82520218072030819a0dd920d094c13a008814a2a483860308d42011839204d817a04e80220c8803a623948e5d68eda0528c9231d8a926538cda22685ce27e89ae25780fa6ac8a1105ec38a00e814a04e8c760088a9204d83920308cf26538cda486889a17389fa4449a8a26b403b052813a00e9225052c14a094817a0d88386021417b008813a31d8a920948d565648b7605283920c88eda38d9192357804604d86ae38882f66f983320a0885220f817a6478f5a033829e52982934ad82e1094c38a094814a011813a31d80222a481360e480c235595922f082f66f98332183800a0a68006444921a33f82322968f25094c38a04e8c760088a920e68d5608395922e5893e22c414b04e8c760088a92355802204e8a92564898e0a489fa24c8a55011c14a04e804609483620e184210d8c38601c425300e8045052c38a011403b0e18039002c00a0a69609011c13a31d80222a480c2094814a0d8920e0118377350813a18b40470e48362213802204e8a92030918a09483223b68f62529926231d8d5656482f601181ce0dd81820399b060e5c83e2118b1e0cb43770bd9be60cc833e20f87d6086c37a0018c69011c02204e8c762a48d5656482f62ed83621fb8572647837a088821a54881820af95466f996fe1ac80450d8c02204e8a9203081360e483763508cf2653921a0d883830e681950ddc14a094813a0088a920308c7604d839235595922ed82f60e680f606582726f983325c1860e22885ce444921a3ab9be269c8d760e04363008889a04e8a920308c7625691126a29545052c13a31d80222a481a605285861dd83320bd82f256495aa3558362216414b04e80222a4960206982520308c7604d83920e58d5656482f66f9814a0cc87821e387d64868006002823233f414b008813a31d8a9203081a60e58d5656482f60dd80f25519522128899a052439704e81360e48a3a33c437715881a604e8c760088a9204d8d5656482f66f983321e0971a0dd87d65bf9c3d094c13a31d80222a4848e4899592263825206088ee0899745094c02204e8c76123959226392260a483a504ec1360088392472825222a8e220e7838e3c9803a2a589961ab83a215e81963b88f6604e94a65258c923298c9e3259682498917a1fd8c5a4128fe228d81ae5c18016228839632291e239d89fa6d696590e5d04a4139a521da8f9a50193b6533839618d8e9640083fa1464a370e8838e0e7803a22a839204d91ca38880223c9857a3b88f6604e8ca61fd8c922a58b962d7837922ac38e0e783a2213c59e05e45cf39289f90e9c02229b8a3629888e64608c8270e42a71e7975d094c38e0e783a206641f317a8751066c59205e408b) (ReplayFast.packedGroup 6 0x37b8e060e791f64ec88660738ee20598f6252494a657892422358c16091896a0db95d1207cf9a26141972098195103ceca2598a1903ec96232c908622a9349022c00e1f88e223da94a652592b65a0917a1ab80ce114844e03e9a521da904e3e6830a0e180890c2c15605881660f492be4b3830e492806602fc28a0b8408b00387e238880fa0e78f6a525917a1ab904e3e6876a033808a5299682490949257882460e681ae4fd91f6514813a25788d624f89ae02f9bf504ed22629e89b26fb9ae60c240fb0e1808a2658a7a2dd92266fb9bae239895603e881e27c408b1f8800e3888f6a525917a523975a52996820e7839a1ab80ce114838611383aa0fb840e0538162059877602287ee159817e586874e47d89fe11c8eda5148d8635d81823d0861206b9cc2286896204e89d33078402274408b103816605881561f8800e3888f6a52996821ab80ce114949645e8c5a23e8b2e49392ce4ea808a694876a0f4408b1f88ba22e28c1e2378089103c39a00387e20e78e223da94a649080ce0e186ae525917a5a0949257880a609181ae07381ba1fb840e30b89ae2728a465148cf247d837a6b98d59291c7ee38886ae11383ee1148aca4938aa600a83c2159893e05f861215289d247d84a636c8f41103c0ce1f8800e3888f6a529924209181ba02996821ab844e525917a52495e215b88d602f8d8e2598a164939c7a35c40a7029840d02fc0be00a8451285cae225a924e30793922cc88923e5903d0c2ca620dc974629183091f8c39a0e7921e561831e03040132988a6623988ee004899e5649bed046d86a04684d640a888a3668bd5170ca164518a19046d86a578902a133893e170811a25987e1320c6025c54083020897d317cc7a48195866dc4bfb52e8aca3fa904a3179041250c96225648371a9873a1cb933e6a492de114844237f841510dcb9226693b5063c73a3a5400f0e6800d00fca7a48983926b98d55003c77e320800e0e783867228c7a483803e0638cf235695920bd90aa20d418f38881ce03386ae4679726529948e52592425a0975a45e8bfa09188fa31694520558bc600082f64e695922378d5a324818d0f8ce1651e403f48295860e180c1003cc821df839e0e18c7a4839bfe030932e059805a35695922f08bb625082f663298f273b837622b85c61af83e200f8d7611981aa003843524dd32e2118935323d24e11e9ce5320c39e0e1802e3204c8b1df831e482857e1fb9701320d206561831e15f87ee5c0911e6dc4c774818e8131ac31e68c4c5f3628fb9252cdee38195d1026c562252809a1184c4f0f5894a1184c4b4838a7a4899ae223dcd623149591008c8f60084c474b980210b0c2c20084b2f2cb80210d1c3460084c3f7028021300cc020084987261802130ed41a0084b932e48021223c88e00846fb1be8021260c982008488b222802116fc5be0084c3737a802130cd8120084c1f5eb8021305d6da00848af22b8021240c902008491724580212fedcc60084bf76e48021243c90e0084be761f80212f4dcae0084bc771f80212ead8b20084b9751f80212d9dbb20084b5f51d80212d1dbda0084b3f58780212c7d36600846f71bd80212c3db0e0084b0b6c680212aed8ea0084ab740480212a8d9820084a9f40c80212a6d8c60084a9763b80212a4d96e0084a7348a802126ac9aa0084a6f55a8021296caba0084a572ad802128ecc8e0084a37557802127fceaa00849fb3ac802106ac1aa008423f08f802127cce5600849d344c8021273d1d600849bb26e8021059c16600849b726d802126fc9be00849c32708021272cc4a008487721d8021271cc3e0084963258802126bcc3a008499b30c8021056c15a008497325c802125ac96a0084157055802121ec87a008497725d8021259c966008416b05a8021058c162008487f21f8021221c886008498f3118021256c9c6008493f272802124cd57a00848d7273802122fd60600848ab32c8bfa45548a359e8b3e4ce489b008896232c953920ec58e19f8839213c02230e8c4a4368aca5d3914d02ac02230e8c4a2b287424dc937a61a95e25b184d609187ce07185be49389ca0f2896602a483b008901216393e21e99ad900ec0223128c3a3b98ef25eb846e4ed89ca57493d654a8e123e5917a54580391d5c8ca32e923518bcef23b9933a11b458f008982e5f7901102ac0aa44c41cb0e7858e0e681ca462862e46d919e31e877e0cc8bd21c3462f008858e072918a0e686ca6558aba0be91921d5458f0e685a1072c39e0e681ca168862e1b28f2e6ba932e16387571df8381163c0223cb99562ae82fa3b7922605980d216398361ca9492529948e21895e2490967a1e5989209181ae06d86e230b9cb272689d22c9887e21d88566a596050becf2e65587f61c382fa5bd833e57e8fd274182f628b8cfd163c0223cb99562ae922605980d23b7983652494a661a95e259a92421339892091847a06b86e230b9cb227490f22c9858d1b8cf2e3568eb657e883a22f462f))) (q (q (ReplayFast.packedGroup 6 0x5db877a003814e086400f00191aa46b83860028bce464918a08840070e78006003800a2f38c7a0e18621050d1da1e38bce31e960e05087fe2eb40070e78006059800e1e3814e0028bce086cc7a47f83860dd8d5a0bd82f26538fc25cb400f0e7839a002800e4798232001812a0e187f608680c108cc39e002800e2f391e60e188121888c6e72c96d25a296b21729911003c00a00383860e781ab48481a9003c39a0e7800a001814e059800e0e18ede08c8f62523967a5d694a649881622f38f2e4fd9952073900a08687966348a261488e92175848a0fe8b2e2c794c24d08cba202421b3cb81661dd814e21886c255282f22f1832631b8d36086829908cc7761b28586304400f0018166002856600340070e78005033d0ae42a954a2ef9079001c00a2f380ce001838631e8ae9033c006033800a0e7838656191e908ac22a15885dd033c39a0e780cd070c1c263440cf0e1800600b8ede0028c4a07381d20338429088cc7a0168d59074cbce48086ca2f298824a796be65385d24038355070cfc624041ab5619955066d21265540070e7800a0019586484838665540070e6800502ecb1e4ea95ba32e88de25a8a19022c7421354007002808a033839e074800607081ce60c4007002839e3cb8bce51080061fc808f0e18cf2188876672c86c255296860bc853a0de400702280ce0e7800a32d81d23cb8eda10b9492529948e61a95e2490967a02982461f3838606b80c2001888a69284ce493923a4e492fe2f48966281849a1bb99e9001c7ee32d8f2e1ca88621ad954a0bc978a0de97e634d800606a99b1022c00a1b2808a0e783862f38765022c00a1b2808a3b6839e2f38f2e5ab96be4ec81ce0e18f624cb9492529986a4909262091809e02388621ca96f613586666ca408f1e598d2148861a294408b002839e074400f0e79441002c00e00291be08f91b60c7400b0e1808e059814e002808a1f8800e0e685861dd932e02e819a088922224d8a7a489821e216954656a82f22f1837a0c98d4e72c91820129d51066c39e22740a33039591023c00e028898e002922630b8a7a35595920bd8bb62f093f602287e2066921a0888f6252494a661a9242498823206b813a1c7837226798d21f9884a55182be023980108cc2f6489824602783961c7991e08982be17186b219898f21ca87762149cd1066c00e028898e0028c2e29e839a49640a3002808a00387e2066839a0888f6252494a6525839e5789242498917a235895e04e81ae08b9182091801602882d60b682320db89760498972147851a0e987c237b8e0671d423308c904a4138fee3f98f9e49c848d08ccdee252897638e851e14687c268542233b08a2a3b785721fb93b251b890627796fe1c695aa1a1419b0e6800a0e7812b47d93f502ec49e0889896094400b0e1839a02287e20028eda3d894a649880ba30b812a05381660908bc616187760bc819a56a84fe216412b0e6800e02e89ca26b8c2e1f8800a3b68f62525917a529924252495e261a948e022823204a83a609181ae073849e15c87ee57596f61a195aa0bc97e65e2833200181a904acd6e04a423300380ba27289ae1f8800a3b68f62525917a523967a529924252495e20e6808a37b8e0604a894a5f08d724ed8b8a32e97ee452984e1bc82c212d412b5d68eda38b8966060893e11c812a15c87ee61581ae5488a1e0058cba6fd412b073890e124824632e9b4d02ec7e2003800a3b68f62524839a02282b202e938e101812a05381662cb8776125412b3b68f62525917a529924252495e261a8c46235896225a83a609181ae07381c615c87ee12795ba57588861a193b619c945102ec7e2003800a3b68f62524966a578948e0e6808a4d780ba157814e059812a12786165488c4256a412b0e681661dd8162055814e1f8800a3b6808a08c805604a455f00387e20e6800a3b68f625239492578966a4d780ba4c082b2525917a529924261a808a31188d6258896a0e9824606b81ce07185721fb849e575868619c95aa53186de285849a00a84c9127c7ee15c861656a86b232f43a70b582da53142b31f8800e0028eda3d894a6490949259a95e261a948e0e6808a37b95320ac814e05983a62cb8497015825208cc166161814e0e7893621695aa1ac86be0bc8bc65f9832631b855e08c440759a800e420896620790e90e9d35e02e89490acce0637b8c46235896625a894a35c836e4c1824606b81ce07185721fb891256e95aa1ac802a1b782f212683a6132849d04ac39a1dd808a16187e22529302003800a3b68f62525917a5299262073893621695aa1b78496173851a1f082b210140bb3b69082259946a06090ea23586e63e781661d2400b0e6808a00387f602e8c2e26391f633c93b235695922f08bb66c282f66c0837a0af823204a85c600240bb0e6808a00387e222a8f6a52494a6525986a578924245e839e47d93b221981ce05988d6305824662f896225a80ba02882d60b6836e493904e53f93923e690a230c48ab) (ReplayFast.packedGroup 6 0x32c975a249862e28640ab07c822e5dc823201481fe1d0816608692f200180d61a98e2a4c3838608f81c606e883a02a81b1041c006091822249f88d227540530e181fe07c81660018e2a035804a487857e1fb8bb21ab810621a97021ca96f64c3864a19383aa0ac97720a39b6e0df97fa21c95220c4831601442b305993124a184ce67382450a3c3866538ade324804a487857e1fb97025bd862607c86ae0018e2a07f81661ca916e035823e05e8bb208b92f25dc844e24a9b322259c66274858e06e803a54e422f0e181fe012839a3c88a86489822e298857e1fb97f61c78e6613a42871148b2a113425347b8cf22a1969e6548d5e72c8b562d493ba5e742330018e2a0358b822328929088c006091927e5b1975a4de88321e785c24cf88ce6bd421b0018e2a46986a645e8b9a51380d64bc844e3fb87a60ff903e20c8f964db937a5ef967a5b191524538a0e09141ff0e6804a01341f30e6838601285a1074c46e24b41cb15f87f23c7886a5c096f60cf8776194864a568917639899b5023d33e3058f6d012c39a0e7808e01281661e381d247883861c387f6072814e0018c7a0dd8cf22d1925a2ba82f61808a5a2c186d62b6864e73c9019074c1ca1ab81d20018bb2023804a059878e0538e1e46783865c9839e525920e31e837645e82f60bc904e3e4972d072c08e05380060e181c9074c04a0d9408f0e6808d06cc6a620d9a921e78831067c82617986ea1d4412319f8fee40f944e412915a4538ae62fc92665098cc902fc82e1b981f2565408f0e7808e1ab804a0e1802e00180d238780be4ef97724909682525824611385123d740bf0e1804a023920e1df800601684e229680be1fd97025db869a1c3828631e86ae00b8bb20348e1e260892a30d88c60488f5e52992424ad9682091989211481ae06d837e56e829e4b382e217b83d1048cec230a97aa26a865229a86d6460819e0a340bf02386ae012838600b80062ec80d2387919e5c994a652592425a0977245e8246113898224a944e06d88d9023c39e012877e0e1920e31e932e02f808e1c398c207f95a902fc04a0e1802e0018bb20348e1e4678ede3da9492529948e525986a578924259e97720919892627898224a81b621e887656e924e05092ce739847e14297c657440834839459012c39a0e191b60018e1e0348bb2012814e07286ae593817a52994964ad968245e844e1149a522e68309012c0062ec80d20e1804a1fd91b63878f6a0e79492529949647d8cf257892424ad977245e8246627898224a81ae21d837a0df829e0209b224a6808e1ab9a5202f408f0bc800607295aa0c5870d020c06247d80062ec93b21ab904a3f88b425ea85be3cf404b46d80063878082023921a48880d22ec804a0e181ca05381223b78d1652494a65239496578924259e977245e9892091989e260892a06d887a21d9b2256e924e0509b3a5fb9c561f0904e3e7933d050cb3621590b6235412300183de185411f26b898a24f408f0e6804a0018386072814e2ec80d246d8e1e4ec932e3b78f6252494a6525986a490977245e98be0919892260892a07381b656e924e71593aa5139862412404b1ab8049020d1b60018e1e19c8386023921a48888460348bb201295aa07282f20538d1652494a652595e2490977245e8246627892a51381ae018808103cc87a0f4408f0e68672012839e023404b00180d246d817a2ec8e1e5939492529948e52595e249092b65a0977245e844e114989e260892a5138b9a6949c9201a8a020c29346091804a06c8ec6293408f0e18006034867246d8e1e6ba93b256a81ca2108ede0bc814e3d89492529949657892425dc917a6248246627944e06b808316f871d012c006034892a260844e114806a0c2824616f9c72236811e048940d003d5426d5400b0de80825fe40071f88006462800a003808e012877e1e396164748fd205090a603c4143023804a1df800a0038006474918a2f396163f497b231e878e0508fc263d96465af414341b8c6639089f9012c08e0038006462800a0e7804904aca3e36889fa3f18fc239096fa1c99b4a2b6404b2f38c7a01280e642b90aa429876e03c8fd25b4900641585d22b68d8218088a62c840f32f397b227e40e731e8a3e3ef8fc227e98f639082fe56b404b2f38e9e01290ae42a90a6360876e4018fce5ac8ada3f188f2174864e3c2404b0508c7a04a8bce0748a3e0868fc63f0890a63d900656b96be3758dda59186ce2058712012833662584f213e80e6118404b0a680f20128951086ca3e6d881d328f91223f098f504acbce074821a04a962e5b48f0e1f796fa5529d35086d2921a586b63f4853263d41d342b954a41e412b28f8fc63f096fa63d9121023c00e001918a00291c64708bce023812a66a93ee07485b21dd83861fd862225e8c6e72c86c25b496863c38e521409d5a35d8fdd074c6ca5af991a172876d023c00a00191c22f391c6003918a1fc808e510400f001918a002919246a91ae2f383860748bee)) (q (ReplayFast.packedGroup 6 0x6ec04e07081ba05fc0061dd859205f82221fb41c30e3804d06cc2c26e840734ce9b320b19451013c00605585921dd819201381b205981f208881c22ec921e1ab8e220368ede253817a74998720fe83f2524948e52583aa59a917a1d3961a54394522e697d211c89ae55b81822a2404f01380060648776164807232d813606d8bb23878cc63b68f56523949659e917a07389ca26b821a22891565fb93b64229c5657c421b001877601c859206481b633181ce26b8eda32d81363878f56525917a2ec87961ef87c672f8672514951d073c006164819206d8eda32d81363878f56525917a523967a524966a05597e243e946a43c8f9a42197ee2208b7105dcc220dc41370018aaa058817604d96e1055c04e0018192073809226381561ca8ede0868222488822608a9d2638980da529949652896825dc9692260892a24b8c3634b8b3621d8ca63269afe50192ce4e89c220fe83f6238422b001819216486ca21698d21f983d610989fe35d85e1089c0063b7809216484ee3f64223001819216496ee5c098d21f6860217f8421086c38e073c04e001872a05581c206485923b7807205981f20369d261ab817a253948e52598720fe97720ea85e61d3961a07397d211c92be2a281824d3407300181c23b7819216480721f2818a2a29d2609f827652981ae5499262147803637741c3001819216481c201c932e5808d520d641ff4cc92be07341f300185923cb9949073ce260368bb21ab817a26083d261c41c71a299c9070c0062a290224308341055c0061ca8592055820e1fb8cd205f81b206ed22201341b30018592064820e09b809e09d861619c87ee05f8cd227b816606d834e3518d522ec8a4a0df833a529829e0a08291055c38e32d804e001859206481b6331815605880da2ec86ae388817a3b68a4a523949659e917a06c8b9a5fb41b700182162a28275058c0062aa99e1055c006064872a16481fa0c781560fa832a2958161055c00653a831e164922205081563318eda2ec8e1e3d5948e525967a45e81b2455915a42090864228fee2dc869e1f541b31e587be1f19cbe1f586726e841670018aaa5fc416300186ca085841a40796a608a415700180f62aa8d0209f414300182162a29021041ce023868e6d03cc9ca26b8ac9001c39a00140d75af900617840ab57e876d029c4ce2358c160c8404b11f9ce5001c39e012823601280aa48080a600183862fb91ea5db8a5a1b29d3a07082f902ac04a02a8235034d86a11f9ad63bb89664368e3d02ac916029c39e00180d20128f2e029838632d994a1658e261dd995629680aa3b780f203591923d786720b08682529948e5258862498967a5dc879604181620b7824224a851e4e78a421229879041c0063b78f5e5259772523967a529924252495e246480d209198920b781b624b898224a88766c8924e0509b3a4cf40f30e180060128f2e65285961dd84f20e040ab4898f2e65587f61c380aa1b0954a0898a2e3c1897e74140d70128f2e0e1994a16580066558a5a1dd80a63898cb60348ede4648f5e61c9492529948e525966a5a0926259e97722e388fa316844e03581560588b2e00092ce4e681061e598d22e985d603c8925041c15605896e6001804a3cb99562969226034886202a86b655282261b782f23c182be4cf8bc62c985e630b946a2fd40d700180a60128f2e0e1994a1658e2632d8ede3d794965dc94a65a0924252495e26558a5a4898776034824606b81b614180aa63485d60358c2e3568b7624b898230d89b60119c25035c0062cf856e21f876102acf2e2189b521c740a7161804a3cb86ca642404b0e78049014cc9a0ba404b0e6804a01491ee0e18cf21fd80a6138877e3e29701029c1f21ab80062ec80a601481fe0598e2a0358386012823e09481ce09192824a1986a4bc977245e98be0a140a701280520e691ee07240530e68051016c7424c3906620c83ae4dc937661a92f26b598be5ff405301481f207f816600180d60e1804a48786ae02a80a631e805a3578a860738efa091928249f928661a96aa4bc9749029c0aa07c86ae01481fe059800638a80d645b80a60738efa09187564a0928613692f231640a70e1823e07f804a487805205992262a180a63578c2e55340ab07c86ae0e1804a487805207f81660018e2a03580aa01684e22a181ce3be824649f92865aa92f2402984a41183e25ba975e14f40ab0018bb201481f207f816638a80d60e1823e1cd80a60738efa0918756226927e4a196aa5dc917a4028c39029c1f21ab8386012921e07f81660018e2a03592262a19ae2555871630b9cb22d48b5a51789f206b82464a0928657892f223580675369b3625d85f5014c39a0128052481838615f87ee1d7405307c81fe059800638a80d60e1823e08b80521a987424c380664dd928620c80a61f387a61e79a91019c1f207f800603580521a9816638a87424c383ae0ec906608b838608f92f25dc917a086844e08c8b9a27480aa0918222041927e2348066) (ReplayFast.packedGroup 6 0xe080ba0d68336263809203e82126ba922204c8ede3d8949252994a2578966a498969258990f234b8c92328913e048826203782fe0bb821e51787e620f82be28e8331051c382695868503fc04e1d080ba0d6809226383360e081161ca80fe0849aea48886ca04c885a3b787961f98f6252494a652895e2498969234b8c923288c9a048826203782fe0bb945e66c8a3a0af412308c8a6e0db856e235805644b88bd03fc04e1d080fb02e838e0d640bb0e0834205c836e0bf820a08b404f01383a202e40ef064827502ec12205580ba0d382864848146064828e06684ea65780ee0428f8503bc19213a80fe0d3819a48481460a3995e08e82865a683e63a287825c68e723f786ba374906902ec04e05587ae0488ede0698f62529948e52596824df967a5dc80fa1a888321cf80ba38980da2e39b3223e89f621781962e78c3502ec04e0558ede0698f62529937e1eb80fa1a888321ca81ba064835602e827203880ee12582ee09240bb1cf87ae3b78f6252992623a4948e59e975a06b839e5cd9b5e00583fa27d80ba25b40fb01381561eb8ede0698f62526948e59e80fa529937e06e94965dc926206483960ad81f202780de0bf80ea04382ee092872a5c6883218982de0869b3224b889622f40fb26b80f9086c04e3b78f62529937e1eb8832523967a524966a0488df2382821a5ee90f24538cb232e89ca558424b0c983322c4829a72c85ca171881a09242b70e5823206b839e28983da11c8c721ca961907cc35603d8229069c1920558ede01387ae048835a06986a206e821209c809e07c8b1a3899d2604294a652394965a0926259e977223e8b8e27d93aa2e9848e2498b8621e819507cd226084835a2f39cba04e84966fa9bee26888e624c9cf62a641a70e5841a0bf8229055c122055834e06941570e1804e06e820e04d819205582323b6809e14686a23898a4a61c9492529948e525966a5a0937e5dc844e6cc83ee0ad88321e587a61e7830a152847212981823d08db214e908607c8c360ef853114ed0f243b80f217c975d0adc04e1a88e2629294a65a0844e0fb94965dc9b32523967a3b698720ea872a1cf961a1d3847227f81823618d763d0830a0ad914e0ff908607c43ff28083fe14ccb9e4d141f311b81f25ef42b7371863e0ad451b08382fe08997160f5878209e4007001970d144c00623a450b00189ed0d4c0060d441330018131062c00606245070018bfd13fc00638c424b0018249137c006137409700180950d2c0060d24117001811513ec0062df44f3001866d13bc00634e44eb0018a750d0c0060d044db0019bf112dc006700449f0019b8d126c0064f2449700188b1123c006704448b0019665118c006151445700197d5112c00642c442b001986d109c00654941fb00181f9108c00661d441b00194090aec0060ae440700199710fac0065f443df00190210e9c00658040e300180e1082c00608242070018205084c006084420300182010e7c0065c1439b0019655061c006061419300181910e5c006162438700185690e0c00616740df00180dd03dc00603d425f001825d0dbc006603436700196950d6c0062a243570018aa90d3c0062ac433f0018aad0cdc0062a342570018255098c006098426b00182690c8c00658c43130018c7d0c2c00660542ff00196a50bec00615d42db00185a509cc00609c427700182750b1c00616442b30018f510a4c006160428f001834d0a1c006166427f00185a909ec006407426f0018579085c006085420f001820d099c006592425b0018f11093c00658a416f001816d07bc00607b41f700181f5091c0060964243001826508fc0060934173001817107ac00607a40ef00180ed03ac00603a4233001826d08bc00609e422b001827d089c0065a984a215a9729088c6c65c5421b420908a18e41ff21d81f32e7892d032c0ca02c95b9065d4d235c8ffe72a412304883a201341470018afd048c00606e804e06481461eb81222ac859a5b2834e29d960206b9706084809e1a98e2a2ec801600c80363be817a4ca94d60fc83f6065872a20c936e4dd975a59e92f245e84526948b9a0f48b1e4af8cb25ae419700181920c982f2108412301381461eb81ba4868ede0738e1e3d694a64df8992001804e06e814648681ce3b78e1e3d6949645e9772523967a1eb873e1cc81962a2812207f9601073c0062aa80c1051c00606481ba013856a0838162055834e3b68e1e3d59492523949659a967a45e81f222881960738eda3878145065ceda3878f5652388a2525917a59e873e20b8b9a2178fee065903d07cce1e01388261e9879e20a944e2ec982e1e8975e03c41cf19f869211541c3001820e15a8ab265c827603f96e2653807659241bb0e2804d055c006064856a06d4137001856a04d404f0018592055804e26380921dd819206e81c205f92160738ede089822a7498e2603694925299496528966a5dc969251a919643c892a24b8d2e2cd913e11b83fa11241cf00185920838cd1)))) (q (q (q (ReplayFast.packedGroup 6 0x48eda010804e3d894965dc94a65a09492578948e1d182a238980da6cc8b8e06583f66f181e231682ce01b42a3004815e01383621d187363b680423d8949645e948e59e94a65a0949259a95e261a835609786ae38894520a8884e03c87c25d742a301086ae316804e1d1873600482a2130816a11183f21bd42a301086ae316801201388d615b8c1625894c617d80c6285422b12781f60e784960618229057c26e057829a510804203680123b68f6252597723899b3245e8bb207192565b7894e2259a5e03c429b09b8161057c26e0048eda010804e3d8949645e977252495e2523874605894423898bb222580720718195010c0120e0815e2638ca60248d2e50d943e50c95e259a978259e829a0c780420a8830a08d804e26390f242090fa46580123be8ca65f88f9e0c08f9a05a9a0e5fb82b2288430b0a880120e0815e329898e0248d2e50f97820a6831e010943259e9436578804e1ca874651692160c084c20c28f963848c010c2c0123be804e329898e34b943250d95e250f978259e87460c084be0609b3a50e917a021914a5d990d61f0903a37e97990c0c0123be8ca62638c3e2cf887e21d97ee2a582b31f081e22c742a300483820578ca6263809234b943e5e0829a0c78042497943659a95e250e9432013820e0ac919643c90fa42093b248597e23e6984668382a20538a6e142809e5b795310a8d17a00482a237e889601c8ab50a8d50e28d8a920a88b490acc7ee08383821ca945a14281720db82fe6888f7608b40430cf80f60c4822e06b820e0e78efa0109996288429b004815e075cca62638092598415f0e08012013815e075834e0a3d21e092cf8e2a88f4d075c1d60e0824a07b86ca3cb9921092c38207c81de061839d087c3ce69a8891057c1d60e0820e05787ee07781ee0d3921e3f2822e5d895aa03782fe0c097e507bcbb2004804e3b68e1e3d59492523949661a95e259a977245e889601c898207181b2065982e27280f24d192d2493975e3dc815a12083ce13441971cd8195077c35603d822d075c3820048cc607783620c794420588eda2ec8e1e3d59492523949659a975a5dc917a225807226081c660b89ca03c8c1e49381d628741df0e08012013872a1cd87460ca83620c78eda0588bb23878f56524948e52595e25dc917a225807207181971c0975e0d180f22ad41630d5816212781860ac40ff48e927607b40474208f9a6a194c5008c31e011401300483a200840b71d088324dc986a22293764bc805a0569a99019c09e02d8b5e133856e11e88bd008c0220cd801226380fe013831e024811609f823608480da38a827606984b6053818601e807e29c90fe21d954e01988d64f895e239a902a06540671ab895e2308d2e512968201941974bb94365369a1e34b402300483a203f804e004898e0248116389964e03694925299496528966a5a097725a4904624b8d2e21d8ca26bf80222e393461c090f1008c012263809203f804e045964e528969234b80da38994965dc892e21d9afe52d8c9230d94a65a09046524966a00887ee09b821e0e6834a0bc92225528fb65e98859008c38e004c0fe013819600881de08680461d087ae1a988324dc936e4dd966a59e917a0048e2a2e6944e223824a26b92324ed94223328ee9004d226084835a030849a3de8a7e0044267239893a6fb40470869226084835a045827e1c581a612d810a01f89f1008c04e008874203f86a201185ae2c68499011c0fe00886a201387420659226084835a0118e2659380da52994964df977220c8796099821e0e482f627c88c62da892a2dd9bed011d226084835a030849a4868bce6eb9bee2398a6627c8536087402303f804e065835a0458e26011964e0368ede52494a652596825dc917a4118b8e09786ae2538bb2223944e2a98c5a71c892e3a59abe008897622f425f3cb9955092ce2a45e944e2e692f243c90fa60b908242197be61183f2536956e3bd891a373423b109835a09c836e23b8baa35e8be5086c35a4849945085cc5657e41df0d682920858f2206981b605c836e01e807e15498a63998a5d065c38a065412713388d60499571065c31e03f8116036804e389964e52494a6523986a578966a5a0926259e904601187ca3b78b8e07781962228e962c384ce14583b6056983e6af89be51a41973b787ca01387361c0975e04c90da03c8cc245541330d188d6311912e21f95b9011c0fe013964e525917a5dc94a65a0949238980da0d6826e06d944206981720db86ae2a98bb2223945212380561139c72236848625d8045047c3ce4b192fd03fc0fe0e8813103fc13203f804e0d6819648981561eb81ba08282da5cf8ede52494a661a95e2498937e0478831082c25e03782fe03a82ee087945e196881a0af85ca1bf8ace22d411f0b0821209c8512053836e0229ad6133805611e867a2a08e964f3802a0478c4506ec21206980de12d41a708a822e082836d065c38a04c41570d682fa06d84ee037836d04cc0fe01384fe) (ReplayFast.packedGroup 6 0x5cf82da081822a3fb8cc66a8402b013804200e87ae0048efa1d0802a07b8066087986a59a888a0ac90f243e9082422811e4db93765aa92f23a48b664939a920b08fb2041983e111411f01380421d0803a07b87ae047421f07a81ed019c1ee004802a013804200e87ae3be874216d867626983f22c693724db93760d3986a578966a5aa92f222282b243c90fa3a4900a42090865b995ba49381ae52c81066d9844601983b62af88a23ed41ef004804200e87ae0138742087966a09282224db937a59e949a07b973e0814223013802a087986a57880421d0966a43e90f2421822205a824a422908200e82b200487ae3be88320b0933e5b981e209782060b78f6253d94965dc8895097c012010803a1eb8efa0138742535982d088c04e010874213585f2088424b01380421d0821e59a90f242190fa578986a004802a00e87ae3be85b6088814e03a936e4de967a526973e0d3820613697e23e68cc65fb40eb013804200e87ae1d080e9088c04e010874200e82b200487ae3be84d62cf856e21f88760f392be4b296ba0c394b207894d63ed421f004804e010803a1eb87424dc949220c973e1aa82070b6834e484824907ec04e010803a1eb874204741ef60b950e32e99f506ac04e004803a0d582da09280421eb8742208883100ac04e010803a1eb874200a81ea59a90f243e908a07b811e01380421d0803a07a986a0ac888a1eb80123be936e4de96aa5268e925cf8b663e78fb26c581a907bc04e010874200a81ea59a90fa00e986a0ac888a57883561eb80123be867626983f24db93765aa92f23a4900a145830e06b938607b814e12e8272027844107bc56e570981d07ac04e010803a1eb87424dc811f1a8883100ac356013804200e87ae0048efa1d080f604781de61a95e259a90f243e9082422802a053816a09c81f206b82da5cd8f62529948e498937e5d68a2620c84ba0b08b0e5d78a421028d722888fae32e934500ac54e00a41df03d804e010803a1eb80123be87424c9937252488325cf86720b681de11a81ae5d0411f03d8356013804200e87ae0048efa1d085b6047986a578966a43e802a05381f209c82da06b8f625cd94a618a9ad900ac4d615b8d962bc802a087411f013804200e87ae1d0937203ac67a20c4073274844d00ec03a0e88041018c20e155854a5e58662621403b03a834e010803a0e2819900ec07201880da01086a203a82920d3804e00487422ec8e2a047820e09d84b605380564c3916e0eb811a20e89ae03c803a49381d620c845e4db848606041d71e982a5046db32572945103ac072018804e010964e5259772529937e5a0949259a8e260048eda1d086a2036987220c844e6cc90460ed87a61e7853a0ff979901cc0ea0d3807103ac0123b6804e0108f62524986a018811e083811a07b8c2e01c815e09880de0bf80ea0bb825a0cc91261839716052415f08382fa1d0800629b836e02284ce10783aa11c845a0888549046c012018811e0838eda01380423d894965dc94a64df949259a874243c90fa51a908a3e481ee01c811a053800603782fe0bb814a1e5971620c85d619e82de4d0933e0d194f6225414b5f997960de86ba19a8d4634f906d047c38a010411b1d08f62524966a43e95e261a8b3e311808a029887e17c811d01cc2fa07e81720db82fe081822d018c0420e880620a48161018c14a2f3807201380421d080123b68f62524986a222948e5d694a64df83561a888320e287a61e7815e30b89ca59d811a04489be2848a1e018819710c81e9057c04201387420048eda01c8f62529937e1a888321e787a610a948e5d69682524966a61a835651a90f244f8112057819605382720278e8e11390460ed9a921009799065cf62524966a43e8c462bc8119057cdf638395725769799052c012010804e01c83561d086a64868e220b480c101cc2fa05840470be820e0774043057831e09f804601092166564047057827e05240430048046329898e0248d2e50e917a50f925e50d966a5789432010804e38a80720719a52225819660b415f00481d6011414b0c7806f0cf8229011c04e011806e004834e09f828d01bc046487834e004814a08d806e30b8d5e3598b4e2f699be2c1825a0d2406f010804605280da004806e09f834e1ab8bb238a817a57b8f9a05790f25459506544925e45e88960978072071858e083814e09d425f011831d057d08242194c6683967d052c27e058406f011921e09f872a5c0831e1fb404701080120138eda3d89492529949661a966a5a092625dc815e01b888a0ac804638980da6cc8b8e411814a43c80f2493975e1ee8e91052c0da6cc908a4d18b662e79bc5011c04e01080123b68f62524986a057806e0ac888a525917a52996820d5804630b89ca26b843a1ab8e2205240470a8835601b815e011825d0acc15a11e84cd011c0123b680420138f62525917a38886ae51494a65a0949259a90f243e946a5f8982e421908a01185f60b286410a8c15e0d8801101bc15e)) (q (ReplayFast.packedGroup 6 0x56581c622580866d0975e04c8cb22bb8bf903ec35608a408300a8ede02280423d894a25a4948e59e94a649880ea00483821df808232989962e48d2e30b899a03e879663497661758fee3f98fea4ed92e24d084763df8516078841103ec38221695aa1af86b20bc98f22b380cb2b496360d9408b0e5804200a8ede03a801202287ae0e88166064878e38783765d482ee52982fe498937e0ad408b0e5804203a802a004877a4cb83a60208a5603d819208c81f60e783da1d3961a44384ae0bc8489010c01203a804201283a2015c3821b2978d012c35a47a404301283a2049804a1aa802a1eb80ea0848ede00492260d681ba31e820a35582722dd836e05c805603e8e1e1c5947227c94925299496231937e5dc917a24a8832260945241281c61ce872e6d0818e0228042032897638f40fb084835a03e8271012c02a04980ea0848ede004838213f953e2ec8e1e4838f6252494a65239496528986a578926259e977245e9692260812e0128d1e3288c9a048809e0bf985e24a810e29088bd012c02a4568d2e2e48fe63fa899a4ed94064b393a255d887a11b89c2012412f004877e07180ea0e0953e483802a1e587ba216867256a86b2514904e41282f245097e634b8b92015899a50196e602685ea0ac412703a821204983a20d683dd049c39603a8212004932e06482320bf82ee4438489047c2da0cd9821022c832412873a02240433fb975e5dc808a425804103ac38a03a40fb0d5836e06188ee08e8be635e9cf503ac02a0d880f9013d71608396fe17482f25f3402b00a80120be804e0e88c69013c012013802e0e88029026c0125d78bf9013c38e00a403b258988900ac2fa004802a0d38c7500ac01200e802a0be81563b6842e529948e4df967a01391fe026820e47a80ea20c8c7a02981063248d5a3ad95fa2ee971620182f61e286560dd8e460988151041c01247f915a3f89a7d03ac09a083801201391fe055842e523967a3b6802a1ca8c7a02986da41f8e46455914e39e8c923f8837a0cb8c8241a40a731e820e47f8fc63f097166538eb5026c0120e28039013c01200e815610b94a64df802a264804e004803a055842e525917a5dc948e59e975a52495e23b6802a0be816238788a20218cb21aa8bb256581c641288966d08fe60d18a922bb93b5021c72e1ce801245691563fb9b4202189664258a124ed88d221d834624f40873fb975e5408086427887a2fa8941013c01257a801201387860f5827a0bf82fa313404f050801200e838a013408b3f9934202193a621e9575019d4de412404f08397160898099010c0125dc917a24788762fe403b0be920e00e87925948d1100ac2fa004879600a803a10a87b201082fa0d3831208b95f60bf8f1612c812e02540431e580120be803a1ec804e010879e10a802a10b9492523949661a95e25d69772022806630b91fe0138eda0118eb6324994e33981123f080a611c84ce05a89be2848a1e2348195029c2fa155854a6158e525bf8655019d1fe47a975a0be804e3b6804631e8eb6324994e0448ade3f0806629b80de0bf82ee05240673b680660298c162cf8ac62328b864bf93020498ffa0328df22809401022c0120be879600e882a00482fa1e5803a1ec8046387802a013842e525917a5dc948e5d6949261a8eda010842a02284ce11c9729034c1d62b2408b0be815a05a8a6e0278bb224b904a22589ba45081962874067029856e23592fe21d8962499404f0be81b60d6839213b812e0bf404300482fa1e5882600ed20e21a9b821ac929100ac7960be802a1de9b8100ac7960be842a1ec81c205082261378005004c0420e8806600a89ae272804e010803a1eb80123be8742034808a4dc936e4de986a5aa975a526888a0ac8e925cf96e60d3940632e88ca2288a220798199034c06600a89ae2728c2e013804200e87ae0048efa1d081ea61a888a0ac808a4db937a5aa967a5268e925cf96e65018cba4568fea2f38455022c1fa019c02a26b89ca013804200e87ae0048efa1d0806603493724db93764de986a59a975a59e917a526973e0d38206228940603a81063e790ee420811e022814e26f85da136411f0f19aaa37e8f6d041c0f259e89ae272804200e87ae0048efa01387424d1975e43b914e11d818261140eb30b804200e87ae0048efa19f8fee453915a43496762dd9041034c012019802a26b89ca013804200e87ae3be874220c80ea04182063d89492525977203489c226f9abe0b582de248892e3829a0d034d86a0b080d262f975e4cf80f253d82d66cc4107010804e1d0803a1eb8991019c35600a89ae272804e010803a1eb80123be8742077986a019936e4de975a59e949a5cf82da08181f208a814e0db8cc61769c96135805667983ca307406701981de61a80f60d5802a30b804e010803a1eb80123be874220c81aa19c82c23d894a6523926259e85125d780f232e915a3f88fea2f3992e41c8d560e28b1665340670d5801200e8efa01380ea4db937a59e949a) (ReplayFast.packedGroup 6 0xe2804900fc03a00a801208d92020458e26036803e5939492529948e52594a261a92b65a0926259e97725a4904601480922608c3624b892a1df82ba21d8ede0e38b8e019867221887966198a4203f8e9605684ca10f8515019c02a00e801248080920ae8b8e0e38ede41188fa31680663288c9a2bd92aa0b8406700e801248082ba024802a34b89c260287b65a84053480835a23f403f00e801200f80121de803a48082c60e3963900fc77a0b192020d6886e556973a552403b00e83a2014403b00a80521a9801231e808200e834e4818c5e13899525a395ea38a80da3248cda65392260468ade2c18b0201e87ae3be80663f9803e1ca88324db93765aa967a4bc97723a497ba0f8898252181da619403f00f832d01ec20e0a4827608b84b6061807a01d807e1fe8806585972d01fc20e0969796112803f0bc80e900ec082004802a01486a6388803a01f8ede74994a652596825dc917a513803e00a8ede749949645e9772523967a529926201486a62c687ae38880120368bb202181c661c892a02f819e2828a2500fcc7a08492260d68d562dd803d01fc03a01f802a0148e225d4949645e977252996823b686a600480da2ec98726178c361139bc6566904a17c88766ef407f020820e00e802a38880520048c7a1a992260d6947235594a65258b765a0977245e944e00fc35a0368716260892a11388c6236810e27c403b020801231e805200a835603e803a16b819212282f60bb95921258d560d7827100ec02a0148e220048c7a020803e5d4949645e948e59e975a529937e52495e23b681360d586a6514807e20c872a1ce872e00e8cb259d8b7656481c6566809a0bd8aee2bc8376053856d00ec0521cb873a004803901fc02a38880520048c7a020803e5d4949645e86a6514948e5d694a65a0949261a8eda04d820e0d59b721e581320509ac259d8ade01f83ae41184d6027814e09c407f01481d64ea807d050d59235082f60de4133209805101fcaca258807e35a9bc101fd4ba00a80521a980122b28fba258903e3f99bc100fc20e03e8356489803e04e8d5614d959201f899e1254123121897238f403b67d915a4558fee00e40830e2805101fc35609c818608e406b0e1820e489835a10681b6101989601f807628c817627c405300a80121ab812204c8092014827e482831e322877e635806e5c08e2a036879663487da1758602181806a02080ea30b8c6260e81423298efa34b806650d944a50f943a3f99682497917a31683e2260892e41388760ba9c61050c06e084833606984b6042807e34189f103ac1a20cb408300a805209f81320c7806e0368e2a0048c8a02494da56381c501ac05209f801248298d604c831e1df97026348606191879600a806e38a80921ab8b263288fea195907e03a405304c8092048802a1ab80123888f6a52494a652596825dc917a514904e071904a3f98082036892a2608c36411844e617806a01440830488132024802a38886ae3da949645e904a51494a25a4948e5d694a65a080120458eda0e38ca600b8b920208d2e316899a5f68a122598c1e0319b6504cc02a004920e04c827e0d3877e31e98d66e08d5e19186d6172860218199165cb4133004920e048802a1ab8e2204c802e3b78f5a52994965a0977245e94521df8c7a07380da2ec8c362e3904661781424134133048802a388801248386ae1df8c7a04c80da2ec964e52994965a0977245e90460f8985e514904e071814321d8f927188fba22b86da2f794aa35e922e4324133722812f0d88299048c01257a802a1ab80123888106024812200b8ede3d9949252994965a0977245e8c5a514904e071904a3f9812e036898230d987261785f2014c876718899a014412f00a8e221ab80120418092048802e3b78f66525917a41294a65a08c5a5289692523975a0b1818a3298b9234b8c2e26684fa5f681ae2884123004838e041c1921de82c64839b8231e854263540eb6a39049015c34e47a402b004802a0b680ea68c83a2015408310d8d2d015c02a0b680ea010c34e0c4836e037820208b402b03a801202080560e8801231e812202091fe03a91ea04b961600a8fc204c994e0918d5a3ad95fa1969b1100ac01203a8082015802a010842e529937e1eb812e1ca883231e948e59e91fe3b78106324865e356413358586ba1e28c7a47f8fbe3f0994e35695fa5df8dae198991d04bc01231e802a03a8082015804210b948e59e91fe1eb8ede04986da41f91564538c923f88d5a41a973a567412731e91fe3f098c265382f63384123004808247f80ea064878e022cc7a0dd82f60bc95fa2d8972d020c0820e8801231e802a02087ae03a8ede02280423d8948e59e975a529937e1aa88321ca80860d580fa0488c9259d95922f082f60dd98f208f85ca17189e1048c72e1ce87ae00497ea5ee915a3fb8fea00edb425d793a6540803a6f040873b78f62529937e1eb86aa20c872e1ce949645e9772523967a5d6926252495e20048bb238788a2))) (q (q (ReplayFast.packedGroup 6 0x1378231010c01200891be0128cf201086a602f834e3588d5e03f81ce38a9cb20368b5a2d5817a0198742041879620c805a4db814e05a96aa6d18275041c01233c97fa0bc9689019c01201940ff0048cf20d38d5e204820e0de831a09d40bf00886a646f8e225c89492529986a5a0937e02f81ce03f87420ac88321a3879a0369b3503fc02207380be03cc01246f9722525917a5dc94a65a08e221a98bb203698722608c361e888fa53683d20da99f902fc01233c8812083837a028891601ac02246f9722525917a5dc8e221a9806a2ec80da61c89826f18c3641287a225396de0f4863e6618415028c01233c835635880a235740430128042012802246f80be1d08046073947252494a6525986a4df977245e82b21a3899203280eb1e680d33878bb226088961e895b1032c35a06e404700480221d08cf246f881208380460de8e1e3d89492529949661a937e45e82ee1aa8bb20bf88321e8904a29b863669887d102fc0120128cf200891be0e981660d68e1e3d59492529948e525966a4df975a5dc917a02f86aa2ec805620c87a2225904a260868e1e5879a3f8933e5d7965a5b9907e076896a43c8a1e2868b3603c405738791be3d5949645e81925dc94a64df926252495e22ec9596225904a26090e601588260ad82fe043923a49b816d02fc01233c91be204820e0de86aa2ec904a3f897aa5968f2a1c88c2643140670d390dd015ca923fc8ab5014c012437404b0e2802300480220158052019804a0d891ea33c82460908c7a1b8404b00491f601287ea1f79292552886d015c01200891f60158cf21fd808a4fb824609086e20b98d4a1ad98cd015c0be0d680560d8826d02fc01200891f64bd805609b8362085993d015c0124fb802300491f6015802233c87f602e877e31e97022ba8246090837a0df833a0bd8b5a4f640bb0048cf247d84e1026c0121fc826e5c04023008836202640a70048382438409b004805647d87f209b875d015c01200891f60158cf21fd824e022834e0d591b63878f5652494a652596825dc917a260889606c809202686ae0368b9a41295f26cc96de2e398723f8900259694c24b0907e48c935200081220f4409b00487f633c91f60e084f256a86b251687061c296ce0d9409300487f609b846208397020df85fa19389d9022c0121fd8cf247d925a3588afa0218ada2d68b563c19689021c0123038c0a01fc00a59640570c7801200891f646d80560d58bb23878f56525977245e88960d893b21fc826e1ab80da5c096de5bd862625399fa10592525344057008836200480562ec802238791b63d594965dc898245e948e5d6949261a91f61fc826e5c0886a1ca86724128fe25bc9cb24ec87765bd8d5e0368626324892a0449c66253405704b802300491f633a835a3578c7a004835a47d8cea3578d6202e8afa09381162f68b262d48322008831e094402300480da38a86ae46d9d2625394960fd83fa0fc977245e99fa65d8929004c07e004808600891ae466838a0154023021823602280860248022004918a026877e31e83620498bee47a88ae1b6824235e8e7a0dd409b041808b021808a00440930048066022d19208d40870088012462919e469918e09f834e02183621df8c7a138970266e994e0a598d1021c012469919e09f918e02187ee1df9b81021c01246791a60c74023004807e008808a46b8219008c08601f801246791a6008408701f8012021808a46b919a0b691f9022c07e00482364648051021c012462919e463811d01fc01246c801246891aa08d407b6d0818e56e81da147403f14581da65f403b2888a120768966491402b2328b7a24a401301e83a2021803e0228cba32c802a01e801201f803a0158eda47a83563898f665259772523967a529937e5a086a203681fe024844e48c907e530914e18f8dc63ff4087021803e0228cba32c802a01e801201f803a0158eda47a83563898f6652597721a8987203681fe0eb80d1022c02a01e801201f803a015803e3b691ea0d58e263d9948e59e94a64df808a455907e024d1fe1a888321ca8c7a04986d9022c02a01e801201f803a015803e3b691ea0d587ae1e9879e0218e263d994965dc948e5d694a65a086a261c80da07f844e0ec83b60eb9b32274933e2878a124b7805e2338415021c07a10a87ae1e5802a004807e00e805600f8eda47a83563898f66529968247f83861a880da11383ee22e8c7a029878e1228eb6306972d01fc38a01ec03e00e8012480807a141807e0248ca610b94a21df969234b8c2e02299d202186c25528ace0bc98f1022c07e024803e329801200e920201e850610b94a25a48d2e30b948e59e8eda1df879663491563f1907e1b6408701f809200f8ca6004803a480807a141842e528969234b8c2e1df99d21ad86c255282f203298f1020c2c6652407f004803a480807a2fb91ea090877e022407b0e3803e00e80120d88067480826e01298ae1dc9935012d2021499b8100fc04a0e8803d012c03e00e8012) (ReplayFast.packedGroup 6 0x35c95ba124908e38f403f20c90f241f87a9001c01200280da525977207f9b32523975a01280022dd95fa0018c362f781da5b589cd009c0120d691e6651400f3d7996a2ad400b0048002479804a33c800a0d382da5698da64bd80fe3e395fa5ad808636a9a7220386c6178400b004804a00091e6002835a655400b004804a00091e600399560028c7a2ba95fa42a84e6039400b000804a003802247187423d8949259a80260048cf2479959e200942a0bc95fa00286225968c2e5c44027004802200387424718f62524986a000804a33c91e665580260ac94965dc94a64df9262073804600f879669c883217582d619e800637c805606f9ad611f81e205a8cd5015d4f6279933e11d98be5c785160178345011c012479852e188403f0048cf2479995600f95fa2ee8d4a0bd991e3ad83660919d2d009c012204803e057400f004804a33c80024798396003819200986ba567971a20082f20de8096002839e59683da3ce403f0bf82566014027004819200383960e98cf2479835203782fe09582ee0de837269c880e0f580d62ee82bd003c0120e58cf24798812083837a01982fe1b4830656780a9001db322dd95fa225892e2f788bd000c01200191de0128cf200980120128cf2015800e38a80221a9800647780024738f6652994964ad96825dc917a00f85ae31e84e21e381922ba835a0ce8b76225828203698725668c360b881fe2e39b3217c92a500fc01200080560038e2a00891ce3d9949645e977252996821a980060e18bb2036959a30d904a25381fe6c98a023ee863e6f399f9003c01200191de015800200882da0be83964738e1e3d79492529949661a92624df977245e804a33c8c7a1388aea0d6826a0908b761aa898222595964128f923f8800e0ac868e20c924e5b987961e6933e59697aa17c8fa642985021318db227a400f0048fe21ca833a1b688ae2c190a63618d7636a850200397aa1808796119807a0fb8ff600f40070048056000802246f804a33c80061a98e2a01191ee0d382860a482526548d5e40b874230b9cb257b80da2c98b5a2d58f963e681061e5883201680b64db937a056816a259847e50496aa7558515011c00600891be015806a004802246f80020019722529937e524986a1a9804a33c8056204820e0e1837e1d0829e011405700480564778012028998e02f4057004802200186a646f8356000804a03091ee388972252494a652395e25a092624df975a01085ae064808e20c805606b850e09c809e2534057004835601280c247b8002008800601085ae06491be5c894a64df86a638894925789682498948e5d6808e20c8796034879a1a3949645e966a33c80ca2dd9592015904e4128bde1038b4260940d30048212187849609c408f0048042316835603091ee008872a1cc873e03480ea09c809e12588fa2e3845204382ee25b833256e8c2e00783c202340eb004802206b839e6d7801625b938e4e9941e56e896a2868a1e2cd88de3338be235a8ac22248959034c0121ca83560308cf2084813a09c849618782ee517899e459833258f8b6a13d40430048cf2204820e010837a0bb8495032dbee3558b2630b852a43c90fa2878bf260940572dd959206c904a4138bde5d78f966098ff235c404300483560308cf209c837e050836e0ab9bed001c0020b689160e540030048022000918a47791ee0108006015806b1a98e1e3d594a64df9682524986a03c80da1d082b22e39b361e68831015c01200091ee00880061a98042387918a4778f56529937e524986a0128cf2204820e0df829e01a8742011c88a20c80123878f56525917a1a98b9a5dc94a64ad8bb203687a225382e228086320a292a267e40070048042012800247b91de462802200180ca3878f56525917a5dc94a64df949261a86aa01187420ac868e03a8831011c6aa3878f56525917a5dc94a64df8192015868e20c879a034810e0bf8232080839e0f68f3227f8d766b44007004800247b91de0128cf2204820e011837a06482ee0bf8005010c04a03e400300480420128cf200080270d384e1000c012010804a33c80a2008802631e84e22ba835a2dd801238791ce3d9949645e977252996821aa89822259596412800203698722e3844e30d8a0207f99fa17c9bce3ee40030048f9238791ce3d994a64df926204480021e59a7220c878a01e88ae18f8ff6361803f00f8521000c0123e481123f88e1e4738f66523975a529937e524986a5ea965a429850236c8d7637688ae1ca96161e2868e20c82b25df879a00095ba19394c24d0837e4008faa3e981ae2ce89cd044c78e064848a1b682ee62882fe58682320f6839d028c35623d80bd009c01200891ce0128cf20108812083837a0df80a20a78e1e1aa8bb20448c7a0bb82f22ba8b5a2b68ade04680da61c8f6652994964ad977245e82e26178c3656685ee009977a3ee411b004820e20482fe001836e064841e688854a3ca84a9044c0122b58ad23148bda2ba40bf00483561824067)) (q (ReplayFast.packedGroup 6 0x34380221fd82120df800606282c6064817e1dd8232478885a01d810219380320af8a3a0ce400f0008012007800a34380221fd82120de800645f823602081160bc8026389954a74e88624708f6a1ca96f65248fd259a9712596400b000801200780221fd899600f800a47c827e21a97022c2877e5bd875a46e864e1949b020038d2e3248caa5968f02431400f004800200f802200787f600291f209f97021df91ba0ee8b0a1ca800601b8e2a03681ca1ab899650d944a2ae966a5a0815a05a90f24fa90926a6400b0048002001803e1ab8022007899638891ca0058f6a529948e52596825d6917a011904a4138f9200291e21df802e3b88c5a0038c2e271899a22b8d8604f8c9e3fc8b4200e400f0048002001801600f86ae38891ca3da94a65a08022007800a00b8c5a4788996525917a4128fe24138046528969252495e261a87f634b8c923258c9e32a965a429850236c800e493847a05695de2a7400f2b28af23e8800d002c002002803e472899600186ae38880163da949645e904e529968201194a25a49492578898e1da8f9a34b8c963278aca50186fa4e2815a224924e25680ae01c400b000801200f91ca26580061ab8e220058f6a525917a413904a52996820119772524986a036802a5b7889607f83e2113904618f900253094ce4e593363ee87360024017000801200f91ca0018e221ab8022007899605f91e2263803629580163b88dba01594a65258c96327968245e904a4139a521da8f9a2b293b64b494ce641801900dc0221dd82c6064801e03b84060fa839e00d874d00fc012000801e00887f6265917e020803e08d80264fb82ba3b880420128052015872a324886201386b60de836608f8a3a66c40430008012008917e00f82360ae8ee2007808200989960108c9255080561df8c8604a405700091c274a4043004802245f804e0104053000823641f804a4708f6259b90f1013c012008801e0bd82f22ef954a1d9404b00480cd00fc02200f8235010c01200780221fd807d00fc01200080060368022007917e020899638980260ae8ee236e9492529949657896825dc8b8e411892a24b89822258c3600a81fe2338e963078a9e056834622f9342574909a38f400f0038d71005c0120078812064801e001820e0e1823212580e212882ee0184007004801e00880063438212014400700480020078022029898e0e087f6265803e00191ba0129492528986a59a969234b8c92327804e01482020e7836e00580561ca8041015c00200491ba26390fa5f890f25898f9e3e693b653f92ce0f384c611d8945014c0120e087f60de82ee0bc82fe56a82320c58859013c01200089960078022029838200191ba263804a528969234b8c921fd81921dd804321695aa1ac82f2010404b004800200880a66e6803e3b8838200191ba3d8403f00480220e0801e1fd820e00f9116458861205186be01340430cc8a3a0d9403f00482fa08388120de82ee0bc8119009c002004917e30b898e2c2812a42b954a67496fa4409cd5008c3a2000401f0e38001003c966256400700493ed000c012001834e00f91ee33c8d6235780023b0800e49a8b5644195ad003c012009801e00880060d3803e47b8cf23588d5e003800201282520739cb23bb8b5a2d580421e58105012c012001834e00f91ee655403f0e2803d011c0c6640404346f86aa38a80da02d403f001831d009c012001834e47b80023b082da3e3402300480060d391ee0008ec20a48f8d007c012001834e47b8286014401b113844600683d1002c34656e8482133400700480020028cf200191f60248ee20d6800f02280b9001c01200280023b080063b8835a08484f6231800e007802212688ee16b836e03d8271008ce1e2ec9472524949661a9772247892a260887a03680b216e95820d192d2323401f00480023b0800a0018ee2084835a13d8cf2064827209980120008ec200280063b882120d6819209c800e0e984221c5810a39289a9003c0120008ec20d6842236992f630195f9001c0120028cf20008ec2204820e0de800e47386aa01082f60bc8e1e2ec801e51c9492525966a5dc917a4128fe236f97aa46191de41f90c61d095f243c8e2e39889ae3bf855600180da0be401f0048cf208388120de82f20bb80420df80023b081920e180ee08c86120468076040866225f80325c682aa5ea400f0048cf2204820e0de80023b091e615697aa30996d257e8ada31b8621002c0120008ec20e291f60028ee233a835a64f8d5e72c8b562d48b9639795ad002c0121fc826e026886a1dd96f61d6864a1949991001db320744003000804a001834e06640070008026004804a00091e6655800631e8aea57e82f642a84e62db4007004804a33c80024798006204820e3ad837a0df9cb20bc82ae25f9689001c01200091e601281ce0028e2603680224718f62525977207f9b32529937e5a0949259a95e21a8987231688fa2e380061888c2e72c800e0078c1e256887a00f89f625b8aca) (ReplayFast.packedGroup 2 0x48022002800247c827e0cd8f19000c002004800600386ae007800a34380221fd82120df829e2658e2247280163da8116529949603692b65a0977245e82e2011904611381fe24a904a0a2863e3728b424a594be40040170048002007800a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit000356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z113:=zl 2 0 [3,6,10,18,34] (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z147:=zu 3 0 [2,7,19] (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z149:=zu 3 0 [2,11,19] (by decide)
  have Z150:=zu 3 0 [2,11,35] (by decide)
  have Z151:=zu 3 0 [2,19,35] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z153:=zu 3 0 [1,7,19] (by decide)
  have Z154:=zu 3 0 [1,7,35] (by decide)
  have Z155:=zu 3 0 [1,11,19] (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z250:=zu 5 0 [4,7,21] (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z257:=zu 5 0 [4,21,37] (by decide)
  have Z259:=zu 5 0 [7,1,21] (by decide)
  have Z260:=zu 5 0 [7,1,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z266:=zu 5 0 [1,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z275:=zu 5 1 [4,7,13] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z284:=zu 5 1 [7,1,13] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z287:=zu 5 1 [7,13,21] (by decide)
  have Z288:=zu 5 1 [7,13,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z303:=zu 6 0 [7,4,22] (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z306:=zu 6 0 [7,2,22] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z314:=zu 6 0 [4,14,22] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z316:=zu 6 0 [4,22,38] (by decide)
  have Z317:=zu 6 0 [2,14,22] (by decide)
  have Z319:=zu 6 0 [2,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z479:=zu 9 0 [1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z520:=zu 10 0 [11,2,26] (by decide)
  have Z538:=zl 10 0 [8,14,2,26,42] (by decide)
  have Z555:=zu 10 1 [14,2,26] (by decide)
  have Z556:=zu 10 1 [14,2,42] (by decide)
  have Z557:=zu 10 1 [14,26,42] (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z561:=zl 10 1 [11,8,14,26,42] (by decide)
  have Z562:=zl 10 1 [11,8,2,26,42] (by decide)
  have Z571:=zu 11 0 [10,15,27] (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z574:=zu 11 0 [10,3,43] (by decide)
  have Z575:=zu 11 0 [10,27,43] (by decide)
  have Z580:=zu 11 0 [9,3,43] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z583:=zu 11 0 [15,3,43] (by decide)
  have Z584:=zu 11 0 [15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z638:=zu 12 0 [4,28,44] (by decide)
  have Z646:=zu 12 1 [13,14,4] (by decide)
  have Z647:=zu 12 1 [13,14,28] (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z658:=zu 12 1 [14,4,28] (by decide)
  have Z659:=zu 12 1 [14,4,44] (by decide)
  have Z670:=zl 12 1 [14,8,4,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z705:=zu 13 1 [12,5,29] (by decide)
  have Z706:=zu 13 1 [12,5,45] (by decide)
  have Z707:=zu 13 1 [12,29,45] (by decide)
  have Z717:=zu 13 1 [5,29,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z734:=zu 14 0 [15,30,46] (by decide)
  have Z739:=zu 14 0 [12,6,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z762:=zu 14 1 [12,10,30] (by decide)
  have Z763:=zu 14 1 [12,10,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z765:=zu 14 1 [12,6,46] (by decide)
  have Z766:=zu 14 1 [12,30,46] (by decide)
  have Z768:=zu 14 1 [10,6,46] (by decide)
  have Z769:=zu 14 1 [10,30,46] (by decide)
  have Z771:=zl 14 1 [15,12,10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z895:=zu 17 0 [19,21,1] (by decide)
  have Z896:=zu 17 0 [19,21,49] (by decide)
  have Z897:=zu 17 0 [19,25,1] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z899:=zu 17 0 [19,1,49] (by decide)
  have Z901:=zu 17 0 [21,25,49] (by decide)
  have Z902:=zu 17 0 [21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z942:=zu 18 0 [19,22,2] (by decide)
  have Z943:=zu 18 0 [19,22,50] (by decide)
  have Z945:=zu 18 0 [19,26,50] (by decide)
  have Z946:=zu 18 0 [19,2,50] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z955:=zu 18 0 [22,2,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z1010:=zl 19 0 [18,17,23,27,3] (by decide)
  have Z1011:=zl 19 0 [18,17,23,27,51] (by decide)
  have Z1012:=zl 19 0 [18,17,23,3,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1015:=zl 19 0 [17,23,27,3,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1045:=zu 20 0 [21,22,4] (by decide)
  have Z1046:=zu 20 0 [21,22,52] (by decide)
  have Z1050:=zu 20 0 [21,28,4] (by decide)
  have Z1052:=zu 20 0 [21,4,52] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1058:=zu 20 0 [22,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1117:=zl 21 0 [20,23,17,29,53] (by decide)
  have Z1118:=zl 21 0 [20,23,17,5,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1120:=zl 21 0 [20,17,29,5,53] (by decide)
  have Z1121:=zl 21 0 [23,17,29,5,53] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1171:=zl 22 0 [23,20,18,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
  have Z1183:=zu 22 1 [23,30,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  intro h12 h14 h16 h24 h40 h116 h118
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u76 := (R u12 (m.sepC 11 (by decide)) 12)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u25 := (m.pinC 24 0 (by decide))
  have u89 := (m.pinC 24 1 (by decide))
  have u41 := (m.pinC 40 0 (by decide))
  have u105 := (m.pinC 40 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u54 := (R u118 (m.sepC 53 (by decide)) 118)
  have u9 := (m.forcedC 8 0 (by decide))
  have u73 := (m.forcedC 8 1 (by decide))
  have u78 := (R (m.filledC 13 (by decide)) u14 14)
  have u17 := (m.forcedC 16 0 (by decide))
  have u81 := (m.forcedC 16 1 (by decide))
  have u33 := (m.forcedC 32 0 (by decide))
  have u97 := (m.forcedC 32 1 (by decide))
  have u57 := (m.forcedC 56 0 (by decide))
  have u121 := (m.forcedC 56 1 (by decide))
  have b1 := C4Bank4242222x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have b25 := C4Bank4242222x25 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u25 (@R f) m.upC
  have b41 := C4Bank4242222x41 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u41 (@R f) m.upC
  have b49 := C4Bank4242222x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have b65 := C4Bank4242222x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have b89 := C4Bank4242222x89 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u89 (@R f) m.upC
  have b105 := C4Bank4242222x105 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u105 (@R f) m.upC
  have b113 := C4Bank4242222x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s688615 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (zl 58 0 [56,62,50,42,26] (by decide)) u57 57),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z946,(zb 40 2 (by decide)),Z946,Z946⟩,(zu 30 1 [28,14,62] (by decide)),b105.2.1.2.2.2⟩,⟨⟨(R Z191 u76 76),(zu 61 1 [60,57,29] (by decide)),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1148,(zb 60 5 (by decide)),Z1148,Z1148⟩,(zu 34 1 [38,42,2] (by decide)),(zu 46 1 [42,38,62] (by decide))⟩,⟨⟨Z331,(zu 63 1 [61,59,31] (by decide)),Z331,Z331⟩,b89.1.1.2.1.2,(zu 38 0 [36,34,46] (by decide)),(zu 51 0 [50,35,19] (by decide))⟩,⟨⟨Z658,(zb 20 4 (by decide)),Z658,Z658⟩,b89.2.2.1.1.1,b105.1.1.2.1.2,(zu 54 1 [55,52,62] (by decide))⟩⟩,⟨⟨⟨b65.1.2.1.1.2,(zl 59 0 [58,57,63,43,27] (by decide)),b65.1.2.1.1.2,b65.1.2.1.1.2⟩,⟨(R Z1010 u24 24),(zb 47 4 (by decide)),(R Z1010 u24 24),(R Z1010 u24 24)⟩,(zu 31 1 [30,27,23] (by decide)),(zu 45 0 [47,41,61] (by decide))⟩,⟨⟨b65.2.2.2.2.1,(zu 62 0 [58,46,30] (by decide)),b65.2.2.2.2.1,b65.2.2.2.2.1⟩,⟨Z1188,(m.filledC 14 (by decide)),Z1188,Z1188⟩,(zu 35 1 [39,43,3] (by decide)),(zu 47 1 [46,43,63] (by decide))⟩,⟨⟨(R u16 Z355 16),(m.conC 3 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,(zl 26 0 [27,30,18,10,58] (by decide)),(zu 38 1 [36,54,6] (by decide)),(R u118 b113.2.1.2.1 118)⟩,⟨⟨(R u16 Z734 16),(zb 24 4 (by decide)),(R u16 Z734 16),(R u16 Z734 16)⟩,(zu 29 0 [31,21,61] (by decide)),b41.2.1.2.1.1,(zl 54 1 [55,52,50,62,38] (by decide))⟩⟩,⟨⟨⟨b65.2.1.1.1.2,(zu 60 0 [61,62,52] (by decide)),b65.2.1.1.1.2,b65.2.1.1.1.2⟩,⟨Z1050,(zb 52 3 (by decide)),Z1050,Z1050⟩,(zu 33 0 [35,49,1] (by decide)),(R u78 (zu 45 1 [41,37,13] (by decide)) 78)⟩,⟨⟨(R u78 Z282 78),(zl 62 1 [63,58,54,46,30] (by decide)),(R u78 Z282 78),(R u78 Z282 78)⟩,(zu 23 1 [22,7,55] (by decide)),(zu 36 0 [44,52,4] (by decide)),(R (R u113 (R (R (zl 48 1 [49,50,52,56,32,16] (by decide)) u81 81) u97 97) 113) u121 121)⟩,⟨⟨Z459,(zb 7 1 (by decide)),Z459,Z459⟩,(R u12 (zu 27 0 [26,19,11] (by decide)) 12),(zu 39 1 [38,35,7] (by decide)),(R u118 (zu 53 1 [55,49,61] (by decide)) 118)⟩,⟨⟨Z776,(m.conC 11 (by decide)),Z776,Z776⟩,(R u78 (zu 29 1 [25,21,13] (by decide)) 78),(zu 43 0 [42,35,59] (by decide)),(R u118 (zu 55 1 [53,63,39] (by decide)) 118)⟩⟩,⟨⟨⟨Z154,(R (zl 60 1 [61,62,56,52,28] (by decide)) u121 121),Z154,Z154⟩,⟨Z1112,(zb 58 1 (by decide)),Z1112,Z1112⟩,(R (zl 33 1 [32,37,41,49,1] (by decide)) u97 97),(zu 46 0 [42,62,14] (by decide))⟩,⟨⟨Z306,(zu 63 0 [61,55,47] (by decide)),Z306,Z306⟩,(R (R u25 (R (R (zl 24 0 [25,26,28,16,8,56] (by decide)) u9 9) u17 17) 25) u57 57),(zu 37 0 [33,45,5] (by decide)),b49.2.1.2.2.1⟩,⟨⟨(R u16 (R u12 Z571 12) 16),(zb 17 1 (by decide)),(R u16 (R u12 Z571 12) 16),(R u16 (R u12 Z571 12) 16)⟩,(zu 27 1 [25,31,59] (by decide)),b41.1.1.1.1.2,(m.sepC 54 (by decide))⟩,⟨⟨Z899,(zb 36 2 (by decide)),Z899,Z899⟩,(zu 30 0 [26,22,62] (by decide)),(zu 43 1 [41,47,35] (by decide)),(zu 57 1 [59,61,41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(zu 58 1 [59,50,42] (by decide)),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97),(R (R (R (R u65 Z34 65) u73 73) u81 81) u97 97)⟩,⟨(R Z960 u17 17),(zb 42 0 (by decide)),(R Z960 u17 17),(R Z960 u17 17)⟩,(zu 30 1 [22,14,62] (by decide)),b105.2.2.1.2.2⟩,⟨⟨b1.2.1.2.2.2,(R u118 (zu 61 1 [63,53,29] (by decide)) 118),b1.2.1.2.2.2,b1.2.1.2.2.2⟩,⟨Z1167,(zb 61 2 (by decide)),Z1167,Z1167⟩,(m.sepC 35 (by decide)),(zl 46 1 [47,44,42,38,62] (by decide))⟩,⟨⟨Z335,(zu 63 1 [59,55,47] (by decide)),Z335,Z335⟩,b89.1.2.1.1.2,(R (zl 38 0 [39,36,34,46,54] (by decide)) u40 40),(zu 51 0 [49,59,35] (by decide))⟩,⟨⟨(R u78 Z703 78),(zb 21 2 (by decide)),(R u78 Z703 78),(R u78 Z703 78)⟩,b89.2.2.2.1.1,b105.1.2.1.1.2,(zu 54 1 [55,50,38] (by decide))⟩⟩,⟨⟨⟨Z87,(zu 59 1 [58,57,43] (by decide)),Z87,Z87⟩,⟨(R Z1015 u24 24),(zb 48 1 (by decide)),(R Z1015 u24 24),(R Z1015 u24 24)⟩,(zu 31 1 [29,23,63] (by decide)),(zu 45 1 [44,47,61] (by decide))⟩,⟨⟨Z250,(zl 62 0 [63,60,58,46,30] (by decide)),Z250,Z250⟩,⟨Z1197,(m.filledC 31 (by decide)),Z1197,Z1197⟩,(R (zl 35 1 [34,33,43,51,3] (by decide)) u116 116),(zu 47 1 [45,39,63] (by decide))⟩,⟨⟨Z385,(m.conC 5 (by decide)),Z385,Z385⟩,b89.2.1.1.1.1,(zu 38 1 [46,54,6] (by decide)),b113.2.2.1.2.1⟩,⟨⟨Z762,(zb 28 1 (by decide)),Z762,Z762⟩,(R (zl 29 0 [28,25,21,13,61] (by decide)) u14 14),b105.1.2.2.2.1,(m.sepC 55 (by decide))⟩⟩,⟨⟨⟨b65.2.1.2.1.2,(zu 60 0 [61,52,28] (by decide)),b65.2.1.2.1.2,b65.2.1.2.1.2⟩,⟨Z1058,(zb 55 1 (by decide)),Z1058,Z1058⟩,(R (zl 33 0 [32,35,41,49,1] (by decide)) u33 33),(m.sepC 46 (by decide))⟩,⟨⟨(R u78 Z287 78),(zu 63 0 [62,61,55] (by decide)),(R u78 Z287 78),(R u78 Z287 78)⟩,(zu 23 1 [21,31,7] (by decide)),(zu 36 1 [37,38,52] (by decide)),b49.1.2.1.1⟩,⟨⟨(R u78 Z503 78),(zb 7 5 (by decide)),(R u78 Z503 78),(R u78 Z503 78)⟩,(zu 27 0 [25,31,59] (by decide)),(zu 39 1 [37,35,47] (by decide)),(R u118 (zu 53 1 [55,61,21] (by decide)) 118)⟩,⟨⟨(R u16 Z785 16),(zb 33 5 (by decide)),(R u16 Z785 16),(R u16 Z785 16)⟩,(zl 29 1 [28,31,25,21,61] (by decide)),(zu 43 0 [41,47,59] (by decide)),(m.sepC 57 (by decide))⟩⟩,⟨⟨⟨(R u12 Z159 12),(zu 61 0 [60,57,45] (by decide)),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R Z1120 u54 54),(zb 58 5 (by decide)),(R Z1120 u54 54),(R Z1120 u54 54)⟩,(zu 34 0 [35,38,2] (by decide)),(zu 46 1 [47,44,38] (by decide))⟩,⟨⟨Z314,(zu 63 0 [55,47,31] (by decide)),Z314,Z314⟩,(R (R u89 (R (R (zl 24 1 [25,26,28,16,8,56] (by decide)) u73 73) u81 81) 89) u121 121),(R (R (zl 37 0 [39,33,45,53,5] (by decide)) u40 40) u54 54),b113.1.2.2.1⟩,⟨⟨(R u12 Z580 12),(zb 17 5 (by decide)),(R u12 Z580 12),(R u12 Z580 12)⟩,(R (zl 27 1 [26,25,31,11,59] (by decide)) u76 76),b105.1.1.1.1.2,(zu 54 0 [55,50,38] (by decide))⟩,⟨⟨(R Z908 u17 17),(zb 37 1 (by decide)),(R Z908 u17 17),(R Z908 u17 17)⟩,(zl 30 0 [28,26,22,14,62] (by decide)),(R (zl 43 1 [42,41,47,35,11] (by decide)) u76 76),(zu 57 1 [61,41,25] (by decide))⟩⟩⟩,⟨⟨⟨⟨b1.1.2.1.1.2,(zu 58 1 [62,50,26] (by decide)),b1.1.2.1.1.2,b1.1.2.1.1.2⟩,⟨Z969,(zb 46 1 (by decide)),Z969,Z969⟩,(m.sepC 31 (by decide)),b105.2.2.2.2.2.1⟩,⟨⟨b1.2.2.2.1.2,(zl 61 1 [60,63,57,45,29] (by decide)),b1.2.2.2.1.2,b1.2.2.2.1.2⟩,⟨(R Z1173 u24 24),(zb 62 0 (by decide)),(R Z1173 u24 24),(R Z1173 u24 24)⟩,(R (zl 35 0 [34,33,39,43,3] (by decide)) u40 40),(R u16 (zu 47 0 [46,43,15] (by decide)) 16)⟩,⟨⟨Z343,(zl 63 1 [62,61,59,55,47] (by decide)),Z343,Z343⟩,(zl 25 1 [27,29,17,9,57] (by decide)),(R (zl 38 0 [39,34,46,54,6] (by decide)) u40 40),(zu 51 0 [55,59,19] (by decide))⟩,⟨⟨(R u78 Z717 78),(zb 22 0 (by decide)),(R u78 Z717 78),(R u78 Z717 78)⟩,b89.2.2.2.2.2.2,(zl 41 1 [43,45,33,57,9] (by decide)),(zu 54 1 [55,38,22] (by decide))⟩⟩,⟨⟨⟨b1.2.1.1.2.2,(zu 59 1 [57,43,27] (by decide)),b1.2.1.1.2.2,b1.2.1.1.2.2⟩,⟨(R Z1038 u116 116),(zb 48 5 (by decide)),(R Z1038 u116 116),(R Z1038 u116 116)⟩,(R (zl 31 1 [30,29,27,15,63] (by decide)) u80 80),(R u78 (zu 45 1 [44,61,13] (by decide)) 78)⟩,⟨⟨Z260,(zu 62 1 [63,54,46] (by decide)),Z260,Z260⟩,⟨Z1228,(m.filledC 47 (by decide)),Z1228,Z1228⟩,(zu 36 0 [37,38,44] (by decide)),(R (zl 47 1 [46,43,39,63,15] (by decide)) u80 80)⟩,⟨⟨Z392,(m.conC 11 (by decide)),Z392,Z392⟩,b89.2.1.2.1.1,(zl 38 1 [39,36,46,54,6] (by decide)),b113.2.2.2.2.1⟩,⟨⟨Z766,(zb 30 1 (by decide)),Z766,Z766⟩,(R u78 (zu 29 1 [28,21,13] (by decide)) 78),b105.2.1.1.2.1,(R (R (R (zl 55 0 [54,53,63,39,23] (by decide)) u24 24) u40 40) u54 54)⟩⟩,⟨⟨⟨(R u12 Z146 12),(R (zl 60 0 [62,56,52,44,28] (by decide)) u57 57),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1071,(zb 55 4 (by decide)),Z1071,Z1071⟩,(zu 33 1 [35,37,1] (by decide)),(zu 46 0 [47,42,62] (by decide))⟩,⟨⟨(R u78 Z291 78),(zu 63 0 [62,59,47] (by decide)),(R u78 Z291 78),(R u78 Z291 78)⟩,(zu 23 1 [19,31,55] (by decide)),(zu 36 1 [38,52,4] (by decide)),(R u118 b113.1.1.2.1 118)⟩,⟨⟨(R u12 Z520 12),(zb 9 5 (by decide)),(R u12 Z520 12),(R u12 Z520 12)⟩,(R u12 (zu 27 0 [31,19,11] (by decide)) 12),(zu 39 1 [37,55,7] (by decide)),(R u118 (zu 53 1 [49,37,21] (by decide)) 118)⟩,⟨⟨(R u16 (R u12 Z796 12) 16),(zb 34 3 (by decide)),(R u16 (R u12 Z796 12) 16),(R u16 (R u12 Z796 12) 16)⟩,(zu 30 0 [31,26,22] (by decide)),(R u12 (zu 43 0 [41,59,11] (by decide)) 12),(zu 57 0 [59,49,41] (by decide))⟩⟩,⟨⟨⟨Z174,(zu 61 0 [63,45,29] (by decide)),Z174,Z174⟩,⟨(R u118 Z1128 118),(m.conC 8 (by decide)),(R u118 Z1128 118),(R u118 Z1128 118)⟩,(R (zl 34 0 [32,38,42,50,2] (by decide)) u33 33),(zu 46 1 [47,42,62] (by decide))⟩,⟨⟨Z319,(zu 63 1 [62,61,31] (by decide)),Z319,Z319⟩,b25.1.1.2.2.1,(R u118 (zu 37 1 [36,45,53] (by decide)) 118),b113.2.1.1.2.1⟩,⟨⟨(R u12 Z589 12),(zb 18 4 (by decide)),(R u12 Z589 12),(R u12 Z589 12)⟩,b25.2.1.2.2.2,b41.1.1.2.1.1,(zu 54 0 [55,38,22] (by decide))⟩,⟨⟨Z924,(zb 37 5 (by decide)),Z924,Z924⟩,(zu 30 1 [31,26,22] (by decide)),b41.2.1.2.2.2,(m.sepC 58 (by decide))⟩⟩⟩,⟨⟨⟨⟨b65.1.1.2.1.1,(m.sepC 59 (by decide)),b65.1.1.2.1.1,b65.1.1.2.1.1⟩,⟨(R Z986 u81 81),(zb 47 0 (by decide)),(R Z986 u81 81),(R Z986 u81 81)⟩,(R (zl 31 0 [30,29,27,23,63] (by decide)) u24 24),(zu 45 0 [44,47,37] (by decide))⟩,⟨⟨b65.2.2.1.1.2,(zu 62 0 [63,46,30] (by decide)),b65.2.2.1.1.2,b65.2.2.1.1.2⟩,⟨Z1182,(zb 62 4 (by decide)),Z1182,Z1182⟩,(zu 35 1 [34,33,43] (by decide)),(zu 47 1 [46,45,43] (by decide))⟩,⟨⟨Z349,(zb 0 1 (by decide)),Z349,Z349⟩,b25.2.1.1.1.2,(zu 38 1 [36,34,54] (by decide)),b49.2.2.2.1.2⟩,⟨⟨(R (R u78 Z721 78) u80 80),(zb 24 0 (by decide)),(R (R u78 Z721 78) u80 80),(R (R u78 Z721 78) u80 80)⟩,(zu 29 0 [28,31,61] (by decide)),b41.1.2.2.2.2,(zu 54 1 [50,62,38] (by decide))⟩⟩,⟨⟨⟨b65.1.2.2.1.2,(R (zl 59 1 [58,57,51,43,27] (by decide)) u116 116),b65.1.2.2.1.2,b65.1.2.2.1.2⟩,⟨Z1042,(zb 50 0 (by decide)),Z1042,Z1042⟩,(m.sepC 33 (by decide)),(zu 45 1 [47,37,61] (by decide))⟩,⟨⟨(R u78 Z275 78),(zl 62 1 [63,60,58,54,46] (by decide)),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1232,(m.filledC 62 (by decide)),Z1232,Z1232⟩,(zu 36 0 [37,44,4] (by decide)),(R (R u49 (R (R (zl 48 0 [49,50,52,56,32,16] (by decide)) u17 17) u33 33) 49) u57 57)⟩,⟨⟨(R Z401 u80 80),(zb 6 1 (by decide)),(R Z401 u80 80),(R Z401 u80 80)⟩,(m.sepC 27 (by decide)),(zu 39 1 [38,37,47] (by decide)),(R u118 (zu 53 1 [52,55,21] (by decide)) 118)⟩,⟨⟨(R Z772 u80 80),(zb 31 1 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,(zu 29 1 [31,25,61] (by decide)),(zl 42 1 [43,46,34,58,10] (by decide)),(R u118 (zu 55 1 [54,53,23] (by decide)) 118)⟩⟩,⟨⟨⟨(R u12 Z150 12),(zu 60 1 [61,52,28] (by decide)),(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1095,(zb 57 3 (by decide)),Z1095,Z1095⟩,(zu 33 1 [37,49,1] (by decide)),(zu 46 0 [44,38,62] (by decide))⟩,⟨⟨Z302,(zu 63 0 [62,47,31] (by decide)),Z302,Z302⟩,(zl 23 1 [22,21,19,7,55] (by decide)),(m.sepC 37 (by decide)),(m.sepC 50 (by decide))⟩,⟨⟨Z557,(zb 10 4 (by decide)),Z557,Z557⟩,(zu 27 1 [26,31,19] (by decide)),(zu 39 1 [47,55,7] (by decide)),(R u118 (zl 53 1 [52,55,49,37,21] (by decide)) 118)⟩,⟨⟨Z895,(zb 35 1 (by decide)),Z895,Z895⟩,(zu 30 0 [31,14,62] (by decide)),(R u12 (zu 43 0 [35,59,11] (by decide)) 12),(zu 57 0 [61,49,25] (by decide))⟩⟩,⟨⟨⟨Z183,(R (zl 61 0 [60,63,53,45,29] (by decide)) u54 54),Z183,Z183⟩,⟨(R u118 Z1137 118),(zb 60 1 (by decide)),(R u118 Z1137 118),(R u118 Z1137 118)⟩,(zu 34 1 [35,42,50] (by decide)),(zu 46 1 [47,62,14] (by decide))⟩,⟨⟨Z326,(zu 63 1 [62,55,31] (by decide)),Z326,Z326⟩,b25.1.2.1.2.2,(R u118 (zu 37 1 [39,53,5] (by decide)) 118),(zu 51 0 [50,55,35] (by decide))⟩,⟨⟨(R u78 Z647 78),(zb 19 2 (by decide)),(R u78 Z647 78),(R u78 Z647 78)⟩,b25.2.2.2.1.2,b41.1.2.1.2.1,(zu 54 0 [50,62,38] (by decide))⟩,⟨⟨Z941,(zb 38 4 (by decide)),Z941,Z941⟩,(zu 30 1 [31,22,62] (by decide)),b41.2.2.2.1.1,(zu 58 0 [59,50,42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨b65.1.1.1.1.1,(zu 58 1 [59,62,50] (by decide)),b65.1.1.1.1.1,b65.1.1.1.1.1⟩,⟨Z954,(zb 40 3 (by decide)),Z954,Z954⟩,(zu 30 1 [26,22,14] (by decide)),b105.2.2.1.1.1⟩,⟨⟨(R Z192 u76 76),(R u118 (zu 61 1 [60,53,45] (by decide)) 118),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1160,(zb 61 0 (by decide)),Z1160,Z1160⟩,(zu 34 1 [38,50,2] (by decide)),(zu 46 1 [42,38,14] (by decide))⟩,⟨⟨Z332,(zu 63 1 [61,55,47] (by decide)),Z332,Z332⟩,b89.1.1.2.2.1,(zu 38 0 [36,46,6] (by decide)),(zu 51 0 [49,55,59] (by decide))⟩,⟨⟨Z659,(zb 20 5 (by decide)),Z659,Z659⟩,b89.2.2.1.1.2,b105.1.1.2.2.1,(zu 54 1 [55,52,38] (by decide))⟩⟩,⟨⟨⟨b65.1.2.1.2.1,(zl 59 0 [58,57,51,43,27] (by decide)),b65.1.2.1.2.1,b65.1.2.1.2.1⟩,⟨(R Z1011 u24 24),(m.conC 10 (by decide)),(R Z1011 u24 24),(R Z1011 u24 24)⟩,(zu 31 1 [30,27,63] (by decide)),(zu 45 0 [47,37,61] (by decide))⟩,⟨⟨b65.2.2.2.2.2.1,(zu 62 0 [54,46,30] (by decide)),b65.2.2.2.2.2.1,b65.2.2.2.2.2.1⟩,⟨Z1189,(m.filledC 19 (by decide)),Z1189,Z1189⟩,(R (zl 35 1 [34,33,39,43,51] (by decide)) u116 116),(zu 47 1 [46,39,63] (by decide))⟩,⟨⟨(R (R Z376 u24 24) u40 40),(zb 0 4 (by decide)),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,b89.1.2.2.1.2,(zu 38 1 [34,46,54] (by decide)),(R u118 b113.2.1.2.2.1 118)⟩,⟨⟨Z739,(zb 24 5 (by decide)),Z739,Z739⟩,(zu 29 0 [25,21,61] (by decide)),b41.2.1.2.1.2,(zl 54 1 [55,52,50,62,22] (by decide))⟩⟩,⟨⟨⟨b65.2.1.1.2.1,(zu 60 0 [61,62,44] (by decide)),b65.2.1.1.2.1,b65.2.1.1.2.1⟩,⟨Z1052,(zb 54 2 (by decide)),Z1052,Z1052⟩,(zu 33 0 [37,41,1] (by decide)),(R u78 (zu 45 1 [41,61,13] (by decide)) 78)⟩,⟨⟨(R u78 Z284 78),(zl 62 1 [60,58,54,46,30] (by decide)),(R u78 Z284 78),(R u78 Z284 78)⟩,(zu 23 1 [21,19,31] (by decide)),(R (zl 36 0 [37,32,44,52,4] (by decide)) u33 33),(m.sepC 49 (by decide))⟩,⟨⟨Z479,(zb 7 2 (by decide)),Z479,Z479⟩,(zu 27 0 [26,19,59] (by decide)),(zu 39 1 [38,47,55] (by decide)),(R u118 (zu 53 1 [55,49,37] (by decide)) 118)⟩,⟨⟨(R u16 (R u12 Z782 12) 16),(zb 33 0 (by decide)),(R u16 (R u12 Z782 12) 16),(R u16 (R u12 Z782 12) 16)⟩,(zu 29 1 [25,21,61] (by decide)),(R u12 (zu 43 0 [42,35,11] (by decide)) 12),(R u118 (zu 55 1 [53,63,23] (by decide)) 118)⟩⟩,⟨⟨⟨(R u12 Z155 12),(R (zl 60 1 [61,56,52,44,28] (by decide)) u121 121),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R (R Z1117 u24 24) u54 54),(m.conC 2 (by decide)),(R (R Z1117 u24 24) u54 54),(R (R Z1117 u24 24) u54 54)⟩,(m.sepC 34 (by decide)),(zu 46 0 [38,62,14] (by decide))⟩,⟨⟨Z307,(zu 63 0 [61,55,31] (by decide)),Z307,Z307⟩,b89.1.1.1.1.1,(R (R (zl 37 0 [36,39,33,45,53] (by decide)) u40 40) u54 54),b49.2.1.2.2.2⟩,⟨⟨(R u12 Z573 12),(zb 17 2 (by decide)),(R u12 Z573 12),(R u12 Z573 12)⟩,(zu 27 1 [25,19,59] (by decide)),b41.1.1.1.2.1,(zu 54 0 [55,52,62] (by decide))⟩,⟨⟨Z901,(zb 36 3 (by decide)),Z901,Z901⟩,(zu 30 0 [26,14,62] (by decide)),(zu 43 1 [41,47,59] (by decide)),(zu 57 1 [59,61,25] (by decide))⟩⟩⟩,⟨⟨⟨⟨Z35,(zu 58 1 [59,50,26] (by decide)),Z35,Z35⟩,⟨(R Z962 u17 17),(zb 42 2 (by decide)),(R Z962 u17 17),(R Z962 u17 17)⟩,(zl 30 1 [31,28,26,22,14] (by decide)),b105.2.2.2.1.1⟩,⟨⟨b1.2.2.1.1.2,(R u118 (zu 61 1 [57,53,45] (by decide)) 118),b1.2.2.1.1.2,b1.2.2.1.1.2⟩,⟨(R Z1170 u24 24),(zb 61 3 (by decide)),(R Z1170 u24 24),(R Z1170 u24 24)⟩,(zu 35 0 [34,33,43] (by decide)),(zl 46 1 [44,42,38,62,14] (by decide))⟩,⟨⟨Z336,(zu 63 1 [59,55,31] (by decide)),Z336,Z336⟩,b89.1.2.1.2.1,(R (zl 38 0 [39,36,34,46,6] (by decide)) u40 40),(zu 51 0 [49,59,19] (by decide))⟩,⟨⟨(R u78 Z705 78),(zb 21 3 (by decide)),(R u78 Z705 78),(R u78 Z705 78)⟩,b89.2.2.2.1.2,b105.1.2.1.2.1,(zu 54 1 [55,50,22] (by decide))⟩⟩,⟨⟨⟨Z88,(zu 59 1 [58,57,27] (by decide)),Z88,Z88⟩,⟨Z1029,(zb 48 2 (by decide)),Z1029,Z1029⟩,(zu 31 1 [27,23,63] (by decide)),(R u78 (zu 45 1 [44,47,13] (by decide)) 78)⟩,⟨⟨Z251,(zl 62 0 [63,60,54,46,30] (by decide)),Z251,Z251⟩,⟨Z1198,(m.filledC 35 (by decide)),Z1198,Z1198⟩,(R (zl 35 1 [34,39,43,51,3] (by decide)) u116 116),(R (zl 47 1 [46,45,43,39,15] (by decide)) u80 80)⟩,⟨⟨Z386,(m.conC 7 (by decide)),Z386,Z386⟩,b89.2.1.1.1.2,(zl 38 1 [39,36,34,46,54] (by decide)),b113.2.2.1.2.2⟩,⟨⟨Z763,(zb 29 0 (by decide)),Z763,Z763⟩,(zu 29 1 [28,31,21] (by decide)),b105.1.2.2.2.2,(R (R (zl 55 0 [54,53,51,63,39] (by decide)) u40 40) u54 54)⟩⟩,⟨⟨⟨b65.2.1.2.2.1,(zu 60 0 [62,52,44] (by decide)),b65.2.1.2.2.1,b65.2.1.2.2.1⟩,⟨(R Z1067 u17 17),(zb 55 2 (by decide)),(R Z1067 u17 17),(R Z1067 u17 17)⟩,(R (zl 33 0 [32,37,41,49,1] (by decide)) u33 33),(zu 46 0 [47,44,38] (by decide))⟩,⟨⟨(R u78 Z288 78),(zu 63 0 [62,61,47] (by decide)),(R u78 Z288 78),(R u78 Z288 78)⟩,(zu 23 1 [21,31,55] (by decide)),(zu 36 1 [37,38,4] (by decide)),b49.1.2.1.2.1⟩,⟨⟨(R u78 Z504 78),(zb 9 0 (by decide)),(R u78 Z504 78),(R u78 Z504 78)⟩,(R u12 (zu 27 0 [25,19,11] (by decide)) 12),(zu 39 1 [37,35,7] (by decide)),(R u118 (zu 53 1 [55,37,21] (by decide)) 118)⟩,⟨⟨(R u16 Z787 16),(zb 34 0 (by decide)),(R u16 Z787 16),(R u16 Z787 16)⟩,(m.sepC 30 (by decide)),(R u12 (zu 43 0 [41,47,11] (by decide)) 12),(zu 57 0 [59,61,49] (by decide))⟩⟩,⟨⟨⟨Z160,(zu 61 0 [60,57,29] (by decide)),Z160,Z160⟩,⟨(R (R Z1121 u24 24) u54 54),(zb 59 0 (by decide)),(R (R Z1121 u24 24) u54 54),(R (R Z1121 u24 24) u54 54)⟩,(zu 34 0 [35,42,50] (by decide)),(zu 46 1 [47,44,62] (by decide))⟩,⟨⟨Z315,(zl 63 0 [62,61,55,47,31] (by decide)),Z315,Z315⟩,(m.sepC 25 (by decide)),(R u118 (zu 37 1 [36,39,53] (by decide)) 118),b113.1.2.2.2.1⟩,⟨⟨(R u16 (R u12 Z582 12) 16),(zb 18 0 (by decide)),(R u16 (R u12 Z582 12) 16),(R u16 (R u12 Z582 12) 16)⟩,(R (zl 27 1 [26,25,19,11,59] (by decide)) u76 76),b105.1.1.1.2.1,(zu 54 0 [55,50,22] (by decide))⟩,⟨⟨Z920,(zb 37 2 (by decide)),Z920,Z920⟩,(zu 30 1 [31,28,22] (by decide)),(R (zl 43 1 [42,41,47,59,11] (by decide)) u76 76),(R (zl 57 1 [56,59,61,49,25] (by decide)) u121 121)⟩⟩⟩,⟨⟨⟨⟨b1.1.2.1.2.2,(zu 58 1 [62,42,26] (by decide)),b1.1.2.1.2.2,b1.1.2.1.2.2⟩,⟨Z971,(zb 46 2 (by decide)),Z971,Z971⟩,(R u16 (zu 31 0 [30,29,15] (by decide)) 16),b105.2.2.2.2.2.2⟩,⟨⟨b1.2.2.2.2.2.2,(m.sepC 62 (by decide)),b1.2.2.2.2.2.2,b1.2.2.2.2.2.2⟩,⟨Z1175,(m.conC 6 (by decide)),Z1175,Z1175⟩,(R (zl 35 0 [34,33,39,51,3] (by decide)) u40 40),(R u16 (zu 47 0 [45,43,15] (by decide)) 16)⟩,⟨⟨Z344,(zl 63 1 [62,61,59,55,31] (by decide)),Z344,Z344⟩,(m.sepC 26 (by decide)),(zl 38 0 [36,34,46,54,6] (by decide)),(zu 51 0 [55,35,19] (by decide))⟩,⟨⟨(R (R u78 Z718 78) u80 80),(zb 22 1 (by decide)),(R (R u78 Z718 78) u80 80),(R (R u78 Z718 78) u80 80)⟩,(zl 28 1 [29,30,20,12,60] (by decide)),(m.sepC 42 (by decide)),(zu 54 1 [52,62,38] (by decide))⟩⟩,⟨⟨⟨b1.2.1.2.1.1,(R (zl 59 1 [58,57,63,51,43] (by decide)) u116 116),b1.2.1.2.1.1,b1.2.1.2.1.1⟩,⟨(R Z1039 u116 116),(zb 49 1 (by decide)),(R Z1039 u116 116),(R Z1039 u116 116)⟩,(R (zl 31 1 [30,29,23,15,63] (by decide)) u80 80),(zu 45 1 [47,41,37] (by decide))⟩,⟨⟨Z263,(zu 62 1 [63,54,30] (by decide)),Z263,Z263⟩,⟨Z1229,(m.filledC 55 (by decide)),Z1229,Z1229⟩,(zu 36 0 [37,38,52] (by decide)),(R (zl 47 1 [45,43,39,63,15] (by decide)) u80 80)⟩,⟨⟨Z395,(zb 2 0 (by decide)),Z395,Z395⟩,b89.2.1.2.1.2,(zl 38 1 [39,34,46,54,6] (by decide)),b113.2.2.2.2.2⟩,⟨⟨Z768,(zb 30 2 (by decide)),Z768,Z768⟩,(R u78 (zu 29 1 [28,13,61] (by decide)) 78),b105.2.1.1.2.2,(R (R (zl 55 0 [54,51,63,39,23] (by decide)) u24 24) u40 40)⟩⟩,⟨⟨⟨Z147,(zu 60 1 [61,62,52] (by decide)),Z147,Z147⟩,⟨Z1072,(zb 55 5 (by decide)),Z1072,Z1072⟩,(zu 33 1 [35,41,49] (by decide)),(zu 46 0 [47,38,62] (by decide))⟩,⟨⟨(R u78 Z293 78),(zu 63 0 [62,59,31] (by decide)),(R u78 Z293 78),(R u78 Z293 78)⟩,(zu 23 1 [19,7,55] (by decide)),(R (zl 36 1 [37,38,32,52,4] (by decide)) u97 97),(R u118 b113.1.1.2.2.1 118)⟩,⟨⟨(R Z538 u9 9),(zb 10 0 (by decide)),(R Z538 u9 9),(R Z538 u9 9)⟩,(zu 27 0 [31,19,59] (by decide)),(zu 39 1 [35,47,55] (by decide)),(R u118 (zu 53 1 [61,37,21] (by decide)) 118)⟩,⟨⟨(R u16 Z797 16),(zb 34 4 (by decide)),(R u16 Z797 16),(R u16 Z797 16)⟩,(zu 30 0 [31,26,62] (by decide)),(zu 43 0 [47,35,59] (by decide)),(zu 57 0 [59,49,25] (by decide))⟩⟩,⟨⟨⟨Z177,(zu 61 0 [57,45,29] (by decide)),Z177,Z177⟩,⟨(R u118 Z1130 118),(zb 59 3 (by decide)),(R u118 Z1130 118),(R u118 Z1130 118)⟩,(zu 34 1 [35,38,42] (by decide)),(zu 46 1 [47,42,14] (by decide))⟩,⟨⟨Z320,(zu 63 1 [62,59,47] (by decide)),Z320,Z320⟩,b25.1.1.2.2.2,(zu 37 1 [36,45,5] (by decide)),b113.2.1.1.2.2⟩,⟨⟨Z618,(zb 18 5 (by decide)),Z618,Z618⟩,b25.2.2.1.1.1,b41.1.1.2.1.2,(zu 54 0 [52,62,38] (by decide))⟩,⟨⟨(R Z933 u81 81),(zb 38 0 (by decide)),(R Z933 u81 81),(R Z933 u81 81)⟩,(zu 30 1 [31,26,14] (by decide)),b41.2.2.1.1.1,(zu 58 0 [59,62,50] (by decide))⟩⟩⟩,⟨⟨⟨⟨b65.1.1.2.1.2,(zu 59 0 [58,57,27] (by decide)),b65.1.1.2.1.2,b65.1.1.2.1.2⟩,⟨(R Z988 u81 81),(zb 47 1 (by decide)),(R Z988 u81 81),(R Z988 u81 81)⟩,(zu 31 1 [30,29,27] (by decide)),(zu 45 0 [44,47,61] (by decide))⟩,⟨⟨b65.2.2.1.2.2,(zu 62 0 [60,58,54] (by decide)),b65.2.2.1.2.2,b65.2.2.1.2.2⟩,⟨Z1183,(zb 62 5 (by decide)),Z1183,Z1183⟩,(zu 35 1 [34,33,3] (by decide)),(zu 47 1 [46,45,39] (by decide))⟩,⟨⟨Z350,(m.conC 1 (by decide)),Z350,Z350⟩,b25.2.1.1.2.2,(zu 38 1 [36,34,6] (by decide)),b49.2.2.2.2.1⟩,⟨⟨(R u78 Z722 78),(zb 24 1 (by decide)),(R u78 Z722 78),(R u78 Z722 78)⟩,(zu 29 0 [28,21,61] (by decide)),b41.2.1.1.1.2,(zu 54 1 [50,62,22] (by decide))⟩⟩,⟨⟨⟨b65.1.2.2.2.1,(R (zl 59 1 [58,63,51,43,27] (by decide)) u116 116),b65.1.2.2.2.1,b65.1.2.2.2.1⟩,⟨Z1044,(zb 50 2 (by decide)),Z1044,Z1044⟩,(zu 33 0 [35,37,41] (by decide)),(R u78 (zu 45 1 [47,37,13] (by decide)) 78)⟩,⟨⟨Z276,(zl 62 1 [63,60,58,54,30] (by decide)),Z276,Z276⟩,(zu 23 1 [22,19,7] (by decide)),(zu 36 0 [37,52,4] (by decide)),b113.1.1.1.1⟩,⟨⟨(R Z403 u80 80),(zb 6 2 (by decide)),(R Z403 u80 80),(R Z403 u80 80)⟩,(zu 27 0 [26,31,19] (by decide)),(zu 39 1 [38,37,7] (by decide)),(R u118 (zu 53 1 [52,61,37] (by decide)) 118)⟩,⟨⟨(R Z773 u80 80),(zb 31 2 (by decide)),(R Z773 u80 80),(R Z773 u80 80)⟩,(R u78 (zu 29 1 [31,21,13] (by decide)) 78),(m.sepC 43 (by decide)),(zu 55 1 [54,63,39] (by decide))⟩⟩,⟨⟨⟨Z151,(zu 60 1 [61,44,28] (by decide)),Z151,Z151⟩,⟨Z1100,(zb 57 4 (by decide)),Z1100,Z1100⟩,(R (zl 33 1 [32,35,37,41,1] (by decide)) u97 97),(zu 46 0 [44,38,14] (by decide))⟩,⟨⟨Z303,(zu 63 0 [61,59,55] (by decide)),Z303,Z303⟩,b25.1.1.1.1.1,(zu 37 0 [36,33,45] (by decide)),b49.1.2.2.2.2⟩,⟨⟨(R (R Z559 u73 73) u76 76),(zb 11 5 (by decide)),(R (R Z559 u73 73) u76 76),(R (R Z559 u73 73) u76 76)⟩,(zu 27 1 [26,31,59] (by decide)),(zl 39 1 [38,37,35,47,55] (by decide)),(R u118 (zl 53 1 [52,55,61,37,21] (by decide)) 118)⟩,⟨⟨Z896,(zb 35 2 (by decide)),Z896,Z896⟩,(zu 30 0 [28,22,14] (by decide)),(zu 43 1 [42,47,35] (by decide)),(R (zl 57 0 [56,59,49,41,25] (by decide)) u57 57)⟩⟩,⟨⟨⟨Z186,(R (zl 61 0 [60,57,53,45,29] (by decide)) u54 54),Z186,Z186⟩,⟨(R u118 Z1139 118),(m.conC 1 (by decide)),(R u118 Z1139 118),(R u118 Z1139 118)⟩,(zu 34 1 [35,42,2] (by decide)),(zu 46 1 [44,38,62] (by decide))⟩,⟨⟨Z328,(zu 63 1 [62,47,31] (by decide)),Z328,Z328⟩,(zl 25 0 [27,29,17,9,57] (by decide)),(R u118 (zu 37 1 [45,53,5] (by decide)) 118),(zu 51 0 [50,55,19] (by decide))⟩,⟨⟨(R u78 Z648 78),(zb 19 3 (by decide)),(R u78 Z648 78),(R u78 Z648 78)⟩,b25.2.2.2.2.2.1,b41.1.2.1.2.2,(zu 54 0 [50,62,22] (by decide))⟩,⟨⟨Z942,(zb 38 5 (by decide)),Z942,Z942⟩,(zu 30 1 [31,14,62] (by decide)),b41.2.2.2.2.1,(zu 58 0 [59,50,26] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨b65.1.1.1.1.2,(zu 58 1 [59,62,42] (by decide)),b65.1.1.1.1.2,b65.1.1.1.1.2⟩,⟨Z955,(zb 40 4 (by decide)),Z955,Z955⟩,(zu 30 1 [26,22,62] (by decide)),b105.2.2.1.1.2⟩,⟨⟨(R Z193 u76 76),(R u118 (zu 61 1 [60,53,29] (by decide)) 118),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1162,(zb 61 1 (by decide)),Z1162,Z1162⟩,(R (zl 34 1 [35,32,42,50,2] (by decide)) u97 97),(zu 46 1 [42,62,14] (by decide))⟩,⟨⟨Z333,(zu 63 1 [61,55,31] (by decide)),Z333,Z333⟩,b89.1.1.2.2.2,(zu 38 0 [34,46,6] (by decide)),(zu 51 0 [49,55,35] (by decide))⟩,⟨⟨(R Z670 u73 73),(zb 21 0 (by decide)),(R Z670 u73 73),(R Z670 u73 73)⟩,b89.2.2.1.2.1,b105.1.1.2.2.2,(zu 54 1 [55,52,22] (by decide))⟩⟩,⟨⟨⟨b65.1.2.1.2.2,(zl 59 0 [58,63,51,43,27] (by decide)),b65.1.2.1.2.2,b65.1.2.1.2.2⟩,⟨(R Z1012 u24 24),(zb 47 5 (by decide)),(R Z1012 u24 24),(R Z1012 u24 24)⟩,(zu 31 1 [30,23,63] (by decide)),(zu 45 0 [41,37,61] (by decide))⟩,⟨⟨Z244,(zl 62 0 [63,60,58,54,46] (by decide)),Z244,Z244⟩,⟨Z1195,(m.filledC 21 (by decide)),Z1195,Z1195⟩,(zl 35 1 [34,33,39,43,3] (by decide)),(zu 47 1 [45,43,39] (by decide))⟩,⟨⟨Z380,(m.conC 4 (by decide)),Z380,Z380⟩,b89.1.2.2.2.1,(zu 38 1 [34,46,6] (by decide)),(R u118 b113.2.1.2.2.2 118)⟩,⟨⟨Z750,(zb 25 5 (by decide)),Z750,Z750⟩,(R (zl 29 0 [28,31,25,21,13] (by decide)) u14 14),(zl 42 0 [43,46,34,58,10] (by decide)),(zl 54 1 [55,52,50,38,22] (by decide))⟩⟩,⟨⟨⟨b65.2.1.1.2.2,(zu 60 0 [61,62,28] (by decide)),b65.2.1.1.2.2,b65.2.1.1.2.2⟩,⟨Z1056,(m.conC 3 (by decide)),Z1056,Z1056⟩,(zu 33 0 [37,49,1] (by decide)),(R u78 (zu 45 1 [37,61,13] (by decide)) 78)⟩,⟨⟨Z285,(m.sepC 63 (by decide)),Z285,Z285⟩,(zu 23 1 [21,19,7] (by decide)),(R (zl 36 0 [38,32,44,52,4] (by decide)) u33 33),b49.1.1.2.1⟩,⟨⟨(R (R Z484 u9 9) u14 14),(zb 7 3 (by decide)),(R (R Z484 u9 9) u14 14),(R (R Z484 u9 9) u14 14)⟩,(R u12 (zu 27 0 [26,11,59] (by decide)) 12),(zu 39 1 [38,47,7] (by decide)),(R u118 (zu 53 1 [55,49,21] (by decide)) 118)⟩,⟨⟨(R u16 (R u12 Z783 12) 16),(zb 33 3 (by decide)),(R u16 (R u12 Z783 12) 16),(R u16 (R u12 Z783 12) 16)⟩,(R u78 (zu 29 1 [25,13,61] (by decide)) 78),(R u12 (zu 43 0 [42,59,11] (by decide)) 12),(R u118 (zu 55 1 [53,39,23] (by decide)) 118)⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (zl 60 1 [62,56,52,44,28] (by decide)) u121 121),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R (R Z1118 u24 24) u54 54),(zb 58 3 (by decide)),(R (R Z1118 u24 24) u54 54),(R (R Z1118 u24 24) u54 54)⟩,(zu 34 0 [35,38,42] (by decide)),(zl 46 0 [47,44,42,38,14] (by decide))⟩,⟨⟨Z309,(zu 63 0 [59,55,47] (by decide)),Z309,Z309⟩,b89.1.1.1.1.2,(R (R (zl 37 0 [36,39,33,53,5] (by decide)) u40 40) u54 54),b49.2.2.1.1⟩,⟨⟨(R u12 Z574 12),(zb 17 3 (by decide)),(R u12 Z574 12),(R u12 Z574 12)⟩,(zu 27 1 [31,19,59] (by decide)),(R (R u41 (R (R (zl 40 0 [41,42,44,32,56,8] (by decide)) u9 9) u33 33) 41) u57 57),(zu 54 0 [55,52,38] (by decide))⟩,⟨⟨Z902,(zb 36 4 (by decide)),Z902,Z902⟩,(zu 30 0 [22,14,62] (by decide)),(zu 43 1 [41,35,59] (by decide)),(zu 57 1 [59,41,25] (by decide))⟩⟩⟩,⟨⟨⟨⟨b1.1.1.2.1.2,(zu 58 1 [59,42,26] (by decide)),b1.1.1.2.1.2,b1.1.1.2.1.2⟩,⟨Z967,(zb 44 1 (by decide)),Z967,Z967⟩,(zl 30 1 [31,28,26,22,62] (by decide)),b105.2.2.2.1.2⟩,⟨⟨b1.2.2.1.2.1,(R u118 (zu 61 1 [57,53,29] (by decide)) 118),b1.2.2.1.2.1,b1.2.2.1.2.1⟩,⟨(R Z1171 u24 24),(zb 61 4 (by decide)),(R Z1171 u24 24),(R Z1171 u24 24)⟩,(zu 35 0 [34,43,3] (by decide)),(m.sepC 47 (by decide))⟩,⟨⟨Z340,(zu 63 1 [59,47,31] (by decide)),Z340,Z340⟩,b89.1.2.1.2.2,(R (zl 38 0 [39,36,34,54,6] (by decide)) u40 40),(zu 51 0 [49,35,19] (by decide))⟩,⟨⟨(R u78 Z706 78),(zb 21 4 (by decide)),(R u78 Z706 78),(R u78 Z706 78)⟩,b89.2.2.2.2.1,b105.1.2.1.2.2,(zu 54 1 [55,62,38] (by decide))⟩⟩,⟨⟨⟨b1.2.1.1.1.1,(zu 59 1 [58,43,27] (by decide)),b1.2.1.1.1.1,b1.2.1.1.1.1⟩,⟨Z1036,(zb 48 3 (by decide)),Z1036,Z1036⟩,(R (zl 31 1 [30,29,27,23,15] (by decide)) u80 80),(zu 45 1 [44,37,61] (by decide))⟩,⟨⟨Z257,(zl 62 0 [63,58,54,46,30] (by decide)),Z257,Z257⟩,⟨Z1199,(m.filledC 37 (by decide)),Z1199,Z1199⟩,(R (zl 35 1 [33,39,43,51,3] (by decide)) u116 116),(R (zl 47 1 [46,45,43,63,15] (by decide)) u80 80)⟩,⟨⟨Z389,(m.conC 8 (by decide)),Z389,Z389⟩,b89.2.1.1.2.1,(zl 38 1 [39,36,34,46,6] (by decide)),b113.2.2.2.1.1⟩,⟨⟨Z764,(zb 29 2 (by decide)),Z764,Z764⟩,(R u78 (zu 29 1 [28,31,13] (by decide)) 78),b105.2.1.1.1.1,(R (R (zl 55 0 [54,53,51,63,23] (by decide)) u24 24) u54 54)⟩⟩,⟨⟨⟨Z139,(zu 60 0 [52,44,28] (by decide)),Z139,Z139⟩,⟨(R Z1068 u17 17),(zb 55 3 (by decide)),(R Z1068 u17 17),(R Z1068 u17 17)⟩,(zu 33 1 [35,37,41] (by decide)),(zu 46 0 [47,44,62] (by decide))⟩,⟨⟨Z289,(zu 63 0 [62,61,31] (by decide)),Z289,Z289⟩,(zu 23 1 [21,7,55] (by decide)),(zu 36 1 [37,44,4] (by decide)),b49.1.2.1.2.2⟩,⟨⟨(R (R Z509 u73 73) u76 76),(zb 9 3 (by decide)),(R (R Z509 u73 73) u76 76),(R (R Z509 u73 73) u76 76)⟩,(zu 27 0 [25,19,59] (by decide)),(zu 39 1 [37,47,55] (by decide)),(R u118 (zu 53 1 [49,61,37] (by decide)) 118)⟩,⟨⟨(R u16 (R u12 Z794 12) 16),(zb 34 1 (by decide)),(R u16 (R u12 Z794 12) 16),(R u16 (R u12 Z794 12) 16)⟩,(zu 30 0 [31,28,22] (by decide)),(zu 43 0 [41,35,59] (by decide)),(zu 57 0 [59,61,41] (by decide))⟩⟩,⟨⟨⟨(R u12 Z161 12),(zu 61 0 [60,45,29] (by decide)),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u118 Z1125 118),(zb 59 1 (by decide)),(R u118 Z1125 118),(R u118 Z1125 118)⟩,(zu 34 0 [35,50,2] (by decide)),(zu 46 1 [47,44,14] (by decide))⟩,⟨⟨Z316,(zu 63 1 [62,61,59] (by decide)),Z316,Z316⟩,b25.1.1.1.2.2,(zu 37 1 [36,33,45] (by decide)),b113.1.2.2.2.2⟩,⟨⟨(R u16 (R u12 Z583 12) 16),(zb 18 1 (by decide)),(R u16 (R u12 Z583 12) 16),(R u16 (R u12 Z583 12) 16)⟩,(R (zl 27 1 [25,31,19,11,59] (by decide)) u76 76),(R (R u105 (R (R (zl 40 1 [41,42,44,32,56,8] (by decide)) u73 73) u97 97) 105) u121 121),(zu 54 0 [55,62,38] (by decide))⟩,⟨⟨Z921,(zb 37 3 (by decide)),Z921,Z921⟩,(zu 30 1 [31,28,14] (by decide)),(R (zl 43 1 [42,41,35,59,11] (by decide)) u76 76),(R (zl 57 1 [56,59,49,41,25] (by decide)) u121 121)⟩⟩⟩,⟨⟨⟨⟨b1.1.2.2.1.1,(R (zl 58 1 [59,56,50,42,26] (by decide)) u121 121),b1.1.2.2.1.1,b1.1.2.2.1.1⟩,⟨Z980,(zb 46 4 (by decide)),Z980,Z980⟩,(R u16 (zu 31 0 [30,27,15] (by decide)) 16),(zl 44 1 [45,46,36,60,12] (by decide))⟩,⟨⟨b65.2.1.2.2.2,(zu 62 0 [63,58,54] (by decide)),b65.2.1.2.2.2,b65.2.1.2.2.2⟩,⟨Z1177,(zb 62 2 (by decide)),Z1177,Z1177⟩,(R (zl 35 0 [34,39,43,51,3] (by decide)) u40 40),(R u16 (zu 47 0 [43,63,15] (by decide)) 16)⟩,⟨⟨Z345,(zb 0 0 (by decide)),Z345,Z345⟩,b25.1.2.2.2.1,(zu 38 1 [39,46,54] (by decide)),(zu 51 0 [59,35,19] (by decide))⟩,⟨⟨(R (R u78 Z719 78) u80 80),(zb 22 2 (by decide)),(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,(m.sepC 29 (by decide)),b41.1.2.2.1.2,(zu 54 1 [52,62,22] (by decide))⟩⟩,⟨⟨⟨b1.2.1.2.2.1,(R (zl 59 1 [58,57,63,51,27] (by decide)) u116 116),b1.2.1.2.2.1,b1.2.1.2.2.1⟩,⟨(R Z1040 u116 116),(zb 49 2 (by decide)),(R Z1040 u116 116),(R Z1040 u116 116)⟩,(R (zl 31 1 [30,27,23,15,63] (by decide)) u80 80),(zu 45 1 [47,41,61] (by decide))⟩,⟨⟨Z266,(zu 62 1 [60,58,30] (by decide)),Z266,Z266⟩,⟨Z1230,(m.filledC 59 (by decide)),Z1230,Z1230⟩,(zu 36 0 [37,38,4] (by decide)),b49.1.1.1.1⟩,⟨⟨Z398,(m.conC 6 (by decide)),Z398,Z398⟩,b89.2.1.2.2.1,(zl 38 1 [36,34,46,54,6] (by decide)),(R u118 (zu 53 1 [52,55,61] (by decide)) 118)⟩,⟨⟨Z769,(m.conC 5 (by decide)),Z769,Z769⟩,(zu 29 1 [31,25,21] (by decide)),b105.2.1.2.1.2,(R (R (R (zl 55 0 [53,51,63,39,23] (by decide)) u24 24) u40 40) u54 54)⟩⟩,⟨⟨⟨Z148,(zu 60 1 [61,62,44] (by decide)),Z148,Z148⟩,⟨(R Z1093 u81 81),(zb 57 0 (by decide)),(R Z1093 u81 81),(R Z1093 u81 81)⟩,(zu 33 1 [37,41,49] (by decide)),(zu 46 0 [47,38,14] (by decide))⟩,⟨⟨Z296,(zu 63 0 [62,55,47] (by decide)),Z296,Z296⟩,(zu 23 1 [31,7,55] (by decide)),(R (zl 36 1 [37,32,44,52,4] (by decide)) u97 97),(R u118 b113.1.1.2.2.2 118)⟩,⟨⟨Z555,(zb 10 1 (by decide)),Z555,Z555⟩,(R u12 (zu 27 0 [31,11,59] (by decide)) 12),(zu 39 1 [35,47,7] (by decide)),(R u118 (zl 53 1 [52,55,49,61,37] (by decide)) 118)⟩,⟨⟨Z883,(zb 34 5 (by decide)),Z883,Z883⟩,(zu 30 0 [31,22,14] (by decide)),(R u12 (zu 43 0 [47,35,11] (by decide)) 12),(zu 57 0 [59,41,25] (by decide))⟩⟩,⟨⟨⟨Z179,(R (zl 61 0 [60,63,57,53,45] (by decide)) u54 54),Z179,Z179⟩,⟨(R u118 Z1131 118),(zb 59 4 (by decide)),(R u118 Z1131 118),(R u118 Z1131 118)⟩,(zu 34 1 [35,38,50] (by decide)),(zu 46 1 [47,38,62] (by decide))⟩,⟨⟨Z321,(zu 63 1 [62,59,31] (by decide)),Z321,Z321⟩,b25.1.2.1.1.2,(R u118 (zu 37 1 [36,53,5] (by decide)) 118),(R (zl 50 1 [51,54,58,34,18] (by decide)) u116 116)⟩,⟨⟨Z638,(zb 19 0 (by decide)),Z638,Z638⟩,b25.2.2.1.2.1,b41.1.1.2.2.2,(zu 54 0 [52,62,22] (by decide))⟩,⟨⟨(R Z934 u81 81),(zb 38 1 (by decide)),(R Z934 u81 81),(R Z934 u81 81)⟩,(zu 30 1 [31,26,62] (by decide)),b41.2.2.1.1.2,(zu 58 0 [59,62,42] (by decide))⟩⟩⟩,⟨⟨⟨⟨b65.1.1.2.2.1,(zl 59 0 [58,57,63,51,43] (by decide)),b65.1.1.2.2.1,b65.1.1.2.2.1⟩,⟨Z989,(zb 47 2 (by decide)),Z989,Z989⟩,(zu 31 1 [30,29,23] (by decide)),(zu 45 0 [44,37,61] (by decide))⟩,⟨⟨b65.2.2.2.1.1,(zu 62 0 [60,58,46] (by decide)),b65.2.2.2.1.1,b65.2.2.2.1.1⟩,⟨Z1184,(zb 63 1 (by decide)),Z1184,Z1184⟩,(zu 35 1 [34,43,3] (by decide)),(zu 47 1 [46,45,63] (by decide))⟩,⟨⟨Z352,(zb 0 2 (by decide)),Z352,Z352⟩,b25.2.1.2.1.1,(zu 38 1 [36,46,54] (by decide)),b49.2.2.2.2.2⟩,⟨⟨(R (R u78 Z723 78) u80 80),(zb 24 2 (by decide)),(R (R u78 Z723 78) u80 80),(R (R u78 Z723 78) u80 80)⟩,(zu 29 0 [31,25,21] (by decide)),b41.2.1.1.2.1,(zu 54 1 [50,38,22] (by decide))⟩⟩,⟨⟨⟨b65.1.2.2.2.2,(R (zl 59 1 [57,63,51,43,27] (by decide)) u116 116),b65.1.2.2.2.2,b65.1.2.2.2.2⟩,⟨Z1045,(zb 52 0 (by decide)),Z1045,Z1045⟩,(zu 33 0 [35,37,49] (by decide)),(R u78 (zu 45 1 [47,61,13] (by decide)) 78)⟩,⟨⟨Z277,(zl 62 1 [63,60,58,46,30] (by decide)),Z277,Z277⟩,(zu 23 1 [22,31,7] (by decide)),(zu 36 0 [38,44,52] (by decide)),b113.1.1.1.2.1⟩,⟨⟨(R Z404 u80 80),(zb 6 3 (by decide)),(R Z404 u80 80),(R Z404 u80 80)⟩,(R u12 (zu 27 0 [26,31,11] (by decide)) 12),(zu 39 1 [38,35,47] (by decide)),(R u118 (zu 53 1 [52,61,21] (by decide)) 118)⟩,⟨⟨(R Z774 u80 80),(zb 31 3 (by decide)),(R Z774 u80 80),(R Z774 u80 80)⟩,(zu 29 1 [31,21,61] (by decide)),(zu 43 0 [42,47,35] (by decide)),(zu 55 1 [54,63,23] (by decide))⟩⟩,⟨⟨⟨(R u12 Z152 12),(zu 60 1 [62,52,28] (by decide)),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1101,(zb 57 5 (by decide)),Z1101,Z1101⟩,(R (zl 33 1 [32,35,37,49,1] (by decide)) u97 97),(zu 46 0 [42,38,62] (by decide))⟩,⟨⟨Z304,(zu 63 0 [61,59,47] (by decide)),Z304,Z304⟩,b25.1.1.1.1.2,(zu 37 0 [36,33,5] (by decide)),b49.2.1.1.1⟩,⟨⟨(R (R Z561 u73 73) u76 76),(zb 14 5 (by decide)),(R (R Z561 u73 73) u76 76),(R (R Z561 u73 73) u76 76)⟩,(zu 27 1 [26,19,59] (by decide)),(zl 39 1 [38,37,35,55,7] (by decide)),(R u118 (zl 53 1 [52,49,61,37,21] (by decide)) 118)⟩,⟨⟨Z897,(zb 35 3 (by decide)),Z897,Z897⟩,(zu 30 0 [28,22,62] (by decide)),(zu 43 1 [42,47,59] (by decide)),(R (zl 57 0 [56,61,49,41,25] (by decide)) u57 57)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (zl 61 0 [63,57,53,45,29] (by decide)) u54 54),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u118 Z1140 118),(zb 60 2 (by decide)),(R u118 Z1140 118),(R u118 Z1140 118)⟩,(zu 34 1 [35,50,2] (by decide)),(zu 46 1 [44,38,14] (by decide))⟩,⟨⟨Z329,(zu 63 1 [61,59,55] (by decide)),Z329,Z329⟩,b89.1.1.1.2.2,(zl 37 1 [36,39,33,45,5] (by decide)),(zu 51 0 [50,59,35] (by decide))⟩,⟨⟨(R u78 Z653 78),(zb 19 5 (by decide)),(R u78 Z653 78),(R u78 Z653 78)⟩,(zl 28 0 [29,30,20,12,60] (by decide)),b105.1.1.1.2.2,(zu 54 0 [62,38,22] (by decide))⟩,⟨⟨Z943,(zb 40 0 (by decide)),Z943,Z943⟩,(zu 30 1 [28,22,14] (by decide)),b41.2.2.2.2.2.2,(zu 58 0 [62,50,42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨b65.1.1.1.2.1,(zu 58 1 [59,62,26] (by decide)),b65.1.1.1.2.1,b65.1.1.1.2.1⟩,⟨(R Z957 u17 17),(zb 40 5 (by decide)),(R Z957 u17 17),(R Z957 u17 17)⟩,(zu 30 1 [26,14,62] (by decide)),b105.2.2.1.2.1⟩,⟨⟨Z194,(R u118 (zu 61 1 [63,53,45] (by decide)) 118),Z194,Z194⟩,⟨Z1165,(m.conC 7 (by decide)),Z1165,Z1165⟩,(R (zl 34 1 [32,38,42,50,2] (by decide)) u97 97),(zu 46 1 [38,62,14] (by decide))⟩,⟨⟨Z334,(zu 63 1 [61,47,31] (by decide)),Z334,Z334⟩,b89.1.2.1.1.1,(zu 38 0 [46,54,6] (by decide)),(zu 51 0 [49,55,19] (by decide))⟩,⟨⟨(R u78 Z702 78),(zb 21 1 (by decide)),(R u78 Z702 78),(R u78 Z702 78)⟩,b89.2.2.1.2.2,b105.1.2.1.1.1,(zu 54 1 [55,50,62] (by decide))⟩⟩,⟨⟨⟨b65.1.2.2.1.1,(zl 59 0 [57,63,51,43,27] (by decide)),b65.1.2.2.1.1,b65.1.2.2.1.1⟩,⟨(R Z1014 u24 24),(zb 48 0 (by decide)),(R Z1014 u24 24),(R Z1014 u24 24)⟩,(zu 31 1 [29,27,23] (by decide)),(zu 45 1 [44,47,37] (by decide))⟩,⟨⟨Z247,(zl 62 0 [63,60,58,54,30] (by decide)),Z247,Z247⟩,⟨Z1196,(m.filledC 22 (by decide)),Z1196,Z1196⟩,(R (zl 35 1 [34,33,39,51,3] (by decide)) u116 116),(zu 47 1 [45,43,63] (by decide))⟩,⟨⟨Z382,(zb 0 5 (by decide)),Z382,Z382⟩,b89.1.2.2.2.2,(zu 38 1 [34,54,6] (by decide)),(R u118 b113.2.2.1.1 118)⟩,⟨⟨Z761,(zb 26 2 (by decide)),Z761,Z761⟩,(R (zl 29 0 [28,31,25,13,61] (by decide)) u14 14),b105.1.2.2.1.2,(zl 54 1 [52,50,62,38,22] (by decide))⟩⟩,⟨⟨⟨b65.2.1.2.1.1,(zu 60 0 [61,52,44] (by decide)),b65.2.1.2.1.1,b65.2.1.2.1.1⟩,⟨Z1057,(zb 55 0 (by decide)),Z1057,Z1057⟩,(zu 33 0 [41,49,1] (by decide)),(zl 45 1 [44,47,41,37,61] (by decide))⟩,⟨⟨Z286,(zu 63 0 [62,61,59] (by decide)),Z286,Z286⟩,(zu 23 1 [21,19,55] (by decide)),(zu 36 1 [37,38,44] (by decide)),b49.1.1.2.2.1⟩,⟨⟨(R u78 Z502 78),(zb 7 4 (by decide)),(R u78 Z502 78),(R u78 Z502 78)⟩,(R u12 (zu 27 0 [25,31,11] (by decide)) 12),(zu 39 1 [38,55,7] (by decide)),(R u118 (zu 53 1 [55,61,37] (by decide)) 118)⟩,⟨⟨(R u16 (R u12 Z784 12) 16),(zb 33 4 (by decide)),(R u16 (R u12 Z784 12) 16),(R u16 (R u12 Z784 12) 16)⟩,(R u78 (zu 29 1 [21,13,61] (by decide)) 78),(zu 43 0 [41,47,35] (by decide)),(R (zl 55 1 [54,51,63,39,23] (by decide)) u116 116)⟩⟩,⟨⟨⟨(R u12 Z158 12),(m.sepC 61 (by decide)),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R (R Z1119 u24 24) u54 54),(zb 58 4 (by decide)),(R (R Z1119 u24 24) u54 54),(R (R Z1119 u24 24) u54 54)⟩,(zu 34 0 [35,38,50] (by decide)),(zl 46 0 [47,44,42,62,14] (by decide))⟩,⟨⟨Z310,(zu 63 0 [59,55,31] (by decide)),Z310,Z310⟩,b89.1.1.1.2.1,(R (R (zl 37 0 [36,39,45,53,5] (by decide)) u40 40) u54 54),(zl 50 0 [51,54,58,34,18] (by decide))⟩,⟨⟨(R u12 Z575 12),(zb 17 4 (by decide)),(R u12 Z575 12),(R u12 Z575 12)⟩,(R (zl 27 1 [26,25,31,19,11] (by decide)) u76 76),b105.1.1.1.1.1,(zu 54 0 [55,52,22] (by decide))⟩,⟨⟨(R Z907 u17 17),(zb 36 5 (by decide)),(R Z907 u17 17),(R Z907 u17 17)⟩,(zl 30 0 [31,28,26,14,62] (by decide)),(zu 43 1 [47,35,59] (by decide)),(zu 57 1 [61,49,25] (by decide))⟩⟩⟩,⟨⟨⟨⟨b1.1.2.1.1.1,(zu 58 1 [62,50,42] (by decide)),b1.1.2.1.1.1,b1.1.2.1.1.1⟩,⟨Z968,(zb 44 3 (by decide)),Z968,Z968⟩,(zl 30 1 [28,26,22,14,62] (by decide)),b105.2.2.2.2.1⟩,⟨⟨b1.2.2.2.1.1,(R u118 (zu 61 1 [53,45,29] (by decide)) 118),b1.2.2.2.1.1,b1.2.2.2.1.1⟩,⟨(R Z1172 u24 24),(zb 61 5 (by decide)),(R Z1172 u24 24),(R Z1172 u24 24)⟩,(R (zl 35 0 [34,33,39,43,51] (by decide)) u40 40),(R u16 (zu 47 0 [46,45,15] (by decide)) 16)⟩,⟨⟨Z341,(zu 63 1 [55,47,31] (by decide)),Z341,Z341⟩,b89.1.2.2.1.1,(R (zl 38 0 [39,36,46,54,6] (by decide)) u40 40),(zu 51 0 [55,59,35] (by decide))⟩,⟨⟨(R u78 Z707 78),(zb 21 5 (by decide)),(R u78 Z707 78),(R u78 Z707 78)⟩,b89.2.2.2.2.2.1,b105.1.2.2.1.1,(zu 54 1 [55,62,22] (by decide))⟩⟩,⟨⟨⟨b1.2.1.1.2.1,(zu 59 1 [57,63,27] (by decide)),b1.2.1.1.2.1,b1.2.1.1.2.1⟩,⟨(R Z1037 u116 116),(zb 48 4 (by decide)),(R Z1037 u116 116),(R Z1037 u116 116)⟩,(zl 31 1 [30,29,27,23,63] (by decide)),(R u78 (zu 45 1 [44,37,13] (by decide)) 78)⟩,⟨⟨Z259,(zl 62 0 [60,58,54,46,30] (by decide)),Z259,Z259⟩,⟨Z1200,(m.filledC 38 (by decide)),Z1200,Z1200⟩,(m.sepC 36 (by decide)),(R (zl 47 1 [46,45,39,63,15] (by decide)) u80 80)⟩,⟨⟨Z391,(m.conC 9 (by decide)),Z391,Z391⟩,b89.2.1.1.2.2,(zl 38 1 [39,36,34,54,6] (by decide)),b113.2.2.2.1.2⟩,⟨⟨Z765,(zb 29 4 (by decide)),Z765,Z765⟩,(zu 29 1 [28,31,61] (by decide)),b105.2.1.1.1.2,(R (R (R (zl 55 0 [54,53,51,39,23] (by decide)) u24 24) u40 40) u54 54)⟩⟩,⟨⟨⟨Z141,(R (zl 60 0 [61,56,52,44,28] (by decide)) u57 57),Z141,Z141⟩,⟨Z1070,(m.conC 9 (by decide)),Z1070,Z1070⟩,(zu 33 1 [35,37,49] (by decide)),(zu 46 0 [47,42,38] (by decide))⟩,⟨⟨(R u78 Z290 78),(zu 63 0 [62,59,55] (by decide)),(R u78 Z290 78),(R u78 Z290 78)⟩,(zu 23 1 [19,31,7] (by decide)),(zu 36 1 [38,44,4] (by decide)),(R (zl 49 0 [51,53,57,33,17] (by decide)) u54 54)⟩,⟨⟨Z512,(zb 9 4 (by decide)),Z512,Z512⟩,(R u12 (zu 27 0 [25,11,59] (by decide)) 12),(zu 39 1 [37,47,7] (by decide)),(R u118 (zu 53 1 [49,61,21] (by decide)) 118)⟩,⟨⟨(R u16 (R u12 Z795 12) 16),(zb 34 2 (by decide)),(R u16 (R u12 Z795 12) 16),(R u16 (R u12 Z795 12) 16)⟩,(zu 30 0 [31,28,62] (by decide)),(R u12 (zu 43 0 [41,35,11] (by decide)) 12),(zu 57 0 [59,61,25] (by decide))⟩⟩,⟨⟨⟨Z173,(zu 61 0 [63,57,45] (by decide)),Z173,Z173⟩,⟨Z1127,(zb 59 2 (by decide)),Z1127,Z1127⟩,(R (zl 34 0 [35,32,42,50,2] (by decide)) u33 33),(zu 46 1 [47,42,38] (by decide))⟩,⟨⟨Z317,(zu 63 1 [62,61,47] (by decide)),Z317,Z317⟩,b25.1.1.2.1.1,(R u118 (zu 37 1 [36,33,53] (by decide)) 118),b113.2.1.1.1⟩,⟨⟨(R u16 (R u12 Z584 12) 16),(zb 18 3 (by decide)),(R u16 (R u12 Z584 12) 16),(R u16 (R u12 Z584 12) 16)⟩,(m.sepC 28 (by decide)),(m.sepC 41 (by decide)),(zu 54 0 [55,62,22] (by decide))⟩,⟨⟨Z922,(zb 37 4 (by decide)),Z922,Z922⟩,(zu 30 1 [31,28,62] (by decide)),(m.sepC 44 (by decide)),(R (zl 57 1 [56,61,49,41,25] (by decide)) u121 121)⟩⟩⟩,⟨⟨⟨⟨b65.1.1.1.2.2,(R (zl 58 1 [56,62,50,42,26] (by decide)) u121 121),b65.1.1.1.2.2,b65.1.1.1.2.2⟩,⟨Z981,(m.conC 4 (by decide)),Z981,Z981⟩,(R u16 (zu 31 0 [29,27,15] (by decide)) 16),(m.sepC 45 (by decide))⟩,⟨⟨b65.2.2.1.1.1,(zu 62 0 [63,54,46] (by decide)),b65.2.2.1.1.1,b65.2.2.1.1.1⟩,⟨Z1180,(zb 62 3 (by decide)),Z1180,Z1180⟩,(R (zl 35 0 [33,39,43,51,3] (by decide)) u40 40),(R (zl 47 0 [46,45,43,39,63] (by decide)) u40 40)⟩,⟨⟨Z346,(m.conC 0 (by decide)),Z346,Z346⟩,b25.2.1.1.1.1,(zu 38 1 [39,54,6] (by decide)),(m.sepC 52 (by decide))⟩,⟨⟨(R (R u78 Z720 78) u80 80),(zb 22 5 (by decide)),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,(zu 29 0 [28,31,21] (by decide)),b41.1.2.2.2.1,(zu 54 1 [52,38,22] (by decide))⟩⟩,⟨⟨⟨Z113,(zl 59 1 [58,57,63,43,27] (by decide)),Z113,Z113⟩,⟨(R Z1041 u116 116),(zb 49 3 (by decide)),(R Z1041 u116 116),(R Z1041 u116 116)⟩,(R (zl 31 1 [29,27,23,15,63] (by decide)) u80 80),(R u78 (zu 45 1 [47,41,13] (by decide)) 78)⟩,⟨⟨(R Z268 u14 14),(zu 62 1 [54,46,30] (by decide)),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1231,(m.filledC 61 (by decide)),Z1231,Z1231⟩,(zu 36 0 [37,44,52] (by decide)),b49.1.1.1.2.1⟩,⟨⟨(R Z400 u80 80),(zb 5 2 (by decide)),(R Z400 u80 80),(R Z400 u80 80)⟩,(zl 26 1 [27,30,18,10,58] (by decide)),(zu 39 1 [38,37,35] (by decide)),(R u118 (zu 53 1 [52,55,37] (by decide)) 118)⟩,⟨⟨(R Z771 u80 80),(zb 31 0 (by decide)),(R Z771 u80 80),(R Z771 u80 80)⟩,(R u78 (zu 29 1 [31,25,13] (by decide)) 78),b105.2.1.2.2.1,(R u118 (zu 55 1 [54,53,39] (by decide)) 118)⟩⟩,⟨⟨⟨(R u12 Z149 12),(zu 60 1 [61,62,28] (by decide)),(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R Z1094 u81 81),(zb 57 1 (by decide)),(R Z1094 u81 81),(R Z1094 u81 81)⟩,(zu 33 1 [37,41,1] (by decide)),(zu 46 0 [47,62,14] (by decide))⟩,⟨⟨Z300,(zu 63 0 [62,55,31] (by decide)),Z300,Z300⟩,(zl 23 1 [22,21,19,31,55] (by decide)),(R (zl 36 1 [38,32,44,52,4] (by decide)) u97 97),b113.1.2.1.2.1⟩,⟨⟨Z556,(zb 10 3 (by decide)),Z556,Z556⟩,(R u12 (zu 27 0 [19,11,59] (by decide)) 12),(zu 39 1 [35,55,7] (by decide)),(R u118 (zl 53 1 [52,55,49,61,21] (by decide)) 118)⟩,⟨⟨Z894,(zb 35 0 (by decide)),Z894,Z894⟩,(zu 30 0 [31,22,62] (by decide)),(R u12 (zu 43 0 [47,59,11] (by decide)) 12),(zu 57 0 [61,49,41] (by decide))⟩⟩,⟨⟨⟨Z180,(R (zl 61 0 [60,63,57,53,29] (by decide)) u54 54),Z180,Z180⟩,⟨(R u118 Z1136 118),(m.conC 0 (by decide)),(R u118 Z1136 118),(R u118 Z1136 118)⟩,(zu 34 1 [35,38,2] (by decide)),(zu 46 1 [47,38,14] (by decide))⟩,⟨⟨Z322,(zu 63 1 [62,55,47] (by decide)),Z322,Z322⟩,b25.1.2.1.2.1,(R u118 (zu 37 1 [39,45,53] (by decide)) 118),(zu 51 0 [50,55,59] (by decide))⟩,⟨⟨(R u78 Z646 78),(zb 19 1 (by decide)),(R u78 Z646 78),(R u78 Z646 78)⟩,b25.2.2.1.2.2,b41.1.2.1.1.1,(zu 54 0 [52,38,22] (by decide))⟩,⟨⟨Z936,(zb 38 3 (by decide)),Z936,Z936⟩,(zu 30 1 [31,22,14] (by decide)),b41.2.2.1.2.2,(zu 58 0 [59,62,26] (by decide))⟩⟩⟩,⟨⟨⟨⟨b65.1.1.2.2.2,(zl 59 0 [58,57,63,51,27] (by decide)),b65.1.1.2.2.2,b65.1.1.2.2.2⟩,⟨Z991,(zb 47 3 (by decide)),Z991,Z991⟩,(zu 31 1 [30,29,63] (by decide)),(zu 45 0 [47,41,37] (by decide))⟩,⟨⟨b65.2.2.2.1.2,(zu 62 0 [60,46,30] (by decide)),b65.2.2.2.1.2,b65.2.2.2.1.2⟩,⟨Z1187,(m.filledC 7 (by decide)),Z1187,Z1187⟩,(zu 35 1 [33,43,3] (by decide)),(zu 47 1 [46,43,39] (by decide))⟩,⟨⟨Z353,(zb 0 3 (by decide)),Z353,Z353⟩,b25.2.1.2.1.2,(zu 38 1 [36,46,6] (by decide)),(R (zl 52 0 [53,54,60,36,20] (by decide)) u54 54)⟩,⟨⟨Z724,(zb 24 3 (by decide)),Z724,Z724⟩,(zu 29 0 [31,25,61] (by decide)),b41.2.1.1.2.2,(zu 54 1 [62,38,22] (by decide))⟩⟩,⟨⟨⟨b65.2.1.1.1.1,(m.sepC 60 (by decide)),b65.2.1.1.1.1,b65.2.1.1.1.1⟩,⟨Z1046,(zb 52 1 (by decide)),Z1046,Z1046⟩,(zu 33 0 [35,37,1] (by decide)),(zu 45 1 [41,37,61] (by decide))⟩,⟨⟨(R u78 Z281 78),(zl 62 1 [63,60,54,46,30] (by decide)),(R u78 Z281 78),(R u78 Z281 78)⟩,(zu 23 1 [22,31,55] (by decide)),(zu 36 0 [38,44,4] (by decide)),b113.1.1.1.2.2⟩,⟨⟨(R Z405 u80 80),(zb 7 0 (by decide)),(R Z405 u80 80),(R Z405 u80 80)⟩,(zu 27 0 [26,31,59] (by decide)),(zu 39 1 [38,35,55] (by decide)),(R u118 (zu 53 1 [52,37,21] (by decide)) 118)⟩,⟨⟨(R Z775 u80 80),(zb 31 5 (by decide)),(R Z775 u80 80),(R Z775 u80 80)⟩,(R u78 (zu 29 1 [31,13,61] (by decide)) 78),(R u12 (zu 43 0 [42,47,11] (by decide)) 12),(zu 55 1 [54,39,23] (by decide))⟩⟩,⟨⟨⟨Z153,(zu 60 1 [62,44,28] (by decide)),Z153,Z153⟩,⟨Z1103,(zb 58 0 (by decide)),Z1103,Z1103⟩,(R (zl 33 1 [32,35,41,49,1] (by decide)) u97 97),(zu 46 0 [42,38,14] (by decide))⟩,⟨⟨Z305,(zu 63 0 [61,59,31] (by decide)),Z305,Z305⟩,b25.1.1.1.2.1,(zu 37 0 [36,45,5] (by decide)),b49.2.1.1.2.1⟩,⟨⟨(R (R Z562 u73 73) u76 76),(zb 17 0 (by decide)),(R (R Z562 u73 73) u76 76),(R (R Z562 u73 73) u76 76)⟩,(zu 27 1 [25,31,19] (by decide)),b41.1.1.1.1.1,(R u118 (zl 53 1 [55,49,61,37,21] (by decide)) 118)⟩,⟨⟨Z898,(zb 35 5 (by decide)),Z898,Z898⟩,(zu 30 0 [28,14,62] (by decide)),(zu 43 1 [42,35,59] (by decide)),(zu 57 1 [59,61,49] (by decide))⟩⟩,⟨⟨⟨(R Z189 u76 76),(R u118 (zu 61 1 [60,57,53] (by decide)) 118),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1142,(zb 60 4 (by decide)),Z1142,Z1142⟩,(zu 34 1 [38,42,50] (by decide)),(zu 46 1 [44,62,14] (by decide))⟩,⟨⟨Z330,(zu 63 1 [61,59,47] (by decide)),Z330,Z330⟩,b89.1.1.2.1.1,(m.sepC 38 (by decide)),(zu 51 0 [50,59,19] (by decide))⟩,⟨⟨(R u78 Z654 78),(zb 20 2 (by decide)),(R u78 Z654 78),(R u78 Z654 78)⟩,b89.2.1.2.2.2,b105.1.1.2.1.1,(zl 54 0 [52,50,62,38,22] (by decide))⟩,⟨⟨Z945,(zb 40 1 (by decide)),Z945,Z945⟩,(zu 30 1 [28,22,62] (by decide)),(zl 44 0 [45,46,36,60,12] (by decide)),(R (zl 58 0 [59,56,50,42,26] (by decide)) u57 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
