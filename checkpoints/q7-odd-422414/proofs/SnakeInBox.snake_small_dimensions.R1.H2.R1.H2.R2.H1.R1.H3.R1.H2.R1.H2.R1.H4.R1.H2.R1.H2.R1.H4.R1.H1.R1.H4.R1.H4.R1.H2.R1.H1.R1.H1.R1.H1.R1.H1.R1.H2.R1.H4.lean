import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit344456
def adjacent (p x : Nat) : Bool := [1,2,4,8,16,32].contains (p ^^^ x)

def odd6 (x : Nat) : Bool :=
  ((List.range 6).countP x.testBit % 2 == 1)


-- Only the disjoint successive pairs of the projected walk are needed.
def paired : List Nat → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => adjacent x y = true ∧ paired xs




private theorem flip (x y : Nat) (hx : x < 64) (a : adjacent x y) :
    odd6 x != odd6 y := by
  have all : ∀ i : Fin 64, [1,2,4,8,16,32].all
      (fun k => odd6 i.val != odd6 (i.val ^^^ k)) = true := by decide
  have t := List.all_eq_true.mp (all ⟨x,hx⟩) (x ^^^ y) (List.contains_iff_mem.mp a)
  simp only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at t
  exact t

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

private theorem partition (s w : List Nat) (p : Nat → Bool) :
    (s.filter w.contains).countP p + (s.filter (fun x => !w.contains x)).countP p =
      s.countP p := by
  induction s with
  | nil => simp
  | cons x xs ih =>
    cases e : w.contains x <;> simp only [List.filter_cons, e, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.countP_cons] <;> omega

private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 17 z).toNat + (adjacent 33 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 17) +
      (l.filter w.contains).countP (adjacent 33) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 17 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 33 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 17, 33, 62], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 17, 33, 62]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 17 (by decide)
  have h2 := bound 33 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit344456
namespace Q7.Orbit344456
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
    (ports : Ports p a b c d e len = [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit344456
namespace Cert344456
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
end Cert344456
namespace Cert344456
open Q7.Orbit344456
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 17, 33, 62]
def pin (x : Nat) := ports.contains x
def goodNs (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ∀ y ∈ ns, adjacent x y = true
instance (x ns) : Decidable (goodNs x ns) := by unfold goodNs; infer_instance

def present (f : Assignment) (x : Nat) := f (slot x 0) = true ∨ f (slot x 1) = true

def project (x : Nat) := (x-1)%64
def sheet (x : Nat) := (x-1)/64
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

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
  forest : ∀ xs, cycleOK xs → (∀ x ∈ xs, f x = true) → False
  unit : ∀ x s, eligible x s → allowance = 0 ∨ 3 ≤ mult x → satisfied f x s
  pair : ∀ x s y t, eligible x s → eligible y t → x ≠ y → satisfied f x s ∨ satisfied f y t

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
theorem cycleC (xs : List Nat) (h : cycleOK xs) : Valid f (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply m.forest xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))
def atom (x s : Nat) := if mult x = 0 then both x else neg (slot x s)
omit m in
theorem atomOk (x s : Nat) (h : satisfied f x s) : Valid f (atom x s) := by
  unfold satisfied at h
  unfold atom
  split
  · rename_i z
    rw [if_pos z] at h
    exact h.elim (fun a => left (posOk a)) (fun a => right (posOk a))
  · rename_i z
    rw [if_neg z] at h
    exact negOk h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem unitC (x s : Nat) (h : eligible x s ∧ (allowance = 0 ∨ 3 ≤ mult x)) :
    Valid f (atom x s) := atomOk _ _ (m.unit x s h.1 h.2)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pairC (x s y t : Nat) (h : eligible x s ∧ eligible y t ∧ x ≠ y) :
    Valid f (atom x s ||| atom y t) := by
  rcases m.pair x s y t h.1 h.2.1 h.2.2 with a|a
  · exact left (atomOk _ _ a)
  · exact right (atomOk _ _ a)
end Model
end Cert344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456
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
end Q7.Orbit344456
namespace Q7.Orbit344456
open Cert344456

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 17 33 62 = [3, 4, 4, 4, 5, 6] := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical t p) (xs : List Nat) (ok : cycleOK xs)
    (all : ∀ x ∈ xs, assign p x = true) : False := by
  have slotEq (x : Nat) (hx : x ∈ xs) : slot (project x) (sheet x) = x := by
    have := ok.2.2 x hx
    unfold slot project sheet
    omega
  have seen (x : Nat) (hx : x ∈ xs) : Seen p (project x) (sheet x) := by
    have := ok.2.2 x hx
    apply (cell (by unfold project; omega) (by unfold sheet; omega)).mp
    rw [slotEq x hx]; exact all x hx
  have earlier (n : Nat) : ∀ i : Fin 52, i.val < n → ∀ x ∈ xs,
      col p i = project x → layer p i = sheet x → False := by
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro i hi x hx ci li
      let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
      have sub : xs.filter (near x) ⊆ [slot (col p r) (layer p r)] := by
        intro y hy
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hy
        obtain ⟨j,cj,lj⟩ := seen y mem
        have close : i.val+1=j.val ∨ j.val+1=i.val := by
          apply (h.ord.2 i j).mp
          unfold near at edge
          rw [← ci,← cj,← li,← lj] at edge
          split at edge
          · rename_i eq
            exact Or.inl ⟨(layer_eq p i j).mp eq,(adj_pack _ _).mp edge⟩
          · rename_i ne
            exact Or.inr ⟨mt (layer_eq p i j).mpr ne,pack_injective (beq_iff_eq.mp edge)⟩
        rcases close with f|f
        · have jr : j = r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
          subst j
          rw [cj,lj,slotEq y mem]
          exact List.mem_cons_self
        · exact (ih j (by omega) y mem cj lj).elim
      have b := List.Nodup.length_le_of_subset (ok.2.1.sublist List.filter_sublist) sub
      have a := (ok.2.2 x hx).2.2
      simp only [List.length_cons,List.length_nil] at b
      omega
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs ok.1
  obtain ⟨i,ci,li⟩ := seen x hx
  exact earlier 52 i i.isLt x hx ci li

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.failure (h : Physical t p) (x s : Nat) (hx : eligible x s)
    (no : ¬satisfied (assign p) x s) : bad (walk t p) x := by
  have bx := List.mem_range.mp (List.mem_filter.mp hx.1).1
  have cond := hx.2.2
  unfold satisfied at no
  by_cases z : mult x = 0
  · rw [if_pos z] at no
    have nw := mt (h.present_iff bx).mpr no
    simp [bad,nw,z]
  · rw [if_neg z] at no
    have yes := Classical.byContradiction no
    have hit : present (assign p) x := by
      have := hx.2.1
      rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
      · exact Or.inl yes
      · exact Or.inr yes
    simp [bad,(h.present_iff bx).mp hit,show 2 ≤ mult x by omega]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Physical.model (h : Physical t p) (cut : ∀ b, PoolCut (walk t p) b) :
    Model (assign p) := by
  refine ⟨?_,?_,h.upper,h.lower,fun _ _ => bits,h.conflict,h.forest,?_,?_⟩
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
  · intro x s hx free
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have b := h.failure x s hx no
    have pay := List.countP_pos_iff.mpr ⟨x,hx.1,b⟩
    have one : allowance ≤ 1 := by decide
    have expensive : 3 ≤ mult x := by omega
    have occ : (walk t p).contains x = true := by
      unfold bad at b
      split at b
      · assumption
      simp at b
      omega
    have e : costly (walk t p) x := by rw [costly,occ]; simp [expensive]
    have more := List.countP_pos_iff.mpr ⟨x,hx.1,e⟩
    omega
  · intro x s y u hx hy ne
    by_cases a : satisfied (assign p) x s
    · exact Or.inl a
    right
    apply Classical.byContradiction
    intro no
    have cap := cut true
    unfold PoolCut at cap
    have one : allowance ≤ 1 := by decide
    have sub : [x,y] ⊆ (columns true).filter (bad (walk t p)) := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact List.mem_filter.mpr ⟨hx.1,h.failure _ _ hx a⟩
      rw [List.mem_singleton.mp hv]
      exact List.mem_filter.mpr ⟨hy.1,h.failure _ _ hy no⟩
    have m := List.Nodup.length_le_of_subset (by simp [ne]) sub
    rw [List.countP_eq_length_filter] at cap
    simp only [List.length_cons,List.length_nil] at m
    omega
end Q7.Orbit344456

namespace Q7.Orbit344456
open Cert344456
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 17, 33, 62]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit344456


open Q7.Orbit344456 Cert344456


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

theorem lsb_pow2 (m : Nat) (hm : m ≠ 0) :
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 8191)) ||| mkLits n (v >>> 13)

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
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2398284 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 14362001475) (lf 155655) (lf 155655)) (lf 25841409253391) (lf 16711950537) (lf 3211535)) (node (lf 113809185431691) (lf 1414163272303001626) (lf 6376054863) (lf 3408215)) (node (lf 720660063086346376) (lf 1646791) (lf 129207851638955) (lf 3391869)) (node (lf 10773348927599370633250) (lf 62128917192781) (lf 68727597867061) (lf 442403))) (node (node (node (lf 11208302727) (lf 133054732320846) (lf 11208302727) (lf 11208302727)) (lf 132503030833297) (lf 12765570287405265141786) (lf 3244331)) (node (lf 792721505079378060) (lf 8389107741) (lf 133056343859362) (lf 3514795)) (node (lf 981870491076804746) (lf 113813212455051) (lf 139104396091627) (lf 9664225296)) (node (lf 127004935774343) (lf 133605092925651) (lf 1135043461982617780) (lf 16107044899))) (node (node (node (lf 2885804043) (lf 131956025983066) (lf 2885804043) (lf 2885804043)) (lf 98968060313746) (lf 53332555767837) (lf 3522875)) (node (lf 14161240211) (lf 11953940565911115726914) (lf 127558852591782) (lf 3441003)) (node (lf 1319063) (lf 7315497035) (lf 62129722499121) (lf 10201022488)) (node (lf 32438747504683) (lf 7852499029) (lf 139104127525053) (lf 15435874350))) (node (node (node (lf 86321394720907) (lf 16912449637) (lf 86321394720907) (lf 86321394720907)) (lf 1396146124410372118) (lf 139103322218701) (lf 3211591)) (node (lf 47832446984199) (lf 127007486189767) (lf 136904835915945) (lf 3473779)) (node (lf 15100813469) (lf 12322848423588720623630) (lf 63228563054643) (lf 10469425180)) (node (lf 7315267629) (lf 14430134423) (lf 8657969249) (lf 16241279030)))) (node (node (node (node (lf 1335431) (lf 15704342595) (lf 1335431) (lf 1335431)) (lf 1360112928808026126) (lf 1117015867253227720) (lf 3162395)) (node (lf 13892706443) (lf 4094124085) (lf 12987084341976450695200) (lf 3539287)) (node (lf 50031738724379) (lf 1646729) (lf 129758144315562) (lf 3383707)) (node (lf 1417385) (lf 1728595) (lf 139104933028083) (lf 13825064995))) (node (node (node (lf 13355835527) (lf 123159664394326) (lf 13355835527) (lf 13355835527)) (lf 1466419) (lf 120960977617098) (lf 3440943)) (node (lf 1812127763) (lf 103915929829532) (lf 893029) (lf 3342691)) (node (lf 103914654638235) (lf 129207314800843) (lf 139104127639725) (lf 123154966773776)) (node (lf 335911) (lf 133604958691475) (lf 16712114409) (lf 16643981347))) (node (node (node (lf 5033517067) (lf 15033213024) (lf 5033517067) (lf 5033517067)) (lf 7852171315) (lf 105181121517887267174711324) (lf 3408193)) (node (lf 46731190542357) (lf 14228750536) (lf 62129454243913) (lf 3178861)) (node (lf 1237135) (lf 14832738507) (lf 13577380161132188794928) (lf 119856968712216)) (node (lf 58827831894059) (lf 14295916693) (lf 139104060407996) (lf 16643981358))) (node (node (node (lf 95118293082253) (lf 136354877866086) (lf 95118293082253) (lf 95118293082253)) (lf 991287) (lf 139103053652125) (lf 3162443)) (node (lf 10268893319) (lf 127008023109831) (lf 1080992019110232232) (lf 3277173)) (node (lf 88521223381137) (lf 13893189830) (lf 1666395090623021106) (lf 117658213859356)) (node (lf 12684992683) (lf 15101255893) (lf 3187075) (lf 13825065018)))) (node (node (node (node (lf 89070240874630) (lf 16912449603) (lf 89070240874630) (lf 89070240874630)) (lf 3288719377) (lf 1794139) (lf 3178789)) (node (lf 44533509398543) (lf 33539064504349) (lf 15101296800) (lf 3473755)) (node (lf 10404368996933625331722) (lf 58829979639883) (lf 68727060930667) (lf 3506559)) (node (lf 1368103) (lf 63227623530515) (lf 139104664576181) (lf 14630469667))) (node (node (node (lf 7305658333200028598407) (lf 131955757547606) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 63225475784723) (lf 120410617757850) (lf 3162419)) (node (lf 5570256915) (lf 4094042145) (lf 1612345848116297798) (lf 3457383)) (node (lf 103914654638221) (lf 1053962173398221003) (lf 132507057627309) (lf 133050571571216)) (node (lf 860201) (lf 133605361344659) (lf 68727329366077) (lf 442414))) (node (node (node (lf 13624270987) (lf 133055940280416) (lf 13624270987) (lf 13624270987)) (lf 12685058227) (lf 123709890977949) (lf 3547567)) (node (lf 99516339658901) (lf 56630687899719) (lf 66528037642281) (lf 3285391)) (node (lf 53328528777241) (lf 14832738445) (lf 132506990739632) (lf 128653061865496)) (node (lf 90068884532266470469812234) (lf 14832803989) (lf 25636634718) (lf 13825065014))) (node (node (node (lf 1171471) (lf 136355146301546) (lf 1171471) (lf 1171471)) (lf 991285) (lf 9298167940976811278492) (lf 3359055)) (node (lf 14429642887) (lf 963883583378350214) (lf 59930564976683) (lf 3375481)) (node (lf 319523) (lf 113813011087502) (lf 134156727763122) (lf 126454307012636)) (node (lf 11879686285) (lf 16711950551) (lf 3326211) (lf 827450)))) (node (node (node (node (lf 4764852231) (lf 13825253454) (lf 4764852231) (lf 4764852231)) (lf 7583703085) (lf 50033349713947) (lf 3309861)) (node (lf 97316511015049) (lf 68723570860061) (lf 106994141352965631956762658) (lf 3375457)) (node (lf 120407060603027) (lf 99740291179273090748661770) (lf 68727060930605) (lf 10939924496)) (node (lf 56628540203047) (lf 63228026183699) (lf 139104664330421) (lf 15435874339))) (node (node (node (lf 110511187435657) (lf 123159932829786) (lf 110511187435657) (lf 110511187435657)) (lf 63225878437907) (lf 68725987057755) (lf 3359035)) (node (lf 14161191059) (lf 614467) (lf 128108608643271) (lf 3309929)) (node (lf 8117414157133615939724) (lf 1053962173398212746) (lf 1135039063399170220) (lf 10200834072)) (node (lf 11879653513) (lf 1089990970819895442) (lf 14020102025498287898684) (lf 14362001454))) (node (node (node (lf 7453250302387237781643) (lf 15704342629) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 16443220149) (lf 121510733389981) (lf 3260741)) (node (lf 47830433718291) (lf 56630687883271) (lf 136905372803303) (lf 3506545)) (node (lf 6509830169) (lf 44535523139655) (lf 1990771) (lf 138548666662936)) (node (lf 3288703019) (lf 1540282755446358038) (lf 1056893) (lf 827446))) (node (node (node (lf 43433863536651) (lf 138554572243056) (lf 43433863536651) (lf 43433863536651)) (lf 33539064487979) (lf 6510338135) (lf 3162451)) (node (lf 1677893641) (lf 5436416071) (lf 1630362445917274154) (lf 3506553)) (node (lf 1368227) (lf 62127843434569) (lf 66528306159701) (lf 136349911810076)) (node (lf 15906218125) (lf 16711868569) (lf 3514795) (lf 16241279034))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 14630469699) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1360113478899417126) (lf 15101141145) (lf 3293455)) (node (lf 9731956871) (lf 1414163272302936090) (lf 1843297) (lf 3424599)) (node (lf 1269787) (lf 15638012103) (lf 129758144512202) (lf 3416479)) (node (lf 1384611) (lf 62128917192777) (lf 112434528969722038816768052) (lf 1335350))) (node (node (node (lf 13355786375) (lf 136353267253326) (lf 13355786375) (lf 13355786375)) (lf 132503030800529) (lf 121510733439179) (lf 3457325)) (node (lf 792721505079378056) (lf 95509714816837451367415836) (lf 133056612294818) (lf 3539297)) (node (lf 1286173) (lf 129207314784459) (lf 132507057873101) (lf 113259361976336)) (node (lf 92370185240710) (lf 118211795902611) (lf 2039929) (lf 16107462768))) (node (node (node (lf 5033287691) (lf 133055537627226) (lf 5033287691) (lf 5033287691)) (lf 133052988022946) (lf 68725987057741) (lf 3277117)) (node (lf 14161436819) (lf 1679561) (lf 127008761233574) (lf 3457387)) (node (lf 1319055) (lf 6241787981) (lf 62129454063665) (lf 10201096216)) (node (lf 58827026571307) (lf 1745107) (lf 139104597410012) (lf 15704342574))) (node (node (node (lf 95117487743115) (lf 128658296356966) (lf 95117487743115) (lf 95117487743115)) (lf 450613) (lf 123709890863261) (lf 3293511)) (node (lf 10256632912558071889926) (lf 113812943986823) (lf 136905372803273) (lf 3506547)) (node (lf 10805780625) (lf 12322848423588720590862) (lf 1666395641519816786) (lf 10469457948)) (node (lf 7315365933) (lf 14430036119) (lf 1056881) (lf 16643981366)))) (node (node (node (node (lf 1204363) (lf 16107044931) (lf 1204363) (lf 1204363)) (lf 1450033) (lf 1008923978503880856) (lf 3244315)) (node (lf 13892706439) (lf 4094124077) (lf 106390194929471084095471648) (lf 3359067)) (node (lf 50031738707987) (lf 15638012041) (lf 1062978719843958954) (lf 3408255)) (node (lf 1482921) (lf 50033618231379) (lf 136905641320661) (lf 13825761358))) (node (node (node (lf 11208417415) (lf 14362124374) (lf 11208417415) (lf 11208417415)) (lf 32439284441139) (lf 990912328639266970) (lf 3457327)) (node (lf 3422740499) (lf 138551150149804) (lf 958565) (lf 3359079)) (node (lf 121506840682651) (lf 120410416439435) (lf 130307900154029) (lf 126453501706256)) (node (lf 7046766631) (lf 133605361377491) (lf 16712106216) (lf 16644333688))) (node (node (node (lf 9597722763) (lf 126458870415456) (lf 9597722763) (lf 9597722763)) (lf 499765) (lf 123709890978005) (lf 3473729)) (node (lf 86321931657363) (lf 1630279) (lf 62129454243881) (lf 3244397)) (node (lf 87971266216078) (lf 15906480331) (lf 13577380161131920359472) (lf 123155503644696)) (node (lf 58827026554891) (lf 1810645) (lf 1139544861982818492) (lf 16912449582))) (node (node (node (lf 112710479126669) (lf 138553901154406) (lf 112710479126669) (lf 112710479126669)) (lf 8120623145) (lf 9298167940976811344076) (lf 3244363)) (node (lf 14429659287) (lf 118211393151111) (lf 1117020816129196200) (lf 3309941)) (node (lf 123705863938201) (lf 113813011087502) (lf 134706483716307) (lf 119857237147676)) (node (lf 11611234445) (lf 16711868629) (lf 3195139) (lf 14362001466)))) (node (node (node (node (lf 1105927) (lf 117661569302606) (lf 1105927) (lf 1105927)) (lf 7583703087) (lf 51133398278219) (lf 3195173)) (node (lf 82209907429036952849072140) (lf 68723570860085) (lf 1859683) (lf 3490139)) (node (lf 10537361555) (lf 50033081278475) (lf 62129722712109) (lf 3539327)) (node (lf 30239724216359) (lf 63228026216531) (lf 134706483601589) (lf 14631067738))) (node (node (node (lf 84122371432583) (lf 133055269191766) (lf 84122371432583) (lf 84122371432583)) (lf 32439284424723) (lf 1810525) (lf 3309875)) (node (lf 5570453523) (lf 401441) (lf 1612345848116297766) (lf 3506535)) (node (lf 6936696433977169445004) (lf 981897982156300426) (lf 139104127393965) (lf 136349106503696)) (node (lf 11879653543) (lf 1089990970954121427) (lf 14020102025498824900700) (lf 475182))) (node (node (node (lf 11476885643) (lf 136354475212896) (lf 11476885643) (lf 11476885643)) (lf 12148170901) (lf 139103053766869) (lf 3178821)) (node (lf 117108525703317) (lf 56630687948871) (lf 108807456308923179341512744) (lf 3375473)) (node (lf 2214830097) (lf 15906480269) (lf 16175169712) (lf 131951596797976)) (node (lf 94569476931722) (lf 1761367) (lf 8658067577) (lf 14362001462))) (node (node (node (lf 25839664226315) (lf 138554169589866) (lf 25839664226315) (lf 25839664226315)) (lf 335897) (lf 9298154428528259072156) (lf 3440975)) (node (lf 963853893275631750) (lf 1035941177416278150) (lf 58830516477995) (lf 3408249)) (node (lf 352291) (lf 53331750412365) (lf 133605831098546) (lf 128653330300956)) (node (lf 15906250925) (lf 15101255833) (lf 3350935) (lf 15435874362)))) (node (node (node (node (lf 2617434119) (lf 126457662455886) (lf 2617434119) (lf 2617434119)) (lf 3288670225) (lf 12765570287955625001034) (lf 3326245)) (node (lf 97317584773261) (lf 8389107765) (lf 106994141370980030466244642) (lf 3408225)) (node (lf 120407060603019) (lf 99740291233316286277107722) (lf 110016382146554406048989228) (lf 9664053264)) (node (lf 56628003266567) (lf 102157552558725185994768402) (lf 1135043461982863540) (lf 15436374118))) (node (node (node (lf 900812294652502150) (lf 14630559834) (lf 900812294652502150) (lf 900812294652502150)) (lf 92484965266054652776169490) (lf 53332555816989) (lf 3391803)) (node (lf 12013723795) (lf 680003) (lf 127558852821190) (lf 3342697)) (node (lf 8117414155484147122316) (lf 1679437) (lf 1974385) (lf 10939990040)) (node (lf 15637815465) (lf 1744981) (lf 139104664527069) (lf 14630469678))) (node (node (node (lf 1155085) (lf 16107044965) (lf 1155085) (lf 1155085)) (lf 16443154581) (lf 139103053766813) (lf 3293509)) (node (lf 47830433718279) (lf 98530627489893313900199942) (lf 132506789404873) (lf 3359091)) (node (lf 6509830161) (lf 44535523139599) (lf 64329148555347) (lf 10469269532)) (node (lf 4094009387) (lf 1540282755446259734) (lf 8658034801) (lf 15435874358))) (node (node (node (lf 43433863536647) (lf 136355683172466) (lf 43433863536647) (lf 43433863536647)) (lf 33539064422427) (lf 6510338127) (lf 3277139)) (node (lf 84122774184073) (lf 7047028807) (lf 1630361895557480490) (lf 3187075)) (node (lf 1400995) (lf 62128917192783) (lf 66528306159669) (lf 138548935098396)) (node (lf 8707709976289488486540) (lf 16711950549) (lf 3547567) (lf 16643981370))))) (node (node (node (node (node (lf 1138823) (lf 15033172035) (lf 1138823) (lf 1138823)) (lf 1360113478899417102) (lf 16711950489) (lf 3490065)) (node (lf 113809185431687) (lf 1414162721943142426) (lf 53332555735073) (lf 3473751)) (node (lf 32437539397651) (lf 13490512009) (lf 129758144512170) (lf 3506557)) (node (lf 1417379) (lf 53331750363153) (lf 112434676543674628493180980) (lf 475171))) (node (node (node (lf 10134610055) (lf 138552290541646) (lf 10134610055) (lf 10134610055)) (lf 97318323159184) (lf 121510733439131) (lf 3359023)) (node (lf 792721505079361672) (lf 139100905971869) (lf 827491) (lf 3162467)) (node (lf 85835946946058649289785356) (lf 120410282221707) (lf 132507057873069) (lf 117657408552976)) (node (lf 126455112851618) (lf 133605361361107) (lf 8121131113) (lf 16241279011))) (node (node (node (lf 2885902347) (lf 136354072559706) (lf 2885902347) (lf 2885902347)) (lf 133052920774802) (lf 53332555702301) (lf 3350935)) (node (lf 7748434236364146507923) (lf 1745097) (lf 1908841) (lf 3506539)) (node (lf 1269911) (lf 7315529805) (lf 13577380161132188991568) (lf 113259898847256)) (node (lf 58827831877675) (lf 14832804051) (lf 139104597409980) (lf 16107044910))) (node (node (node (lf 112709673787531) (lf 131956831289446) (lf 112709673787531) (lf 112709673787531)) (lf 450601) (lf 139103322218653) (lf 3342663)) (node (lf 10268893331) (lf 127008023060679) (lf 136905372803241) (lf 3539315)) (node (lf 15100813465) (lf 12322848423038629232654) (lf 1666395641519816754) (lf 10469531676)) (node (lf 90673421238059478307651596) (lf 118211661586583) (lf 1056865) (lf 16912449590)))) (node (node (node (node (lf 1335435) (lf 16241279043) (lf 1335435) (lf 1335435)) (lf 3288719405) (lf 1117010369560772760) (lf 3293467)) (node (lf 927820697673220230) (lf 4094124061) (lf 12987084341976450596896) (lf 3391835)) (node (lf 50031738707979) (lf 1663051) (lf 129207784521898) (lf 3441023)) (node (lf 1482925) (lf 63227757764691) (lf 136905641320629) (lf 14362001443))) (node (node (node (lf 13355901063) (lf 126458199326806) (lf 13355901063) (lf 13355901063)) (lf 63225610018867) (lf 120960977617050) (lf 3506479)) (node (lf 5570224147) (lf 499761) (lf 1892455) (lf 3408231)) (node (lf 86322065875085) (lf 129206509461643) (lf 139104396091597) (lf 128652524994576)) (node (lf 401449) (lf 120410953375891) (lf 2072701) (lf 16912449571))) (node (node (node (lf 10403045515) (lf 128657893703776) (lf 10403045515) (lf 10403045515)) (lf 958517) (lf 123709890977997) (lf 3506497)) (node (lf 99516339626131) (lf 47834058006599) (lf 66527500755017) (lf 3309933)) (node (lf 1318945) (lf 13758980237) (lf 132507057856689) (lf 10201374744)) (node (lf 58827831861259) (lf 2007253) (lf 1139544861982818492) (lf 475190))) (node (node (node (lf 112711552966797) (lf 131957099724906) (lf 112711552966797) (lf 112711552966797)) (lf 8120623129) (lf 8265136760400524181660) (lf 3293515)) (node (lf 118207768879239) (lf 127007486173319) (lf 1117024664621220008) (lf 3342709)) (node (lf 123705863938193) (lf 13893189774) (lf 134156727894226) (lf 123155772080156)) (node (lf 15906218155) (lf 14430150809) (lf 3227907) (lf 14630469690)))) (node (node (node (node (lf 1543626759) (lf 119860592590926) (lf 1543626759) (lf 1543626759)) (lf 62125695688721) (lf 51133398278171) (lf 3227941)) (node (lf 79724190736521) (lf 33539064438813) (lf 63229100089443) (lf 3244381)) (node (lf 10537361547) (lf 58829979607051) (lf 68726792478765) (lf 83572547584016)) (node (lf 56628003282983) (lf 50033618214931) (lf 139104933028053) (lf 15033172003))) (node (node (node (lf 92918464454791) (lf 136353804124246) (lf 92918464454791) (lf 92918464454791)) (lf 63225878470707) (lf 53332555817045) (lf 3424567)) (node (lf 10403094675) (lf 1441222253529661472) (lf 1612345848116068390) (lf 3178857)) (node (lf 8117288054694580748428) (lf 1053955576194228362) (lf 1080994218401956012) (lf 138548129792016)) (node (lf 11342766217) (lf 981902380739747986) (lf 14020102025498824900668) (lf 548910))) (node (node (node (lf 13624369291) (lf 138553498501216) (lf 13624369291) (lf 13624369291)) (lf 16443154611) (lf 121510733455517) (lf 3195205)) (node (lf 954862087250813074) (lf 47834057990151) (lf 108807751456828358694338600) (lf 3457393)) (node (lf 6509830173) (lf 1062970472097464460) (lf 16175136944) (lf 133051108442136)) (node (lf 128654404575394) (lf 47834326425623) (lf 8658067569) (lf 14630469686))) (node (node (node (lf 25839664226311) (lf 133057014022256) (lf 25839664226311) (lf 25839664226311)) (lf 991273) (lf 9298167940976408625308) (lf 3457359)) (node (lf 1253401) (lf 1035945575462789254) (lf 1630362445917470794) (lf 3424633)) (node (lf 417827) (lf 62127843434573) (lf 2007157) (lf 131951865233436)) (node (lf 12684992653) (lf 16711868617) (lf 3449251) (lf 15704342586)))) (node (node (node (node (lf 4764917767) (lf 128656685744206) (lf 4764917767) (lf 4764917767)) (lf 7583703081) (lf 12765570287955625000986) (lf 3162407)) (node (lf 6493974569610265067656) (lf 4094009373) (lf 133606435250403) (lf 3473761)) (node (lf 14698111123) (lf 120410416455883) (lf 110016824868412175078228012) (lf 9664118800)) (node (lf 88858040197222780681601030) (lf 102158438020455122562727954) (lf 1117027414004367540) (lf 15704342563))) (node (node (node (lf 1138699) (lf 126458467762266) (lf 1138699) (lf 1138699)) (lf 92487031301390908245950482) (lf 68725718605853) (lf 3473723)) (node (lf 14161207443) (lf 811075) (lf 127558852821158) (lf 3359083)) (node (lf 8117414157133615890572) (lf 5436448843) (lf 62129722695761) (lf 10200924184)) (node (lf 15637749897) (lf 6241820755) (lf 139104664527037) (lf 15033172014))) (node (node (node (lf 15944059559947) (lf 16241279077) (lf 15944059559947) (lf 15944059559947)) (lf 3691405351) (lf 139103322218709) (lf 3342661)) (node (lf 47832447000599) (lf 98531217785703672605851654) (lf 132506789404841) (lf 3391859)) (node (lf 10805813401) (lf 43435743043599) (lf 64329148555315) (lf 10940022812)) (node (lf 7315234859) (lf 12617996332616565440534) (lf 8658034785) (lf 15704342582))) (node (node (node (lf 9961593089371192508422) (lf 138554706460786) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 32439015923739) (lf 6376087639) (lf 3342675)) (node (lf 10805780631) (lf 7047094345) (lf 130307900334283) (lf 3219847)) (node (lf 1466531) (lf 53331750412305) (lf 68727329415221) (lf 376867)) (node (lf 26941189349415) (lf 15101239449) (lf 3383707) (lf 16912449594))))) (node (node (node (node (node (lf 1204359) (lf 15435874371) (lf 1204359) (lf 1204359)) (lf 1360113478899384334) (lf 16711753881) (lf 3162391)) (node (lf 13892722831) (lf 1548349) (lf 12987084341976450695248) (lf 3490135)) (node (lf 32437539397643) (lf 1908937) (lf 1062978719843958954) (lf 3359103)) (node (lf 1482915) (lf 62128917192721) (lf 112434676557187076642734132) (lf 1335354))) (node (node (node (lf 11208351879) (lf 119861129461846) (lf 11208351879) (lf 11208351879)) (lf 131953275011240) (lf 120410684874907) (lf 3408175)) (node (lf 1204243) (lf 139100905906333) (lf 860261) (lf 3309923)) (node (lf 85837127663781805736280084) (lf 129206375243915) (lf 139104127639757) (lf 119856431841296)) (node (lf 1384489) (lf 120410819158163) (lf 1693423836756607080) (lf 16241680498))) (node (node (node (lf 5033385995) (lf 138553095848026) (lf 5033385995) (lf 5033385995)) (lf 434227) (lf 68725987057693) (lf 3375425)) (node (lf 29139004497941) (lf 1745101) (lf 66528037642343) (lf 3539307)) (node (lf 1269903) (lf 7315628109) (lf 13577380161132188991536) (lf 117657945423896)) (node (lf 32438747488267) (lf 16443416787) (lf 139104597278908) (lf 16241279022))) (node (node (node (lf 95118293049483) (lf 133056342933606) (lf 95118293049483) (lf 95118293049483)) (lf 450585) (lf 139103053717661) (lf 3375433)) (node (lf 118207768879251) (lf 118210990497927) (lf 132506789159081) (lf 3178869)) (node (lf 15100813457) (lf 113813078204559) (lf 1666395641519685682) (lf 113260167282716)) (node (lf 11879686315) (lf 118211594469526) (lf 3162371) (lf 548922)))) (node (node (node (node (lf 1335443) (lf 16643981379) (lf 1335443) (lf 1335443)) (lf 3288719401) (lf 1117015867118911640) (lf 3375389)) (node (lf 26940249612303) (lf 8389107771) (lf 15101304993) (lf 3440987)) (node (lf 10404224881745549475850) (lf 50033081294923) (lf 1941613) (lf 3473791)) (node (lf 98967590600866) (lf 63228026200147) (lf 139104664576213) (lf 14362632278))) (node (node (node (lf 13356032135) (lf 128657222615126) (lf 13356032135) (lf 13356032135)) (lf 63225878454323) (lf 120960977551514) (lf 3522863)) (node (lf 3422773267) (lf 499745) (lf 57731273252903) (lf 3424615)) (node (lf 121506572230797) (lf 129207314768011) (lf 139104396091565) (lf 131951059927056)) (node (lf 7046832169) (lf 133605092909203) (lf 68727329366109) (lf 16912769148))) (node (node (node (lf 11476787339) (lf 131956428636256) (lf 11476787339) (lf 11476787339)) (lf 7852236853) (lf 139103322218715) (lf 3522881)) (node (lf 117108525670547) (lf 56630151028807) (lf 66527500754985) (lf 3342701)) (node (lf 2214830105) (lf 15906611405) (lf 16175169768) (lf 126454038577176)) (node (lf 90068884478223274941366282) (lf 16443482325) (lf 1056863) (lf 548918))) (node (node (node (lf 918828891648401546) (lf 133056611369066) (lf 918828891648401546) (lf 918828891648401546)) (lf 434201) (lf 9298167940976811344028) (lf 3342667)) (node (lf 14429642899) (lf 127008023044231) (lf 1925227) (lf 3252619)) (node (lf 123705863905425) (lf 13893157006) (lf 134156727894194) (lf 10469810204)) (node (lf 12685025453) (lf 15101255881) (lf 3293443) (lf 15033172026)))) (node (node (node (node (lf 2617368583) (lf 123159127523406) (lf 2617368583) (lf 2617368583)) (lf 3288702993) (lf 51133398212635) (lf 3260709)) (node (lf 97316511015053) (lf 68723570860077) (lf 106993846205060452603936802) (lf 3318163)) (node (lf 14698127515) (lf 99739700883462732043010058) (lf 68727060930637) (lf 85771570872336)) (node (lf 30239724199943) (lf 63227757748243) (lf 139104933028021) (lf 15033720928))) (node (node (node (lf 92919001391241) (lf 138552827412566) (lf 92919001391241) (lf 92919001391241)) (lf 63225610002451) (lf 53332555817037) (lf 3522871)) (node (lf 12013707411) (lf 581699) (lf 1612345298024710182) (lf 3211625)) (node (lf 8117414157133615939732) (lf 1053962173263995018) (lf 1135037413930401964) (lf 85772107743256)) (node (lf 15637749927) (lf 1089988771796639890) (lf 14020102025498824769596) (lf 13825065006))) (node (node (node (lf 13624500363) (lf 15435874405) (lf 13624500363) (lf 13624500363)) (lf 12685058197) (lf 139103053766861) (lf 3227973)) (node (lf 1237015) (lf 56630151012359) (lf 108807751488355205353373736) (lf 3482023)) (node (lf 2214797329) (lf 1695823) (lf 132506990739632) (lf 136349643374616)) (node (lf 1417261) (lf 1540282755446358086) (lf 8658067553) (lf 15033172022))) (node (node (node (lf 43433863553039) (lf 136355548954736) (lf 43433863553039) (lf 43433863553039)) (lf 991257) (lf 6510338139) (lf 3490127)) (node (lf 1677910037) (lf 1646665) (lf 1630362445917470762) (lf 3449251)) (node (lf 811043) (lf 53331750412361) (lf 68727597867123) (lf 133051376877596)) (node (lf 15906349229) (lf 14430052505) (lf 3482023) (lf 16107044922)))) (node (node (node (node (lf 4765048839) (lf 131955220676686) (lf 4765048839) (lf 4765048839)) (lf 7583703057) (lf 12765570287955624935450) (lf 3162411)) (node (lf 720655664502898824) (lf 8389107757) (lf 128658297348258) (lf 3490145)) (node (lf 14698111115) (lf 129206509478091) (lf 110016824881924623227781164) (lf 9664151568)) (node (lf 88859811120682653817520134) (lf 120410953392339) (lf 1135041812513849524) (lf 15704809578))) (node (node (node (lf 1812062219) (lf 128657491050586) (lf 1812062219) (lf 1812062219)) (lf 133602810945683) (lf 68725987057749) (lf 3506491)) (node (lf 12013756563) (lf 630857) (lf 1044962122311188646) (lf 3391851)) (node (lf 1319067) (lf 6241755211) (lf 62129722695729) (lf 10200989720)) (node (lf 1400875) (lf 7852433491) (lf 139104664395965) (lf 827438))) (node (node (node (lf 24740957921293) (lf 16643981413) (lf 24740957921293) (lf 24740957921293)) (lf 3691405335) (lf 123709890928797) (lf 3162439)) (node (lf 47832446984211) (lf 118211393167559) (lf 136904835915977) (lf 3424627)) (node (lf 10805813393) (lf 12322848423588720623686) (lf 64329148424243) (lf 10469359644)) (node (lf 4094042157) (lf 14430134471) (lf 1056889) (lf 16107044918))) (node (node (node (lf 9731956875) (lf 138555109113976) (lf 9731956875) (lf 9731956875)) (lf 1414163272303001642) (lf 6376087631) (lf 3359063)) (node (lf 10268893321) (lf 12101532530700077023240) (lf 130307900137643) (lf 3375485)) (node (lf 1859747) (lf 62127843434513) (lf 68727597867093) (lf 1335342)) (node (lf 26941189349391) (lf 16711852185) (lf 3162383) (lf 13825065027))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c6a440c4a90a39 0xd7a441c21f0426 0x12c2442c37b08f6 0x12ca443c2b7057a) (w 0x191a444c17102ee 0x17ec327488b8e12 0x1bd637b86f48c9f 0xb22446c49d0975)) (q (w 0x1c24312488f87ee 0x224e26385a69123 0x22562fe87070ba1 0x1a6444bc7090e0d) (w 0x226e24688998ba2 0x1ac244ec7090c71 0x228625b889f8bee 0x225e2e888970de1))) (q (q (w 0x10a2312c88b0c49 0x6dc27648a38652 0x229e38486d2914b 0x147430a86ef0d95) (w 0x181635086048a3b 0x1dd2454c1990405 0x1742455c8410876 0xa343ba48ad8e22)) (q (w 0x22c616583d6915f 0x22ce23b8479104d 0x22cc414847d1071 0x22d60e482049167) (w 0x18c245bc6990919 0x60411e86110df6 0x18c6010803a847b 0x229e2a288a70d55)))) (q (q (q (w 0x22e60f481ed0b89 0x153a45dc89d0c8d 0x16242b848bd8a42 0x1c04381869a917f) (w 0x230e3c780109183 0x1934462c6a10d3d 0x19d2464c48b118f 0x1a8433b46758dae)) (q (w 0x18d2465c62d0cef 0x1c0c32445f58bea 0x1c2434546358e02 0x18fa466c6990c93) (w 0x1c0c31d45f98bf2 0x17e62fc8692919f 0x2152468c5e50fdd 0x179441c48d38bb2))) (q (q (w 0x1e4e3c9801091ab 0x423d7c7af0021 0x1e1c00847978f2e 0x235e08981150f0f) (w 0x186c16085f30cb9 0x236e174836891b3 0x124246ec70d0ba1 0x100c1fe82c908c2)) (q (w 0x118422e82c891bf 0x115c18e842e91c3 0x223e1f6888e91c7 0x205a472c5f70c55) (w 0x42473c7970112 0x1e3c40988e98112 0x20a23c7c8e708f2 0x1e3c475c47b0902))))) (q (q (q (q (w 0x1ef423c87b88f1f 0x47408f801091db 0x23c6114828091df 0x1a0a479c44f0921) (w 0x1c2433f48f58dee 0x1e0e3c1801091ef 0x18ac47cc6d70e1d 0x23ee103862b8ba2)) (q (w 0x20d2317c5fb0c5d 0xb2247ec7d304d2 0x23dc34c48ff88ae 0x240e38187009203) (w 0x24163eb826910a5 0x186a483c6530581 0x10ba2f9c1810be6 0x231c15a461b8656))) (q (q (w 0x1fbc23c87ea918f 0x147628e81809213 0x42485c5890add 0x1274282490d80a6) (w 0x19c63848670921f 0x1c0c34649118d32 0x107448ac6811227 0x21ac26c8878922f)) (q (w 0x246e16f836e9233 0x20b241ac5df1069 0x154a48ec83109b2 0x177c429491f8a5a) (w 0x227c34249218bca 0x249637b86729247 0x249e147828d0ef5 0x174415a888b0e0d)))) (q (q (q (w 0x1dc2494c2a11117 0x1fe2495c7f3051a 0x1f2a496c777051a 0x42497c75f0542) (w 0x1e2c00849318efe 0x11a4153813a8f17 0x6cc0db85549267 0x24de3508710926b)) (q (w 0x1b5249cc3070aa9 0x10f441c493b8bee 0x142249ec76d10aa 0x1af249fc1e903ee) (w 0xbb41b746bd8e12 0xa640e482829283 0x25161c484309287 0x1b6a4a3c6f70dbd))) (q (q (w 0xbac1b746db8e12 0x1f540cc883c9293 0x3c407780109297 0x253e37d85e6929b) (w 0x25460c080030c22 0x1c7a4a9c1c30396 0x1b724aac7e9010e 0x72410446dd8e06)) (q (w 0x2566134887092af 0x189610286250569 0x256e2e78211051e 0x179e2f485e70005) (w 0x1e5a2f4c02d06dd 0x1c0c313495d823a 0x1d5a31dc63b12bf 0xa0a4b0c26704d2)))))) (q (q (q (q (q (w 0x5e40d248bb9176 0x1fec0e487c8834b 0x259613487b092c7 0x259e3eb847b0fa1) (w 0x25a6429847b1045 0x19024b5c04f03a5 0x143c2dc45fb8bf6 0x25be133874692db)) (q (w 0x12da4b8c4930a05 0x5fc25049738332 0x25d619483708943 0x25de40b84791025) (w 0x25e647588b30652 0x192a4bdc5210a09 0x15d42e145f78bee 0x17de2fb86d492fb))) (q (q (w 0x25fe2ba82870b8d 0x15a24c0c5210b85 0x114c47f4983846a 0x25da4c2c42911ff) (w 0x143c4be48eb91d6 0x1b5c36149778ac6 0x170a4c3c63d12fb 0xa024c4c5c904b2)) (q (w 0x72427c498b846a 0x13e44c38282931b 0x263e38186be930f 0x17224c8c3c7076d) (w 0x265614389938a1e 0x1b024cbc1630e49 0x158c27a86df0dee 0x26662fd827e8dbf)))) (q (q (q (w 0x1afa4cdc4db0a9d 0x143c27a46bf92be 0x2676287854e92bf 0x20f24cfc20b0aa9) (w 0x17224d0c84b08ee 0x1bec33c49a3879e 0x19a24d2c6530cf3 0x22c49846698df6)) (q (w 0x1f14108872e934f 0x26a24d5c2131353 0x14442dc49a99106 0x26be170836e935b) (w 0x10c24d8c3c30591 0x14442a449b38756 0x26de37b86ae936b 0xdb24dcc44d085d))) (q (q (w 0xb7c164404d809a 0x26f622682c89377 0x26fe015802f07cd 0x10c24e0c3cb0591) (w 0xd2421649c391de 0x154c0dd84ea938b 0x4fc24844eb8a9e 0xfa41f782c8938f)) (q (w 0x272e17583e69393 0x10b24e6c1610921 0x274616489cf8796 0xb224e9c4010591) (w 0x21c44149d58602 0x26f622589bc9107 0x12444ebc14306d9 0x25de4bb84f493b3))))) (q (q (q (q (w 0xdba4edc97d09f1 0x1cec00849dd8292 0x17f437f85b88e77 0xc4a786528bfb) (w 0x8cc4a846538582 0x60c008494f8456 0x277e26285aa8307 0x155a46cc8d90301)) (q (w 0xf342e149e18416 0x1edc24087b893c7 0x1ee423e87ba93cb 0x1ec4133873c93cf) (w 0x1edc23d87bc93d3 0x27b618082f093d7 0x11c2463c8c70911 0x1232237c46f058e))) (q (q (w 0x1a8436c4471870e 0x115c191842e93df 0xf3e1e7856c93e3 0xda24f9c3a5085a) (w 0xc041f349f58652 0x7dc27e853493ef 0x171c2e1856d0696 0x27164e2843093f3)) (q (w 0x21da4fdc2990505 0x17942ef884f07e2 0x27fe44c848893fb 0x106c500c9130e15) (w 0x175c21c8a038ba2 0xc4c3294a0588ee 0x7dc2e14a07861e 0x10a402a83349413)))) (q (q (q (w 0xd3c29b4a0b885a 0x283e2f185d0941b 0x9f627d827d0ad1 0x284620d85fd0d15) (w 0xea509c51109e9 0x1552182c023060a 0x24042464a1589b2 0xe2c329490187b6)) (q (w 0xff41644a17872a 0x13142aa4a198806 0x274e1fd89d29437 0x15542a781f31419) (w 0x1a4c35088ac943b 0x1b0c36b8690943f 0xc44361c4fb0836 0x288e17483e69443))) (q (q (w 0x132512c439083d 0x2334244404d80aa 0x19143374a27883a 0xc6600183190be2) (w 0xc7c514c5270a05 0x28b6043836e9457 0x151a4f7c9ef0d3d 0x15c2268c4d1043a)) (q (w 0x1f2a517c5750452 0x37439e4a318a42 0x174c51887c49467 0xdec2a24a318bb6) (w 0x28de1bb848c946b 0x28e6246837b0f89 0x1c243e586990a42 0x17444ff87070872))))))) (q (q (q (q (q (q (w 0x174449b86869477 0x28f638585d0926f 0x27fa51fc44713fd 0x1c0c3854a418872) (w 0x290e2e8870b8e02 0x16d232ec65d0581 0x124c2864a458dfe 0x174447c86b0948f)) (q (w 0x1f1426388f98962 0x18d631a85b89493 0x1ec41f6826d0e79 0x12c2525c3eb0f92) (w 0xa3c3d948a7914e 0x1742527c5b9149b 0x1b5436b8a518e1e 0x292c17a836894a7))) (q (q (w 0x11fc0ac8a3a94ab 0x27241f687bd0e7a 0x5644804a3b858e 0x28cc1ed490181ba) (w 0x1c3437b868307fe 0xb4c23f87b10ba2 0xfec3de4a338f82 0x131c1bd88a694af)) (q (w 0x29663508686914f 0x1ecc383828f0bf9 0x10e423f85fd8ba2 0x229c3e285210f96) (w 0x16e2453c50f05a6 0x1f22385c5d10e16 0x1ee45198a5b92ca 0x1eec52a87b71476)))) (q (q (q (w 0x90400581d29467 0x29562fd87129477 0x23ba52ec5d1050a 0x270c5194a5f8efe) (w 0x225c44949c38efe 0x902530c7c51467 0xf342b64a638efe 0x270e4e184fd14cb)) (q (w 0x17f231bc6510c6d 0x1ef4533c4390a1e 0x1ef423b82c71392 0xda2534c2c71392) (w 0x5644ff4a6b8596 0xdb4014836894db 0x29c644c848694df 0x1ef44b283fb0f91))) (q (q (w 0x1eec53489e714ce 0xbac012837094cf 0x9b43d84a699396 0x1cf2539c73d0f92) (w 0xdec3e483ff1202 0x29bc3db82d3114e 0x14843e287c10f62 0x124c52587b90f7a)) (q (w 0x229e4e1858f0ada 0x23842e382510481 0x1c45389018efe 0x279c4e1858f0ae2) (w 0x1eec53387cb1496 0x15cc2c98a62914f 0x229c2c9c4fd0ada 0xa02453c9c3000e))))) (q (q (q (q (w 0xf2c2144a4b8532 0x1c2c988a714c7 0x27bc24345939386 0x18dc13048a78a8a) (w 0x299e24e8a649387 0x274c3de45938b26 0x295a53ac7c50bc2 0x29d429087cb0bae)) (q (w 0xb1c2c98a310f92 0x82c050871a8b27 0x23e038808f029a 0xe1c52bc0870e35) (w 0x1c1c3848699090e 0xdb43e285d50ba2 0x1c2434c848694ef 0x17545384a798e0e))) (q (q (w 0x29ee3db837b0f8a 0xbd253bc7c514ee 0x29da53ec36914de 0x148c1a5843908ee) (w 0x164c16485270f96 0x29fe1bd854894ef 0x1c2436988830a8d 0x1f2426384b10d56)) (q (w 0x25ac286849307e2 0xb2c3e087c50efe 0x17541b4836d14fa 0x283a355c7cb0f8a) (w 0xf6c34386a10e22 0xb4c39e87b101ba 0x11fc1f887b9080a 0x1aac3db8a5b0d0f)))) (q (q (q (w 0x1f14295834b0a1e 0xb2429385230f82 0x1aae53b87bd0b26 0x1eea388c05303a5) (w 0xd3c1a586ab0852 0x28ea355c5930592 0x15b42b9850d04aa 0xd2c29586ab093a)) (q (w 0x164e3bf85930592 0x29bc53e83af11d1 0x164c53d877f06da 0x149c3e584390f8a) (w 0x1ef42c989b108ee 0x1aac29189b08d57 0xd2c4d846ab8b26 0xd8a355c5930d56))) (q (q (w 0x19cc2468549011e 0x1c2437b86990da6 0x11e41eb867f0d06 0x29f43db82d306f6) (w 0x149c3e585d70696 0x1ee43e083530f8a 0x143c1c487bd0756 0x1eec1d282c90a46)) (q (w 0xf5a047c5930d56 0x27941698673926e 0x1f2c2ea8a7d0f6e 0x1f144e9834b0a4e) (w 0x23c1f887b90712 0x274a33fc7c10b26 0x23c33f86ab8a46 0x19fe1ef8368811f)))))) (q (q (q (q (q (w 0x1baa047c08f14b5 0x14ac0c748838d2e 0x23a61e3858d0592 0x2c507c1d30a19) (w 0xb241da834b0a56 0x29de29389b09477 0xe1c0a680a50e35 0x1c0c34d84870912)) (q (w 0x11dc21c85b30e02 0xec4486842e814b 0x6d40d980a50f76 0xd4c25e850d0342) (w 0x1f2c270834b069e 0xf1c2c488e90592 0x164c287877f0aea 0x12ea052c08f093a))) (q (q (w 0xdec45384c507be 0xed41a588db0f6e 0x15bc061850f0592 0x164c047849d014a) (w 0x160c4418662814b 0xe0c127801d05ba 0x16cc1eb83d906f6 0x1a6437f8681090e)) (q (w 0x1a2c34687090e06 0x1434186841b1422 0xe8429c87b903da 0x10e405282c70776) (w 0x1efc3da841108ee 0x164c1c4850f0ab2 0x1f14047849d095a 0x10ba052c5ad0b46)))) (q (q (q (w 0xd3c295850d0e22 0xd4e1d282c90696 0x294331c7bb093a 0x164c53b87cb011e) (w 0xf1c51d40a58efe 0x1044047849d0efe 0xed2345c59307e2 0x15bc061868d8786)) (q (w 0x23c24e84110d16 0x164c05287bd07e2 0x2941a987ba814b 0x23c24e85930efe) (w 0xd4e32b82c0814b 0x1c6c32bc08706d9 0xdec1c387b70d17 0x1c04381869b090e))) (q (q (w 0x10e423b85750b66 0xdec53847018f96 0xed446d87b70e07 0x1044380856f0186) (w 0x1f2c21c849d08ee 0x143c164834b0a4e 0x1c063e2808f0b26 0xbc008832d05e1)) (q (w 0x13b428684bb097a 0x68a388c18903da 0x13b425d84bd05da 0x220c0c582409107) (w 0x12f401782f09107 0x220a486c4bb11d3 0x1a141eb4883893a 0x130c36a82cb0dae))))) (q (q (q (q (w 0x131427681b70a8a 0x220c3db837b121a 0xe841e387b90ade 0x143c3bf87010752) (w 0x23c24e85930712 0x1b5623b80a50f8a 0x1c0625d88a50985 0x164c3bf86d50cc5)) (q (w 0xf7c2c946d5811e 0x164c3bf8a3a9107 0x127438088830822 0x14e2452c0a5011e) (w 0xf1c388856f1202 0x1dfc45282c70752 0x1b543de88830b26 0x294047849d0e02))) (q (q (w 0x23c2c9877f0cc6 0x14344b5836c814b 0x198e24e8011065a 0x130c36ac02706dd) (w 0x198e24e866305da 0x130a388c333141d 0x1c4400282f10346 0x1c4624e890d09ba)) (q (w 0x1c44292877f0cc5 0xb241d483a50742 0x1dfc05285250a46 0x1ef2047c08f0b26) (w 0x17542eb87c50d56 0x28c43e48a770f96 0x9fa047c593011e 0x16242e140a5949a)))) (q (q (q (w 0x198e21c8a708b27 0x1424355c04f06d9 0x1a2a441c31f0e23 0x1c2434c8487070e) (w 0x1f1421c85d10e0e 0x22e40e9468b88ee 0x220c34587cb0b12 0x1a2e18f85090efe)) (q (w 0x1c6a441c77f1299 0x23c34548a582b6 0xdec23b86628d17 0x27fa331c7c50f6e) (w 0x10cc234875f02a2 0x198c3e581518b26 0x11dc34583f90e7a 0x23ba331c2c9011e))) (q (q (w 0x1eca345c77f14d2 0x18fc28481bf13f6 0xdec243869f0d42 0x1f2c34587b713d6) (w 0x10cc22c88ff0ebe 0x271419181030852 0x23c24186630f76 0x1ef2331c7c50592)) (q (w 0x164a331c66307e2 0x17843e587bd11c2 0x11e453c468b8baa 0x29f2480c37b11df) (w 0x24043db894d863e 0x1f1416484390ba2 0x1742480c7b908f2 0x23be3db837b11de)))))))) (q (q (q (q (q (q (q (w 0xc8c214843314fa 0xb2423c89010f76 0xb22480c7b90f8a 0x1a1c3e049fb929a) (w 0x2943d946878f8a 0x27ec34387b6814b 0x1a2c33189010f7a 0x10a2343c08f0f8a)) (q (w 0x1eec507c323089a 0xb2448087bd0d0e 0x23c3e2868b0cc6 0x279c47787bc8d0f) (w 0xd2447f846114fa 0x1a1c3e585930866 0x1a2c33187b90592 0x103a331c08f0f8a))) (q (q (w 0x12c416583e701d6 0x174438686f70d5e 0xb2418f85030926 0x131c2ed8477011e) (w 0x1682343c7bd0f92 0x2fc0e98571031a 0x1eec4e280530022 0xc7c53485090d0e)) (q (w 0x16b4164808f0efe 0x1a2e32d82c08d0f 0x18642588697059e 0x6b42b681810926) (w 0x152c2ba857f0b02 0x1be435986d91126 0x121c28c869f0d42 0xdec26385db114e)))) (q (q (q (w 0x1eec19184288df3 0x27ac37c84330872 0x1ed43de86870f6e 0xcec3e087bf0efa) (w 0x198c3e487c50592 0x229e13b873c8d0f 0x23be2ba84930ad9 0x1bc435788930962)) (q (w 0x1c1c38687090dee 0x1682449c4c70bb6 0x24062b6857304aa 0x29ca449c8930ba1) (w 0x1a1e331868707e6 0x27ec3db82d311f1 0x1f2426385db08fa 0x240424987c10f8a))) (q (q (w 0x1a1c3dc86630b5a 0x1edc4f286f891f3 0x10cc2268a7d0f7a 0x23e43dd83230852) (w 0x1efc3be87b50d0e 0x1f14164833b0f82 0x224a343c6630f92 0x11dc3e086f98bb6)) (q (w 0x3ac1f348938f8a 0x1ef420788930596 0x74a449c6630f92 0x24fc1aa836d0096) (w 0x169a025c31f0a12 0x12c3db847f112e 0x23842e185c90aea 0xb24047877f1126))))) (q (q (q (q (w 0x198c3e484c70bb6 0x1a1c3e587c10f8a 0x224e19189848097 0x1edc16986f90f91) (w 0x12c3dc89e713f6 0x1a1c3e588930f76 0x1f1433182c90f82 0x154c0f3896a8097)) (q (w 0x198e18f850906da 0xfe4343ca6d0e79 0x175c3db847f0df3 0x1bac2c148938872) (w 0x196c2db8697049a 0xddc1c582c1149a 0x1efc3da848707ae 0x10e42eb847f0b46))) (q (q (w 0x1c1c38486ff0d32 0x196e38686f70d06 0x12c425b81ab09ad 0xb4c32d85d08357) (w 0x15642eb88930f72 0x1edc23f87c10676 0x23c164804b0cc6 0x79c0e9465b8efe)) (q (w 0x1a0e2818505064e 0x1b5c38785d90ba1 0x1a0c24984b10d62 0x13141f887b905a6) (w 0x196c3de854f0aa6 0x1dfc33187b708fe 0x12c16487c1011e 0x198e0ad8a568cb7)))) (q (q (q (w 0x196c025808f09d5 0x153c272818e8cb7 0x17141a48251127e 0x13ac2c485930ae2) (w 0x23c3bf865b0f96 0x154a32dc04b0592 0x271402981d303ce 0x1a0e19185090efe)) (q (w 0x1eea358c9a50581 0xb24025865b0d06 0x10e4536404b811e 0xffc2c9873d0f96) (w 0x196e1638a750796 0x1a843268a4d0569 0x1a0e21c84890d3e 0x1a0c0ac83ff0e79))) (q (q (w 0x279c32d85530416 0x29232dc08f0822 0x153a052c229037e 0x1a4a341c4b1098a) (w 0xf2c2c946938d42 0x1f2c2eb865a8d3f 0x274c3de808f0d3e 0x196e02582c707d6)) (q (w 0x19443208a4d0501 0x40c3d985d10e26 0x190611483cb085a 0x1902229c4530b25) (w 0x298c19489e50bb2 0x29542e8464187d6 0x114c32087ca8ca3 0x15c4047865b0f76)))))) (q (q (q (q (q (w 0x12c2025c04b0b16 0x29243e04453898a 0x196e037813a8c83 0x16da34fca610f81) (w 0x12c52d46a1949a 0x194632882808097 0xcca37bc13f0859 0x1c1e282850300ae)) (q (w 0x1aba386c66306d9 0x11742e146af924a 0x170c3e5470f8b1e 0x225e21984391127) (w 0x23e62e88a010839 0x170a492c3cb0921 0xb4c1af49a591c2 0x279e169888493cb))) (q (q (w 0x24324f5c1e903a5 0x172448083f10b52 0x29941648349063e 0x140c02b89eb0ada) (w 0x23c025890f093a 0x1bfc3504a018efe 0x10e405286390e12 0x18e6533804a814b)) (q (w 0x1eec2e480a50f95 0x18e416483230692 0x15b42ba8a010f7a 0x15cc281805713d6) (w 0x23c025890f093a 0x13642a740a58efe 0x24042ea87c50c73 0xb241a485c90f96)))) (q (q (q (w 0x1dfc02b89eb14ca 0x12744878503014a 0x26c4025c08f0096 0x6d60da8630814b) (w 0x68a24fc17f093d 0x5fc25141a382f2 0x74e0bd81d28947 0x9120eac17b03a9)) (q (w 0x5f4121424582fa 0x9060be82408487 0x27f2318c089134d 0x5f44f547098bc6) (w 0x73e0b981ce8eff 0x1612269c4a709a5 0xae418d45858956 0xc5e15c83168637))) (q (q (w 0x13520e8c17303a1 0x129c26b44d5894e 0x161e255858689af 0x8ea2c1c4ab0b05) (w 0x5c40ce423b82ea 0x147e254851e833b 0xe7228dc4a90a35 0xaec1cd439d8576)) (q (w 0x67e0b8819e8737 0xb6a16ec2b705b9 0x5dc24c42db856e 0x125e0bb84968933) (w 0x24ca24dc1770935 0x11dc512493380da 0x11c62f08470934f 0x25aa11ec1750479))))) (q (q (q (q (w 0xae418c496b82f6 0x254e0b989528633 0x231a4d8c2b9140d 0x11dc52048c78bca) (w 0x27f615d8a1693d7 0x24a2500c477144d 0x177c45b49298bb2 0x17be2f78002916f)) (q (w 0xa2f8c5f10005 0x17b400145eb8bd6 0x17b630881808007 0x602308c6130301) (w 0x185c0c046138c2a 0x60630c81808c2b 0xb020f2c62303c9 0x196416046178caa))) (q (q (w 0xbfe33382fe8583 0x7922e8c7130ba1 0x1bec35241e58dae 0x188e37d865e8c33) (w 0x181a2ffc6fb0bfd 0x1bec30446078df6 0x187637d861c8c13 0x17aa30fc6fb0c3d)) (q (w 0x1bf430845eb8dfa 0x185e37e86168c23 0x184a001c6ef0005 0x1bbc1a946138dde) (w 0x1856368861486a7 0x180a160c6d10581 0x1a5c30646038d2e 0x195634b866c8c1b)))) (q (q (q (w 0x1a2a2f7c6970bdd 0x19142f846598d2e 0x5e60bc80108be3 0x420c3c1870021) (w 0x5ec008417f82fe 0x5f60be801082f7 0x420c2c1850021 0x1e9c00846458f36)) (q (w 0x199e3d180108cbf 0x42336c75d0021 0x1e7c008468b8f56 0x4638c80108d2f) (w 0x63a004c009031d 0x3c0c7400d801a 0x63e15e8498801f 0x126a24bc2bd092d))) (q (q (w 0x12940c74499857a 0x125e2528496831f 0x27aa24cc4a50931 0x248c258449b8bae) (w 0x1b461c486728d4b 0x1f2236bc5d90f95 0xc444f246ef8bbe 0x1bf60848a4a8df7)) (q (w 0x5f2389c49f0ad9 0x124238cc00d0012 0x18c41b7475d88c6 0xed4061856e8f37) (w 0x1e8e1a785528f3f 0x23623d3c52d09d5 0x1522267c4cd099e 0xf7c3cd47ab94a6))))))) (q (q (q (q (q (q (w 0x279606e87b09247 0x1cf44568a5907b2 0x281e190893093d7 0x29f250bc325085d) (w 0x10144f44a25863a 0x28c601f89fc944f 0x15ca1e7c3c5079d 0x108251dc56f078e)) (q (w 0x14419b4a41922a 0x14da524c36f06d2 0x14de2a7855503e6 0x14d2525c2510481) (w 0x17ca52ac5c703ee 0x18d415a4a57853e 0x298605e83b48c6b 0x1242531c4930ae5))) (q (q (w 0x296a0b6c46302da 0x244984a27944e 0x15c2532c00d001e 0x29a61148a678712) (w 0x1242538c0d70295 0xe245314a7382ca 0x71446c4a638452 0x1f14288870a94eb)) (q (w 0x136450e470b8f86 0x143c105863494ef 0x18d626c854f0aaa 0x222a3d5c5110f55) (w 0x7bc1124a799352 0x153c2a985c909ba 0x12418b4a7b8a5a 0x5844978a789503)))) (q (q (q (w 0x10b2497c14d02ce 0x26c2541c1030712 0x290c2db4a858732 0x14441888a10950f) (w 0x2a2628785529423 0x8d43d84a8b8b72 0x1417a836e951b 0x2a4619b8a8f80a2)) (q (w 0x157c20e4a9394fa 0x1c022afc5b70dfa 0x29642b184931162 0x1bf651e88ad0dba) (w 0x1434458c1ed0a71 0x170c2878544952b 0x2a6632c86b8952f 0x1b3254dc5210e0d))) (q (q (w 0x1a1254ec51b0cb2 0x12541eb84f512fa 0x2a7e1c9831105a6 0x2a861b78089066d) (w 0x1eca551c07106e1 0x29bc4984a8d951a 0x2362552c427009a 0x151246cc5190a2e)) (q (w 0x29542e14aa78a22 0x170a554c59514ab 0x4242af4aab8b2a 0x15dc449455f887a) (w 0x9642e448938aea 0x2abe12c859c955b 0x352558c9470d1d 0x2d609e8139016a))))) (q (q (q (q (w 0x172209ec02907cd 0x140a557c5c3155e 0x13742a74ab38692 0x17242c882a714ca) (w 0x1d7c219852d112e 0x5544634ab58876 0x154c3af820b156f 0x170c2e28469050e)) (q (w 0xc445014ab98a5a 0x106c1ac84869407 0x23d448988c507ae 0x2aee46e8a3d115a) (w 0x134a55ec8c5090d 0x2aea55fc5a70362 0x11a41644ac18726 0x2b162e48ac388ce))) (q (q (w 0x1b3a563c30d0835 0xf2c4f14ac98be6 0x2b2e1108a6493c7 0x229a566c9e3155d) (w 0x9f421048a7911e 0x2b3e28885b284fb 0x12ea28dc6cb0a35 0x2b4e1728ad189b6)) (q (w 0x12ea350c9030d41 0xc0c2a74ad585ca 0x2b660f381d295af 0xb242d9852d0f95) (w 0x2b6e28783bb077e 0x240256ec3070a9d 0xfc1b24adf893a 0x6c4d885e7083e)))) (q (q (q (w 0x1a9c24c83db096e 0x121c1b98659120e 0x26dc4898677118a 0x237451e88ad11ea) (w 0xb4c55d838b072a 0x541b249b18f82 0x63a570c2d507b6 0x2b8e1b284fb05a6)) (q (w 0x1612572c49d0a05 0xe842b64585849a 0x16142d34ae78b1e 0xf5c20988848b0b) (w 0x2bae17284c095d3 0xcfe1a1833f06bd 0xd7c02180150be1 0x2b41ce4aed86c6))) (q (q (w 0x19f2577c3d707b6 0xf6c056839d15da 0x136c446439d87ae 0x13d43e1467d811e) (w 0x2bbc16583590cfa 0x241c3538679031e 0x1ed43df83770cb2 0x19f63e3850f0f82)) (q (w 0x2bb61bb82cd0739 0x10ba578c117085d 0x2bd608d8af3865e 0x12a358c6b115dd) (w 0x10b257bc2c9074a 0x2bee1c48af9822e 0x2bf630b86b7157d 0x152257fc0bd1261)))))) (q (q (q (q (q (w 0x1a542244b018566 0xe242b6444986a6 0x158c059839a8d2b 0x1a9c24b439b8aca) (w 0x148c19185029607 0xd7c021831a960b 0xd3404f431b86c6 0x10cc1d58af8960f)) (q (w 0x74a584c4470ebe 0x140c28281e9065e 0x2b2a585c5210b92 0x5543af4acb89ba) (w 0x2c3e2f986ba961b 0x1bca527c50f149d 0x16ec2a746a18d42 0x230646084888de7))) (q (q (w 0xb140254b118b6e 0x6cc0d14b1395be 0x2b3e2bb8ace962b 0x14e24d9c11b1365) (w 0x143404781ed0586 0x90258bc49d15ca 0x20c0a54b1984aa 0x1d7c38d80e9022e)) (q (w 0x5640aa815b0e7a 0xc0c25e4b1b829a 0x45c1544b1d8986 0x2ade1468ab6963f) (w 0x1c1a590c5bb0ad9 0x2c8e24e8ae50692 0x24c2592c3071179 0xeda076c0ed01ce)))) (q (q (q (w 0x283c593c42f0182 0x2ca6163844d0646 0x2362595c9350345 0x16dc2c0857f04ea) (w 0xa3c4454b2d8b72 0x2cc6180888c965f 0x12424f2c9e50e79 0xb4c1eb4b338866)) (q (w 0x2cde1c483d6966b 0x2ce616184db0a6d 0x10ba59dc52d155d 0xedc00580c1066a) (w 0x17cc37643359416 0x13f4578875e967b 0x18d4486854f088e 0xffc1644b3f89b2))) (q (q (w 0x2d0e21783231683 0x1d7a59fca4d167d 0x23d422383d715f6 0x2d1616988dd13fe) (w 0xd5c5a28b3f0f81 0x2d1620389e8967f 0x296c1e98b3f0f95 0x2d1452d4b3f8f7a)) (q (w 0x23142464b3f967e 0x2d1e1bd889a968b 0x1ef459f8b498f8a 0x297c2038b42967f) (w 0x296c0ac8b1b0e7a 0x52c0748afe9687 0xc34197836100e2 0x1cf408b842d085e))))) (q (q (q (q (w 0x5340aa81590ebe 0xdec528867515ff 0x2d0c59f4b4b8f8a 0x101c1644b3f8f7a) (w 0x1cf43af845908aa 0x9fa5a1c15902aa 0x11541644b4d837e 0x2d0c52d445588b2)) (q (w 0x22c25a1c43313fe 0x22c6281850d069e 0x2cfe3de8b43167d 0x73a5a7c5750b55) (w 0x7640e7c6130c42 0xad402281ad04c6 0x233c327827f0502 0x1ec411a8a3d0ba2))) (q (q (w 0x1df43df8a4d0f66 0x18863e584ef0f8e 0x18840ac83f90e79 0x2264245462194b6) (w 0x2cfc31087b896a3 0x148431c46218f7a 0x154c10582b4967f 0x28e429085c9050e)) (q (w 0x22b42e888c50c9e 0x296c59f8b4a9473 0x1f141bd8afe9697 0x128452886751616) (w 0x28e63dd8a391696 0xdec3e284e31179 0x2bfc0aa848a95ff 0x116c3af88ad118a)))) (q (q (q (w 0x188451c843311fe 0x18863dd87bd14b6 0x12f451cc02f1655 0x135257fc4d90976) (w 0x2bfc5a44a999532 0x2a0c2b44b0b94b6 0x1ecc3d882350502 0x16bc27a4a83949a)) (q (w 0xe2418685631657 0x1d7c08b842d085e 0x233c5414b49888e 0x125446e8a3d128e) (w 0x1eec5858a838f82 0x1ef43e387cb0f86 0x2a0a585c6210946 0x296c1bd87c515fe))) (q (q (w 0x2c025a5c7cb0f86 0x1f142888a511276 0x296c57f87c31603 0x1f0c5418b4b0f96) (w 0x1eec3e38b0b0f96 0x2a0e31084a30f7a 0x12ea017c02f0345 0x14b42e14a399472)) (q (w 0xe242ba8a0b1617 0x25da5a5c5690aca 0x10b42178389061a 0x251c5468b4a92ef) (w 0x2bfc3e0849511ba 0x1f0c1ab837b0f8a 0xbc25d4b4b94b6 0x2d2c44d402f897a))))))))) (q (q (q (q (q (q (q (q (w 0x2d2e3dd84a30f8e 0x299429a84e50b55 0x170c15281f70696 0xe242b385750b8e) (w 0x554216842f0ebe 0x251c58d8a8d14be 0x2d2c3e38a5b11ba 0x18843dd87bd1506)) (q (w 0x18863dd87bd1686 0x140a541c5230a9d 0x138c1644b438a46 0xfd41f582c89697) (w 0x2d5602981d296a7 0x14ae281850d0a56 0x2b525abc4df0975 0x10fc2434ad589be))) (q (q (w 0x12ec180890c96b3 0x2d062038b40921b 0x2c9c2144b5b8e7a 0x14a449f85c8964f) (w 0x2d745aa850c96bb 0x2d7e0d78a9896ab 0xad25b0c1190859 0x2cac1cd4b63851e)) (q (w 0x2cae0d582d306b2 0x2a5e26285a9152d 0x10ba514c3231451 0x251c2b14b5596aa) (w 0x12542294b6591ba 0x82c3e0855705a6 0x1d7c497892915fe 0x1f0c46e89b702c2)))) (q (q (q (w 0x296c248814d0f96 0x24be1c489c488a7 0xfec593834b08a5 0x274c59484a3089a) (w 0x296c1f887b90f76 0xad2229c7c70c42 0x5340b38a7913c2 0x170c2e485a9050e)) (q (w 0x114c593834b0922 0xfc422688950c8e 0x1eec31089d307f6 0x131425a445394b6) (w 0x278615385c88c43 0x131445e4a798a52 0x2da60f3822496cf 0x1f12285c30d0a15))) (q (q (w 0xa9c5324b6b8a9e 0xe642f84b6d854a 0x19743d9827d039a 0x1ed43df8437086a) (w 0x2a125b7c4fb0efa 0x56424d4a85871e 0x1ee45b8c3f90e7a 0x1f1c52d8b739582)) (q (w 0x231a5bac4530872 0x29e43af4b77851e 0x17325bcc4330876 0x10ec287875f16da) (w 0xdec38185450866 0x138444a87c50da6 0x114c26285a909b2 0x2dee52d8b750f96))))) (q (q (q (q (w 0x2df61bd88bd0f89 0xfe439e81591135 0x194a5bfcb7d14b6 0x2a407082cd021a) (w 0x1a4c1ec83d70842 0x10d42b486e314b2 0xe4c5608493086e 0x1ecc5bf87b9121a)) (q (w 0x1ed43df8a8d0f62 0x1f1c22983570efa 0x2b065bd8b750f96 0x6cc44285550f89) (w 0x12ec25e802f0596 0x2b0425188ad0cee 0x1b7451e4ac196f6 0x24341c984930ad2))) (q (q (w 0x1f0c5468b7f0f72 0x114c1ab8ac10622 0x2dec5ba87cb0f8e 0x10e45b94ac18f7a) (w 0x1f1c22987bd14b6 0x2dd60ac848896e7 0xfe4293873d112e 0x225434c87bd16a6)) (q (w 0x2dcc3e585a908a6 0xe4c59a489794b6 0xb3c5b78b74966b 0xc4424a84b105ae) (w 0x1ef426288970f86 0x26dc34988950d32 0x28f44c788dd128e 0x2cd43dc83f90e7a)))) (q (q (q (w 0x2b043e088ad14b2 0x225e52d87c708a6 0x1f2c5be81590919 0x225434c87bd16e6) (w 0x2cd43dc83f90e7a 0x2b043e088ad14b2 0x225c52d87c708a6 0x1a645ba87bc912f)) (q (w 0x2dce1fc873d112a 0x22b452c8b350f72 0x1f1c2298ac10f82 0xb3c5b74b7b94b6) (w 0x2df624a831105ae 0x12dc1bb801716dd 0x2dec5be835f06ca 0x225c3e18311092a))) (q (q (w 0x1a4c4db8947131e 0x22b446e8a3d0cee 0x114c3de8ac10f82 0x10144f548978f8e) (w 0x225c1f887b90726 0x114e22987c714b6 0x12a44bc9371669 0x1274180890d07be)) (q (w 0x2c8c2c949eb911a 0x164a560c4df011e 0x2df60478b7b91fe 0x18d22abc2210aad) (w 0x2db43af4635851e 0x2dfe219843b0b8e 0x2e061a7834b0851 0x2d4a5c1c4570b25)))))) (q (q (q (q (q (w 0x2d125c2c3ab1702 0x2a5c3af86d902aa 0x13843e28b6d06f6 0x2dc452d46d989b2) (w 0xdcc5184a978f7a 0x2b844d3836506ee 0x1a4c1698311090e 0x1f0c34c867714b2)) (q (w 0x12c44a88ad0f82 0x1df43df830709b2 0x1c0c3e2845314b6 0x2a5c3dc8abb0712) (w 0x26c2518c7bd0872 0x13bc02589eb05ee 0xd5c3be87b50f7e 0x2aec1c484530ab2))) (q (q (w 0x1a9c57149b18f7a 0x27f432c8045007e 0x2b844d3837706e6 0x2964349898f090e) (w 0x22b451e86990cee 0x26c43e18311112a 0x1ee455d838b1462 0x1ed43df8439152e)) (q (w 0x1ef422985590efa 0x1cf45848a6c9463 0x1eec3de8a5b07f2 0x12c254bc4531462) (w 0xf5c342889f12e2 0xc8c57287c105a6 0x12c0478af70712 0xdec55349718f76)))) (q (q (q (w 0xb4c59b856c954f 0x136455dc7c1093e 0x1b4c52c8aa70f8a 0x25c43e18895115a) (w 0x296c26283070b52 0x1ee42298a310f7a 0x10fc1ce4971952e 0x22b4381867714b2)) (q (w 0x2792571c37b05a6 0xf6c1c4804b080e 0x1f04169893707ae 0x114c52d835713d6) (w 0x27964b88a970f72 0x15242218aed16bd 0x2a9c571870316b2 0x1b4c34c837b0a22))) (q (q (w 0x22b452c8677112a 0x282c5c0854e954f 0x2b8c2b585aa95c7 0x1eec1ab84870866) (w 0xd6456d83d695c7 0x143c33e84f5087e 0x124c57183730a9e 0xd5c3e08b39121a)) (q (w 0x1f0c3e587b90ab2 0xe765ac839c8cfb 0x225437f899d0b65 0x267421f86b0933b) (w 0x15d41ce837706e6 0x127c1eb83890ada 0x1f1433e84ad05a6 0x19dc52c898f154e))))) (q (q (q (q (w 0x22b451e86990dfe 0x25c44f287c3112a 0x1f2c5188a970f72 0x168c3be87b50f7e) (w 0x1ef452d84530ab2 0x149c0a8873c873b 0x296c3de8b5307f2 0x12c20a8c453073a)) (q (w 0x15bc3428493113e 0xed416980c307ae 0x12c3e083890786 0xd5c26283071582) (w 0x2ba233ec7b90b12 0x22b44d8867714b2 0x27ac3e082d30f7a 0x296c1ce84110cfa))) (q (q (w 0x5443dc835708a6 0x10cc4c087c48d63 0x162433e89b10d62 0x1ee4229839d14b6) (w 0x16aa0a8c41102a2 0x1eec5be867d860e 0xe7452d858902a2 0x2dfc381415188a6)) (q (w 0x1ef426c84e10f8a 0x114c1ce8a5b0b12 0x1c0c55c87c48d63 0xe7452d85890f7a) (w 0x1ac42d5497188a6 0x114c1ce8a5b0b12 0x2dfc0c582408d63 0x15bc1c483af1406)))) (q (q (q (w 0x1ef4358849f0ada 0x114c1ce8a5b0b12 0x2aea4cec1510f86 0x29644ce87b90d62) (w 0xe7452d8589115a 0x2e0a358c15108a6 0x2d6a4cecb53170a 0x1ef44b889ff02b2)) (q (w 0x1b642d5497194b6 0x1ef44b884330b8e 0x296c229839d0b12 0xb4c368856c8db3) (w 0x1ee436c87c1093e 0x54435887bb133a 0x296c229839d0b12 0xe76034809c82a3))) (q (q (w 0x164a229c52f0b89 0x23fc358c2c90a5a 0x1e7c2b646d1874a 0x1e7e24e8ad48db3) (w 0x29aa0a8ca2702a1 0x28141eb8971861a 0xa642af49b18726 0xf5c4b8841a8abf)) (q (w 0x279647b864912e3 0xb244f5c31f0e19 0x29644d84a3187fe 0x28c24d8c7b9115a) (w 0x51c2184a31880e 0x1a6447b83d70712 0xdb416586630912 0x1ee40a887b706d2))))))) (q (q (q (q (q (q (w 0x2a5e17484ba94d7 0x5443db8b711361 0x1cf418e8b409363 0x5443db815914d6) (w 0x26c43dd86f913fe 0x26c63de87c70f96 0x2a9e1b4830114f9 0x25c255dc3c31145)) (q (w 0x1edc4568a590d26 0x2b061c9897182a2 0x2b563e38b730f72 0xc7421483ad1245) (w 0x5443db8b5308ae 0x2b6e18e8b269247 0x101c1ff88ff0592 0x2b543dd89230d0e))) (q (q (w 0x26c43de81510f6e 0x26c618f82c89247 0xb7256ac40707fe 0x17c418c8665057e) (w 0x107400e80470152 0xc661ec83d70836 0x24c2332c1ed03a5 0x161a571c0850102)) (q (w 0x2ba62b185690492 0x1c32576c5950591 0x198c1b74b37861a 0x2d6e1108552968b) (w 0x17ca5afc32d03a5 0xe9c571421d843a 0x2dc61b68b270852 0x2b6a554caa90591)))) (q (q (q (w 0x25ac1b64adb858e 0x140c28681ed12d7 0x2aac1644b738652 0x11542174aab91fe) (w 0xf5c00e82dc96fb 0x149c5574b8387b2 0xe4c18c4b858592 0x1cf44f5888e8633)) (q (w 0x2b044ff87b902b2 0x1ef43e381510f6e 0x1aac28649eb8f76 0x278c2044ac1865a) (w 0x1a7a5c3c521164a 0x15dc0a887b711b6 0x1edc19487c90f8e 0x23fc5aa4b8982a2))) (q (q (w 0x236c1b484a105be 0x1edc5c487cb0652 0xf2c55d4b8982a2 0x2e2e17083689577) (w 0x5443db832914d5 0x248c5c487bd171b 0xca446d4b8993d6 0x2e460a887b7171f)) (q (w 0x1434292832912d5 0xca45c884a10a06 0x2e240a887b713d6 0x25ae3de89eb171a) (w 0x18c24f5c31f1685 0x2a925a1c8a3075a 0x228c2178aa58182 0x9c0d14b898652))))) (q (q (q (q (w 0x6dc5c8c36f171b 0x2a5c17484c31727 0x1edc4b584a3172b 0xba45c84b9782a2) (w 0xcec30b4b91836e 0x19842d383370af2 0xdbc16e84c500a2 0xb2c17c801d0976)) (q (w 0x1a3c47a83d707b2 0x1bc4256830d0836 0x121c386839313ca 0x1efc4f286990912) (w 0xe4c0a887b70f6a 0x6dc5c642dd8f76 0x1ee453582dc93cb 0x12ea535c7c70946))) (q (q (w 0x2c325c6c4c31726 0x23fc1c4842d0232 0xbb417083d71262 0x2b3c3e58b8d0596) (w 0x225445686ff14b2 0x1edc3e187c513fe 0x1eda08cc2dd02a2 0x169a567c151171a)) (q (w 0x14dc2bb84c50d42 0x47421646a18f96 0xe9c35088ff161b 0xbb417089310592) (w 0xc741958119159e 0xb740a887b714d6 0x4663e384a30f72 0x46216ec5770b6d)))) (q (q (q (w 0x248c3e487bd172e 0x198416d411992d6 0x15e42598617003e 0x1a7c26383830702) (w 0x1ed43df87c50c82 0x23744db87c102a2 0x220c1c483e685b7 0xdbc18680510836)) (q (w 0x2cdc27a461786d2 0x1a8616f84eb0a1e 0x27fc24382db0c2e 0x1a6424a81510f6e) (w 0x263c4568693112a 0xf4c3e487c1147a 0x223a441c7c70f76 0x1cf41b48a6b863a))) (q (q (w 0xb6c3508acf82b2 0x5443db89ff090e 0x263c44a8699092a 0xf4c3e487c1147a) (w 0x13da16dc7c71106 0x604289854703b2 0x15ec25986590352 0x131c1c183810af2)) (q (w 0x1ed43df87c50d3e 0x225436984950efa 0x28f44c788dd136e 0x12432945798f82) (w 0x143c27a84f7067a 0x6c26284cd0a9e 0xf6c258838d072e 0x2d1416584b707ae)))))) (q (q (q (q (q (w 0x1ee44ff84870af2 0x1df43da87bf05b6 0x1a6424a81510f6e 0x26dc4568a59112a) (w 0x1f0451e898f11ba 0x4643e387c30f92 0x6e49187bd12d6 0x87208cc2c508d9)) (q (w 0x91c11e42198432 0x2b8c186836c843b 0x12c1c483af140a 0x12a16dc61705be) (w 0x1eec56783ab05be 0x6c456869305b6 0x12240a887b70f96 0x226424383870e36))) (q (q (w 0x12a16dc7c50f7a 0xea416444cd85c2 0xb8449886a18096 0x1a84571488385da) (w 0x220c446836f09be 0x127458b8ac1063e 0x14f416584b08d43 0x126433185fd06de)) (q (w 0x25c41c586590d4e 0x13bc2ac87b50f7e 0xe0424481510f6e 0x23744db84870706) (w 0x1eec194870c8bfb 0x1f2c16d87b90bfa 0x1c6c35087c10912 0x226424387c5070e)))) (q (q (q (w 0x5443db801b0f7a 0x1964375858285b7 0x1a86526870a8bfb 0x1a82385c2cb1459) (w 0xb6e3e487cb05b6 0x23c164831f15c9 0x23e24e879f15ce 0x12240ac8a310e79)) (q (w 0x1a860a887b71132 0x1e7e3de86f90f91 0x27e4491c3491381 0x21c1b7836d05c2) (w 0x1c6c2c489710712 0x1edc3e28487070e 0x2aa24b5c89902a2 0xdbc47182e111fe))) (q (q (w 0x1eec58d808714be 0x1a840a887b712d6 0x121c1c3871b0912 0x19ca4b5c7c51132) (w 0x1edc1b786738596 0xe240618ae302a2 0x25ac24f856d0ade 0x226424383870e36)) (q (w 0x1624350879f0f72 0x5443db87c905b6 0xb6e3e2801b0f7a 0x1a862d985750db1) (w 0x22343cfc3070e01 0x2bda4b5c2e9093a 0x12741948a291716 0x28c605f842c92e3))))) (q (q (q (q (w 0x29364568693083d 0x190634f88ef0c81 0xdb216dc96505b5 0x2cf42c148ef80e2) (w 0x2bde196836c92cb 0x15b258bcae31262 0xc7c1b64b378b16 0x2e2e1a5854e967b)) (q (w 0x12a5c9c4d911b6 0x14da33fc31f0cfe 0x12a5cbc40b058e 0xb840524b998786) (w 0x29624e888d13d6 0x1a6c4818a4f0a9d 0xb6c26c87bd0912 0x153c1a5870c949f))) (q (q (w 0x293c5cb83ff0592 0x5443db80a51672 0x1ef400d87cb0df2 0x1a82386c2db09b2) (w 0x153c19484fd0a1e 0x1a8616284e3154e 0xb24165831f06d1 0x12c1c483c307ae)) (q (w 0x1a6c47b89030d42 0x2a9a350c7b90d32 0x1a845ba873d15aa 0x153c2d486d88d43) (w 0xb24553834b144a 0x56439e83ff080e 0x1edc350849f13fe 0x1ef438686f902a2)))) (q (q (q (w 0x1a863e582db0036 0x1be616484e30a6d 0x1f22386c2c31299 0x278c16446a18d42) (w 0x293e2908b25129b 0x16aa5bac4e30b55 0x2e6e24f8b9789b2 0x293c16483c30ada)) (q (w 0x16245ba85891572 0x154c0f785c496eb 0x2dd43504b9d8a5e 0xb6c00d87bd0f92) (w 0x24c401384c28d43 0xba455088da96eb 0x288c1d786309543 0x236c1b7832101da))) (q (q (w 0x185c3dd40ed85d2 0x28f41ef83ab1226 0x103c076849f1202 0x6c16182c70cfe) (w 0x1a842d181510f6e 0x3b4447868681db 0xb1c20440ed8f7a 0x27fc3de46178586)) (q (w 0x1a1e18384088cff 0x29658980a50786 0xdbc5248a3115c5 0xf0c2b8856d0972) (w 0x1022518c3cd0796 0x56c38d8a311672 0x185c3de80a50a6e 0x28c65cc8408814b)))))))) (q (q (q (q (q (q (q (w 0x1c4a589c3011689 0x102451883cd0786 0x1edc33f80a51626 0xb6c00d87bd02a2) (w 0x29607686a10b46 0x3b616182df1491 0x220c1d48b7506dd 0x12744f58ac10592)) (q (w 0x14da204c4eb0096 0x2b9c164467f9716 0x1022389c52d093e 0x119c2e344098a42) (w 0xebc07383e69107 0x13aa518c36f15c6 0x102451882e90e26 0x13ac2c88aca8e27))) (q (q (w 0x14b455c854f0aa6 0x1d7c12888829573 0x14bc111815514ca 0x15b425c854f0aaa) (w 0x2b1a441c58f0ae2 0x1eec340836d1226 0xea41d283d715c6 0x220c24f4ac78712)) (q (w 0xb242c78ac70ada 0x1ee451682cb1572 0x1cf438d84090e26 0x168c4ff815902b6) (w 0x15c2204c1510f6e 0x29944988591047e 0x13042978935004e 0x27fa389c4db0a9e)))) (q (q (q (w 0x1a8405284091626 0x1ef40a887b705b6 0x192418c401b8036 0x296244869911ee) (w 0x15ba16dc6590dd5 0x27bc24643198452 0x2a5c5c884c28813 0x220e5a183708d43)) (q (w 0x1edc00d84331711 0xbf457e4ab982a2 0x1a64378848d0b4e 0x2b2e1d3842c958f) (w 0x11c257ec4d9005d 0x2c4e3e288950d32 0xeb416486311235 0x10bc18e842d073e))) (q (q (w 0x10cc223875f022e 0x10e43dd81510f6e 0x246e3de801b0f96 0x21c0af8a7107b1) (w 0x2c4c456871b14b2 0x1eec08b81510f6e 0x1b6c546856694e3 0x2bfc3e48577158e)) (q (w 0x128c3da87bf095a 0x246c3dc8a710a76 0x10bc194842d0712 0x1edc3dd8433022e) (w 0x111c3af87c702a2 0x6c21c843f0886 0x2d2248dc7bd0f96 0x125451e898f0dba))))) (q (q (q (q (w 0x45c21783290f86 0x1eec21984470ebe 0x1edc3de801b0872 0x246c3e04a7182a2) (w 0x246e3e587c714e2 0x1f2c21c87bb1612 0x2d82546c7bd0036 0x1b542604b098762)) (q (w 0x24c416482ed09b6 0x10b4195831d074a 0xb2c3cd46d5885e 0x22b452c8afb07ae) (w 0x246c5848a8d0f72 0x111c3af81510f6e 0x1ef43e584390f76 0xee23cdc01b0866))) (q (q (w 0x94511891b8786 0x236c1b780511262 0x2a360a887b705d2 0xc1c54b84fd155d) (w 0x3bc51183c30592 0x10cc46d831f16a6 0x5443db879b0036 0x1722546c7b9151a)) (q (w 0x2db446d8aa10696 0x128c26184bb036e 0x1eec21d875f151a 0x6c219879b0f7a) (w 0x1ee40a887b705d2 0x2a5e0d984c0951b 0x2c4e58b8ae31291 0xb241f588a70f91)))) (q (q (q (w 0xdb41b7831f05be 0x1c6c0a887b7010e 0x1f1444a869908e2 0x7c25848a78f7a) (w 0x13d45b7853d0966 0x12542bc8ae90826 0x22b434987c10b5a 0x26dc51e86dd131e)) (q (w 0xe0c32c86eb11ba 0x10d43da87bf0f8a 0x15e600d87bd086e 0x12342bc88a70f85) (w 0x1ef43cd88950d32 0x2d7c28245798f72 0x229e2908b790a06 0x1b3c1cc801f0be1))) (q (q (w 0x9f40e684b30962 0x7743d984c50a3e 0x14b427a84fb0a9e 0x1ed41b48a49061a) (w 0x1eec21b85ad0efa 0x9f63e184950a76 0x8a41f181130189 0x18c42b483a3019e)) (q (w 0xb24186841306da 0x153c287852d09ea 0xb2c16f84b1098a 0x263c36e89b704fa) (w 0x22b451e88dd0d26 0x15e445387c3092a 0x1f1c54687c10942 0x1eec21d875f0f72)))))) (q (q (q (q (q (w 0x1edc00d879b0f7a 0x2d044f4427d82a2 0x15e63cf84ba87c7 0x23dc2ba86f10b4d) (w 0x13140db8b8316fe 0x241c26184bb0c46 0x2e1455782f709fa 0x10dc21987b50f7e)) (q (w 0x12b43e38393086a 0x224c37e479f8f92 0x1e7c162870109fa 0xe4c3de801b0866) (w 0x5443dd87c704fa 0xc7c1f187c90f36 0xf8e0a887b706d2 0x1bf648386231705))) (q (q (w 0xf8a3cfc2870569 0x1f1c13e83930ce6 0x15d42b343e38f76 0x193c105879e9127) (w 0x158c26e86e50aa2 0x124c2e4857516da 0xf8c45385211302 0x6c21d875f0866)) (q (w 0x1f1c13e83930f7a 0x1e6c0a887b70f76 0xf5c385871a87c7 0x22b434c8a5908e2) (w 0x128445387c5112a 0x1e6c0a887b707c6 0x9f41c987bd0036 0x1bf21f1c7bb0f8e)))) (q (q (q (w 0x1a6452c848d0706 0x1efc3e28895115a 0x15524f4c1510f6a 0x12ec25e82ed162a) (w 0xb1c59d4a8d89b2 0x1e7c26e899e955f 0x2b1c2ba85c716fe 0xf5c34488f70c9e)) (q (w 0x1efc5578a490596 0x1f2429d84330f6a 0x10d425689e9151a 0xf8c251801b086e) (w 0x9f43e387bb0726 0x5443db87bd0f36 0x16642978a648d13 0x2db45bf82c90b92))) (q (q (w 0x1d7c21984dd09b6 0xc542f8499f8876 0xb44055865d16de 0xf641eb8569003a) (w 0x2964349898f0dba 0x1f0424a88ad147a 0x1efc1f187c30d12 0x10d421b877d0f6a)) (q (w 0x9f41c987bd0036 0x220a13ec7bb0f8e 0xba400d84330652 0x68a1f1c1510f6e) (w 0x128c3504689937e 0x1edc13e82e907c6 0x2ae413e43e382a2 0x220e1708b568d43))))) (q (q (q (q (w 0x10cc1c481470859 0x1edc1b7827d0036 0xbb452f49bf82a2 0x10cc1c4842d137e) (w 0x5443db827d0036 0x27a608e8630937f 0x128c26189e50975 0x5443db836f0d42)) (q (w 0x26fc1f187b90ce6 0x131429e8b6a87c7 0xdbc28782cb0962 0x26dc24689e909ea) (w 0x28f446e8699131e 0xc343e18495112a 0x1ef4214842d1146 0x5443db801b0866))) (q (q (w 0x1f1c1f187c104fa 0x19ce1948b548a7b 0x263c36e8aa512ed 0x19cc3e18495147a) (w 0x9f43cd801b0866 0x1f0425081510f6e 0x9f629e87c707c6 0x25aa1f1c2db15d1)) (q (w 0x13341b7408f811e 0x1c6c37e80870712 0x296424684710706 0x1efc44a88ad0d32) (w 0x12b421a84370f6a 0x9f424e88a70f8a 0x1edc3de801b0f36 0x229c04787b902a2)))) (q (q (q (w 0x6c0a887b7093a 0x1e6c13e87bd0f76 0xb7c4ee89f6811f 0x15ac4c044cd8096) (w 0x1c6c1c387c5114e 0x10cc26683af1626 0x162432087c8899b 0xdb41b789f90596)) (q (w 0x1f14238871b010e 0x9f421981510f6e 0x14f63de801b0f36 0x17242a784e716d9) (w 0x10cc025853d0a42 0x10ec3af879b04fa 0x4d2320c7bd0036 0x51c0a186310172))) (q (q (w 0xda4043832d00de 0xe241eb82cb06de 0x13343dc870d0c82 0x22b434c8a59091a) (w 0x10cc0a887b7112a 0x6c5bc843b0ebe 0x13363cd827d0f7a 0x2db402584e71179)) (q (w 0x14844c085c90ad6 0x10ec3af8433114e 0x1eec04784cc8097 0x15043cf85c8811f) (w 0x63c18684f50a1e 0x241c043861906da 0x123423883830e36 0x28f44628647131e))))))) (q (q (q (q (q (w 0x1efc3e288ad112a 0x10cc0a887b70f6a 0x10dc3cd827d0ab2 0x1f0c3de801b086a) (w 0x54455087b6899b 0x23c25684cd156a 0x1eec3cd827d0036 0x23c42b844e78f7a)) (q (w 0x23dc1eb8389082a 0x1e7c3d98647113a 0xb242c785c7050e 0x155416582e10416) (w 0x10cc0a887b71492 0x12b42668ab5133e 0x1e6c3dd827d011e 0x139c3dc87bd0036))) (q (q (w 0xbac50382c8899b 0x1ee457383af05be 0xdbc1b682cb07ae 0x11c41c4871b010e) (w 0x1e6c13e87c50a7a 0x139e3de81510f6e 0xb24296859309d5 0x127c57380ed0a7b)) (q (w 0x2a3c163833681db 0x14f60768a7d0a7a 0xad412581db0be5 0x104c27c820b034e) (w 0x143c297855514ca 0x2b5c181859107ae 0x292436c865d0596 0x14f416182c505ee)))) (q (q (q (w 0x263c27380ed0f72 0x28f452c88c50c8e 0x133424f88ad112a 0x1edc3be87b50f7e) (w 0x1e6c13e843302a2 0x1ef400d8435086e 0x23e3dd808f0f86 0x15d42c4869f0f91)) (q (w 0x238c5528b8081db 0x170c2e381f70a6a 0x2a9421444cd92e2 0x10b2273c31d11c6) (w 0x1c6c57183b113d2 0xb841b7889908e2 0x10cc3de84e70592 0x23c13e879b0036))) (q (q (w 0x13342c781510f6e 0x1e6c00d84330f8a 0x5443db808f04fa 0x15c405f8a4a899b) (w 0x2a9436a4641885a 0x19062e386410762 0x12ec195856b0e25 0xb8426d836906de)) (q (w 0x19042c784e70592 0x1e6c00d8433099a 0x9f40a887b7011e 0x15bc1d88a4a899b) (w 0x6c21985c70ada 0x1e6c13e8ab9093e 0x296a047c4cd011e 0x1e6c13e808f0b12))))) (q (q (q (w 0x9f6171836e811f 0x2c02266c2e9159d 0x10cc5c487c3090a 0x23c00d84390f76) (w 0x139e0a887b70f7a 0x24c416483a716c1 0x1c6c5b8832b063a 0x13345c6815b05da)) (q (w 0x139c59c8b890946 0x111c3af84331712 0x1f2c21c87bb011e 0x5443db87bd0036) (w 0x133453887c0899b 0x2be2266c7cb0f8e 0x24c417182c9074a 0xdb41b7832b063a))) (w 0x10cc2668b090c62 0x111c3af81510f6e 0x6c3e584390f76 0x4cd8f7a))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,657604719695413264),(13,1008876691584155694),(23,127558852821160),(37,5132051341429416845866762236551214),(38,13892804747),(71,1008876691583778848),(82,11693295535792812055510775241630531557625881182240),(90,544757697290793403921059741836),(118,626471715551052425321746513966),(140,8265136760399987286172),(158,968389378673074311),(168,70375053058094),(182,123708816728209),(188,91819019944070),(189,94018043199622),(190,98416089710726),(191,124804368777350),(192,14905419600110310195234),(193,92918531571846),(194,95117554827398),(195,99515601338502),(199,194621209362531),(206,10846928735012546469894),(207,10847144912192706764806),(209,11275657350),(210,15436415143),(213,7302553858654636807934968194465862),(218,109962371203209),(231,2150183021712667094620374800023562),(232,10994736881380184383498),(233,11544125578),(234,15704883371),(242,128452353101016640017219596),(268,15089945614031377539106),(270,34458075451054093767082002),(285,11289668611578937106450),(286,282280554095039643588122443794),(288,12081062034),(289,16241819827),(290,16241811602),(318,113812943519879),(352,14794739153262386675778),(365,13761721485134651785282),(366,114852675792889122835365948),(383,15200585535083281694728),(386,109412682498185),(395,12175256455500821782538),(396,134156727894067),(397,6775141880085588885621298107613254),(410,599233709292125307270466224332),(415,12322848430735546228806),(425,14647165200672710262850),(461,916177787583101432530488442964),(462,53199119357155448965939336),(487,133605831188693),(497,503638508511097500995821946896978467684418),(516,13614273640482575351840),(548,2515266406971510306941989988876316),(553,1139544862318100653),(554,121510733349021),(567,1135030266232520860),(568,12987016787982039646225),(587,194620672491619),(588,194621209395299),(589,68725987041312),(591,15705358563),(592,16242229475),(593,16242262243),(614,1135030259990380590),(615,20106703344301110340738612848971055138),(616,13577380165530571079721),(617,13282160193960348811304),(618,13282196222757367775272),(619,13282196226605859799080),(629,1117025214578606280),(645,1062978719843696715),(653,14610325769466728251436),(654,2515288693821595256373964144181282),(655,13429788193594314162220),(661,1058470171004977307),(667,1135039612953886924),(670,5132051341429380056029034601636040),(683,1085497268139040913),(687,63145348290971402350547985950191345693),(700,1117024664487215302),(705,13724918087124272185396),(706,931043344366755122988932989012),(707,13724936103172250435636),(713,1139547611231781084),(744,28992077918),(755,14351864145614343323654),(756,113809588076679),(757,14499438098204019736582),(758,14315123789751604543522),(759,14942159955973048975366),(760,15089733908562725388294),(761,15089887040847405711394),(762,3449143),(763,3023169),(764,2842939),(765,3547451),(766,2434178864865468816033824912195636),(767,3186959),(769,3318031),(770,3514641),(771,3186967),(772,3186971),(774,3318043),(776,14499591230488700059682),(777,14647165183078376472610),(778,14794739135668052885538),(779,136354475983053),(780,3187043),(781,990912328437547147),(782,3186983),(783,3186987),(784,1612416766616059942),(785,3187015),(786,38687840053155602192662542),(789,20335034462),(791,3547439),(794,616566985867723449839307415584),(795,3547447),(796,136905372827879),(797,2580783),(802,1035908187906162790),(804,3383643),(807,3547457),(808,4722789854223926706202),(809,2028448957264014187361744988487686),(810,3318091),(811,13893189777),(812,14942313105852063088706),(813,4462635249165255837419295248351370),(814,15052993570294320398402),(815,1089951383434608754),(817,932323744457015329),(818,15906201738),(819,1080944184179867760),(820,3187019),(822,702641815480746012),(824,3383631),(826,3481935),(827,3514703),(828,3187027),(830,16712106185),(831,1135039612953886923),(833,13208954254035520340038),(835,1117020815726657748),(836,118211594223783),(837,1116972981198831736),(838,119861130453138),(841,3514715),(842,134156727894099),(843,1053922586415644778),(850,1544791853705740358),(853,113813010866315),(855,2941263),(856,76473745663681218024734920),(862,3383659),(863,2973999),(865,264948790558054204299589271594),(872,76473745663681217957617864),(875,16912490542),(876,9003105606939157643476),(877,3383667),(878,3416435),(879,35063092006408789468790858),(887,16644055086),(889,1139545412074275037),(890,3449209),(891,120960977617057),(892,9298280541963685626060),(893,826976288808761382545797021775),(896,9150666051479267770566),(897,4722875442960161013839),(899,8707921672962785788108),(900,16107888769),(901,13892722759),(902,1058472370632253645),(903,1139544312227045589),(904,1062978718568890507),(908,810746350761476242),(925,684627416971264024),(942,123708816752797),(959,103915862712458),(961,80273610948662),(963,80273610948666),(965,927821796849270862),(967,8265105195616082903135),(969,981864992377716826),(971,1008886590141939808),(977,132505983885488),(979,9335169526511208865992),(981,38690238422652149052342320),(983,1134987379708313724),(1050,136353804197974),(1088,13429788191944845393964),(1089,1121523315976560841),(1090,12322934001327489499206),(1091,196819561537603),(1092,196819561537571),(1093,576512433376854048),(1094,1094503917638443206),(1095,14430077081),(1096,3383599),(1097,1666466560019677234),(1098,27717009502),(1099,38689869442727531560755279),(1101,576514084926259232),(1102,3383611),(1103,3481959),(1104,1914086473058533414),(1106,79171347136545),(1108,11142297321521979711530),(1109,8855419025868775497821),(1110,28723642462),(1111,1080949679992578107),(1112,9298240006267967611082),(1113,123159933796447),(1114,11142315338119512449038),(1115,15200662105624205197344),(1116,139104596893867),(1117,1445688469694529562),(1118,139104396075240),(1119,1139547611231568050),(1120,14056995498251604688928),(1121,963850593868234838),(1122,3514721),(1123,3579091739246187642912),(1124,97021019827457707991498784),(1125,2744623),(1126,2892123),(1127,3416379),(1128,15033442362),(1129,138553498542176),(1130,123159933100122),(1131,86322065752122),(1132,20771479616325677961960456857401491490),(1133,127008023109834),(1134,28186771550),(1135,139103321718937),(1136,139103322218696),(1137,1139531116141191322),(1138,3481903),(1139,8264798949191549976654),(1140,70126220951341723301773511),(1141,123159665295455),(1142,123159664386094),(1143,13893189647),(1145,139103322202272),(1146,3449175),(1148,4722789871818260496410),(1149,4722789847626051534862),(1150,16644751446),(1151,139103053766856),(1152,9298276039463033012434),(1153,3416445),(1154,16644833376),(1155,14315123807345938333762),(1156,123159664386106),(1157,1139547611231699122),(1158,1044962122311319758),(1159,1094504467595583658),(1160,2892111),(1161,3416411),(1162,2842967),(1163,12654889823513367691290),(1164,9298280537558256320614),(1165,133055538421906),(1166,9187528005075795230806),(1167,139104395829424),(1168,16644833409),(1169,14832722120),(1170,15101239456),(1171,138548934582331),(1172,563001633689305117),(1173,126454307012669),(1174,133051376877629),(1175,120410281820243),(1176,80273610948654),(1177,9334975834338937225364),(1178,16174620839),(1179,23019389022),(1180,16174882992),(1181,3481969),(1182,9298167939323382202461),(1183,129206173802669),(1184,127007485706375),(1185,94905289007684416478355482),(1186,120410080493651),(1187,3449203),(1188,118211392684167),(1189,1035947767102824487),(1190,139104060276936),(1191,16616688732438838669006218255830958086),(1192,2028404384168011861222355525255174),(1193,2170465435547780508135207559380998),(1194,78620316352528),(1195,11142315338119445266446),(1196,136355146186807),(1197,309513723986488409139785637902),(1198,8265127718561686536288),(1199,1630433364417462346),(1200,16644243511),(1201,136347495784491),(1202,2434178864865468816020628893401122),(1203,123159127515190),(1204,1117015866715603039),(1206,14020592919508079575100),(1207,117657945423927),(1209,13208332681418425950255),(1210,1058466322848465038),(1212,1058469072097337439),(1213,1139543212648317098),(1214,3481963),(1215,139102985822269),(1216,1139544862318485724),(1217,13651108582383788974135),(1218,1139531116342493384),(1219,32644945066126123295129626),(1220,139104060407989),(1221,11585073225236054728730),(1222,13355929156954310008879),(1223,3416427),(1224,1103514963975757970),(1225,139102986403949),(1226,139102985756733),(1227,963858841211682832),(1228,1950091627960090666),(1229,132506990731465),(1230,1139547611231641815),(1232,1035951074228093023),(1233,1139545411738575036),(1234,1139544861982859464),(1235,12765709902292852490266),(1236,16107307057),(1237,131951059410991),(1238,114852675792884724251983932),(1239,127007486189710),(1240,1058462474557808840),(1241,8966104026352293486731),(1242,111225898334040836727767088),(1243,3449191),(1244,1013430326440575130),(1245,968390482010407111),(1246,123709890977992),(1248,14832730312),(1249,1950088878576943126),(1250,120410617782426),(1251,15101296795),(1252,15101255884),(1253,968389382498336903),(1254,15101296797),(1255,120410819149978),(1256,986403780806901914),(1257,16711950540),(1258,14228750535),(1259,13893189793),(1260,123709823770826),(1261,1914089222441615402),(1263,16712106089),(1264,1139540462862180509),(1265,16980476117),(1267,100949475365906288218857546),(1269,1085496717980852429),(1270,117661570228358),(1271,3023201),(1272,1139539913039519898),(1273,1094498968963555482),(1274,129207314800838),(1275,118211594494102),(1277,8671005660219757420744),(1278,2028466291749516060052333485178886),(1279,576514084926357536),(1280,38689205310399632243949594),(1281,38689574254288856049926223),(1282,563003285842837578),(1284,1139544860908822701),(1285,8634067138824709456076),(1286,1135037413930541228),(1287,1058469622188753101),(1288,21270183513565901537836806884918157372),(1289,13356005721448725102666),(1290,136905372786864),(1291,990912328303329419),(1292,15101165721),(1293,16174678121),(1294,1135039612953886941),(1295,23287824478),(1296,264948790558054204299589312554),(1297,1040449725517127830),(1298,8486488679886425268424),(1299,1843246),(1300,1139539913509396685),(1301,1139539913509298381),(1302,13893157009),(1303,133604756594739),(1304,73450176573894402256281646),(1305,4722911482203815600222),(1306,111225898279994892219064399),(1307,106390194929471083222999072),(1308,1085495069049110695),(1309,133605831123122),(1310,27918336094),(1311,4722929486155688968221),(1312,12654889822963007832090),(1313,25569525854),(1314,15200693646216236204092),(1315,129206173646947),(1316,1053962173465329862),(1317,12685041810),(1318,4722789871818260430874),(1319,139104396075212),(1320,28455207006),(1321,24764219486),(1322,9335151511563212128460),(1323,123617277192007761833295906),(1324,3514711),(1326,4722789853673566847002),(1328,981902380739747991),(1329,133597307232307),(1331,134156727500883),(1332,134156726722611),(1333,986406529787322521),(1334,576514084926357529),(1335,13893189767),(1337,15101296793),(1338,145657470096019569166547312004427082432546),(1339,9298280541963685781725),(1340,1139539913106366621),(1341,9335137995815588044944),(1342,1035945575932575944),(1343,111225898279994891749154864),(1344,12175256455500821782571),(1345,132506923630797),(1346,2332724719933924086383570313297926),(1347,4722929496601049923644),(1348,16174678125),(1349,114856844986737211151712316),(1351,8486466158039729242251),(1352,579425459663930110101102878920),(1353,70730646931632093518201032),(1354,76171182140359338062610634),(1355,1044962120431968425),(1356,2434149150677748508063339809095720),(1357,76473450479738995181469900),(1358,2271899778577775247328590166507564),(1359,284758853980834212433132970063),(1360,8634116677871190270156),(1361,113813011087375),(1363,126458200187082),(1364,76473745650166570851860680),(1365,9335174027361318961352),(1366,1139545411738632373),(1367,9335169527061703000269),(1368,3039579),(1369,1062978719844114637),(1370,5132051341429269262906973305397294),(1371,3579091739246120534045),(1373,129207314849999),(1374,15827882929327721644112),(1375,931039717589282765553613455432),(1376,129207784562827),(1377,139103053611165),(1378,1139540461520126109),(1380,13466573562360965169186),(1381,990912328840200339),(1382,1139547061408858332),(1384,1085494518957547718),(1385,1085494518957662409),(1386,1121525513724715161),(1387,132506990485703),(1388,11879669898),(1389,8929215044004330725581),(1390,16175169737),(1391,76171477315286115515269330),(1392,103375480425478231448698887),(1394,1094504467595583690),(1395,1139544311555875029),(1396,921139219441970303187357958226),(1397,1044962121573015718),(1398,1139547611365736648),(1399,846853145309238580850876645446),(1400,120960977551517),(1401,1058466873409224843),(1402,1058466873409249419),(1403,129206508961931),(1404,120960977617053),(1405,120960977182803),(1406,1121528813870399656),(1407,136905372786914),(1409,222108463186019),(1410,1085496717980950733),(1411,7564079388915934544008),(1412,1094495670428213395),(1413,1139544862318362829),(1414,120960977617043),(1415,13318999609771288756258),(1416,316950433269001833483577294880),(1418,11879637126),(1420,16443138194),(1421,986362541938950177),(1422,127008761258150),(1423,986392234323968155),(1424,9335147006313780453586),(1425,73450951463264434129682638),(1426,139104396075209),(1427,8929215044004330766538),(1428,8929282601297611768013),(1429,10215804678950112822160356924273177021203743819307332139276236253135757384),(1430,517250467903359839220105896527952827875362),(1431,4722929484504072847392),(1432,1094503917638443209),(1433,15100805213),(1434,103367400792110192407535695),(1435,1121529913046376658),(1436,1135039612953878729),(1438,129206509478030),(1439,1139547611097555175),(1440,16711778457),(1443,4722875442960160907296),(1445,1121528814004502732),(1446,1414224295265525810),(1447,16712007797),(1448,4722803383716721328160),(1449,16711868620),(1452,106390195055573523063545936),(1453,132506990256273),(1454,1139539913106604205),(1456,990912328638898323),(1457,11806492736649853009952),(1458,4722888963654916227154),(1459,139104396075113),(1460,97318256050320),(1462,1139514620849135662),(1465,129207784661199),(1467,37782510954696407830102048),(1469,9335174031210750632136),(1470,986399382491603098),(1471,76473560858391335515414574),(1472,130306826453197),(1473,846849518089057877544720253000),(1474,76473708765686172443377864),(1475,9335169526511544565974),(1479,1058472920723677391),(1481,9187564043225576104141),(1482,127008761372879),(1483,136905574195431),(1485,1121530463808995555),(1486,139104597450925)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2398284,get4 s2398284 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2398284 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x52a273c39307b1 0x190606b86318226 0x28404f81b916d9 0x13403081390ce7) (w 0x1a861c983d68d3f 0xd2c1a686730b91 0x1ee416f83ed0592 0xdb41b782cb0d42)) (q (w 0x10cc0ac873d010e 0x6c21d875f029a 0x1edc3de808f099a 0x1f1c4568a5902a2) (w 0x23c452834d8f76 0xba451846738f7a 0x190449b83da8dab 0x1a7c16582ed1262))) (q (q (w 0x1b543dc814d06de 0x1ef404781590e7a 0x1edc00d8433099a 0x1d7c047866302a2) (w 0x1edc00d87bd0876 0x198c051464182a2 0x143c01b85490416 0x22542e18b7f0da6)) (q (w 0x19040ac873d01da 0x6c242814d0866 0x5443db87bd011e 0x19cc45284cd0f8a) (w 0x3b63de87bb011e 0x10cc1618ab50a79 0xcda29ec7bb0096 0x14f4331836d0d3e)))) (q (q (q (w 0x56c38d834d0096 0x1eec21d875f01da 0x53421981510f6e 0x13343de801b011e) (w 0x3b619589308097 0x52c58d842f01ca 0x56439e814d022e 0x10cc02581510f6e)) (q (w 0x198c3de808f0036 0x5443db87bd011e 0x1ef404781550ebe 0x12e2fc82828037) (w 0x1244180814306dd 0x6e513801a811f 0x274c1f8844d164d 0xd364708b8482a3))) (q (q (w 0xb0c1808b251491 0x14f636b801a899b 0x1244320c40111c1 0x19ce2c885c48cc7) (w 0x153a34fc5fb0505 0x6a36ac2c9069e 0x16a42e146d78bca 0x1f1437ec52d0a9e)) (q (w 0x10044e988e10bc6 0x14f436b87bd0036 0x282a00dc01b0dde 0x179a29ec2c90786) (w 0xf342cf46d78472 0x1bbe084841c8b3f 0x5e2380c49d0e01 0x74205ec02b017a))))) (q (q (q (q (w 0x2dda389c5ed0c3e 0x44c3c1471b8872 0xf9c1b384308ebf 0x9dc3f1477d875a) (w 0x10e44648b628f37 0x1ece15087e48f3f 0xdc23dbc2990b71 0x109e4e582eb084e)) (q (w 0x26d23afc1150ebd 0x9342db47bf8bee 0x83c2f647c18536 0x117c16447c3841a) (w 0xd1428f445f88c6 0x1f2621d8ab68f8b 0x1f2e106820f0301 0x2266007800d0f05))) (q (q (w 0x118c23087b30ec1 0x228e0138b148f67 0x15b244cc0091131 0x1274452c3cd0786) (w 0x232612885c6914f 0x23c63508393122d 0x23de21780c10851 0xd9248bca8313a5)) (q (w 0xf0c5304931861a 0x1224466841a926f 0xe4c5208b3492d7 0x108448a83d692e3) (w 0x14141a58332922b 0x267e488836092ef 0xc1216dc2db0b09 0x26fe04f80a10372)))) (q (q (q (w 0x272e572849d1529 0x24344eec3070591 0x154a4f2c49d114e 0x21c3e849e983de) (w 0x27e61c3837b0e3a 0x4d409b81f500dd 0x250e084894280df 0x238c503c2e10591)) (q (w 0x24141fc874a944f 0x227c3414a3184ce 0xbac042836e8d07 0x290647f842c85d7) (w 0x19aa52dc9b70965 0x22ec15a466b8c26 0x297e07887969177 0x29862b98b190ad9))) (q (q (w 0xbca532c5150b69 0x29c61f382f38602 0x15ca546c3ab0ae5 0x2a561d5856d04aa) (w 0x15ca552c1db12a1 0x2a561d58a950482 0x2d8a4e8c9c513a1 0x1e4a3dfc21f0f7e)) (q (w 0x68a55ac0f101de 0x6de25d84c3036e 0x1d2255cc2670e91 0x9a4133884507f2) (w 0xd2c1b64ac78faa 0x2112571c4eb159f 0x2b1c4594b0184d2 0x2c560ac87489627)))))) (q (q (q (q (q (w 0xa0a58bc1c90405 0x1554427463b8c76 0x54c15a4b19898a 0x28c43eb4b1b851a) (w 0x2c4c23b88b31463 0x2cee133874a9627 0xb224aec11f12b9 0xb841a78b43874e)) (q (w 0x27d4284842f0862 0x6fc0e4884d0652 0x215458e88fe968b 0xa1c1478493026e) (w 0x214411a827f0ad2 0x2c4c1c483b10172 0x130c24984fa9693 0xc341948367109a))) (q (q (w 0x2c6c3b68b490862 0x233c4c786dd0c8e 0x2d1410286271122 0x1ca447382110fde) (w 0x173c03880870116 0x212c0c883571626 0x239e3de87d70332 0xcac3cb80e51675)) (q (w 0x52c1b7836d05da 0x6644258b1311ce 0x2502473c7bd0fae 0x239c4ae8b458116) (w 0x1ef458981991096 0x84c58c48e78fae 0x227c10184b50416 0x724141863d11ca)))) (q (q (q (w 0xdbc19482cb109a 0x40c47387bd14de 0x1fbc08b876d051a 0x257404589411096) (w 0xcac3cb4b199626 0x52c1b680e901ca 0x11642174b499626 0x2c6c3b68b41063a)) (q (w 0x1d2c5a480870e52 0x2c4c2e7890504ce 0x1d2a5aacb190fae 0x81c13380711692) (w 0x1ef45aa86471122 0x239e58c88e70fae 0x6f41b78b490609 0x1ca42aa80870146))) (q (q (w 0x82c1098211109e 0x1fbc58c87bd11ce 0x239e4fb89d0860b 0x28c447549d1875a) (w 0x19942814305860a 0x1afc27c46658a1a 0x72414686248d7f 0x2d2618384c09633)) (q (w 0x99c4b483f90e89 0x11e4409896984d2 0x2d56182896708f6 0x2d5e3a380ef0e75) (w 0x1a2a5afc2e90985 0x1e3c1348b6b87f2 0x2243c180890116 0x22439d8b550116))))) (q (q (q (q (w 0x15a23c7cb550116 0x72436d882f148e 0x2d8c4ad8647037e 0x2d0236dc2110b9e) (w 0x23f436d883711c6 0xe241d88833046a 0x1f4c03883670862 0x20bc58c87688db7)) (q (w 0xda4211832900de 0x2e439282110b9e 0x291e18e836880df 0x20dc146845b0ed1) (w 0x20bc0e4895b0c4a 0x173c218842d0652 0x291c0374b198422 0x56c58c87470db6))) (q (q (w 0x1df447687251212 0x11e4589878f023a 0x21c0448071060a 0x1f4a037c14916aa) (w 0x4743be86db92de 0x2d5418284791626 0x1df603780f50292 0x2243c7c2670f05)) (q (w 0x2d54037877d0116 0x9a45b5873a80df 0x259a3bec78304ce 0x11ec3be842712d2) (w 0x2c4c0a5811f060a 0x28945a0442780de 0x25bc1b782ed05c6 0x47c46188eb11fa)))) (q (q (q (w 0x11e43e98b130296 0xb8e0378427060a 0x109e475806f0bd1 0x230a523c32b06d9) (w 0x2c4c4758a47084e 0xb8c037830508f2 0x2d5c523878e884f 0x3c4523847901d6)) (q (w 0x2d5613387448f1f 0x1e3c4b380eb08f6 0x109c589830500de 0x39436d42e385c6) (w 0xb8c08e814b01de 0xc1423c8b1300de 0xb8e17481b680df 0x2542182c2130f79))) (q (q (w 0x11b2213c19b032a 0x1b6e2e385c5069e 0x1ba3c7c2350acd 0x143c2844b13827e) (w 0x1ba5b6c30d16d7 0x291c39d4b6f8282 0x1d2447383ad1292 0x29ae535836c96e3)) (q (w 0xdb41d6832b0f05 0x1f540a088e71292 0x2c4c03787d708ee 0x2dde36e856696eb) (w 0x1c9a5bcc62f0405 0x1d225bfc72908ee 0x2dc25c2c74b08ee 0x29ae2088a6b04ce))))))) (q (q (q (q (q (q (w 0x8ac2f782650301 0x7040e380750466 0x227410182070502 0x2c6c08486471122) (w 0x1e543f7876d051a 0x173c23b88051092 0x5740b18b7f158e 0x84c5358267170a)) (q (w 0x2dbc5ba806f0332 0xeb40764a6b9626 0x25243dd88e706da 0x2dbc53587bd08ee) (w 0x5e458e40ed9626 0xcac25182c90c8a 0xe7c1d68329063a 0x2524473836d0756))) (q (q (w 0x3b4589806f0282 0x1f5c23b87d48f77 0x29ae174836e8f7b 0x3b607687bb1342) (w 0x21023ddc3df06dd 0x2e124d0c84f08ee 0xb2457183f904ce 0x1ef453580ed1342)) (q (w 0x2582076c7bb13ee 0x1ef407683ed07d6 0xaf4252895081db 0x1bc0a080ec8f7b) (w 0x2dbc3dd88e681db 0x25a2076cb1301da 0x3b44b38a3108f6 0x50608e89d081db)))) (q (q (q (w 0xbca3ddc2990ee9 0x130a179c3e70052 0x1992013c0270052 0x24e4164402986ce) (w 0x25a61088b6292cf 0x3b6037814301d9 0x2dac2a448ed91da 0x20bc49d89791343)) (q (w 0x256c3df864b037e 0x1bc0a685cf12d2 0x11e4476821501da 0x96c06a47bf870e) (w 0x172c09d83c70172 0x116c287805b1632 0x13e4049811702ba 0xa344c786050ed2))) (q (q (w 0x1894313862d050e 0xca441781c9040a 0x24e0a685cf061a 0x96e08b845b085d) (w 0x72449d89a1105d 0x2c6c312864b037e 0x24c12d8769051a 0x173c48487bf106e)) (q (w 0x22cc475806f029a 0x23b410a847901da 0x25e41b64093870e 0x18940e4882f0c0b) (w 0x1bc0a685cf051a 0x23b410980ed11d6 0x21c0af87690fd6 0x23ac03780930e4a))))) (q (q (q (q (w 0x3ca049c47901da 0x23aa079c0050016 0x25ba302c0ed0c0a 0x1f4c146876902ba) (w 0x8ac28987bc8c4f 0x64c316c03f015e 0x9fc27c84fb002e 0x227435e82030506)) (q (w 0x189c15a86471122 0x173c1b6830d0fa6 0x7243c688eb029a 0x24c0388605105e) (w 0x23b423c82131212 0x1f5a049c0ed00de 0x5743a5809304ce 0x24c037828d0eda))) (q (q (w 0x1c4302884c8c4f 0x23b410182070392 0xc1415a86471122 0x189c037814d0126) (w 0x18b427c47bf8b9e 0x81413f828309f6 0x724448889d0d7a 0x213432381970326)) (q (w 0x181415a87bf061a 0x173c3eb814306da 0x3b4475806f029a 0x24c182879511da) (w 0xf141db40938c4e 0x3b40498908860b 0x20c423c884e8127 0x212a313c09301da)))) (q (q (q (w 0x24742a8462d8332 0x1254287820b11fa 0x191c27d84f9056a 0x9fc31e889d12fa) (w 0x196a3dfc235029a 0x17244c8852f0172 0x57c22d85c7085a 0xa3c14688370ed2)) (q (w 0x1efe41987bf050e 0x164429780d50cb5 0x10b42e48b09078e 0x5740af845b0b8e) (w 0x196e143828d0ed2 0xad4108899712dd 0x23b4037814d0b9e 0x230a448c0ed0fa6))) (q (q (w 0x27cc1d882c904fa 0x13ec11484930ae6 0x191c44e86bd04fe 0x23b40e487bf1122) (w 0xc741958605105e 0x1f4c0a1836d061a 0x189c475813f1212 0x1bc07688b30126)) (q (w 0x196c41b48918b9e 0x7243df8891051e 0xc3418e832b105e 0x173c3e9836d0c0a) (w 0x23ac313809311da 0x1bc09f89090286 0x2902049c0ed1166 0x10b232dc2c9074a)))))) (q (q (q (q (q (w 0x2b5c1d8849f1642 0x9f41b78797144e 0xc74302865b058a 0x24c23c836d0656) (w 0x1bc09f81430c4e 0x1efe07688eb1166 0x14de29b830306dd 0x14dc16483a5139d)) (q (w 0x189c1b6831d0f7e 0x4fc0a1860511d6 0x14de07688b300de 0x143c3dfc20b0aa5) (w 0x25f432384f9056a 0x173c13f863d113a 0x189c1b6830d029a 0x181442681c911d6))) (q (q (w 0x8d4476806f0286 0x3b4484853710a2 0x50e04984790fae 0xa343b6815d1675) (w 0x24c23c87d70286 0x1be076806f1212 0x16aa049c4d90979 0xa4c13f40ed879a)) (q (w 0x3a43c941438456 0x1d7450c429381ca 0x1bc2028b008a6f 0x12422e7c2670e92) (w 0x11f42e746059246 0x20fa2e7c47d0faa 0xc0c17a4627892a 0x224613387d48c7b)))) (q (q (q (w 0x254217ac30105e9 0x159202ec05d00be 0x138c2a7405f892a 0x230e4ee85aa9167) (w 0x292c2e248eb8b12 0x229447548ed8a4e 0x15bc2b680c311da 0x229446148eb8b12)) (q (w 0x14141a5850c9187 0x6dc1ef82f091db 0x13a40e980051582 0x6340c582c30a46) (w 0x242606188ed0482 0x2424281832703a5 0x23b4120818d0b56 0x15bc2b680c31186))) (q (q (w 0x230e1bf854a864f 0x1232316c62d0fad 0x24262f0837b133e 0x21e24adc3231371) (w 0xdec1b049798bc6 0x265e10985469323 0x17424cfc5e11469 0x268614789999332)) (q (w 0x26e600680090cbd 0x3c00680090f0d 0x10941e283b8939f 0x274630c8498884b) (w 0x12f2261c49d0985 0xf141da49dd893a 0x166c4d1859c878b 0xdf41c3881e8b37))))) (q (q (q (q (w 0x10e421d877a8b3b 0x289e29085509347 0x28d62f986a9031d 0x29c2563c31106c1) (w 0x111c4234ae3875e 0x17124d1c9a30ed6 0x12543ed4b018b12 0xc4c18789fc9613)) (q (w 0x14d61a785349627 0x11ca533c57514cd 0x24f2239c2c3058a 0x11cc248493d9346) (w 0x171429a85c688e7 0x268e15385c48a6b 0x122a0d5c2d30355 0x131c2a34b1986f6))) (q (q (w 0x148455689809637 0x154626c8550955b 0x29b2590c9470ad1 0x120c0378a6d8bca) (w 0x2dbe29085c49677 0x12c25b8c311083d 0x1bc38d46af8d5e 0xa942e3471b8906)) (q (w 0x2dfe5a9868c96eb 0x2cc25c2c1c909ed 0x13b40174b31860e 0x1c1da4b898312) (w 0x232c1034b8b85e2 0x148c26d82c89197 0x2e46194836c971b 0x2942469c5e511a5)))) (q (q (q (w 0x2932450c4951142 0x1b4c2a24a4d8212 0xe2434986ee8a8b 0x2e7e19b836c9733) (w 0x129c15b82cd1531 0x2e8629385c89533 0x2e8e3ef837b0fa1 0xb22228c4510921)) (q (w 0xfbc4de45998b32 0x3940748782974b 0x2ea60b38490974f 0x10921f0c3e1126d) (w 0x17645b144258182 0x26d62ea89b4926f 0xb7238cc00f0e31 0x17544d642dd8ba6))) (q (q (w 0x139e23e84e6935b 0x2d6237dc47f0df5 0x11fc59a447988f2 0x1ef60bb87bc966b) (w 0x17f258cc5e11631 0x11fc44b45fd8956 0x2a661698a98912f 0x2882519c5db1465)) (q (w 0x12045704a2188fe 0x28961618a2495c3 0x2362381c5e10e05 0x11fc4b848d98952) (w 0x1e7e23b879e92e3 0x1f0248ac47d1229 0x17844cb47c18bb2 0x109e0b88426932f)))))))) (q (q (q (q (q (q (q (w 0x542267c4a7099d 0x11dc052415187f6 0x11e62eb8478814b 0x2642350c47d0d41) (w 0x11ec58c499188f6 0x1f2623b87c89633 0x25a2484c47b1211 0x11ec38149698bb2)) (q (w 0x280e23f8a028e07 0x23c23cfc5e50f3d 0x1764597447d88fa 0x26862ec89a091e3) (w 0x18d254fc481153d 0xa3444546358bca 0x28ec2d0856e965f 0x4f6012813c8b43))) (q (q (w 0x23a6446849d11d1 0x12ca5acc4c70fbd 0x23142444b63892a 0x20941be87349757) (w 0x2ebe16984b4975b 0x2ec641282d310d5 0x2ece25e8b1d09d9 0x1414281805703a5)) (q (w 0x2b9402b8ad8976b 0x2c3c26a4ad9921e 0x9f6045827c89ab 0x205a587c2590b55) (w 0x14e25dbc72906fe 0x1a2a5dcc50511da 0x2eee004800d001e 0xea5dec31109f5)))) (q (q (q (w 0xe4c2b1430b8616 0x14bc2cd8452977f 0x166e23189c888a7 0x24006800f02fd) (w 0x2f0e00781789783 0xdfe398837f1041 0x274a321c6150c85 0x15dc3f14bc5863a)) (q (w 0x2f2610c865c978f 0x2f2e1f383011381 0x290e2e98a4305b9 0x1bfc20e8a670b6d) (w 0x299e45688950d26 0x2d5a5e6c3ef11c1 0x1cea5e7c3d301e2 0x2f46004800d001e))) (q (q (w 0x5ea504ca090b8d 0x1f425e9c00f0012 0x22d25eac81b0332 0x16aa35fc1c90d7e) (w 0x7244c34bd78b12 0x205c1888838930f 0x2f6e03b882097b3 0x2f763e681c90fb9)) (q (w 0x1bc3f785dd13fd 0x3c004879697bf 0x177444d4be1801a 0x1f7456387d097c7) (w 0x26e600789b8958f 0x2f96287830d09f1 0x6645bccb790ba1 0x1f8c0cc886897cf))))) (q (q (q (q (w 0x2fae1d588e697d3 0x2a925f6c5d514a1 0x2a9610382030082 0xad25f7c1bf0405) (w 0x8cc1304bf18426 0x24825fac0a917e7 0x4da5fbc8d30b2e 0x11aa5fcc13306a2)) (q (w 0x2fee09b813300d6 0x171a3c7c3930f1d 0x20dc413876908b6 0x1f740cc886297fb) (w 0x21da5ffc207116a 0x902600c5e30bbe 0xb4c1b14c038016 0x12e025841e980b))) (q (q (w 0x301e0fc81f30141 0x295a604c43f0cb1 0x864376429b8536 0x74602081d094af) (w 0x302e221843f0cb9 0x9361268a570b05 0x81a18cc5750631 0x30220e8c20303a2)) (q (w 0x160451a4a578886 0x5c0cf4a358aee 0x17b430e8203040a 0x2160428940833f) (w 0x23da4a0c97d09ed 0xca45374c098652 0x146e309851a981b 0x303e288894117d9)))) (q (q (q (w 0x142234fc69f0ba1 0x304e2918c11863e 0x305629183230a11 0x230a60bc16d1431) (w 0x28ec1da4c19843e 0x13c420f4a3b8ae6 0x137451344f18b72 0x307629785529837)) (q (w 0x1bba5e4c3811791 0xefc2c34c1f8876 0x308e27185549843 0x17b2612c5890b8d) (w 0x10ec5a84295852a 0x20c448e8554984f 0x30a60e385e6923b 0x209c3b4832915e1))) (q (q (w 0x2bc62198439088e 0x1882615c37709ad 0x30b61b7854f0596 0x80c0df8ad50a11) (w 0x21c61688310426 0x5640ad87470e4a 0x2bc42dc850f13fe 0x1bfc2e8862f051e)) (q (w 0x176446e89b7112a 0x12dc17d84d695ab 0xb5c49844d78966 0x71c0ff85e70a1a) (w 0x262c4d08bf5037e 0x135c2498499046a 0x1f0c2f986190d76 0x84c107820d04c6)))))) (q (q (q (q (q (w 0x19dc0cc828f11e2 0x17442fd8637115a 0x13bc2ec88dd136e 0x8cc5fa86509263) (w 0x2542578c5d10c6e 0x98c0e381c100f6 0x18bc101820704ca 0xa3c0cc8af10ba2)) (q (w 0x204c49882b30bb2 0x1e34415880115aa 0x24c641681990b46 0x179c00c8a1b0969) (w 0x84c3e1803f1062 0x50c14182090416 0x24c441781c90406 0x18bc2fd89b715e2))) (q (q (w 0x20b40cc85d111ba 0x17643c6882b1002 0x84c48e4931851e 0x20dc478891d8416) (w 0x286e59e8b4092a3 0x5643a38ad5810e 0x18e2392c15b0e4a 0x30b65a08bf58a46)) (q (w 0x10e418d4c2f9062 0x135433782fb090e 0x152428c85170be6 0x98c617837b0a96) (w 0x168c3c6882b04ca 0x22b44628677095a 0x13bc2ec88950da6 0x1d1c3928813123a)))) (q (q (q (w 0x24c4256895102b2 0x974101466f906e 0x26842ec85d10c5e 0x63c2878b848e4b) (w 0x1f0c41886190aa2 0x8d4392820b0426 0x20bc0e489a10286 0x28f42fd898f0cde)) (q (w 0x17643c6882b0ba2 0x23f441b8931095a 0x1f4c3f5806f1052 0x2c144f2466f8f72) (w 0xd3c1644725893a 0x1244409c5531272 0x10143a3491d924a 0x136448b493184ce))) (q (q (w 0x24c649888fc92a3 0x253a337c7d30cde 0x7040e381970326 0x26660e48998985f) (w 0x118e248846313a5 0x2662618c5210aa5 0x23ac485882f0452 0x131425984931867)) (q (w 0x26dc0cc85890b56 0x20c261ac7d311ba 0x82c10984c5144e 0x5400e8207096a) (w 0x71c0e081810bde 0x266413f8261105e 0x98c61a8833046a 0x18bc31b89b704ca))))) (q (q (q (q (w 0x174446e8af1119e 0x1e344158801147a 0x66441485e500de 0x1ee43f588fd0fa6) (w 0x15444184a278cde 0x80c287820b0426 0x127441781c909ee 0x263c3178c330926)) (q (w 0x2bc64168a3d0ba2 0x2d044178527121d 0x9fc3a38999037e 0x28f4467826704ba) (w 0x17944168af10fa6 0x1ee4337806f1052 0x30842b44af18fd6 0x1bb424b8c218aca))) (q (q (w 0x30ce2f685f30c32 0x70461ac26504c6 0x233c36e8c3784fe 0x20cc11a8999147a) (w 0x1fac3c6882b15e2 0x19bc2d687b90fa6 0x168c41485e500de 0x30e624e88ea95e3)) (q (w 0x289e5138af111f9 0x30942348b4112dd 0x2ff41e08a0092df 0x2b42b385750b0e) (w 0x71c13d80150bde 0x17cc10182070dda 0x99415782ad0302 0x25bc419823504c2)))) (q (q (q (w 0x174436e862f0c6e 0x20ac4008199147a 0x179403785ad0f1a 0xa2414582871052) (w 0x25be2d1828d0ed2 0x2e140ac8bab0d89 0x12745a0882f0e8e 0x11a422d86d90926)) (q (w 0x3094287843308ce 0x179403785891602 0x30d2416c82d1052 0x8d414582ad162e) (w 0x13e422d8992905f 0x209e0868047104e 0x42c058889317f9 0x72452e88270bde))) (q (q (w 0x18643768c21092e 0x64c0c085ed0be6 0x1b74317882f032e 0x8d451e85d1131e) (w 0x20044b7882d1066 0x1bc2d6878d1056 0xa2c14388290bca 0x168c14687690512)) (q (w 0x1f4c3f58a2711fa 0x1592337c66f0f72 0x1a9c0c084970af6 0x1da60e082028af7) (w 0x171a061c0c30481 0x11944e6478d8b1e 0x1fae1e588128f73 0x198a3e9c9310fa5))))))) (q (q (q (q (q (q (w 0x534331481382ca 0x20b65b384b2904f 0x118a337c7d30cdd 0x7cc28447d382c2) (w 0x14c45a5482f83ce 0x9fa298c5530aaa 0x2bc10e48938392 0x282057c28304fe)) (q (w 0xa1c2e6421d80d2 0xc1c56148fd8866 0xd82498cbd7184a 0x2b2428f496f80ee) (w 0x280626d85549327 0x13ea513c99b1589 0x2b1624a8a3d131e 0x2b262f986bb09ad))) (q (q (w 0x2632578c21311e1 0x1334548498d8622 0x5be0b78490962f 0x18ee0e4863b1169) (w 0x1d825a5c0770409 0x10e44224b6784d2 0x13742aa4bab90fe 0x226427287de97fb)) (q (w 0xa8e32182a29877 0x25ca321c4390b6d 0x7bc2a84c3d85a6 0xdec3974c3f83ee) (w 0x102a2cec59d0e46 0x31062d583cb060e 0x1552543c439150d 0x1cfa621c4e50446)))) (q (q (q (w 0x222a3cdc9610f36 0x345e94c458426 0x311e2c486d897a7 0x152a608c5271821) (w 0x66447d4a5394a6 0x31260d9802e91f7 0x312e11082230e31 0x313610880770c49)) (q (w 0x313e39982690e39 0x29fa628c2b50422 0x27bc58c4a7f8426 0xc444d349ef94fe) (w 0x1cd421c8726934f 0x31562f386c898a7 0x315e22284410cb9 0xaec4018a031011))) (q (q (w 0x20a62f2882898b3 0x107c20d80b10bcd 0xd6e03d807906b6 0x232e0cc88cb1809) (w 0x1d9a602c2290ca1 0xa0a62dc8150212 0x193431f82b503fe 0x876110821c98bb)) (q (w 0x302a034c0690271 0x1ac09a429b8536 0x1a6153806898bf 0x4da630c0d10201) (w 0xaa2631c0d1054a 0x21c212cc5c304b2 0x6cc051496392c6 0x14a41538b0098cb))))) (q (q (q (q (w 0x17f617e85fc98cf 0x31125fec22317f9 0x8d43284c458bc6 0xc305810e98d3) (w 0x5540ad8716821f 0x31b61bb848698d7 0x2a1620f8a850839 0x12da5d7c199175d)) (q (w 0x144440f4c6f85a6 0x2d9c3bc4c71903a 0x1f44134882296cf 0x31d627085aa98e7) (w 0x31de15382a5139d 0x199a63cc45b0b91 0x31ee0068009001e 0x15a263ec1550ecd))) (q (q (w 0x2cba63fc2350726 0x1cca640c5e502aa 0x10e441f4c838442 0x7d409a4c8590e6) (w 0x19404e41f58556 0x17ba155c0ff1682 0x27f2643c10b021a 0x194a4fec37306ee)) (q (w 0x14b431c4653871a 0x322e0f38bd29913 0x6645b14c8d8376 0x1c640078a3a991f) (w 0x1fec0e488709923 0x2ece0d18bb29927 0x21b264ac7191475 0x26b264bc7f70392)))) (q (q (q (w 0x31042e34c998dfe 0x32760ac87529937 0x3e0078bc11929 0x16e264ac2d310c9) (w 0x1992638c82518e2 0xf0416d4c9f8652 0x32862908bb485b7 0x10aa651c2c7081d)) (q (w 0xba42bc442b8236 0x1ff40e488728af3 0x340048bc2994b 0xf9c180840e801b) (w 0x22542d785449787 0xdec2638a330e06 0xe041c182da8a8b 0x2f8c4ff8a330de2))) (q (q (w 0x1d1216dc4c7112a 0x131c52945af86f6 0x329e0bd850c94a7 0xb1c19188b1164d) (w 0x32ae4d688409953 0x1cc2656cbdf0ff5 0x6f41854bdb97b6 0xc2e0758bce837b)) (q (w 0x307a5e7c5e31831 0x11ec51b4c1988ee 0x2c6e2ed8b1a946f 0x135260fc5dd18d9) (w 0x63422944d5894e 0x2a762548a9c88a7 0x146a51ac1771469 0x5d4617451b8952)))))) (q (q (q (q (q (w 0x264e2548992985f 0x2a1a4a7c175129d 0x175c4ff4a878bae 0x32be2ee848698db) (w 0x2cb21adc47f06b5 0x177451b4b2d8bc6 0x11ee23d8c1e946f 0x2dc2321c5d70c85)) (q (w 0x12ac51a4b7188fe 0x29fe2f18a7e946b 0x14c23d5c5d50f55 0x11dc54345318442) (w 0x27be2f189ee88ef 0x32a207ec0fd0555 0x11fc54242ab960a 0x2a1648d813c88ff))) (q (q (w 0x16620f6c1ed17a5 0x166647f85c7155e 0x20f2543c1090ef5 0x1bba5e9c7710212) (w 0x2274324828114d2 0xeac50789c894d3 0x307e1d58428941f 0x2dc2654c3cf1201)) (q (w 0x5ec5dc4cb18212 0x32ce0ac87409773 0x172a08dc11b16f9 0x10242a545cb8a1e) (w 0x32d60408af68813 0x32de06581690201 0x10b265cc1690265 0xe404f4cbb88b6)))) (q (q (q (w 0x32fe21d89fe997b 0x1aaa660c28b0be5 0x1e9c16446ab80ae 0x25ec0f484529987) (w 0x7a46504cc59942 0x17042a94cc792f6 0x95612a88c89993 0x232605f80c10ae5)) (q (w 0x332e0ad81590e29 0x11aa336c1550cd9 0xe5c3294ccd879e 0x333e11488928ca7) (w 0x33460378bc5085d 0x25d433282ed0941 0x2a12176c0050652 0x149c4d24a85800e))) (q (q (w 0x249c44949a58586 0x2b2e08e8aca99a7 0x2c9a30dc11f0c35 0x285a66ac2c70696) (w 0x22457b4a17823e 0x335e0df850895ef 0x336646d83491541 0x1bc66dc3f30f35)) (q (w 0x337e15087fc99bb 0x1e6a670c1530e29 0x28643cd4ce382ca 0x339e247806e99cb) (w 0x33a60a781570e2d 0x33ae12883af0481 0x2ee2670cce10e6d 0x173c3374bb9830a))))) (q (q (q (q (w 0x1419b4ced99ba 0xf0c37b8cec99df 0x1bc2488165081a 0x1bc67689bd19ba) (w 0x127c5a2817e8def 0x33b662d828299bb 0x2bca5dcc17f1771 0x2d543e84af3823e)) (q (w 0x1206337848116ab 0x1bdc03784030f35 0x1bdc1f884808def 0x19ba240c06f02ca) (w 0x1bc2e78cf187e2 0x4fc66845cf8dee 0x1bdc24085cf19ce 0x1c745e787de827f))) (q (q (w 0x136448644818fa2 0x33464de8490979f 0x1bc09f8ce78802 0x1fda037c5cf0dee) (w 0x33a4670413f846a 0x1d040a787628b9f 0x2a1e54388468def 0x21da655ccab107d)) (q (w 0x1c8a2e9c5d30baa 0x1c9a391c81702b6 0x56c3964ce182b6 0x33a610986be8e5b) (w 0x1bc08482990095 0x2dc413d89ac99e7 0x25f434986ff09f2 0x17545f688ad112a)))) (q (q (q (w 0x1d4267ac06f0a22 0x14544b24cf782b2 0x6b43d0885b077e 0x1f044d686430b72) (w 0xc4420d871b051e 0x1a6c48186990c92 0x32aa1dfc06f0912 0x2af43824643851e)) (q (w 0x1bc420864306f6 0x1a6e50f86ee8c87 0x1c160378c0514cd 0x9a43ea47c18212) (w 0x1bc4784965908a 0xb0c162846a91e3 0x13ec531841a943f 0x227418881c91126))) (q (q (w 0x1af603786bd0c92 0x1ca2396c72d1099 0x2276665874b02ae 0x20945d6896f0e69) (w 0x18ac104496f80de 0x3332315c06f0332 0x298e591849d069e 0x13aa533c4931951)) (q (w 0x20bc3d14abd869e 0xa3c6384bad8692 0x31c61478704980b 0x2842654c31119e9) (w 0xc642db4a1180de 0x11ec59643198502 0x21343ce886d10e2 0x32ae2e985b90952))))))))) (q (q (q (q (q (q (q (q (w 0xc6a3e0c2990f81 0x60441e8655059e 0x143c28c85811646 0x16e42db82bf06f2) (w 0x240c33b8275165a 0x13bc2198a3d115a 0x20543c8883b1006 0x21042e9806f051e)) (q (w 0x1af437f42bf908a 0x84c00d431b935a 0x16061f88cda8a33 0x2cb643882690fb9) (w 0x52c00d8071116a 0x332e037815d01d6 0x1744638862f0206 0x11bc219806f11a6))) (q (q (w 0x82c50f840f14c6 0x33361e585810fd6 0x83c43b8a3509f5 0x144428a83110392) (w 0x16dc2dc8cab1996 0x240c462862f0206 0x3164638828f131e 0x234c51e88ad0ba2)) (q (w 0x3334037801b095a 0x298c237843318e6 0x160450f83cb081e 0x564460451592ca) (w 0x234c40b8745180a 0xc6c42648c180de 0x326464e431b909e 0xefe2ac83bf0d7a)))) (q (q (q (w 0xdec10981590f3d 0xc6c1df886d0ea2 0x190c41c431b851e 0xefc18d801a877f) (w 0x168c1fc8a771182 0x234c2198a630a2a 0x301218dc06f0b02 0x234c51e890309d6)) (q (w 0x32a442643bf80de 0x15144314515909e 0x1454501806f10da 0x21c41478a108a2b) (w 0x234c275851510ee 0x1fc041817c8a2b 0x40c2ba814b0ade 0x53467083190b6e))) (q (q (w 0x28f44ff88cf1206 0xefc28a8839051e 0x24041c483e1075e 0x5f603788d3093e) (w 0x20c55e83af1771 0x1c8c0a582f300fe 0x10cc38289ff0206 0x1bc147881711a6)) (q (w 0x142218cc15d01d6 0x1fc0eb83bf83a6 0x11ec0a5872f153a 0x40c0ad857f0b72) (w 0x11dc4058903118a 0x28f4456870513fe 0x28c403784ef0e06 0x214a23dc28f11a6))))) (q (q (q (q (w 0x13ac23d88770e06 0x103c219815d01d6 0xd3c19d83190796 0xc661e5840f0692) (w 0x5f418c84eb057d 0xd3c50f846f0866 0xc6c2c083cb08d6 0x15bc2fd8cce82fb)) (q (w 0x12242ba86a30036 0xafe14781591622 0x234c40b8745103a 0x17e4449431980de) (w 0x15bc1c482290836 0x1bfc2db85750ada 0x213414783110d7a 0x1a54501447b80de))) (q (q (w 0x29b423b87510aea 0x127c23d828f00de 0x127c18c88d30036 0x5f41fc831b00de) (w 0x20fa18cc4330b02 0xc643a48839057e 0xfe42c088d30866 0x1bc18d849f02fa)) (q (w 0x6fc5f3873e857f 0x1d3c3f585090416 0x1c0c64e431980de 0x126c0ac801b0632) (w 0x28c403783f90866 0xafc46983f916aa 0xd3c1a4831b02fa 0xafe1e5858108d6)))) (q (q (q (w 0xafc3a48a6d1071 0x5f41fc85810866 0xdec420417d80de 0xc4450942bf902a) (w 0x21fc13b87588633 0xc6e0be83f107e6 0x21fc23bc2690fc9 0x29b43ac447b82fa)) (q (w 0x2154219847b07f2 0x5f6037831b02fa 0x1bc50186ef0ee5 0xc6e0378a3d1226) (w 0x211223dc5df1045 0x1bc44a45158bbe 0x1bc4ff88388a8b 0x190e53687448aff))) (q (q (w 0x1db234accf71099 0xa3402546ef9962 0x1db45ec81c90212 0x15fa382c06f109a) (w 0x2ec2b9457f962a 0x2b9c236479f94c2 0x2306591849d069e 0x17b208cc2c30231)) (q (w 0x1a6c3b64a6d84e2 0x5543b5469b80de 0x169c6418718953b 0x15b42b985750b22) (w 0x153c26284dd0972 0xf9c1e587eb1986 0x31f418d837d0712 0x27fc46286f1090e)))))) (q (q (q (q (q (w 0xd3c49088ad112a 0x10cc00d870508da 0xf2c08c840f01d6 0xc6e037817d179a) (w 0x46608c88c11579 0x11b408c831b12c9 0x4660be83cb179a 0x214c44782770e95)) (q (w 0x46418dc46508d2 0x2cec3a2470582fa 0x124c3cf8bca8e33 0xc4450184fb0712) (w 0x223c34a81c90e32 0x28f44c7843313fe 0x1bc490801b00de 0x5f4382846508d2))) (q (q (w 0x223c2bf47058232 0x248452787051072 0x10cc08c846508d2 0x1bbc40b411982fa) (w 0x28f45e68913109a 0x15fe0be806f0866 0x31f438181550ee9 0x1f22377c06f13fe)) (q (w 0x1c163b9886d0426 0x300421986ef0afd 0x28bc328457f8232 0x42414683891466) (w 0x1db4427869b1096 0x1bbc0378c0110a6 0x3004219857f1182 0x15fe0be8bcd0232)))) (q (q (q (w 0x1dac4208519156d 0x10cc5e6857f1072 0x1466037811902fa 0x190a18dc17d0636) (w 0x30044ff8c9d0e06 0x10cc18d888f00de 0x5f428c84690232 0x12c0e4801a8233)) (q (w 0x21343b68bd90212 0x15b218dc06f07e2 0x18e424f890b19d6 0xd3c0be85890db6) (w 0x4641f883cb08da 0x17ec35e8cec8a33 0x15fe0e486a30d32 0x31f4321c37b1939))) (q (q (w 0x1bc2f28489090e 0x6c2bf87048d37 0xc6c1fc85190d36 0x16241e586db050e) (w 0x10cc0be811907e2 0x424534431b80de 0xfe444887488a33 0x15fa35ec1190aff)) (q (w 0x5f456181190636 0x18fa18dc11907ea 0x94414185711732 0x142449f8be1037e) (w 0xa1c2c488bd09ca 0xbfa2bfc06f0212 0x19741bc82cf0992 0x1c2415a821901f2))))) (q (q (q (q (w 0x31c064857f109e 0x29a4323860f024e 0x1db44258109029e 0x20143ca88170e96) (w 0xfe42c483f11092 0x231a063c06f050e 0x1fc029814b029a 0x15c41f0822503a6)) (q (w 0x24fc1058bc104a2 0x30c427285030a12 0x1bc1438589117a 0x3e603785188193) (w 0x1dd41098159118d 0x1a6400d80f90e6e 0x162406380c90d36 0x31e037828707f2))) (q (q (w 0xcec1a783490d7a 0x16241e586db08da 0x10cc0be831b1182 0xfd4561811907e2) (w 0x21fa064c17d0232 0x1f3207cc5d90bbe 0x1fec064811984d2 0x176442341278192)) (q (w 0xbfe1f8812682fb 0x88c4e7431b88de 0x4643fd43e18442 0x49e53b81268233) (w 0xe243f48a030fe9 0x32421980f91202 0x49c236c49f079e 0x11be0378c6c824f)))) (q (q (q (w 0xfe465945198fde 0x1ff421985190aff 0x146606483f10fde 0x49e06487ed024e) (w 0xc642d984d11469 0x192449d897d0dfe 0x284420d829f0d22 0x134603785110622)) (q (w 0xdec36288c5195d 0x299c18c45b380de 0xe242cd87ef0b66 0x1ff43fb87fb09a2) (w 0x12b421987e90fea 0xdec436431981f2 0xc6c064831889a3 0xc442684319824e))) (q (q (w 0x1346037836506c6 0x6c288857f13dd 0x1fd43fe87f70fde 0xc641f8806f0fd2) (w 0x1fb409380c90866 0x3243f6846d0192 0xc662ec8978824f 0xc6a093c519024d)) (q (w 0x32cc5ef431b8b36 0x82c5f7446d8fde 0xd241a787a30a12 0x146438187f68a33) (w 0x1fa4219801b0332 0x18bc03787f30fde 0x11ac06487cd0ba2 0x234c0938a630796))))))) (q (q (q (q (q (q (w 0x1f7a093c06f0636 0x296a18dc8650332 0x153c3148493098a 0xd241a785190a06) (w 0x1fbc0aa8cac8a33 0x1d8c234888e8aff 0x10cc3fd846d0afe 0x15fe133874088db)) (q (w 0x11b43e6859b87f2 0x49e06482ff024e 0xbfe3ba8155109d 0x13aa236c06f11f1) (w 0x13942a745b38a42 0xf5e03783d68c93 0x1222246c06f0919 0x1bc20f448980de))) (q (q (w 0x1076037841c883f 0x122a20dc06f0835 0x1bc243448b80de 0xf6e03783da890f) (w 0xf621eec06f07b9 0x1bc21043d980de 0x1a6e03788b68843 0xd8a1b0c06f06c1)) (q (w 0x1bc1af436380de 0xd96037836486bf 0x27fa35ec06f1251 0x1bc238470380de) (w 0x174603785d088e3 0x28f2382c06f11b9 0x1bc456470980de 0x1e7e0378a508e33)))) (q (q (q (w 0x2bba3d1c06f14b9 0x1bc2af489180de 0xcfe037833e8abf 0x1b0a00dc06f0035) (w 0x1bc5c146c380de 0x226e037889a912b 0x2932456c06f1341 0x1bc45048b780de)) (q (w 0x23060378b649143 0x2d42463c06f165d 0x1bc51948dd80de 0x24a60378ac691f3) (w 0x19424bcc06f1485 0x1bc025465180de 0x26860378be28097 0x303a4ffc06f17d9))) (q (q (w 0x1bc2784a2f80de 0x2666037899889e3 0x2bc23d5c06f0f55 0x1bc4454a3380de) (w 0x28d60378c269117 0x2de251ec06f1589 0x1bc47d4a4380de 0x232e03788ca91f7)) (q (w 0x320234fc06f0d3d 0x1bc6224a4d80de 0x296e0378c6894a3 0x28fa16dc06f05b5) (w 0x1bc2044a3f80de 0x29760378b468813 0x32fa529c06f14a5 0x1bc4b54a6380de))))) (q (q (q (q (w 0x25ae2ec887c80df 0x299e1a7863914f9 0x100447086fd13a5 0x1f924b5c96b14d3) (w 0x10142ec875904ce 0xf6a358c4010d62 0x176441b4ab794b2 0x21ac35283d6906f)) (q (w 0x17643f246a59762 0x2b162ec8758957b 0x33ca563c5d910d5 0x24bc1eb4ae7887a) (w 0x18ec47a8103150e 0x1ff410289270c52 0x3242314c873194a 0xd9231dc6d90b1a))) (q (q (w 0x2092357c2d30d5e 0x20bc2a9492f8bb2 0xfec35845258a4a 0x18a400d46b192d6) (w 0x1dc28485d90416 0x2b1c169873516d2 0x1462314c01b0bb2 0x18ec24f8abd0332)) (q (w 0x24bc00d86290a62 0x1fac2a78aa709ca 0x117c1a78639158e 0xfec200892313a6) (w 0xfc4358896b106e 0x18a616983dc8a33 0x1ac428c84011379 0x1dc414c87f28a33)))) (q (q (q (w 0x1ac432085188c77 0x20be18e88da8d63 0x4d255ec2130035 0xb2c1b14ac780c2) (w 0x122c1a3854895df 0xe061c086990da6 0x2bc61b984370915 0x27a2588c1a90405)) (q (w 0x7cc50a49e98a5e 0x24dc44041f38c72 0x6c426a48818392 0x2c46588819e89ab) (w 0x71c2f782630301 0x8140c981970382 0x32da597c62f040e 0x32c09a8b3b812a))) (q (q (w 0x2d4649c8ac3168f 0x21f45a384331515 0x21d42a286ff16a2 0x2cbc10582b10426) (w 0x44c0a580710ba2 0x1e94406885d014e 0x1f1c3fc87e10bca 0x5543bb815b0e62)) (q (w 0x2a2e0a681590eaa 0x2d1e041807f0cbd 0x1a62097c12f013d 0x27a5a8c4870a8a) (w 0x197c0198101025a 0x2a2c5a3814b022a 0x5543bb815b0e62 0x2a2e0a681590eaa)))))) (q (q (q (q (q (w 0x2b0a07dc0fb013d 0x3fc04f4b55997a 0x3a45a3865f00c2 0x1ddc3988a8b01ca) (w 0x5640aa815b0eaa 0x17745a8465f829a 0x12bc26088668bbb 0x81c46183630322)) (q (w 0x2084398821517b6 0x12be20188e0842b 0x21ea461c40308bd 0x21443f08269080a) (w 0x9a43f04a8b8cbe 0x2d464818708968f 0x534231827710f5 0x53c3bb865f10a2))) (q (q (w 0x4d232fca8b0eaa 0x13b25b2c061022a 0xc2401d44ed8316 0x2e0e0e487a296f3) (w 0xfe43aa82670fc1 0x2ee65ae81d29733 0x171c32f82871115 0x21d410983cd0bc6)) (q (w 0x29541e582c7149e 0xf341e582c70a76 0x21ec13b87549797 0x16125efc3fb07fa) (w 0x17cc376865d05fa 0xd0c106820f04e2 0x226c381888b0de2 0x2a2c2f285ad0a8a)))) (q (q (q (w 0x203442e82770eaa 0x171c14383bb0f4a 0x2f7c42883cd0796 0x104c0fe84f88b0b) (w 0xbf41eb8891096a 0x1f2c33c865905f2 0x285413788670f86 0x25f452c83430416)) (q (w 0x226c381888b113e 0x1d540ac879f0e32 0x21ec5a983ff1066 0x2f7c42885e50b0a) (w 0x170c2e3850f050e 0x2f2c43a898110de 0xb1c3d2880d10ba 0x16161e583cd0776))) (q (q (w 0x85647286750429 0x20841c380870e61 0x197c1b78a5d1136 0x3b4164480d8bc2) (w 0x1f1a076c4e11106 0xda2419c2c90b0a 0x26062cb85ab0972 0xa1c3e3865f14a1)) (q (w 0xc041b447c78b92 0x149c3e34a8b9066 0x197c38147c79516 0x21d42f087c70866) (w 0x14c5dc47c7967e 0x14e60889f108ae 0x20cc4f8c30113e9 0x1f1c428405380a6))))) (q (q (q (q (w 0xc04406483393a6 0x274c4288b3f10ea 0x1224466841e901b 0x1fe43bb843b0212) (w 0x13f407689b9054a 0xf344f185c70a52 0xc3440689230592 0x2cfc43a85e11066)) (q (w 0x3b64e988510cbe 0x1f1a029c32900a5 0x14c42180ed063e 0x2d7409882a88f8f) (w 0x23845d0849106aa 0x140c4c087c710a2 0x3b4161831f0a4e 0x1082029c0531086))) (q (q (w 0x106a076c5691562 0x11b2098c6811226 0xe4c21047c78726 0x245c251890c901b) (w 0x234c3e980f89067 0x260654387fc919b 0x234c07c8bc5119a 0x3641248952950f)) (q (w 0x158c2b4801b032a 0x251c25984fb09ce 0xb6444f897d11ea 0x108448a86910d1e) (w 0x24641c98495150e 0x21cc33f817d098a 0x1464186831f178a 0x2b141f888370a76)))) (q (q (q (w 0x234c07c89d3080a 0x1a3e18c88611022 0x8942d5818b0b3d 0x29f426c81f3142a) (w 0x15642478ba90d1e 0x3e420083f10a32 0x299a247c31911a6 0xfc424784910692)) (q (w 0xc6407c89d30802 0x260423e448f91a6 0xd3c0be86391762 0x100428c8433137a) (w 0x3e44e983f1106e 0x123c46688d30632 0x7c404d822488fb 0x153c2a9835509ca))) (q (q (w 0xc6407c89d30922 0x5440be409b91a6 0x143c2918873153e 0x14642ac886b0136) (w 0x123c49783f1106e 0xc6407c89d308fa 0x1364419409b91a6 0xc6428c85590136)) (q (w 0x123c46980f907e2 0x54662a851e8137 0x13d427d81dd0082 0x19dc52c898f15c2) (w 0x1abc1cb86b30d5a 0x153c26286a50962 0x14ec28c8873092a 0x24bc40887ad0676)))))))) (q (q (q (q (q (q (q (w 0x18e45d8886b061a 0xc644e9809b0696 0x234c07c83f1106e 0x26044b8447d891e) (w 0x21ac23e8b2902fa 0x26c186834b0c72 0x1564466848f125e 0x274c1f888370a32)) (q (w 0x1764469831901f2 0x3e61a483328137 0x213a0bec5e517c1 0x5f218cc5e50bc6) (w 0x27a4112447d93d2 0x13945ce8224891f 0x14b42a9854f0b52 0xfc418c809b16a6))) (q (q (w 0x238453d82c88a33 0x30041f483ef1986 0x146604d85191242 0x21ea2cfc5df0ff5) (w 0x1794425468f8bbe 0x1a962f188748d23 0x22cc16486390e19 0x20ce2f2884c8d5f)) (q (w 0x155429684e31525 0x20de6188553142a 0x26c2e4898908f9 0x23362f2885088fb) (w 0x234e60084010631 0x23e04d844f011d 0x2eea48cc5df10e1 0x1afc00d492f8bbe)))) (q (q (q (w 0x143c49c820b11a2 0x1afe35f88d092e3 0x1c418389710a9d 0x20cc18688d306de) (w 0x1334047830113ea 0x26c18088d306d2 0x25c64c3801a811f 0x271c490498191a2)) (q (w 0xfec4c08832930f 0x29041438103130e 0x278c1e185c70a1e 0x23c47f82c9079a) (w 0xca418e830d0136 0xaa412a856e9303 0x4a42998a1719ba 0x2dec2c48c25134a))) (q (q (w 0x23dc59382c90922 0xc6422783fb085e 0x26c04785191802 0x1b441db41299302) (w 0x23fc4c288f70786 0x260404d808f0a32 0x61c49741298252 0x186c47b81850306)) (q (w 0x4a4490844f14de 0x2762094c09b1302 0x2484047809b11c2 0xb241e68b968307) (w 0x29f40c3c6390a5a 0x26c28c808f0306 0x26c4eb86628307 0x60e0c183191802))))) (q (q (q (q (w 0x1cc03a80d90bcd 0x2ba410284e70dce 0x1b041e0862f11ea 0x158c27d86c30d8e) (w 0x740a840738726 0xd1c0e181cb01b2 0x13ec27386a10836 0x25f452c869309ea)) (q (w 0x72e1c986e10dc6 0x16a4272848f0b99 0x26c29688370a9e 0x2a421a3c1290a32) (w 0xfec18c448f8f4e 0xc7c52782c91802 0x13960c1808f0136 0x146404d8c01091e))) (q (q (w 0x123e0c18129011e 0x274c0478923068d 0x1ca299c183091e 0x6c4d481cb192e) (w 0x1cbc40587a10b5a 0x21b4352849510da 0x20c442088650ea6 0x274c1a585930a66)) (q (w 0x146404d892309ca 0x60c1868129011e 0x123c20285e30bbe 0x2a3c1a3833680e7) (w 0x1cc18c892309ca 0x4a40478519091e 0x61c18c40738306 0x1cc047809b1242)))) (q (q (q (w 0x5842ef8778830f 0xe4c48a81cb8212 0x9021a3c66f0b3e 0x1a3c1e1857104aa) (w 0x1441b782cb068e 0xb1c19b800b124a 0xc3427281290a2a 0x61c1fd85190306)) (q (w 0xd1e1e683cb0136 0x248c6008a7b0135 0x23c28c840d1432 0xd1c0c380730306) (w 0x10362f187f6868f 0x2452247c5e30ee9 0x2102299c3930212 0x2734247461b8bc6))) (q (q (w 0xb2c337840d0a66 0x128c35285a90976 0xd2c30d85930b86 0x248c27289d31912) (w 0xc340398187068e 0x146404781290306 0x178c3a940738136 0x4a64cd894c811f)) (q (w 0x143c214830d12e1 0x61e5d480728307 0x60e21681030305 0xd1e1c4870b07ad) (w 0x23d41a38183162d 0x2a9c18684f50d82 0x14b42878b531052 0x233424a828711a2)))))) (q (q (q (q (q (w 0x20cc12a849f1216 0x171c5cb86910a42 0x11f4297817d17ee 0x1cc18c8c430136) (w 0x1afa0bec1871242 0xda41b7830d00e2 0x148416488330602 0x82c04d850f0a5a)) (q (w 0x5f43f5801b0796 0x248c32b41838632 0x248418c81831166 0x2382039c17d00e6) (w 0x5f4039844f099a 0x234c16441838136 0x1cc22e84610306 0x2a9a039c09b02fa))) (q (q (w 0x29245a982f519de 0x1cc2f2881682fb 0x143c34186848307 0x12541698a9f166a) (w 0x2ef40e4801a830f 0x60c25886ad131e 0xe6421042f5892a 0x1b2436685e7190e)) (q (w 0x5cc0e681c50a3e 0x1ab4349898f177a 0x3b21a3c3110d66 0x542076c3990472) (w 0x2dc20a8c1cd038a 0x1a4c1ccc28311fa 0x2ef436386c50bf6 0xc442d680ed02a2)))) (q (q (q (w 0x251c1e08562881b 0x2ef41c786c11442 0x42c2f38151120e 0xd1c444840d021a) (w 0xbd415b82cf05ae 0x14ec04d85ad0952 0x54624a81830632 0x105457483c10dbd)) (q (w 0xbd627a86c1128e 0xe621a3c5e51091 0x3b21ccc10d039a 0xbd420d40ed8216) (w 0x1bb432e838f0842 0xb3c1cc80ed0be2 0x222425984b1003e 0x17ec4db8693110e))) (q (q (w 0x13d436386c10d8a 0x153c26285a902a2 0x20a45a9833b0a5a 0x26c2d68495030e) (w 0xd1c49085a30632 0x2c2a00fc1830622 0x229436c8b530192 0x235400f88cd0b12)) (q (w 0xc6449080730136 0x15b433e86d0803f 0x16ac49040c98b12 0x23fc37e853c81db) (w 0xcd42dd80ec82a3 0xb1418388b307ea 0x7c06481510586 0x1cc04d8833093e))))) (q (q (q (q (w 0x7e34883191242 0x15c400580c70d19 0x235412881d30942 0x171415485090a06) (w 0x11a41a488ff175a 0xcec37e85a90866 0x2c945278521117a 0x2484039809b003e)) (q (w 0x128a00fc8d10632 0x2d4c48680c797ae 0x136431c88bd0a5a 0x2484039809b003e) (w 0x274c48c401f8632 0x274c23d40c9803e 0x1a3a076c01f00e6 0x274c434415192d6))) (q (q (w 0xa020c1c01f0bbe 0x1b1c2fd859f0396 0x2494452849309ea 0x1cc50585150622) (w 0x1c3c28780c901da 0x8a41e585c7050e 0xb1c52783cd0ae2 0xf0c00f83fb0136)) (q (w 0x1d5c06e87e2830f 0x72c2cf42cf8bbe 0x249434089130842 0xe4c06480ed0622) (w 0xfa441a818702a2 0xf0c5278a0b0a2a 0x26c03983cb058e 0x139a076c01f07f6)))) (q (q (q (w 0x61c0a880ed059e 0x293c41a8a0b0a2a 0xf2c1e183fb07fa 0x1cc04d82c707d2) (w 0xc1c48640ed803e 0xcd20c3c2c91392 0x10cc20d41cb889e 0x1a042878913159a)) (q (w 0xc4459a8a9f0726 0x60c41a81cb0a2a 0x11ec00f809b1392 0x2aba0c1c91900e6) (w 0x128c0c341cb88c2 0x26c0e58a4f0306 0x7c0a880ed00e6 0x60e00f89d302a3))) (q (q (w 0x26c0c184610df9 0x330a0a8c01f02a2 0x1ac4076809b095a 0xc1c00f81510ab2) (w 0xb3e2ef88688307 0xb3c26e89e9125d 0x7c2ac86b10306 0x26c0a885c91312)) (q (w 0x1ac467241838a9e 0x14b400f81510ab2 0x167a0c1c09b0306 0x1b1c31782030392) (w 0x82c0c884f50036 0x24e4260850f0926 0xc1c0768129030e 0x113c28a83110602))))))) (q (q (q (q (q (w 0x238459284610192 0x1ac423d809b0306 0x1cc00f81510ab2 0x127c37986d880e7) (w 0x2f34592830700e6 0x5440c188e1089e 0x1ce00f809b01da 0x23c04dc2670fbd)) (q (w 0x1cc00f8c01080a 0x3743ef401f8bc6 0x23e29789e080e7 0x32629688830591) (w 0x2ffc3f988fb0f99 0x4a61a48a6e81db 0xf720a8c8ff0b8d 0x7a42e441838726))) (q (q (w 0x61e297897b175a 0x12c2167c93b0f3d 0x10f43e042d185a2 0xc6652c83dc85eb) (w 0x107a1a3cb770e11 0xca4218438f861a 0xff64ed879e8733 0x4d2206c4390911)) (q (w 0x25f43cf445d8196 0x17542a28a4488f7 0x59446f447d8a22 0x12c60438b90891f) (w 0xdb41b7831d140d 0x12be257816e89bb 0x107a272c37b0919 0x165c29a45158876)))) (q (q (q (w 0x5ac29b4519831a 0x14ce12e84d682d7 0xdba29ac6770e31 0xff225fc4bf1146) (w 0x2d442dc43fd8622 0xcf619e83168a7b 0x19722cfc5350df5 0x23722ddc37906ea)) (q (w 0x14522efc5d7088e 0x7c44545158212 0x335a33ec28d0c37 0x2adc38c4681861a) (w 0x14f2342c2d30d07 0x86c536453d851e 0x12da347c2b5042e 0x2192348c4990336))) (q (q (w 0xe4c09846a5892a 0x11ec27d41318d42 0x1ab613487fa88f7 0x2832358c4330a79) (w 0x1e8a2e0c1f70b82 0x84c10146bf846a 0x1b0600f8a428407 0x21ea357c5230d5d)) (q (w 0x2ea2361cb4714d2 0x154c398850f0d62 0x21f4478820b0422 0x1fe400d865f0d86) (w 0xf042c146b1803e 0x1bfc147853d0b6a 0x1ba454485838a8a 0x83410782630c2a))))) (q (q (q (q (w 0x1e9442e88f10416 0x1fe43f0801b0cbe 0x1b0e43e8b47003e 0x14c25180c90c71) (w 0x128c5cc890c8193 0x6c2c280c909b2 0x22f45a3887b0d86 0x2d1c43d86c309b2)) (q (w 0x293c0c38ca08193 0x82c37e89668d8b 0x7243818a430866 0x219c0cc86c510de) (w 0x197c2c280c90942 0x214400f87f90fc2 0x2d1c43d86c30d62 0x297442840c98036))) (q (q (w 0x21f400f84af0b0b 0x197c06488751466 0x1d52358c01b0ff2 0x1f8435886c384ce) (w 0x17de2fb8a7e8d63 0x149c361cb410d85 0x21f45a3887b0fc2 0x197c06488751466)) (q (w 0x1612363c01b0ff2 0x7c3f086c308c2 0x28cc43e8b4710f6 0x1fe432f80c910ea) (w 0x2bbc10a45858036 0x191c32586711276 0x1ac45f8837f17b6 0x170c2e485a9050e)))) (q (q (q (w 0x21ec00f86c70b0a 0x21d4519887d168e 0x6c3fc865f0192 0x7a4282421586ae) (w 0x14c410437f8b92 0x21f45a3887b042a 0x197c06488751466 0x1722029c01b0ff2)) (q (w 0x40c09c89b903f2 0xa140ae84e11586 0x14643aa84bd163a 0x17ec133819104ba) (w 0x17445218777050e 0x21bc0e488c714a2 0x7c3f080530946 0x21f41098b4710f6))) (w 0x197c06488751466 0x29c01b0ff2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14647012050793696149510),(4,98967590600839),(6,98967590600871),(7,8966099522201434030248),(8,657604719695413264),(13,46),(15,129),(19,127008760782983),(20,8670987641972084301962),(23,127558852821160),(37,27808651491857247890653210),(38,13892804747),(41,16242237554),(46,16616688715103144019930474951534026758),(47,13651113095330943262770),(52,76472675437228434505547921),(55,38689205310399632244293664),(57,1080925489058750487),(66,127007485730951),(71,1139543211641249949),(73,1121528813870399654),(77,16107044889),(82,1427404240209083502869363181041787187656671264),(87,6368958896100940945218756199923752),(90,544757697290793403921059741836),(94,116009685147786),(97,14161445043),(99,1139547610627768547),(100,16242319474),(118,91282533493029285021474830),(121,117657945956491),(124,995415378242396298),(125,48362678168397189192204428),(126,75262126214058377735159947),(135,163425615864559321056148537350),(140,2031674),(141,986399382491603083),(147,1094496220117393614),(148,121509928083591),(151,66799055198962212339302536),(152,4243165518152533098566),(158,118211594018951),(159,1080927140004159539),(160,120410952876179),(161,11585118260682304167978),(168,1139544860841803964),(181,15100780697),(182,123708816728209),(183,123709823328401),(188,91819019944070),(189,94018043199622),(190,9187532517478630023372),(191,124804368777350),(192,14905419600110310195234),(193,12618090910408099020822),(194,95117554827398),(195,9335137998015013953709),(199,194621209362531),(206,10846928735012546469894),(207,411078048925814595148352666896638757109794),(209,11275657350),(210,15436415143),(213,59822521210098784730603259450071048264),(218,109962371203209),(219,127008761233542),(222,128103306305670),(229,9335169527061703041229),(231,2150183021712667094620374800023562),(232,747805852612901954708832616486),(233,11544125578),(234,15704883371),(242,128452353101016640017219596),(246,130304208887976),(249,136905372786861),(250,623988277693590458920372224148),(257,1360149213027319846),(268,15089945614031377539106),(270,8892109854235006476430),(285,11289668611578937106450),(286,282280554095039643588122443794),(288,12081062034),(289,16241819827),(290,16241811602),(294,297140974715081604424039538722),(298,139102986346675),(300,9335115471768056594588),(301,139102919409821),(318,13893181575),(329,981868841540862042),(330,960671695881713977011655163933),(333,2535548817784198423396314847182882),(337,2515266397298923014271456770277404),(341,76171255918323485374070989),(351,8855419053355559501905),(352,14794739153262386675778),(359,3022976),(360,13208337187768711700553),(365,21270163250965454835942612282781483040),(366,14020088512500852293692),(369,1040455773166624902),(373,118211392708743),(374,8929282597998270988423),(377,8486470663288824971407),(378,8965694149300729634845),(383,1080987066341130273),(386,1089992620221554834),(389,118207634554904),(395,12175256455500821782538),(396,1932092074401251350),(397,1080990361922691111),(403,1121530463943221474),(410,599233709292125307270466224332),(414,12175256457150223441930),(415,1504253408134668358),(419,576524531696025650),(422,76473708765686172778922184),(425,14647165200672710262850),(429,64640729236572871077548868048787881999),(431,1504246261309063238),(432,1504246261309063182),(433,1504246261309030414),(434,1504245711217672206),(447,9335115480016877224109),(448,124524082295749764014538784),(455,1558357077675171866),(460,1058466323049865370),(461,916177787583101432530488442964),(462,53199119357155448965939336),(479,1062978718233100426),(482,995415378779332754),(487,133605831188693),(491,188022327492678),(492,188022327492630),(493,188022327394326),(494,1540278906820018198),(496,1085466478122246202),(497,503638508511097500995821946896978467684418),(510,4722852930459380867114),(516,38689795660256484878843936),(518,12987084357369814802464),(525,1558296054712647754),(526,1558296054712647706),(527,1558296054712582170),(528,1558295504352788506),(530,133055739748507),(531,2089335797133173826439968242941962),(533,8117553796212875042955),(548,2515266406971510306941989988876316),(552,123709756276893),(553,9335169527061702738093),(554,121510733349021),(558,66496823744058005826723980),(559,123709890822301),(561,136904298463389),(566,576511335945879578),(567,68725987049504),(568,1585329197751205905),(569,9298172442926029996188),(571,16912449657),(572,12987070831177098764368),(573,576519582752784426),(574,563013732679901244),(575,57491443542417847953778846112267059206),(576,13577884615420161097782),(579,1585337444088905808),(580,1585337444088905760),(581,12987084341976316379168),(582,1585337444088807456),(583,16980385945),(587,194620672491619),(588,194621209395299),(589,68725987041312),(591,15705358563),(592,16242229475),(593,16242262243),(599,139103321661585),(600,129207314800785),(607,8560329705973861630129),(609,1094503917571063974),(614,1139543211507310793),(615,2454431560583041301546289728946210),(616,827016490425324027076103684110),(617,13282160193960348811304),(618,36271648864101102147436578),(619,891425031574052344718489354278),(622,1040451924674601102),(626,12987084350772744937504),(627,1540294300586926102),(629,1117025214578606280),(630,1117024664621220021),(632,63145347830456800377835441619514777626),(645,1062978719843696715),(650,12765583798203610259485),(652,9335174029561348718773),(653,277331515939561726010775109666),(654,2515288693821595256373964144181282),(655,13429788193594314162220),(658,132506923385005),(661,1058470171004977307),(664,1121528812594897041),(665,7302553858654636807933865796984872),(666,2744448),(667,123705796829337),(670,576529479028670523),(674,3383424),(680,1121528814205984944),(683,1085497268139040913),(687,7708172398800220013494626989596701),(700,9150666051479267893455),(701,549957784193497929607120731413282958934050),(703,10201022519),(704,1843415),(705,921066079466777105720622407732),(707,13724936103172250435636),(713,1139547611231781084),(716,626472622208528145703354466485),(717,136903626539063),(718,1080977169931051089),(719,38689574294820702671994959),(720,9298276039463032750258),(727,7600743167640612773912),(729,9335169526511544615112),(733,123314603015258981840576578),(736,130307833176253),(741,1139544860908814445),(743,85772108693537),(744,3539072),(745,136355549028477),(750,66526963794000),(751,563003285104230429),(755,14351864145614343323654),(756,113809588076679),(757,14499438098204019736582),(758,14315123789751604543522),(759,14942159955973048975366),(760,15089733908562725388294),(761,15089887040847405711394),(762,3449143),(763,11843318661459563110447),(764,2842939),(765,3547451),(766,2434178864865653283477311055216692),(767,3186959),(769,3318031),(770,123708682862752),(771,3186967),(772,3186971),(774,3318043),(776,14499591230488700059682),(777,14647165183078376472610),(778,14794739135668052885538),(779,136354475983053),(780,3187043),(781,4026925088),(782,3186983),(783,3186987),(784,1612416766616059942),(785,3187015),(786,38687840053155602192662542),(787,8634058074443668545626),(788,12618036865013211848726),(789,4722830383870988599310),(790,1035951066040360999),(791,3547439),(792,720662262109593742),(794,616566985867709923647262515232),(795,3547447),(796,136905372827879),(797,1035913684591624253),(798,1049465171377447046),(800,139104932864221),(801,8855121755855695503393),(802,1035908187906162790),(804,136905372827817),(807,3547457),(808,576493741612089370),(809,19109680895795185690677187267669344262),(810,3318091),(811,13893189777),(812,14942313105852063088706),(813,9335146996416699236506),(814,15052993570294320398402),(815,16241279009),(817,139104932864160),(818,129207784521866),(819,1080944184179867760),(820,3187019),(821,12212194965348715659298),(822,5756041752418271895585),(823,1753174),(825,1139544312226742453),(826,3481935),(827,3514703),(828,3187027),(830,32438814507037),(831,1135039612953886923),(832,129758143275051),(833,70374583222294),(834,576517382991372310),(835,1117020815726657748),(836,118211594223783),(837,1116972981198831736),(838,119861130453138),(839,7870367246532081557994390608412689),(840,886472062269703258505560317959),(841,3514715),(842,1053965468308422689),(843,1053922586415644778),(845,1855549573440340000),(847,576493741612023834),(848,1540294300586926150),(850,8855473046524315656291),(853,13892935819),(854,16643473463),(855,75264524660117768534352077),(862,68722698223645),(863,4722884429266077171738),(864,26391433527334),(866,139104396075234),(874,1085495068377907400),(875,963152109616575732607795412998),(877,76473561110659443088392348),(878,3416435),(887,8855364982674320793692),(890,3449209),(891,85772107989025),(892,9298280541963685626060),(894,1139547611097432269),(896,74962367014719950362837190),(897,70375254491168),(898,3440768),(899,8707921672962785788108),(900,3408000),(901,13892722759),(902,1058472370632253645),(903,1139544312227045589),(904,1062978718568890507),(905,2150183023526277184971203076702218),(908,3506304),(909,4612122917622981722144),(913,1008919575892967457),(914,73451135930705171090948302),(918,1053965467771551777),(925,684627416971264024),(942,123708816752797),(943,86322065752118),(948,11142099159290017587238),(958,118207299010694),(959,103915862712458),(961,80273610948662),(963,80273610948666),(965,927821796849270862),(966,1139544311153205436),(967,111829918476942290041921591),(969,981864992377716826),(971,1008886590141939808),(973,2031768),(975,3473536),(977,576493191252230170),(981,563012083009585200),(983,1134987379708313724),(985,1013431425951047734),(987,114852675792881974466011165),(988,16980385949),(989,8855139785649448001595),(990,29922832695026112912244742),(991,16175169585),(993,14315123789751940145186),(994,13429788193594314203180),(995,4722884447410435317786),(996,436899195593818141),(997,14905419600110645796898),(1001,16711950493),(1013,16175046832),(1030,12765664862997775466522),(1033,139104932864153),(1043,139104932864033),(1046,108208195993507317894889510),(1047,1040451924875927757),(1088,60486364449180741083376461566812971040),(1089,1121523315976560841),(1090,12322934001327489499206),(1092,196819561537571),(1093,70372771102752),(1094,1094503917638443206),(1095,14430077081),(1096,103375628089504463476916294),(1097,11585037196439035723823),(1098,103375185313601849316196424),(1099,4722884453457749270607),(1100,98967590600758),(1101,70375254392864),(1102,123155504037921),(1103,3481959),(1104,4722884455657577693222),(1105,11879637135),(1106,16309305557),(1107,133606435250389),(1108,11142297321521979711530),(1109,8855419025868775497821),(1110,68723436568618),(1111,1080949679992578107),(1112,9298240006267967611082),(1113,136905372827849),(1114,11142315338119512449038),(1115,4722780864068108902429),(1116,139104596893867),(1117,38687840102695747849551898),(1118,139104396075240),(1119,1139547611231568050),(1120,576524531696156754),(1121,123709890470041),(1122,3514721),(1124,133605830647955),(1125,255041945181199821217651351566),(1127,3416379),(1131,86322065752122),(1132,2535581007851665260734022372622370),(1133,127008023109834),(1134,576514084792041504),(1135,139103321718937),(1136,139103322218696),(1137,1139531116141191322),(1138,3481903),(1139,986406529988247702),(1140,73450914556265487358607560),(1141,1139547611231772898),(1142,129207784546474),(1143,13893189647),(1144,68723436552224),(1145,139103322202272),(1146,3449175),(1147,120960977551507),(1148,66528239034471),(1149,4722830383871055749134),(1151,139103053766856),(1152,9298276039463033012434),(1153,3416445),(1154,16644833376),(1155,14315123807345938333762),(1156,4169401053257889218574),(1157,1139547611231699122),(1158,1044962122311319758),(1159,1094504467595583658),(1160,2892111),(1161,3416411),(1163,1121528814138884321),(1165,133055538421906),(1166,132506252083360),(1167,139104395829424),(1169,14832722120),(1171,138548934582331),(1172,100953939941839588544659470),(1173,126454307012669),(1174,133051376877629),(1176,1139547611231387805),(1177,9334975834338937225364),(1178,16174620839),(1179,1441220604195110944),(1180,16174882992),(1181,3481969),(1182,1135030266030686301),(1183,129206173802669),(1184,1914089222441812010),(1185,94905289007702009469853725),(1186,120410080493651),(1187,3449203),(1188,118211392684167),(1189,1035947767102824487),(1191,2028404386284037923462673126735878),(1192,1121528814138876129),(1193,2170465435547780508135207559380998),(1194,78620316352528),(1195,11142315338119445266446),(1196,136355146186807),(1197,1058469622188712090),(1198,1008926723457204320),(1199,1630433364417462346),(1200,16644243511),(1201,136355146301483),(1202,16644784218),(1203,132505379897520),(1204,11806479189566281744401),(1206,14020592919508079575100),(1207,827020116169976890161529176111),(1209,13208332681418425950255),(1210,1058466322848465038),(1211,71032730812578762820239498),(1212,563016481593065532),(1213,1139543212648317098),(1214,3481963),(1215,139102985822269),(1217,13651108582383788974135),(1218,1139531116342493384),(1220,139104060407989),(1221,11585073225236054728730),(1222,109411771653779054783848495),(1223,3416427),(1224,12322934001327489499150),(1225,307042983687456028022492430370),(1226,139102985756733),(1227,13577312604388730871855),(1228,4722848401019082522671),(1229,132506990731465),(1230,1139547611231641815),(1231,13577312604388730871887),(1232,66526963695648),(1233,1139544861982433437),(1234,1139544861915750605),(1235,104576695564622343550132250),(1236,16107307057),(1237,131951059410991),(1238,14020088508102268911676),(1239,127007486189710),(1240,1058462474557808840),(1241,8966104026352293486731),(1242,13577366650333239574576),(1243,3449191),(1245,968390482010407111),(1246,123709890977992),(1247,7342524800849396482188),(1248,14832730312),(1249,1950088878576943126),(1250,120410617782426),(1252,15101255884),(1253,76171292834334579537576138),(1254,15101296797),(1255,98967590600762),(1256,213862662881379),(1257,16711950540),(1258,14228750535),(1262,1094503917638443174),(1263,16712106089),(1265,16980476117),(1266,8966176092743230144716),(1267,100949475365906288218857546),(1268,139104395698349),(1269,1085496717980852429),(1270,117661570228358),(1271,34156139337732942140399648),(1272,129207314800841),(1273,1094498968963555482),(1274,129207314800838),(1275,118211594494102),(1276,644076875631173686),(1277,8671005660219757420744),(1278,16617317566374386972368890591663177734),(1279,28455182449),(1280,132506654941360),(1281,4722848418613416312911),(1282,563003285842837578),(1284,139104597278893),(1285,8634067138824709456076),(1287,1094503917168582871),(1288,2596457948433337581060219975884860),(1289,13356005721448725102666),(1290,136905372786864),(1292,15101165721),(1293,1121525513724305550),(1294,1135039612953886941),(1295,1135030266232520905),(1297,1040449725517127830),(1298,1035948325181448397),(1299,9335137998565105172637),(1300,1139539913509396685),(1301,1139539913509298381),(1302,13893157009),(1303,563012083009732650),(1304,15034146912),(1305,563012079788089376),(1306,4722803382066648186909),(1307,12987052816778052313120),(1308,1085495069049110695),(1309,8966135553199758000274),(1310,4722884455657577725994),(1311,576529478289981469),(1312,1139531116342476954),(1313,576487143736950822),(1315,120410415939723),(1317,12685041810),(1318,53330273763357),(1319,139104396075212),(1320,62126433886240),(1321,4722911480553876881456),(1322,9335151511563212128460),(1323,122408351372412926619615298),(1324,3514711),(1325,4722884429816101527578),(1326,576522881220599840),(1327,8265109701964690702432),(1328,133605831098514),(1329,576514084724539421),(1330,114852675792886373519163437),(1333,127008023109774),(1335,13893189767),(1336,8486470663288824971398),(1337,15101296793),(1338,145657470096019569166547312004427082432546),(1339,9298280541963685781725),(1340,1139539913106366621),(1342,1035945575932575944),(1343,13577312604388260962351),(1344,12175256455500821782571),(1345,132506923630797),(1346,1089990971020664967),(1350,1094498968963571890),(1354,1094498968963571858),(1355,1044962120431968425),(1356,297137346941367964621597106216),(1357,76473450479738995181469900),(1358,981870487184031777),(1360,8634116677871190270156),(1361,113813011087375),(1362,3367548648892260790728930442054176270729756678),(1363,126458200187082),(1364,76473745650166570851860680),(1365,9335174027361318961352),(1366,1139543212648267957),(1367,9335169527061703000269),(1369,1062978719844114637),(1370,981902926401323098),(1372,119856968712247),(1373,129207314849999),(1374,925745),(1375,931039717589282765553613455432),(1376,129207784562827),(1377,139103053611165),(1379,66496823744058005491163275),(1380,487304290122605574901487157182466651111458),(1381,120960977641619),(1382,1139547061408858332),(1383,130306021105806),(1384,1085494518957547718),(1385,1085494518957662409),(1386,1121525513724305553),(1387,132506990485703),(1388,1094504467595583665),(1389,8929215044004330725581),(1390,16175169737),(1391,76171477315286115515269330),(1393,73450730012249808406995078),(1394,1094504467595583690),(1395,4612095886679368613917),(1396,921139219441970303187357958226),(1397,1044962121573015718),(1398,1139547611365736648),(1400,106390194929469433955590176),(1401,129207382007947),(1402,1058466873409249419),(1403,15772278923),(1404,120960977617053),(1405,120960977182803),(1406,1121528813870399656),(1407,136905372786914),(1408,1139547611231781052),(1409,222108463186019),(1410,1085496717980950733),(1411,7564079388915934544008),(1412,1035891143395270710),(1413,1139544862318362829),(1414,120960977617043),(1415,136904768463029),(1416,50180425894264476946820393908281098274),(1417,2028466291749516073564784185065478),(1418,981868288160776225),(1420,12987016787981905813536),(1421,13577348635934797389872),(1422,127008761258150),(1423,986392234323968155),(1424,1896078671618916402),(1425,73450951463264434129682638),(1426,139104396075209),(1427,8929215044004330766538),(1428,8929282601297611768013),(1429,10215804678950112822160356924273177021203743819307332139276236253135757384),(1430,16644915306),(1431,71946493676244855658828510660783128590),(1432,133606435250377),(1433,15100805213),(1434,12618090917005437362255),(1435,1121529913046376658),(1436,1135039612953878729),(1437,47455983799181518172184717),(1438,129206509478030),(1439,1139547611097555175),(1440,16711778457),(1441,986404330562715795),(1442,15503843463),(1443,16241336434),(1444,127007083511974),(1445,11142189231282564972561),(1446,1414224295265525810),(1447,16712007797),(1449,16711868620),(1450,626464458933601380211784532108),(1451,5608490317826732245016),(1452,1080930438069674038),(1453,132506990256273),(1454,1139539913106604205),(1455,1040455773166624934),(1456,990912328638898323),(1457,13208386729564038815782),(1458,8117288054694178070667),(1459,16644276252),(1460,97318256050320),(1461,129206173646957),(1462,129204025663563),(1463,1139544862318485692),(1465,129207784661199),(1466,1139544860908757149),(1468,92369178402950),(1469,9335174031210750632136),(1470,986399382491603098),(1471,1121516168144322706),(1472,130306826453197),(1473,4722848400468722704410),(1474,13355929156955920621615),(1475,9335169526511544565974),(1476,9150666051479267770541),(1477,65894353330339971014918343),(1478,8892398125847945208020),(1479,1058472920723677391),(1480,129207314800782),(1481,9187564043225576104141),(1482,127008761372879),(1483,136905574195431),(1485,1121530463808995555),(1487,8634058125027981770890),(1488,1139539913106628796),(1489,1080977166776803382),(1490,123709890978007),(1491,84122774093878),(1492,15101296785),(1493,9298276025712023183453),(1495,108202698242195238399959087),(1497,9150666051479267508358),(1498,129758144512172),(1499,8265069165717538734161),(1501,1116991675178483832),(1502,13355924648408021327914),(1503,13651113095330339184727),(1504,124806650757288),(1505,74961665925842512922214550),(1506,1121520016971915467),(1507,1116961434917298230),(1508,18777373921608059924081185396179214370),(1510,139103322218711),(1511,9187564043226314358990),(1512,810742502202212376),(1513,8486484144393913065499),(1514,1035941169227751463),(1515,139104933011688),(1516,8265123242997524987979),(1518,128646484713515),(1520,1008905284121591904),(1522,1630433370859986986),(1524,1117019159478525991),(1525,1094495120403939478),(1528,11806492730052850343968),(1529,11437247068317056942099),(1530,1121528814138876109),(1532,7564011834922329391252),(1533,41875225666782005104206695762565955729),(1534,132506654679185),(1537,12081062027),(1539,1067448230181216398),(1540,1058466873409659027),(1541,123315045737123898500644930),(1542,129207314800775),(1544,1139539912234213546),(1545,1085496716705767594),(1546,1085496717511073962),(1547,123705595469969),(1548,12765583798204147130397),(1549,9335137998015349260457),(1550,139104395591853),(1551,1094495670428688586),(1552,921139219441970303187357696050),(1553,136905372541104),(1554,1139547611231649980),(1556,963137300016976988774896648198),(1557,891353100192605840606174502952),(1558,1121528814138876057),(1559,247607957310063223079140941863),(1560,139104396075184),(1561,4125806661722910743014263376384913609589063714),(1562,503638508511097502809358322314260792049698),(1563,276895553528408424749099114658437788653784442771726370),(1564,1139547611231772903),(1565,9187527986388124172342),(1566,108202661326189092844003375),(1567,1121528813870096557),(1568,9187577550176570228888),(1569,136905372278929),(1571,76473745663672971553325268),(1572,1044962122311016615),(1573,1085466478256726161),(1574,38688541083473598684069905),(1575,16644177936),(1576,96723215802819613026541600),(1577,9298140877039728304144),(1579,123314123386407213708361757),(1581,8043708243427744768027),(1582,1059715361468388210511072935951),(1583,66498483964537087903039633),(1584,6678442016945168629896),(1585,76472675473257231524511897),(1586,6235751686022261489800),(1587,9335174031210683146397),(1589,85771571437601),(1591,13208332681419566997542),(1593,16644685902),(1594,136905574113449),(1595,1139514620849135674),(1596,1139540462795194525),(1597,1080962878159519856),(1599,111829881506892948957519927),(1602,9298212975316300472413),(1603,122407096840672632358789126),(1604,1139547611097522381),(1605,98967926169768),(1606,128105185681579),(1607,108203104088588605979025455),(1609,1117021358501781547),(1610,8855473044873370263623),(1611,1080992560945946667),(1613,76473745668175471400419480),(1614,1080947480969617441),(1615,1058470171944542346),(1616,1139543212648317100),(1617,1117015866649149592),(1618,1135035757279698987),(1619,8670987639219748421766),(1625,83569393745953),(1626,129206508986507),(1627,5792966772361025167496),(1628,56825306493165181198278796),(1629,1139531116342124698),(1630,7416311777693990502540),(1632,123616354679162591376637986),(1633,9335169526511208923336),(1634,9335169527061703123170),(1635,1139543212648317117),(1636,1139543211708489904),(1640,123709756604576),(1641,94909974701381909530165295),(1642,8929291605748087439565),(1644,8634116679520659103951),(1646,1053967121267179658),(1647,138542559215645),(1648,981863890114265121),(1649,16644841633),(1651,136904298946720),(1652,34156139382759041467277326),(1656,16711950422)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2398284 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fe443781c91485 0x2e845a0875483f3 0x21ec528828704ce 0x197c519887d168e) (w 0x219c0cc81f90ff2 0x21d410987e100a6 0x85600d801f0192 0x116c286838f1085)) (q (w 0x24b434981bf04f6 0x10cc52887191486 0x219c0cc81f9042a 0x84c43e80530942) (w 0x7c06488751466 0x197c00d87e10ff2 0x3262fb8bf080a7 0x27020fcc2130a95))) (q (q (w 0x306a10ac1010612 0x4ac097438f8416 0x16ac2ca89d48257 0x16161bd87aa825f) (w 0x60a2fbc2131369 0x17c3b9418385a6 0x192e00f871880bf 0x21e22d7c1590b5d)) (q (w 0x2edc427465f8426 0x18c050459d8b3a 0x135617e84d480c7 0x2b6a338c38907ad) (w 0x16540a846b188ae 0xe7c5204151858a 0xb4c338439f858a 0x19c61098c968b2b)))) (q (q (q (w 0x2aba361c5890ad9 0x178c5f846c788ae 0x1b360af8b648bc7 0x1392206c5d70819) (w 0xd3c66a44e58bc2 0xe062f083808da3 0x1022155ca290555 0x175450844098bc2)) (q (w 0x73e0b981ce8bab 0x28fa064c5e50191 0x176c52945d78bae 0x194e15d86528bb7) (w 0x220236cc16916a9 0x7c37741dd83ba 0x1b860aa8a628dbf 0x14f215ac01f0569))) (q (q (w 0x178452e453d8bb2 0x17862f286e08bb3 0x1b862e3834f1601 0x1fba14bc29714c9) (w 0x14e438346e39966 0x154c646854e8dcf 0x4da377c8ed0a46 0x300c0e941f583ea)) (q (w 0x1bee13488768de7 0x1bbc54d47318fbe 0x1dde2ec88768eab 0x1e9661281f70b25) (w 0x20923d3c0e7196d 0x39c06247c18872 0x249c66f876281cf 0x1fe62c88b748fc3))))) (q (q (q (q (w 0xf5a3e0c7c11029 0xc14218482185a6 0x188c35a4305885e 0x7b428646b5912a) (w 0x181432b41ed8a06 0xcac08d450d88e6 0xc3416581308c0b 0x207a098c36d06de)) (q (w 0xf2c36a4657992a 0x20a656182a88dab 0x121a419c923127d 0x1d3a321c4890c86) (w 0x20841ec87db01ba 0x1db40a98728906b 0xcbc4d9483798d6 0x21461bd87f69087))) (q (q (w 0xc9a324c5230c91 0x21be0f688678b1a 0x30606080bf117d 0x1f7c3ed8b1b0fc5) (w 0x21ee4d4888a90eb 0x122424683771815 0x1140ec81ce90fb 0x17220e7c28104fe)) (q (w 0x220656182c90a5a 0x1b520b6c16d1391 0x17e44c5488789b2 0x222e00f8a028bf3) (w 0x1f1a463c01f0e11 0x7c45b47c7803e 0x23361888360916f 0x2382468c52f1335)))) (q (q (q (w 0xa343b348d389be 0x23f60e4869e91ab 0x233c4c5897f0f1d 0x84c2a4478f8dba) (w 0x208c3bb8852922b 0x1ccc25788528eef 0x53c0a981550eae 0x424146869e9233)) (q (w 0x214c0ad87329243 0x249e0038ae2924b 0x9943e187690bd9 0x1e4315476984c6) (w 0x37c5f9492d838e 0xdfe294837e925f 0xb22357c2c70d5d 0x1274464494d9846))) (q (q (w 0x119e233878c92d7 0x115c1a488db024d 0x49a3c6c52d0b92 0xeac34449719542) (w 0x2f042c885c712e2 0x2b4c46884c1126a 0xb2452782e509b6 0x97452142e58f1a)) (q (w 0xa3c0e489990b23 0x16462c888ac8d13 0x1cde39b81550e95 0x1fca3c6c14f0ed9) (w 0x1f72468c7f5092a 0x72445449719612 0x2aec4f882c892ff 0x261e22f89cc9303)))))) (q (q (q (q (q (w 0x30f24d9c67706c9 0x18ac38284f3136e 0x13ce169853506ca 0x26f209ec3ab0279) (w 0x2acc54d45358806 0x6cc57e49b58a42 0x1a7a0d9c0930aa2 0x31022a8c651185e)) (q (w 0x26e62c48b4113a6 0x27064538b310591 0x271e04180e90295 0x18406a82570271) (w 0xb3c2a540d58016 0x78c335831684af 0x20aa167c4a90682 0x129441d885d177e))) (q (q (w 0x1624370466b8956 0x20ae18f86648dc3 0x1fbc4278a3310a9 0x2756456887890bb) (w 0x4e2012c0250bd1 0x1b603681fb069e 0x10220fdc93f077d 0xcb438844098426)) (q (w 0x1943558058865b 0x136040804d0642 0x23c446e85410a79 0x45403f814a80cb) (w 0xc860438a6a8103 0x17a60db83e514c1 0x360068bc10125 0xda466c8b311245)))) (q (q (q (w 0x74a049c12705d2 0xba6609831f0a4a 0x5fc1d780ef1445 0x1496535808b0112) (w 0x199a040c15f0101 0xf9a355c7af1466 0x15b42b884b90176 0x160a388c5a90973)) (q (w 0x22b410c855d0dda 0x25f4288814309ee 0x11f42e885fb13fe 0x17f42a34583851e) (w 0x13dc45685830aba 0x27fc4be893b0286 0x11f41e085d10bf6 0x144429e8343051e))) (q (q (w 0x13dc17e8a7489ef 0x1eac2a382650686 0x11f41e089ff1276 0x2af4288853d051e) (w 0x174c42f880f0f52 0x13de3fd88710a76 0x17ec27b89630285 0x1fec29d85d30ba2)) (q (w 0x15762018cd089ef 0x226c21a83770cb9 0x1c644628af10e06 0x174e1a2851c8b07) (w 0xd7a2efc37b0bbd 0x6ec54b45fd8826 0x8c41c885688377 0x1b2436585e706a6))))) (q (q (q (q (w 0x6bc29f851f1326 0xbec021801903c2 0x18bc5b182091486 0x1b743cf889f0ba2) (w 0x125423d83410e12 0x8c61f8879a835f 0x11f217dc29912f1 0x1bac57443538aee)) (q (w 0xf1e1e38a548723 0x7e2261c4c300a5 0x1d5c26c87530b5e 0x7e626084c504d2) (w 0x151434286d30e9e 0x7e62f281f88a3f 0x14fe34f82b11485 0x15de21a8437120d))) (q (q (w 0x2c4a2fec5fd090d 0xd6c1b283110d22 0xdcc24289070c32 0x231444f85fd06ee) (w 0xe4c325879f0d26 0x192c33b82d30716 0x1d343a187390e7a 0x14a1adc74b0bca)) (q (w 0xddc2428a6108fe 0xb2c25b85fd0926 0x1cfc08183e70332 0x1c07880830296) (w 0xe240a6874d0e72 0x1da405985e68717 0x35c0cc892d04c2 0x1ce453886e30e7e)))) (q (q (q (w 0xd5c1c4874d0e86 0x174431b862f095a 0x1d1c1c5874b0bca 0x2314349867706b6) (w 0x22743cf889f0c96 0x1d621adc74b0bca 0x190c618850912da 0x82c15881bf0ea2)) (q (w 0x82418683110826 0x66c16b8365040e 0x18bc37f835b00f6 0x17442a28677118a) (w 0x1cf43a585e50c96 0x35606a86cc85af 0x18403f814d137d 0x2de21adc737113a))) (q (q (w 0xd6c04f80a10376 0x1d3c002807f00c2 0x53444e873705ae 0xac420c86508377) (w 0x174433b8b2f06ca 0x19921adc2350c96 0xc341888751093a 0xe2e325867706ca)) (q (w 0x52c038835b00a6 0xbbc39d80a70226 0x6ec18583e70596 0x1ce4371873d0e7e) (w 0x1cdc2f2874d0e86 0x1d3c1c4814d0e96 0x3cc04041bb85ae 0x1e44fe85fc81e7))))))) (q (q (q (q (q (q (w 0x1d3439c838b00f6 0x151434c839300a6 0x1cf42f287190cee 0x1da46148a4286b7) (w 0xb540fc81910566 0x1b8c39e835b0596 0xd5c3a687430e72 0x18bc16b874f072a)) (q (w 0x1cfc2a286d30ba2 0x6ec07985e50e8e 0x6ee44e874b0e6e 0x43459782b10d3d) (w 0x121a158c079038e 0x179c2bb841b06b2 0xf641eb801d059a 0xac434c8a590d26))) (q (q (w 0x17942e885450e32 0x280c24288cc8563 0x84c3a98c310ea2 0x1ce42e88b2f0416) (w 0xb562f2874d0e86 0xb5216bc6e100a5 0x52c03887190cee 0x1cec05382b116ae)) (q (w 0x5343a687430e72 0x147c3a342d58bca 0x35c185802d0056 0x179416a80830296) (w 0x53439e83570e7e 0x2b0c1fa8960805b 0x184079813905ab 0xb60a6873f005a)))) (q (q (q (w 0x143c2908a7f0ea5 0xc443a885c90e7a 0x1b4c34984330842 0x17942a2871908da) (w 0xd1a016c02d0206 0x14c2ba835b846a 0x143c3cd85930b86 0x17942a286d314fe)) (q (w 0x14844c687508717 0x1d4c11185530a1e 0x1e7c4be873f0716 0x2f4439f82d50bca) (w 0x194216ac2a7054a 0x1d1c15882330216 0x1d0c39c873d05aa 0xa1c39f85e50e9a))) (q (q (w 0x1cdc0dd86e3005a 0x146a016c89d0e96 0x50c109820d041e 0x143c28481bf0b22) (w 0x17ec186830f0ea2 0x17445028a030a7a 0x1cf421c85e50e72 0x6ec01687590dc6)) (q (w 0x26fa016c74b0e7e 0xac61b781bb80d6 0xb5616482df1459 0x18418586310e75) (w 0x21c51682eb137e 0xbae24e8b9e85bf 0x1d3c0cc870b096d 0x124c63f805305d6))))) (q (q (q (q (w 0x227c3a280870822 0x1cf438289470f3e 0xc3e475805285d7 0x1d5c60381310a72) (w 0x143c48a8b1b090a 0x25fc0df87510a0a 0x53429d82130406 0x1cfc0cc80870bca)) (q (w 0x143c21c853c8263 0xcdc4bd85050eb2 0x104410e836d03a6 0x35c1ed43378562) (w 0xb2c39d81130296 0x5340438a2d010a 0xcdc3a981310e9e 0xb7c3a380f305d6))) (q (q (w 0x1cfc371873d0562 0x1b4c2e8862f010e 0x1d1438c8a590a8a 0x53444e8737005a) (w 0x1372016c74b0bca 0x1d3c22d8cbb078e 0x84c288897f0eb2 0x4c65c887510a76)) (q (w 0x1cec16484551595 0x153c51680250606 0x13e428781310ea6 0x17443cf862f12fa) (w 0xac437181c9061a 0x2e440a5875106da 0x45c39e85e5010e 0x1cfc079802d0e92)))) (q (q (q (w 0x53444e874b0e6e 0xb4c0fc874e804b 0xe2405e83dd0596 0x258205ec0d70e8a) (w 0x115429e850f1166 0x32ec21687590866 0x1c643698a59017a 0x45c39e85e50a8a)) (q (w 0xacc59740bd8e7e 0x20c39d80a70263 0x174405e814b00e2 0x17943a687430e72) (w 0x53439f81170e7a 0x236417b840a817b 0x2f5c3ac858b087e 0x7e63a587430e72))) (q (q (w 0x7e41c4835b00a5 0x190c2ba8433085a 0x1e6c13282630b56 0x1a6436984c514fe) (w 0x1d2c2f2854504ae 0x16bc3a982130e7e 0x1cf437180bd0ea6 0x3cc0168749022e)) (q (w 0x22743a587370e8e 0x1cea012c0250e8a 0x239c0a583ad0106 0x8d445640bd8616) (w 0x116c02981bf0eb2 0x2bd4421832f00b2 0x1d4c0de855481e7 0x1a241058213013a)))))) (q (q (q (q (q (w 0x2763a880050eb2 0x27422d839f01a9 0x2f403f806101e6 0x45c39e80250dc6) (w 0x1cdc39f802d0e92 0x1d2c0a6889d0bca 0x2765468052804b 0x1242039c0730ea5)) (q (w 0x15cc02940bd979a 0x6f61c9841a81e7 0x3ca0fcc94f04fd 0xac61c484930ac2) (w 0x30ca16fcc490979 0x2c8c02942eb928e 0xd6e219878e866f 0x14a1c5c3010981))) (q (q (w 0x49c2c9439f917e 0xe2e26f838a875b 0x1fda1e3c92700a5 0x1ff43fa87e90b0a) (w 0x95e00f825687bb 0x2d60f881ef0169 0x6b411a8263039d 0xcac22a842a839f)) (q (w 0xcae487805283e3 0x14a1fac49d10cd 0x8fc02943ab8756 0x106e2c68052847f) (w 0x14a215c56f00a5 0x15c4029447f8ada 0x127624e80528983 0x14a251c5590945)))) (q (q (q (w 0x15641dc451f8ad6 0x123600f848c8773 0x14a244c01f0911 0x163c02945618b12) (w 0x15b600f85a68ad7 0x14a1d0c3a100a5 0xea402943a5874a 0xece2ac83b28753)) (q (w 0x14a1dbc559076d 0xebc02943b18762 0x152600f8548875f 0x151a2b7c01f0b71) (w 0x7c2da4547803e 0x122e00f848a8ae3 0x16da243c01f090d 0x15641224573803e))) (q (q (w 0x90e2ac8242848b 0x152a2c2c58b00a5 0x1564250454b803e 0x162600f87028943) (w 0x14a2c5c9f300a5 0x164c029458d9202 0x164638780528b1f 0x14a2c9cadf00a5)) (q (w 0x7c2a245a7911a 0x16be00f8abe8a8b 0x1c122dac01f0ba1 0x7c3cf45b7803e) (w 0x174600f87a28b73 0x157a1e7c3cf00a5 0x2b94029455f803e 0xcd62ac83348bcb))))) (q (q (q (q (w 0x2c9a321c99d00a5 0x156459446918ab2 0x1b8600f88968d9b 0x2b321a6c5590699) (w 0x156455746ed8ab2 0x1c0638080528e07 0x292382c8a700a5 0x7c31240a5803e)) (q (w 0x1c2654a80528c4b 0x226a193c32700a5 0x272c029470f803e 0x196e32d80528e33) (w 0x109239bc9e500a5 0x7c45044258ab2 0x1cf600f88c08e77 0x14a3a1c8a500a5))) (q (q (w 0x168402947479216 0x1d3647480528b43 0x114a3c7c01f11b9 0x2c0402944538ab2) (w 0x1e8e5eb80528f3f 0x14a407ca6100a5 0x7c328484396f6 0x22365f580528ca3)) (q (w 0x2662278c01f09e1 0x30940294897803e 0x228649880529137 0x14a452cad900a5) (w 0x30e402948a79476 0x230600f8a34917f 0x3172466c01f1479 0x7c47d48dd803e)))) (q (q (q (w 0x1a7e00f869e91d3 0x296a475c01f1899 0x7c16d48fb803e 0x16662ac859885b7) (w 0x1eda480ca0f00a5 0x156415547b7803e 0x242e2ac8cc48557 0x1b1a368c5590da1)) (q (w 0x156454246c78ab2 0xbb62ac82ec921f 0x14a037c01f00dd 0x49c02948c99192) (w 0x18ae00f862a824f 0x14a48acc1f00a5 0x7c236492398ce 0x14c00f82f488db))) (q (q (w 0x72e2ac81ca85eb 0x14a493c01f15e1 0x7c076400f801e 0x24c6623805281db) (w 0x1afa361c6c300a5 0x7c62846bf803e 0x26664ee805292db 0x1a12347c01f0d1d)) (q (w 0x7c23d4685803e 0xff600f83fc88f7 0x167a4cec55915b5 0x7c341459f803e) (w 0x1ac62ac86b08d07 0xd1a48dc5591235 0x7c14b4347803e 0x272e59b8052852f)))))))) (q (q (q (q (q (q (q (w 0x14a182c5590609 0x30402947a58f4a 0x1fe63fc80528183 0x21ea433c86700a5) (w 0x7c490487b803e 0x275e00f8b829243 0x14a43ec01f10f9 0x7c496486f90de)) (q (w 0x24e0498052925b 0x14a172c2e500a5 0x2cc4029446788ce 0x26e64dc805293b3) (w 0x154247ec01f11f9 0x25ac0294551803e 0x12e625c805292d7 0x14a4e0c9c100a5))) (q (q (w 0x7c03245258a4a 0x13ce00f84f280cb 0x160a2acc5590cd5 0x17a40294583803e) (w 0x19ae00f86888bd3 0x14a344c71100a5 0x7c45d413d827a 0x6be00f81ae8e23)) (q (w 0x14fa392c72500a5 0x7c2fe453f803e 0x17f63398052803f 0x14a1d6c3ad00a5) (w 0x14d40b7405387ea 0x14d645787f687eb 0x103c1ef83090061 0x13c414140319786)))) (q (q (q (w 0x103e084843d0532 0x10f62dc84951281 0x13c63ee83fd0fa1 0x19ce3fa873b0fe5) (w 0x8bc449824f068d 0x151a457c5b50bf6 0x1daa26ac54909aa 0x2c540a7883908c6)) (q (w 0x1f323b5c749029a 0x22ee3fa87f3191e 0xb24a0c3831791 0x1ba461049db82b2) (w 0x27862ec87e893bb 0x1d4a4f2c7f70fde 0x8d44eb409b8136 0x27f608487c693e7))) (q (q (w 0x24843ef86c70fa9 0x280e3e6828d14a2 0x10f4137820d1325 0x6cc3ed8a4d04e6) (w 0x1f343c0853b0a5a 0x280c25187dd0676 0x1f9400d8bdd02aa 0x238c27287d0940f)) (q (w 0x19343ea8103118a 0x84c2f187c90e22 0xfe439f8a070fbe 0x1d8414681551406) (w 0x6c5ee87e50f9a 0x1f262c087d68e23 0xfc41a647118e22 0x1c0a1a6c2c70586))))) (q (q (q (q (w 0x29442c487df0866 0x231408488dc9407 0x1f7c27289090faa 0x22f43e8830d0646) (w 0x7a42d48c110a12 0x26242e485c30552 0xa340aa8a030a4e 0x162246ec7cd0ec2)) (q (w 0x55446e89098866 0x6c388834d0fae 0x9621a6c7e50ec2 0x96629685c9187e) (w 0x1c465a9888f0f35 0x1d8446ec1550bad 0xd363e48711069a 0x1f7a3e4c2c31945))) (q (q (w 0x17643e84a038bb2 0xbee22382fa940f 0xcd650583c30669 0x15b417c855b07ad) (w 0x15542f984c518ae 0x13e427a820b03b2 0x2614143830d056a 0xb141e683c30b8e)) (q (w 0x192c52c85450de2 0x9c413a85b912fa 0x12fc4b8455b8866 0xc34180893909ea) (w 0x156c34882c90d0e 0x16e4327897d066a 0x143c3ee84a30b6a 0x1f8c30b86ed170e)))) (q (q (q (w 0x19bc3e787810fb2 0x1f542198483069a 0x12fe24687610876 0x220c459897112bd) (w 0x267434882c9061a 0x25c22adc4a30fba 0xc3427a820b142a 0xa1c4c2850f056a)) (q (w 0xb140a883c313c6 0x16e4323897d0ab6 0x26744c087dd0a8a 0x25c40d5455b869a) (w 0x1b444db86390fb6 0x19bc3ec83350b6e 0x1f442d187df069a 0x1a1e37e8a4e8357))) (q (q (w 0xddc32c86b90355 0x1f3c3ec855b0fa2 0x12fc3438441088a 0x10ec3ea848d0fbe) (w 0x186a0d5c4330ec2 0x143c2a085c9050e 0x1a444b8830d09ea 0x14ec55482c51106)) (q (w 0x25f425187dd133a 0xa7430d44458b72 0x9d413889410be6 0x26744c084450fc6) (w 0x13941c187d118ae 0x1e043ec848d0356 0x1104219834d0f9e 0x6ae3b0843b0faa)))))) (q (q (q (q (q (w 0x6ac14ec5450d31 0x1a420d5c76102aa 0x1106163832308ae 0x6ac3b081550b11) (w 0x1116257871c8357 0x12fe0a781530e7e 0x194440680490dad 0xa3408489210d1e)) (q (w 0x192c34985450c8e 0x12bc3f1871d0f9a 0x1f3c3c087d9080a 0x1a84273801d097e) (w 0x1f54337864b14b2 0x1d841a681ab0fae 0x3dc02e81248093 0xa34084826f04e6))) (q (q (w 0x1f3c3c087d90f9a 0x7425f85450c1e 0x1d840d587d70d42 0x139c024873f01b2) (w 0x19bc3ea864b14b2 0x10cc5d44049869a 0x12438e87cd13fa 0x6ac3eb87d50cde)) (q (w 0x1a42024c761069a 0x1cfa02ec4290786 0x1bb413b86d11432 0x1f5c227834d0fc6) (w 0x21ea06cc0490356 0x59c41a828704b2 0x23cc3e885c9029a 0x274c2028bc50da2)))) (q (q (q (w 0x19bc1ea864b14b2 0x1f5c024844f00ba 0x3de06c834d0356 0xa1c38e80910569) (w 0x5340b3835f06ca 0x1b4447987d10b92 0x3dc06c89d3178a 0x151432586470cee)) (q (w 0x124227805d061a 0x2461a681ab0fae 0x1a0c3ed82cb0975 0x170c25186850b52) (w 0x2f1436884410fa2 0x17404880d913a6 0x6ac3eb8049089e 0x862024c34d0cde))) (q (q (w 0x1f343ef867d04de 0xb343ed865d0c72 0x1b444ce87d10d0a 0x1a0c3e787810fb2) (w 0x53c19d83d9071a 0x274c22684050e7e 0x192c52c84e70faa 0x2463b0834d0cde)) (q (w 0x24406cc8dd0fad 0x24602487e50ec2 0x3663f280d90ec1 0x1f6c4b8819d09ad) (w 0x184450a861d0d6e 0x85c13787df0bda 0x82c10f821b0422 0x2ea40a7871d0d7a))))) (q (q (q (q (w 0x1e043ec844d0d9a 0x168c2db89b70ec2 0x1f542af87cc81ef 0x101439f80db01ee) (w 0x1d8404880d913a6 0x192c34985450dfe 0x1243f285b50bf6 0xb72048c34d0cde)) (q (w 0x1e6c0b282a11666 0x1f8c2a286ff0ec2 0x36602487e50122 0x1f943b082fb0f99) (w 0x12604887e30092 0x12602480d90fad 0x584228409182d6 0x36e47a85b681b3))) (q (q (w 0x118c3cd40f789ce 0x24602481610122 0x225424985790cdd 0x198432e83bd0e7a) (w 0xad414586110be6 0x13942a187db0fa2 0x1e043ec87df11f2 0x1a6432387cd0f9e)) (q (w 0xd0c3258a590a8a 0xbf404887d70b12 0x1f8c2d2827504e2 0x197466082b4824b) (w 0x1f7a0cec3831282 0x2443eb85d90aa6 0x11940a787608357 0x85e39f81590fae)))) (q (q (q (w 0x5540a984450fad 0x1f5a10dc2170433 0x86c3b0846502b6 0x271c041812a84b3) (w 0x27c0308ba68543 0x82c45a42cd8296 0x1f7c52787dd1272 0x1ec4166807113f2)) (q (w 0x16d431782a10ebe 0x1f3420387e30bba 0x11943eb84690866 0x96438e8ac30072) (w 0x53410b821b0ec2 0x4065d38100842f 0x27c1668061025a 0x2e9c65b87828437))) (q (q (w 0x86e10d807f0106 0x1d7c0348c631131 0x96610d8033006e 0x1d82150c217029a) (w 0x1f5a10cc2a10432 0x1cfc10b81591752 0x12443eb42198432 0x85c150c14d02b6)) (q (w 0x85210bc2190e3a 0xbd210cc2c707a2 0x1f543f287cd0122 0x85c0a7873f07ea) (w 0x5543eb81530e3a 0x53408042dd8ec2 0x40409682cc8203 0xb740a6809f00c2))))))) (q (q (q (q (q (q (w 0x1fc0418782825b 0x40217dc0cb059b 0x4b417d812d00fe 0xc941aa410185ba) (w 0x32c0fb82c90f06 0x4d409c87d501a6 0x1f940a684330872 0x4d2096c2dd042e)) (q (w 0xb3444680cb024e 0x534143897901d6 0xbee16e82170fca 0xb243c1804f00d9) (w 0x53409980d30196 0xbec30b406d85ba 0x21c09a80d3842a 0x1b416680e50196))) (q (q (w 0x1f5c16e814d025a 0x394069406d8fc6 0x4d421982cd010e 0x1b444c80d11972) (w 0x1d7c3f182dd029a 0xdc019803905ba 0x1b608080950132 0x1f7c288831119d1)) (q (w 0x7dc49f85530fba 0x17942ea87dc81a3 0xecc1c487df09d2 0xfe406287eb069e) (w 0x2c3c12882150432 0x3e43ea80d11132 0x4d4147843308aa 0x1ec43e687d11972)))) (q (q (q (w 0x21c3af80e50196 0x53403682cd00fe 0xe416e82170fca 0x26403880370066) (w 0xb7460b8101012a 0x1d7c07f814a8073 0x40401982dd029a 0xa8438e40398072)) (q (w 0x230c3eb406d8072 0xe438e82dd02b6 0x273416e403980da 0x100401c879a80db) (w 0x1b616e806d08be 0x1cfc03681590fad 0x5ac3cd40398072 0x1e3a036c16108c6))) (q (q (w 0x258c13f40958872 0x3462da85fb04d2 0x34e24188370b11 0x1e943cf81ef1991) (w 0x1de433e87fa81ff 0x82c110883704d2 0x14bc2a9844f08b6 0x4b64f485c88203)) (q (w 0x14bc07f852f0202 0x40629788b281ff 0x9742b2416191fe 0x584297812c83df) (w 0x5864f48452825b 0x6a07fc0ff025a 0x24643bc412d912e 0x85e153845283ef))))) (q (q (q (q (w 0x307210cc07111d1 0x2b7427542a18442 0x14bc22985c90126 0x229c284849e8127) (w 0x13c028899b08a6 0x90409c814b1586 0x14bc0c6811500ce 0x19e1508836809f)) (q (w 0x3fc0498185009e 0x85409b404f829a 0x20dc06581131266 0x24e0a689610542) (w 0x9f4391837d0bb9 0x249404784331586 0x4e64828c4f106e 0x20c019839d0241))) (q (q (w 0x1409c8221138e 0x258407f8093009e 0x1fc031404f829a 0x56c62740938442) (w 0x3a407281850126 0x5344828961009e 0x27a40a6896111be 0x1d8c0aa87ee809f)) (q (w 0x4e627185568127 0x14bc09c8ac3011d 0x8562348b408273 0x19c09c889d011e) (w 0x13e0278827009e 0x19e04781011585 0x21a2080cad715a1 0x85a09cc7fb12fe)))) (q (q (q (w 0x25fc15142a180ce 0x1ccc108826504c6 0x193c3178b5b12da 0x1ea443888690b6a) (w 0x16b400d826910be 0x19c091804f03ae 0x266c44042cd8a5e 0xb34153852f08ce)) (q (w 0x227c2dc42cd8542 0x131417dc4b305bb 0x9a44348be90a9e 0x6c4bd832b0926) (w 0x6341668c311916 0x14bc15080670312 0x1aec2998c2080cf 0x99430a85f30dd2))) (q (q (w 0x1fc43c282a184c6 0x26dc0eb85ad0a76 0x293a166c5b7128e 0x23441664325830e) (w 0x1fcc25083250b46 0xa3447d42cd8232 0xa821a6cbd30ee2 0x6fc41d897b0c4e)) (q (w 0x9fc134810902e6 0x16b429d828d1316 0x17ec11a84a103ae 0x16dc4a389b70b6a) (w 0x3fc03382cd069a 0xf4624a8772873b 0x17142ba832500bd 0xf44150405f8a5e)))))) (q (q (q (q (q (w 0x17c0f4897b04d2 0xd341ce875b0ede 0x8d42db89b7128e 0x16b429d84a1059a) (w 0x17e07f806703ae 0x211207fc52f0c71 0x3fc0b042cd8212 0xb343bc405f80be)) (q (w 0x82c027861a81ff 0x100c4b0404f983a 0x172402f879f11c2 0x586297804f050e) (w 0x88421980d31209 0x19c2e481610aa6 0x14bc02782870f3e 0xc045a4404f80be))) (q (q (w 0x19e184809e80bf 0xe2069c0ef14bd 0x11940b0c02504ce 0x940ac878c8443) (w 0xb344e9879a859b 0x88611082cd08c2 0xc0642581550ee1 0xc9639981530ef1)) (q (w 0x27446480bb1119 0xc8c388409d8e12 0xeac1f382ef093e 0x2ee0788915013a) (w 0x15405d811d0f05 0x1561d58915085a 0x1f5c21980390b11 0x210a02ac055174a)))) (q (q (q (w 0x1e0a05dc521164a 0xb0c537860511ee 0xc7618e804908b2 0x2a9c1868bdd1199) (w 0x26043ee87db0e22 0x1ae42d7434d863a 0x15b417e8659073b 0x1c3c1a1843f0dea)) (q (w 0x1f8c5e385890b6e 0x1f3c3ec84ad15fe 0x1f7c04887d70072 0x26041a683d18946) (w 0x2d843c1434d863a 0x1c3c1c3871d010a 0x12416483c303e2 0x2443eb85890866))) (q (q (w 0x73418b41f18072 0x1f6c4b8843d09ea 0x144420887cd03e2 0x231c4c789810fba) (w 0x10fc1c189070cd2 0xe438785890686 0x1f6404887d706ae 0x2a0427a41cd8f9e)) (q (w 0x1f743ed8971087a 0x241c3ef86690a22 0xb1417b88830df2 0x1f442d687cf0fb2) (w 0x1ec20f8c4a30fba 0x26040f881cd069a 0x263c38783430fa2 0x1f542c4843f118e))))) (q (q (q (q (w 0xe404887d70936 0xad4139829a839b 0x1e043ec8a150416 0x151432380390f9e) (w 0x7c457d883483e3 0x7341bd83770fbe 0x10cc024849b0faa 0x1f5c01c870f0b12)) (q (w 0x19bc2db88f50122 0x7365a0873f16a6 0x20d459a838d0891 0x2f3c3e787d90fb6) (w 0xddc3ef8a4f0946 0x124091835706f6 0x2d041a180910fae 0x7c63f28b530cde))) (q (q (w 0x285426c84a305bd 0x7343f28a4f058b 0x128c4418aa885bf 0x1f5438586a0862f) (w 0x1c7418b83d99302 0x10cc16f87df070e 0x1f443f28b530cde 0x16dc47a81cd03e2)) (q (w 0x2443eb85890e1e 0xf6433742df8072 0x7340f887d116a6 0x162438785b711ea) (w 0xc5e01c80910fae 0x1cf20bec41102f9 0xe421c6c38d0782 0xe3422486590726)))) (q (q (q (w 0xe1c38e831712e2 0x48c3e787d90706 0x1c3c2c483430092 0x251c04887d70072) (w 0x2d4c33785a30b6e 0xb4218bc2df039a 0xe3422482d185fa 0x1f7c527817d12e2)) (q (w 0x1f4416f87db062e 0x19bc0e687e503e2 0x48c3e787d916a6 0x1c3c2c483430092) (w 0x23d404887d70072 0x8ea0bec5b7136e 0x91c1cb84cf052e 0x18cc39e85650ada))) (q (q (w 0xb442248659178e 0x1f643ed8971071a 0x12409187cf0f02 0xe438785890686) (w 0x26dc37a80910fae 0x231c48185b7128e 0xd4a0e6c7dd0fc6 0x196435c85af0536)) (q (w 0x2f1c2b682fd0362 0x1f3c3c087d9087e 0x1f8c1a180910fae 0x8ee1c9889483e3) (w 0x12b43e88aa10cde 0x2e5433742478822 0xa5e25687d10476 0x1f7c29686390e05))))))))) (q (q (q (q (q (q (q (q (w 0x1f94311829706f6 0x1f3c3ec84390aee 0x16dc47a84330946 0x2443eb85890e1e) (w 0x1bf436342978072 0xb441e887e485a3 0x17643ef85890866 0xb7e04887d70072)) (q (w 0x1f6452b8bc70739 0xcd218bc7e30f9e 0x11241dd82c915a6 0x128c16f817d062e) (w 0x1f3c3ec8357095a 0x10cc02481230faa 0x16241a185b70dea 0xe438785d90fbe))) (q (q (w 0x16ba19ac0910fae 0xd4e1e083bd0d6a 0x11244838623048d 0xd0c5ca866f06a6) (w 0x16dc38786f511ea 0x16b452784a30b12 0xe43e787d9095a 0x2443eb80490246)) (q (w 0xc5a123c53b0fa2 0x1f942c485b70dea 0xe4256853b048e 0x91e3f180910fae) (w 0x1f544c081f10fb9 0x16243e884ad0936 0x2443eb80390e1e 0xd4e0be85b70dea)))) (q (q (q (w 0x11241e081250ad9 0x1bd409187cf0fb2 0x1c3c1c183430b6e 0x1f7c3f185890092) (w 0x49601c80910fae 0x4942bb86230475 0x16243e787d90cde 0x1c3c1c185b711ea)) (q (w 0x2443eb87df0072 0xe1c38e83530642 0xe4256870f02fa 0x1f7c3e880910fae) (w 0xa942cc87d4824b 0x2ff433788990d42 0x128c10b871d172a 0x293c17b838505f2))) (q (q (w 0x49447a87e5048e 0x16dc387817d06a6 0x1f5c02480390fa2 0xddc38741258122) (w 0x2443eb8039066a 0xc5c3f24217824a 0x85c37a8377149e 0x16242db870f02fa)) (q (w 0x1f5c01c84ad0822 0x85e29d81250122 0x71411c810b0509 0x1964303818101c6) (w 0x7417c87dd0aee 0x1f7c07b86a1149e 0x9c4447819d0cde 0x1f643cd827704ea))))) (q (q (q (q (w 0x10d438787cf0f02 0x233c2db88f5086e 0x1f8c2a28647118e 0x5f424d87e50f9a) (w 0xe404887d70b12 0x26040e6419d8faa 0x6742088357024a 0x1654216412582fa)) (q (w 0x17643ef82170fb6 0x223c33781250fa2 0x2443eb85890866 0x45c2db88f50072) (w 0x5f43cd819d0092 0x6c412582a2824b 0x29fc2f1840903c6 0x24ec351864f06f6))) (q (q (w 0x161a0bec4e50d3a 0x42c2b38651049e 0x1bac30380e30472 0x7417c8659120e) (w 0x3dc1c986a1086a 0x251c47a870f0b12 0xb7c3ed40e38b6e 0x1f745ee830d119a)) (q (w 0x1ac422086910fa2 0x3d43e680e30faa 0x19bc30b840b0b46 0x1f5c01c87cf0fb2) (w 0xcec16382c30122 0x1243f284690f62 0x2e543e840e3824a 0x124c2088971066a)))) (q (q (q (w 0xef42b184931452 0x1f3c3ec84490782 0x494024833b0246 0x16243f280e30822) (w 0x251c01c80910fae 0xb443ef40f58b6e 0xe438780f50706 0x1f9423480910fae)) (q (w 0x96207ac1250092 0x1f24024846902d2 0x1f7a0cec1250122 0x67438e83870e06) (w 0x2443eb80390e1e 0x676092804908d2 0x10d44a3841307c5 0x16242db847b070a))) (q (q (w 0x1f3c3ec89710e1e 0x24a20d8c7dd0072 0xdf403b848d1222 0x2f740d88b950fa2) (w 0x6c63d880390946 0x231423886490fbd 0xa1c10882b50c9a 0x29e44c485c91132)) (q (w 0x6c423480390a4e 0x168c3f287b10676 0x226411181aa8363 0x23c29685c9054a) (w 0x1f5c01c837b0fbe 0x49402484690122 0x310c15288988357 0x11a4047852d0b92)))))) (q (q (q (q (q (w 0xa5c4b8847a838b 0xc3418f87dd17ba 0x10f20e6c7b1024a 0x143c29387dd17ba) (w 0x73446d83550fb6 0x1f440e287df0706 0x6c438e806b0356 0x38c07a87d5033a)) (q (w 0x1ec43f2804908d2 0x1c3c04887d7024a 0x38e04887d70072 0x19ec1cd849503e1) (w 0x1bd42b682fd0582 0xcec3ec870f0fc6 0x10fc2db89470f9e 0x1f5c24d8bc70b12))) (q (q (w 0x49430b83d30072 0x2c145ac40f58122 0x124c07a87dd092e 0xb04353867b0736) (w 0x251c2b682fd14ae 0x1c3c3ea843f0dea 0xf4c24d85890b6e 0x1f643f18617178e)) (q (w 0x2443eb80390f9e 0x3d607181250676 0x1f54092831d140d 0x1f5c01c80e30936) (w 0xf444b8419d8122 0x1f540928493160a 0x38c04887d70936 0x6ae0ce87df0072)))) (q (q (q (w 0x1f741e88b2b0fb5 0x251c4db80f50b46 0x6ac463898f0b6e 0xb0433d8a570d72) (w 0x6741a687d106ee 0x1c3c24d87d50f62 0xe42c4843f0fb2 0xcec07180910fae)) (q (w 0xd5207ac7cf024a 0x1ac07a83230a46 0xd343e8837d0e3a 0x1f54219819d0fbe) (w 0xe424d85890e1e 0x49404887d70092 0x1afa024c0e30f62 0x9441214091821a))) (q (q (w 0x1f4450187d681c7 0x251c2db40f58072 0x6761458c32824b 0x1f7c29a85f91831) (w 0x27920d5c7f70eea 0x2eac42941b18dc6 0x26b448188c6838b 0x7c6288843c839b)) (q (w 0x152210bc4331631 0x192a10fc387043e 0x5a456342438632 0x91e4d482b482d3) (w 0x2c82127c6930841 0x1e1c24a85b7046a 0x6dc12cc6970c8a 0xa8e21183c4852f))))) (q (q (q (q (w 0x5fc3c182970855 0xe2406b8242852f 0xdbc1f2866f0596 0xee409341498292) (w 0xb4631785b48583 0xb7e16383230d21 0x225c2f382910529 0x27cc11a8107020a)) (q (w 0x26e2082c193032e 0xf04126410788ae 0x93623e81cd0c36 0x2c4c1ac80e107b5) (w 0x12141bb846d083e 0xa46325869314b2 0xae400d81c908f5 0x2d4a14ac7e7057a))) (q (q (w 0x82c61842f79726 0x12744f589c0862f 0xaec15e89828633 0x200c5738764863b) (w 0x2fc1e7858b0276 0x20441648241016e 0x7a40f586ef0b42 0x2ed40df818d009e)) (q (w 0xae419581010366 0xa5440487e7093a 0x2dc29189c0816f 0xc7205bc2951012) (w 0x1f9c05b80bf824a 0x40616e84b6816f 0xaf415b87b50332 0x25ca05bc0b7100e)))) (q (q (q (w 0x1c4a09dc2bd056e 0x59c47941b383b6 0x1c820f4c721100a 0x221403b88051752) (w 0x49c2dc867506ca 0x7ae1ab82b9056e 0x2214408807703d1 0x227c33b89ff06ca)) (q (w 0x1274403813b0d66 0xae415b81eb013a 0x202405b880b0f6a 0x2de3f380bf052a) (w 0xf5a05fc0bf0fcd 0xaec15b85b711ea 0x2dca05bc0b71002 0x12745ca41e9893a))) (q (q (w 0x201c16e813a83d7 0x2dc3ff87b503d6 0x2de14a8809017e 0x36c05b83d71001) (w 0x261205bc2bb056e 0x2fe1d5832913e2 0x2d4a09dc3190e49 0x1f3a14ac5611616)) (q (w 0x22942a940b7816e 0x1c144ec8701171a 0x16a419342b78b4e 0x169c24e82b70573) (w 0x127447689c0856f 0xaf624e880e8577 0x2e2a16ec5271381 0x1c1c161831987be))))))) (q (q (q (q (q (q (w 0x127415b82dd0b22 0xcae17089b0863b 0xc742e4877f01e5 0x179402b832b066e) (w 0xadc24e82dd0b22 0x16a43a642dd8576 0xc6423f859307e2 0xc6616e82b7093a)) (q (w 0x127419587070586 0x12743a185e5056e 0x12740c5802e863b 0x1c1418c432b8482) (w 0xc0c51c87188633 0xadc24e82c3163a 0xaec18e84ff05ba 0xb24560882a856f))) (q (q (w 0x1c1415b8319093a 0xaee4f681b6856f 0xb8a16ec50f07f9 0x83c4c942e3800e) (w 0x16820f0c1e10426 0x28a44e04319893a 0x11dc0e2431d893a 0x24144b2806f0872)) (q (w 0x2c1c5b4855280df 0x1794186806f029a 0x127447687010a46 0x331c2e4406f856e) (w 0xae4380806f0a42 0x6841c483ab0582 0x169c26183e70042 0x276438289c114d6)))) (q (q (q (w 0x127400382ef004e 0xb0c0c38b888043 0x179418f83ad176a 0x127418e89c10a4e) (w 0xebc3a18592804f 0x13b4195406f893a 0x62c5d941878482 0x270416181870b42)) (q (w 0x148c010806f093a 0x5ec02b85e51382 0x2704476802100de 0xf7c407406f893a) (w 0x1274010800b036e 0x68c0c486f2830f 0x1a240798999047e 0x1bc0c3817b075e))) (q (q (w 0x12744e088ed0042 0x178c3984027804e 0xb22037c5450c8e 0x3ce201816f0f66) (w 0xdec24083bb0c5a 0x17cc2ed84c70b76 0x76c13487d90fb6 0x8140b881a917d2)) (q (w 0x16e4472893b040e 0x31cc109806f0496 0x3ca0b7c0b70f36 0xde432c87d70776) (w 0x176c0c0837506f6 0x1f8c3ed81e304ea 0x24ec3c087d910ea 0x1e6c12582130b72))))) (q (q (q (q (w 0x28cc3fd40f3816e 0x1ddc3cd84af10fe 0x1dc62780f304d2 0x3ce639806f02de) (w 0x2dc03d80790bcd 0x3ce079873082df 0x17ca0c3c15f0c61 0x68605b858304e6)) (q (w 0x143c2de89df133d 0x7164da8aac8353 0x5c40bb8c6f0f31 0x7160e28754847f) (w 0x130a139c30715d5 0x86010802b05de 0x2ba015c3f90af1 0x193c2fd82b5035a))) (q (q (w 0x57429a82468573 0x2424216424782c6 0x274c1d8811d109e 0xb061d8811d138a) (w 0xec408e89c513a5 0x213c5a08c9c8657 0xec408e89c50656 0x27d2160c7310582)) (q (w 0x17ec5a642e185c2 0x21e437285090532 0x23fc2b487750da2 0xb842498b7d0592) (w 0xb043fb800b193e 0x47421183a70712 0x13e42d8887885c3 0x1ef43ba804708b6)))) (q (q (q (w 0x77c0c98197020a 0x1b7445a89570ad2 0xd1c45788e512fa 0x27cc44b85b9118e) (w 0x1c4170886d192e 0x29c1c4842306da 0x1fdc11a885b0f42 0x41605b801b0582)) (q (w 0xe642518007036d 0x47421883670582 0x11543dd887883bf 0x10b40ef89af1482) (w 0x21e20efc7f7023a 0x13e428785b10b9a 0xd1c2178575061a 0x25f40ef8389020a))) (q (q (w 0x225c17185b9050e 0x47443684a3192e 0x6c16087f7046a 0xe6446d82e0820b) (w 0x4740828c090652 0x41616087f7046a 0xc6c64f8c970d81 0x1f7c4d581050942)) (q (w 0x77e160801b0016 0x21b4168c2d11169 0x1a942b442e18036 0x1b743ef8235020a) (w 0x1fdc1c4886d118e 0x4160ef84b10582 0x4740828cbb13a9 0x1f7c11a88970a6a)))))) (q (q (q (q (q (w 0x21b4160801b192e 0x1fdc08e81050732 0x10b416f8b42820b 0x4c400d41df88aa) (w 0x2dc0a6814b00e2 0x17bc07082608263 0xab413f81c703fa 0x1c400d8b2f0f96)) (q (w 0x231c46785b50296 0x2dc13185b70bea 0x213c2ce870e85bf 0x1e8416f816302ca) (w 0xfe441842e390b6 0x8d4098873105c6 0x41442d87a1014e 0x39416087f70b6a))) (q (q (w 0x26e04d87df023a 0x213c082c1090355 0x4760ae81650eea 0x2d02082c1050ee9) (w 0x32c06280e317f2 0x213c08283ff0766 0x394398811d080a 0x26c42088310726)) (q (w 0x55424441058fee 0x21e208ec7751156 0x213c0b288df05ea 0x26c4208775023a) (w 0xa40db411d8fee 0xb844748865093a 0x2c00380871352 0x6c03887f70fbe)))) (q (q (q (w 0xaee24e82ba8053 0xb0640f868510c9 0x2ef41658493036d 0xaec4368c9709a2) (w 0x16e433b897d0582 0x213c014881f0c96 0x52c038801b0a6e 0x2104003811d02ba)) (q (w 0x41441880e50136 0x4160a682468053 0x52a014c29d0051 0xb7a08ec163010e) (w 0x191c08287f704be 0x216c3d080a70a8a 0xa43ef883101ca 0x4161fc87308053))) (q (q (w 0x29cc42740298052 0x44c04d84331156 0x2dac3db42478052 0x6fc64b86ff061a) (w 0x210434f8545116e 0x1fdc14c809b0206 0x237c43c82998036 0xa4089877502ca)) (q (w 0x414418429d848e 0x3041c981aa820b 0xa64134887910ee 0x1dd4081809b1082) (w 0xa408287df0226 0xa614e884f048e 0x1d4a060c0ef004d 0x1f7c014810584ce))))) (q (q (q (q (w 0x68613781a08053 0xa0d5c0b712a5 0x2dc2f74003816e 0x9be05b85f0848f) (w 0x241a14cc0b70cb1 0x2dc2f3429d816e 0xb0605b85ea8577 0x29216fc0b711b1)) (q (w 0x2dc21340a5816e 0xb8e05b8a5685c3 0x302a195c0b71549 0x2dc4a74335816e) (w 0xd3605b8c56866f 0x43a1a9c0b7190d 0x2dc16d410f816e 0xd9e05b8b2e85b7))) (q (q (w 0x15421bac0b710f9 0x2dc0d74379816e 0xa6e05b829a835f 0x15da0fcc0b703f1) (w 0x120c4ed40b7816e 0x2d60c680b4870b 0x81211cc23913ad 0x291a1c6c2b504f6)) (q (w 0x302465343918112 0x23dc1c8817f0722 0xe6e1d5842c8733 0xba21cec2111695) (w 0x1572174c523065a 0x114140432d82ca 0xca41cc43a784fe 0x3940c343ad981a)))) (q (q (q (w 0x17ec157827e8767 0x10f21dcc2350b6a 0x26cc32541af835e 0x4fc3ef43bb85a6) (w 0xef634c84e4827f 0x159415d84ab0bd9 0x5cc11a81c1038e 0x7040e383368783)) (q (w 0x16d42fd82810d3e 0x18b44e185b48503 0xf1624e802e866f 0xb4642682d10fdd) (w 0x236046813d024d 0x4f639a815b10a9 0xfcc49282690071 0xf9a1e7c08307f2))) (q (q (w 0x9a449243d19236 0x9021e9c03907f2 0x56c42543d998c2 0x1ac04f43df8e56) (w 0x99442f828087c7 0x4641f2c269055e 0xfe4009801b0072 0x3c41e7814b0206)) (q (w 0x124416643cf829a 0x5340a58425022e 0x20c118889c87e7 0xf441f383cf07e6) (w 0xfce00380f105de 0x4840a6875d1391 0xf9c1d58005000e 0x100e07883f305de)))))))) (q (q (q (q (q (q (w 0x2f642108913118d 0x9434a81591072 0x40c0a389490806 0xeac0138389079e) (w 0xfcc07882ef07ce 0x234248889c828f 0x51c0a580830116 0x3c4002814d07e6)) (q (w 0xfbc668408d879e 0x22741f7c14d028f 0xfce48783cf0106 0x100e37189f30d29) (w 0x140b681470241 0x8c42014121800e 0x52c0818039079e 0x53407883f30036))) (q (q (w 0xf441738986828f 0x173c0788007022e 0xfcc0a583cf113a 0xcca0b6c14d01e2) (w 0xb3408b83d10376 0x51c332816d0242 0x12841f9814b1292 0x3c40038005029a)) (q (w 0x1daa0a3c08d079e 0xf9c01883890842 0x1ac58389bf036a 0xc3419982c3058e) (w 0x192c3498103000a 0x4841e782cd022e 0x3c404189490296 0x15342d5416d829a)))) (q (q (q (w 0x2d400482270836 0x27c0508355006a 0x69201ac06b0f92 0xb24018830918ca) (w 0x234003803516fe 0x4841668117024e 0x5344a4814b079e 0xf9c1e1816d0106)) (q (w 0x1e6a018c0f1028e 0xf8c164403587d6 0x8c1738035016b 0x52c09082cd0062) (w 0xf3c078814d0106 0x124409481268063 0xc444e81471392 0x163201ac14d079e))) (q (q (w 0x24041f883e9093e 0x227405e80350756 0xf3c04681470062 0x3bc0a04031829a) (w 0x223c5828296806b 0xd944c882cb0cce 0x2c7412c408d82fe 0x2341868b7d0cca)) (q (w 0x192c1a386770aea 0x1e2c038838902f2 0x8d408e814b11ce 0x91400880250616) (w 0x56c0ac809d0072 0xc43cb817f0f0e 0x461f7814d006a 0x52c02883f716f9))))) (q (q (q (q (w 0x92028c14d01d6 0x1440b0408d84ce 0x1e5a008c3ef0022 0x3ac0a5807f0cda) (w 0xc400882cd106e 0x461f7814d006a 0x47c08b866d12b9 0xc401a83ef0022)) (q (w 0xfe40aa8b668023 0x23ea028ca31059a 0x61c3cb40bd855e 0x99c016412181a6) (w 0xe4016c08101d6 0x38c06041299072 0xf2c1798137018a 0x48408983a3019e))) (q (q (w 0xc409480d30f2e 0x32d40904129829a 0x440188129010e 0xb4090412980a2) (w 0x20e401c8031010e 0x18a016c0510022 0x18402c81d503ce 0x225a02cc11500fe)) (q (w 0x4dc06282870452 0x44c1d180cf0796 0xcc402c80d30f2e 0x6c094884d005a) (w 0x44018814d0fde 0x2c52016c2c700a2 0x441f68059870a 0xe1455a402d805a)))) (q (q (q (w 0x2cf434b406381d6 0x66429f82d50392 0x191408188d70036 0x204190814b030e) (w 0x21c01c8031029a 0x18c02682d481a7 0xea026c01101a6 0xee04f80a10372)) (q (w 0xea050c11501a9 0x1840508221143e 0x534075806300fe 0x4402c40638062) (w 0x286089845c80b3 0x1a5c1aa81c905b9 0x1e1c3c588ed0672 0x2843c9817f02f6))) (q (q (w 0x1340088031029a 0x34e00d806b0102 0x8d414788970d2d 0x5ec3c387af0a0e) (w 0x4c42da40d582fe 0x225c3ce88590243 0x222c3fa4129846a 0x7ec09487e90fda)) (q (w 0xa1c07180e70712 0x29c08980cb1972 0x49c234834f01aa 0x6c069843301f2) (w 0x20401c803100b2 0x44016804d00c6 0x1b8a02cc05100d6 0x34e0a687870142)))))) (q (q (q (q (q (w 0x19942db84931641 0x8d409b82870252 0x6c1c483af0172 0x29c08982c913ee) (w 0x441998039029a 0x27dc16440d58102 0x1e4c447838481cf 0x134008803101aa)) (q (w 0x223c371404d8102 0x440168063009a 0x882026c05900a2 0x164026846b111e) (w 0x482008c02d0022 0x2043cb80a70226 0x21243ca80390062 0x4602880110fde))) (q (q (w 0xe400880eb0119 0x441e9889c8023 0xb60ab871e8023 0x42018c1270921) (w 0x84c33540118b02 0x14627b887e809b 0x2a0a01bc037013d 0x14242598333098a)) (q (w 0x328429081d30926 0x16600d8199009e 0x28c43a285d90ea5 0x3cc031c01107f2) (w 0x4e424c408d8022 0x18641568127052a 0xb2c3b4828107a2 0x12cc25a8889094a)))) (q (q (q (w 0x9941348199095a 0x16dc4db85b50c5e 0x2cb41fc8750813f 0x129c14082ad12fe) (w 0x4c0468059013e 0x99413384ad0206 0x16dc4db85b50c5e 0x3c40a581171292)) (q (w 0x6c3be808302be 0x1d641fc887e80b3 0x2362538281051e 0x1864156897f0931) (w 0xb2c3b4828107a2 0x12cc25a8889094a 0x18bc4db8059011a 0x9a413285b50b6e))) (q (q (w 0x40c009819904ce 0x57c078814b022e 0x16600d877d0106 0x186c3ef831717b9) (w 0x126c3f28a510d3e 0xcc10d408d8022 0x23414581a10e7e 0x1f5c3e887810fb2)) (q (w 0x252400880590faa 0x3c40a581170206 0x6c3be808302be 0xa1c44d8c7280b3) (w 0x2f6418888fd0f82 0x2ff4004408d824e 0x17643fc886d043a 0x234426881d190a))))) (q (q (q (w 0x6c008841d0842 0x49c32586930206 0x57c0a581171292 0xbbc1f383890106) (w 0xb94423408d81e2 0x23f415f8287051e 0x23441c883f0e1e 0xbbc1e883e70742)) (q (w 0x40c4a4801b0022 0x57c078814b022e 0x49c4ca408d8106 0x7241fe88fd10d6) (w 0x20f4431849b13e6 0x44046884b1036 0x52c08181170036 0x3c4041894902be))) (q (w 0x226c29080f2813f 0x69c14082870b92 0x49c3fc8a790012 0x1992004c0130022) (w 0x1afc25081bf12ee 0x20f424d886b0012 0x6c008884b10ae 0x13)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1787947744971800582),(4,21468370188924694218052043345567085516511810871322),(6,9187564043223227007144),(7,8043744285425212391538),(8,1761313),(13,46),(15,871610736541923758565917057094),(16,1058472920454586482),(18,123155503128600),(19,1058472920454709362),(20,16107331696),(21,8855477611153751400601),(22,79168729784345),(23,127558852821160),(24,8302016736099390718066),(26,14698602643),(27,6235720156976579199116),(28,442401),(29,60452194623461913275760774),(36,942134),(37,27808651491857247890653210),(38,4612194984013112729647),(39,139104395567159),(40,9298276034508116336695),(41,1121525515335147634),(42,120410952581174),(44,554662123155589893887198289979),(46,990912328907702387),(47,15503794342),(49,9187559535777658028056),(50,4612194978517769216032),(51,905311495763640460),(52,76472675437228434505547921),(54,1843357),(55,1117024653010133024),(57,1080947480969535511),(64,86321730297995),(66,127007485730951),(70,4746655843260419430407004664946747),(71,1139543211641249949),(72,4243160996958571937803),(73,123155771768865),(74,563003285842821152),(77,131956093378672),(78,124259512541298),(79,38884462668821679874847078792257036343),(80,8117288054694513631372),(82,19109802627395240610011180699713028128),(87,6368958896100940945218756199923752),(90,64080447857867091854082184),(91,14315123814493904920648),(93,9335174030111171895410),(94,517946396431884314),(95,9335110967620418527346),(96,1058472920454684786),(97,14161445043),(99,1139547610627768547),(100,34156139337725794039750688),(104,9150638935862051004466),(105,554663634312837386727342948385),(108,15101288605),(109,343),(113,12685041779),(115,968390482211733654),(118,11142887389280432676878),(121,9150666050928168525856),(122,131956429406262),(123,63228026216470),(124,995415378242396298),(125,48362678168397189192204428),(126,75262126214058377735159947),(127,9150566931048664883227),(128,56631426072614),(130,131951596798007),(131,9335174019114981834866),(135,17530678889124769464139782),(140,2031674),(141,986399382491603083),(142,932329795529916561),(146,371),(147,995415378846400626),(149,8154168030943002083464),(150,58827899101234),(151,1139547610493321415),(152,8782664689251681040799781565505554),(156,747790745615228557737144483887),(157,8892389116448727548018),(158,1135030261064368161),(159,131949113770035),(161,11585118260682304167978),(164,14161666199),(168,1139547609620979900),(180,66496713050082214595928203),(181,15100780697),(183,14351922699557398528015),(188,91819019944070),(190,20605326094568735891815423476353990684),(192,14905419600110310195234),(193,103367400792108542871592982),(194,95117554827398),(195,707147614735442062),(199,194621209362531),(206,33798608172834084806772845579677294219875745857570),(207,411078048925814595148352666896638757109794),(208,247617327665864939714549907481),(209,11275657350),(212,911200342659676513351532027983),(213,264949393471234821048244518918),(215,20605366676720917908702815054700265506),(216,1080987069696901178),(217,2150183024433192946639856491315210),(219,127008761233542),(222,12765664863547799822410),(226,9335137998015014060238),(229,9335169526510873321587),(230,563012083009683516),(231,6368961373795883989433495669055534),(232,747805852612901954708832616486),(233,11544125578),(238,7383589410300383433029353218596896),(239,581898015048859899945064489075),(240,37480722140563735369343010),(242,128452353101016640017219596),(244,1058472920723611762),(245,1058472920455176306),(246,1058470170803470504),(247,13651113095330338889767),(248,4612203994514123972650),(249,136905372786861),(250,76170444013849974603464852),(251,1139547055636545569),(252,52174227224088951577941800193437548550),(253,1062978718233239690),(257,1360149213027319846),(266,1139547609754738841),(267,12987503185538090393632),(268,644071375254192175),(270,8892109854235006476430),(271,1657386792527863825),(272,139103053217825),(284,4243233054552072863763),(285,846849518568709254457546358856),(286,282280554095039643588122443794),(287,1612415116274950179),(288,12081062034),(289,47834259308566),(291,1823976541990764550),(294,2535598340524442599377111775199264),(295,1932094273424539674),(298,139102986346675),(299,62129386946608),(301,139102919409821),(311,1841990940500246534),(313,127008023060646),(318,13893181575),(320,247606143921333798935885725702),(328,16617317566374386898572893903430885402),(329,981868841540862042),(330,9335174030110165229682),(332,1824012830304206920),(333,309515236545922659105659748386),(334,1747451636638908488),(336,4126125166683064173642484422404038145540980770),(337,995413179554685074),(341,8670987648570161209459),(344,97863179329587),(346,175925887369248),(347,1058472921126355058),(348,8782565638935489725668479102959648),(349,1751918947952836614),(350,1058472920119132274),(352,1769933346462318598),(354,1121528814071767155),(358,123155772538913),(359,2211005499581924213504224828604426),(360,8634085085592380891150),(363,1139547608681250930),(365,307045703955184262902748815392),(367,309519165997517732022256468002),(368,255045873156951779398740230154),(369,14942425704640249831496),(372,132506923425997),(373,4694475664285441633123424192337446827991564322),(374,8670956116770867437683),(378,563012631691485213),(379,1121528813870309583),(381,57181517660198),(383,1080987066341130273),(384,1035951070067343393),(386,8080637785666051260531),(391,1139547610694828146),(396,76171477279255116050219122),(397,1080990361922691111),(398,1139539913844940914),(402,1116978479159509025),(403,1121530463406276722),(405,411077715827796721407849408258558233034758),(406,15101288601),(410,15053106169082507141192),(411,69521499201562003577888790),(414,12175256457150223441930),(415,1504253408134668358),(419,63779392602162),(422,15052993577442286829597),(425,14942272559708702466054),(429,8458391237142673787398800298926106),(431,1504246261309063238),(432,1504246261309063182),(433,1504246261309030414),(434,1504245711217672206),(435,8782530964222715566986650928168974),(442,123323420671525002857275424),(444,30225359365397192252907546),(447,1139539913509404845),(448,15200626076826045120544),(450,83569394016289),(453,136904701452454),(454,792372901218956279758641651726),(455,9335137998015349202993),(456,14698537099),(460,8670960626971927199878),(461,990912328974418034),(462,1360130521329647633),(463,1139547609016713330),(464,118211795902578),(466,120410819158130),(467,1414163272303001611),(468,117112149532786),(469,120410953375858),(470,129207382008015),(472,120410684416114),(473,707149264002883726),(475,963886882650996851),(476,517946396431958049),(477,463918595677175822),(478,1855545175393820704),(479,1062978718233100426),(480,503637012683250568798615480422418822086662),(482,1058473471284412530),(483,8486470661086043594866),(488,8043748798918967836787),(491,188022327492678),(492,54105334093007506828837000),(493,188022327394326),(494,76171182126832587603656752),(495,1035951069262037025),(496,1085466478122246202),(498,74955577779631526802309126),(506,123709756219537),(518,1585335794821455904),(519,940939013525403961419945697309),(525,136905640812658),(527,1558296054712582170),(533,134155586650226),(542,517973337956999210),(544,9335110967620351402099),(554,121510733349021),(561,136904298463389),(563,1139527816330846322),(567,68725987049504),(569,9298172442926029996188),(571,16912449657),(572,12987070831177098764368),(573,58830449360938),(579,193520556802128),(580,193520556802080),(581,1585320401323032608),(582,193520556703776),(583,16980385945),(587,194620672491619),(588,194621209395299),(589,68725987041312),(590,129208120270962),(591,15705358563),(592,15436898419),(593,15705333875),(599,139103321661585),(600,129207314800785),(604,73753072219680453824766066),(608,134154512908402),(614,1139543211507310793),(617,13282160193960348811304),(618,7464223873909382567507512227364898),(619,891425031574052344718489354278),(622,1040451924674601102),(626,1585329197751590944),(629,1117025214578606280),(632,8634004027399043727402),(633,32342566095827116572925966),(645,1062978719843696715),(646,76170628652453336263655569),(650,12765583798203610259485),(652,9335174029561348718773),(653,277331515939561726010775109666),(654,2515288693821595256373964144181282),(655,134705409843314),(658,1040456322922438770),(661,1058470171004977307),(664,1121528812594897041),(670,68726725247035),(674,413),(675,1657386792527921200),(677,1657386792259289136),(684,1666451723256750181),(688,139104933027954),(693,139104664330354),(694,206716307144808),(695,1711436585126035516),(696,1711436585663037500),(697,1711436585662906428),(701,549957784193497929607120731413282958934050),(703,10201022519),(706,136905641074802),(708,6510313504),(709,1017933926604423282),(711,1139547610761887858),(713,76171477279255118197964914),(717,136903626539063),(719,3948067152569081397327),(729,9335169526511544615112),(730,432),(731,420),(732,424),(736,130307833176253),(741,1139544860908814445),(744,32438948806682),(745,2515288693821595278891962281033762),(747,68725986557981),(748,62128917176352),(751,4612194978516896579613),(752,6510305309),(753,1441214007192444960),(756,69823804979423094368157810),(758,14315123789751604543522),(761,15089887040847405711394),(762,3449143),(763,13577366650333239574575),(765,3547451),(766,1139540460714762354),(767,3186959),(769,3318031),(772,3186971),(774,3318043),(776,14499591230488700059682),(777,14647165183078376472610),(778,14794739135668052885538),(779,136354475983053),(780,3187043),(781,4026925088),(783,3186987),(784,1612416766616059942),(785,3187015),(786,2213825487468602064910),(788,12618036865013211848726),(789,463901001343385614),(790,1035951066040360999),(791,3547439),(794,616566985867709923647262515232),(795,3547447),(796,136905372827879),(797,1035913684591624253),(798,1049465171377447046),(800,139104932864221),(801,1139547609620996210),(805,428),(808,32989308665882),(809,2332724718724998253256490438705158),(810,3318091),(811,8855473096552094556231),(813,9335038901779036323954),(815,1135039055814598703),(817,139104932864160),(818,129207784521866),(819,1080944184179867760),(821,4612167936026800947247),(823,1753174),(824,1080992556718088235),(825,8634112117636982063142),(826,3481935),(827,3514703),(828,3187027),(830,32438814507037),(831,1135039612953886923),(832,129758143275051),(834,56630687948822),(837,1116972981198831736),(838,119861130453138),(841,3514715),(842,1053965468308422689),(843,1053922586415644778),(845,1855549573440340000),(847,32989308600346),(848,1540294300586926150),(853,623994320736079376242646048800),(854,16643473463),(855,9187564045424532250829),(856,9335038907277064642675),(863,517946396431958042),(864,26391433527334),(865,1139547610090717298),(866,139104396075234),(872,1067473522573025395),(874,132506722214088),(876,76472712258655138790621324),(877,76473561110659443088392348),(879,1080977170736357468),(880,517970588104056911),(881,123155503333409),(883,623994324019996184319509495980),(887,1085496717980836020),(891,85772107989025),(892,9298280541963685626060),(893,136355548889143),(899,8707921672962785788108),(902,1058472370632253645),(903,6510215200),(909,4612122917622981722144),(918,1053965467771551777),(920,16644964464),(923,8671010163818982113394),(925,517972787932479526),(926,63779392733266),(931,1139547610090455154),(943,86322065752118),(948,960732748074450555184060088354),(958,118207299010694),(961,80273610948662),(963,80273610948666),(973,2031768),(975,1139547610761625714),(977,139104932921458),(979,7932807100959110078600),(981,563012083009585200),(983,1134987379708313724),(987,14020088505352482938909),(988,16980385949),(990,29922832695026112912244742),(991,16175169585),(993,14315123789751940145186),(994,13429788193594314203180),(995,517964540790104090),(997,14905419600110645796898),(1001,16711950493),(1008,16912711741),(1013,16175046832),(1020,1139531664151781490),(1030,12765664862997775466522),(1031,124258907996274),(1033,139104932864153),(1040,1540287703248683087),(1043,139104932864033),(1044,9335047906778529824940),(1045,1058470171139219594),(1046,108208195993507317894889510),(1047,1040451924875927757),(1049,1058467421890257069),(1064,1080917242319331386),(1070,9298240000211928080416),(1075,1121525514999603314),(1079,9187537018878160076914),(1085,131951059501088),(1088,9335137985368885264541),(1089,1121523315976560841),(1091,1121528813870358728),(1093,481935743771099215),(1095,14430077081),(1096,103375628089504463476916294),(1097,11585037196439035723823),(1099,481918149437308975),(1100,98967590600758),(1101,1139547609687883890),(1102,123155504037921),(1104,1139547607540146290),(1105,11879637135),(1107,8338910223695174844530),(1108,11142297321521979711530),(1110,68723436568618),(1111,4243233067197262110767),(1112,9298240006267967611082),(1114,11142315338119512449038),(1116,139104596893867),(1117,108207494967626950399967279),(1118,139104396075240),(1119,1139547610694869106),(1120,436899197002973213),(1122,3514721),(1123,416),(1125,255041945181199821217651351566),(1126,517972787932512298),(1127,3416379),(1128,1053968764360220730),(1129,9335174025712856998109),(1130,927827290380279867),(1131,86322065752122),(1135,139103321718937),(1136,139103322218696),(1137,1139531116141191322),(1140,463901001410535438),(1141,2914855805465093472273),(1142,129207784546474),(1143,13893189647),(1144,68723436552224),(1145,139103322202272),(1146,3449175),(1149,517946946456313882),(1150,481918149437284378),(1151,139103053766856),(1153,3416445),(1154,16644833376),(1156,14831853600),(1157,9335169526511544582259),(1158,1044962122311319758),(1163,1121528814138884321),(1166,132506252083360),(1167,139104395829424),(1168,50031738830877),(1169,9335174026808475754610),(1170,1117015862554853409),(1171,12986944727088460570656),(1173,126454307012669),(1174,3800385095994014294027),(1175,11437373171306787553299),(1176,76473745587107379573063794),(1178,16174620839),(1179,1441220604195110944),(1180,16174882992),(1182,1135030266030686301),(1185,94905289007702009469853725),(1186,120410080493651),(1187,3449203),(1188,118211392684167),(1189,1035947767102824487),(1190,1121528812595151024),(1192,1121528814138876129),(1194,78620316352528),(1195,11142315338119445266446),(1196,136355146186807),(1197,1058469622188712090),(1200,16644243511),(1203,132505379897520),(1204,11806479189566281744401),(1205,1058472916428152946),(1206,11807033179050565034016),(1207,827020116169976890161529176111),(1208,1053968764360220726),(1209,13208332681418425950255),(1210,1058466322848465038),(1214,3481963),(1215,91277847448039477437923375),(1216,129207314800844),(1218,1139531116342493384),(1220,139104060407989),(1221,11585073225236054728730),(1222,109411771653779054783848495),(1223,3416427),(1225,307042983687456028022492430370),(1227,13577312604388730871855),(1229,132506990731465),(1232,66526963695648),(1233,1139544861982433437),(1234,1139544861915750605),(1235,104576695564622343550132250),(1237,131951059410991),(1243,3449191),(1244,9335174019114646208626),(1245,968390482010407111),(1246,123709890977992),(1248,129208120082546),(1250,120410617782426),(1251,720660613043462279),(1253,1121520566325100658),(1255,98967590600762),(1256,213862662881379),(1257,16711950540),(1259,481917599077490714),(1262,990463861641951598581708652594),(1264,927803652155326496),(1266,1080987069696131104),(1267,100949475365906288218857546),(1271,34156139337732942140399648),(1273,4243233054552609906714),(1274,129207314800838),(1277,8671005660219757420744),(1280,132506654941360),(1282,563003285842837578),(1284,139104597278893),(1289,13356005721448725102666),(1290,136905372786864),(1293,1121525513724305550),(1294,1135039612953886941),(1298,1035948325181448397),(1299,9335137998565105172637),(1301,1139539913509298381),(1302,13893157009),(1303,563012083009732650),(1304,15034146912),(1305,563012079788089376),(1307,12987052816778052313120),(1317,12685041810),(1318,53330273763357),(1319,139104396075212),(1320,62126433886240),(1322,9335151511563212128460),(1324,3514711),(1333,127008023109774),(1335,13893189767),(1336,8486470663288824971398),(1339,9298280541963685781725),(1342,1035945575932575944),(1343,13577312604388260962351),(1356,297137346941367964621597106216),(1358,981870487184031777),(1361,113813011087375),(1364,76473745650166570851860680),(1365,9335174027361318961352),(1372,119856968712247),(1377,139103053611165),(1380,487304290122605574901487157182466651111458),(1383,130306021105806),(1386,1121525513724305553),(1398,1139547611365736648),(1401,129207382007947),(1403,15772278923),(1404,120960977617053),(1407,136905372786914),(1409,222108463186019),(1410,1085496717980950733),(1411,7564079388915934544008),(1414,120960977617043),(1416,50180425894264476946820393908281098274),(1418,981868288160776225),(1420,12987016787981905813536),(1421,13577348635934797389872),(1423,986392234323968155),(1430,16644915306),(1436,1135039612953878729),(1437,47455983799181518172184717),(1439,1139547611097555175),(1440,16711778457),(1442,15503843463),(1447,16712007797),(1449,16711868620),(1454,1139539913106604205),(1455,1040455773166624934),(1459,16644276252),(1462,129204025663563),(1463,1139544862318485692),(1465,129207784661199),(1466,1139544860908757149),(1470,986399382491603098),(1472,130306826453197),(1474,13355929156955920621615),(1479,1058472920723677391),(1480,129207314800782),(1482,127008761372879),(1483,136905574195431),(1485,1121530463808995555),(1488,1139539913106628796),(1489,1080977166776803382),(1492,15101296785),(1495,108202698242195238399959087),(1498,129758144512172),(1501,1116991675178483832),(1502,13355924648408021327914),(1504,124806650757288),(1505,74961665925842512922214550),(1511,9187564043226314358990),(1513,8486484144393913065499),(1514,1035941169227751463),(1518,128646484713515),(1520,1008905284121591904),(1522,1630433370859986986),(1524,1117019159478525991),(1530,1121528814138876109),(1533,41875225666782005104206695762565955729),(1534,132506654679185),(1542,129207314800775),(1546,1085496717511073962),(1547,123705595469969),(1557,891353100192605840606174502952),(1558,1121528814138876057),(1561,4125806661722910743014263376384913609589063714),(1562,503638508511097502809358322314260792049698),(1563,276895553528408424749099114658437788653784442771726370),(1565,9187527986388124172342),(1566,108202661326189092844003375),(1569,136905372278929),(1573,1085466478256726161),(1577,9298140877039728304144),(1581,8043708243427744768027),(1583,66498483964537087903039633),(1585,76472675473257231524511897),(1593,16644685902),(1594,136905574113449),(1595,1139514620849135674),(1596,1139540462795194525),(1597,1080962878159519856),(1599,111829881506892948957519927),(1602,9298212975316300472413),(1604,1139547611097522381),(1609,1117021358501781547),(1611,1080992560945946667),(1613,76473745668175471400419480),(1614,1080947480969617441),(1618,1135035757279698987),(1628,56825306493165181198278796),(1629,1139531116342124698),(1630,7416311777693990502540),(1633,9335169526511208923336),(1641,94909974701381909530165295),(1646,1053967121267179658),(1648,981863890114265121),(1649,16644841633),(1651,136904298946720),(1656,16711950422)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2398284 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2417783d1004d 0x40c08b8059013e 0x20c4a4815f0296 0x9a004c77d01e2) (w 0x243ed808d0092 0x263be80f100b2 0x93a02cc5270b1d 0xe243fa864b0622)) (q (w 0xbbc1e883e70042 0x330a046c7ed01e2 0x1fdc1f082951272 0x126c3fe817d0ff2) (w 0x48c00883e70786 0x2d204fc7f10f0a 0x8c041815f0742 0x124c08040b585ce))) (q (q (w 0x27c16580b5101e 0x1fcc0cc87ed024e 0x45c4a487e9011a 0x57c078814b0206) (w 0x27e00d87cd0106 0x19cc3328b070665 0xf4425082cb0046 0x2343f98199013e)) (q (w 0x243e687ef0fd2 0x25240a58103022e 0x57c3be808301e2 0x3e462f40098036) (w 0xd3c09a40838666 0x155418382c900d6 0x84c014408d8aa6 0x1994076820b011a)))) (q (q (q (w 0x2e42da862f0106 0xf1c53884a10746 0x57c01a80070036 0x61c04380710226) (w 0x9cc561408381de 0xa1c0c8813717f6 0x18bc1098a51040e 0x6c00880290b6a)) (q (w 0x1c4089815f006a 0x2e41d180ef030e 0x221c3d3879a813f 0x228c04b8273026a) (w 0x2e404f808d0132 0x61c089815f0746 0x266004808301de 0x1ac62582510265))) (q (q (w 0x32046c0e7011a 0x2f0c50a85310446 0x3606580cd019e 0x38c04b84b90aa9) (w 0xf2c1e68137026a 0x57c00680c5011a 0x360778113030e 0x9440138a5503e9)) (q (w 0xf2c1e6813701c6 0x38c093408d858e 0x39c03581350266 0x1d12046c0c5011a) (w 0x3d41338a310bb2 0x34014808d0196 0xd400880830132 0x61c043811302be))))) (q (q (q (q (w 0xea004c00901de 0x1fc002815f00ce 0x2404080eb00c2 0xe3401f82e08013) (w 0x18bc2a286470d82 0x44346400d8b6a 0x32141cf8958806b 0x21643ce8291090e)) (q (w 0x231440e883f0fba 0x3374008866f0c96 0x40c1ec8005114e 0x444e38117006a) (w 0xcc0aa8773029a 0x120c34a80e90e5a 0x1f744e38103017a 0x53434a872d0fea))) (q (q (w 0x97413f40058906 0x5bc2f687690382 0x99413182af06ce 0x42c019c62f0566) (w 0xd62da88c7119e 0x16d446388cf0065 0x1f7400d87f5103a 0xde201dc79d10b2)) (q (w 0xec033c92f055e 0x20742da8637006a 0x6c3ee88590f3a 0x20fc008866f0fea) (w 0x44033866e806b 0x32e201dc5b50c6e 0x19e525824104a6 0x15d42df857310e5)))) (q (q (q (w 0x1302041c2870866 0x5a465c808301ee 0x524463890301f6 0x35c03f883f006a) (w 0x45403080670102 0x4433780050d2e 0x1cb40aa8773029a 0x115201ac4830d2a)) (q (w 0x3ec0b44067997a 0x454030808100fe 0x5543b980050d2e 0x120c0a686950e5a) (w 0x18403f803500ce 0x5543b980050d2e 0x120c0a686950e5a 0xd441e58966800b))) (q (q (w 0x44c0658cb9026e 0x2842e08552806b 0x84c43680351676 0x1c42da83670416) (w 0x1405380e50766 0x1dcc3ee801b0fea 0x1e7434a872d02aa 0x160a6848310b2)) (q (w 0xcd41ed82f90919 0x23041ac8514806b 0xa6435c84d280c3 0x5c00c873a80cf) (w 0x114023847a8103 0x98411482b0808b 0x2c42023c199187a 0x12740e240838516)))))) (q (q (q (q (q (w 0x25e1d289ca811b 0xbe411d8623016d 0x16243878a590d42 0x82c50a40998c96) (w 0x224433c829c813f 0x19d419f843f06ee 0x16e42c4870f11ea 0xa3c3a040a18b6e)) (q (w 0xe4c3f640b58eb2 0xab40e740b9846a 0x3361c1870e818b 0x231c46780c511e1) (w 0xb6c3f140c59466 0x932067c7db0fb2 0xb0c17840d5851e 0x2084169801e81c7))) (q (q (w 0x211443b886906f6 0x11ec596401f9046 0x1f443ec80a081cf 0x3c610682b881df) (w 0x3d624c826f0d51 0x3ee1048671040d 0x2eea080c521144d 0xa9415382b5071e)) (q (w 0x1fd2080c101050e 0x262a089c7ef134e 0x4563f1887f051e 0x23c2090c4cd1585) (w 0x1a6a094c5b501e2 0x1c45354133870e 0x60421a8298826b 0xdcc221848a8283)))) (q (q (q (w 0x5262f98374828f 0x164a0abc8f108ed 0x127422588b10546 0xe944b582bc82c3) (w 0x19a0b4c49d0b16 0x19e2b6827505fa 0x10aa0b6c06b06a9 0x80c3d0417b8926)) (q (w 0x28cc412417182e2 0x1cc4134805082fb 0x5fe13487da80a3 0x61e3b8816b0e9d) (w 0x2c6c2a581e30ba5 0x131c1388275055a 0x22f418184ea834b 0x12a42b841a78a42))) (q (q (w 0xc7c4dd41b58956 0x2da0dcc36d06de 0x208433741bb8c32 0x116c65d839b0712) (w 0x107c5b6856e839f 0x1d0425787fc83ab 0x106c2d541e38e3e 0x1fb404a87fc83cf)) (q (w 0x86e42887e883eb 0x89e2a9852316a5 0x1645a942318416 0x8ee290858e80b3) (w 0x21aa122c8b1085d 0x2352126c85706ea 0x93e52882871142 0x21aa04fc09f11e1))))) (q (q (q (q (w 0x28bc3d64253915a 0x9660b981770f3a 0x2602139c6171381 0xb42148cb8f0d5e) (w 0xd1a14ac8b5000a 0x1442642978aea 0x5a458282c8800b 0x28bc3f24299893a)) (q (w 0x25c43ee87df17ba 0x3d60bb80f4853b 0x6aa0bbc1f1035d 0x8dc116817705b2) (w 0x22ec13086730996 0x1fcc3c287f10332 0x26dc2fa87f50f9a 0x60c3f441778b6e))) (q (q (w 0x1fea0c1c7f30fda 0x18020d7c74104da 0x540f8c07d0582 0x25d2116c03f0152) (w 0x126c3fe426d810e 0x15d42e542a38fda 0x105420b834709f2 0xa9e463898f0866)) (q (w 0x2c0a158c3931409 0xda215ccc7f06a6 0x25cc26282cb0cfe 0xafe46888bb0fe6) (w 0x2f4c14181bf03a9 0x75641e87f30c76 0x8bc45784190509 0x8e2117c5b50bf6)))) (q (q (q (w 0x8bc0c082e106a6 0x10f427d8513062a 0x263c3c087d912e2 0x1f6c0cd8195118e) (w 0x8e62c487d6845f 0xc120fac21b03e9 0xa0e005811f065e 0x3d407080470485)) (q (w 0xb4c61e892d125e 0x16d431b84ef0332 0x2612023c5b7136e 0x11ec287830d1336) (w 0xeac249849f170a 0x231c4c781c9013a 0x1a9c0c7847a8487 0x284171835905a6))) (q (q (w 0x231451b870f0912 0x126c05042858c96 0xb0622387b68143 0x1b0a168c4970ad1) (w 0x24f2061c7470186 0x23142448433075a 0x103c39342d58c96 0x25ca16dc7350e2e)) (q (w 0xd6c3e342dd8cae 0x1d0406e818285c7 0xb96287850a81bb 0x18f2173c0110cdd) (w 0x1dc2011c0a30046 0x31fc24e40a385ea 0x38c19942ef8926 0x9fa071c665036e))))))) (q (q (q (q (q (q (w 0xd4c0c042f18782 0x1f4287821e85e7 0x1040df85ff0a0a 0x22a41308769002a) (w 0x6c109819911d2 0x1514369823506ae 0x21a42da86370c5e 0x214c3d4885f10ee)) (q (w 0xbe625082690ff6 0x7a17ec0f30035 0x7dc4f3830d04b6 0x19dc52c82fd05ce) (w 0x21a42a2864b0d32 0x9a4429882310ee 0x7e250890b05f2 0x1f217cc2cb06dd))) (q (q (w 0x1b2c00a81dd043e 0x1da430982610bfe 0x18dc1458279038e 0x191c36983810c5e) (w 0x23a4360826504c6 0x84c2a285b500de 0x21dc42f87a906ae 0x271c08183e4843f)) (q (w 0x941d9868b0026 0x7dc0ac8af7010e 0x2fa410f814d124a 0x9a442988690036) (w 0x3d461e421f8232 0x16dc31b89b7125e 0x232c03d80790b6a 0xdec10980f305ce)))) (q (q (q (w 0x208c43b886917d2 0x6c13487fb10a6 0x7e00f84ef043e 0x21a42db89b71059) (w 0x1b14249826917d2 0xdba00fc01f0036 0x3d604380f3834e 0x6a0d3c0e1048d)) (q (w 0x87e43f88771466 0x1a2c0e380130575 0xecc49782030ed2 0x2bdc00d80870332) (w 0xbf6434885f0f52 0x664181c92f0065 0x1de417e88230036 0x87c173892502aa))) (q (q (w 0x18bc31b85fb12c2 0x217c43b88690b6a 0x9a43fd88530f52 0xc7c447421f803e) (w 0xc1e24c897285fb 0x208c25a8c2b06c5 0x35c3de811d003a 0xe9c08180a903fe)) (q (w 0x8d447d88ad04c2 0x184435b84d70932 0x98c3b4820d0c32 0x1ea4478896d04ca) (w 0x1514323828f10be 0x16d42fd86370c5e 0x16dc4db864b0cee 0x7c4009868a803b))))) (q (q (q (q (w 0x1c40e38af70766 0xcc47486c11046 0x56c49787790566 0x74173892502aa) (w 0x16d431b85fb12c2 0x21fc434801b17d2 0x1fec42987a910be 0x7c10f853b04d2)) (q (w 0x82c48e401d89de 0x7fe247879a803f 0x7210fc7b903ed 0x8d424c430b83fe) (w 0x38400c826112e6 0x1da449786190576 0x28cc10381c705ce 0x6c5f482130406))) (q (q (w 0x18dc4db830b10fe 0x13bc2da85b70c5e 0x21a442f87a90ff6 0x20b2185c26910ee) (w 0xc5643486c50926 0xc5e1058ce31239 0x1434192431f91e2 0xcc0b5832d1046)) (q (w 0x534173892f12c2 0x26dc18a887f063e 0x16d42db86370bf6 0x1ea43fd801b17d2) (w 0x74185826910be 0x1643218126803b 0x5cc070832a80b3 0x6644548261125e)))) (q (q (q (w 0x6ca185c279024f 0x1fcc47488a90082 0x1e6461941b38f0a 0x6cc11a828b024e) (w 0x84c52882650496 0x251c2da86370c5e 0x43415d43158b6e 0x24bc3b482e30026)) (q (w 0x1fdc18d88410cce 0x156418a87a10052 0x28ac5a9866f15ee 0x168c27784a116e6) (w 0x18dc31788c70b5a 0x742db89470b6a 0xa1c45086da821b 0x199a190c56114a2))) (q (q (w 0xa457b81b90116 0x6e605f83eb0642 0x294414389b91135 0x25cc04582f8864b) (w 0xc9401488650cce 0x124c0dc8af70e1a 0x16dc4db810d061e 0x1592086c01d0036)) (q (w 0x20620dcc4ab094a 0xc542538857175e 0x168c13380630cde 0x18e2db89b70b5a) (w 0x24bc17cc0e10575 0x1d4c1fc866f0657 0x9843b4892d04ce 0x1fdc18d881f027e)))))) (q (q (q (q (q (w 0x18c3d0885b10ca 0x18e2da86370c5e 0xc9414385270f3d 0xb74432433194a2) (w 0x164337833105bb 0x434031830f0926 0x6c2db89b709de 0x4bc1b74063803a)) (q (w 0x14142878547098a 0x23a44548071037e 0x30ca086ca2b0426 0x1e6411a827f0382) (w 0x994131810d0fe6 0x1b4c2d684ef055e 0x16d42fd862f0a8a 0x442db89470ab2))) (q (q (w 0x6c2508b7300c6 0xd9a086c01d0b46 0x98417182b3045a 0x4fc420815b125e) (w 0x213c3d087f70636 0x12845b98559021a 0x251c2da8637118e 0xb9c008801b0b6e)) (q (w 0xbea086c35700c6 0x2d04012422d8332 0x212c17dc15905c7 0x1e8c199c4c5045a) (w 0x434187870d0926 0x18c008801b003a 0x29fc17289e6821b 0x17b2172c7ef0fd2)))) (q (q (q (w 0x7040dc826105f2 0x98c1728235125e 0x1040b981bf04ca 0x12840cc88e91152) (w 0xabc61b42e58426 0x1fcc3cc8857046a 0x742d184ef05ca 0x207a172c2e70b5a)) (q (w 0x216c3fb831b0606 0x151436982e50f42 0x16d42fd86370c5e 0x16dc4a3864b0cee) (w 0x43403182e70036 0x24bc0ad81f085cb 0x205c3c482d90082 0x25cc47488a90fd2))) (q (q (w 0x18dc3178199187a 0xb9c2db89b70b6a 0x143c10a858e8083 0x206c0ac8a7f004a) (w 0x84c020884b0602 0xc3c24985450da6 0xc3c24982dd003a 0x18c173810d05ca)) (q (w 0x7400d85b7136e 0x99413181b280c7 0x1fc43fb821314a2 0x33c2086c5b50c5e) (w 0x251c0dc85a3062a 0x204c3a941b38b6e 0x43411a81b304ce 0x6c03185ad09de))))) (q (q (q (q (w 0x209c03141b3803a 0xaea0d9c1b3003a 0x23a44978261002a 0x70461985ed0332) (w 0x98c1d3827f02e6 0xb9c10982af04ca 0x274a00ac2350372 0x18c0d98561134a)) (q (w 0x22c41cc4063803a 0x19ba0d9c329181a 0xc543ac821587f2 0x6e42d18a3304ce) (w 0xb6611a85b7128e 0x35c16ec1030239 0x98443d88fb0ea6 0x21e418d828f04ce))) (q (q (w 0x43411a806305b2 0x742da863709de 0xb0421c811085cb 0x182428d80a90a7a) (w 0x23ec106820f04c6 0x1da41308147125a 0xc6c40f828f11e2 0xb6443c87a110ca)) (q (w 0x18dc4a381b905ca 0x8d434c86ff0c5e 0x4342a285b50b6e 0x74277801b10ba) (w 0x132416f42e580c6 0x86c5d78a7f08f2 0x23a40388a1b0fd2 0x1fdc109826504c6)))) (q (q (q (w 0x1fbc3f987fd0dc6 0xb9417380630f0a 0x26dc2a286d30d32 0xb7e00e801b0b6e) (w 0x17ec31b801510f1 0xbe62db89470b6a 0xb9c06b80df0261 0x1aa41cb82d08263)) (q (w 0xb462f985ed0576 0x9941318199032e 0x704081813104c2 0x22b447d83a702e6) (w 0x8d40dc82f9051e 0x18dc2fd894705be 0xb9c00d85b50b6e 0x742d184ef05ca))) (q (q (w 0x40c09842df80c6 0x3841d382ba85cb 0xc3e3b48261125e 0x1e8418d866f051e) (w 0x18bc16c83f110f2 0x6e42da85fb0c6e 0x16dc4a3810d046a 0x6c16f806309de)) (q (w 0x10143a04335803a 0x10143a7433984ce 0x9841338199067f 0x23ec0b981030262) (w 0x6e417c828f115a 0x251c19a8339046a 0x6c2da85b70c6e 0x742d184ef05be)))))))) (q (q (q (q (q (q (q (w 0x176441242df80c6 0xcd642a82f990f2 0x25cc47482cb1545 0x16dc4db886b0cbe) (w 0x25cc165826c868f 0x28cc4b488650e5e 0x2dcc1948493068e 0x26dc2a2864700c6)) (q (w 0x13bc00d810d0b6e 0x1d4c023821484db 0x28cc1338865103e 0xb7c031826d066a) (w 0x13bc00e801b021a 0x19bc17e834684db 0x9e430c81270932 0x9943b482630eb2))) (q (q (w 0x664101826714a2 0x218443588790cbe 0x18dc31784ef0f5a 0x126c42041278b6a) (w 0x49e09382fd9466 0x1dc337800918a5 0x23a40238b190ef6 0x197c41288470bc2)) (q (w 0x151434c886b10f2 0xcd628d853c80ef 0x83c13181470872 0x1e8440f8841041a) (w 0x49c03b8a3311e2 0x151434c810d04da 0x18c277801b10ba 0xfd43a9407785be)))) (q (q (q (w 0x1f84528887b04ce 0x1dc00d806301b2 0x9b60b3850c824f 0xd1e3e987e110f6) (w 0x21ac412804719e1 0x305c3ba434f8036 0x2104397875305ea 0xd3c519896904ce)) (q (w 0x15143238127068e 0x13bc03b801b021a 0x1de16f801d00c6 0x124c25b82cb13e9) (w 0xdc2086c19916e6 0x25cc16582b30432 0xf7a093c5b7136e 0xca424981270962))) (q (q (w 0x49e00d807716e6 0x80c10cc50f0d01 0x1fa40cc8a7f13ce 0x1b4c3f787f30fee) (w 0x19dc2da862f0a8a 0xb9c09383478c96 0x20921a7c01b00ee 0x1021a8c86b008e)) (q (w 0x1e24159876913a2 0x18bc2778199008e 0xd4414781b50b6a 0xb9c00d8127069e) (w 0x1bfc03182df00ee 0x37c1ed43558a8a 0x145c13280331532 0xdec53f84790a96))))) (q (q (q (q (w 0x212c432881b0426 0xa3c0da83550f32 0x168c093834f06a2 0x1dc17382df00c6) (w 0x151437f86d30d32 0x192c52c85b50bf6 0x286a093c01b003a 0x1fbc371815b12aa)) (q (w 0xd3e03b8357003a 0xecc0f880130f5d 0xe143bd892f038e 0x66445488e9010e) (w 0x4f442385e102b6 0x1eb442a886b0cbe 0x16d431b862f05ce 0x64183435586ae))) (q (q (w 0x71c3b481f10c32 0xacc45488e902e6 0x18bc1738199125e 0x16dc4db85b50c6e) (w 0xc1c56a83de860f 0x13bc0ad8159004a 0xd5414781b506ae 0xd662a286ff15ee)) (q (w 0x1da403a81c70575 0x84c4978203040e 0x212c427862d060e 0xa3c0da83590f2a) (w 0xd5c57b834f06aa 0xb9c16f806309de 0x18bc2a286ff00ee 0x6c00e85b50c6e)))) (q (q (q (w 0xb9c1a38075824e 0xc1a1a3c01b00ee 0xd3e17384ef008e 0xdec1aac439090d) (w 0xd3c432883d1036 0xa3c0da869902b6 0x205a1acc5450dfe 0xd641adc84b008e)) (q (w 0x49c03a834706a2 0xb9c16f80630036 0x101437b407580ee 0xd1e51289d2824f) (w 0xd1c23983fb13f5 0x440a680630fa6 0xd1e00e807500ee 0x49e0a68463024d))) (q (q (w 0xd6600e807500ee 0x11c1a781530ecd 0x53c19f436385ce 0x6c06c83630ee2) (w 0x1d40a6846281b3 0x20f219fc01d00ee 0x36419f83630146 0xd641a8828f036a)) (q (w 0x151437f83470036 0x1dc17382df00c6 0x293a031c01d00ea 0x126c3f640759456) (w 0x1fbc3fe8b7300ef 0x28e03184a100ea 0x38415d81c70121 0x1d641fc866f125e)))))) (q (q (q (q (q (w 0x664130876904ce 0x18bc3d6886b108e 0x8d40dc85b50c6e 0x442048c5b7128e) (w 0x28c206cc8390bae 0x38433780d90936 0x98430480a90576 0xe9c0b981fd0bda)) (q (w 0x834107826311f6 0x244478828f115a 0x8d40dc801b16e6 0x18c25080750146) (w 0x251c2da85fb0c6e 0x432051c01d0b6e 0x6c03b85b7136e 0x293c3f787f30ffa))) (q (q (w 0xc2a086c06305d2 0x186c454824b04ca 0x92e2da86370c5e 0x154c19384fd06d9) (w 0x253439a8585010e 0x19bc125820b0422 0x293c430886b16a6 0x74031801b05d2)) (q (w 0x1314249822c85bf 0xffc19385ab0e9e 0x23c4105894d0b0a 0x43400d82df04ce) (w 0x7403180a305d2 0x18fc462840c8147 0x8b61338758821b 0x1fbc3fe82b10fd9)))) (q (q (q (w 0xc344aa836c8563 0xd5c3f782b102b6 0xb7447d42df85ce 0x2c54670828f0526) (w 0x281410c853c8527 0xb9c1c98235115a 0x24457b82930872 0x128403a8b7305be)) (q (w 0x7403180a30036 0x16d417283368433 0x1e54424828f11f6 0xb7c11a80910432) (w 0x6c250807516e6 0x1d6031801d0146 0x124c27e83330a9d 0x8741b6800f10ce))) (q (q (w 0x22741668c43010e 0x1d417489811682 0x28c0a680110036 0x274a007c01d00c6) (w 0x74031800f05d2 0x1d6478822c801f 0x28e3b4832b04c1 0x24bc070826f06e9)) (q (w 0xddc32988208433 0x51c1af807b00f2 0x1fa43fe82d30776 0x1a643c287f10fe6) (w 0x192c52c86770a8a 0x8760b78768828f 0x21ac0cc83bb125e 0x982137c8250f5a))))) (q (q (q (q (w 0x7f43e5892f034e 0x23c41318173038e 0x8d40dc826f115a 0x251c2da86370c5e) (w 0x51c3f741a78b6e 0xa0c332830d034e 0x745828b530cde 0x18c25086c5001e)) (q (w 0x126c06c41478036 0x1f2c13080a90c1a 0x5cc0e381fd11f6 0x22b414788f104c6) (w 0xa8c11a80910372 0x16dc4a385b50c6e 0xb96070866e8527 0x23ec3e583f906a6))) (q (q (w 0x23c4130874b04c6 0x18b411a8267051e 0x1e5442488551072 0x18dc0a382930fde) (w 0x1284362801d0b6a 0xeca0a3c01b00c6 0xc343c3836500e2 0xb4c08b8665138e)) (q (w 0x24c3f4871f0506 0x440a684a10fe6 0xd845ea429385ce 0x14f413084850402) (w 0x1414081850f0262 0xa3c0b981bf11f6 0x1994186826f115a 0xa4c11a81b90506)))) (q (q (q (w 0x19dc2da86370c5e 0x442db89470c96 0x564012815b05ce 0x3c00d84a10d8a) (w 0x1f1a137c14700c6 0xc4c07080df021e 0x1ff415881830872 0x60e3c287e90fda)) (q (w 0x98c0cb82f31295 0x40c098826104ca 0xa3c0b981c111f6 0x60c11a8091115a) (w 0x18dc0aa826f0ab2 0x251c3258a590b6a 0x51c17380110b6e 0x3c00d84a10d8a))) (q (q (w 0xc0a0c1c01d00c6 0x1e5442488170c5a 0x51c17381830fde 0x6c2da85fb0c6e) (w 0x5144e24147801e 0x25cc16583e716a6 0x26dc04e83ab0926 0xfe43a741458b6e)) (q (w 0xad20a2c14504ce 0x1c7c10580090fc2 0x1ff404a837d044e 0x151432387e90fda) (w 0x219c3778b528307 0xd7410888e8844f 0x1dec004896f0e6a 0x89c249897300c2))))))) (q (q (q (q (q (q (w 0x19dc412886b108e 0x16dc4db864b0d26 0x8c4478406180b2 0x1640a2818300c2) (w 0x6c007814700c6 0x243944061803a 0x215417a89690eda 0x51403088390fde)) (q (w 0x3c2a2864700b2 0x16600d801d028e 0x1fa43fe82d30141 0x1863f887ef0fe6) (w 0x1d145a085230aa5 0x17cc126884a8143 0x8340508047047e 0x99413181b50416))) (q (q (w 0xd44133828f11e2 0x1bfc34c806300c2 0x6c2db89b70a8a 0x19bc0a3801d001e) (w 0x1efc30d405980b2 0x164290879f050e 0x1660a3801d00c6 0x1863f98c3d0fd1)) (q (w 0x51640c83071035 0xc0445e84e31585 0x206410883068307 0x1840c180470082) (w 0x1484362858f0926 0x18c2db89b709de 0x51c02c82e7003a 0x1552020c00f0036)))) (q (q (q (w 0x1c7c262886707c2 0x1840ad8baf0926 0x18c3f787f30fd2 0xb9c00e85b7136e) (w 0x3c00d814700b2 0xc8c22c816c8307 0xa020b6cb410a46 0x99401980010216)) (q (w 0xf7c180816d107a 0x940a2834f047e 0x17ec277815902b6 0xb9c2db89b70b6a) (w 0x151437f828f036a 0x1040c1835106b6 0x6c0a3805905ce 0x60078063003a))) (q (q (w 0xce67381650afd 0x1fb2020c1650459 0xfc433780330dc2 0x3c00087f30fd2) (w 0xa0c3324033803a 0xfc433781a7061a 0x128403186c50002 0x74007801b0066)) (q (w 0x5cc0fe80a280b3 0xa3c47888ad074e 0xfc433780590122 0x251c01982350372) (w 0x16dc31786370bf6 0x128400d86c50b6a 0xce0008063003a 0x245a02cc6410475))))) (q (q (q (q (w 0xfc43378baf098a 0x1fa42db89b70036 0x4031800f0fe6 0x5943a740a3803a) (w 0x82c0508047003e 0x19bc1a8826711e2 0x164051801b07e2 0x3c031801d0066)) (q (w 0x101406e40338002 0x982023c64b14b2 0x18dc5e981310332 0x16dc4a385590b6a) (w 0x23ec08182350022 0xa3c456817308c6 0x6c02382350122 0xb9c00784a1038a))) (q (q (w 0x4019814d19ce 0xd8a023c01d00c6 0x28c1a881d5036a 0x192c37f85fb0d26) (w 0x10cc00d85450b6a 0x16423184910fc2 0x5341738ce7008e 0x18c00780010066)) (q (w 0xa2c1754001803a 0x29442db826504c6 0x217c43b8a33001f 0x12b427782690f52) (w 0x1ab411a801b0002 0x91c1cb8568803b 0x98430c8197092e 0x70409881810bda)))) (q (q (q (w 0x194413f83a70206 0x98c31b85fb128e 0x16d42db82af04ca 0x1fec3d4885f046a) (w 0x13bc00e82e704d2 0x7600d8001095a 0x994131820d1865 0x16b40808779149a)) (q (w 0x151432384ad09de 0x8d42db89470372 0x305444740338f52 0xf02023c00901fe) (w 0x2a4023849705ca 0x7f42f982610d52 0x8341078263037e 0x24dc456873312c2))) (q (q (w 0xcc43f811512d2 0x6e413487a910a6 0x191c31b85fb128e 0x8d42a285b50b6e) (w 0x425684ef0232 0x293a019c01d0036 0x9a418f887f0396 0xce00e80330232)) (q (w 0xbb2023c11716f9 0x65c13040638116 0x9ac2bd408b81c2 0x182c088812303ee) (w 0x7040458003048e 0x194413f83a702e6 0xe5c2ba8b6f050e 0x6e42b482ef0aca)))))) (q (q (q (q (q (w 0x16dc31b85fb128e 0xb9c25684ef0b6a 0x6c3628493046a 0x400e80330232) (w 0x760e082d08007 0x22b41328263074e 0x9a43d4887f051e 0x17ec4a3808b0372)) (q (w 0x13bc2da85b70c6e 0x464001823505ce 0xcc00d8001095a 0x9c06085e88007) (w 0x6da010c49d0042 0x35c07483db0596 0xa2c28e84d4804f 0x1bc36983810067))) (q (q (w 0x84c42f87a90a8a 0x214c132826310ee 0x12b427782690ff6 0x6c24e86c50b5a) (w 0xada048c0010006 0xc0008091063a 0x21dc519887e8123 0x24400d82690ff6)) (q (w 0x62c12083188143 0x164c26d83b1005e 0x28e24e81690532 0x2114429849b10fd) (w 0x24405080a304d2 0x1cda050c0010006 0x2bcc33280a98646 0x28c2c983b102c2)))) (q (q (q (w 0x28415b81e902d2 0x424e80910042 0x4413940218006 0x24600080030042) (w 0x404888f3056d 0x286010814d0006 0x164c1d881610921 0x24415b81690146)) (q (w 0x840a680110142 0x2d4a001c0010006 0x2d4c00140219456 0x2862348b748123) (w 0xa945a085270b89 0x2bcc0fd40c18b2e 0x149c22b83230b92 0x265c5a0810481bb))) (q (q (w 0x1514369802f098a 0x3fe270890c81d3 0x137c555850f01d1 0xc5b980ff005e) (w 0x6a44c440e98002 0x10cc64d87450ea6 0x15142c486d304ce 0x2f042cb8b411302)) (q (w 0x6c06e809101d2 0x2d043a041018006 0x1592082c00304ce 0x414088c235169e) (w 0xc27085b7128e 0x137c5a741158002 0x14a411a8aab0aca 0x4544a38101020a))))) (q (q (q (q (w 0x24407484930b6e 0xc000801b01ba 0x3762938b528123 0x140c383834906fd) (w 0x8601080dd176a 0x3da06ec2130a8d 0x3744208b4100e6 0x1514369802f098a)) (q (w 0x138409784ba80e7 0x3a4287807281d3 0xc039cbb50a4e 0x22e207bc66f0002) (w 0x14141a484df15da 0x14a41bf81ed005e 0x3dc080c18d0312 0xc000801b0042))) (q (q (w 0x24242e140218122 0x3de2cb8b530a4e 0x171208ac59b0005 0x15942ba85c31052) (w 0xb0c2938115046a 0x16dc4a380f716a6 0x171207bc4930006 0x15942ba85c31066)) (q (w 0x2d4c08a82c3046a 0x16dc07b89470a52 0x2ae207bc4930006 0x19bc08282ef1682) (w 0x244010800101ee 0x41600185b7128e 0x1cf208ac9091311 0x4443f68393169e)))) (q (q (q (w 0x149c08a8bc109c2 0x124c2db8947020a 0xc00080f70cde 0x30d2082c0910042) (w 0x13bc11a82ef0f22 0xef404c4111895a 0x156408887f70fda 0x12b42a285b7128e)) (q (w 0x16b400185a30002 0x3dc08281d70cde 0x3a010c0910042 0x1e54424884f046a) (w 0x12b427780210fde 0x400d85ad0b46 0x40018b3f0006 0x32740608c7a801f))) (q (q (w 0xdfc287899705fe 0x151447f8aab0da6 0x6c01784c509be 0x8600882ab01d2) (w 0xc000807305cd 0xc010801b0202 0x2dd2010c00f0002 0x165c5a082cd0442)) (q (w 0x110417d800280e7 0x2a72048c00f0022 0xb9c000809305de 0x165c05080728183) (w 0x159405c873c8143 0x268a05cc5b7128e 0x15d463a8bc10a52 0x24406080a10172))))))))) (q (q (q (q (q (q (q (q (w 0x8424985b7128e 0x3c17380010006 0xbc26f8aaa8043 0x3a40398be10a52) (w 0x3e2048c0110556 0x28ac281898900ae 0x15e039852711da 0x1ce07f8a2b01d1)) (q (w 0xdfc11083491681 0x15c03981ed17c2 0x4400080030122 0xb8a02bc021001e) (w 0x44001844104ce 0x4941774073801e 0x1fbc02b80731072 0x3c17380010042))) (q (q (w 0x3e0008003167e 0x864e985271769 0x6241bf88d3005d 0x149c4e940218042) (w 0x2c7c5d0402f9312 0x113c01789d312b6 0x274a02bc003001e 0x113c02b8b5d0646)) (q (w 0xba02bc003001e 0x3a017cbc10c82 0xaa2039c00313a6 0x62c2308ba10f72) (w 0x3c010802f00e6 0x19ba017c0010006 0x28242ba83f10172 0x15c017807308c2)))) (q (q (q (w 0x400780210926 0x14e45da400f8006 0x2f3a017c00f0043 0xc017829116a6) (w 0x14ac122402f8002 0x3c0178b050646 0x15a40818944805f 0x16dc4a382350d7e)) (q (w 0x1ce4f087f680af 0x124c0df850100ad 0xe4419483be8123 0x2e60be881e8143) (w 0x24dc456820f0781 0x2e427288790afa 0x151434c864710ba 0x15942da86370116))) (q (q (w 0x251c11a8569072e 0x99417840c18b6e 0x16d42fd82af04c6 0x3a611a85b7128e) (w 0x3de0018b410361 0x22c2b4839701d1 0x28407b82350182 0x16dc31b89470036)) (q (w 0x19bc29c84930b6a 0xc007802f16a6 0x400186390183 0x4ac003830481d3) (w 0x89445184750346 0xf2c1c58309126a 0x13f402e86d50fd6 0x30426c8b5301d2))))) (q (q (q (q (w 0xbc000800f0006 0x177c023876280bb 0x1fdc3f787fd0fd2 0x46c049800f0122) (w 0x2840df81d300ae 0xb0c01784930a12 0x1fa2023c05d0646 0x15a409f823514fe)) (q (w 0x15142db86d3128e 0x44417838910ba 0x11c28786d11702 0x124c00780010036) (w 0x1745fa805d005e 0x1fba017c0010006 0xecc3c3404783ea 0x2bdc5a2871f12aa))) (q (q (w 0x99c3f083870e82 0x1ff43f68a51012a 0xd5c00780010fee 0x2104062884680af) (w 0x8d42db89470372 0x994131819c80bb 0x1eb443c809194a2 0x126c04ac2350372)) (q (w 0x13bc2db894700ba 0x292050c5a3095a 0x28402b40a58872 0x3c001800110ba) (w 0xe9c0b9801c80af 0xabc131826504fe 0x17ec4a3808b0372 0xb9c2da85b70c6e)))) (q (q (q (w 0x15c16f801d846a 0x3c00084ad09de 0x83c131833480af 0x23c421c87a10382) (w 0x2545198927115a 0x11c11a80b900ba 0x425684ef10ba 0x151434c800f0b46)) (q (w 0xc02b85b7128e 0x1fb410d8354808f 0x17600e87ef0ffa 0x15c2a28699008e) (w 0x425684ef0036 0x18d2023c02f001e 0x1ce405240a18872 0x8b413387490e96))) (q (q (w 0xbdc357866f1682 0x3c25684ef06ae 0x40018047005e 0x1d410681a0814b) (w 0x30643087ad0eb2 0xfe433782ef179d 0x211c2db89470182 0x43fe8855104a)) (q (w 0x11c017800f0006 0x1fba052c0a50036 0x4052809f00ee 0xbe023802f0006) (w 0x7203bcc2d0dc5 0xbc03b84ad09de 0xc00080470036 0x7442d881ee805f)))))) (q (q (q (q (q (w 0x18bc4a3861f09aa 0x16d42db85ed0da6 0x294413182650a8a 0x1fc43fb87fd0426) (w 0x425684ef0f0a 0x11e00780030b46 0x26c4a38a330129 0x11c03181850b6e)) (q (w 0x15c5b983910926 0x168c25684ef0036 0x75c00780010006 0x400181f3005e) (w 0x175c3ba4047805e 0x6c519887b0012 0x11c4f282f9051e 0x3144274063801e))) (q (q (w 0x98203bc84910aa 0x18dc0fe81c70432 0x22b43d0885b0d32 0x2e42a285b511e2) (w 0x18c337801b1466 0x279411a807705f2 0x7cc023800f09de 0x11e01780010006)) (q (w 0x68c3c3838b03bd 0xa0c08b871f138e 0x1fbc371809302b6 0x18e008814d0312) (w 0x6e413f817305a1 0x98c132808b074e 0x18dc2fd8947055e 0x13bc00d85b50b6e)))) (q (q (q (w 0x12b4031823505ce 0x11c01781d70006 0x7cc02b40638002 0xbc00080030036) (w 0x1a6402e405780c6 0x12b4277801b0a8a 0x18c023800f0002 0xc01781f300ae)) (q (w 0x10143a9402f8002 0x1f4c3f08a5104ce 0xc017800f0036 0xc017800112a2) (w 0x49c00e801a801f 0xbc00084ad09de 0x272a007c00f0006 0x22fc151401d8752))) (q (q (w 0xbe0008003001e 0x9941c082890065 0x218443c865f14a2 0xce2a286d30f5a) (w 0x6c42e802f05fa 0x168c25684ef0366 0x4001849d117e 0x98c0a4402f801e)) (q (w 0x6d43d0820d041e 0xcc1478a3311e2 0x1a6437f80730172 0xbc00d885d0a8a) (w 0x22fc2d184ad09de 0xbe0008003001e 0x6cc07f80a910dd 0x22fc01782b707e2))))) (q (q (q (q (w 0x3c0008003093a 0x7441582c8805f 0xb1c010401d8016 0x229c12083b5031a) (w 0x6cc441801d057a 0x91200ec49d117e 0x82019c32f023e 0xb2426f83c50312)) (q (w 0x5a401986650646 0x1b9a010c49d117e 0xed412082c7031a 0xce24e82bd114e) (w 0xcc003800b01c5 0x4400e8021093a 0x400188bf005e 0x1bbc4e04007801e))) (q (q (w 0x3c24e800700a6 0x1d42000c0010006 0x4068400384ce 0x237c0d74007846a) (w 0x2772005c14d024e 0x2040d58615046e 0x98c07d820303b6 0x66426384cb0bc6)) (q (w 0x234445d87f50fee 0x191c3c287f10fe6 0x26dc2da862f0a8a 0x6c00085b7128e) (w 0x1d4418a8214801f 0x251c11a81b910da 0x42db801b001e 0x9a413388710b46)))) (q (q (q (w 0xab44bf40218002 0x252a017c235112e 0x65c287835318f2 0x99410184d50302) (w 0x21940bf892b0426 0xa1c144828b005e 0x7244f9889702e2 0x3c11a81b90042)) (q (w 0x16d431785450da6 0x16b400d85b7128e 0x15a4124873c801f 0x37c10183d50356) (w 0x6644b984cb01c2 0x22ec3fa87f702ee 0x18bc3f887f311a2 0x16dc4a389b70b6a))) (q (q (w 0x52010c01b0002 0x17ec31b886d04d2 0x42db89470b6a 0xb9c01085ad0036) (w 0x7241dc4015801e 0xb9c01080150067 0x1fa2007c01b001e 0xc341ae807106d6)) (q (w 0x25cc50980fb0596 0x1fd43fb87fd0332 0x16d431787f311a2 0x231c4c785b7136e) (w 0x56007801b0002 0x443682d91659 0x8600a800f0036 0x8d40e4802f04a5))))))) (q (q (q (q (q (q (w 0x66418782e6808f 0x21cc4318021051e 0x8d40dc80470f3a 0x251c00d800f002a) (w 0x16dc31786370bf6 0x5c2007c0010b6a 0x2643f6401582e6 0xd5c5ca866f0d62)) (q (w 0x2d043f884ad00e6 0x10143f740218232 0x1352010c1190042 0x843fe8511053e) (w 0x9a413382630e82 0x1fd43fb821314a2 0x3c25684a30f0a 0x400d85450da6))) (q (q (w 0x23fc4718aa88043 0x52c013866e80a7 0x5746398b5f004f 0x2d9c1de819100e2) (w 0x80c45a879b120a 0x192c52c85450426 0x1bc14685b50c5e 0x27cc08186fb0392)) (q (w 0x21b202bc4a3165a 0x251c11a81b90122 0x16d431780150b6e 0x2c414b85c480bb) (w 0x65c01f850f0576 0x80c45a85ed09aa 0x1514369821304ca 0x542db89470372)))) (q (q (q (w 0x27cc0e485b50c5e 0x225c1458289050e 0xa9c2c44063846a 0x128c44180531082) (w 0xedc65d40538206 0xa9c0de407382a2 0x19bc03988410622 0x207c1ce872f0012)) (q (w 0x213c3ba802900a6 0x40c143828d00c6 0x1740e489f3112e 0x18bc25680570b46) (w 0x8d432586930b6a 0x9a403140538b5a 0x18e59686fb00af 0x15c14687b90ee9))) (q (q (w 0x18c2d1805d112e 0x3c25685ad00a6 0x8411a80010036 0x21b4062887280a7) (w 0x16dc4a382350372 0x574015802680af 0x21741de8075104a 0x192c52c800f0946)) (q (w 0x27cc08185fb19a6 0x22d4038854510f2 0x8d40e488ad0cbe 0x18bc010805300ae) (w 0x9e00d80010b6a 0x9c02884050eb1 0x15c0e488ad04ce 0x6c010823500a6))))) (q (q (q (q (w 0x32c1db40218002 0x116c65d81370792 0x273c03f8036804f 0x1ac631806901a6) (w 0x1b8c4e3809308d2 0xc443f4402b829a 0x45c3f6880d010a 0xde3fa810311ae)) (q (w 0x46401b802b1681 0x1b8c049815b0e3e 0xb9c32586930fde 0x84007800b0002) (w 0x401980048017 0x20fc15c80bc8057 0xcc17385b7128e 0x22c0a6802b11e6))) (q (q (w 0x42da8637046a 0x12b400a800b05ce 0x6c2da862f001e 0xe440bc400b8042) (w 0x2d1416f84bd0766 0x56c1ee871f010e 0x128c3f786e30126 0x151c2628021001e)) (q (w 0x2c3fe85110426 0x6c2a286d30fea 0x462007c7f70002 0x840078037824e) (w 0x6c0158020801f 0x10143a8402b801e 0x14402bc26700a7 0xcc015800b0002)))) (q (q (q (w 0x2e00d800f0042 0x1d1c06182510a31 0x860058001001f 0x226c1ff84570db5) (w 0xa1c3a088a11682 0xae2b08a5104ce 0x143c46282170b1d 0x1762f180c90c9a)) (q (w 0x1e7c219850f13dd 0x17602e82871136 0x1fdc005802b0d59 0xa6c237402b8036) (w 0x1eac528838304ca 0x14945ca40638426 0xac03187fc80d3 0x1fd43f887850fde))) (q (q (w 0xae00d87f70002 0xac13483390ff5 0x121415781cc8057 0x1b040108ca50bee) (w 0x127c3f981990232 0x1b4c3fb801b0426 0x43fa87ef0a8a 0x137c3d140638056)) (q (w 0x31d463b889b1586 0x35c08e406b8ac2 0x2d1416588d707b6 0x46403583dd145a) (w 0x1c7c3258a5900c6 0x1fbc371809302b6 0xac17380010016 0xdc3fb801b0426)))))) (q (q (q (q (q (w 0x84c09c402b8056 0x16d4317826912b2 0xde37d801b0002 0x39c0228353059d) (w 0x65c12e818f13ae 0x80c26a81810d52 0x98c14585f3077a 0x99442f88531926)) (q (w 0x84c1348a51165a 0x16d4369862f002a 0x2c000801b0a8a 0x1bec01b84ad0056) (w 0x1f45de8844808b 0x13ec186804304b6 0x17b435485ff031e 0x217c144828b0be6))) (q (q (w 0x97444940638f52 0x22d40c9819700c6 0x214c109820302b6 0x6c0e4826903ee) (w 0x231c31785fb131e 0xdc256802b0b6a 0x402280050016 0xa1c16b40378e62)) (q (w 0x782022c32514a2 0x1e7c143861b04c6 0x2e1427d850f0682 0x54022886d192e) (w 0x16d4463862f131e 0x2c2d6802b00d2 0xdc010849f0926 0x1db2022c0010036)))) (q (q (q (w 0xa1c146805d1142 0x1b7a034ca51049e 0xc342c7825b0866 0x2ef423d850f1082) (w 0x213c64b881f170a 0x231c4c7806910da 0x124c005802b008a 0x400d80370042)) (q (w 0x78412e86c0808b 0xa1c44981750456 0x2e1428783410f3e 0x231c23d85fb131e) (w 0x11400281c90b6a 0xdc01084930036 0xac00580010b5a 0xde00080510043))) (q (q (w 0x116427804d10a9 0x28cc439897f10d5 0x3f4355404d8426 0x4c40f8029023a) (w 0x40c01f82bb02de 0x82c3a980710466 0x22b434f876910f6 0xa3c47882670c56)) (q (w 0x219443c8c970636 0x18bc00a804d10b6 0xdc010802b0b6a 0x1c3a009c0010036) (w 0x13ec01f8353067a 0x65c12e818f0ba2 0x17b410186550c32 0x218465288b50302))))) (q (q (q (q (w 0xa24145826510e6 0x28cc317898f077a 0x16d4463825914a2 0x84015800b0a8a) (w 0x84c00984ad0002 0xf6c33740138036 0x180c03e83f90032 0x1f2c3e1816f007e)) (q (w 0x8cc12e825f0412 0x296431787530456 0x16d413388ad11fa 0xa3c42d87a10c96) (w 0x21b464b866b0422 0x84015801310f2 0x2174000801b006e 0x1372009c0210036))) (q (q (w 0x42c01d401987fe 0x2143d7803d03e2 0x21841ab8019108e 0x7e200cc0710766) (w 0x29fc03c8513055e 0x65c4358019104a 0x80c14a897f0326 0x21e432f813d0ef6)) (q (w 0x1b4c00281c910c2 0x18bc00a85fb0a8a 0x8401b801b0b6a 0x5540ad80010056) (w 0x560098159004a 0x5400cc2b30cd5 0x4015801b000a 0x1400d80450026)))) (q (q (q (w 0xac00080210026 0x1d4c39c80d48027 0xa3c13381b50ea2 0x4a00ac5450dfe) (w 0x4028802183fe 0x2ea4143887a8053 0x2c20088e11136 0x118a01bc0290026)) (q (w 0x294451987e10082 0x6c01480130056 0x101400a403b806e 0x168c015803b10f2) (w 0x401480130016 0x198c010400b806e 0x560058013029a 0x10143ac866b0005))) (q (q (w 0x4c015821304ce 0xa400d8001002a 0x1d4c1fa88408007 0x118c3ba814f1286) (w 0x21e4436866b1356 0x16d42fd80290006 0x2c0a6801b002a 0xe000802b0026)) (q (w 0x2e2aa80231459 0x2a009c45b0241 0x5bc4ab400b810e 0x1f0c14481f8802b) (w 0x208c0b7892d00f6 0x57c337800b125e 0x2fa43d4885f0012 0x83c106820b10d2)))))))) (q (q (q (w 0x31ca010c2110e66 0x90c0b780238016 0x1da442281630466 0xa344908961112e) (w 0xbc39980210ef2 0x21a4105821112ae 0x217c3fd813917d2 0x6c64987a910e2)) (q (w 0x16d42fd86370c5e 0xa6001800104d2 0xe7445a813518e5 0x18bc00487330422) (w 0xd4c422402b8b6a 0x9940ae80270302 0xac337808b12c2 0xa1c14582890206))) (w 0x1fec003823513e6 0x324c3d4887110be 0x9a42da86370036 0x13c0290002))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1925175),(1,1966135),(2,128657893703713),(3,1116955933533495351),(4,123159732002961),(5,72846267097939445693022353),(6,140212951718164885283699897911573632737298),(7,9335174029561349030002),(8,1761313),(9,1139543211708637341),(10,7890605083945908690594715442364434),(12,4612167936026800939041),(13,46),(14,75264487766638967098302578),(15,132506251952177),(16,234991014590258361637167781125964632738299827395575823),(17,614091105752646538752154542158),(18,123155503128600),(19,9335169517160460345399),(20,1139547060603453495),(22,79168729784345),(23,91278142613983244824535087),(24,8302016736099390718066),(25,4243233054552609906721),(26,67797768039999964398932169738355474454),(28,442401),(35,747791954541025654368450830383),(36,942134),(37,27808651491857247890653210),(39,139104395567159),(41,1121524965176066072),(42,120410952581174),(43,1121524965176066103),(44,9335174030111171944562),(46,626472919717040038660368883744),(47,15503794342),(48,886434588963460076969784696879),(49,2219242882904926513224858605366647205951255954106259464198),(50,4612194978517769216032),(51,7626485627525516440349592288632908),(54,1843357),(55,1117024653010133024),(57,5132066190060021413763101286875251),(65,411078048925831928424744229995170410872866),(69,11437373169107428827143),(70,76473450479741743960539250),(71,1139543211641249949),(73,123155771768865),(75,1121520566727778418),(78,124259512541298),(80,616566985867709923647195406368),(81,76171477306278916260585586),(87,6368958896100940945218756199923752),(90,138548666146840),(91,14315123814493904920648),(93,9335174030111171895410),(95,9335110967620418527346),(97,1139547610090471538),(99,1139547610627768547),(102,62128917127200),(103,614087777295482460293917229088),(108,5720194171258440170273557541175306),(109,343),(110,1657386792527921199),(118,11142887389280432676878),(119,4178485897820030385140889595330592),(120,71946777714159531832676183560560132128),(121,76473708761182573487054990),(122,76473708761182573487054993),(131,9335174019114981834866),(134,1418702608608747552),(135,17530678889124769464139782),(137,856725237610634951045295849498),(138,1139540460244312096),(140,2031674),(147,136904297627681),(148,2535583481010775235092725908193312),(150,58827899101234),(152,1072102621354809038644644683799),(153,15200662114420499152913),(156,747790745615228557737144483887),(157,8892389116448727548018),(160,16617317571327355797035062049118683170),(161,11585118260682304167978),(171,1134973630510661664),(181,15100780697),(183,14351922699557398528015),(189,134152364900451),(192,14905419600110310195234),(195,1035951616198672408),(199,194621209362531),(207,411078048925814595148352666896638757109794),(210,7464233779847732975262146411077666),(218,208915598712892),(220,203417369485362),(221,13097638705629074513992),(231,846827459509671787422628503631),(238,7383589410300383433029353218596896),(241,1013378089771794448),(242,128452353101016640017219596),(243,136904768397426),(244,1058472920723611762),(245,1058472920455176306),(251,1139547055636545569),(252,52174227224088951577941800193437548550),(268,263425989074480637747967627556443557329418740612390922),(270,50180385277453299261444048648640020495),(271,1139547060267057185),(279,318542513075634129344008459559992750850087),(284,123151476768800),(286,282280554095039643588122443794),(293,255045874448277913801855459360),(298,139102986346675),(299,62129386946608),(301,139102919409821),(310,9298172442926432616593),(318,13893181575),(322,170161290346365122795687037594315446894624),(328,9187564045425673199823),(334,76171182126845782951116847),(336,4126125166683064173642484422404038145540980770),(349,1751918947952836614),(351,59488064575352935115827531218038480943),(352,14020088505352818483229),(354,1121528814071767155),(362,76170997614356407949991968),(363,1139547608681250930),(365,63145348291008882482235112238170464272),(366,932329245572735003),(368,255045873156951779398740230154),(371,704545),(372,132506923425997),(378,563012631691485213),(395,136355616923697),(399,9150670551773581107232),(400,5132066191571326370296726236291104),(406,15101288601),(408,626472924181606977408575332384),(422,15052993577442286829597),(425,14942272559708702466054),(434,1504245711217672206),(442,123323420671525002857275424),(456,14698537099),(462,1360130521329647633),(467,1414163272303001611),(472,120410684416114),(491,188022327492678),(493,188022327394326),(496,1085466478122246202),(519,940939013525403961419945697309),(533,134155586650226),(563,1139527816330846322),(573,58830449360938),(580,193520556802080),(583,16980385945),(587,194620672491619),(589,68725987041312),(590,129208120270962),(591,15705358563),(592,15436898419),(593,15705333875),(599,139103321661585),(629,1117025214578606280),(632,8634004027399043727402),(633,32342566095827116572925966),(655,134705409843314),(674,413),(684,1666451723256750181),(688,139104933027954),(693,139104664330354),(697,1711436585662906428),(706,136905641074802),(708,6510313504),(719,3948067152569081397327),(729,9335169526511544615112),(730,432),(731,420),(732,424),(747,68725986557981),(761,15089887040847405711394),(765,3547451),(766,1139540460714762354),(769,3318031),(772,3186971),(780,3187043),(781,4026925088),(784,1612416766616059942),(786,2213825487468602064910),(788,12618036865013211848726),(789,463901001343385614),(791,3547439),(795,3547447),(796,136905372827879),(800,139104932864221),(805,428),(808,32989308665882),(813,9335038901779036323954),(818,129207784521866),(821,4612167936026800947247),(823,1753174),(826,3481935),(830,32438814507037),(831,1135039612953886923),(834,56630687948822),(841,3514715),(854,16643473463),(864,26391433527334),(865,1139547610090717298),(866,139104396075234),(874,132506722214088),(876,76472712258655138790621324),(892,9298280541963685626060),(903,6510215200),(909,4612122917622981722144),(931,1139547610090455154),(943,86322065752118),(948,960732748074450555184060088354),(961,80273610948662),(973,2031768),(975,1139547610761625714),(977,139104932921458),(993,14315123789751940145186),(994,13429788193594314203180),(1001,16711950493),(1020,1139531664151781490),(1030,12765664862997775466522),(1088,9335137985368885264541),(1093,481935743771099215),(1099,481918149437308975),(1100,98967590600758),(1108,11142297321521979711530),(1114,11142315338119512449038),(1118,139104396075240),(1122,3514721),(1123,416),(1126,517972787932512298),(1128,1053968764360220730),(1141,2914855805465093472273),(1143,13893189647),(1144,68723436552224),(1145,139103322202272),(1149,517946946456313882),(1150,481918149437284378),(1156,14831853600),(1166,132506252083360),(1167,139104395829424),(1168,50031738830877),(1169,9335174026808475754610),(1170,1117015862554853409),(1173,126454307012669),(1174,3800385095994014294027),(1175,11437373171306787553299),(1176,76473745587107379573063794),(1187,3449203),(1195,11142315338119445266446),(1196,136355146186807),(1200,16644243511),(1204,11806479189566281744401),(1206,11807033179050565034016),(1208,1053968764360220726),(1214,3481963),(1215,91277847448039477437923375),(1222,109411771653779054783848495),(1223,3416427),(1225,307042983687456028022492430370),(1232,66526963695648),(1243,3449191),(1244,9335174019114646208626),(1246,123709890977992),(1257,16711950540),(1259,481917599077490714),(1280,132506654941360),(1290,136905372786864),(1294,1135039612953886941),(1298,1035948325181448397),(1301,1139539913509298381),(1305,563012079788089376),(1307,12987052816778052313120),(1318,53330273763357),(1319,139104396075212),(1320,62126433886240),(1324,3514711),(1335,13893189767),(1339,9298280541963685781725),(1342,1035945575932575944),(1377,139103053611165),(1380,487304290122605574901487157182466651111458),(1383,130306021105806),(1403,15772278923),(1404,120960977617053),(1407,136905372786914),(1414,120960977617043),(1430,16644915306),(1436,1135039612953878729),(1440,16711778457),(1442,15503843463),(1449,16711868620),(1465,129207784661199),(1474,13355929156955920621615),(1480,129207314800782),(1483,136905574195431),(1485,1121530463808995555),(1489,1080977166776803382),(1492,15101296785),(1495,108202698242195238399959087),(1501,1116991675178483832),(1518,128646484713515),(1522,1630433370859986986),(1524,1117019159478525991),(1534,132506654679185),(1565,9187527986388124172342),(1581,8043708243427744768027),(1593,16644685902),(1604,1139547611097522381),(1609,1117021358501781547),(1618,1135035757279698987),(1649,16644841633),(1651,136904298946720)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2398284 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1b04440819100bd 0x25b414382ad08ce 0x4c3fc8bbb17fa 0x52015c5450c8e) (w 0x225c3e1823304ba 0x98c2da862f0c36 0x1b0400b8062802b 0xe7400a82ad116a)) (q (w 0x9c132802b1046 0x21c442f87fb009e 0x18bc00d8c930f52 0x9a4463898f0b6a) (w 0xa425680030002 0x40c48f865a804f 0x1c47e88451402 0x293414689210416))) (q (q (w 0x324c01480270ef2 0x9a43fd887110a6 0x9e00d80030002 0x225c5c2822902f5) (w 0x171c2e182870a1e 0x2fa401089568053 0x17ec31b862f0272 0x324c3fd80030b6a)) (q (w 0x1fe45dd40218002 0xa2009c01317fa 0x247c56182c90ad6 0x16c0f2402b9402) (w 0x17f40fc86d90a1e 0x64c3fc8063054a 0x2eec038801700f2 0x82c11188b50d82)))) (q (q (q (w 0xcc00988230056 0x56c0128021095a 0x324c49281f702b2 0x9a43fd885f10a6) (w 0x16e431785fb131e 0x9c00285b5118e 0x6c001804f0002 0x860b589608027)) (q (w 0xa344b684af12c1 0x151432380210ef2 0x4c00d82690ff6 0x2ea401687408043) (w 0x78a012c46502d6 0x943b1814f02a6 0x9a410f40258b5a 0x26e2009c0130042))) (q (q (w 0x94412a82d716a6 0x22a2010c7470186 0xa82013c1c3041a 0x16b4001853b11a2) (w 0x26dc3f887850b46 0x18bc01385b7128e 0x1fd43f980130b6a 0x242412a402b8002)) (q (w 0x127c01587470186 0x2bfa016c0130002 0xb4019c4d9018e 0xc00087ef0036) (w 0xab41d3402d8026 0x384497824b0576 0x1d443b483f90cde 0x66401782610f3a))))) (q (q (q (q (w 0x16d42fd86370c5e 0x16dc4a382350372 0x1cc41e402f84ce 0x52c1a980eb01ca) (w 0x1b040ae8071002e 0xab44958181116a 0x225c08182870516 0x1e643a781c913ae)) (q (w 0x99c132802f10c6 0x411a81b904c6 0x16dc4a385b50c5e 0x8400d8013005a) (w 0xcc0098001093e 0x5e00980030002 0xc00980010589 0xae015801a805b))) (q (q (w 0x218c0c3828d112d 0x8d4133801b005e 0x5c00980010056 0x1d1c12a80c28057) (w 0x424f802b0c82 0x274a015c0170026 0xc00b802b1912 0x9c15040178026)) (q (w 0x1fc400d88d10fe6 0x16b4001853b0f0a 0x18bc00080050b46 0x16dc4a389b70b6a) (w 0x4b2015c0170026 0x140158235055e 0x3b2015c0170002 0x4c4130801b0402)))) (q (q (q (w 0x23ec13f810302e6 0x9411a82b3055e 0x18dc2fd89470ab2 0x42da85b70c5e) (w 0x53401588f30022 0x41c4984025802e 0x1d1c06183c304aa 0x424f80250d86)) (q (w 0x4600b80110026 0x4426c87a3005a 0x462008c0030026 0x18bc596801b008e) (w 0x4e00080110b6a 0x9c13182651591 0x1fd446887f30332 0xc29d87850fe2))) (q (q (w 0x16dc4db85b50c5e 0xbc43140178002 0x168c00d8017008e 0x442da862f0026) (w 0xafc03040138002 0x16dc4db800311a2 0xb9c00d80010022 0x24bc15d40178026)) (q (w 0xa3c0cc8769074e 0x11c3ce887310c6 0x5c11a81b90116 0x251c00d801305ce) (w 0x16dc31786370bf6 0x4e00080110b6a 0x5e2a98087159d 0x5c012c3750fd1)))))) (q (q (q (q (q (w 0x186c10582110e3e 0x98c13285f30d32 0x9c13387411682 0x1fcc3fa85b50c5e) (w 0xc3c287f10ffa 0x151400d87ef0d5a 0x19fa00bc0010022 0xdbc1b682cb0c42)) (q (w 0x3b403880250057 0xc3f78017055a 0x16dc4db85450d32 0x66413182650be6) (w 0x6c01387f10ffa 0x1fcc00885b50c5e 0x5e3c280010fea 0x1d0400b84050231))) (q (q (w 0xfe453e401784ce 0x2d0416185530696 0x1de42078844804b 0x2cb43ab816b065a) (w 0x9a443f402d8002 0x8a019c011005f 0x1d5c105801502c6 0x99c478896d0f52)) (q (w 0xcc14781b504d2 0x4c24f8003013a 0x15143238b2d0dfe 0x8e00d80170002) (w 0x9a4429849b1089 0x2092011c0230066 0x19bc015892f043a 0x18dc009849f013a)))) (q (q (q (w 0x1eb400185b7136e 0x18bc00b819910c2 0x21ac31580710b6a 0x6c0008011194a) (w 0x5bc36487c48067 0x2094497898d0b3e 0x57c004800b0cde 0xcc42389210ef6)) (q (w 0x18ac10582110e6a 0x21ac4bf8199004e 0x14ec43987ad194a 0x263c2da86370c5e) (w 0x5c0008011118e 0x1be2013c0030036 0xd42c44037944a 0x17cc0cc892d0432))) (q (q (w 0x1e744268863103a 0x29642da86370d32 0x1bfc14781b50c96 0x98c478820f041a) (w 0xd42b9403b8a8a 0x5421588170aea 0x5d4114825f0be6 0x19bc01b803b112e)) (q (w 0x1a6424f809d012e 0x8c001864b14b2 0x1bfc14781b50026 0x6c478820f041a) (w 0x442a2802704c6 0x1d42009c0170002 0x126c3a54035804a 0x182401f80d9004a))))) (q (q (q (q (w 0x8cc12e87c312ae 0xd447e889702ea 0xa3c0da85b50c5e 0x23c410582670dfe) (w 0x20fa012c54504c6 0x205201ac84d0936 0x5d400a88170936 0x4c0128035112e)) (q (w 0x8c013828f036a 0x42a286ff0006 0xb2009c01b002e 0x1bfc017826904ce) (w 0x1a4c2da85fb0a8a 0x4c00b80110c96 0x211c490877a8047 0x4465280330fa6))) (q (q (w 0x4c00d80170002 0x59c38a40258046 0x316a013c32d19ce 0x543e982db04da) (w 0x14c47e889702ea 0x6d41338969004e 0x4c0118025051e 0x1bfc32380170036)) (q (w 0x1a4c2da85fb0a8a 0x4e00080110c96 0x16dc4db80870055 0x1fcc00180010022) (w 0x287433f842e802f 0x2b40874023822e 0x10e434281131116 0x1ec26280230fda)))) (q (q (q (w 0x1fa42798baf00f2 0x56c0aa871f002e 0x1ff43f780930332 0xc3c2801b0fe6) (w 0x16dc4db864b0d26 0x400282e70022 0xacc4bf40178026 0x9600c886b0047)) (q (w 0x18bc00280170036 0x4c00080110b6a 0x8e0118958802f 0x21ac00fc01f0cd5) (w 0x16d4317802310c6 0x4400186ad029a 0x6c00b80130002 0x49c01280568047))) (q (q (w 0x400885b50c5e 0x4c00b801b0046 0x1c147802e8027 0x11ea003c1190022) (w 0x21c0c7836d061a 0x543e18c730c32 0xa3c478814312da 0x9a442f887f0f52)) (q (w 0x12b408c81c9000e 0x2cb42da85fb0026 0x400885450c8e 0x6443f40078036) (w 0x4400282690ff6 0x5600d80070002 0x1fec43f801f10e1 0x53400d801504d2))))))) (q (q (q (q (q (q (w 0xc0008011000e 0x2e142878638800f 0x1d8c57c87ec802b 0x1b5428f85d70936) (w 0x1ff43f78b971672 0xc57f84a309b2 0x400380130022 0xa2c4c98b84802f)) (q (w 0x23c430d88730f5a 0xb2419d8a150416 0x9945cb8b390b0a 0x231c4c7801704c6) (w 0x2bfc25184930a76 0x4c00880030036 0x285200bc001000e 0x56c0f3871f07c2))) (q (q (w 0x2bfc25184d90fde 0x400380130006 0x231c4c78015002e 0x2bfc2498017000a) (w 0x4c00080030036 0x99c05a4005800e 0x155410584050c36 0x4c00384d90022)) (q (w 0x124200ac0050006 0x1400a814d14ee 0x4c0088001000e 0x10e403240018006) (w 0x1f7c3eb87e50faa 0x692001c0010f9a 0x28cc2a2806f0da6 0xe43ef87e30fb6)))) (q (q (q (w 0x43e687810fb2 0x33a002c4ef0036 0x4cc03e8043119a 0x123c45a86030fae) (w 0x1f943cd862f0302 0x66c0ca82890516 0x84c36085450b6a 0x1f6c3ee806f1466)) (q (w 0xe43ef8bdd0fc6 0x43e687810fb2 0x16002801b06ae 0x1d7c0a5815d0f35) (w 0x10ec24440078002 0x1f92008c64b118a 0x1424d801381e6 0x560008b910faa))) (q (q (w 0x543eb831f0025 0x4e00087cd000a 0x23f44b682dd0e7d 0x1c3b0828d04ee) (w 0x191c00087e30f9a 0x19ba003c01b0a8a 0xb2c39f83db01d6 0x29643f1836f04ee)) (q (w 0x1f7400380d70c96 0xb82003c0010026 0x29c1028207038e 0x1e0c10882890516) (w 0x21c044871d12da 0x191c317800700e2 0x1f643e685450b6a 0x1e00d80010fb6))))) (q (q (q (q (w 0x57c0ab820b0015 0x1f92009c0f50012 0x5638e89690b66 0x1f8c241801305a9) (w 0xc7c3eb401381ea 0x5407a87e50026 0x4e13e85450c8e 0x1f745378be509d5)) (q (w 0x263c13e801317ba 0x43e688c7000e 0x401c80050036 0x95c1a281dc800b) (w 0x125c2b285a501ba 0x17cc13c86a90d9e 0x1b4c3178947033e 0xa2414582750c8e))) (q (q (w 0x29442a285b50b6e 0xa2404140078426 0x84c2da8a510c5e 0x1e0400387cc8027) (w 0x502003c0010fb2 0x70414482750686 0x294406689a10b12 0x1c0f487d50026)) (q (w 0x1e043e684ef095a 0x1f5c00d80010fb2 0x1400087df0fc6 0x560008048800f) (w 0x1f5400bc49b0fc9 0x5424e81e90d8a 0x43eb8001000a 0xec45864007800e)))) (q (q (q (w 0x19a00cc3910f06 0x10d43f280290aea 0x2d1400c87d50936 0x10cc378898f0686) (w 0x16242a288c70e1e 0x1e043e684ad0026 0x6c00087e30fb2 0x2f743ee8005002a)) (q (w 0x1c00d80010fae 0x1f7c18b867c800b 0x1b43b0828d14a2 0x1e00d80010f9a) (w 0x160008039000a 0xc8200cc1eb0039 0x6c19880bf07d6 0xa34528401d800a))) (q (q (w 0x19fc4778624803f 0x8e26c8a150416 0x1f32012c28f0251 0x42c00640278002) (w 0x1994186880d04f6 0xa2c5a9866f15ee 0x186c51586930512 0x1f5410980030c96)) (q (w 0x43ec87df0fb6 0x6c5b98027000a 0x96c3ea40038942 0x11ec3b0822f061a) (w 0x1f74109867d0d82 0x1f7c4b8829d17ba 0x9c001801b0002 0x400e87de8007)))))) (q (q (q (q (q (w 0x7651987e4801b 0x3400087cd0fbe 0x1f92006c0030036 0x1f343ef8a33001e) (w 0xc002801b0002 0x62001c00d093e 0x360018005002a 0x1f643ef8bdd0025)) (q (w 0x12b400087cd0f02 0xe00d800d0006 0x1d82006c2e9149d 0x2c287815f0582) (w 0x82c108871d0aa6 0x2e2a288f10dfe 0x1f9405082910fa9 0x2c1748b52801f))) (q (q (w 0x6c00687e5001e 0x3600087cd000a 0x1242b08b9b0041 0x2ba007c001000a) (w 0x1c6c0d6820d021a 0x1f6402480550faa 0x2a009c7e5051e 0x1f9414780130046)) (q (w 0x1f5c0068bdd001e 0xc00d80010f9a 0x7c3b04003800a 0x43e687df00da) (w 0x36001800b8036 0x84448e81670e39 0x1d84146861b0416 0x1f4c00d80010f9a)))) (q (q (q (w 0xe40068003000a 0x26843f140038002 0x1600180011746 0x1f343e8805d0039) (w 0x6c00a80030002 0x1f5c00087df000a 0x2ea2002c00b0002 0x23aa005c401137a)) (q (w 0x1c743b08bdd051a 0x43e6806d0fa2 0xe4002400d8006 0x17cc1a640058002) (w 0x1c741be89a0801f 0x36c0e740138fc6 0x400187d1022e 0x5bc1b24019802a))) (q (q (w 0xf5c05b83950826 0x2433782d30912 0x19d452c8a370026 0x15142dc864b0d32) (w 0x1f443ec87810faa 0x43eb87e30006 0x1f9416980ee8013 0x15400c866f003b)) (q (w 0x1f4400a80090822 0x43eb801b0006 0x834138800e8013 0xddc5268589041e) (w 0x1f643c0800f8e1e 0x1f5c00d80030fa2 0x1f3400487610fc6 0x443ea40098002))))) (q (q (q (q (w 0xcb43cd40118002 0x6600087db0012 0x2ac05986290cdd 0x9c4671823d0062) (w 0x194452c81d9035a 0x2484084864b0c36 0x1d8414680190faa 0x1f8c3ed800900da)) (q (w 0x43e687d90fa2 0x4a004c0150006 0x1fe4047889917fa 0xc3e8800508b6) (w 0x4e0048001002a 0x1f943ee8bdd0509 0x1f443ec80050146 0x19bc20887e30006))) (q (q (w 0x1d8200cc00100aa 0x6c00c8013001e 0x1e043e68009002a 0x1f8c00187d10fb2) (w 0x63a007c0010fae 0x11ec51b82390376 0x2f743258311118a 0x54046801b0fba)) (q (w 0x1f640028009095a 0x1f5c3f180030fa2 0x5c000800f0faa 0x43eb800f0faa) (w 0x1e0008039000e 0x4ec05d801d0fb5 0x104400187d10072 0x1c00080550cde)))) (q (q (q (w 0xa2004c005002a 0x25f43f2856108b6 0xe43ec85b9004a 0x6c00487dd17ba) (w 0x1f5c3e68015000e 0x30ec45e400f8002 0x1f9429081151246 0x401c853b0936)) (q (w 0x1f540038015000a 0x94406140138002 0x143c24987470f3e 0x126c278847b0fca) (w 0xc4401c8015000e 0x400187d10fba 0x1f5400d801317ba 0x3e00087d7001e))) (q (q (w 0xa342da80f11499 0x54004801b17ba 0x1f5c01c87d90f9a 0x26000800f0ec2) (w 0x243eb80390021 0x26000800f0ec2 0x6c38e82110c35 0x1d8414680390016)) (q (w 0x1f3400380090fa6 0xbd43f2400b8002 0x1d843e6801500b2 0x1400380090fa6) (w 0x16000800b0faa 0x2f745d484330095 0x1f74188801b001a 0x2c3ea8109000a)))))))) (w 0x243e98761051a 0x43e680390fa2 0x70006 0x0))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h32 h55 h59 h61 h79 h95 h97 h104 h108 h114
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u92 := (R u28 Z1394 28)
  have u31 := (R u95 Z1553 95)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u93 := (R u127 (R u95 (R u79 Z1595 79) 95) 127)
  have u91 := (R u127 (R u95 (R u79 Z1598 79) 95) 127)
  have u87 := (R u127 (R u95 (R u79 Z1599 79) 95) 127)
  have good : Claims4 f s2398284 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4081,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1141,(R u108 Z2266 108),Z3384⟩,⟨Z330,(R (R Z1470 u31 31) u61 61),(R u63 Z2399 63),Z3718⟩,⟨(R Z612 u92 92),(R u108 (R u98 Z1827 98) 108),Z2745,Z3874⟩,⟨(R u18 (R Z900 u2 2) 18),Z2025,Z2978,(R Z3983 u91 91)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4111,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1224,(R Z2302 u61 61),Z3521⟩,⟨(R Z403 u104 104),(R u32 Z1516 32),(R (R Z2538 u97 97) u114 114),Z3763⟩,⟨(R Z669 u93 93),Z1882,Z2781,Z3904⟩,⟨Z953,Z2093,(R Z3017 u114 114),Z4009⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4129,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1282 u91 91) u93 93),Z2342,Z3596⟩,⟨(R u65 Z450 65),(R u34 (R Z1729 u2 2) 34),(R (R Z2645 u119 119) u123 123),Z3805⟩,⟨(R u95 (R u79 Z756 79) 95),(R u34 Z1911 34),Z2875,(R Z3924 u93 93)⟩,⟨Z1025,(R u34 Z2134 34),Z3223,(R Z4028 u87 87)⟩⟩,⟨⟨⟨Z275,Z4151,Z275,Z275⟩,(R (R Z1367 u31 31) u59 59),Z2369,Z3644⟩,⟨Z532,Z1778,Z2682,Z3839⟩,⟨(R u79 Z807 79),(R Z1982 u55 55),Z2932,(R Z3944 u91 91)⟩,⟨(R u18 Z1089 18),(R u108 Z2200 108),(R u63 Z3272 63),(R Z4047 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4093,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1155 u31 31) u55 55),(R u108 Z2270 108),Z3441⟩,⟨(R u79 Z341 79),(R u32 Z1501 32),(R Z2458 u44 44),Z3724⟩,⟨Z628,(R u108 (R u98 Z1840 98) 108),(R (R Z2750 u119 119) u125 125),Z3881⟩,⟨(R u82 Z906 82),Z2064,Z2992,Z3993⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4115,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1235,(R (R Z2323 u111 111) u125 125),Z3539⟩,⟨(R u1 Z417 1),(R (R Z1547 u93 93) u96 96),(R u34 (R u18 Z2560 18) 34),Z3774⟩,⟨Z700,Z1892,Z2788,Z3909⟩,⟨(R u28 (R u18 Z972 18) 28),Z2100,(R u108 Z3111 108),Z4013⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4133,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1297 18),Z2354,Z3615⟩,⟨Z472,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2653,Z3810⟩,⟨(R u95 (R u79 Z767 79) 95),(R u98 Z1936 98),(R Z2883 u55 55),Z3930⟩,⟨Z1038,(R u98 Z2152 98),(R (R Z3227 u125 125) u128 128),(R Z4032 u87 87)⟩⟩,⟨⟨⟨Z287,Z4156,Z287,Z287⟩,(R u32 (R u28 Z1401 28) 32),Z2375,Z3661⟩,⟨(R u79 Z543 79),Z1789,(R Z2696 u114 114),Z3847⟩,⟨Z814,(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R Z2938 u59 59) u61 61),Z3950⟩,⟨(R u82 Z1107 82),(R u108 Z2250 108),Z3318,(R Z4053 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4101,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u32 Z1190 32),Z2276,Z3488⟩,⟨Z363,Z1506,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3738⟩,⟨(R Z640 u15 15),Z1866,Z2755,Z3885⟩,⟨Z917,Z2074,Z2998,Z3997⟩⟩,⟨⟨⟨Z139,Z4120,Z139,Z139⟩,Z1245,(R (R Z2328 u111 111) u125 125),Z3553⟩,⟨(R u1 Z424 1),(R u32 Z1620 32),(R (R Z2615 u55 55) u59 59),Z3789⟩,⟨Z711,(R Z1899 u97 97),Z2795,Z3915⟩,⟨(R u28 (R u18 Z985 18) 28),Z2109,Z3195,(R (R Z4017 u87 87) u91 91)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4138,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1319 82),Z2359,Z3620⟩,⟨Z497,Z1754,Z2665,Z3823⟩,⟨Z790,(R u98 Z1949 98),(R (R Z2907 u119 119) u128 128),Z3935⟩,⟨Z1048,(R u98 Z2161 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R Z4038 u91 91)⟩⟩,⟨⟨⟨Z300,Z4160,Z300,Z300⟩,(R u32 (R u28 Z1407 28) 32),Z2379,Z3680⟩,⟨(R u79 Z556 79),(R Z1794 u97 97),Z2710,Z3858⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2010 u111 111) u119 119),(R (R Z2961 u123 123) u125 125),Z3955⟩,⟨(R u82 Z1114 82),(R u108 Z2255 108),Z3327,(R Z4057 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4106,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u32 Z1197 32),Z2294,Z3495⟩,⟨Z385,Z1510,Z2512,Z3758⟩,⟨Z651,Z1875,Z2768,Z3899⟩,⟨Z935,Z2083,Z3010,Z4005⟩⟩,⟨⟨⟨Z185,Z4124,Z185,Z185⟩,Z1254,Z2332,Z3589⟩,⟨(R u65 Z441 65),(R u34 (R u1 Z1666 1) 34),Z2623,Z3799⟩,⟨Z721,(R Z1904 u97 97),(R Z2805 u114 114),Z3920⟩,⟨(R u82 Z1008 82),(R Z2115 u97 97),(R Z3201 u61 61),(R Z4023 u87 87)⟩⟩,⟨⟨⟨Z244,Z4143,Z244,Z244⟩,(R u82 Z1332 82),Z2364,Z3637⟩,⟨Z516,Z1766,Z2678,Z3831⟩,⟨(R u32 Z796 32),Z1959,Z2912,Z3939⟩,⟨(R u18 Z1077 18),(R (R Z2193 u44 44) u59 59),(R u63 (R u32 Z3268 32) 63),(R Z4042 u91 91)⟩⟩,⟨⟨⟨Z316,Z4164,Z316,Z316⟩,Z1452,(R u63 Z2388 63),Z3697⟩,⟨(R u28 Z579 28),(R u34 Z1800 34),(R (R Z2724 u55 55) u61 61),Z3863⟩,⟨(R u82 (R u65 Z859 65) 82),Z2017,Z2968,Z3959⟩,⟨(R u82 Z1121 82),(R u108 Z2259 108),Z3337,(R Z4062 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4083,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z1151 u31 31) u55 55),(R u108 Z2267 108),Z3388⟩,⟨(R u79 Z331 79),(R (R Z1471 u31 31) u61 61),Z2435,Z3719⟩,⟨Z618,(R u98 Z1828 98),(R (R Z2747 u119 119) u125 125),Z3875⟩,⟨(R u82 Z901 82),Z2028,Z2989,(R Z3984 u91 91)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4112,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1227,Z2307,Z3531⟩,⟨(R Z404 u104 104),Z1525,(R (R Z2539 u97 97) u114 114),Z3764⟩,⟨Z671,Z1886,Z2782,Z3906⟩,⟨(R (R Z964 u87 87) u91 91),Z2094,Z3071,Z4010⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4130,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1283 u91 91) u93 93),Z2343,Z3602⟩,⟨(R u65 Z452 65),(R u98 Z1735 98),(R (R Z2646 u119 119) u123 123),Z3806⟩,⟨(R u95 (R u79 Z758 79) 95),(R u34 Z1916 34),Z2878,Z3926⟩,⟨Z1027,(R u108 (R u98 Z2145 98) 108),(R (R Z3224 u125 125) u128 128),(R Z4029 u87 87)⟩⟩,⟨⟨⟨Z276,Z4153,Z276,Z276⟩,(R u32 (R u28 Z1395 28) 32),Z2370,Z3649⟩,⟨(R Z533 u15 15),Z1779,Z2690,Z3840⟩,⟨(R u79 Z808 79),(R Z1983 u55 55),(R (R Z2933 u59 59) u61 61),(R Z3945 u93 93)⟩,⟨(R u18 Z1094 18),(R u108 Z2205 108),(R u63 (R u32 Z3273 32) 63),(R Z4048 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4095,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1182,(R u108 Z2271 108),Z3445⟩,⟨(R u79 Z344 79),(R u32 Z1502 32),Z2459,Z3733⟩,⟨Z637,(R u98 Z1841 98),(R Z2751 u125 125),Z3882⟩,⟨(R u82 Z907 82),Z2065,Z2994,Z3994⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4116,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1236,(R Z2324 u111 111),Z3540⟩,⟨(R u1 Z420 1),(R (R Z1548 u93 93) u96 96),(R u34 (R u18 Z2561 18) 34),Z3784⟩,⟨Z701,Z1893,Z2789,Z3912⟩,⟨(R u18 Z974 18),Z2102,(R (R (R Z3119 u92 92) u123 123) u128 128),Z4014⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4135,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u28 (R u18 Z1299 18) 28),Z2356,Z3617⟩,⟨Z486,Z1746,Z2654,Z3813⟩,⟨(R (R u79 Z772 79) u111 111),(R u98 Z1937 98),(R Z2884 u55 55),Z3931⟩,⟨Z1039,(R u108 (R u98 Z2154 98) 108),(R Z3228 u125 125),(R Z4033 u87 87)⟩⟩,⟨⟨⟨Z288,Z4157,Z288,Z288⟩,(R u28 Z1403 28),Z2376,Z3665⟩,⟨(R u79 Z545 79),Z1790,(R Z2697 u114 114),Z3848⟩,⟨Z816,(R (R Z2006 u104 104) u111 111),Z2946,Z3951⟩,⟨(R u82 Z1108 82),(R u108 Z2252 108),Z3319,(R Z4054 u93 93)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4103,Z88,Z88⟩,(R u32 Z1191 32),Z2281,Z3489⟩,⟨Z377,Z1507,Z2488,Z3739⟩,⟨(R u79 Z645 79),Z1867,Z2757,Z3886⟩,⟨Z922,Z2076,Z3001,Z3998⟩⟩,⟨⟨⟨Z172,Z4121,Z172,Z172⟩,Z1247,Z2329,Z3560⟩,⟨(R u1 Z426 1),(R u32 (R u28 Z1623 28) 32),(R (R Z2616 u55 55) u59 59),Z3791⟩,⟨Z718,(R Z1900 u97 97),Z2799,Z3916⟩,⟨(R u82 Z997 82),(R Z2111 u97 97),(R Z3198 u61 61),(R (R Z4018 u87 87) u93 93)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4139,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1322 82),Z2361,Z3632⟩,⟨Z498,Z1763,Z2670,Z3826⟩,⟨(R u32 Z791 32),(R u98 Z1950 98),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3936⟩,⟨(R (R Z1070 u87 87) u93 93),Z2170,(R u63 Z3265 63),(R Z4039 u91 91)⟩⟩,⟨⟨⟨Z303,Z4161,Z303,Z303⟩,(R u32 (R u28 Z1411 28) 32),Z2380,Z3683⟩,⟨(R Z562 u91 91),(R Z1795 u97 97),Z2719,Z3859⟩,⟨(R u18 (R u1 Z836 1) 18),Z2013,(R (R Z2964 u123 123) u125 125),Z3956⟩,⟨(R u82 Z1115 82),(R u108 Z2256 108),Z3328,(R Z4059 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4108,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u32 Z1199 32),(R Z2297 u61 61),Z3496⟩,⟨Z393,(R u32 Z1513 32),Z2513,Z3759⟩,⟨Z653,Z1877,Z2776,(R Z3900 u87 87)⟩,⟨Z936,Z2086,(R Z3013 u114 114),Z4006⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4125,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1256,Z2333,Z3591⟩,⟨(R u65 Z446 65),(R u34 (R u1 Z1668 1) 34),(R (R Z2641 u119 119) u123 123),Z3800⟩,⟨Z722,Z1905,Z2859,Z3921⟩,⟨(R u82 Z1009 82),Z2117,Z3220,(R Z4024 u87 87)⟩⟩,⟨⟨⟨Z247,Z4145,Z247,Z247⟩,(R u82 Z1334 82),Z2365,Z3639⟩,⟨Z521,Z1768,Z2679,Z3833⟩,⟨(R u32 Z797 32),Z1962,Z2920,Z3941⟩,⟨(R u18 Z1081 18),(R (R Z2195 u44 44) u59 59),(R u63 Z3269 63),(R Z4044 u91 91)⟩⟩,⟨⟨⟨Z319,Z4165,Z319,Z319⟩,Z1455,(R u63 Z2390 63),Z3703⟩,⟨Z593,(R u34 Z1802 34),(R (R Z2726 u55 55) u61 61),Z3866⟩,⟨(R u82 (R u65 Z862 65) 82),Z2019,Z2969,Z3960⟩,⟨Z1126,(R u108 Z2261 108),Z3339,(R Z4063 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4085,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R Z1153 u31 31) u55 55),(R u108 Z2268 108),Z3397⟩,⟨Z333,(R (R Z1473 u31 31) u61 61),Z2450,Z3721⟩,⟨Z624,(R u98 Z1829 98),(R (R Z2748 u119 119) u125 125),Z3878⟩,⟨(R u82 Z902 82),Z2029,Z2990,(R Z3985 u93 93)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4113,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1229 u87 87) u96 96),Z2309,Z3536⟩,⟨(R Z405 u104 104),Z1545,(R u34 (R u18 Z2551 18) 34),Z3765⟩,⟨Z692,Z1887,Z2783,Z3907⟩,⟨(R (R Z965 u87 87) u91 91),Z2096,(R u28 Z3086 28),Z4011⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4131,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1287 u91 91) u93 93),Z2344,Z3613⟩,⟨Z455,(R u98 Z1736 98),Z2647,Z3808⟩,⟨(R u95 (R u79 Z762 79) 95),(R u34 Z1917 34),(R Z2880 u55 55),Z3928⟩,⟨Z1032,(R u98 Z2148 98),(R (R Z3225 u125 125) u128 128),(R Z4030 u87 87)⟩⟩,⟨⟨⟨Z277,Z4154,Z277,Z277⟩,(R u32 (R u28 Z1399 28) 32),Z2371,Z3651⟩,⟨(R u79 Z539 79),Z1780,Z2691,Z3841⟩,⟨(R u79 Z810 79),(R Z1984 u55 55),(R (R Z2934 u59 59) u61 61),Z3947⟩,⟨Z1100,Z2211,(R u63 (R u32 Z3274 32) 63),(R Z4049 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4097,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u32 Z1184 32),(R u108 Z2273 108),Z3447⟩,⟨(R Z349 u87 87),(R u32 Z1503 32),(R Z2460 u44 44),Z3735⟩,⟨Z638,Z1852,(R (R Z2752 u119 119) u125 125),Z3883⟩,⟨(R u82 Z910 82),Z2067,Z2995,Z3995⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4118,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1239,(R (R Z2325 u111 111) u125 125),Z3542⟩,⟨(R u1 Z421 1),(R u32 (R u28 Z1617 28) 32),Z2594,Z3786⟩,⟨Z702,Z1894,Z2793,Z3913⟩,⟨(R u28 (R u18 Z981 18) 28),Z2103,Z3177,Z4015⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4136,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u28 (R u18 Z1303 18) 28),Z2357,Z3618⟩,⟨Z491,Z1751,Z2655,Z3816⟩,⟨Z777,(R u98 Z1938 98),Z2898,Z3932⟩,⟨Z1043,(R u108 (R u98 Z2157 98) 108),(R Z3229 u128 128),(R (R Z4034 u91 91) u93 93)⟩⟩,⟨⟨⟨Z293,Z4158,Z293,Z293⟩,(R u28 Z1404 28),Z2377,Z3668⟩,⟨Z547,Z1791,(R Z2699 u114 114),Z3849⟩,⟨Z818,(R (R (R Z2008 u104 104) u111 111) u119 119),(R (R Z2959 u123 123) u125 125),Z3952⟩,⟨(R u82 Z1109 82),(R u108 Z2253 108),Z3321,(R Z4055 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4104,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1192,Z2283,Z3491⟩,⟨Z380,Z1508,Z2499,Z3745⟩,⟨(R u79 Z646 79),Z1872,Z2762,Z3895⟩,⟨Z924,Z2077,Z3003,Z3999⟩⟩,⟨⟨⟨Z173,Z4122,Z173,Z173⟩,Z1248,Z2330,Z3575⟩,⟨(R u65 Z437 65),(R u32 (R Z1630 u31 31) 32),(R (R Z2619 u55 55) u59 59),Z3793⟩,⟨Z719,(R Z1901 u97 97),(R Z2802 u114 114),Z3917⟩,⟨(R u82 Z999 82),(R Z2112 u97 97),(R Z3199 u61 61),(R Z4020 u87 87)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4140,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1323 82),Z2362,Z3633⟩,⟨(R Z509 u66 66),Z1764,Z2671,Z3829⟩,⟨(R u32 Z793 32),(R Z1955 u104 104),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3937⟩,⟨(R (R Z1071 u87 87) u93 93),Z2185,(R u63 Z3266 63),(R Z4040 u91 91)⟩⟩,⟨⟨⟨Z306,Z4162,Z306,Z306⟩,(R u32 (R u28 Z1412 28) 32),Z2381,Z3684⟩,⟨Z565,(R Z1796 u97 97),(R (R Z2721 u55 55) u61 61),Z3860⟩,⟨(R u18 (R u1 Z838 1) 18),Z2014,Z2965,Z3957⟩,⟨(R u82 Z1119 82),(R u108 Z2257 108),Z3333,(R Z4060 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4109,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u32 Z1200 32),(R Z2299 u61 61),Z3498⟩,⟨Z400,(R u32 Z1514 32),Z2525,Z3761⟩,⟨(R u79 Z657 79),Z1880,Z2778,(R Z3901 u91 91)⟩,⟨Z938,Z2089,(R Z3015 u114 114),Z4007⟩⟩,⟨⟨⟨Z194,Z4127,Z194,Z194⟩,Z1259,Z2339,Z3594⟩,⟨(R u65 Z447 65),(R u34 (R u1 Z1669 1) 34),(R (R Z2642 u119 119) u123 123),Z3801⟩,⟨Z723,(R u34 Z1906 34),Z2871,(R Z3922 u87 87)⟩,⟨(R u82 Z1012 82),(R u34 Z2122 34),Z3221,(R Z4025 u87 87)⟩⟩,⟨⟨⟨Z249,Z4147,Z249,Z249⟩,(R u28 Z1343 28),Z2367,Z3641⟩,⟨Z522,Z1769,Z2680,Z3835⟩,⟨(R u79 Z804 79),Z1971,Z2921,Z3942⟩,⟨(R u18 Z1083 18),(R Z2196 u59 59),(R u63 Z3270 63),(R Z4045 u91 91)⟩⟩,⟨⟨⟨(R Z322 u15 15),Z4166,(R Z322 u15 15),(R Z322 u15 15)⟩,Z1464,(R u63 Z2394 63),Z3706⟩,⟨(R u108 Z598 108),(R u34 Z1811 34),Z2732,Z3868⟩,⟨(R u82 (R u65 Z864 65) 82),Z2020,Z2972,(R Z3981 u87 87)⟩,⟨Z1130,(R u108 Z2262 108),Z3341,(R Z4064 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4091,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1154 u31 31) u55 55),(R u108 Z2269 108),Z3422⟩,⟨(R u79 Z335 79),Z1500,(R Z2456 u44 44),Z3722⟩,⟨Z626,(R u108 (R u98 Z1839 98) 108),(R Z2749 u119 119),Z3880⟩,⟨(R u82 Z903 82),Z2031,Z2991,(R Z3986 u93 93)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4114,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1230 u87 87) u96 96),Z2320,Z3538⟩,⟨Z406,Z1546,(R u34 (R u18 Z2557 18) 34),Z3773⟩,⟨Z694,Z1888,Z2787,Z3908⟩,⟨Z970,Z2097,(R (R Z3092 u44 44) u59 59),Z4012⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4132,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u28 (R u18 Z1290 18) 28),Z2345,Z3614⟩,⟨Z471,(R u98 Z1739 98),Z2652,Z3809⟩,⟨(R u95 (R u79 Z764 79) 95),(R u34 Z1922 34),(R Z2881 u55 55),Z3929⟩,⟨Z1037,(R u98 Z2151 98),(R (R Z3226 u125 125) u128 128),(R Z4031 u87 87)⟩⟩,⟨⟨⟨Z281,Z4155,Z281,Z281⟩,(R u32 (R u28 Z1400 28) 32),Z2374,Z3652⟩,⟨Z542,Z1781,Z2692,Z3842⟩,⟨(R u79 Z812 79),Z1997,(R (R Z2935 u59 59) u61 61),Z3949⟩,⟨(R u82 Z1103 82),(R (R Z2222 u111 111) u123 123),Z3317,(R Z4051 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4099,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u32 Z1187 32),(R u108 Z2275 108),Z3451⟩,⟨Z361,(R u32 Z1504 32),(R u108 Z2474 108),Z3737⟩,⟨(R Z639 u15 15),Z1854,Z2753,Z3884⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2070,Z2997,Z3996⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4119,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1242,(R (R Z2326 u111 111) u125 125),Z3543⟩,⟨(R u1 Z423 1),(R u32 (R u28 Z1618 28) 32),Z2604,Z3787⟩,⟨Z706,Z1898,Z2794,Z3914⟩,⟨(R u18 Z983 18),Z2106,Z3194,Z4016⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4137,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u18 Z1306 18),Z2358,Z3619⟩,⟨Z492,Z1752,Z2656,Z3817⟩,⟨(R u32 Z789 32),(R u98 Z1948 98),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3934⟩,⟨Z1046,(R u98 Z2160 98),(R u63 Z3235 63),(R Z4036 u91 91)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4159,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u32 (R u28 Z1406 28) 32),Z2378,Z3670⟩,⟨(R u79 Z551 79),Z1792,Z2700,Z3854⟩,⟨Z821,(R (R (R Z2009 u104 104) u111 111) u119 119),(R (R Z2960 u123 123) u125 125),Z3953⟩,⟨(R u82 Z1113 82),(R u108 Z2254 108),Z3325,(R Z4056 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4105,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u32 Z1196 32),Z2285,Z3493⟩,⟨Z382,Z1509,Z2511,Z3756⟩,⟨(R u79 Z648 79),Z1874,Z2767,Z3896⟩,⟨Z934,Z2080,Z3004,Z4000⟩⟩,⟨⟨⟨Z184,Z4123,Z184,Z184⟩,Z1251,Z2331,Z3579⟩,⟨(R u65 Z440 65),(R u34 (R u1 Z1663 1) 34),(R (R Z2620 u55 55) u59 59),Z3794⟩,⟨Z720,(R Z1903 u97 97),(R Z2804 u114 114),Z3918⟩,⟨(R u82 Z1000 82),(R Z2114 u97 97),(R Z3200 u61 61),(R Z4022 u87 87)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4141,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1331 82),Z2363,Z3635⟩,⟨Z512,Z1765,Z2673,Z3830⟩,⟨(R u32 Z794 32),Z1958,(R (R Z2911 u104 104) u128 128),Z3938⟩,⟨Z1076,(R (R Z2191 u44 44) u59 59),(R u63 Z3267 63),(R Z4041 u91 91)⟩⟩,⟨⟨⟨Z310,Z4163,Z310,Z310⟩,(R u32 (R u28 Z1413 28) 32),(R u63 Z2385 63),Z3686⟩,⟨(R u28 Z568 28),Z1799,(R (R Z2722 u55 55) u61 61),Z3861⟩,⟨(R u18 (R u1 Z840 1) 18),Z2016,Z2966,Z3958⟩,⟨(R u82 Z1120 82),(R u108 Z2258 108),Z3335,(R Z4061 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4110,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u32 Z1202 32),(R Z2300 u61 61),Z3517⟩,⟨(R Z401 u104 104),(R u32 Z1515 32),(R (R Z2537 u97 97) u114 114),Z3762⟩,⟨(R u79 Z659 79),Z1881,Z2779,(R Z3902 u93 93)⟩,⟨Z941,Z2091,(R Z3016 u114 114),Z4008⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4128,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1271,Z2341,Z3595⟩,⟨(R u65 Z449 65),(R u34 Z1719 34),(R Z2643 u119 119),Z3803⟩,⟨(R u95 (R u79 Z753 79) 95),(R u34 Z1910 34),Z2872,(R Z3923 u91 91)⟩,⟨Z1023,(R u34 Z2125 34),Z3222,(R Z4026 u87 87)⟩⟩,⟨⟨⟨Z261,Z4149,Z261,Z261⟩,(R u28 Z1344 28),Z2368,Z3642⟩,⟨Z528,Z1777,Z2681,Z3837⟩,⟨(R u79 Z805 79),(R Z1979 u55 55),Z2922,(R Z3943 u87 87)⟩,⟨(R u18 Z1087 18),(R u108 Z2198 108),(R u63 (R u32 Z3271 32) 63),(R Z4046 u91 91)⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4167,(R u79 Z328 79),(R u79 Z328 79)⟩,(R (R Z1469 u31 31) u61 61),(R u63 Z2396 63),Z3716⟩,⟨(R u108 Z600 108),(R Z1824 u44 44),Z2736,Z3873⟩,⟨(R u82 (R u65 Z866 65) 82),Z2021,Z2977,(R Z3982 u87 87)⟩,⟨Z1132,(R u108 Z2265 108),Z3382,Z4079⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
