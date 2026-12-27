import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2569478 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 16443154611) (lf 860261) (lf 10201333784)) (node (lf 47832447000599) (lf 106115557138589) (lf 134156727894194) (lf 12483076154)) (node (lf 4362280977) (lf 7315497035) (lf 3383707) (lf 16242221170)) (node (lf 8633859947400709554314) (lf 14564384981) (lf 3342691) (lf 8633859947400709554314))) (node (node (lf 7305658333200028598407) (lf 31339772813337) (lf 15638012073) (lf 10469810204)) (node (lf 84122774184073) (lf 12953518256) (lf 15638143161) (lf 12885819456)) (node (lf 1482921) (lf 62128917192783) (lf 3408183) (lf 1482921)) (node (lf 1433647) (lf 121510733439131) (lf 3375473) (lf 1433647))) (node (node (lf 7453250302387237781643) (lf 12416524441) (lf 1071986469458690218) (lf 14362632278)) (node (lf 102814874558603) (lf 47834058006599) (lf 68727732019293) (lf 15704342606)) (node (lf 819750800901554310) (lf 133605361344659) (lf 3260741) (lf 819750800901554310)) (node (lf 1450033) (lf 121510733455517) (lf 3383707) (lf 1450033))) (node (node (lf 5570453523) (lf 103366643826842) (lf 16040935598) (lf 12214452278)) (node (lf 1812127759) (lf 14564270217) (lf 8658067521) (lf 14630568026)) (node (lf 8560118009301034123400) (lf 12617996333166656897046) (lf 3424599) (lf 8560118009301034123400)) (node (lf 133602945179827) (lf 778331) (lf 14630469648) (lf 133602945179827)))) (node (node (node (lf 1204363) (lf 1396146674501828646) (lf 1908965) (lf 10201464856)) (node (lf 3691175943) (lf 139101174472861) (lf 68727329415221) (lf 12483166266)) (node (lf 352291) (lf 15906611405) (lf 3178789) (lf 917606)) (node (lf 7315234859) (lf 14564384921) (lf 3506535) (lf 7315234859))) (node (node (lf 2885804043) (lf 106115288719529) (lf 13355992207901063921738) (lf 10469900316)) (node (lf 972878684850667668) (lf 811075) (lf 15571026104) (lf 14362001475)) (node (lf 1026919682631073954) (lf 62128917192777) (lf 3522871) (lf 1026919682631073954)) (node (lf 1360113478899417102) (lf 120410684874907) (lf 3539313) (lf 1360113478899417102))) (node (node (lf 1171471) (lf 67624059232299) (lf 1941613) (lf 1335408)) (node (lf 981870491076804746) (lf 98530627489893313900199942) (lf 114852675792889672121417788) (lf 119861129461846)) (node (lf 7046766631) (lf 5973385299) (lf 3342663) (lf 7046766631)) (node (lf 62125695688721) (lf 139103053717661) (lf 3506559) (lf 62125695688721))) (node (node (lf 12013756563) (lf 68723839311931) (lf 70926084186161) (lf 12214640694)) (node (lf 532509) (lf 50033081294923) (lf 3162371) (lf 138553095848026)) (node (lf 58827831894059) (lf 119311441748119) (lf 3359067) (lf 58827831894059)) (node (lf 133602945163411) (lf 14967070935) (lf 15704342544) (lf 133602945163411)))) (node (node (node (lf 1543626759) (lf 101717107957927) (lf 1612345848116297766) (lf 100066027552796)) (node (lf 100615582834823) (lf 9298023808194401697964) (lf 16443662517) (lf 12885540928)) (node (lf 1400995) (lf 44535523139655) (lf 3326251) (lf 133056611369066)) (node (lf 11611234445) (lf 1794139) (lf 3342697) (lf 11611234445))) (node (node (lf 10403029131) (lf 12416639145) (lf 131407546245323) (lf 12214255651)) (node (lf 3959660571) (lf 1679561) (lf 8389615675) (lf 15704342595)) (node (lf 56628540203047) (lf 1728595) (lf 3440955) (lf 56628540203047)) (node (lf 97318524510351) (lf 990912328639266970) (lf 3252619) (lf 97318524510351))) (node (node (lf 3154239495) (lf 11585104750433446281242) (lf 68727060930605) (lf 11677491246)) (node (lf 103914386137229) (lf 13423403142) (lf 139104597278908) (lf 14362132566)) (node (lf 11879653543) (lf 14832804051) (lf 3359055) (lf 11879653543)) (node (lf 97318457409704) (lf 1135028616763703452) (lf 1335312) (lf 97318457409704))) (node (node (lf 99516339658901) (lf 95509714830349899516968988) (lf 13577380161131920359472) (lf 12214730806)) (node (lf 794649) (lf 99740291233316286277107722) (lf 3260675) (lf 15704342624)) (node (lf 129204361732267) (lf 999917878962176150) (lf 3539291) (lf 129204361732267)) (node (lf 8929043885775664726162) (lf 1859683) (lf 85772107743256) (lf 8929043885775664726162)))) (node (node (node (lf 11208351879) (lf 101167352135830) (lf 62129454243913) (lf 10469621788)) (node (lf 118209782145159) (lf 106115490054320) (lf 9298262528114529304756) (lf 12885729344)) (node (lf 10773348927599370633250) (lf 12322848423038629232654) (lf 3457327) (lf 138554706460786)) (node (lf 15906250925) (lf 104576584825608357357895706) (lf 3506539) (lf 15906250925))) (node (node (lf 13624270987) (lf 12416622745) (lf 131407411962027) (lf 12886237248)) (node (lf 6107127827) (lf 1876173) (lf 8255266907) (lf 14630469710)) (node (lf 100617059360903) (lf 102158438020455122562727954) (lf 3350935) (lf 100617059360903)) (node (lf 1071953480082866342) (lf 68725718605853) (lf 3375485) (lf 1071953480082866342))) (node (node (lf 11678113926) (lf 103916399648923) (lf 130307900154029) (lf 138550143057966)) (node (lf 990895282651873428) (lf 14564270279) (lf 1958111) (lf 138552827412566)) (node (lf 11879653513) (lf 16443482325) (lf 3162451) (lf 11879653513)) (node (lf 32439284424723) (lf 6510338135) (lf 12885426192) (lf 32439284424723))) (node (node (lf 30238247673875) (lf 139101174472891) (lf 134706483716307) (lf 12482887738)) (node (lf 4362313753) (lf 128657491853515) (lf 3449251) (lf 835685)) (node (lf 129204361715851) (lf 1777753) (lf 3514795) (lf 129204361715851)) (node (lf 7852204085) (lf 106994141370980030466244642) (lf 105563317338136) (lf 7852204085))))) (node (node (node (node (lf 1138823) (lf 12685090997) (lf 893029) (lf 15369175064)) (node (lf 3691175955) (lf 139101174472885) (lf 134156727763122) (lf 15369453626)) (node (lf 6509764625) (lf 14832738507) (lf 3408159) (lf 16912449637)) (node (lf 1417261) (lf 119311441764505) (lf 3359079) (lf 1417261))) (node (node (lf 92919001325703) (lf 11511056563710483300376) (lf 128108407095464) (lf 15369207836)) (node (lf 101715094462613) (lf 581699) (lf 16376463576) (lf 133053792796736)) (node (lf 1482925) (lf 53331750412305) (lf 3424567) (lf 1482925)) (node (lf 26941189349415) (lf 121510733373595) (lf 3457393) (lf 26941189349415))) (node (node (lf 95118293049483) (lf 7084382990303170461848) (lf 1071986469458493610) (lf 14631067738)) (node (lf 120407060603019) (lf 56630151028807) (lf 114852675792889672658419804) (lf 917582)) (node (lf 1384489) (lf 981902380739747986) (lf 3293509) (lf 1384489)) (node (lf 62125695688749) (lf 139103053766861) (lf 3408255) (lf 62125695688749))) (node (node (lf 10403111059) (lf 103366643761306) (lf 70926084186217) (lf 117659958689846)) (node (lf 1288081172219478030) (lf 15638012041) (lf 8657969249) (lf 128657491050586)) (node (lf 1400875) (lf 12617996333166656798742) (lf 3473751) (lf 1400875)) (node (lf 133603213615283) (lf 6376054863) (lf 786448) (lf 133603213615283)))) (node (node (node (lf 1335435) (lf 1396146674501828630) (lf 1941733) (lf 133051108442136)) (node (lf 5838921751) (lf 139100905971869) (lf 13724904574675183108148) (lf 133053390143546)) (node (lf 417827) (lf 14832738445) (lf 3260709) (lf 16241279078)) (node (lf 4094042157) (lf 14564368537) (lf 3539303) (lf 4094042157))) (node (node (lf 5033287691) (lf 106115288719513) (lf 13355992207901063921706) (lf 133051376877596)) (node (lf 972878684850667656) (lf 630857) (lf 8389615731) (lf 14630469699)) (node (lf 1368103) (lf 62128917192721) (lf 3277113) (lf 1368103)) (node (lf 1360113478899384334) (lf 999920078253867210) (lf 3391859) (lf 1360113478899384334))) (node (node (lf 3154255887) (lf 32439015923739) (lf 68727060930667) (lf 16241680498)) (node (lf 981886983751221386) (lf 98531217785703672605851654) (lf 139104127525053) (lf 14362083414)) (node (lf 3825606697) (lf 7852433491) (lf 3162443) (lf 3825606697)) (node (lf 62126769446929) (lf 139103053652125) (lf 3539327) (lf 62126769446929))) (node (node (lf 14161240211) (lf 68723570860085) (lf 13577380161132188991568) (lf 15369420854)) (node (lf 794653) (lf 58829979639883) (lf 3187075) (lf 827488)) (node (lf 90068884532266470469812234) (lf 122609976631447) (lf 3391835) (lf 90068884532266470469812234)) (node (lf 133603213598867) (lf 14967062742) (lf 917520) (lf 133603213598867)))) (node (node (node (lf 11208302727) (lf 101717107957911) (lf 1612345848116068390) (lf 102265050841116)) (node (lf 118207768879239) (lf 9298010295745849426076) (lf 139104664576181) (lf 117660629778496)) (node (lf 1466531) (lf 12322848423588720623686) (lf 3359023) (lf 138554169589866)) (node (lf 15906218155) (lf 50033349713947) (lf 3391851) (lf 15906218155))) (node (node (lf 13624254603) (lf 12416639129) (lf 131407546245291) (lf 12215148598)) (node (lf 6107144219) (lf 1745097) (lf 8255332459) (lf 917571)) (node (lf 56628003266567) (lf 47834460741651) (lf 3473723) (lf 56628003266567)) (node (lf 97318524477583) (lf 999919527894007962) (lf 3449251) (lf 97318524477583))) (node (node (lf 5301985295) (lf 11585104750433446215706) (lf 110016824868412175078228012) (lf 11677581358)) (node (lf 121508719730837) (lf 1646665) (lf 139104060407996) (lf 128657222615126)) (node (lf 12416524455) (lf 16443416787) (lf 3440975) (lf 12416524455)) (node (lf 105564995944616) (lf 1135028616763637916) (lf 11677319184) (lf 105564995944616))) (node (node (lf 117108525703317) (lf 106115557187765) (lf 1990771) (lf 133053121708086)) (node (lf 532497) (lf 129207314784459) (lf 3285391) (lf 917600)) (node (lf 129205167038635) (lf 972895731106496662) (lf 3318163) (lf 129205167038635)) (node (lf 8929061900174174208146) (lf 63229100089443) (lf 10939990040) (lf 8929061900174174208146)))) (node (node (node (lf 11208417415) (lf 101167352037526) (lf 62129454243881) (lf 117658213859356)) (node (lf 819738705199775878) (lf 106115490054320) (lf 16443580633) (lf 15369502784)) (node (lf 1384611) (lf 53331750412365) (lf 3506479) (lf 1384611)) (node (lf 15906349229) (lf 122610379350227) (lf 3539307) (lf 15906349229))) (node (node (lf 11476885643) (lf 106115288604825) (lf 131407411765419) (lf 639011)) (node (lf 3959644171) (lf 1876181) (lf 8255266875) (lf 786510)) (node (lf 819750800968704162) (lf 133605092925651) (lf 3547567) (lf 819750800968704162)) (node (lf 1071953480082866318) (lf 68725987057749) (lf 3391869) (lf 1071953480082866318))) (node (node (lf 1812127763) (lf 103916399583387) (lf 1067481769849749676) (lf 102266795671606)) (node (lf 990895282651873420) (lf 15638012103) (lf 1949918) (lf 14630518874)) (node (lf 15637815465) (lf 14832803989) (lf 3277139) (lf 15637815465)) (node (lf 63225878470707) (lf 6510338127) (lf 548880) (lf 63225878470707))) (node (node (lf 3691192343) (lf 139100906021045) (lf 134706483716275) (lf 117660227125306)) (node (lf 6509797401) (lf 119860459298954) (lf 3482023) (lf 1876070)) (node (lf 129205167022219) (lf 53332287348821) (lf 3539297) (lf 129205167022219)) (node (lf 7852236853) (lf 128658163130530) (lf 10201186328) (lf 7852236853))))) (node (node (node (node (lf 1204359) (lf 16443187381) (lf 958565) (lf 10201382936)) (node (lf 5838659603) (lf 106115557073053) (lf 133605831098546) (lf 12483084346)) (node (lf 6510092313) (lf 15906480331) (lf 3490079) (lf 16913309820)) (node (lf 3288703019) (lf 14564384969) (lf 3424615) (lf 3288703019))) (node (node (lf 110511187370119) (lf 106115288719541) (lf 1925227) (lf 10469818396)) (node (lf 828746454143238280) (lf 614467) (lf 16376463544) (lf 138551351017536)) (node (lf 1876141) (lf 62127843434513) (lf 3473719) (lf 1876141)) (node (lf 25841409253391) (lf 122610245066955) (lf 3482023) (lf 25841409253391))) (node (node (lf 112711552966797) (lf 1531963) (lf 1062978719843958954) (lf 1335392)) (node (lf 120409073885339) (lf 56630687948871) (lf 114852675792889672658419772) (lf 16241279054)) (node (lf 3288670247) (lf 1089988771796639890) (lf 3162439) (lf 3288670247)) (node (lf 62125695688745) (lf 121510733389981) (lf 3441023) (lf 62125695688745))) (node (node (lf 12013723795) (lf 102816283967642) (lf 62129722695761) (lf 119858981978166)) (node (lf 237593) (lf 8560262142083443769480) (lf 8657969217) (lf 14630649946)) (node (lf 32438747504683) (lf 12617996332616565440534) (lf 3490135) (lf 32438747504683)) (node (lf 102816619585683) (lf 778327) (lf 1875984) (lf 102816619585683)))) (node (node (node (lf 1335443) (lf 1396146674501730326) (lf 2007269) (lf 138548666662936)) (node (lf 100615582834835) (lf 139100905906333) (lf 16980549875) (lf 138550948364346)) (node (lf 811043) (lf 15906480269) (lf 3309861) (lf 16912449638)) (node (lf 11879686315) (lf 14564270233) (lf 3178857) (lf 11879686315))) (node (node (lf 2885902347) (lf 12953526455) (lf 13355992207350703931434) (lf 138548935098396)) (node (lf 972878684850651272) (lf 696397) (lf 8389615723) (lf 786499)) (node (lf 30239724216359) (lf 1712332) (lf 3309881) (lf 30239724216359)) (node (lf 1360112928808026126) (lf 999920078253867162) (lf 3424627) (lf 1360112928808026126))) (node (node (lf 43433863553039) (lf 67623924883483) (lf 62129722712109) (lf 16912769148)) (node (lf 103914386186389) (lf 98531217821732469624815622) (lf 139104597410012) (lf 14362124374)) (node (lf 7046832169) (lf 7852466261) (lf 3244363) (lf 7046832169)) (node (lf 106114751783085) (lf 1135028616763703500) (lf 10200743952) (lf 106114751783085))) (node (node (lf 14161436819) (lf 68723570860077) (lf 13577380161132188991536) (lf 12214648886)) (node (lf 204817) (lf 58829174300683) (lf 3195139) (lf 1876064)) (node (lf 102816082665643) (lf 999917878962176198) (lf 3473755) (lf 102816082665643)) (node (lf 6863008549520194945170) (lf 6510321753) (lf 16241278992) (lf 6863008549520194945170)))) (node (node (node (lf 13355786375) (lf 100617327796375) (lf 1612345298024710182) (lf 105563585773596)) (node (lf 118209782161559) (lf 9298023808193998979228) (lf 16980549845) (lf 119859653066816)) (node (lf 1859747) (lf 12322848423588720623630) (lf 3408175) (lf 16241279088)) (node (lf 12685025453) (lf 104576584825608357357961290) (lf 3441003) (lf 12685025453))) (node (node (lf 10403045515) (lf 106115288703129) (lf 130307900334283) (lf 12483584058)) (node (lf 50031738724379) (lf 1876169) (lf 8255332443) (lf 16912449603)) (node (lf 100617059377319) (lf 63227757748243) (lf 3522875) (lf 100617059377319)) (node (lf 131403519221927) (lf 1810525) (lf 3187075) (lf 131403519221927))) (node (node (lf 9597698182) (lf 11585104749883086422042) (lf 139104127639757) (lf 117659421818926)) (node (lf 846763051944411276) (lf 7047028807) (lf 1056891) (lf 14362214486)) (node (lf 15637749927) (lf 14832836821) (lf 3457359) (lf 15637749927)) (node (lf 1466419) (lf 1826911) (lf 12214255632) (lf 1466419))) (node (node (lf 954862087250813074) (lf 106115557187757) (lf 13651140117479000129586) (lf 138550679928886)) (node (lf 794641) (lf 120410282221707) (lf 3293443) (lf 16241279072)) (node (lf 129204227498123) (lf 999917878962077846) (lf 3375457) (lf 129204227498123)) (node (lf 3825639475) (lf 106993846205060452603936802) (lf 100065759117336) (lf 3825639475)))) (node (node (node (lf 13355901063) (lf 100617260679318) (lf 13282128667113555558440) (lf 119857237147676)) (node (lf 963870386017198226) (lf 12953551032) (lf 16443580601) (lf 12885737536)) (node (lf 1417379) (lf 62127843434573) (lf 3522863) (lf 1417379)) (node (lf 15906218125) (lf 122610379350219) (lf 3178861) (lf 15906218125))) (node (node (lf 13624369291) (lf 12953526441) (lf 129207851638955) (lf 1335374)) (node (lf 6107127819) (lf 125358554317000) (lf 8255135803) (lf 1876046)) (node (lf 783718705347707014) (lf 133605361377491) (lf 3178821) (lf 783718705347707014)) (node (lf 1071953480082833550) (lf 68725987057741) (lf 3416479) (lf 1071953480082833550))) (node (node (lf 5570224147) (lf 102816351084699) (lf 1135037413527748780) (lf 105565330604086)) (node (lf 990895282651824268) (lf 13490512009) (lf 8658067569) (lf 14630559834)) (node (lf 15637881001) (lf 1761367) (lf 3342675) (lf 15637881001)) (node (lf 92487031319405306755432466) (lf 794719) (lf 638992) (lf 92487031319405306755432466))) (node (node (lf 5838675991) (lf 139100906021037) (lf 134706483585203) (lf 119859250413626)) (node (lf 6509797393) (lf 128657491845258) (lf 3514795) (lf 15705350250)) (node (lf 6862972516324592599178) (lf 53332287348809) (lf 3162467) (lf 6862972516324592599178)) (node (lf 12416622771) (lf 133056209641634) (lf 117657945423896) (lf 12416622771))))) (node (node (node (node (lf 1335431) (lf 16443220149) (lf 1876195) (lf 128653061865496)) (node (lf 47832446984211) (lf 139101174472877) (lf 2007157) (lf 128655343566906)) (node (lf 319523) (lf 13758980237) (lf 3522847) (lf 15704342630)) (node (lf 4094009387) (lf 119311441666201) (lf 3457383) (lf 4094009387))) (node (node (lf 109962438189190) (lf 12416639157) (lf 58830516477995) (lf 128653330300956)) (node (lf 972861642219094152) (lf 680003) (lf 16376332472) (lf 639043)) (node (lf 1876149) (lf 62128917192781) (lf 3506487) (lf 1876149)) (node (lf 1360113478899417126) (lf 122610245001371) (lf 3506545) (lf 1360113478899417126))) (node (node (lf 112161729912970) (lf 33539064422427) (lf 1071985919098699946) (lf 15704809578)) (node (lf 120409073868939) (lf 56630151012359) (lf 114852675792889672658288700) (lf 16912449614)) (node (lf 3825541159) (lf 1089990970819895442) (lf 3211591) (lf 3825541159)) (node (lf 62126769446959) (lf 139103053766813) (lf 3473791) (lf 62126769446959))) (node (node (lf 14161207443) (lf 1548349) (lf 62129722695729) (lf 12214599734)) (node (lf 237585) (lf 1663051) (lf 8657838145) (lf 133055537627226)) (node (lf 32438747488267) (lf 122610110882003) (lf 3539287) (lf 32438747488267)) (node (lf 133603213631667) (lf 778319) (lf 835600) (lf 133603213631667)))) (node (node (node (lf 89070240874630) (lf 1396146124410372118) (lf 1612345848116297798) (lf 10940022812)) (node (lf 118207768879251) (lf 7084401006900703232156) (lf 16443662549) (lf 12885450816)) (node (lf 1368227) (lf 8707854109071898132620) (lf 3309867) (lf 15704391786)) (node (lf 12684992683) (lf 977398781112287384) (lf 3309929) (lf 12684992683))) (node (node (lf 5033517067) (lf 101717107875993) (lf 131407546245347) (lf 11678277678)) (node (lf 1269787) (lf 11953940565911115726914) (lf 8389615707) (lf 835651)) (node (lf 30239724199943) (lf 1712328) (lf 3391803) (lf 30239724199943)) (node (lf 97318524510375) (lf 999920078253801626) (lf 3309941) (lf 97318524510375))) (node (node (lf 3154239499) (lf 11585104750433446281258) (lf 68727060930637) (lf 105564793733166)) (node (lf 121508719730843) (lf 118210990497927) (lf 139104597409980) (lf 15369683030)) (node (lf 7046897705) (lf 14564368595) (lf 3342667) (lf 7046897705)) (node (lf 106114751783081) (lf 995415378645057692) (lf 10469212176) (lf 106114751783081))) (node (node (lf 86321931657363) (lf 68723570860061) (lf 13577380161132188794928) (lf 128655075131446)) (node (lf 532505) (lf 99739700883462732043010058) (lf 3227907) (lf 835680)) (node (lf 96218878664843) (lf 8191327264458147414166) (lf 3490139) (lf 96218878664843)) (node (lf 8929061901273753084066) (lf 106390194929471084095537232) (lf 16912449552) (lf 8929061901273753084066)))) (node (node (node (lf 10134610055) (lf 101167352135846) (lf 1908841) (lf 10469531676)) (node (lf 118209782145171) (lf 1581121) (lf 16980549813) (lf 12885688384)) (node (lf 827437) (lf 12322848423588720590862) (lf 3440943) (lf 16912449648)) (node (lf 11879686285) (lf 104576584825608357357961242) (lf 3457387) (lf 11879686285))) (node (node (lf 11476787339) (lf 12953526453) (lf 130307900334251) (lf 12885426211)) (node (lf 3959644179) (lf 1745101) (lf 8255332411) (lf 14362001486)) (node (lf 100616656707719) (lf 102158438002440724053245970) (lf 3309885) (lf 100616656707719)) (node (lf 792729753094504590) (lf 68725987057755) (lf 3219847) (lf 792729753094504590))) (node (node (lf 11678113930) (lf 103916399648939) (lf 139104127639725) (lf 11677728814)) (node (lf 990878240020267148) (lf 7047159881) (lf 210015311839326) (lf 133055269191766)) (node (lf 12416589993) (lf 16443449557) (lf 3490127) (lf 12416589993)) (node (lf 32439284441139) (lf 6510338139) (lf 12482723856) (lf 32439284441139))) (node (node (lf 1237015) (lf 106115557187741) (lf 13651140116928103333938) (lf 105565599039546)) (node (lf 794689) (lf 129207314768011) (lf 3326211) (lf 16912449632)) (node (lf 129205167055019) (lf 999917328870719638) (lf 3490145) (lf 129205167055019)) (node (lf 4094107701) (lf 106994141352965631956762658) (lf 102264782405656) (lf 4094107701)))) (node (node (node (lf 13356032135) (lf 1515577) (lf 13282160193960214593576) (lf 10469769244)) (node (lf 963870385950048390) (lf 12953551024) (lf 16443449529) (lf 128655746220096)) (node (lf 1417385) (lf 53331750412361) (lf 3277107) (lf 1417385)) (node (lf 8707709976289488486540) (lf 121510733439179) (lf 3285391) (lf 8707709976289488486540))) (node (node (lf 13624500363) (lf 12953526425) (lf 1071986469458690250) (lf 14362001443)) (node (lf 6107389979) (lf 1630279) (lf 2072701) (lf 835662)) (node (lf 819747502366670982) (lf 133605092909203) (lf 3227973) (lf 819747502366670982)) (node (lf 1071952929991475342) (lf 139103053766869) (lf 3359103) (lf 1071952929991475342))) (node (node (lf 5570256915) (lf 103366643826858) (lf 16040943791) (lf 12214362166)) (node (lf 221199) (lf 15638143177) (lf 8658067553) (lf 15369715802)) (node (lf 15637749897) (lf 12617996333166656897094) (lf 3359063) (lf 15637749897)) (node (lf 102816619602099) (lf 6376087631) (lf 14362001424) (lf 102816619602099))) (node (node (lf 30238247673863) (lf 139100906021021) (lf 134156727894226) (lf 12483035194)) (node (lf 6510092317) (lf 1679437) (lf 3547567) (lf 1876080)) (node (lf 8633913991695816810658) (lf 53332287348761) (lf 3309923) (lf 8633913991695816810658)) (node (lf 12685058227) (lf 827491) (lf 119856968712216) (lf 12685058227))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c6e2f181c90cad 0x193a229c40308a5 0x176238ec1c90396 0x71e38e85d3038e) (w 0x1c7619083db0625 0x145a2c1c5c10b05 0x1c862c2871f8b66 0x19fa391c0af04c1)) (q (w 0xe1c15e4725817e 0x144e2e085128e4f 0x140628085bf09ad 0x135c2ba85c10b7d) (w 0x1cae27d85868e53 0x17042d0472d882a 0xc3c15e45bf8b7e 0x141e27f8506861f))) (q (q (w 0x69a397c177037d 0x144c2d047318262 0x17262e484d68e67 0x19f239ac09306e9) (w 0x6a239bc4b90976 0x3cc2f1473982d2 0x99c391473b81ee 0x1cf60fe81ec8e47)) (q (w 0x1cfe0c78193099d 0x12a23a0c28901b5 0x123424147438712 0x1a9413b868c8e8b) (w 0xa2413f86768e8f 0x15e42bb47478e8e 0x15562d285548aef 0x1d2626b83170b8e)))) (q (q (q (w 0x146c2abc5790aad 0x13e627c85228a37 0x1a322b4c5c10ad1 0x14ba3a5c67d095e) (w 0x140e281852f8b7a 0x3a3a6c4e10ded 0x15a42dc46438c86 0x18e631c800e8e9f)) (q (w 0x3a322c645001d 0x65414946358c6a 0x135a3a8c29d0542 0xe0c39345c58b8a) (w 0x1c9e19e836c8707 0x149a3a9c4fb0a31 0x1034266475589fa 0x16cc2b047578816))) (q (q (w 0x157e2e0855e8ac3 0x171a319c633001d 0x146626b85190b4a 0x13fc28e47598356) (w 0x5be0b781ba8a3b 0xa1c3adc1cd053d 0x1d7e1e182bc8ebb 0x16ea3b0c55f0ae9)) (q (w 0x13f428247638b7a 0x14161c484a689fb 0x193432c81cd0251 0x13cc28f47658e0a) (w 0x19620eec50b03ba 0x4a2279c765039e 0xaba28fc6cf0c82 0x103426746418a7a))))) (q (q (q (q (w 0x193409446598816 0x1234253464d8e0a 0xa6c0c6825e8ecb 0xec12f476784ea) (w 0x5dc221476984c2 0x1db629785208ed7 0x12023b7c20f04a2 0x17042a84771891a)) (q (w 0x15ae2de856a8aa3 0x158a2e0c48d0945 0x1c7c29147738e56 0x1a1c25e86e28a47) (w 0x18bc007471f8e6e 0x18f631e800e8c5f 0x1cde203840d08fd 0x97a09ec10f0279))) (q (q (w 0x12923bac27303be 0x8623bbc409081a 0x168a3bcc08d03ca 0x66c22145a389f6) (w 0x16cc2d6477b831e 0x1dfe0a9813a8efb 0x13a2291c5230359 0x46400085090b6a)) (q (w 0x1e0e2de85aa8f03 0x23c2c1690359 0x1452274c4eb09d2 0x43c09d44eb8b7a) (w 0x1e1e09881ac8277 0x105227fc4ff0a69 0x101c1fe45358262 0x9a434843fd822a)))) (q (q (q (w 0x13ee27d85248f13 0x1e2e01d803d088d 0x111a1f3c3e70d75 0xf9a01cc0370072) (w 0x1db410443dd87ba 0xefe1df875e87cf 0xdbe1c1808f06dd 0x98a275c4eb0b55)) (q (w 0x12c2f145ab8742 0x1db62d285968ebf 0x1e360c781950375 0x94227dc4fb0b0d) (w 0x16f42c9458783b6 0x16523c7c5210b27 0x93a2cac5ad0b66 0x1ccc0d445ad89fe))) (q (q (w 0x1e4609882088e67 0x14f629e85b50ab1 0x13422a5c5b50a95 0xcf41d9455984f2) (w 0x1e56225846e8f27 0xaf22c2c5b30b09 0x65414745b386aa 0x104c27d820c8f2f)) (q (w 0x1e6620b84a889f7 0x108a121c1fd0485 0x1e6e25184a702ba 0x4f23cec15b0951) (w 0x3a3cfc21902a6 0x80c14f45f38be6 0x117c1fd47a18542 0x75c0ec87808f47)))))) (q (q (q (q (q (w 0x10c14280d48f4b 0x46e08d800e8f4f 0x129210ec1e70439 0x79c13247a9882e) (w 0x1eae13a826284cb 0x1eb615081950539 0x1a921fdc40707f5 0xf4a3d7c4df09ce)) (q (w 0xeba1e8c3d1056e 0x1cd21e9c3c305e6 0xd6423f47358706 0x10841c284a28f63) (w 0x128c0ae84a68f67 0x7760ee811882bb 0xece1d983030759 0x1bca3dac1e70909))) (q (q (w 0x15ac2e147b789ce 0x10a21cac4d7072a 0xe623dcc4ad0896 0x1eee25c82eb0166) (w 0x15b62cb85a50ad9 0x165e2e680e70be1 0x169625783b70731 0x12023dec455087d)) (q (w 0x1d542b247bf83ce 0x11aa3e0c20b0eab 0x5ec13247c38642 0x1f1e0a8813c8f8b) (w 0x135a3e4c48f08fd 0xb441b947cb8b86 0x4dc117821a8f9b 0x1f4613b829c8f9f)))) (q (q (q (w 0x135c2dd85bd0b85 0xa2414e45bb8986 0x170e2dc84c48b7b 0x15923e9c3f1088d) (w 0x13fc2e545658af2 0x1f5e26b82550fab 0x14a2168c2d106d9 0x82c2e585298a76)) (q (w 0x741b8453b89ae 0x22c105401d86da 0x1f6e10f82a08fb3 0xb423eec529041d) (w 0x6c09e401d803a 0x135a168c2170432 0x14fc15745bf8b7e 0x16c41be837b0a7f))) (q (q (w 0x1ca639483ee8fbf 0x8623f0c48d0999 0x2fc12a449f893e 0x1f8e0aa842284ab) (w 0xfba3f2c0bf0731 0xaba3b0c3630ec2 0xfc423f45438a86 0x14f629e82ae8fcf)) (q (w 0x135a2b7c5790add 0x87c3ec45798faa 0x10fc01f82fa8fab 0x15e412847e98882) (w 0x86400d82168af3 0x1fb611684a68fd7 0x7ca1fdc11507f5 0x43c0a041f38226))))) (q (q (q (q (w 0x126620684988283 0x5f20f8c11303e1 0x4440bf417d8222 0x606088818082ff) (w 0x7ba09fc10f027d 0x44c0f641ef8226 0x116e205845a83db 0x1172211c4090845)) (q (w 0x44c39e445d8816 0x1e4e1f487928e7b 0x1e8a3bfc10f0efd 0x13943db47a3822a) (w 0xb3615182cc8f6f 0xbba178c2a505e1 0x4240b542ef854a 0x1076200841c82d7))) (q (q (w 0x122a20fc401083d 0xa9c19c448b880a 0xcde15383368673 0xb22165c2a30595) (w 0x4341fb42c98546 0xfd608683f487ef 0x1f3a1fcc10d07f1 0xf5c2d247cf8122)) (q (w 0x16961ec876087af 0x227ac4f50001 0x13b400044f789ee 0x13be277800089db) (w 0x462000c4f10001 0x142c08c44f18a12 0x46628681188a13 0x135a157c541055d)))) (q (q (q (w 0x171c26b450b8b96 0x14362da857c89af 0x13b22a0c5b50a89 0x16c427744ed8b6e) (w 0x14fe2d8853e89df 0x1422000c59f0001 0x167c15745098b3e 0x13d62b984f4855f)) (q (w 0x14422a1c5730a85 0x14e427b45118a72 0x43e087800e89ef 0x3a08ac115001d) (w 0x44c00741118222 0x47608e800e8227 0x3a29cc64b001d 0x183c00745458c92))) (q (q (w 0x15f6323800e8ae7 0x4a2007c5d1001d 0x2c0944007800e 0x3600681288017) (w 0xfd2094c2a907ed 0xaa41fc43f58552 0x4a61ff812887ef 0xfda1fac3ff07e9)) (q (w 0x101c3d143f787fe 0x167e109873c87f3 0x44a2d8c0130279 0x6022dac00b000e) (w 0x1c8c1cb45b78076 0x16fc23745c7898e 0x17461a887b08b97 0x183e24083530909))))))) (q (q (q (q (q (q (w 0x191e268819b08b5 0x1eea324c56b0f95 0xcc43f343b98772 0x19e03383428c97) (w 0x120a391c06d0685 0x9e426947618662 0x172e22585ca8f47 0x1f6a3d8c21f0539)) (q (w 0x64c22e47bb8382 0x1f9e04083608fb7 0x163a3f7c019021d 0x13dc2c8458f8a86) (w 0xa740ca81d08b23 0x99c14e47f18542 0x1d2616287488fe7 0x13322dfc5bf08d5))) (q (q (w 0x14f419b46478c8e 0xe561758394866f 0xaf229ec3210e51 0x2aa394c3c90796) (w 0xfd423a47f582be 0xac00884f68fef 0xce42ae83170626 0x1761af836300ba)) (q (w 0xbc22aec2810015 0x1fe618b83130056 0x98a2e9c0f50ba5 0x30413147fb84f2) (w 0x1ac1a247fd82f6 0x6342db4345875e 0x5cc22e45b784c2 0x98a3ffc447087e)))) (q (q (q (w 0x85a400c27502e6 0xf0415e480383ce 0xc243ed43c1878a 0x19023edc43f088e) (w 0x1072402c7f90a96 0x8b414d441d8b1e 0xcd40428364900f 0xe141c082bc810b)) (q (w 0x202601d817c866b 0xeee1dd837b07dd 0x202e1c6838b0579 0x195a406c23f0541) (w 0xd141d545d38ba6 0x203e11f829c868b 0x12a2408c4550579 0x89c2524813847e))) (q (q (w 0xbcc3de4815892e 0x125c13d84d08f7b 0x134c12d8444902f 0x96e17983d308aa) (w 0x7c240cc3e909b5 0x206e12f826300d2 0x96e3de84d904b5 0x111240ec4f70a9d)) (q (w 0x81c24c481f87fa 0x127e24f84809043 0x208e0f3817304bd 0x72412c3bf0fc1) (w 0xbc21b6c36d05b6 0x441568333103a 0xc5c02e835f0056 0x15d42a8855f0e3a))))) (q (q (q (q (w 0xae19083ef0b4a 0x1f84267827f079d 0x1c8c240405d891a 0x9d414d42ad88fe) (w 0x1c8e0f382d08667 0xb2a40ec15b0845 0x12543cd42ab8556 0x125415e42cb8566)) (q (w 0x20a622b84ce904f 0xf3a3f3c37f0fcd 0x8b414e482b8566 0x150c2d7848a905b) (w 0x1f120fdc1fb069a 0x25c1b8434d818e 0xcec3e4448b867e 0x13240fd84c28677))) (q (q (w 0x13260ff81ec83f7 0x94a2a1c497094d 0x66426745af89fe 0x1f261ab84988f8b) (w 0x48c0e8482f894a 0x12c432d48318242 0x2dc05d84f69067 0x1f9625e87e4906b)) (q (w 0x20de05c80bd09e9 0x19ac006800b0c65 0xd3c23f4633800e 0x7fc268483986ae) (w 0x19e1a780669077 0xbea41ec1e304bd 0x20fe2238441060a 0xa82319c66b0c65)))) (q (q (q (w 0x8d414e48418476 0x192e32587b89087 0x2116131806904bd 0xc74189830108d5) (w 0x160c2d085890aae 0x19fc0f386f4863b 0x7c2235c4b10956 0x5a439948478402)) (q (w 0x7fc14a47338f2a 0x212603281128f2b 0x121423f820103d9 0x213619e84849097) (w 0xcf423f82010909 0x61e0c38780909f 0xcf442781ed0909 0x44408781be909f))) (q (q (w 0x214608285fe837f 0x214e33f81690de1 0x175a1f3c3e704a1 0x14740d348558392) (w 0x21660ed820890af 0xffe15483ff0f01 0x1e0616f82db06e9 0x111242dc04d0355)) (q (w 0x217617983af0612 0x1bba42fc19b08b9 0x9ac12748618262 0x12343df486383ae) (w 0x111412b81ec8f7f 0x1334267830303fe 0x95c222486588aa 0x219e26684cf073e)))))) (q (q (q (q (q (w 0xeba2d5c4cb0b55 0x136a434c44709b2 0x21a2218c431074a 0x16ae2d584d104b2) (w 0x95c26d839b09a1 0x219c21885ab0866 0xb7c15684a50e7a 0x1b443282bd066a)) (q (w 0x20e4246848108fe 0x7b4433805c8867 0x20e421981270816 0x120423f806d10ca) (w 0x9f42674433891a 0x7f420485b508ae 0x129c0ae84a30e7a 0x120423f806d0866))) (q (q (w 0xc142234433891a 0xd9c15645ab8882 0x11fc21d82f309b6 0x12c2ee443b9072) (w 0xc842ee486580a6 0x219e3d784710656 0x178c26e832508e1 0x168443386f70d76)) (q (w 0x105c0e381a90a26 0x1b520e3c5d310ca 0x12bc04586e50f26 0x1d4c27c84d7041e) (w 0x4c427081ad0a2e 0x19c435087090e2e 0x174c43283dd038e 0xa6c21d848103aa)))) (q (q (q (w 0x58c0bb825d04ae 0x20e415e84a10866 0x4840f6815b0812 0x11fc03682df0846) (w 0xa8414a41c78902 0xc2418680d781ae 0x10ee4308666852b 0x1114181830701ad)) (q (w 0xab41c48075052a 0x1284219885d04c6 0x4840f6815b023e 0x1364240806d0846) (w 0x20e416f82bd0b56 0x176206bc40908fe 0xa5639d869701ea 0x35c12c83078536))) (q (q (w 0x1204036812103da 0x71c250842302b6 0x111206bc47f05be 0x9042da845902e6) (w 0xac415c82f3071e 0x3dc34d41c783fa 0xaf411f85138dda 0x1b439e81c7071e)) (q (w 0x12404e80208a2f 0xd7c2b185550632 0xc52010c379058a 0x824292855500a6) (w 0x1b5436581310642 0x87c01086630caa 0x2043e087e68043 0x1bbc3368605013b))))) (q (q (q (q (w 0x1d543f347938da2 0x1adc2fd81310412 0x8435d86530cc2 0x44c22f877f0f26) (w 0xb9c1d282f709b6 0x1b410f833103aa 0x1aec04e85fa8043 0x174a04ec6610d6e)) (q (w 0xef440243a58f22 0x138c190802b0776 0x19a433886670cea 0x15d41d286310cbe) (w 0x158c2af85290aaa 0xde4162835f0ace 0x17f407886ca8057 0x117c3c9809d0056))) (q (q (w 0xe3417080210ffe 0x71c28b82d305b2 0x11cc2128391067a 0x20e419881d50866) (w 0x129439e83dd043e 0x120423f806d01ae 0xae07885fe8043 0xedc04ec0f10c19)) (q (w 0x138c19083ef0056 0xb4e25785c4838f 0x71c38b86e509be 0x1b6c26e82d285c3) (w 0x1712169c6f30dee 0x1b0c36384af09c6 0x15dc16982e10d72 0xde41d2852709f2)))) (q (q (q (w 0x200411e85b485a7 0x41432e42e183fa 0x15a41cb80af05c2 0xedc25781c70aea) (w 0x19c433385f50cea 0x1cf433586610cca 0xb84082869c874b 0x15d42b48397015e)) (q (w 0x18141db84af038e 0x1bbc37d87090e1a 0xe9416986bf0dc2 0xe241b384db08be) (w 0x1cf41ee8021055a 0x10cc06b84a5043e 0x11fc036833103aa 0x8641c83790902))) (q (q (w 0x35e25184090f35 0x10c415641c78042 0xf417d42d388fe 0xb4c19e83a584c6) (w 0x11040cd81c70566 0x1cf40b985ab088e 0x57425381fd0b6a 0x1b401084a30812)) (q (w 0xa520e3c48108fe 0x372169c09b047e 0xc39a80c900ea 0x98c0fe83cd05a6) (w 0xa52169c73d0336 0x10cc169819f04ea 0xcf416d82b30562 0x1cf40b9879b0f02)))))))) (q (q (q (q (q (q (q (w 0x57425381fd0b6a 0x1024240847f00da 0x71c26c80210946 0x6541d28444833f) (w 0xbea0e3c1730332 0x67c0ce84450066 0x1e6c158833d038e 0x7f42da873d02e6)) (q (w 0x11fc036815d094e 0x8425184090902 0x67e19083148067 0x10241d482e10529) (w 0x1f0a0e3c06d0e7a 0xa7c14a42d389c6 0x71c222819b0332 0x1e6c1598033055a))) (q (q (w 0x7f420485b502e6 0x129c0ae84a30e7a 0x120423f806d0042 0x110442f82628043) (w 0x16b428540338b56 0xb860298690838f 0xe960e781cd000d 0xea60e781cd0b69)) (q (w 0x1a0c00580070c69 0x145e09f81b68863 0x1c088810f0371 0xd43f745698016) (w 0x10c22d6c1bb0372 0x21142d64431801a 0x15a600685688b5b 0x18e22d6c5ad04c5)))) (q (q (q (w 0x1a6c003800b001a 0x1a7416286928c6b 0x19a6101825e8ca7 0x29a335c27d1035) (w 0xc2422d4025804a 0x1d5626884cf0df7 0x19a23bfc4570881 0xcac361466983fa)) (q (w 0x160409447918646 0x1f0622f883e8f27 0x1bea3e1c48d099d 0x1bee26884cf02ee) (w 0x1f023f3c2050cd2 0x117c39747c182ee 0x1d8624387608e5f 0xa821bfc37f0b49))) (q (q (w 0x1f9c14e45a5847a 0x6c0de47e784e6 0x85c42484d9002e 0xb7c3f140178436) (w 0x12a23f7c4a5094e 0x12641ab82b30fc6 0x30c1d743578fde 0xac419740c385ee)) (q (w 0x11ec1fe432d865a 0x11ee13c829a865f 0x9ee24b827b099d 0xe623ffc23d08f5) (w 0x112c2df439985d6 0x5a421545bf89ba 0x146e28d81aa900b 0x1a5a42ec4b109ad))))) (q (q (q (q (w 0x135a3a6c7af0e9a 0x1cb625983f30e5a 0x85a3d7c22d0951 0xa1c14d485f8402) (w 0xdc0dc4861839a 0x85c03281f2806f 0x117c26d48678436 0x8c04980aa90d3)) (q (w 0xde01b81bc90d7 0xaec204838f0945 0x11ba436c2b5081a 0x168426b83ef0982) (w 0x138c2a885550aea 0x1d4c01781a88aa3 0x13042a584d705e2 0xeec1f78641076e))) (q (q (w 0x14442a744c1854a 0x12c401782f102d6 0x147428081a9095e 0x1144260857b0aea) (w 0x11c42378401089e 0x45c0b5445189c6 0x15342a7853f0a22 0xfbc01783bd05e2)) (q (w 0x6a425784b10776 0x169c28e85010aee 0xb0422885a90b42 0x154418a8317054a) (w 0xbe19084e307b6 0x100415182c10839 0xb0611f87d0822f 0xba178c2dd004d)))) (q (q (q (w 0xef619084b10b96 0x1f8a033c36900cd 0xfa439343698812 0x114622f876a883b) (w 0x16d21f0c3e10fc9 0x12c443144c1801a 0xee61ef83b88a23 0x2121ddc3d90775)) (q (w 0x4341ff408587ca 0xffe25d880487cb 0xb2a19bc2a7066d 0x48c3f342cb8576) (w 0x152e3bb87ee8a7f 0x14f208bc2c5022d 0x12e41ca453d89c6 0xef626e83bc872b))) (q (q (w 0x15e02b800300b1 0x67a02cc4df0775 0xf0c12d419f87b6 0xeee1ed853c84b7) (w 0x16fa1cac3df0729 0x137439943db895a 0xef61ec83bc8a7b 0xc5a2a7c19308b5)) (q (w 0xf641628323009a 0x1bdc075862c8647 0x10c6341843087b3 0xa6a2a8c3f30821) (w 0xb1420945a9844a 0xae420587e88b6b 0x4f2320c4070b7f 0x1c3209ec1f3000a)))))) (q (q (q (q (q (w 0x86a0f9c6c7058a 0xfc0be47278a96 0x129201fc441087e 0xc9435d4733840e) (w 0x16ac22e476b8bc6 0x340df45ab8882 0x7340e783a50016 0xe960bb85ac837f)) (q (w 0x1f8e13a82730ad1 0x862031c06304c1 0x15b421647e5812a 0x2c00681148adb) (w 0x13023f3c407000e 0x3408747ef83be 0x73419948058016 0x1dd40d7829a8667))) (q (q (w 0x73c14d477584e6 0x322437c23d10c7 0x3264228263007a 0x21c60bb845f0b59) (w 0xd92439c33d08fd 0x79c12f48758aca 0x200c00d821890ef 0xb7c211401b83ce)) (q (w 0x207243dc4a710f3 0xb642d9481d85be 0x32216cc37106ee 0x77c24c43718746) (w 0x664220437783ce 0x25c10c44998b56 0xe5c3b084c690fb 0x14042b785b90ec3)))) (q (q (q (w 0x1eba43fc4af0b92 0x76c1054881905e 0x89c11887e68417 0x2c00685f29107) (w 0x17ce30180070c06 0x3400580070af9 0x4d410d457d8dfa 0x1c088422f845e)) (q (w 0x1c31e4885801a 0x18f635e800d0016 0x1af635f81310cc1 0x1872443c7210355) (w 0x165423a48898162 0x76c25b83f307fe 0x11d427581a68b2b 0x222e24684a489d7))) (q (q (w 0x223635d82eb0db5 0x2222447c4bb04a5 0x1e3c1044889817e 0x76c1f9813107fe) (w 0x224613c825e8f1f 0x107c180834b0b1d 0x11dc23a82d5029a 0x69c2088415085a)) (q (w 0x12cc1f981690f1e 0x14943b6872b0ea6 0x76c10485210f06 0x9e4267414d8262) (w 0x12dc25986868603 0x22c03d85fc8697 0x13ee09884fa80f7 0x2c00680070c89))))) (q (q (q (q (w 0x17d403e86628a43 0x3c42f1407b80f6 0x2c007458f81da 0x148637685208beb) (w 0x142a3c1c2830539 0xb641d6478f90ae 0xb661f4833d0766 0xcf616d82df0839)) (q (w 0xc621d9c4dd10b9 0x83242bc2c500a6 0xa40c3485d8116 0xa62014c1ab034e) (w 0x13e41048187843e 0x92613382490b8a 0x1f4a3bfc1730efd 0xb1442b841505ce))) (q (q (w 0x22560ec820e9127 0xc3422e489780b6 0x51c0fc8118861b 0x8b410b4405880a) (w 0x23c049811088bb 0x226e26e86f29133 0x14a442e489d8dee 0x227e102829c90bb)) (q (w 0x1b2a450c04f09e9 0x6aa451c3e90116 0x102425148a5825a 0x4c43834409881a) (w 0x229e0d587390cde 0x6e2454c44b07fd 0x2022455c25f0422 0x10fc222825b08be)))) (q (q (q (w 0x22b60f384829013 0x172a457c2c5062d 0x111a458c4dd064a 0xf7428048b385ee) (w 0x22de2bf8128916b 0x11b4193818908a5 0x14c35b418988e2 0x114e09886d0864f)) (q (w 0x13a22e5c4ad0b95 0x16bc28548b98176 0x1a4c07b86ca8b5f 0x121430783429177) (w 0x1d8c2b587608c1f 0x22f6142851e8ec3 0xa84142823b0a3d 0xa0442148bf853e))) (q (q (w 0x147a45fc8bf1183 0x22fc46081cf039a 0x22f614088bc9187 0x3c430d88c30bf9) (w 0x230e45d86cb01d6 0x23162488237094d 0x1f0a463c48d09a1 0x55c44548c98332)) (q (w 0x65c06a48cb82b6 0x6e400c813e919b 0x12dc2c348cf8376 0x2346143851e8b0f) (w 0x1b4c36b84570f85 0x107a469c4bb096e 0x2356208841505aa 0x14a40ec88970af1))))))) (q (q (q (q (q (q (w 0x122423a48978a16 0x13d42c0811907ea 0x4bc096805b09ee 0x76c25888590416) (w 0x6b4070820e80b7 0xc9c22981ac8417 0x142c28e88c30caa 0x1b6433184df0962)) (q (w 0x2dc45c44538cf6 0x186c0a188bc8913 0x22407587a50532 0x1b34354824b01c6) (w 0x22e636583dd0c7e 0x1314208846711a9 0x13c42bf81f907ee 0x52c27484f50b1a))) (q (q (w 0x22e410782090112 0x6ac2fe81c1047e 0x18fc36686a901e2 0x13f40b2816702d2) (w 0x142c294851d0b92 0x17142c285010b72 0x137c1ee8131112e 0x1b4419384b10d96)) (q (w 0x22920fcc4730cc6 0x13a414c84f10382 0x17f40418089047e 0x1b3435480f101c6) (w 0x9ac12383270c7e 0x14740fc808384ce 0x198c2e4850b09fa 0x1b6426f88bb0962)))) (q (q (q (w 0x1b2c229816502ce 0x230c32a867b07ba 0x4b424484f08113 0x1444105826d025e) (w 0x14a428e87d7049e 0x4b6258850b09fe 0x14740d581c1117d 0x13fc2c380b10c36)) (q (w 0x1fda0fcc4b10a16 0x20d427a8581080a 0x7e4098812f00b6 0x2dc19380f10bfa) (w 0x142c27f85290b0e 0x59c25885c50efa 0x76c096816902ca 0x1aa4366863f09be))) (q (q (w 0x4b40b381650106 0x172428584fd0a3a 0x137c04486d703b6 0x1b3435483dd0d96) (w 0x230c32a86630c7e 0x22ec33d86d90962 0x20e0b481c680b7 0x10cc3b886d303aa)) (q (w 0x129420b841107e2 0x17142c28131091a 0x115441240898cc6 0x23420e3c38d1016) (w 0x7040d541f98506 0x1dc422b83fa8417 0x7e428f81d50f86 0x87c11b823d0412))))) (q (q (q (q (w 0x142c29481310112 0x7242ef40898cc6 0x161c10780e10356 0x14a404486d703b6) (w 0x1f2c285852f0a3a 0x1b5427186630262 0x19541ee867b0da2 0x1b2c45d805b1186)) (q (w 0x82602888a08113 0x8f40fc88d30a3d 0xb4c35b41f9846e 0x20942c184490b42) (w 0x222c20b82df0822 0x1b4409881f90eca 0x1b2436b843307e2 0x12ec25e84b70da6))) (q (q (w 0x19ec36786d50112 0x16c46186550cc6 0x69a044c8bb0d96 0x6b20c5c18b02ca) (w 0x147a070c7d701c2 0x105c4458237047a 0x10cc22b83f10822 0x9b603681ec84d7)) (q (w 0x116c3b8847f0246 0x17142c2826b07f6 0x231c36a830909c6 0xf7402d848d0f86) (w 0x22413388bb0d96 0x230c32a86630262 0x142c28e80e084d7 0x16742a082c881c3)))) (q (q (q (w 0x11c40c483210652 0x88a0c4c4e30826 0x1424014852b00f2 0x6ac00881890836) (w 0x922008c1f70262 0x3840b480110382 0x16840c58859041e 0x140428e85290b0a)) (q (w 0x1b54271850b0b8a 0x4c413586d703b6 0x19ec31f86cd0d52 0x12fc46186550cc6) (w 0xa5c36583dd00b6 0x4636880891176 0x1d9444582df077d 0x1b2436b81f9118e))) (q (q (w 0x99c00884bd096e 0x19ec36788bb0112 0xd040f6401180b6 0x2fc3b0402988fe) (w 0x110a044c4b1076e 0x93a070c18d0332 0x8041ab418982d2 0x80c267418b8a96)) (q (w 0xdc00b41f9840a 0x1d9440e888a802f 0x231c16f8728840b 0x21ea124c7651116) (w 0x10b2135c815092e 0x1e6423842c98b26 0x85a169c5a106f2 0x103a193c1ff0406)))))) (q (q (q (q (q (w 0x12bc37142c38586 0x12ac3734329895a 0x106e19085ea8683 0xa9e15182a706c9) (w 0xd02229c4590885 0x12ac3884341895e 0xb1429a4459895a 0xaf421084a888cf)) (q (w 0x114e0b98452898b 0x13a626f84e30e2d 0x1772171c2e3004d 0x1c6220dc7910836) (w 0xd061a086e9096a 0x1f4a284c4ad0de1 0x6b420a82e702c6 0x144609882c510ae))) (q (q (w 0xe3a28fc82f0951 0x129c252835505be 0x150600588848a57 0x161e24b8239094d) (w 0x1dc42c6c15d0fcd 0x12e4388459d891a 0x4c43ac45fd896a 0x18fe25c86f08c37)) (q (w 0x1cb232ac06d0761 0x60233dc131058a 0x110235bc25f0ed2 0x1b2626c87e70a82) (w 0x110a366c4551015 0x85a367c4d905ee 0x1c00586d1821e 0x1bf625986fc8db3)))) (q (q (q (w 0x1a823acc61b0ddd 0x139e273876189c6 0x22ba3c8c8870825 0x15e228dc1310a36) (w 0x12c4374479983aa 0x71e0e387648fa7 0x1b9a2cec4c10b39 0x1fde2fe86e30966)) (q (w 0x17d6003800d0be9 0x207600180050195 0x20be38b84b10d11 0xb4229cc1db0a71) (w 0x8cc3bb84210982 0x161c25484a7104e 0x209e11987771016 0x1b4236cc4c10db1))) (q (q (w 0x12f43e946d18226 0x2ac0aa85b08fa7 0x16c6119821b0e86 0x15240b587870599) (w 0x2f441b84f70a1e 0x1f0a05cc2a30172 0x16c205ec457051a 0x4420b5c0950712)) (q (w 0xb3612f87690fd6 0x224a287c523041d 0x14c3ac452389b2 0xdde1bb84a68a93) (w 0x20fa2bcc1db0af1 0x1b342c345b189b2 0x161c2c6427b84f6 0x10cc22b84551016))))) (q (q (q (q (w 0x14522c6c48d0f86 0x4c42da42c98592 0x1ba425c87128b6b 0x342b943298652) (w 0xeea2b9c00b000e 0xb4e190850105a6 0xa2e146828b0861 0x2c003800d0a89)) (q (w 0x1d6607f86188d9b 0xfa197c32f0a95 0xfe26c8441031e 0x11fc240806d0e79) (w 0x11fc13684808f0f 0xfcc16481a684db 0x1b6c25e888d02d2 0xb260cd8440834f))) (q (q (w 0x215c23384270359 0x155c098869105c2 0x1cac285851d0b92 0x67c350442789ae) (w 0xb8434a82eb106f 0x109c34983e90d22 0x1a7c32785c90aae 0xcc443a8526884f)) (q (w 0x12340ea847f041e 0x1a4404586530ee2 0x1a9435183e90d26 0x12e425684b30d2a) (w 0x4c434f83fb084e 0x1442213c64f0d3a 0x144626c869105c2 0x1442293c4d90efd)))) (q (q (q (w 0x142c28e85c90aae 0x1a7432e84d70e56 0x111c17388368eff 0xe242e0483789b2) (w 0xfc41fe8411082e 0x20de348869d106e 0xf8418f82c70171 0xedc1eb83150632)) (q (w 0xc440fd83ee8173 0x104420a847305aa 0x110c1f883fd0892 0x2e417382e9088e) (w 0x61441b86a5076e 0x1a5430d81ad02c6 0x1a4c1f4869105c2 0x14742dc872b0efe))) (q (q (w 0x135c2ab856f0aee 0x13642e4850b0a02 0x1a5c34786370d32 0x109432e869d0262) (w 0x61616584c48173 0x19dc29386350482 0x202c3518587096e 0x1442163c69b0866)) (q (w 0x158c28e85550e56 0x1ef416342d58ace 0x87c42e42c789b2 0xff423387650b16) (w 0xd8c1bc82c707e2 0xfac348865305aa 0x22c1ae869d0262 0x18d2163c0b90cba))))))))) (q (q (q (q (q (q (q (q (w 0x12342c6815d04fa 0x1a8c34d838904f6 0x1a5425e84b50cee 0x2e4163869307d2) (w 0x15543958522858f 0x83c287852502c6 0x22ba174c08b0262 0xabc2c4831b0aae)) (q (w 0xce41f8855b08ce 0xba40ea8061090a 0xd941be837b0662 0xb54045865306c6) (w 0xfa4349869105c2 0x12bc25586950d46 0x109c05c82c70d4a 0x193c34b868f0d32))) (q (q (w 0x1d8439d865d0d3a 0x129205cc73b0d2e 0x149c31a42af8922 0x12ac33b86a504f6) (w 0x107a13dc69b096e 0xc7c09981490b22 0x214396840f05da 0xfcc1628857115e)) (q (w 0x158426b872b0aaa 0x1a52042c4b30b8a 0x22bc175869307d2 0x15543508321033e) (w 0x1a5c25982e109ae 0x4ce39d86910c9e 0x1a820a4c2e10c9d 0x135c2aa88af0642)))) (q (q (q (w 0x1efc352419f8d3a 0x67c25d84ad0cee 0x1a8c0a4816b0d26 0x1a7405c86970266) (w 0x1cec34883fb0d3e 0x52619185d88267 0x19dc352825b104d 0x9ec25b84ab023e)) (q (w 0xfac0a4855509ae 0x193c348869706ba 0x1a4a0cfc73b0172 0x2e40cf816b82d6) (w 0x1cec35181330d3a 0x15540a4419f87fa 0x1de41a686388293 0x1a9425886770036))) (q (q (w 0xfac0a484d7038e 0x8cc34b869b06ba 0x1cec327816b0d22 0xe7426940b98172) (w 0x52626c843f007e 0x1cec34e80b9033d 0x5a412a40b98266 0x1a5c3b080b88267)) (q (w 0x15b41f040b98e76 0x1d3c261416b82d2 0x3429c8132833f 0x10c4003800b0afa) (w 0xa1c14e41c78c66 0x1ddc150815b038e 0xe242c387cb0a5e 0x71e1c883eb0e86))))) (q (q (q (q (w 0x56c12ac18d0a81 0x9e423d881b04b7 0xe243a18587038e 0x17f43bb839107d6) (w 0x14c0988784838f 0x19cc38586c50e22 0x71c05c427b8d16 0x3ac30941c78ba6)) (q (w 0x70443288a7058f 0x147414e82a10512 0xb5605c85d30a16 0xa72174c8171035) (w 0x4c42a842ed84f2 0x2e417682d48623 0x10c425d857c85ab 0x1a2c25d87108637))) (q (q (w 0xb54176831f8696 0xfa436542d58172 0x1bd437786db0cf6 0xb5435d86f10cce) (w 0x4ca0e3c5d3038e 0xbac216859b09fe 0xfcc36184d505ab 0x138c33881db02d2)) (q (w 0xd36029850e8697 0xfa4008837b8116 0x5a40ed834b0dca 0x19c409886c30d12) (w 0x1c2438782ed09c6 0x174c05c84e30e2a 0x121c2ca434b838e 0xfac0d3850508d2)))) (q (q (q (w 0x1bcc33381310722 0x1b6c451834c834f 0x5a40ed81a7069b 0x69e33381310d76) (w 0x1bbc0d382ed0cfd 0x71c1a586f10dea 0x2e411f85d30172 0xfcc02986c0834f)) (q (w 0x105c0e084110c36 0xe441f587430542 0x4c418f85c50b0a 0x83c045805a838f) (w 0x1a1c37181db07d2 0x11d40ed86788697 0x129402d848708ce 0xfcc20884170e86))) (q (q (w 0x13e409881c70696 0xc7c2e2877d0b0a 0xfa4042805a838f 0x10b4175866500a6) (w 0x19d40b483f31152 0x18c432f86610cde 0x1f2c2c981c70cb6 0x142c28e827b063e)) (q (w 0x1fcc0414085863e 0x19b4383870b03b6 0x11da0e3c31f0d0a 0x76c3eb842d0726) (w 0x164c2e2877d02d2 0x2140e3427b8f96 0x71e0758626810b 0x208409182010d6d)))))) (q (q (q (q (q (w 0x204c252838b0f92 0x4c42a881c68697 0x19921bec5c50b0a 0xb1433183e90772) (w 0x19d430883f3081e 0x16141be86610cde 0xdf63e5856b0b8a 0xdf61be80eb0c49)) (q (w 0x12ac1c5c4b30e25 0xee4373437d86fa 0x15ac2da86d707d2 0x12b42e287cb0b0a) (w 0x1b1438887190c56 0x105c1be86730e16 0x2142e982c10696 0x8fc0d385d30172))) (q (q (w 0x230440d40858172 0x19fc30f816304ee 0x223413d83b9085a 0xfa42b585930db6) (w 0x12cc1f986cb0f96 0x1bd437786f70cf6 0x21435d86f10cce 0x2160d385d30172)) (q (w 0x76c0b483f305a9 0xb5633a868d04f7 0x1ba41f4837b00b5 0x1a340b481db05aa) (w 0xf6202dc6750262 0x1b1c389805b0582 0x135426f870d0e32 0x76c13d834c80b7)))) (q (q (q (w 0xa8213dc13102d2 0x162c28e80530416 0x19fc1a584170822 0x1bbc09883f304f6) (w 0x1aec37886670dea 0x21426a823f00b6 0x16e2e980b9034e 0x108a042c23b0a41)) (q (w 0xe3413681a78242 0x8fc3b2848d1116 0x82e02d80b907f6 0x9ee14382830fcd) (w 0xb5614382830635 0xc6e07580f50b9d 0x17a4369804d0a35 0x9e4407434b8e0e))) (q (q (w 0x19bc1a586c0869b 0x11ec102805a8697 0x2e411f820b0172 0xdee260860e8417) (w 0x175a1bec4b10d0d 0x1474453839381ea 0xede2e988650a16 0xedc25d84ad0e8d)) (q (w 0x174c14b841b0696 0x8fc14e880d0382 0x22428a434b8172 0x2c43287390c86) (w 0x193400680070982 0x1d0c0ad84310afa 0x174c460834b07d2 0x7043bb820b00b6))))) (q (q (q (q (w 0xa74133880d032a 0x1a32044c0b9047e 0x1fc21a5c4bb095a 0x65404482930242) (w 0x2e411f829d101a 0x5a438740898416 0x14f42f543b78d12 0xee62eb85e90bde)) (q (w 0x22610584e90111 0x22405c82c10635 0x1e8414380848113 0x210a042c29f0542) (w 0x56c445420b8506 0x23221ebc0850476 0x82c1eb8521050e 0x13429e4085810a))) (q (q (w 0xf5e35d85e30ed6 0x21437b880d0382 0x174c05c867f0de6 0x16e04486f100b6) (w 0x1aec2f1871b1161 0x2e41a686f7095a 0x16c04486f10de6 0x1b64058862280b7)) (q (w 0x93c0ea8219011a 0x14c0d4408584a6 0x5a404285330ea6 0xb5431e857d0862) (w 0xa1c133820b0b7a 0x8ac15081c1053a 0x5444458866810b 0x82c042808982b6)))) (q (q (q (w 0x1b62042c22b0542 0x2142e9408d801a 0x19e2042c0b900b6 0x3d41dc420b80a6) (w 0x174c15081c110ca 0x1a22129c41b0456 0x214129434d90aa 0x1772042c0b900b6)) (q (w 0xc6a129c6c30392 0x8ac04283b98fa2 0xa82042c0b900b6 0x99c44743e18456) (w 0x187c14e852f0162 0x1bdc39c85bd0a2a 0x7042f183d7009a 0x8ac33f816907c2))) (q (q (w 0x1aec37986f10172 0xf5e04285d300b6 0x39e30f80e70bc5 0x8ac04283d70fa2) (w 0xfa02dc0b900b6 0x12dc2bc40858816 0x2e42de831a87af 0x107e05c85bd01ce)) (q (w 0x1c22169c2d30c51 0x58c221844908de 0xc8c18a81a905ce 0x135c2ab851d0b46) (w 0x13426c85c90a16 0xc8e3e9874a862b 0xfc2d5840b0a81 0xef201fc4d90fce))))))) (q (q (q (q (q (q (w 0x3ac31482d307da 0xb4e274805307b2 0x14c33a851b0e19 0x18a2169c2d30962) (w 0xb1c169832101d6 0x45a169c0111182 0x1642378471089e 0x168c2f785eb062e)) (q (w 0x135c18a85570aee 0x17ba02cc4e90b92 0x12c402c411781ea 0x219408b839300b3) (w 0xb4c01f81430836 0xa740ca805b0022 0x2e42e982a10382 0x81c2824011883e))) (q (q (w 0x56c3a142d3853a 0x44169803f062b 0xa8414e819500b6 0x1772008c41f0172) (w 0x4600882d381ea 0x1bcc25884dd0a91 0x1aec333867f0dee 0xa840e0841f0022)) (q (w 0x1932008c0b90ba6 0x4218bc4310962 0x1502008c0b9047e 0x1f9c26c85b10b7e) (w 0x15040758622877b 0x9d43f385210b56 0xfb626c827904e6 0x5cc07083a70191)))) (q (q (q (w 0xfb414d81d11002 0x2e402d84d90fa2 0x32605c823f0022 0x1f44073823b0771) (w 0x2e406480110476 0x1f9c04284c08023 0x524205808c810b 0xb42064c28304f6)) (q (w 0xfac064803f03fe 0x2e402d80110456 0x7fc042403f832a 0x16c0ca803f0fca) (w 0xa8405c80110456 0xa7405c80110456 0xfe05c80110456 0x102c220825705a1))) (q (q (w 0x9cc13a808d0fce 0x16c01f829d09b2 0xfe05c80110456 0x86c042c1550e85) (w 0xfc11583eb012a 0x17ba064c0b90022 0x175c2ee85df00b2 0x166432841b01ea)) (q (w 0x1dac26e84b10e91 0x1bcc36586f70dde 0x70402c86bb0cfe 0x50c11582890542) (w 0x46a02cc3e910ca 0xf84008414985ee 0x16414980890172 0x484115805b0192))))) (q (q (q (q (w 0x442e9803f023e 0x44115829d0172 0x95c2d540598172 0x5441fe847b0536) (w 0x2543f2821b03ce 0x326115811f09b2 0x5ec367830d0081 0x47c13c811b018e)) (q (w 0x1de406483eb0292 0x16414e87cf0456 0x44115803f00ae 0x1a82008c0b900b6) (w 0x1a2a01fc609020a 0x17e202cc4b5097a 0x2e607b805b81e2 0x16433e84b70dcd))) (q (q (w 0x17fc25e85f680b3 0x17fc25a860a8193 0x199425e865a8293 0x343f3837a83a3) (w 0x2c003864284af 0x3c42e6427b801a 0x3ac2f8430d81ea 0x1bfc366437b81e2)) (q (w 0xe6625c8398874f 0xc3213dc6df04f5 0x22421dcc1a10022 0x17942fa43e18a82) (w 0x56c401888087db 0x107e114812102a2 0x109e35c804d0bc1 0x178421381c90355)))) (q (q (q (w 0xd6c03a44278dca 0x13021adc0d501b6 0xd2c1be44318eee 0x111e260877086fb) (w 0x1d9441c8421071d 0xe2c38c444f9116 0xdf4389438b88b2 0x72429e434b8696)) (q (w 0x2332195c04b0656 0x2fc374437d850a 0x26408a44598d1a 0xa142ae4097812e) (w 0x62e3bb818a822b 0xc141d744698436 0x11de3e2875488e3 0x1ae2255c2871051))) (q (q (w 0x1fba261c679097a 0x11ec10c821b02a2 0x1172262c2790cb2 0x1c087c00d021e) (w 0x2304142800b0982 0x179446085f48a03 0x19f2282c0f50636 0xa72059c6130166)) (q (w 0x1732280c7770a02 0x183430486070656 0xbc2ee432b8bee 0x3d42f585ef0bbe) (w 0x20340e0815b0e86 0xbe18d88650a02 0xc6c280815b1019 0x109401783790f5e)))))) (q (q (q (q (q (w 0x4f4433402f861a 0xbc195413d85a2 0x20c2f4432b81e2 0x85c0ea80f50bae) (w 0xa74150826702a2 0xcac01785010696 0x20e0d087f0805f 0x48408f82930539)) (q (w 0x16f4116802f0106 0x16ea017c31b045a 0x9dc41640838896 0x107c2b9432b86f6) (w 0x20b4406827304ea 0xcac11582c10eee 0xd12195c02f01d6 0xade15b82f30fb6))) (q (q (w 0xcaa1a2c17b0da1 0xbe116802f05da 0x1012008c3d50021 0x9fc14542ed820e) (w 0xcae1f188ae8517 0x18a16ac27905a9 0x136400b406380ca 0x62625d8188802f)) (q (w 0x5aa099c4b90265 0x42c3d2416b897a 0xdc61b8826286f7 0xe621abc77706ad) (w 0x8943ba439987be 0xf7e26e85ca87ab 0x15021f1c4551011 0x13041f044058326)))) (q (q (q (w 0x14060c6818087c3 0x1bc2288c2250f05 0xb1433c45238896 0x12dc2eb45258d0a) (w 0x12f42f045278bda 0x3b42e7452f8bae 0x14e6140852081db 0x3b62cb80e501d9)) (q (w 0x10c4003800b021d 0x1ddc139841f021f 0xcaa20fc195045a 0xa9c354432b864a) (w 0x39e18d80e6854f 0xd2a18dc45f0881 0xa143ad453d90d2 0x15460e6829a8a93))) (q (q (w 0x2c4128455d850a 0x147439c426f84de 0x4ce0ea81328acf 0x15b634284bd0dc1) (w 0x1f9c20584c10901 0x93a2b7c4ab099e 0x1bd22b9c26702c6 0xa822bbc67f096e)) (q (w 0x12ec3784579839e 0x79443e458d8cfe 0x85c0d7825e83cb 0x16460b68540835f) (w 0x21f20d7c7ef035d 0x4142fb459583d2 0x1e7c10e45978cee 0x1bf4380459b83ce))))) (q (q (q (q (w 0x16d60bc88b28b47 0x16e634f84b30d45 0x16f633b84bd0d29 0x20ea2dfc0f70d21) (w 0x12c429245cb8402 0x1ac24241f383e6 0x12c436345cd80d2 0x82e10580530b9f)) (q (w 0xdd20e9c15703a5 0x5bc00545d9803e 0xcfc242416f837e 0x90c24041e983d2) (w 0x442121c4a702ba 0xc0c17c448582f6 0xf7405f839685f3 0xc342c786008bbb))) (q (q (w 0x17d6029861a8b1f 0x17f61ee866f0e0e 0x1a7a2dfc5bf0d75 0x1a52305c6f101ee) (w 0x3d42f0460f81ee 0x188e07a85e88c23 0x17e630a80e50bf1 0x1a52077c0ef0be1)) (q (w 0x1e6443f45f190a2 0xacc1e6461587ba 0xcc41ca462b8562 0x180408085e28c63) (w 0x6b231ac0f70c67 0x14661ee81310a32 0x1cf400280650f99 0xd6424187ed094e)))) (q (q (q (w 0x9a434f463786a2 0x1f2c2b586150732 0x18e630a878907ba 0x18e2321c33f03d9) (w 0x91419183b5017e 0x9a405f86148c73 0xb5c16146158d22 0xed419885dc8587)) (q (w 0xcda16bc2450646 0x1f5c1a480610586 0x58c05f85dd0776 0x1a8434e869707e2) (w 0xbfc181843f0886 0xf34224840304d2 0x121c1ac85bb098e 0x1cdc00e84d90f36))) (q (q (w 0x18e4315861505ae 0x17142b587630b0a 0x11cc1da835d0f96 0x1861ee82450646) (w 0xe62134c0650b3d 0x1a820cfc44b033e 0x18603084dd09c2 0xfc427f81330901)) (q (w 0xbac1cc816b0ae2 0x19241cc4133817e 0x1aea0b5c3dd017e 0x67c1d342c385a6) (w 0x8dc321419f8afa 0x1fb4253847f0902 0xb5e32485dc85a7 0xcde00e833107ba)))))))) (q (q (q (q (q (q (q (w 0xd7611e879d0b49 0x174c0e0816b0bf9 0x67c1428549053e 0xd7421187af017e) (w 0x121c12283230586 0x38414f416b81ae 0x5ac1ae86c9050a 0xc24181833709b2)) (q (w 0x35c31b82bd0922 0xc8c1da83d10c56 0x1860308409048a 0x18603084df1135) (w 0x1840b5c60f0db5 0x108c409802a833f 0x67c31586db06ba 0x45c37b402b80c2))) (q (q (w 0x3a4077402b8056 0x3a629186f280c3 0xae01583890b1d 0x1822077c0f10bf5) (w 0x15e208bc3bb01e2 0x15243f3819f8476 0xcbc10c42c39182 0x1cd2197c22d0436)) (q (w 0x23c05342cf859e 0xac4415433780de 0xe6424680d68733 0x167a270c02b0807) (w 0xfec1b68481067e 0x91427087290f02 0x123425184090eca 0xe6406b44e18056)))) (q (q (q (w 0x16e02d86968a47 0x139416b45718c6a 0x1b6c34b86f3097a 0x2f43f342d787ba) (w 0x2e411c82330866 0xdb4198840305ae 0x5743b283b509c2 0x1386015848d0946)) (q (w 0x9a61b582690e89 0x1bc436d81330d75 0x11dc0dc85d30772 0x7f4260828d0e7e) (w 0xfec24087870422 0x102412283b50806 0xac246876502ba 0x4ce1ee84e109b2))) (q (q (w 0x16742c380b905ad 0xb6c1b98331017a 0x9a409984030e52 0x1024251815d09c2) (w 0x9141da848d0eca 0x12ac1fd41338056 0xb4c11b87e70423 0x4cc246876502ba)) (q (w 0x1a42099c02b048a 0x4142fd42458eb2 0xfec3b842698d22 0xfe190803e85a7) (w 0x196414481050d35 0x41639486ed0c06 0x180430f80f90d2d 0x4cc1c480ec81f3))))) (q (q (q (q (w 0x4cc1c48385020a 0x1842fc402b8056 0x164c243864a80c3 0xbac3e58083072a) (w 0x8742ec859a8107 0x20e1ee8082820b 0x4ce2f381310ba9 0xb8434e85190cb9)) (q (w 0x19dc07b867e843b 0x9a613486ba85af 0xf7437785f50ccd 0xb86033849e85b7) (w 0x1a5a074c0e90ded 0xb843da42eb8c66 0x3bc35d42e183ce 0xdae160858e81df))) (q (q (w 0x19e434383b50105 0xdce346868909ba 0xe5600e847d01ad 0x20c37980f50bd5) (w 0x3dc37b40838c16 0x1d3404183b98d4a 0xdac1da83290b7e 0xca41e8802b06e6)) (q (w 0x1d8c20c81fa8107 0x1aac3e583bb07b6 0xc8422584dd0dba 0xf3436d82ff07ba) (w 0x17441948473076a 0x1b9437186e90d72 0x20e1fd80830dc2 0x7ee184830308a1)))) (q (q (q (w 0xbfe1a883550039 0x276257809d0ded 0xae615c82bb0799 0xaee1a883591159) (w 0x171a1b5c02b05ad 0x1f2c1ee856b0ec6 0xe5419884870772 0xf743a6801d01ae)) (q (w 0x1c24098867086e7 0x9a408b82ea87b7 0xed41b983790712 0x7423c80d684d3) (w 0x9a425783b886e7 0xbaa134c62b06d6 0xd6a10ec21d01ee 0x2bc133829d047e))) (q (q (w 0x121c2488397098e 0x7406b8331067e 0x1f2c1bc856b0ec6 0x19fc26f86890776) (w 0xed433c868d0646 0xf3418583d10056 0xf74134862b05fe 0x5cc1ae800685ff)) (q (w 0xcfc248825f0222 0x1ff400e80d7072a 0x45c379401d84ee 0x45c38d82da8617) (w 0x2272077c0ef0616 0x274077411789d2 0x174c00e8379022e 0x9a443482ff0582)))))) (q (q (q (q (q (w 0x20c31583d1076a 0xd6406b401d8572 0xae431583cd066a 0x2743a6821c84d3) (w 0x110c00885d302c6 0x9a4184830303f6 0x1364041802b05ae 0x108c409421d803a)) (q (w 0xde4078835d0bee 0xc8c33f86890776 0x18ac01583b50cf2 0xd743f342b9843a) (w 0x3bc1bc80d70922 0x10fc22985d3013a 0x9a4184830303f6 0x87415c82c1022e))) (q (q (w 0xf441da801d09b2 0x111200ec0830c56 0xdcc2458099090a 0x33c1324099820a) (w 0x264170843910ee 0xc2431583d109b6 0xaec1e681fb0606 0xd1204cc083003a)) (q (w 0x114c441801b03ca 0x26426c843f0886 0xaec1e683090606 0x6e00e808306d6) (w 0x110c1978179012d 0x9a41848303087e 0x137c01785d308be 0x25e1ee868d0cfe)))) (q (q (q (w 0x25c0f382770599 0x7400d822d0b2a 0x6e04183d10056 0x3c436d401d82d6) (w 0xf4400e82c10bfe 0x6e015801b0cfa 0x1a1c1fd863108fd 0x19fc07f8612803b)) (q (w 0x1a24271801c8107 0x19f400d83b5091a 0x76015867f0cf2 0x165a041c0830ced) (w 0x1ecc3f387650472 0xf2c39480bd066a 0x123433f86830106 0x3ec2fb40838866))) (q (q (w 0xe6430980d70712 0x15ba04bc67f091a 0xa243d98249046e 0x123404180970e52) (w 0x6c0158683003a 0x20e12286ba803b 0x148a04bc7e7088d 0xc0432c8309066a)) (q (w 0x123400e829504f2 0x30406a40998036 0x1e0416780a30226 0x13642d68010813b) (w 0x1dc412181eb013a 0x11dc2a783fb033a 0xcd425182490eaa 0x276246827f0cb2))))) (q (q (q (q (w 0x115c21b86690fcd 0x9243d9809d0866 0x1964394848d0796 0x11dc14f409d84fe) (w 0x1ecc04e82370ade 0x17432c87290492 0x2641e583c904fe 0x7600d801d091a)) (q (w 0x19fa02ec27d1045 0xae01580998726 0x220c3b280670431 0x79c45683fb00ba) (w 0x74015848d0f7e 0xf741af401b8036 0xae1ee80e2803b 0xd8a02ec3dd07dd))) (q (q (w 0xf741b2406787ba 0x33e1ee8360813b 0xc62071c3dd0625 0xf7429d40ef87ba) (w 0x44e1ee850a820b 0x1f2a0b5c3dd0b89 0xf742e4417987ba 0x7961ee84d6833b)) (q (w 0x1f5a0f5c3dd0ff1 0xf7418e41fb87ba 0x90e1ee83b2843b 0x4b2122c3dd07bd) (w 0xf743c7412d87ba 0x9a61ee861a84cb 0x16ba13ec3dd0a35 0xf741eb42b987ba)))) (q (q (q (w 0xbe1ee802e8577 0x162a153c3dd054d 0x159403342cd8fba 0xb5e0f08430859f) (w 0x15a216dc48f02b9 0x206a170c23d046e 0xbfe23d8279046e 0xbfc11b86590b21)) (q (w 0xbfe23d82790ffe 0xc06113885f094d 0x44a184c0f50bd9 0x1bd2185c02b0a0e) (w 0x5a40fd43098612 0xc661b8881e8627 0xc763db84e70d2d 0x125c253820309a1))) (q (q (w 0xbee18182fa865f 0x80c0ae818f0a81 0x8e42a0433f894e 0x19a440d43458482) (w 0x4c40ed84ea86b3 0x76c1f3435b89aa 0xd860ed820e86bf 0x229c34282690cb5)) (q (w 0x72e0e5846e86c7 0xb2626c81710591 0xa6a1b2c22910c5 0x9cc1998365035e) (w 0x43421641af824e 0x14c01543658212 0xdc642087e286d7 0xdce2ef80f50d95))))))) (q (q (q (q (q (q (w 0x1cca131c27704c5 0x7342d643958406 0xaba1cbc16d04ea 0x1db40f242af846e) (w 0x137445a85c28767 0x202c3b243bb8896 0xf2e03681f08793 0xf3609184970ea9)) (q (w 0x1f84323825908e1 0x67212cc48d118e 0x1ac1a143d18aae 0x1a521a1c3510742) (w 0x9521a8c6a3096a 0x55e14f829d02ae 0xb3e16282cf0339 0x10b21d0c7ad0639))) (q (q (w 0x2fc34443b38766 0x1f7408943d78dca 0x7ee0ed81fa87bb 0x8b4416841f0541) (w 0x6be11281ae87bf 0x7340b682751155 0xaa13ac4d90666 0x9be13780b10a06)) (q (w 0xa9415484290d61 0x2741a4833887df 0x3d4293433980ce 0x21a42e943498aee) (w 0x1b6c14b860e8807 0xd6220cc309096a 0xd4413c829d0456 0x1fdc0bb83410832)))) (q (q (q (w 0x4042f0422b80b2 0x8ac0a48309096a 0x211429f83a88203 0x9e41d288910dbe) (w 0x4041a8817708be 0x12d43fb834100b2 0x20c40f841018612 0xd620a4c6db005e)) (q (w 0xd0402c8279045a 0x1b7c11e85408457 0x1640b98309096a 0x9e414e82370fee) (w 0x5221acc34100b2 0x97c08085d309aa 0xd0413c8359108a 0x40618484b500b2))) (q (q (w 0x11ea0a4c3590455 0xd0402c81490202 0x40602980ee80b3 0x16602c841906a1) (w 0x108c15982df06ed 0x5260ef81e70a3e 0x163a115c77d08e9 0x138c38440918122)) (q (w 0xd1e1a983468683 0xd46109829d0529 0xba18cc17b0631 0x442c7435389c6) (w 0x1e5408f814886b3 0x5261ef821306a2 0xd440a482790529 0x52413b82948293))))) (q (q (q (q (w 0x1dac379414986a2 0x1e2c01942138836 0x11a2019c4d902f6 0x77c0f384c10462) (w 0x8b43f8417b8292 0x13120f3c275023e 0x196426082290292 0x77e0f381df04f2)) (q (w 0x5ea13ac1770635 0x79c0ef822d0eee 0x6bc09a808c83bf 0x19141a9862e835f) (w 0x9e43b480630a8a 0x8643f581af07be 0x8b422e87770ece 0x206400d406383be))) (q (q (w 0xe6c15641af89b2 0x5a0efc5d108fe 0x5e0e781350452 0x7340f3c22d0541) (w 0xc9c103854a8453 0x12c4386431b853a 0x89418d43518d0a 0x1ddc00b808c8637)) (q (w 0x5e18d8229045a 0x9e41ef408d86b2 0xeec3604229905a 0x99c43486c30d8e) (w 0x734430829b0a7a 0x4d424382010862 0x8b410d82190e4e 0x6dc024826e8433)))) (q (q (q (w 0x6de03b81d5042a 0x11742a584870775 0x63c43486c1036e 0x14f4363861904ce) (w 0x734430855d0536 0x1b0c33c8219045a 0x85620d8244836f 0x16a4122c1b509b5)) (q (w 0x4d42a5863d040e 0x12920dbc1b7045a 0xea4180820110f2 0x1941168777039e) (w 0x8b40db82a108ba 0x123423b41b78432 0x174c01786ba8403 0x1aea0dbc1b70433))) (q (q (w 0x1b0c0db826f89c6 0x9be13786c2836f 0x8b4430826b0c79 0x117416f83688603) (w 0x7860f088c5055e 0x89611283270539 0xc02046c08d036d 0x864046827910de)) (q (w 0x45c10c41b784de 0xf544024219836e 0x5ec10b81350272 0x8b43bb82190666) (w 0x86a046c08d036e 0x8b422e81398292 0x5ee2e581f08293 0x116c0dbc1230cd5)))))) (q (q (q (q (q (w 0x4e410b42198a9e 0x189c07f86f08273 0x9e413f85b9042f 0xe2c18f83090966) (w 0x4dc118813884df 0x136c0da8460826f 0x9bc18f8149100e 0x52618484b30c16)) (q (w 0xc2425980c5042d 0x85a13fc7f7063e 0xe2c18484b3078e 0x1b40bd42178fee) (w 0x9fc10b83ad04c2 0x9bc18f838b0fee 0xf2c1d6417b8292 0x21bc0c0421784c2))) (q (q (w 0x64c2028217018e 0x156444f87a31036 0x9bc2d1838b0fee 0x12cc0bd869f0292) (w 0x1bc2063c31f0612 0xf1c0a4c62701d6 0x12cc3fb838b018e 0xf1c0e340c78612)) (q (w 0x1bc418f838b0f46 0x5ee18484b30fee 0x172c0f8825d0ca9 0x98406281c68303) (w 0xf0c18282e90302 0x9bc18f838b0432 0x1fdc18484b30de2 0xc24259860b02f6)))) (q (q (q (w 0x5ec031860a82f7 0x31c18484b3063e 0x17a20bdc2d3018f 0x189a0c0c5d70976) (w 0x6020e3c6130976 0x1b6a0c0c58d01ea 0x12e430541f18c7e 0x8d407642178c1e)) (q (w 0x98412f8157018a 0x12b42be40c5853a 0x8660d084f3039e 0x9dc0a484ad07b1) (w 0x1ada0a4c18102f6 0x3140c681270432 0xca40a4829f04be 0xee2062c18102f6))) (q (q (w 0x182a0a4c0c502f6 0x3160628149095a 0x52630584ad0771 0x11fa0bdc45f0b69) (w 0x6bc0ef425d891a 0x9be17983e283bf 0x167213fc7bd056d 0x1ff418c42b78812)) (q (w 0xbce204833e85d3 0x1a135c22704d5 0x1bda180c23b046a 0x80414f43058a12) (w 0xb56063823d05aa 0x9842ac83430905 0x6c266426184f2 0xc66206840b0e02))))) (q (q (q (w 0xc6e13c865907c1 0x13641de86410015 0x4841168088863f 0x8b43bb810e8113) (w 0xa842888089021f 0x8a41d08117045a 0x12c41674229845a 0x1a2438b86d50e12)) (q (w 0x43c430813c859f 0x8b4102808904d6 0x178c38d885a8113 0x2240f3413d8ea6) (w 0xba41d182fa8113 0x6643d18461103e 0x95408787fb10ee 0x54426d81b50a22))) (q (q (w 0x22409c827900c6 0x18e116877703ce 0x1c8c33f813d0485 0x234091811f06ae) (w 0x174c01786f70de6 0x8b4095822900c6 0xb4416b818a8113 0xa8209cc063045a)) (q (w 0x8b4044813902a2 0x86c04888488113 0x8b4044809188ba 0x24611680908113) (w 0x43c2ae83330ea1 0x4d4031822d03c2 0x9ac0890122 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,80273610948624),(8,14966702233),(11,122608500007087),(13,133605495619799),(14,1540279456911474758),(16,1099011915513610422),(18,7969898747490334834823),(20,604188189753721874775044161715),(21,157231907782670),(23,869295341987176495),(25,9298217483321826828427),(27,1071953480082833547),(28,1071985919098216587),(31,864774697849069647),(43,1425551),(44,16242131067),(45,12886147136),(46,12987084341976316444752),(48,12886179992),(49,16980123831),(51,1540279456911376406),(61,117659959230487),(65,12886179918),(66,968375086297178265),(68,106115154428042),(70,12953509966),(72,106115154362506),(75,9335147001362890719400),(76,1523770),(78,1540278906820018198),(89,981886983817609243),(92,12886147169),(94,1139544312159510685),(97,8670969634721742692491),(98,15704932475),(99,16242262139),(100,981886983549706264),(103,1540279456911474710),(107,16376332488),(112,1071985917487882413),(113,1504246261309063238),(115,156),(116,138554169466976),(118,1278104),(119,1504245711217672206),(124,105563586494560),(128,1504245711217672239),(130,4722915952814201389078),(135,869295345477451944),(136,94018043199622),(137,28992077946),(138,8412584596254762442891),(139,2064513),(140,14905419600110310195234),(141,92918531571846),(142,95117554827398),(148,194621209362531),(150,21270183481367067735327128900281384994),(153,100058712563728),(154,133603616284810),(155,102816619503751),(157,100067236446375),(159,100066833784966),(160,100067236438150),(164,138554170146939),(166,19109924334234076596652248870003597359),(171,1026926830530494635),(174,16376332457),(181,28186771578),(183,589328374592813001318297878667),(188,27918336122),(189,1058470171944280203),(190,837765199746654346),(191,1053944579064430763),(192,15704998011),(194,9335079440773021106345),(195,106115489988665),(196,11585037196439035723823),(206,28723642490),(207,106114617516185),(211,15638003893),(215,133605629862103),(219,9335142475223409205418),(223,71939498851661743459262606),(227,1053944577856069660),(229,111225898279994890608189457),(232,981886985562972214),(233,105565532856492),(238,2312442300355490579888528234397714),(239,1099011914909606109),(242,28455207034),(244,1094498968694874259),(245,827043686533867342118183862342),(246,837769598330101906),(247,1089973376620331187),(248,128657491189856),(249,1135009368933851207),(252,139104060121269),(253,38690127751168515153149978),(256,1139544312092524721),(258,139104529875121),(260,14942159963120948363279),(261,1135009368933523471),(264,1139544861378617517),(265,81),(266,563012083009724464),(267,1053962172458033249),(268,623992509081533072059217051771),(270,108505815185859775874834502),(274,106115154485414),(276,12953510017),(277,15532708012997374394418),(279,824254950418882710),(290,122057670385831),(292,9335147001363427688605),(297,5234892847),(299,73450656238788712510881960),(300,626471110756020154395644092595),(301,1049464069583937707),(302,139104530219218),(304,76473561196225635710099634),(305,869297543829495962),(306,4722915948415617941542),(308,38690127697123120131727374),(310,9003105606937009897652),(311,76473229078273864857125019),(314,1062978719843836079),(317,981883686357368922),(318,255041945181199821217651351566),(319,599234918771378773706835411149),(325,1139514620849135674),(330,192),(339,188030850195478),(341,12027736546106740891654),(342,9003105606939157643476),(343,133606233612469),(347,9335146994765820952744),(348,4722915955013493014554),(349,4722884429816101527578),(352,106115422724249),(353,1022423230030520473),(355,102265051160634),(356,8670987650767506497709),(357,16980312277),(358,1616822506151526422),(359,623986464193946358960819396630),(361,139104530284722),(362,1139539361538711675),(364,8966144560948835467414),(365,133605160034473),(368,71939498851664492171223212),(369,128104380047494),(373,12886147168),(374,1819518574713471015),(375,12175256455500821782538),(376,109412682375302),(377,134154915651755),(380,128657693294795),(381,121510666264714),(383,76473487184054515358105775),(384,8412584594056007590023),(386,138554169581664),(387,12617973936),(388,1982578),(389,576527824257728526),(390,1245281),(391,584376615431939793531317059724),(392,108203104088588605979025455),(393,38690127715139717798682650),(394,968375086834065561),(395,9297996781647895527547),(396,1139536614437609586),(397,9334921798841533825192),(398,1572993),(399,8670974137219241312424),(401,138553096355963),(404,138554170359931),(405,100949475365900790123339790),(406,209),(407,139102986633397),(410,125358889951436),(411,7969961800084342595720),(412,846853145309220564801958363154),(413,133605831139541),(414,1094502817254269129),(416,8657879137),(417,121510397894811),(418,1026922431410167961),(419,1103514964244193426),(420,16241868923),(421,138554170097787),(422,102258474098735),(424,138550948356198),(427,1135040159353831591),(428,1826990),(429,21436154476303134535663187721095340074),(430,14497095849),(431,302092128416821739677337042970),(432,11437499272096353927190),(433,6125867112462955829451635313467406),(434,1630370142498668579),(437,1288072927291588630),(438,1049460773465284818),(439,564567761230167837053526679699),(440,589328374592853540312551121049),(441,1753174),(445,2028404386284037923462673126735878),(446,7121240444704224657556),(447,316941969902775771846964092950),(449,1026940026482163865),(457,12483043386),(458,15570804917),(459,1071962826737049773),(460,121510666248348),(467,98967590600816),(468,68915892971992665942253714),(473,4722915980854633775146),(475,1053944574902657067),(479,1139536064883155144),(480,1026942225773822109),(484,9335147001364501430425),(486,139103925928117),(488,22482518138),(489,9335110969269954388122),(491,119859250593819),(492,16912711804),(493,100063074705447),(494,4722915952264109932566),(498,29922832695026112912244742),(499,302075505649895039029792260122),(502,98967590600720),(503,1630431716156735555),(506,194620672491619),(507,194621209395299),(508,16040878255),(509,1917155),(510,1982691),(511,13355929156955920621615),(513,15772401710),(516,1876184),(526,1094495120471548102),(529,15638003880),(531,1360206940273500198),(537,1139544312159944886),(541,100062000963623),(551,76473524226176294021570712),(556,1135026965348057115),(558,106115154460838),(563,108202661326189092844003375),(565,824257146489102432),(571,1139544861848338609),(573,1139516821147680944),(580,14351864159359312551942),(588,9298230999068712509610),(597,1139544861915488429),(608,1026919683100868776),(609,119859250683982),(612,851282596369686674),(630,14499438098204019736582),(631,14647012050793696149510),(632,14315123789751604543522),(634,14942159955973048975366),(635,15089733908562725388294),(636,3449143),(637,31435871654542306642878486),(638,3514655),(639,3547451),(640,1053939631262097546),(642,869289297358037089),(643,3547423),(646,3187043),(647,16624574905800796888285198),(649,1876160),(651,55012618834602977764950150),(652,38690127697123120064577550),(654,3547439),(656,98967590600800),(658,102260420436026),(660,3547447),(661,1098999819476074648),(663,119859250683920),(666,13208332681418425950255),(668,7121294487350735511648),(671,1139516821147656367),(672,1026919682631098536),(673,139102717935797),(676,106114617548957),(677,16376070311),(680,869298094524981421),(682,3481935),(683,3514703),(684,1139544860908855483),(687,3383639),(688,3449175),(690,3514711),(691,15975362285431414972430),(692,71939498793112749145948328),(694,119859250684006),(696,1573016),(697,11585406552635603378226),(702,1053941280395296874),(705,3383655),(706,3449191),(707,139102717911193),(710,128655343706208),(711,152),(713,3416427),(722,12953452713),(725,9298230999068712468650),(728,8670987650769452613770),(729,1026942225639637192),(731,70729097265498520244568235),(734,981890284366291008),(735,1572942),(736,139104530268376),(742,133605830647955),(743,138546720129083),(745,1425454),(760,981890282084376666),(761,810742502202212376),(776,14630527066),(785,15704342625),(794,1245249),(800,130857656164570),(802,80273610948704),(806,1135006073687965820),(812,16980418748),(862,100060793004071),(893,76473560948512811589664939),(910,12322934001327489499206),(911,128657491705979),(912,2941231),(914,102261024579611),(916,1139536064882999453),(917,3481959),(919,1058448728514674830),(920,11142297321521979711530),(923,16309330130),(924,11142315338119512449038),(927,139104596893867),(928,9335043399328464060556),(929,127557778735257),(930,139104530088114),(936,9298028310144627409052),(937,3481903),(938,1139544861848338604),(939,16980418780),(942,139101174358189),(943,6442835983),(946,139104530137272),(950,3481963),(951,302075505649890532680580415510),(952,139104530219186),(953,2941271),(955,1876152),(957,1071985917487980717),(958,3449203),(962,11142315338119445266446),(965,1071985919098314891),(966,1071960626908471438),(968,31435871654537908059422734),(969,224308023312483),(971,7084401006900703273116),(976,12953493680),(979,7121222421509420777611),(980,16376070249),(981,869297544030929050),(984,12953550905),(985,134154848641193),(988,13356005721448725102666),(989,12952477745),(992,8670987648018593210506),(993,139104530301116),(995,97318457368710),(1002,1396217595149344818),(1004,1396163716999209010),(1005,9298230999068712870090),(1006,1950088878576943126),(1007,119989577382464785461379138),(1008,139104530301148),(1011,124806650757288),(1012,8781713157805590659276),(1018,8597155617034575487126),(1023,1139516821147615401),(1024,1058452027854921882),(1029,125358889861273),(1030,12953452697),(1032,9335119983616638746824),(1033,127557845917849),(1034,139103791669429),(1036,15973703895),(1037,8929070911221921120426),(1038,119859250946183),(1039,1090000867967975594),(1042,9335147005764158841032),(1046,12953551031),(1047,138550948356208),(1048,12148154542),(1049,837769594638655542),(1050,15089733922307694616582),(1054,1094478076094881962),(1059,1103514961828012178),(1061,8966135548799832473746),(1062,1094498968963571890),(1063,73450582456316567458594962),(1065,1053944573828915243),(1068,11437499272096421175334),(1072,1139516820946280621),(1074,385039),(1076,15772401839),(1077,7969961814928823361671),(1078,15369683096),(1080,1058449279075877039),(1081,1099011914909573335),(1089,124806986391724),(1092,119857236893723),(1093,139104530268344),(1096,1139516821147631786),(1098,11437247068317056942099),(1100,968367938397724810),(1108,109412398870107956040917039),(1114,27717009530),(1115,222109000056931),(1120,106115020071065),(1122,133605159870645),(1123,139104530170044),(1125,139104529817769),(1127,8781469930986696687784)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569478,get4 s2569478 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569478 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x152c10382450535 0x22400b813506ae 0x5e11680630122 0x22637b84b10cfd) (w 0x5ba048c3d10655 0x6d40d98151040e 0xc3bb854b0f8e 0x163c1c486ca826b)) (q (w 0x1bbc235804d0122 0xbc37986f70bc6 0xea408785d306ba 0x65409a845d044a) (w 0x1ddc046882d0542 0x240318229045a 0x7cc45a4017802e 0xa52017c583081e))) (q (q (w 0xcc3e04063802e 0xe424c81ba811b 0x24606c80608073 0x1fa40cd8199060d) (w 0x136408f84230562 0x4d62d280b8821f 0x4d609a85a505d5 0x44087831f02b6)) (q (w 0x43e010849d07d2 0xc7c09cc171119d 0x5be26c8135027b 0x62e26c825b0931) (w 0x2aa09ec4d90279 0x16ac01b858f1132 0x4f408f815502be 0x126c24e810f0316)))) (q (q (q (w 0x8426c83e90c82 0x6c40df82948043 0xfa426c86410932 0xfa43a1816e821f) (w 0x62c120816e8317 0xd641f4810f027a 0x4dc2a040218042 0xcc2d8811102e6)) (q (w 0x242019c4d90c82 0x13640be82910f16 0x4403a8017035e 0xcec01081e90066) (w 0x32c048410f87d2 0x6bc087818f02ea 0xcc0088075002e 0xfa419d802103d2))) (q (q (w 0x1e2c0cd80908067 0xcc2d585b10882 0xfa426c801100ea 0x5c0f4833b035e) (w 0x1e2c06540338042 0x43e16482908197 0xcec0d780750121 0x43c26c81e90196)) (q (w 0x5c01983e9011a 0xe42d8408d8042 0x254117831f02e2 0x13640108033011a) (w 0xb94187402187d2 0x10241b387368067 0x13641cb82948073 0xce1968032811b))))) (q (q (q (q (w 0x24609281970332 0x233c0c981910065 0x47c0d784d90122 0x154414a4033824a) (w 0xcc26c878d093a 0x9b4002884b06ce 0xfa400182fd011a 0x4fc0098019003e)) (q (w 0x84031811f0276 0x63c14d40058676 0x4411f81cd0372 0xa54002858f09b2) (w 0x4e0e68294800b 0xe243a1881303a5 0x148410a83a68033 0x640ad857d0c9a))) (q (q (w 0x6600280210382 0xe242b4834510d5 0x15400884d90072 0x640de81b9006e) (w 0x163c008800509b2 0x54415082948033 0x2e200fc52102a6 0x5440a982a10e86)) (q (w 0x7c07a83ed02aa 0x1302002c0050032 0x1dc446387e10336 0x641b3815c8033) (w 0xc640d7848d04ba 0x161f48473000a 0x1f9c073854906b1 0x66c3f04019800a)))) (q (q (q (w 0x6414a401f918e 0x861c183368033 0x2042019c38105b5 0x12343f080330f66) (w 0x640028407035e 0xde02986c28067 0x13640bb80850371 0x14161811f0526)) (q (w 0x440e7823b0536 0x141fd82950032 0x6401983fa8033 0x69a002c58f000a) (w 0x1446282af070a 0xb1400e4005852a 0x7616a83288033 0x1c7c00e820508f5))) (q (q (w 0x7c200ec0590652 0x39a00ec01d042e 0x15c2019c58f1182 0xc843444039847a) (w 0x1354040837e80ab 0x2364198674810b 0x21ca048c80b1025 0xa3a04ac3bf080e)) (q (w 0x21b432c8777047e 0xefc04a8127024a 0x1a0a04ac48d078e 0x14ba05cc6df097a) (w 0x187436d80cb81fa 0xd2404a80b90e52 0x484211839481fb 0x3f625e80fc821f)))))) (q (q (q (q (q (w 0x3f430980cb0cfd 0xd2404a80b90e52 0x1d140fe87e68173 0x1dcc04e40cb84ba) (w 0xdcc1628081081e 0x3241f8801b0986 0x89c11c843303a2 0x32c198856d082e)) (q (w 0x25c1a4871f08ae 0xe6405c40fd82ba 0x159403d809c8223 0x1ee162840f0b12) (w 0x1a7437780ff0c49 0x16fc21983f100f6 0x25c46282270472 0xcf406583730662))) (q (q (w 0x17043b2815d082e 0x1ee15a8349091a 0x3e401fc03f00b9 0x3e626a855f0aea) (w 0x33c33680810c09 0xcc404180f90032 0x48415788150196 0x136a00cc3b50692)) (q (w 0x25c1188433085e 0xb7c1b9852b0032 0x1ec1bc838d070a 0xad41a4848d08ae) (w 0x71a00cc1110172 0x1f0c00c858d01d6 0xfec12e40198692 0x161c120809680f7)))) (q (q (q (w 0x1702041c2b5071a 0x2e415a824901fa 0xf1c38f8457091a 0x33e1a487c30032) (w 0x158c39584670805 0x130c04082c500ce 0xab41f8888303a2 0x33c1bc838506e6)) (q (w 0x115c2b680830192 0x641e382490e3e 0xacc1a4848d0f86 0x16f200cc0b9056a) (w 0xa3c1e380cf8c6a 0x7e41a48097047a 0xa1c03040f98996 0xad41c680f9051a))) (q (q (w 0xa2030c0190172 0xa61a480c507f6 0x57404b82870529 0x132c0fc848d00c2) (w 0x641a480b9056a 0x18616f87648033 0xd2405c80191116 0x183425885f68033)) (q (w 0x3f616f84a68173 0x15d42af807d00cd 0x7d434081dc80cf 0x274084824d00be) (w 0x15940d6802b041e 0x52c28e85070a52 0x104c3c8858b0b12 0x22c098820b09f6))))) (q (q (q (q (w 0x1c0c258868080bf 0x23402f840280fb 0x124418b818300c6 0xd441b981f301fa) (w 0x11cc20b8421067a 0x641a583230692 0xfc4207835080bf 0xdcc1c2841c80c7)) (q (w 0xc8c1a482bf03e6 0x3f62e78678813b 0xb3a088c05f0951 0xdcc04080850642) (w 0xe341c280b90112 0xed426a811106f2 0x44600c80fd013a 0xfc05c806706e5))) (q (q (w 0x13541bc838d070a 0xed404484a9002e 0x23407e805f013a 0x1a9201fc0190222) (w 0x14c0d5405f81fe 0x1d42033c57b0a3a 0x19c02e8379118a 0x23409882a10382)) (q (w 0x174c1a8805f002e 0xd2c1a484d508be 0x12c4316882f0642 0x12c438283c109b6) (w 0x22401f8323076a 0xb1a02fc01901fa 0x22402f86830782 0x17e01f80190646)))) (q (q (q (w 0x1a94033c23f0171 0x22402f80ff01f6 0x1c1419183c10c5a 0x2e2046c0190962) (w 0x2e611f809d81e2 0x22405c80f70d49 0x64046803f0962 0x3c40338676807f)) (q (w 0xfc044805f01ee 0xe4c04440198032 0x5c407088ce807f 0x9041198239062e) (w 0x17e1a584d90022 0xe641e480bd0105 0x1dec3e140678562 0x14941b9408d88ae))) (q (q (w 0x2e61a48019000a 0x8e41c684231115 0x4841a4803f0b0e 0x74402a808481c3) (w 0xed433f852b1106 0x12340ef800506e6 0x130c1a48019007e 0x32202ac0e10192)) (q (w 0x1ca4163408581e2 0x57433f8085071a 0x1c7c0468055012e 0xfc246868309b2) (w 0x15605c83490032 0x20c119808d0051 0x17dc1c683c90b0e 0xf0c04a867f01e2))))))) (q (q (q (q (q (q (w 0x1a0c00c84d900aa 0xa61a4803f091a 0xa2c3cb88cf0021 0xf240ae823f0466) (w 0x1a0c26c80e11016 0x10d43e1843d0606 0x12340ef839d0e3e 0xd2401f80290032)) (q (w 0x20e16583ce80ab 0x216246815d0516 0xd541e780bd01f1 0x1f0c02a852b010a) (w 0xe74181871f086a 0xfc24681df0052 0xd2400c80050d06 0x12f411e85f08053))) (q (q (w 0xabc2f8403f8052 0xb7c295803f04ae 0x1439480bd00ce 0xa425e86db0e3e) (w 0x123400c81df080e 0x20a01fc0e70692 0x110c13d8303051a 0x136426582f30406)) (q (w 0x57401484bd0e3e 0xfc3b2848d0032 0x8dc06740558692 0x115c06b82b700ce) (w 0x1d940ae80550f86 0x77c38f8407007e 0xfe1a48019091a 0x12343b2815d0195)))) (q (q (q (w 0x32c465813480ab 0x23402a880b0a56 0x77c203800509b2 0xe6c1ce83c3091a) (w 0xfec1a48019007e 0xd2400c848d03be 0xfc04e8088807f 0x1743ef854c80ab)) (q (w 0x8742ba855703d6 0xfc4031802f0b12 0x105c41787db0642 0xd440f9805f0952) (w 0xdcc26c83b509aa 0xd2c25e84bb000a 0xa425886b500fa 0xc8c04480fd073a))) (q (q (w 0x1541a4803f0032 0x202c1e283d88033 0xc8c38280550032 0x6601484b1007e) (w 0x3d42f784b10bad 0x67c14a40298112 0xe5416f810e805f 0x104201fc8c7065e)) (q (w 0x7440408131059a 0x1a41d880c90ada 0x15c202ac1d503da 0x6e42e98055002e) (w 0xfc421a84370e8a 0x5541c7844f069e 0x105c16f84a102b6 0x202c002837309b2))))) (q (q (q (q (w 0x25c0ae87e108aa 0x643ab801f007e 0x1761a48029091a 0x57422a880b0ae1) (w 0x222c3f0823d091a 0x7c01f809700ba 0xd2401480190eae 0x202c01c403f8302)) (q (w 0x1f840c0845502ba 0x643ab8349091a 0x15420140398052 0xfc420b83730242) (w 0xb7c15e834f0e8a 0x113c21a803f1116 0x57440583350072 0x12343f0818108aa))) (q (q (w 0xa400c87570692 0x15400b80ce80ab 0x10d415e834f0756 0xe4445844f05be) (w 0x1d5c0ae880b066a 0x60422a803f091a 0x641a480290fc2 0xe54030810e8073)) (q (w 0x1d5c01c80970406 0x64014801f118e 0x9f438440198692 0xbc2c7401f8d86) (w 0x1340e4827c8053 0xe644480b2805f 0x72a01fc1690571 0x21c44a4055864a)))) (q (q (q (w 0x31c0f180c480bb 0x53c0a3841080bf 0x18e0b4873080c3 0x19e1f4800500b1) (w 0x1ffa034c2731079 0x98403484c11196 0x57c171407d891a 0x1cc410488b68103)) (q (w 0x4a2041c1690e72 0x46428682090a32 0x20c0e181c509e2 0x32041c1691152) (w 0xa7a042c281050a 0x99c3d8408786e2 0x5dc29f881a8113 0x2fc015408d802e))) (q (q (w 0x2561e387408057 0x20a04bc1690259 0x1db40ed81d703b2 0x44c0f280970a3a) (w 0x25e42683088107 0x13c204ec4e30c11 0xe5c17040b383ee 0x2e613c829b0cb2)) (q (w 0x9e4438848d0ea9 0x231c1a1825c817b 0xd0c23e85588193 0x5b406487aa8197) (w 0x2e413c83f9017a 0x1a424986fa8173 0x2e40e781cd0636 0x9e4046406984f2)))))) (q (q (q (q (q (w 0x125c03482790eaa 0x5c17f81cf0636 0x5b40db408d80d2 0x1a600b8069011a) (w 0x23633884e30ccd 0x6dc091865902ad 0x180205cc01704f2 0x123439f409d813a)) (q (w 0x1234108825c817b 0x2f43d5825f0196 0x1f205cc2790172 0x1f0c3aa8433086e) (w 0x9e432c8017091a 0x138c36d407d8172 0xbc35d40b98dca 0x1bbc33385e30de6))) (q (q (w 0x214a017c2130cae 0x1c3a05ec3b709c6 0x7a064c6f109c6 0x7e33885eb009a) (w 0xf3414f82011035 0x5c05e811704f2 0xc42026c163063a 0x1ea405ec7310e42)) (q (w 0x211c00485008197 0x5c23b83cd1036 0x7ba067c201063a 0x5c10080cf1062) (w 0x33e08b81a1063a 0xc7414d823f0b1d 0x1b403d40cf819e 0x45c13c84c903de)))) (q (q (q (w 0x33c0ff831d002e 0x1cc43dd885880db 0x14cc298875309f2 0xc7426a81db049e) (w 0x16dc448407b8262 0x1a24271867e819f 0x18a4271861e81af 0x3de1bd824e81c3)) (q (w 0x3e61d384e30a41 0x6a409981c907b5 0x13418e8017035a 0x178c271803681f7) (w 0xa1c07c40378096 0x45c18e85a5053e 0x87c24380ca8097 0xa94231814d06b6))) (q (q (w 0x10042c9842d0856 0x1cc41f980bd0a2a 0xd0437740bd89aa 0x13406b80bd0197) (w 0x33c10083090382 0xa7c18e81a100da 0x5c04680c9063a 0x5c04640bd863a)) (q (w 0xdc07d40c9863a 0x76c12785330ea6 0x1354169830901ae 0x9e4133806d009a) (w 0x45c064831d017a 0x13611b80f8806f 0x134416f84550b65 0xa0c24b84a5099e))))) (q (q (q (q (w 0xaa036c31d046e 0x48c025402b80a6 0xc7411e804c8097 0xc7402582a1009b) (w 0x14e00d87e08097 0x150c254815b01f1 0x11540268335017b 0x45c01b840b08ae)) (q (w 0x13405e81168193 0x14c41f2822a817b 0x59c03f80790442 0x1dbc1f3825102ca) (w 0x35c05a81db00f6 0x99c144827901c2 0x234098811709aa 0x121c14e831d002e))) (q (q (w 0x2740a1815b094a 0x2f4036838901f2 0xdc08b804d0eee 0x1d41be406d863a) (w 0xf3c1a3836d0122 0xc0c004803d066a 0x134c24a881f05f6 0x49414384ab031a)) (q (w 0x14c184806d0246 0xc74065804b0192 0xf605c8037022e 0xf601e81a106b1) (w 0x134c1e380e501c1 0x8fc026809d08ae 0xf401b81170536 0x9bc1e9404b863a)))) (q (q (q (w 0x1ddc19a818480a7 0x14c41283fc80db 0x1ddc03682b108aa 0xa1c141804d01f2) (w 0xfa401b8117063a 0x2442c74053807a 0x63440f839f06da 0xefc1e18385017a)) (q (w 0x12c06484d30f86 0xf41f480530cb2 0xde01b8117063a 0xbc271801f0d85) (w 0xdcc0d081c10426 0xa7c18e8017006e 0x7e08b831d050e 0x13414e828901cd))) (q (q (w 0x7e18e8117003e 0x1d7418e804d0539 0xbe18e801f0ba6 0xa8401782870099) (w 0x73c07c4037863a 0xa1c00f85d3006e 0x45c18e802f0506 0x181c256860c803f)) (q (w 0x1403e8294805f 0x20340e68218806f 0x524078802f0022 0x6402f8037060a) (w 0x16c2a480ec805f 0x42c083850e806f 0x6941ee403d8212 0x12e00f81fb03b6)))))))) (q (q (q (q (q (q (q (w 0x11b2026c48d0611 0x11cc1fe4053803e 0x17e00f810480b7 0x44a036c01f1169) (w 0x7c0b54075803e 0x1ee00f817880f3 0x79203ec01f0339 0x213c184407f803e)) (q (w 0x2464398308811b 0x99204ec2d90611 0x7c13440b5803e 0x2f600f82ba8173) (w 0xc22064c47304fd 0x6c18440cb8b9a 0x33e00f85188037 0xc2206bc01f06c5))) (q (q (w 0xabc18440e184b2 0x3b600f83b281cb 0x16207cc01f0615 0x11cc063405988e6) (w 0x15600f8054818f 0xc2207dc01f0625 0x7c01f4005800a 0x7e00f8082807f)) (q (w 0x199a017c02f0611 0xa52041c5d501ea 0x8ec00540fd8066 0x3d40074105846a) (w 0x12c07c400f8c8a 0x180c08185e48097 0xa0c29041038dda 0xfd417684748213)))) (q (q (q (w 0x32c032809c821f 0x292032c08d012e 0x2c405e40238046 0x144c11f8776811b) (w 0x3d437740978206 0x76c04c409d8bce 0x2740418131041e 0x32e02c807909f2)) (q (w 0xc04d8389013d 0x25c08a4103802e 0x26c04088128223 0x44e08180170006) (w 0x44c05687a70209 0x40c00b80030136 0x20040654113812e 0x6e00b801b05f2))) (q (q (w 0x174c06b851d00e9 0x25417b82630696 0x36c43280410036 0x10c0c685d300ae) (w 0xa640e08017039a 0x2c0ad88128037 0x27c03b82990036 0x44c03880a30206)) (q (w 0x25c00b80030136 0x31406183228037 0xc5421081608087 0x44400180170282) (w 0xbd40bf8040812b 0xac21340418186 0xd3412984fd0a3a 0x2e4098807d00ea))))) (q (q (q (q (w 0xaf40208083013a 0x444328043012a 0x1dc00b85d300ae 0x25c13b82850512) (w 0xac0e785a48057 0x27c050807301a2 0xc04d80a30222 0x5c264811301a6)) (q (w 0x204a00dc01b04ee 0x33408280ad02be 0xae04b82850222 0x2194020c01901f1) (w 0x8ec14c81cf0ba6 0x2bc0204043815e 0x10600d80770182 0x145c0e681050539))) (q (q (w 0x15e04b8003002e 0x15c2e988650081 0xec03b802b0086 0x40c00d80350182) (w 0xe00b80030136 0xe0a00dc0930239 0x25c1b7402b812e 0x3604b800c806b)) (q (w 0x1a005c0970015 0x25c1e04007812e 0x10604b85688077 0x21a021c0970601) (w 0x25c0424057812e 0x8604b802080e7 0x19203bc0970209 0x1c406a4065812e)))) (q (q (q (w 0xa740e7810880e3 0x14e2042c8610542 0x1524150829d039e 0xc1403685a0810f) (w 0x8f401b852080db 0x25614b8237047e 0x9cc072808d0cfd 0x187c0298521082e)) (q (w 0x7040e781cd04ce 0x254150829d010e 0x5c33380e900da 0x8f429040538de6) (w 0x14c042875d046e 0x1aa404582a680a7 0xaa4151853480db 0x1a3c07985da810b))) (q (q (w 0xa941518100810f 0x161404286ae811b 0x23435340858aa6 0x1ab2042c651010a) (w 0x1fc2aa808d8e3a 0x1acc35382a50546 0x1cbc1f740958032 0x38c095804908ca)) (q (w 0x1db4207841501de 0x1e403f85850aaa 0x21415482a50546 0x25435386b30d5e) (w 0x16422f881880ff 0x21a40424059818e 0x24402686b4812f 0x1ac41fd801d095a)))))) (q (q (q (q (q (w 0x1fc0338059012e 0x3fc30b401d810a 0x382026c3c70d5a 0x1a3c02680c5005e) (w 0x12b435586b500d2 0xbe04286b10972 0xa9415185570119 0x1b2026c6a70d66)) (q (w 0x12407785530ac2 0x1a9c04282a50e5e 0x1054095801d012a 0xa8c154804d0b12) (w 0x1ee435880498d5e 0x166435982a9054a 0x1240174059809a 0xbe04a807f003a))) (q (q (w 0x9d422480550bb5 0x1a3c017805b018e 0x1fc02c86b500d2 0x25400e804d0b4e) (w 0x7604286b30d4e 0x7432f8017010d 0x1600283ea803b 0x1bca017c11f0271)) (q (w 0x93a024c62901d6 0x15cc14c404d84ce 0x7427740558372 0x600e800080b3) (w 0x13da034c01d09e9 0x74276406d803a 0x21600e883480ff 0xdea043c01d0411)))) (q (q (q (w 0x74244408d803a 0x7e00e801e8123 0xa00ec01d01ed 0x117c01740038012) (w 0xbe12381a88013 0xb6127802d04a1 0xfb204ac30d0c01 0xa5204bc2850502)) (q (w 0x148204dc58f101a 0x26c009802901fa 0x1412014c58f0022 0x67c14f80138026) (w 0x26e0088029052a 0x4ac163888906bd 0x87c142818f0372 0x15c3d082a10082))) (q (q (w 0x20c0cf826709b2 0x440cf8013002e 0x19c014809b052a 0x162c783e9000a) (w 0x76c05e808900bd 0x10ec3ee80748027 0x24c001811a8053 0x10c01180068083)) (q (w 0xc00740238126 0x10e073858f011e 0xac053801506e9 0x140498023008a) (w 0x2940ac82988057 0xbc401a40578476 0x15c00680450042 0xac021800f00d6))))) (q (q (q (q (w 0x1406c80dd0062 0x8601980e70b1e 0x8ec015c3890151 0x8c02180730063) (w 0xcc0738021050a 0x1dc01540358b1e 0x8c0218035001e 0xcc0738021050a)) (q (w 0x24c01240218b1e 0xb741ba4025870e 0x9402180a70057 0x163c002803b070e) (w 0xaa010c02101ce 0x9a012c005070e 0x10c2c780250062 0x9411f80a4804b))) (q (q (w 0x2072012c58f0086 0x840cb80d50582 0x39c0198023050a 0xa62010c58f004a) (w 0x8c1428021047e 0xcc073858f004a 0x1c005800e8043 0x8fc02087f4800f)) (q (w 0x202005c3891026 0x140558375002a 0x14001801a800b 0x8fc409800b000e) (w 0x8403780330712 0x1d2001c0e70b1e 0x1bc42c6867f0ace 0xe0018294800b)))) (q (q (q (w 0x22005c6230de1 0x1b6a004c017039a 0x22c1b0400f8e4a 0x1e0068006802b) (w 0x67c07e80e70a92 0x163c00882950b1e 0xfdc0368580801b 0x6e00f86e28023)) (q (w 0x21a2010c24b041d 0x188c2c64023801a 0x3b40368792804b 0x1ec2c9816906ca) (w 0x1ce43118004804f 0x73407e8006800b 0xa62015c2a1039e 0xc60e081a3009a))) (q (q (w 0x5940348581021d 0xb412780b7010a 0x1df40ed80bd0312 0x12dc03a84ff00f2) (w 0xba016c12f020e 0xc4016804b01be 0x87c03a84ff0a3a 0x540ed808b00be)) (q (w 0xdcc25b807909f2 0xb600b80830006 0x1f62012c4bb0049 0x23400e80910166) (w 0x18840a281c3025e 0x2ec01e81a90f0a 0x13e404580df0162 0x1d427f851d00f2))))))) (q (q (q (q (q (w 0x760b4800306e6 0x116401e86dd0035 0x22c06f80bf07ae 0x1f5200dc00306e6) (w 0x70c0978299011a 0x1b7414481c1038a 0xf5c00d80050f0a 0x13e406f80bf0176)) (q (w 0xdcc03a851d00f2 0x2c00b80830006 0x2fc308800e800b 0xf1c00e80488037) (w 0x4bc01382e7075e 0x37c05d80b70f0a 0x3403a851d015e 0x940028038803b))) (q (q (w 0x87c0958054800b 0x1e427c805f041e 0x52017c07509fe 0xdcc041802d0262) (w 0x1e427c80170006 0x1c32016c025002b 0x23200fc6f9003e 0x1c22018c1c50386)) (q (w 0x33c01e801f803e 0x61c106403382d2 0xd603181310382 0xfc0858267003e) (w 0x13e401980df01f6 0x20c03a851d00f2 0x33c00e401f802e 0xbba00ec16901be)))) (q (q (q (w 0x151c01383390556 0x1fc01a855b0a9a 0x764133800100b2 0xfc028804f0216) (w 0x741b580f901f6 0x1474041808b003e 0x1d427e856509f2 0x1941b9807d00f2)) (q (w 0x941fd80170722 0x62e9802d0016 0x3ac1ff844d04e1 0x14dc37787090252) (w 0x12fc04380350afe 0x99c27c851d0b26 0x3e408581d703b2 0x1e403a807b003e))) (q (q (w 0x1404580fb007e 0x400183730106 0x5c14b85d3005a 0x4a000c00b004a) (w 0xdc2f940058116 0xa5c11f823d046e 0x402980f10056 0x42005c0230003)) (q (w 0x11c0384011821a 0x2540738097000e 0x5c041802f039e 0x12003c00908be) (w 0x5ec0648007015e 0xc1b9808b08be 0x76c02d80f101ea 0x1e00680170106))))) (q (q (q (q (w 0x1e00380150ba5 0x260988021019d 0xdcc04580df0bce 0x13e42e980f50106) (w 0x5c001800b00f2 0x14b40308222801b 0x1740eb80870022 0x18ec35e820f041a)) (q (w 0x13e400b82970d7e 0x13f41b580790b0a 0x3e4027805100fa 0x174c00680138116) (w 0x109407880070016 0x20c00183730002 0x37c0044007802e 0x2600183730116))) (q (q (w 0x174c004875f01f1 0x1bbc03c84f90046 0xdcc0458001000e 0x1e00b80830006) (w 0x20c1b9801b0009 0x1600b8003000e 0x174a004c0070035 0x1400480230026)) (q (w 0xc1b98001084a 0x2607880170106 0x440b280610119 0xc40ec820d016a) (w 0xa421d8051009e 0x13e42c280230ba6 0x3c03c800501f2 0x2437586ef0de6)))) (q (w 0x22c0008425000e 0x5c041800306e6 0xb0414a80990032 0x14a80e70b1e) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h15 h16 h31 h55 h59 h72 h79 h95 h97 h103 h112 h115 h120 h123 h124 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2569478 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1323 82),(R u34 (R u18 Z2557 18) 34),(R Z3931 u112 112)⟩,⟨Z522,Z1538,(R (R Z2960 u123 123) u125 125),Z4057⟩,⟨(R u16 Z794 16),(R u34 Z1911 34),Z3341,Z4148⟩,⟨Z1072,(R u124 Z2252 124),Z3774,Z1072⟩⟩,⟨⟨Z139,Z1397,(R u124 Z2693 124),Z3953⟩,⟨Z593,(R (R (R Z1657 u80 80) u95 95) u128 128),(R u124 Z3117 124),(R Z4075 u120 120)⟩,⟨(R u82 Z907 82),Z2019,Z3574,(R u82 Z907 82)⟩,⟨Z1129,Z2309,Z3826,Z1129⟩⟩,⟨⟨Z244,(R u124 Z1440 124),(R Z2748 u125 125),Z3996⟩,⟨Z652,Z1751,Z3185,(R Z4109 u103 103)⟩,⟨(R Z969 u115 115),Z2109,Z3637,(R Z969 u115 115)⟩,⟨Z1182,Z2362,Z3881,Z1182⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z1496 u95 95) u125 125),(R (R (R Z2855 u103 103) u115 115) u120 120),(R Z4038 u103 103)⟩,⟨(R u15 Z735 15),(R u98 Z1840 98),(R u63 Z3268 63),(R Z4127 u115 115)⟩,⟨Z1021,(R Z2193 u59 59),Z3719,Z1021⟩,⟨Z1265,(R u63 (R u15 Z2398 15) 63),(R Z3908 u72 72),Z1265⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1363 u31 31) u59 59),(R u98 (R u82 Z2583 82) 98),(R Z3936 u120 120)⟩,⟨(R u15 Z529 15),Z1542,Z2972,(R Z4061 u120 120)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1948 98),Z3488,(R (R Z4154 u115 115) u120 120)⟩,⟨(R u18 Z1083 18),(R u124 Z2259 124),Z3791,(R u18 Z1083 18)⟩⟩,⟨⟨(R u1 Z206 1),Z1425,(R Z2721 u55 55),(R Z3957 u120 120)⟩,⟨(R Z614 u80 80),(R u34 (R u1 Z1669 1) 34),(R (R u124 (R Z3122 u123 123) 124) u128 128),Z4081⟩,⟨(R u82 (R Z916 u66 66) 82),Z2028,Z3579,(R u82 (R Z916 u66 66) 82)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2320,Z3832,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z300,Z1456,Z2753,(R Z4010 u120 120)⟩,⟨(R Z666 u79 79),Z1768,Z3201,Z4114⟩,⟨(R u18 Z974 18),(R u34 Z2119 34),Z3651,(R u18 Z974 18)⟩,⟨Z1192,Z2374,Z3885,Z1192⟩⟩,⟨⟨(R u65 Z449 65),Z1504,Z2874,Z4042⟩,⟨(R u16 (R u15 Z780 15) 16),Z1854,Z3317,Z4132⟩,⟨Z1038,Z2200,Z3733,Z1038⟩,⟨Z1277,(R u127 Z2420 127),(R Z3913 u72 72),Z1277⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1369,(R (R Z2616 u55 55) u59 59),Z3944⟩,⟨Z546,Z1548,(R u124 Z2995 124),(R Z4067 u103 103)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1959,Z3525,Z4159⟩,⟨(R u82 Z1108 82),Z2276,Z3800,(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u124 Z1429 124),Z2729,Z3983⟩,⟨(R u15 Z621 15),(R u98 Z1735 98),(R u63 Z3128 63),Z4093⟩,⟨Z935,Z2064,Z3593,Z935⟩,⟨Z1158,(R Z2327 u125 125),Z3854,Z1158⟩⟩,⟨⟨(R u15 Z317 15),(R Z1470 u31 31),Z2768,Z4020⟩,⟨Z714,(R (R (R Z1795 u97 97) u103 103) u115 115),(R (R Z3226 u125 125) u128 128),(R Z4118 u115 115)⟩,⟨(R u82 Z997 82),(R u98 Z2148 98),Z3680,(R u82 Z997 82)⟩,⟨(R (R Z1231 u72 72) u120 120),(R Z2378 u112 112),(R Z3899 u72 72),(R (R Z1231 u72 72) u120 120)⟩⟩,⟨⟨Z497,Z1526,(R Z2884 u55 55),(R Z4046 u120 120)⟩,⟨(R u16 (R u15 Z784 15) 16),Z1877,Z3323,(R Z4136 u112 112)⟩,⟨Z1053,(R Z2219 u123 123),Z3741,Z1053⟩,⟨Z1285,Z2488,Z3918,Z1285⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1390 u95 95) u123 123),Z2653,(R Z3949 u103 103)⟩,⟨Z558,(R (R Z1653 u80 80) u95 95),Z3016,Z4071⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1984 u55 55),Z3540,Z4166⟩,⟨(R u82 Z1115 82),Z2300,Z3808,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z233 65),(R u124 Z1436 124),Z2739,Z3988⟩,⟨(R u15 Z631 15),(R u98 Z1740 98),(R u63 Z3138 63),(R Z4104 u103 103)⟩,⟨Z960,Z2089,Z3613,Z960⟩,⟨(R Z1177 u95 95),Z2339,Z3873,(R Z1177 u95 95)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z1479,Z2789,Z4033⟩,⟨(R Z720 u80 80),(R u98 Z1827 98),(R u127 Z3260 127),Z4123⟩,⟨(R u82 Z1008 82),(R u98 Z2160 98),Z3697,(R u82 Z1008 82)⟩,⟨Z1247,(R u63 Z2388 63),(R Z3903 u72 72),Z1247⟩⟩,⟨⟨Z515,Z1530,Z2946,(R Z4053 u103 103)⟩,⟨(R u16 Z789 16),(R (R Z1899 u97 97) u103 103),Z3333,(R Z4141 u115 115)⟩,⟨Z1065,Z2223,Z3763,Z1065⟩,⟨(R u18 Z1303 18),Z2513,Z3925,(R u18 Z1303 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1325 82),(R u34 (R u18 Z2560 18) 34),Z3933⟩,⟨(R u15 Z524 15),Z1539,(R (R Z2961 u123 123) u125 125),Z4058⟩,⟨(R u16 Z795 16),(R u98 Z1936 98),Z3462,Z4151⟩,⟨Z1076,Z2253,Z3784,Z1076⟩⟩,⟨⟨Z175,(R Z1420 u60 60),(R (R Z2696 u115 115) u120 120),Z3954⟩,⟨Z594,(R u34 (R u1 Z1663 1) 34),(R (R u124 (R Z3118 u123 123) 124) u128 128),Z4076⟩,⟨(R u82 Z910 82),Z2020,Z3575,(R u82 Z910 82)⟩,⟨Z1130,Z2311,Z3829,Z1130⟩⟩,⟨⟨Z281,Z1441,(R Z2750 u125 125),Z3998⟩,⟨Z653,Z1752,Z3198,(R (R Z4110 u103 103) u120 120)⟩,⟨Z970,(R Z2112 u97 97),Z3639,Z970⟩,⟨Z1186,Z2363,Z3882,Z1186⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z1497 u95 95) u125 125),Z2870,Z4039⟩,⟨(R (R u15 Z750 15) u31 31),(R u98 Z1841 98),(R u63 Z3272 63),Z4128⟩,⟨Z1023,(R Z2195 u59 59),Z3721,Z1023⟩,⟨Z1268,(R u63 Z2399 63),(R (R Z3909 u72 72) u112 112),Z1268⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1364 u31 31) u59 59),(R u98 (R u82 Z2586 82) 98),Z3937⟩,⟨(R u15 Z531 15),Z1545,(R Z2989 u60 60),Z4062⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1949 98),Z3493,(R Z4155 u115 115)⟩,⟨(R u18 Z1087 18),(R u124 Z2265 124),Z3792,(R u18 Z1087 18)⟩⟩,⟨⟨(R u1 Z207 1),Z1426,(R Z2722 u55 55),Z3958⟩,⟨(R Z616 u80 80),(R u34 Z1719 34),(R u63 Z3125 63),Z4083⟩,⟨Z917,Z2031,Z3585,Z917⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z2323 u125 125),Z3835,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u15 Z308 15),Z1464,Z2755,Z4012⟩,⟨(R Z670 u79 79),Z1769,Z3223,(R Z4115 u112 112)⟩,⟨(R u18 Z981 18),(R u34 Z2125 34),Z3661,(R u18 Z981 18)⟩,⟨Z1202,Z2375,Z3886,Z1202⟩⟩,⟨⟨(R u65 Z450 65),Z1507,(R Z2880 u55 55),Z4043⟩,⟨(R u16 (R u15 Z781 15) 16),Z1866,Z3318,(R Z4133 u112 112)⟩,⟨Z1048,Z2209,Z3735,Z1048⟩,⟨Z1280,(R (R (R Z2430 u79 79) u103 103) u112 112),(R (R Z3914 u72 72) u120 120),Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1370,(R (R Z2619 u55 55) u59 59),Z3945⟩,⟨Z547,Z1551,Z2998,Z4068⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1979 u55 55),Z3536,Z4161⟩,⟨(R u82 Z1109 82),Z2294,Z3803,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z227 65),(R u124 Z1430 124),Z2730,Z3984⟩,⟨(R u15 Z622 15),(R u98 Z1736 98),(R u63 Z3135 63),(R Z4095 u120 120)⟩,⟨Z936,Z2068,Z3594,Z936⟩,⟨Z1161,(R Z2328 u125 125),Z3861,Z1161⟩⟩,⟨⟨(R u15 Z320 15),(R Z1471 u31 31),Z2778,(R Z4022 u103 103)⟩,⟨Z716,Z1799,(R (R Z3227 u125 125) u128 128),Z4119⟩,⟨(R u82 Z998 82),(R u98 Z2151 98),Z3683,(R u82 Z998 82)⟩,⟨(R (R Z1234 u72 72) u120 120),(R Z2379 u112 112),(R Z3900 u72 72),(R (R Z1234 u72 72) u120 120)⟩⟩,⟨⟨Z498,Z1527,Z2912,Z4047⟩,⟨(R u16 (R u15 Z785 15) 16),Z1886,Z3324,(R (R Z4137 u112 112) u120 120)⟩,⟨Z1058,(R Z2220 u123 123),Z3756,Z1058⟩,⟨Z1286,Z2499,Z3921,Z1286⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1392 u95 95) u123 123),Z2654,Z3950⟩,⟨(R Z559 u79 79),(R (R Z1654 u95 95) u128 128),(R u124 Z3111 124),Z4072⟩,⟨(R u82 Z901 82),Z2013,Z3542,(R u82 Z901 82)⟩,⟨(R u82 Z1120 82),Z2303,Z3809,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1437,Z2742,(R Z3993 u103 103)⟩,⟨(R u15 Z632 15),(R u98 Z1742 98),(R u63 Z3139 63),(R (R Z4105 u103 103) u112 112)⟩,⟨(R Z965 u115 115),Z2093,Z3620,(R Z965 u115 115)⟩,⟨(R Z1179 u95 95),Z2341,Z3874,(R Z1179 u95 95)⟩⟩,⟨⟨(R u1 Z417 1),Z1481,(R Z2802 u120 120),Z4034⟩,⟨(R Z721 u80 80),(R u98 Z1828 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R Z4124 u112 112)⟩,⟨(R u82 Z1009 82),(R u98 Z2161 98),Z3703,(R u82 Z1009 82)⟩,⟨Z1248,(R u63 Z2390 63),(R Z3904 u72 72),Z1248⟩⟩,⟨⟨(R u15 Z518 15),Z1533,Z2947,Z4054⟩,⟨(R u16 Z790 16),(R (R Z1900 u97 97) u103 103),Z3335,(R Z4142 u115 115)⟩,⟨Z1069,Z2224,Z3764,Z1069⟩,⟨(R u18 Z1306 18),(R (R Z2537 u97 97) u115 115),(R Z3928 u103 103),(R u18 Z1306 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1329 82),(R u34 (R u18 Z2561 18) 34),(R Z3934 u115 115)⟩,⟨(R u15 Z525 15),Z1540,(R (R Z2964 u123 123) u125 125),(R Z4059 u115 115)⟩,⟨(R u16 Z796 16),(R u98 Z1937 98),Z3465,Z4152⟩,⟨(R u18 Z1077 18),(R u124 Z2257 124),Z3787,(R u18 Z1077 18)⟩⟩,⟨⟨Z176,Z1421,Z2700,(R Z3955 u115 115)⟩,⟨(R Z612 u80 80),(R u34 (R u1 Z1666 1) 34),(R (R u124 (R Z3119 u123 123) 124) u128 128),Z4078⟩,⟨(R u82 Z912 82),Z2021,Z3577,(R u82 Z912 82)⟩,⟨Z1141,Z2313,Z3830,Z1141⟩⟩,⟨⟨Z293,Z1447,(R Z2751 u125 125),(R Z4000 u112 112)⟩,⟨Z654,Z1763,Z3199,(R Z4111 u103 103)⟩,⟨(R u18 Z971 18),(R Z2114 u97 97),Z3642,(R u18 Z971 18)⟩,⟨Z1189,Z2364,Z3883,Z1189⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z1499 u95 95) u125 125),Z2871,Z4040⟩,⟨(R u16 (R u15 Z778 15) 16),Z1850,(R u63 Z3273 63),(R Z4129 u120 120)⟩,⟨Z1025,(R Z2196 u59 59),Z3722,Z1025⟩,⟨Z1273,(R u63 (R u15 Z2401 15) 63),(R Z3911 u72 72),Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1366 u31 31) u59 59),(R u98 (R u82 Z2587 82) 98),Z3939⟩,⟨Z541,Z1546,(R u124 Z2992 124),Z4064⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1950 98),Z3495,(R Z4157 u115 115)⟩,⟨(R u82 Z1103 82),(R u124 Z2269 124),Z3793,(R u82 Z1103 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u124 Z1427 124),(R Z2726 u55 55),Z3960⟩,⟨(R Z617 u80 80),(R u34 Z1723 34),(R u63 Z3126 63),(R Z4085 u112 112)⟩,⟨Z922,(R (R (R (R Z2061 u72 72) u103 103) u112 112) u120 120),Z3586,Z922⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2325 u125 125),Z3837,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z310,Z1467,Z2757,Z4016⟩,⟨Z703,Z1770,(R (R Z3224 u125 125) u128 128),Z4116⟩,⟨(R u18 Z983 18),(R u34 Z2131 34),Z3665,(R u18 Z983 18)⟩,⟨Z1210,(R Z2376 u112 112),(R Z3895 u72 72),Z1210⟩⟩,⟨⟨(R u65 Z452 65),Z1509,(R Z2881 u55 55),(R Z4044 u115 115)⟩,⟨(R u16 (R u15 Z782 15) 16),Z1868,Z3319,(R Z4134 u112 112)⟩,⟨Z1051,(R Z2217 u123 123),Z3738,Z1051⟩,⟨Z1282,(R u16 Z2448 16),(R Z3915 u72 72),Z1282⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1381,(R (R Z2620 u55 55) u59 59),Z3946⟩,⟨Z548,Z1552,(R u124 Z3003 124),Z4069⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1982 u55 55),Z3538,(R Z4162 u120 120)⟩,⟨(R u82 Z1113 82),Z2297,Z3805,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z231 65),Z1432,Z2732,Z3986⟩,⟨Z628,(R u98 Z1737 98),(R u63 Z3136 63),Z4101⟩,⟨Z948,Z2080,Z3596,Z948⟩,⟨Z1162,Z2329,Z3866,Z1162⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),(R Z1473 u31 31),Z2787,Z4023⟩,⟨(R Z718 u80 80),(R u34 Z1802 34),(R u63 Z3232 63),(R Z4120 u120 120)⟩,⟨(R u82 Z1000 82),(R u98 Z2154 98),Z3684,(R u82 Z1000 82)⟩,⟨Z1235,Z2382,(R Z3901 u72 72),Z1235⟩⟩,⟨⟨(R Z509 u66 66),Z1528,(R Z2934 u59 59),Z4049⟩,⟨(R u16 (R u15 Z786 15) 16),Z1887,Z3325,(R Z4138 u112 112)⟩,⟨Z1059,(R Z2221 u123 123),Z3758,Z1059⟩,⟨(R u18 Z1290 18),Z2511,Z3923,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1393 u95 95) u123 123),(R Z2671 u60 60),Z3951⟩,⟨(R Z561 u79 79),(R (R (R Z1655 u80 80) u95 95) u128 128),(R u124 Z3112 124),(R Z4073 u115 115)⟩,⟨(R u82 Z902 82),Z2014,Z3543,(R u82 Z902 82)⟩,⟨(R u82 Z1121 82),Z2304,Z3810,(R u82 Z1121 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u124 Z1438 124),Z2745,(R Z3994 u103 103)⟩,⟨(R u15 Z633 15),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u63 Z3140 63),(R Z4107 u103 103)⟩,⟨(R Z966 u115 115),Z2102,Z3632,(R Z966 u115 115)⟩,⟨(R Z1180 u95 95),Z2343,Z3875,(R Z1180 u95 95)⟩⟩,⟨⟨(R u1 Z421 1),Z1490,(R Z2805 u120 120),Z4035⟩,⟨(R Z723 u80 80),(R u98 Z1829 98),(R u63 Z3266 63),Z4125⟩,⟨(R u82 Z1011 82),Z2170,Z3706,(R u82 Z1011 82)⟩,⟨Z1260,(R u63 (R u15 Z2392 15) 63),(R (R Z3906 u72 72) u103 103),Z1260⟩⟩,⟨⟨(R u15 Z519 15),Z1535,Z2948,Z4055⟩,⟨(R u16 Z792 16),(R (R Z1904 u97 97) u103 103),Z3337,Z4144⟩,⟨Z1070,Z2228,Z3765,Z1070⟩,⟨(R u82 Z1316 82),(R (R Z2538 u97 97) u115 115),Z3929,(R u82 Z1316 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1332 82),(R u98 (R u82 Z2577 82) 98),Z3935⟩,⟨Z528,Z1541,Z2965,Z4060⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1938 98),Z3467,(R Z4153 u115 115)⟩,⟨(R u18 Z1081 18),Z2258,Z3789,(R u18 Z1081 18)⟩⟩,⟨⟨(R (R Z190 u66 66) u72 72),(R u124 Z1424 124),Z2719,Z3956⟩,⟨(R Z613 u80 80),(R u34 (R u1 Z1668 1) 34),(R (R u124 (R Z3120 u123 123) 124) u128 128),(R Z4079 u103 103)⟩,⟨(R u82 Z914 82),Z2025,Z3578,(R u82 Z914 82)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2317,Z3831,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1455,(R Z2752 u125 125),Z4008⟩,⟨Z664,Z1765,Z3200,(R Z4113 u103 103)⟩,⟨(R u18 Z972 18),(R Z2115 u97 97),Z3644,(R u18 Z972 18)⟩,⟨Z1191,Z2365,Z3884,Z1191⟩⟩,⟨⟨(R u65 Z447 65),Z1500,Z2872,(R Z4041 u112 112)⟩,⟨(R u16 (R u15 Z779 15) 16),Z1852,(R u63 Z3274 63),Z4130⟩,⟨Z1037,Z2197,Z3724,Z1037⟩,⟨Z1274,(R u63 (R u15 Z2402 15) 63),(R (R Z3912 u72 72) u115 115),Z1274⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z1367 u31 31) u59 59),(R (R Z2615 u55 55) u59 59),Z3942⟩,⟨Z542,Z1547,(R u124 Z2994 124),Z4065⟩,⟨(R u82 (R u65 Z859 65) 82),Z1955,Z3524,(R Z4158 u120 120)⟩,⟨(R u82 Z1107 82),(R Z2271 u112 112),Z3799,(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z213 1),Z1428,Z2727,Z3982⟩,⟨Z618,(R u34 (R Z1729 u2 2) 34),(R u63 Z3127 63),(R Z4091 u115 115)⟩,⟨Z934,(R (R (R (R Z2062 u72 72) u103 103) u112 112) u120 120),Z3591,Z934⟩,⟨Z1156,(R Z2326 u125 125),Z3848,Z1156⟩⟩,⟨⟨(R u15 Z314 15),(R Z1469 u31 31),Z2767,Z4019⟩,⟨Z707,Z1781,(R (R Z3225 u125 125) u128 128),Z4117⟩,⟨(R u18 Z985 18),(R u98 Z2145 98),Z3670,(R u18 Z985 18)⟩,⟨Z1213,(R Z2377 u112 112),(R Z3896 u72 72),Z1213⟩⟩,⟨⟨Z486,Z1510,(R Z2883 u55 55),Z4045⟩,⟨(R u16 (R u15 Z783 15) 16),Z1874,Z3321,(R (R Z4135 u112 112) u115 115)⟩,⟨Z1052,Z2218,Z3739,Z1052⟩,⟨Z1283,Z2456,(R Z3917 u72 72),Z1283⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1389 u95 95) u123 123),Z2647,Z3947⟩,⟨Z554,Z1606,(R u124 Z3004 124),(R Z4070 u112 112)⟩,⟨(R u18 Z896 18),(R Z1983 u55 55),Z3539,(R Z4164 u120 120)⟩,⟨(R u82 Z1114 82),Z2299,Z3806,(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u124 Z1433 124),Z2733,Z3987⟩,⟨(R u15 Z630 15),(R u98 Z1739 98),(R u63 Z3137 63),(R Z4103 u103 103)⟩,⟨Z951,Z2088,Z3603,Z951⟩,⟨(R Z1176 u95 95),Z2332,Z3868,(R Z1176 u95 95)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z1478,Z2788,(R Z4025 u112 112)⟩,⟨(R Z719 u80 80),(R u34 Z1813 34),(R u63 (R (R (R Z3247 u31 31) u55 55) u59 59) 63),Z4121⟩,⟨(R u82 Z1007 82),(R u98 Z2157 98),Z3686,(R u82 Z1007 82)⟩,⟨Z1236,(R u63 Z2385 63),(R Z3902 u72 72),Z1236⟩⟩,⟨⟨Z512,Z1529,(R Z2938 u59 59),Z4050⟩,⟨(R u16 (R u15 Z787 15) 16),Z1898,Z3327,(R Z4140 u112 112)⟩,⟨Z1064,(R Z2222 u123 123),Z3762,Z1064⟩,⟨(R u18 Z1299 18),Z2512,Z3924,(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1394,(R Z2673 u60 60),(R Z3952 u112 112)⟩,⟨(R Z564 u79 79),(R (R (R Z1656 u80 80) u95 95) u128 128),(R u124 Z3113 124),Z4074⟩,⟨(R u82 Z906 82),Z2016,Z3559,(R u82 Z906 82)⟩,⟨Z1126,Z2307,Z3823,Z1126⟩⟩,⟨⟨(R u65 Z239 65),(R u124 Z1439 124),(R Z2747 u125 125),Z3995⟩,⟨(R u15 Z634 15),Z1746,Z3177,(R (R Z4108 u103 103) u115 115)⟩,⟨(R Z967 u115 115),Z2106,Z3635,(R Z967 u115 115)⟩,⟨(R Z1181 u95 95),Z2361,Z3880,(R Z1181 u95 95)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1495 u95 95) u125 125),(R u127 Z2847 127),Z4036⟩,⟨(R u16 (R u15 Z726 15) 16),(R u98 Z1839 98),(R u63 Z3267 63),Z4126⟩,⟨(R u82 Z1012 82),(R Z2191 u59 59),Z3716,(R u82 Z1012 82)⟩,⟨Z1262,(R u63 Z2396 63),(R Z3907 u72 72),Z1262⟩⟩,⟨⟨Z520,Z1536,(R (R Z2959 u123 123) u125 125),(R Z4056 u112 112)⟩,⟨(R u16 Z793 16),Z1905,Z3339,(R Z4146 u120 120)⟩,⟨Z1071,Z2230,Z3773,Z1071⟩,⟨(R u82 Z1319 82),(R u34 (R u18 Z2551 18) 34),Z3930,(R u82 Z1319 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
