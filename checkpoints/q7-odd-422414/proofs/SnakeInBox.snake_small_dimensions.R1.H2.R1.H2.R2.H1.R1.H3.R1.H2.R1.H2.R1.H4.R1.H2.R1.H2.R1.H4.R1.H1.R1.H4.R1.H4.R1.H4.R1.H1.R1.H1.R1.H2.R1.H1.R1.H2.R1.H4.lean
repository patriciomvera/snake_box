import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2576113 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 11677319203) (lf 90119) (lf 90119)) (lf 7046897705) (lf 129207314768011) (lf 66528306077785)) (node (node (lf 96217938927759) (lf 133053390143546) (lf 96217938927759) (lf 96217938927759)) (lf 96218677297294) (lf 8929206032956583854226) (lf 3440943)) (node (lf 14563877001) (lf 12416639155) (lf 53332555767837) (lf 3514795)) (node (lf 53328528793617) (lf 4094107681) (lf 62129454243913) (lf 117657408552976))) (node (node (node (lf 2617368583) (lf 1876131) (lf 2617368583) (lf 2617368583)) (lf 58827831894059) (lf 14832771277) (lf 134156258083004)) (node (node (lf 7674638256168252833928) (lf 16241279043) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1466419) (lf 16443449557) (lf 3522875)) (node (lf 87421711769739) (lf 8120639513) (lf 6376087639) (lf 3506539)) (node (lf 1335331) (lf 11953940565911115726914) (lf 1630361895557480490) (lf 102264782405656))) (node (node (node (lf 5033271307) (lf 119858445107246) (lf 5033271307) (lf 5033271307)) (lf 8633913990596238000266) (lf 6510223433) (lf 3522833)) (node (node (lf 10182981059645284720658) (lf 126458467762266) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 133603213631667) (lf 66526426882121) (lf 3211591)) (node (lf 8043492070650799079562) (lf 103916399583387) (lf 106993846205060452603936802) (lf 3539315)) (node (lf 1482925) (lf 6912794631) (lf 62129722695761) (lf 95667980976156))) (node (node (node (lf 86321394720907) (lf 15369420854) (lf 86321394720907) (lf 86321394720907)) (lf 1433647) (lf 63227623530515) (lf 3178785)) (node (node (lf 14429905043) (lf 917605) (lf 14429905043) (lf 14429905043)) (lf 7852171285) (lf 51133398212635) (lf 3473751)) (node (lf 1302559) (lf 103916399599773) (lf 1892455) (lf 3383707)) (node (lf 96218610196615) (lf 15638012103) (lf 1666395090623021106) (lf 10940039198)))) (node (node (node (node (lf 1204359) (lf 12482723875) (lf 1204359) (lf 1204359)) (lf 11342766217) (lf 5436448843) (lf 1693419988130267224)) (node (node (lf 783705509597364358) (lf 14630469699) (lf 783705509597364358) (lf 783705509597364358)) (lf 3288719401) (lf 7852433491) (lf 3162419)) (node (lf 32437673631771) (lf 1515577) (lf 14832853205) (lf 3309923)) (node (lf 2214830097) (lf 1441185969646010400) (lf 66528037642313) (lf 15369109520))) (node (node (node (lf 1171591) (lf 15704809578) (lf 1171591) (lf 1171591)) (lf 90068884478223274941366282) (lf 15906480269) (lf 3187075)) (node (node (lf 3422773267) (lf 119861129461846) (lf 3422773267) (lf 3422773267)) (lf 63225878454323) (lf 12617996333166656897094) (lf 3440961)) (node (lf 120407060603027) (lf 833265998702641304) (lf 6376054815) (lf 3309933)) (node (lf 811043) (lf 1679561) (lf 129758144512202) (lf 119856968712216))) (node (node (node (lf 2885902347) (lf 126455514972206) (lf 2885902347) (lf 2885902347)) (lf 4094042157) (lf 7583965201) (lf 3490073)) (node (node (lf 117108525703317) (lf 14630715482) (lf 117108525703317) (lf 117108525703317)) (lf 8929043885775664726162) (lf 66526963769417) (lf 3342667)) (node (lf 1286173) (lf 103366643826842) (lf 8634112179769926238370) (lf 3309941)) (node (lf 1368103) (lf 127007083520135) (lf 1657386792527921232) (lf 13087506460))) (node (node (node (lf 3154255887) (lf 133053121708086) (lf 3154255887) (lf 3154255887)) (lf 11142112670088899674150) (lf 63228026183699) (lf 3227941)) (node (node (lf 14429905031) (lf 983141) (lf 14429905031) (lf 14429905031)) (lf 16443154611) (lf 12765570287955624935450) (lf 3359067)) (node (lf 10551960982613777399822) (lf 12684992669) (lf 1612345848116297798) (lf 3506559)) (node (lf 100617059360903) (lf 15638143177) (lf 134156727894194) (lf 10603749406)))) (node (node (node (node (lf 1335435) (lf 14362001443) (lf 1335435) (lf 1335435)) (lf 12416524425) (lf 7315529805) (lf 2007277)) (node (node (lf 82209907429036952849072136) (lf 1876035) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 3288702993) (lf 5973385237) (lf 3408183)) (node (lf 50029859659795) (lf 3825655833) (lf 14832853149) (lf 3457383)) (node (lf 6509830169) (lf 581699) (lf 108807751488355205353373736) (lf 133050571571216))) (node (node (node (lf 1630343) (lf 16241680498) (lf 1630343) (lf 1630343)) (lf 129205167038635) (lf 5033746447) (lf 3326211)) (node (node (lf 14161191059) (lf 126458199326806) (lf 14161191059) (lf 14161191059)) (lf 63225610002451) (lf 14430134471) (lf 3547567)) (node (lf 102815008776339) (lf 33539064487963) (lf 53332555735073) (lf 3441009)) (node (lf 1859747) (lf 1876181) (lf 1941613) (lf 126454038577176))) (node (node (node (lf 13624254603) (lf 11677925422) (lf 13624254603) (lf 13624254603)) (lf 7315234829) (lf 62128917192721) (lf 3391773)) (node (node (lf 10671562887) (lf 15704342624) (lf 10671562887) (lf 10671562887)) (lf 3825639475) (lf 103972048106303450790821912) (lf 3490127)) (node (lf 121506840682651) (lf 4094124085) (lf 827491) (lf 3424633)) (node (lf 30239724199943) (lf 5973286983) (lf 1990771) (lf 10469810204))) (node (node (node (lf 25840603750407) (lf 117660227125306) (lf 25840603750407) (lf 25840603750407)) (lf 97318524510375) (lf 133605092925651) (lf 3162407)) (node (node (lf 963870386419810438) (lf 133056342933606) (lf 963870386419810438) (lf 963870386419810438)) (lf 9002857885867424759956) (lf 120960977617050) (lf 3244381)) (node (lf 87971601793166) (lf 516127) (lf 128108608643271) (lf 86871082516496)) (node (lf 6715398561535624495238) (lf 7181279307) (lf 66528306159701) (lf 10603986974)))) (node (node (node (node (lf 873787397950750854) (lf 786467) (lf 873787397950750854) (lf 873787397950750854)) (lf 32438747504683) (lf 14027432139) (lf 1941693)) (node (node (lf 7674566190327676371080) (lf 15436636262) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7583703057) (lf 14832804051) (lf 3522871)) (node (lf 50031738707987) (lf 3825639449) (lf 6510338139) (lf 3359083)) (node (lf 88521357631633) (lf 1630403) (lf 59930564976683) (lf 10200834072))) (node (node (node (lf 84122371432583) (lf 102266258800686) (lf 84122371432583) (lf 84122371432583)) (lf 129204361715851) (lf 1504253957554880526) (lf 3514795)) (node (node (lf 12013756563) (lf 14362280022) (lf 12013756563) (lf 12013756563)) (lf 102816485367955) (lf 66526426882133) (lf 3260741)) (node (lf 120409073901723) (lf 11584834534455804051482) (lf 12986944728738600452128) (lf 3539313)) (node (lf 1482915) (lf 6912811079) (lf 13429734148748914294828) (lf 10201530392))) (node (node (node (lf 11476885643) (lf 117659958689846) (lf 11476885643) (lf 11476885643)) (lf 15906218155) (lf 1728595) (lf 3440927)) (node (node (lf 14429659271) (lf 15435874405) (lf 14429659271) (lf 14429659271)) (lf 3825639445) (lf 119311240331416) (lf 3342675)) (node (lf 8117288054694580748428) (lf 4094009373) (lf 1876195) (lf 3187075)) (node (lf 88858040197222780681601030) (lf 7047159881) (lf 63228563054643) (lf 10469900316))) (node (node (node (lf 87420906365067) (lf 15369453626) (lf 87420906365067) (lf 87420906365067)) (lf 96768768688294) (lf 133605092909203) (lf 3195179)) (node (node (lf 10330573028833030774804) (lf 15704457322) (lf 10330573028833030774804) (lf 10330573028833030774804)) (lf 1396149973103861810) (lf 1810525) (lf 3375457)) (node (lf 53328528793629) (lf 4228309039) (lf 127558852591782) (lf 100065222246416)) (node (lf 3825541159) (lf 99740291233316286277107722) (lf 13724918087123332661300) (lf 128653464518686))))) (node (node (node (node (node (lf 155655) (lf 11678277678) (lf 155655) (lf 155655)) (lf 7046766601) (lf 981896882577490058) (lf 66528306077753)) (node (node (lf 96217938911371) (lf 12483231802) (lf 96217938911371) (lf 96217938911371)) (lf 1450033) (lf 8929206034056095482002) (lf 3457327)) (node (lf 119307280490633) (lf 12416639143) (lf 53332555702301) (lf 3539297)) (node (lf 6509830175) (lf 4094042145) (lf 62129454243881) (lf 119856431841296))) (node (node (node (lf 4764852231) (lf 15435874339) (lf 4764852231) (lf 4764852231)) (lf 58827026554891) (lf 15906513101) (lf 778303)) (node (node (lf 1204243) (lf 16241942642) (lf 1204243) (lf 1204243)) (lf 32439284441139) (lf 16443482325) (lf 3277117)) (node (lf 102815008792731) (lf 94300641405253634983526424) (lf 778331) (lf 3539307)) (node (lf 319523) (lf 1646787) (lf 130307900334283) (lf 10201096216))) (node (node (node (lf 1812062219) (lf 11677728814) (lf 1812062219) (lf 1812062219)) (lf 3288703019) (lf 7583965257) (lf 3178773)) (node (node (lf 10182981059645553156114) (lf 128657491050586) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 133602945163411) (lf 66526426882073) (lf 3293511)) (node (lf 8043618172539944263826) (lf 102816351084699) (lf 106994141352965631956762658) (lf 3178869)) (node (lf 1876141) (lf 56630687883271) (lf 62129722695729) (lf 100066027552796))) (node (node (node (lf 95118293082253) (lf 126456051843126) (lf 95118293082253) (lf 95118293082253)) (lf 26941189349391) (lf 63228026216531) (lf 3244321)) (node (node (lf 12282224775) (lf 1876080) (lf 12282224775) (lf 12282224775)) (lf 93091568025198314593337364) (lf 50033349713947) (lf 3490135)) (node (lf 10551960982613844549658) (lf 12685107373) (lf 57731273482311) (lf 3408255)) (node (lf 127005338443943) (lf 13490512009) (lf 134706483716275) (lf 95668115193886)))) (node (node (node (node (lf 1335431) (lf 12483584058) (lf 1335431) (lf 1335431)) (lf 15637749927) (lf 6241755211) (lf 1693419988130267192)) (node (node (lf 1187857) (lf 14631329882) (lf 1187857) (lf 1187857)) (lf 3288719377) (lf 5704933397) (lf 3309875)) (node (lf 50029859676187) (lf 3825655861) (lf 121510733455517) (lf 3342691)) (node (lf 6509830173) (lf 1441185969645944864) (lf 66528037642281) (lf 126453501706256))) (node (node (node (lf 11208351879) (lf 917539) (lf 11208351879) (lf 11208351879)) (lf 102816082665643) (lf 8707854109071898132620) (lf 3195139)) (node (node (lf 5570256915) (lf 14362083414) (lf 5570256915) (lf 5570256915)) (lf 63225475784723) (lf 1540282755513507922) (lf 3473729)) (node (lf 102814874558603) (lf 101716906541208) (lf 778271) (lf 3342701)) (node (lf 1368227) (lf 1745097) (lf 129758144512170) (lf 10201333784))) (node (node (node (lf 5033385995) (lf 128654538260526) (lf 5033385995) (lf 5033385995)) (lf 3288702989) (lf 62128917192781) (lf 3522841)) (node (node (lf 10671562899) (lf 827488) (lf 10671562899) (lf 10671562899)) (lf 8929061900174174208146) (lf 53332287234073) (lf 3359055)) (node (lf 51131384569877) (lf 103366643761306) (lf 8929260084949279064226) (lf 3342709)) (node (lf 30239724216359) (lf 127008023044231) (lf 1657386792527921200) (lf 117658213859356))) (node (node (node (lf 25840603750411) (lf 12214796342) (lf 25840603750411) (lf 25840603750411)) (lf 11142112670088899674126) (lf 102157552558725185994768402) (lf 3260709)) (node (node (lf 819742003801768070) (lf 1876088) (lf 819742003801768070) (lf 819742003801768070)) (lf 12685090997) (lf 12765570287405265141786) (lf 3391835)) (node (lf 10805829787) (lf 516155) (lf 1612345848116297766) (lf 3539327)) (node (lf 127005875364007) (lf 15638012041) (lf 134156727763122) (lf 13087522846)))) (node (node (node (node (lf 1597579) (lf 14362632278) (lf 1597579) (lf 1597579)) (lf 15637881001) (lf 5436448781) (lf 2007261)) (node (node (lf 82209907429036952849055752) (lf 1597541) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 7583703085) (lf 7852499029) (lf 3424567)) (node (lf 32437673615371) (lf 8120639543) (lf 14832803997) (lf 3211625)) (node (lf 6509830161) (lf 614467) (lf 128108608430249) (lf 9664659472))) (node (node (node (lf 13356032135) (lf 983075) (lf 13356032135) (lf 13356032135)) (lf 129204227498123) (lf 1504253957957566534) (lf 3350935)) (node (node (lf 1269907) (lf 128657222615126) (lf 1269907) (lf 1269907)) (lf 92487031319405306755432466) (lf 118761685926086) (lf 3178821)) (node (lf 120407194820755) (lf 33539064422427) (lf 53332287299617) (lf 3457393)) (node (lf 10773348927599370633250) (lf 1026937276964864194) (lf 62129722712141) (lf 128653061865496))) (node (node (node (lf 10403045515) (lf 102266795671606) (lf 10403045515) (lf 10403045515)) (lf 11879686315) (lf 14027423944) (lf 3522845)) (node (node (lf 12282224793) (lf 917600) (lf 12282224793) (lf 12282224793)) (lf 4094074931) (lf 119311441764505) (lf 3539279)) (node (lf 121506572230797) (lf 4094124077) (lf 860261) (lf 3449251)) (node (lf 56628540203047) (lf 7047028807) (lf 64329148555347) (lf 15369207836))) (node (node (node (lf 2080497671) (lf 119859250413626) (lf 2080497671) (lf 2080497671)) (lf 97318524477583) (lf 133605361361107) (lf 3211559)) (node (node (lf 1253401) (lf 15436021862) (lf 1253401) (lf 1253401)) (lf 1499191) (lf 120960977551514) (lf 3277149)) (node (lf 1318945) (lf 4228341815) (lf 127558852821190) (lf 9663963152)) (node (lf 8486322021408760414342) (lf 7181393995) (lf 66528306159669) (lf 10604027934)))) (node (node (node (node (lf 1105927) (lf 1335392) (lf 1105927) (lf 1105927)) (lf 58827026571307) (lf 14832738507) (lf 1810621)) (node (node (lf 7674638247921714299016) (lf 15705071722) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318524526737) (lf 16443416787) (lf 3211577)) (node (lf 50031738707979) (lf 8120639541) (lf 6510338135) (lf 3391851)) (node (lf 88521357598865) (lf 1663171) (lf 1630362445917470794) (lf 10939990040))) (node (node (node (lf 92919001391241) (lf 11677491246) (lf 92919001391241) (lf 92919001391241)) (lf 129205167022219) (lf 1712209) (lf 3547567)) (node (node (lf 14161240211) (lf 14630518874) (lf 14161240211) (lf 14161240211)) (lf 133603213615283) (lf 53332287348809) (lf 3293509)) (node (lf 120409073868947) (lf 11584834534455803985946) (lf 12986944728738332016672) (lf 3391859)) (node (lf 1417385) (lf 56630687899719) (lf 15906726093) (lf 86871887822876))) (node (node (node (lf 13624369291) (lf 119858981978166) (lf 13624369291) (lf 13624369291)) (lf 12685025453) (lf 50033618231379) (lf 3473695)) (node (node (lf 14429905049) (lf 15436914790) (lf 14429905049) (lf 14429905049)) (lf 7852204085) (lf 1794139) (lf 3359063)) (node (lf 8117414157133615939732) (lf 11658617006051033448476) (lf 1908965) (lf 3219847)) (node (lf 88859811084653856798556166) (lf 7047028745) (lf 1666395641519816786) (lf 133051376877596))) (node (node (node (lf 96216999387275) (lf 126456320278586) (lf 96216999387275) (lf 96216999387275)) (lf 792729753094504590) (lf 133605361344659) (lf 3244331)) (node (node (lf 10330573028833030774792) (lf 16241279088) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 1396149973103861798) (lf 53332555817045) (lf 3440993)) (node (lf 2214846489) (lf 4228309023) (lf 127008761233574) (lf 102264245534736)) (node (lf 3825606697) (lf 129207314784459) (lf 16443662549) (lf 10604118046))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 12214255651) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11879653543) (lf 1053954476615417994) (lf 66528305946681)) (node (node (lf 96217938911367) (lf 14362001475) (lf 96217938911367) (lf 96217938911367)) (lf 3288719405) (lf 5973385299) (lf 3506479)) (node (lf 7969822190145161560200) (lf 12282388647) (lf 12839352759550854397980) (lf 3162467)) (node (lf 2214830105) (lf 3825606689) (lf 66527500755017) (lf 9664462864))) (node (node (node (lf 4765048839) (lf 15436374118) (lf 4765048839) (lf 4765048839)) (lf 58827831861259) (lf 14027432077) (lf 25636356158)) (node (node (lf 1812111379) (lf 983107) (lf 1812111379) (lf 1812111379)) (lf 63225610018867) (lf 1761367) (lf 3350935)) (node (lf 120407194837147) (lf 101717107974297) (lf 6376087583) (lf 3178861)) (node (lf 352291) (lf 1679555) (lf 130307900137643) (lf 13087473688))) (node (node (node (lf 2885804043) (lf 11677769774) (lf 2885804043) (lf 2885804043)) (lf 4094009387) (lf 7584096337) (lf 3277077)) (node (node (lf 86321931657363) (lf 14630649946) (lf 86321931657363) (lf 86321931657363)) (lf 133603213598867) (lf 66526963769429) (lf 3162443)) (node (lf 8043618172539944263818) (lf 846779546229620890) (lf 106994141370980030466244642) (lf 3228021)) (node (lf 1876149) (lf 98531217821732469624815622) (lf 62129722499121) (lf 102265050841116))) (node (node (node (lf 1171471) (lf 128655075131446) (lf 1171471) (lf 1171471)) (lf 26941189316623) (lf 50033618214931) (lf 3178789)) (node (node (lf 14429708423) (lf 16241279077) (lf 14429708423) (lf 14429708423)) (lf 12416622771) (lf 12765570287955625001034) (lf 3539287)) (node (lf 86441664369572614550798350) (lf 12685107357) (lf 57731273482279) (lf 3441023)) (node (lf 127005875314855) (lf 14564335817) (lf 134706483585203) (lf 100066161770526)))) (node (node (node (node (lf 1597575) (lf 1597475) (lf 1597575) (lf 1597575)) (lf 12416589993) (lf 7315497035) (lf 1693419988130136120)) (node (node (lf 26940249612303) (lf 786499) (lf 26940249612303) (lf 26940249612303)) (lf 7583703087) (lf 6241853525) (lf 3391797)) (node (lf 50031738724379) (lf 66524279136309) (lf 14832853197) (lf 3359079)) (node (lf 2214797329) (lf 1441185969377509408) (lf 108807456308923179341512744) (lf 128652524994576))) (node (node (node (lf 13355835527) (lf 1335408) (lf 13355835527) (lf 13355835527)) (lf 129204361732267) (lf 5436432399) (lf 3227907)) (node (node (lf 5570453523) (lf 14362124374) (lf 5570453523) (lf 5570453523)) (lf 32439284424723) (lf 1540282755513507910) (lf 3506497)) (node (lf 120407060603019) (lf 1531963) (lf 53332555800657) (lf 3285391)) (node (lf 1400995) (lf 1745101) (lf 129758144315562) (lf 10201374744))) (node (node (node (lf 10403029131) (lf 11677859886) (lf 10403029131) (lf 10403029131)) (lf 7315267629) (lf 62128917192777) (lf 3244315)) (node (node (lf 12282175635) (lf 1876064) (lf 12282175635) (lf 12282175635)) (lf 8929061901273685835922) (lf 66526963769369) (lf 3440975)) (node (lf 85837127663781805736280084) (lf 102816283967642) (lf 8929278099347788546210) (lf 3252619)) (node (lf 56628003282983) (lf 963880284776317062) (lf 1657386792527724592) (lf 119857237147676))) (node (node (node (lf 2080497675) (lf 12482797626) (lf 2080497675) (lf 2080497675)) (lf 11142112670088899641358) (lf 102158438002440724053245970) (lf 3309861)) (node (node (lf 963857191877623942) (lf 128658296356966) (lf 963857191877623942) (lf 963857191877623942)) (lf 16443187381) (lf 121510733439179) (lf 3473755)) (node (lf 10805829775) (lf 516151) (lf 1612345848116068390) (lf 83572547584016)) (node (lf 127005338427527) (lf 1663051) (lf 133605831098546) (lf 117658348077086)))) (node (node (node (node (lf 1335443) (lf 14630469667) (lf 1335443) (lf 1335443)) (lf 15637749897) (lf 7315628109) (lf 2007229)) (node (node (lf 97316510998665) (lf 1876163) (lf 97316510998665) (lf 97316510998665)) (lf 3288670225) (lf 7852433429) (lf 3473719)) (node (lf 50029859659787) (lf 66524279136297) (lf 14832738461) (lf 3309929)) (node (lf 87046200935750735069642768) (lf 680003) (lf 128108407095464) (lf 85772107743256))) (node (node (node (lf 40133852274697) (lf 1335416) (lf 40133852274697) (lf 40133852274697)) (lf 102816082649227) (lf 1504253957957566478) (lf 3449251)) (node (node (lf 1466515) (lf 14362214486) (lf 1466515) (lf 1466515)) (lf 102816619602099) (lf 1777753) (lf 3195205)) (node (lf 102815008776331) (lf 32439015923739) (lf 12986944728738600517712) (lf 3482023)) (node (lf 1384611) (lf 1630279) (lf 62129722712109) (lf 10201464856))) (node (node (node (lf 11476787339) (lf 12214362166) (lf 11476787339) (lf 11476787339)) (lf 12684992683) (lf 14027423888) (lf 3359007)) (node (node (lf 14429708441) (lf 16241279072) (lf 14429708441) (lf 14429708441)) (lf 7852171315) (lf 119311441666201) (lf 3162451)) (node (lf 121508719763613) (lf 4094124061) (lf 893029) (lf 3506553)) (node (lf 56628003266567) (lf 5973352521) (lf 64329148555315) (lf 126454307012636))) (node (node (node (lf 3154239495) (lf 12483035194) (lf 3154239495) (lf 3154239495)) (lf 96218744414351) (lf 133605361377491) (lf 3309863)) (node (node (lf 48932092846101) (lf 15704391786) (lf 48932092846101) (lf 48932092846101)) (lf 31339772796967) (lf 990912328639266970) (lf 3342685)) (node (lf 18144022470681) (lf 4228341807) (lf 127558852821158) (lf 10939924496)) (node (lf 1384489) (lf 6107521035) (lf 66528305913909) (lf 15369224222)))) (node (node (node (node (lf 1006706695) (lf 1876003) (lf 1006706695) (lf 1006706695)) (lf 58827831877675) (lf 15906480331) (lf 16443613405)) (node (node (lf 7674638256168252850316) (lf 917571) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 97318524493969) (lf 14295916693) (lf 3359035)) (node (lf 85232590957988797898440714) (lf 3825541145) (lf 794719) (lf 3441003)) (node (lf 88521223381137) (lf 1728707) (lf 1630362445917470762) (lf 95667712540696))) (node (node (node (lf 110511187435657) (lf 13087653934) (lf 110511187435657) (lf 110511187435657)) (lf 6862972516324592599178) (lf 6510223437) (lf 3383707)) (node (node (lf 14161436819) (lf 14630559834) (lf 14161436819) (lf 14161436819)) (lf 133602810945683) (lf 66526963769431) (lf 3342661)) (node (lf 120409073868939) (lf 11584834533905444192282) (lf 1859683) (lf 3424627)) (node (lf 1482921) (lf 6912925767) (lf 15906726061) (lf 10469269532))) (node (node (node (lf 13624500363) (lf 12214599734) (lf 13624500363) (lf 13624500363)) (lf 11879686285) (lf 63227757764691) (lf 3490079)) (node (node (lf 12282224787) (lf 15704342629) (lf 12282224787) (lf 12282224787)) (lf 4094074901) (lf 51133398278219) (lf 3408215)) (node (lf 8117414157133615939724) (lf 103916399665309) (lf 1941733) (lf 3416479)) (node (lf 88859811120682653817520134) (lf 14027399367) (lf 1666395641519816754) (lf 10469965852))) (node (node (node (lf 87420906365063) (lf 128655343566906) (lf 87420906365063) (lf 87420906365063)) (lf 96768768688270) (lf 8043744303020015894674) (lf 3309867)) (node (node (lf 10268876937) (lf 983152) (lf 10268876937) (lf 10268876937)) (lf 1396149973036711974) (lf 53332555817037) (lf 3473761)) (node (lf 53328528793625) (lf 4228243487) (lf 1908841) (lf 9664225296)) (node (lf 3288670217) (lf 120410282221707) (lf 16443662517) (lf 133051511095326))))) (node (node (node (node (node (lf 1138823) (lf 12215148598) (lf 1138823) (lf 1138823)) (lf 12416524455) (lf 1679437) (lf 66527500640313)) (node (node (lf 711647915559436422) (lf 14362894422) (lf 711647915559436422) (lf 711647915559436422)) (lf 62125695688749) (lf 6241820755) (lf 3522863)) (node (lf 1269787) (lf 101167352135846) (lf 12839366271999003951132) (lf 3260771)) (node (lf 53328528777241) (lf 1441185969646010416) (lf 66527500754985) (lf 9664503824))) (node (node (node (lf 1122439) (lf 15704342563) (lf 1122439) (lf 1122439)) (lf 90067113590792198824411146) (lf 15906611405) (lf 3162371)) (node (node (lf 5570207763) (lf 1597560) (lf 5570207763) (lf 5570207763)) (lf 32439150206995) (lf 48934106587207) (lf 3375425)) (node (lf 102814874558611) (lf 101717107875993) (lf 778327) (lf 3244397)) (node (lf 417827) (lf 1745091) (lf 129207851638955) (lf 117657945423896))) (node (node (node (lf 5033287691) (lf 15369355310) (lf 5033287691) (lf 5033287691)) (lf 7315234859) (lf 6510223377) (lf 3424537)) (node (node (lf 99516339658901) (lf 133055537627226) (lf 99516339658901) (lf 99516339658901)) (lf 6863008549520194945170) (lf 53332287332377) (lf 3244363)) (node (lf 8043618172539877081226) (lf 103366643826858) (lf 133606435250403) (lf 3277173)) (node (lf 1026919682631073954) (lf 127008023060679) (lf 62129454063665) (lf 10469531676))) (node (node (node (lf 2080514063) (lf 12214730806) (lf 2080514063) (lf 2080514063)) (lf 34637770711055) (lf 63227757748243) (lf 3195173)) (node (node (lf 14429905055) (lf 16242221170) (lf 14429905055) (lf 14429905055)) (lf 12685058227) (lf 12765570287955625000986) (lf 3211609)) (node (lf 10551960982613844549646) (lf 12685058205) (lf 56631493189671) (lf 3473791)) (node (lf 127004935774343) (lf 15638077641) (lf 134156727894226) (lf 102265185058846)))) (node (node (node (node (lf 1204363) (lf 1597603) (lf 1204363) (lf 1204363)) (lf 15637815465) (lf 6241787981) (lf 1693419987324829752)) (node (node (lf 82209907429036952849072140) (lf 1597536) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 62125695688721) (lf 7852466261) (lf 3359031)) (node (lf 32437673615379) (lf 3825655849) (lf 121510733389981) (lf 3424615)) (node (lf 53328528744465) (lf 1441184869865881632) (lf 108807751456828358694338600) (lf 9664593936))) (node (node (node (lf 1368199) (lf 16241279011) (lf 1368199) (lf 1368199)) (lf 102815948431499) (lf 5436399631) (lf 3293443)) (node (node (lf 1220755) (lf 15369683030) (lf 1220755) (lf 1220755)) (lf 63225878470707) (lf 1540282755446358086) (lf 3522881)) (node (lf 120409073885339) (lf 33539064487979) (lf 53332555800609) (lf 3375473)) (node (lf 1466531) (lf 1876173) (lf 129207784521898) (lf 15369175064))) (node (node (node (lf 11476770955) (lf 133052584837166) (lf 11476770955) (lf 11476770955)) (lf 7315365933) (lf 53331750363153) (lf 3375389)) (node (node (lf 14429659283) (lf 15435874400) (lf 14429659283) (lf 14429659283)) (lf 1482805) (lf 103971162662587912732344344) (lf 3457359)) (node (lf 85837127663781805736280076) (lf 1548349) (lf 1876069) (lf 3375481)) (node (lf 56628540153895) (lf 1035937878814244998) (lf 1657386792259289136) (lf 10469769244))) (node (node (node (lf 3154239499) (lf 13087752250) (lf 3154239499) (lf 3154239499)) (lf 11142112669538808283150) (lf 102158438020455122562727954) (lf 3326245)) (node (node (lf 963870386017157254) (lf 15435956326) (lf 963870386017157254) (lf 963870386017157254)) (lf 16443220149) (lf 120960977617098) (lf 3490139)) (node (lf 10671579279) (lf 516143) (lf 1612345298024710182) (lf 85771570872336)) (node (lf 127005875298439) (lf 6107537483) (lf 2007157) (lf 119857371365406)))) (node (node (node (node (lf 1597587) (lf 14631067738) (lf 1597587) (lf 1597587)) (lf 1400875) (lf 7315496973) (lf 1941725)) (node (node (lf 6493974569610265067656) (lf 15435874371) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 7583703081) (lf 14564368595) (lf 3506487)) (node (lf 50031738740763) (lf 66524279136281) (lf 995415378645057692) (lf 3342697)) (node (lf 88521357631641) (lf 811075) (lf 1925227) (lf 86871619387416))) (node (node (node (lf 9740205152083120300038) (lf 100067235512366) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 129205167055019) (lf 1504253957957533710) (lf 3482023)) (node (node (lf 1728659) (lf 133055269191766) (lf 1728659) (lf 1728659)) (lf 133602945179827) (lf 53332287348821) (lf 3227973)) (node (lf 120407194820747) (lf 11584834534455804051498) (lf 12986944728738600517664) (lf 3506545)) (node (lf 1417379) (lf 5839069255) (lf 13429720636300764741676) (lf 133051108442136))) (node (node (node (lf 13624270987) (lf 13087719478) (lf 13624270987) (lf 13624270987)) (lf 11611234445) (lf 14027391120) (lf 3408159)) (node (node (lf 12282175623) (lf 983136) (lf 12282175623) (lf 12282175623)) (lf 4094107701) (lf 119311374647496) (lf 3293523)) (node (lf 6936696433977169445004) (lf 4094074909) (lf 958565) (lf 3539321)) (node (lf 56628540137479) (lf 7047094345) (lf 64329148424243) (lf 128653330300956))) (node (node (node (lf 3154370575) (lf 12483076154) (lf 3154370575) (lf 3154370575)) (lf 792729753094504590) (lf 120410953375891) (lf 3162411)) (node (node (lf 10330573015638421438472) (lf 133056611369066) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 11437260579666835947558) (lf 120410617757850) (lf 3318163)) (node (lf 2214846493) (lf 4228341791) (lf 1044962122311188646) (lf 95667175669776)) (node (lf 3288670247) (lf 7181262859) (lf 13724904574675183108148) (lf 126454441230366)))) (node (node (node (node (lf 4764803079) (lf 1335397) (lf 4764803079) (lf 4764803079)) (lf 32438747488267) (lf 13758980237) (lf 16443482301)) (node (node (lf 7674638256168252850312) (lf 1597552) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 97318323159184) (lf 14832836821) (lf 3391803)) (node (lf 87421711769747) (lf 8120639529) (lf 6510338079) (lf 3457387)) (node (lf 88521156264080) (lf 1859779) (lf 1630362445917274154) (lf 100065759117336))) (node (node (node (lf 1138699) (lf 117659421818926) (lf 1138699) (lf 1138699)) (lf 8633859947400709554314) (lf 7583965261) (lf 3211529)) (node (node (lf 46732801122323) (lf 15369715802) (lf 46732801122323) (lf 46732801122323)) (lf 102816619585683) (lf 53332287348761) (lf 3162439)) (node (lf 6862900449933387776138) (lf 103916399648939) (lf 63229100089443) (lf 3506547)) (node (lf 1876137) (lf 5839052807) (lf 1067481769849749676) (lf 10940022812))) (node (node (node (lf 24740957921293) (lf 12214640694) (lf 24740957921293) (lf 24740957921293)) (lf 15906250925) (lf 63228026200147) (lf 3522847)) (node (node (lf 14429708435) (lf 15705350250) (lf 14429708435) (lf 14429708435)) (lf 7852236853) (lf 51133398278171) (lf 3424599)) (node (lf 8117414157133615890572) (lf 12685107381) (lf 2007269) (lf 3359103)) (node (lf 100617059377319) (lf 14564270279) (lf 1666395641519685682) (lf 10603487262))) (node (node (node (lf 96216999387271) (lf 12483166266) (lf 96216999387271) (lf 96216999387271)) (lf 96768768655502) (lf 8929188018558074372242) (lf 3359023)) (node (node (lf 14563877013) (lf 16241328242) (lf 14563877013) (lf 14563877013)) (lf 101717107957927) (lf 53332555816989) (lf 3490145)) (node (lf 2214846481) (lf 4094107697) (lf 66528037642343) (lf 13087408144)) (node (lf 7046832169) (lf 129206375243915) (lf 1103514964915290292) (lf 10604183582))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16da480c4750965 0xa343bb49038aaa 0x147421949058532 0xe5c2b44907888a) (w 0x6a42b549098722 0xf941d9490b8346 0x243e14c8792921b 0x1952488c7610e19)) (q (w 0x244e35386558ec2 0x15fc46b491582c6 0x13343d84917919e 0x1a9a48dc57f1233) (w 0x244c1c5491d8ec2 0x234c26687b4923f 0x45c0b1492191fa 0x14640c1892386e2))) (q (q (w 0x249646487ff1106 0xe34357c63b0d5d 0x23cc48c88ce924f 0xe3431c86ac9233) (w 0x1d4c3a849298cba 0x1cc2496c6a91257 0xe32398c7510ea6 0x45c43a492f8532)) (q (w 0x24ce2a385729263 0x19fa49ac4d50765 0xdb441b467f8ec2 0x1d4c37d493786de) (w 0x24e629d87518ea2 0x1be249dc57f0c11 0x1d7c312493d8caa 0x1d843a7463d8c7a)))) (q (q (q (w 0x25063b086f8927f 0x1be44a1c7610ebd 0x251e29d89458c4a 0x1a724a4c9110e9d) (w 0x11443c5469d8ec2 0x18dc388494b91de 0x1d3a4a7c56f129b 0x254631289439286)) (q (w 0x165249fc93f0d1d 0x1d8439749538416 0x197a4abc75f12ab 0x1d3439349598c76) (w 0x25762db866912b7 0xe842db895b0d6d 0x256e11b82808b6f 0x1cba4afc1d304d1))) (q (q (w 0xb041a349618cfe 0x2596146838c92c7 0x259e46284ff0fb1 0x1daa4b4c7690c49) (w 0x197e32f86250c76 0x5c24b5c3550fb1 0x4c41a4496d8166 0x8dc3f3496f858a)) (q (w 0xe7c2d449718fc6 0xdb442949738736 0x45c0b2497586d6 0x25e6110826a92ef) (w 0x25ee0c1817f0f09 0x25f61b7836b1071 0x21d444184bd128d 0x181c2e7497f90e2))))) (q (q (q (q (w 0x1cbc1c6853b1303 0x15e24c1c6a70df2 0xb1400c498583da 0x1d643444987835e) (w 0x262618982f68d13 0x59a386c9550e19 0x15d24c5c37b02fa 0x244c0b3498d83d6)) (q (w 0xd224c7c3710716 0x35441f499186ca 0x35442c49938fc6 0x204c00c499581a6) (w 0x20c00c4997910e 0x266641b8857100e 0x1bfa4cdc36b0715 0x267e356899d8e02))) (q (q (w 0x1b42367c7350d9d 0x1a1634286d18e02 0x14e231ac6350d25 0xdcc3f34693927a) (w 0x4a4096801886e7 0x1ba63b086e89343 0x1d7434f49a38df2 0x269e1b28874934b)) (q (w 0x21bc40589a110e5 0x222c40b80189343 0x4bc093812b102f 0x223c00c49a19342) (w 0x202c00c481b9036 0x47c090880b90de 0x1914396866a9353 0x1af2060c0c10366)))) (q (q (q (w 0x191633783a10c66 0x24d23b2c7650c49 0x18dc341493589a6 0x147429388aa9357) (w 0x5140078142935b 0x4c00b813e8287 0x14ac29387ec828b 0x20864108018935f)) (q (w 0x26c61cd839d09dd 0x265a347c7610d1d 0x1a3c35349b381aa 0x26de31c8696936b) (w 0x1b7a4dcc65d05f6 0x1d8436d49bb8ea6 0x1834256874f137b 0x270631a8658937f))) (q (q (w 0x26de32e89b705f9 0x62340c68104d9 0x1d9a4e1c857100e 0x1a0e31286830e6a) (w 0x18ec34349c584da 0x271e4dd86cc8d0f 0x272642c83131171 0x21aa4e5c50d0765)) (q (w 0x273642e8859097a 0x19724e7c9bd0df1 0xc4c46b46398c72 0x199a4e8c85d0cbb) (w 0x1a6e0d9869b0eb6 0x204e4578813038d 0x19ba4e9c6b30741 0x1af4319c1b30c66)))))) (q (q (q (q (q (w 0xa02337c3a105b2 0x2e417f801900a6 0xbfe115834b068e 0x5c24eac36d0fc9) (w 0x157c2f449d78106 0x1641a349d98ab2 0x19fc37c49db8692 0x32c00c49dd84da)) (q (w 0xe2a403c857100e 0x146c43849df933e 0x8d440d49e190ea 0x4c440b49e39086) (w 0x9e24f2c139026a 0xdb44e149e7846e 0x27ae11b85ac93d3 0x6ca4f6c36d10b9))) (q (q (w 0x151c2d5495d92ba 0x27c63b086ca93df 0x1d7437549f38df2 0x17b236ec6dd0dd7) (w 0x1b3c32d49f58a8e 0x27e64a686e093ef 0x27ee3f183771071 0x27ec1be83750fcd)) (q (w 0x27ee29587e286eb 0xa024fec1eb0af1 0x24743af49ff83d6 0x1f5248ec6250716) (w 0x2202500c87b06aa 0x1f8a501c7db06aa 0x15ea502c37106de 0x15b2503c399073e)))) (q (q (q (w 0x24a40b34a098afe 0x1a6c191492986e2 0x20f400c432391d2 0x14fc3fc469b9006) (w 0x14fc46848038ffa 0x15642af85e69417 0x283e11a827c941b 0x59a3b4c7010ed1)) (q (w 0x18dc3994a118cbe 0x20fc25e88509427 0x1c663b08718942b 0x1cc62e487310c1d) (w 0x1fc250bc28b0719 0x1d4c39e4a198a56 0x286e29188ba8e7b 0x28760278055012d))) (q (q (w 0x183a3a0c63b0e81 0xbac1a44a1f8e9e 0x8344094a2185ca 0x28963ac86269447) (w 0x289e0d980050cca 0x2342111c21b0446 0x1d7439d4a298a3a 0x286628e8a188e77)) (q (w 0x189e31486270009 0x18a617d893f0c1d 0x1ee249fc2530481 0x2142515c3110626) (w 0x2352516c8830442 0x147442e4a2f8a3a 0x28ce28e88d69463 0x286a51ac13909e1))))) (q (q (q (q (w 0x18ec3504a1b8a3a 0x1a860e9856e8c77 0x152e0d885590a95 0x21d251bc6370d29) (w 0x28e615082af069a 0x28ee02c805b0b5d 0x28f602a80570b5d 0x183a51fc3130719)) (q (w 0x25543654a418afe 0x1ccc31b86aa8d97 0x197628e865c8c6f 0x223a4aac5091395) (w 0x26d417c49cb8a3a 0x4ec2784a438712 0x1c7e39a871e948b 0x291e12a825b04f9))) (q (q (w 0x1c42524c20504f9 0xabc19c4711946e 0x292e110859e946f 0x206a38dc75d0e35) (w 0x18ec19b4a4d8a3a 0x25864b0826a949f 0x21d2528c51d119d 0xe7427b4a538a3a)) (q (w 0x1d6436a4a558736 0x1b1252bc6b30dab 0x15f430746c58eb2 0x24be311892e94b3) (w 0x296e426828b0f1d 0x296a52ec261051a 0x72417d4905920a 0x297e4de872e94b7)))) (q (q (q (w 0x1c3a530c47509ed 0x127c1d9470f8ea6 0x1a643a085e094c7 0x13c23a0c2fd0a7e) (w 0x70414f4a658836 0x29a60dd832a94cf 0xbea535c68f0e5d 0xa02388c56d0e22)) (q (w 0x1c7c2cf4a6d8472 0x25864b085cc94df 0x1e6e3d2879b0031 0xe840028a250d65) (w 0xa8c1568a268d67 0x6d60da8018944b 0x17a2538c07902e1 0xb041a64a738a7a))) (q (q (w 0x191632281b294eb 0x210a2a4c5590a91 0x277c29b4a778a3a 0x29e6228853a93bf) (w 0x179a39bc7010e6d 0x26d41c64a7b8946 0x24f429b49b585f2 0x299427b4a7d82c6)) (q (w 0x29fe294816294cb 0x1832540c2c10bd9 0x14da4a1c6251286 0x1bac3b14a83928a) (w 0x2a1e31284e5150b 0x2a261f783f50d65 0x2a2e1f383dd0af1 0x13c4277805b0809))))))) (q (q (q (q (q (q (w 0xba42f285fe951b 0x17fe09c83488bcb 0x2a3e2d083350bc1 0x179c2be85ef0c11) (w 0x169c1a64a918ae6 0x14ea549c13909ee 0x1aca4e7c4ad139e 0x13a254ac46508b6)) (q (w 0x14ea54bc3f30216 0x4240b1493d927a 0x24e43074a9986ee 0x25b249cc57f099a) (w 0x29241404a9b8332 0x139c4d185369493 0x2a76190860e9347 0x1bfa54fc5bb0b51))) (q (q (w 0xb042f446ff8e6e 0x2a8622285cc8e6f 0x14e2551c12502e1 0xa842f54aa5888a) (w 0x14ec4f98432954f 0x2a9e2f78aa69553 0x172249ec93d02c5 0x13fc5414aab888a)) (q (w 0x2abe11d8a74955b 0x14da558c4410a75 0x11144264ab3899a 0x1d7c3b086f90a76) (w 0x1da43714ab58c4a 0x2ade25687698c4a 0x189255cc65f1245 0xdd455c47638ec6)))) (q (q (q (w 0xe8241cc7e31072 0x17ec2f346bd8d7a 0x20e255ec5471577 0x20e63f1852502fa) (w 0x15fc2b489490c1d 0x15fc22287309293 0x24dc0c88ab48e63 0x20e255ac79d0a46)) (q (w 0x1e7455a82c101ce 0x128426988430bd6 0x14d241cc4b3096a 0x15a23afc75f1282) (w 0x15fc22285c90e1a 0x1b8e38086e28e1b 0x21324a0c37b156d 0x17ec2f3853d0e1a))) (q (q (w 0x214441f85b1077a 0xf3c41c870d9086 0x20e64248841107a 0x189419e863b0ed5) (w 0x2ad61e784b2867b 0x20e641c850909dd 0x168e41c85a31575 0x1dac34cc6b10d31)) (q (w 0xc5c41cc62505f2 0x2afe01884b2956f 0x20da560c1911505 0x2144398831701d2) (w 0x12d426988430f3a 0x168c426870d157e 0xbf22d1c5b11092 0x2af42d1470d8d32))))) (q (q (q (q (w 0x1cc655f8ab48b47 0x2743bb4ab5896a 0x19404681730506 0x25464a8893a811b) (w 0x168c55ec5bb0765 0x12a22d1c83d108e 0x11141de85c914be 0x11c441f8a1514bf)) (q (w 0x21442bf85bb0766 0x16c441e8847109a 0x146442485a308b2 0x15fc52f4ac39086) (w 0x297e4268851142a 0x10da562c3bd0951 0x1b3429d85cd011a 0x1d843a986f90e5e))) (q (q (w 0x146c25486db0dbe 0x146c52f408d888a 0x2b0c4208475107e 0x168c22c85b11086) (w 0x255c31246cd9092 0x1b7e2bf85688db7 0xe823b0c1e50ae9 0x211c55e46b78d6e)) (q (w 0xcc1e64957907a 0x12a252fc5730aea 0x1ccc1da87350dc2 0x165410585c90af6) (w 0x28542228a5f0afa 0x211c4ab8471107e 0x168c22c85b1107a 0x146442686cd0a8e)))) (q (q (q (w 0x15cc4a9857a8e67 0x108c214808c8e6b 0x11cc41f8a150766 0x20f4399884108ea) (w 0x21342d184590b62 0x1b342a38735076a 0x1d743b1408d908e 0x168e19d84298d3e)) (q (w 0x15a2046c08d1085 0x45c274469f8a7a 0x12cc06d84d88d9b 0x1aee35d83a08e67) (w 0x18924a9c24d0b6d 0x60c4c9475f8ebe 0x27cc29c4957894a 0xe824c9c067086a))) (q (q (w 0x1c043774a5794ae 0x297e09e84f68ddf 0x100a3b3c7670c49 0x2b0e2d585a900ba) (w 0x139a214c4290671 0x434542c625150a 0x2b261de8432958f 0x592565c3bd120d)) (q (w 0xe7c2a54acd80ce 0x15260d885488a97 0x7c2165c1af0595 0xe7423e41f18356) (w 0x15360d8854c88fb 0xb221e6c3990799 0xe7424042c9835e 0x8f60d6823c8903)))))) (q (q (q (q (q (w 0x8fa120c1ad0481 0xe6c201423f835a 0x11fe1ce847e8807 0x7ca241c39d0905) (w 0x6bc16641f38356 0xf3e1cc83ce859b 0x16fa163c1af058d 0xe6c20245bf8aba)) (q (w 0x16562ad8594880b 0x179249fc1ad127d 0x69411445e58abe 0x16362a9858c8453) (w 0xf122fbc5570bed 0xe4c1fc43c58722 0x163e2a9858e87f3 0x17e22c8c5530b21))) (q (q (w 0x69c15945f98aae 0x7660d181d88567 0x11ba2dcc5550b71 0xe54235446f872a) (w 0x11b61ca846c88d7 0x772113c1a5044d 0x68c0ed41dd8346 0x150e0d4854283b7)) (q (w 0x15122a0c1a90a81 0x147c4c545458352 0x248e29289229317 0x2622536c08314d9) (w 0xdec0b1498986da 0xc8e4198322959f 0x273a111c1a50445 0xe4c54449cf8a36)))) (q (q (q (w 0x2aa628e8aa89513 0x24f254ac3951529 0x14644d1493d8a3e 0xbfe0db82fe9347) (w 0x12317c62f0009 0x18ac00246318c62 0x1631680048c57 0x6ca316c6650365)) (q (w 0x19a40d946658cce 0x19a633581b28ccf 0xb8a0d9c66d0365 0x1ad41d042e38d1a) (w 0xe8635c83a08cd7 0x1942312c76b0c49 0x1d7417146518eba 0x191e3a9864685c7))) (q (q (w 0x1902324c7010c91 0x1ac432546418d62 0x194e35886528c97 0x1afa336c7590e09) (w 0x1d64338468d8eb2 0x19de3ac86768ce3 0x18aa33cc75b0cf1 0x1d6c332462b8eb6)) (q (w 0x19ae3ad866a8ccb 0x12358c74d0e89 0x1d3433340058e9a 0x1ad63a686b68ccf) (w 0x19a235bc72d0e0d 0x1cb41d046698e5a 0x1ae637b86c28743 0x18ba35fc6f70dad))))) (q (q (q (q (w 0x1bdc35d462f8dee 0x18c635286308d77 0x620d5c1ab0031 0x6c400c41b98372) (w 0x6860d080188363 0x620d6c1ad0031 0x6dc00c41af835e 0x1a9640f8018836f)) (q (w 0x62361c7e10031 0x20c400c46d7904a 0x1c0641680188def 0x62382c7bf0031) (w 0x20a400c4707906a 0x663ba80188e5b 0x71a005c00b038d 0x540e340118022))) (q (q (w 0x71e40781c6802b 0x15022a1c3970a85 0xe5c2a24541872e 0x150e2a885428a8b) (w 0x15122a0c5510a81 0x225441045458aa2 0x1d361cf85488e8b 0x17922a6c5590a99)) (q (w 0xe7c0d845e58936 0x68640681a08363 0x71a352c8930d49 0x1fac36141c7912a) (w 0x1b5e44c86d68d87 0x1c0237bc8a30ded 0x1f243824701913e 0x1c1e45387068e0b)))) (q (q (q (w 0x62396c89b0e59 0x14a456740198efe 0x1d6629489408ea7 0x1aea3adc9e112fd) (w 0xb1a3aec4c10972 0xfcc564476b83de 0x4400581ae8eeb 0x1f261f984ea8f7f)) (q (w 0x1d8a3f0c3550711 0xfcc543480f8dd6 0x16142c38644903f 0x208601480ee8b0b) (w 0xd341a48255047d 0x95631e86a6847f 0x1a2a412c6370b99 0x126453d468b8c5e))) (q (q (w 0x17a424d85ec9053 0x189c08c82268937 0x105435d89d30cfa 0x1141df83b7048e) (w 0x166c2d084e509d6 0x1c7c37784350866 0x21143b389690d9e 0x20b61f988011076)) (q (w 0x1aca418c1230691 0x6c241ac3bf076e 0x2a5a4a0c0e301ba 0x2f423e497f901e) (w 0x2096412838a93c3 0x183a53dc2550719 0x1b62496c38d125a 0x2c34d4a878c62)))))))) (q (q (q (q (q (q (q (w 0x58a564c011002a 0x11242e64acf8cbe 0x29ce1508a7295a3 0x2b4e083845909e1) (w 0x11a45444ad58956 0x2b661da843295af 0xe2256dc6af0711 0x244c1c44add84aa)) (q (w 0x38c06e869a95bf 0x2b8e0b187e295c3 0x116426e8ad90965 0x2b9601581aa95b3) (w 0x1632573c6bb0e29 0x13ca2c6c6650e26 0x2cc34d47138272 0x2b3c3f14ae9957e))) (q (q (w 0x2cc02d869a95d7 0x2bb655f84ef09e2 0xfb4577c10709e5 0xe3431b85ce95e3) (w 0x2bce1de85688c6f 0x10d41df80451529 0xfcc41685a1120e 0x1c6c2228801108a)) (q (w 0x20b64b486d10ec6 0x277a564c8471591 0x295c2364af58316 0x295e01183c488db) (w 0x2bde2228435120e 0xeca3afc4450ebd 0x172257cc5130a2a 0x166c57b89070ac6)))) (q (q (q (w 0x18f438d86d10e5e 0x212c1f9876312d2 0x12f426485b1011a 0x1cae319872a811b) (w 0x10d421986c114ad 0x2bde264852d0cd6 0x1e7257dc1910711 0x28542668afd92ae)) (q (w 0x1114428875f0a72 0x2c0623184aa95ff 0x6443ce8957107e 0xb4c1c44b038a76) (w 0x6cc2f9831b0bbe 0x1aec4c18293052e 0x2854264852f15b2 0x13f427d8b03096a))) (q (q (w 0x1b4431e844515fe 0x1abc4b4899d0dc6 0x21443b2873d0c4a 0x2b66422883b1002) (w 0xed457fc4590965 0x6ca581c90709ca 0x2dc24041f783ee 0x64457e4b058966)) (q (w 0x2b6656c884c95fb 0x14e2583c3a91585 0x2134222894512ae 0x2144266879d142a) (w 0x10d452b843292af 0x21344ab875e94af 0x2c261df84ac92af 0xfcc585c9331095))))) (q (q (q (q (w 0x15fc4248af7078e 0x1b4450985c90afa 0x12f404689690ece 0x132433586c10a5a) (w 0x13ec27e883b108a 0x354575408d8b62 0x23442644df89be 0x2bae2a385a8811b)) (q (w 0x2bdc1f683f31096 0x13f441d88451092 0x1f8a586c4bd09f6 0x10c318811101aa) (w 0x10d41e084df09d6 0x93448183f3120e 0x2c342bf85c90b9e 0x1d9c37586d11426))) (q (q (w 0x14bc400876312d2 0x13343ce86bd0a5a 0x211426486b50e4e 0x23427d84fd1076) (w 0x2b6450a884d109e 0x17da046c95710a2 0x14ea16dc60f05b6 0x25a44ce84df95fa)) (q (w 0x2c36046884d088a 0x2c3e2fd84710bcd 0x241a16dc2db0c11 0x2c2a588c4a909ba) (w 0x213c4248543105a 0x20ec42286bb0e12 0x1d1c16d857d077a 0x2c441da83b70742)))) (q (q (q (w 0x25a44dd892b0da2 0x13f441d88450eca 0x2c3441f884d09f6 0x23456c895710a2) (w 0x20b62fe85e8811b 0x255e207840b0865 0x1ad456cc3b70959 0xb6a585c5050de2)) (q (w 0x19b42b987430afa 0x1d0e29e88490a86 0x13ca586c41d0809 0x2c4e0968b118802) (w 0x2c2c20a83850b99 0x111441d88450316 0x21140c58b0a962b 0x4a434d4b0b9076))) (q (q (w 0x7bc27784f10802 0x175c17c88370af2 0x1f041da84ab08b2 0x2c2c27c850312ae) (w 0x2c544a1860f0afa 0x26ec31286991082 0x284c36887651256 0x25a44ce853b0ece)) (q (w 0x116425545d7888a 0x12b42a383b51522 0x24ac4dd85d7109e 0x20fc50a884d0eca) (w 0x12aa2ebc08d10a2 0x1054205859b0ba6 0x26ec58a89431616 0x284c3b1871b0eca)))))) (q (q (q (q (q (w 0x25a44ce853b0ece 0x1bc42824a91888a 0x1d0c2cd4b0b8d6a 0x62c58584150816) (w 0x12b41da883b108a 0x175c4258a9115b2 0x1d9449589bb1092 0x267429d87630e36)) (q (w 0x2854426844512d2 0x175e0468851107e 0x175c3a1c3bd0959 0x1d944dd8a15107e) (w 0x175c24384aa8baf 0x20fc50a87651376 0x176c056846a8baf 0x24d457440ad8bba))) (q (q (w 0x13bc278840107f6 0x1a6a235c847107a 0x13bc2798477025a 0x10cc02383f89523) (w 0x107c04c4ad9886e 0x213422284de883f 0x137e4b4899d0bae 0x2ba620080d90d35)) (q (w 0xfe456c80010789 0x1ad457b86c10d8e 0x14b426284c90cd6 0x1f0406c8a908003) (w 0x11dc57480010a06 0x20ec422859708d6 0x2104266879d094a 0x354571400189f2)))) (q (q (q (w 0x2bdc1f684f3020e 0x129427c883b108a 0x13343ce852f098a 0x25a4368862512b2) (w 0x6cc154822687f3 0x11412185df0cf2 0x18042c586c10d72 0x10d452b859f08b2)) (q (w 0x102c54685c90b9a 0x212c1fc8407082a 0x211441e884d0002 0x14b426484a51002) (w 0x1d8c38d87650e7a 0x1d9c50989690da2 0x13e42eb885109be 0x254a000c08d1082))) (q (q (w 0x15fc2e485cf082a 0x21142cb884d008b 0x166a154c8511076 0x7da1fcc4150816) (w 0x21342e485cf0b6a 0x2b42f986010ad6 0xfe435d89d30daa 0x4154884b0a7e)) (q (w 0x1c3c39e871b1426 0x21143b287630ece 0x175c25288011076 0x14b426284c9011a) (w 0x2bb2000c85109be 0x442741f788ea 0x175c26f84b503ee 0x6046884109f2))))) (q (q (q (q (w 0x2132046c6330e2d 0x12ca0fbc0010ebe 0x267c29b42a9878e 0x2bf450a446b8712) (w 0x25a44ce853903ee 0x642684450002 0x15d20fbc12d14c1 0x15e226fc57b07c2)) (q (w 0x187c1a445d794b2 0x186c1a446798bd6 0x1b1e09783488d73 0x2b0a36ac35515e9) (w 0x20062a38aeb0836 0xd2c41ec2e70591 0x58a425c34d108b 0xa8417c4a158d26))) (q (q (w 0x17f415d85e894b3 0x2b8e095834a9523 0x3c23e4ae98476 0xf1c5824aed8806) (w 0xfb42794af58756 0x2bf620284f295ef 0x1d2a58ac2c1060d 0x44214b178c66)) (q (w 0x143c28583b28003 0x199c33d82288a17 0x143e4a285388453 0x1b144e9467b888a) (w 0x2b9c2c746c595b2 0x1b2e36585cc9633 0x7c258dc06502e1 0xce2ba85730066)))) (q (q (q (w 0x243258ec467095d 0x13c2486c49f0842 0xfec54f4b1f8252 0xd2c05c82c8953f) (w 0x18c43644b21868e 0x10dc56c806d00e6 0x89a364c3bd163a 0x176a33bc62d0cee)) (q (w 0x15ca56cc7650e7a 0x117c56b4b1d8afa 0x1da42318ac488bf 0x2c8e23d85ec95af) (w 0x2c0a592c3330b41 0x2bba581c9f10dd2 0xb041a44aef89f2 0x2ca60318096964f))) (q (q (w 0x27862f389e10bd1 0x12aa595c2590479 0x1bfc2e64b2d897e 0x2cc62f28620965f) (w 0x145a3a8c7510a6d 0xa5c3194b338756 0x73c2b54b358526 0x106c53141cf8b0e)) (q (w 0x249e49387028b0f 0x135e1d483ad09ad 0x1d22531c2c50699 0x11ec58f4b378d76) (w 0x15cc1f48734963f 0x1cfe371873e9673 0xe3259dc31b0c65 0x1a9c29d860f0b8e))))))) (q (q (q (q (q (q (w 0x1d9431e899d1256 0x1bfc2e74b3d92d2 0x2cfe4c383488dff 0x29e2390c6d10e41) (w 0x2b2a597c451165e 0x11142e74b4187da 0x16725a2ca131687 0x16242e74b47842e)) (q (w 0x4342734b49889a 0x2d3625f883e9697 0x182a5a7c5470e69 0x2dc0d54b5193a2) (w 0x7b42a44b53805e 0x20da2a4c23704fe 0x2d56141828d04fe 0x15f42bf857910c5))) (q (q (w 0x14ec37e8a130b9e 0x217428d886b139a 0x4844e14b5790b2 0x270a5acca9b02e2) (w 0x1e7c5ac80cb00f2 0x6443bc87c30fca 0x5cc0c9818b0306 0xfd454a84aa96b7)) (q (w 0xfb427b885b07de 0x10dc21a83b7077e 0x14ec37c89f1137a 0x219a5aec85f100a) (w 0x12fc5ae8b5f888a 0x37c06588590f3e 0x1e451889c3016e 0x2d765ad806502de)))) (q (q (q (w 0x1f0c4ba8aad10b5 0x2ab60908135026e 0x291c17382050021 0xd2c1a6828104fa) (w 0x2d8649b8975046a 0x15c5b08b5f128d 0x2ab443084f909e6 0x21845b08a8296c7)) (q (w 0x2a0a5b2cb63155a 0x2d8c5b2899906de 0xd943e14b639386 0x26645b04b6589fe) (w 0x2d864e1886106de 0x1e43bc894514f1 0x270c5568b6110ce 0x1f0c0cc8778928b))) (q (q (w 0x2a0c37c84ff14f2 0x219c4a281710c7a 0x2ab45b1885b16c2 0x14ea4a2ca311386) (w 0xd2a556c321124e 0x29c0604b61846a 0x92c07a849105b2 0x53c0a684e703f6)) (q (w 0x194c37483891336 0xd5438186f90d5e 0x29c5af8538814f 0x25d442d84ff128a) (w 0x4d409b87c310a6 0x217c40281070242 0x19ba053c9c31462 0x7ec12584130922))))) (q (q (q (q (w 0x2d62060c14f029a 0x1f45ad40f581a2 0x1f0c3f2879f01ea 0x62c0c181910ef2) (w 0x270a07ac1730326 0x27344a2414f823e 0x92e42e80f5094a 0x2d5a209cb5710cd)) (q (w 0x111c145886701ea 0xb441b877910ba 0x1294042807d0056 0x224007824a8923) (w 0x22604582610922 0x92e0c680cb0f3d 0x2243bc849116b9 0xc6c306408990ba))) (q (q (w 0x189c0d989d30bea 0x105c00f82030c5e 0x2d242e7804104a2 0x23c0488437086a) (w 0x19044f88a131256 0x1c0c37c86fd0df6 0x114414c8a79165e 0x2734435886710ba)) (q (w 0x28c29387790496 0x22441b89990102 0x19442f880510aa 0x21aa00fc491094a) (w 0x37c42c40418642 0x3543cf4089803e 0x21ac4a2808f899a 0x217400f885901ea)))) (q (q (q (w 0xd3200fc0290112 0xbc0d64089846e 0x20dc13e827f00b2 0x24642b82830516) (w 0x92e435808f1399 0x2cc128c0f5014d 0x151c2d74417800e 0x105e20b885c8923)) (q (w 0x103c335863f006d 0x14dc1eb84890406 0x183c30680fb0a76 0x24ac323899d0956) (w 0x1a9c35486ad137a 0x21544358321071a 0x12fc0c8851b10be 0x39400d885d10b2))) (q (q (w 0x105c4e180d10f3e 0x261443140378166 0x1b3c2e787750afa 0x13fc42e463f9426) (w 0x18fc222885c8ca7 0xfcc32984e90dda 0x1f0c42d886710ca 0xa040918139046e)) (q (w 0xdc311893712ea 0x394017803110b2 0x41c00f84171386 0x3d429c40378166) (w 0x9c02689c281eb 0x9e059809f013a 0xbc04ecb5510cd 0x7c27f87c316b2)))))) (q (q (q (q (q (w 0x9fc49b8968882f 0xbc31fc01f0506 0x10ec20b80f5133a 0x7c0b58283004e) (w 0x2174059825110ba 0x18fa07ac85d0a32 0x12fc0c3853b133a 0xbc42c879f0a36)) (q (w 0x1f0c4e180e501a2 0x3d442d8aa3026e 0xa0c42e80270876 0x7c0b580b3006e) (w 0x7c04e40278ef2 0x2761f984e8806f 0x1b5207ac92714f1 0x4e43e1885312ea))) (q (q (w 0x9c4b680911546 0x17c0d94251803e 0x3dc18c831d0186 0xd4321809301f6) (w 0xfd4544862f0c4e 0x13a4232845b088e 0x1ba4128885b1346 0x1c0c37c86410c96)) (q (w 0x217c40288550a6e 0x6c0138091020e 0x39442c84bf0a36 0x25b405380d10f3e) (w 0x3d201ac01f02d6 0x25d443588670642 0x24427f87c30246 0x216425f851b004e)))) (q (q (q (w 0x29c068879f01ca 0xd400f816b12da 0x219c4ce8a78806b 0x214c1aa899b0d5a) (w 0x216c55181390f86 0x1e7c28d84bf006a 0x29c07280d110b2 0x7c0b5896d0122)) (q (w 0x53a01ac85d004e 0x6243e1405f8242 0x6343cf80d100be 0x104a013c027006a) (w 0x5c40b9803716be 0x9c0728031005e 0xd3201ac85d003e 0x12fc42c40378476))) (q (q (w 0x17e06580df0f3e 0x25a442d8a9312e9 0x17ac2a6886908c6 0x18342be85ef0ae6) (w 0x26f449584ab0c1e 0x1be437d899d076a 0x24e429d89cf10c6 0x21ac4338321088a)) (q (w 0x28c40b8817310ae 0x217402f80b5016e 0x37c42c80cb0f3e 0x251202fc01f004e) (w 0x9c0b881730496 0x17c42e8035003e 0x9e2668a82803f 0xd6266832108d5))))) (q (q (q (q (w 0x17e08781130c61 0x24608881150c5d 0x24e1a883190711 0x29e14282890365) (w 0xd32061c13909ed 0x3de1a580f585ce 0x218400a80111385 0x92e097834a829f)) (q (w 0x53a128c4ff1345 0x125c2f3414f8016 0x1fc13f43198942 0x105e11b834a8827) (w 0xa0218cc5470631 0x13ba235c27f127e 0x15d224bc4f30176 0x8dc20244a183c6))) (q (q (w 0x18fe1a68a6509ee 0x287a320c3f30b41 0x12ac2be8643937a 0x4d409889c28ca7) (w 0x16ac20e84028cdf 0x2cdc16d46d58b5e 0x53e430814e8dd3 0x25a237ec2c50691)) (q (w 0x15fc496492786e2 0x261c591492d851a 0x9e249fc8571386 0x2e41a3494583c6) (w 0x14940b249a38696 0x7241404a938216 0x2cde4aa84f0965f 0x18a25a4cb530965)))) (q (q (q (w 0x15cc2bd857d0392 0x2d401481ae96ab 0x26b406f8a4c96af 0x2d6650c8083010a) (w 0x2d6e09b80e51499 0x286450d89ad01be 0x188c1888a4296bb 0x5cc3e7835516c7)) (q (w 0x1eac0738a3102e2 0x26b45ac8b5d01aa 0x24bc4694b679432 0xc4417c868f0d4e) (w 0x188c5b381990f0a 0x39c518817102e6 0x2d645ae80d50f56 0x13c2497ca19135a))) (q (q (w 0x235423a85eb0c26 0x28c449782a1055e 0x26b45ae8a1b01ce 0xa845b1492f9432) (w 0x2d8e1a5834d069e 0x1eac497887513c6 0x39406a81731462 0x37c5ae817101ce)) (q (w 0x2d6450c8261135a 0x278e182834c925f 0x6ba4dac3111369 0x6ec1204b59816a) (w 0x179c17482c696bb 0x1642354b678bda 0x2d6c0b84b698502 0x26b450d8a1901be))))))))) (q (q (q (q (q (q (q (q (w 0x2dae141827696b7 0x17b25b6c4750bd9 0xba623a85e705d2 0x11d417482c70bd9) (w 0x2dbe11a884a85d3 0x24ba4dac6231369 0x6ac140492f8a3a 0x37c40b4b71835a)) (q (w 0x82c0f84b7381ca 0x1ea25bac5730af6 0x5bc50c4b778322 0x28bc51c89b496f3) (w 0x1e14530828b031a 0x293403c805700aa 0x35406f8a310f56 0x2d6c5bc80e701ca))) (q (q (w 0x210c50d8a19135a 0x2cac2d449b5925e 0x14744da4a398b5e 0x2cae1f48578936b) (w 0x1e9c5adc0df0f35 0x2dee1e383b296f3 0x2df60ea81cd144d 0x9a22efc73b0bbd)) (q (w 0xabc17b4b7f8d0e 0x2d8e0b98b629703 0xe5e1cb8551144d 0x24025c1c51d1199) (w 0x18341d984b5078e 0xa842f585ef0946 0x188c519865d05f2 0x39c5188b831396)))) (q (q (q (w 0x5ac50d8a6509e2 0x1a6449589b51432 0x1d342d087230e3a 0xfb407382e90a7a) (w 0x24bc53b8221065a 0x5ac27b84011452 0x37c0728a4d136a 0x1eaa38eca1b1432)) (q (w 0x2cdc50d47238a3a 0x2dd2519cb831396 0x14fc5288a33078e 0xbe434a871f0b42) (w 0x28bc2a682af0cba 0x272c31182210e3a 0x39c518892f14ee 0x13dc2008a2907da))) (q (q (w 0x39452689b502d6 0x1a5650d8a1901be 0x17434a8b6314a5 0x26d40b58a1b09ee) (w 0x39452680e71462 0x286406a872301be 0x188c0e987408d2b 0x1c745ba8a508e3b)) (q (w 0x8ec38eca290a9a 0xa8416482e70696 0x5ac4978a771396 0x29340738a31136a) (w 0x116450c80df01ca 0x1a5423a8a2f0962 0x186c27947239436 0x1c8c1a6834900ba))))) (q (q (q (q (w 0x39452689b502d6 0x1c8e50d8a1901be 0x272c27984010e39 0x26d40b5892f14ee) (w 0x116406f80e5149a 0x1c8c52982af0962 0x286c34a8475145e 0x5ae50c80e71462)) (q (w 0x16a4528853f1451 0x178429e861716ea 0x197417c86910e76 0x1164072892f0c46) (w 0x1c8c52982af0962 0x39c5188475145e 0x1a540b584ed1432 0xb42bd416b9436))) (q (q (w 0xb4c32244ed8056 0x1a4628884f28cbb 0x3744cb4695824a 0xc42bd471d81c6) (w 0x11fc24c84f28e47 0x3c077474194be 0x5ac4d640ef800e 0xc1c0718b5882d7)) (q (w 0x26b60e988ce925f 0x16ba4dac0b70bd5 0x1dc24e5c5ab083a 0x250cc06900ee) (w 0xef421b49fb93f6 0x28a622485ce9437 0x2172517c0771421 0x11243c249ad935a)))) (q (q (q (w 0x1fec08487d89463 0x111421a4a3390fe 0x23bc1de8438949b 0x293e527862494a3) (w 0x10dc2b682670c79 0x99e1de89f11222 0x89e113862f0cf9 0x1f9233ec1390699)) (q (w 0x6ac13c437386e6 0x71c008800b035a 0x29de029808694a7 0x9f413c805315c9) (w 0x294a59bc9a315cb 0x2cdc1a54a53802a 0x1fd4529822b166f 0xdc44ea4b638fd6))) (q (q (w 0x2d8c1b18a5293ab 0x1f9c1938325140a 0x2d8e3fa89d506d6 0x2400a825b05fd) (w 0x1fac06b82fe9707 0x28144ea836b0fce 0x2c00886c2970b 0x96c5c24b878fea)) (q (w 0x28145b18b83170e 0x1f9c4ea8327064a 0x2d8e3fa87eb06d6 0x2e0e3fa8015170d) (w 0x2d8a17fc36305fd 0x2145234b6386e2 0x20c04281b8970b 0x2e263a8860c970f)))))) (q (q (q (q (q (w 0x15ea5c5c4df0799 0x151c2ba4b8d8a8e 0x2e461758346971f 0x2e4e106820704f1) (w 0x1bb25cac3b50af5 0xd8c59046ed929e 0x2e6624c847c972f 0x2e6e27b8a650809)) (q (w 0x8b45cec5bd0b55 0x8ac523834a973f 0x1bec49585d69743 0xdb400f8b628baf) (w 0x2e461728b909747 0x2e96106820704ed 0x206a5d3c1e90501 0x2ea643a81350262))) (q (q (w 0x2d8e5b180d31745 0x220a5d1c4450a75 0x13343ca4bab899a 0x13343d44bad8fba) (w 0x112449c4baf9192 0x1c2c2a14bb1831e 0x2ed61f984329767 0x625dbc0e712e9)) (q (w 0x2ee604280810106 0x6b45ddc4771735 0x8d409c8a5501ca 0x37c4f44bbd846e) (w 0xdb400f49e981ce 0x8d407289e8977f 0xdb44cc49e9976e 0xca24ccc261010a)))) (q (q (q (w 0x27a44cc8ba51722 0x37c0738b63176e 0x26661b78ac88653 0x24da4f4c1390695) (w 0xd2a194c32901ce 0x2b2609a817100aa 0x2d5e0b88b570691 0x218a5dbc3bd139d)) (q (w 0x2b245ab4bc18a7e 0x2f0e02b8a6096af 0x2f161fa83ef1529 0x27525e3c53d0af5) (w 0x8dc36a4bbf977e 0x2f261b6814e8dab 0x256a5e5c36d0f85 0x2dc5cd4bcd805e))) (q (q (w 0x104a5e8c00f179f 0x6b45c18bd383c2 0x2f563f5822b046a 0x9e403f807b0355) (w 0x2f563f58bd504fa 0x2f5e03f807b0d85 0xa740f0807f04ed 0xa4017827e97b3)) (q (w 0x16ac02e85a897b7 0x11541d4845697bb 0x9fc02a824088ab 0x115e2bf85ca8483) (w 0x271c2194bdf851a 0xd9412549c78952 0x25a436884348497 0x4fa5f0c52307e6))))) (q (q (q (q (w 0xfcc3f74be380b6 0x2f9e110859c97cb 0x2fa61f483df1265 0x17405a80310d85) (w 0xecc2398aba97d7 0xf34004847c88e7 0xf2c23c86c29577 0xecc1fd8aba97db)) (q (w 0x2b0c23d86c287f7 0x2fb41fd83a90792 0x1745f585ed0936 0x151c3fa87eb0b4a) (w 0x11ec20086c287f7 0x9b2561caed1577 0x18442f34aed8d0a 0xeac1e383c91586))) (q (q (w 0x151c1fd89cb0b56 0xfec4e584731587 0x11ce2a387eb0fea 0x100c0038b0f0799) (w 0x272c56183b308e6 0x151c3fa87eb07f6 0x2af42a38b0e87f7 0xfec57587f50fd6)) (q (w 0x2af601883cc88e7 0xa0c04d447388e6 0x1a0c13782691432 0x8ec02787e306ea) (w 0x16bc10b8a3d0472 0x26bc1f183dd07f6 0x11cc26f81c9078e 0x187427a43e38a8e)))) (q (q (q (w 0x11ec2f385ed0172 0xb145a985ec89eb 0x17f45c181e31472 0x16bc57582590fd6) (w 0x1b0c27a89e10a8e 0xf1c1e484df07c6 0xfec57584730756 0xadc41643c98a8e)) (q (w 0x8cc5ba8b8307c7 0x15ec10580070472 0x8ce1e489330a8e 0xaec36181ed0479) (w 0x17f42f385e9017a 0x82c12c8b8307f7 0xf2449985470af6 0x7041fd42598466))) (q (q (w 0x8cc1e485470af6 0x11ce3b586c287f7 0x11cc00482c316e9 0x2c1c2ca44738af6) (w 0x17b423d82590fd6 0x8c4119822d08e6 0x15ec10583fb1706 0x9661e489330a8e)) (q (w 0x9a433f872f1451 0x13b404d8771051e 0x9641f383eb0d86 0x1f8c1ba87fb0b2a) (w 0x94c12b822d0462 0x85c11983fb1706 0x15ec10581c90afa 0x8ce1e489330a8e))))))) (q (q (q (q (q (q (w 0x15ec130802f16e9 0x112404d877084af 0x1cbc2e585c90506 0x1443f785230c7a) (w 0x7b43618abb147a 0xaec1b982570fc6 0x17f42f385e9056e 0x16545c183e707d6)) (q (w 0x82c2be85bd0ff6 0x16bc1e489330af6 0x151c11985ab0b62 0x9662de8b8284af) (w 0x24cc2bd820b057a 0x151c11985ab0792 0x17f412c425784ae 0x8cc2d582570bd2))) (q (q (w 0xf24499857b0416 0xc4453d42338a8e 0x253c3b342578322 0x130c3d042598a7e) (w 0x130c383428f9106 0x130c3d542bd8f36 0x12fc46b4373897a 0x1e9a1b9c3730f72)) (q (w 0x1e5a1bac8ab099a 0xef42b643c9899a 0x6aa1fdc91107cf 0x22e2239c133026e) (w 0x1b0a1bac37306ea 0xf8439844f581c2 0x12fc46a456d8966 0x1d342f6461d8f6e)))) (q (q (q (w 0x1f8e02a82788ed7 0xb2e18380b50595 0x9fa4a7c0db0fd9 0x8cc3fe47e38fc6) (w 0x2c0439f85e0935f 0x82c13f473f88c6 0x5d40b1420b841e 0x28660418a0e82eb)) (q (w 0xfcc29f86ed09d5 0x8d45ac46ed8c46 0x216251cc3490696 0xedc58c4abb86da) (w 0x26ca561c5530722 0x32c0b8802900f2 0x1dc40c987f09367 0x1dc0b3497b92f6))) (q (q (w 0x15361cf854c960f 0x1c7258cc39d16a5 0xe6c2c3471d81ce 0x1b3629286cc8b0f) (w 0x2c023dfc0150f7d 0x148c54b4b018a42 0x1dd62918774952f 0x25da566c52b1599)) (q (w 0xdac04945258a4a 0x14a629481668127 0xe5a493c51f124d 0x26c454643978352) (w 0x11b61ca846c92ef 0x89a546c52315ad 0x4cc5e84227834a 0x2b0e1de8ac28267))))) (q (q (q (q (w 0x2df256bc5271611 0x154c2c24b098346 0x271e29389c68b0b 0x24b212bc36d04ad) (w 0x14ac364492d86de 0x16ac02e84028d93 0x71c3df4b538b52 0x146e28d8b2c8f7f)) (q (w 0x14a21bbc3770a49 0x1474526452586f6 0x293628e8aa48a53 0x1d7a552c00f16dd) (w 0x148c40f475f8a3a 0xd60c88034903f 0x99a2a4c00d0a91 0xd5448e42678a4e))) (q (q (w 0x1c004813e965b 0x946231825096df 0x19125bec4f909e1 0x14fc2b54bd1849e) (w 0x2fb62d9864497d7 0x100a5f7c02503b1 0xfec3a74bf18832 0x2b921fdc57f0c1e)) (q (w 0x137c2ca4bf380b2 0x190c2564bf58aea 0x188c1de857f17ef 0x2ede2228bb697f3) (w 0x20c5fdc12102e1 0x2ffe1f987f897fb 0x16ac2d4805d0479 0x236046858e847b)))) (q (q (q (w 0x6aa600c3b50af1 0x2dc2601c92f03d2 0x2d62602c0dd01c6 0x27f43fb4c078062) (w 0x23e2604c3b5077a 0x2dc2605c8ed0afe 0x543834c0d802a 0x303e475800b0022)) (q (w 0x183a5c5cb8b0af5 0x2cc0a047518ea2 0x304e05980ea9823 0x1e5a60ac0b30691) (w 0x118c2ed494f929e 0x4400a81b08bb7 0x1efa60bc5590016 0x540d54c19856a))) (q (q (w 0x1a8e33486a29837 0x268c1a5805b0281 0x1fdc4018af2983b 0x15fc3054af38fda) (w 0x2fe62618bf8983f 0x179a610c237166d 0x11d455f4c2388ea 0x309e4ce8a4c984b)) (q (w 0x297a614c12f09e5 0x35c3614a5f8802 0x1fc1404c2b819a 0x30be059834c985b) (w 0x1af2618c02f1629 0x14c3614c33966a 0x130c1da89be986b 0x2e0c10987ff13fa)))))) (q (q (q (q (q (w 0x17b451085ef0e9a 0x2dc05987ed0bd6 0xb045ed86c301c2 0x8ac11b89d50c46) (w 0xdac3f38a05046a 0x26fe5b187970612 0x1ffc3f684c317ed 0x15f436183b501c2)) (q (w 0x188c2ba84ed0af6 0x2fde5b187970612 0x2f6c36180b31441 0x1f9c11582351706) (w 0x1fea61bca0506d6 0x1d3c61cc60f0afe 0x12b261dc7ff137a 0x1fb42618c3b1812))) (q (q (w 0x1e5c184862301c2 0x15345fb87f716c6 0x8dc4ea823504fe 0x26fc502836b0fce) (w 0x26fe61b82130ffe 0x8d45fbcbdb0d85 0x3026502836b0fce 0x30de3ff83091871)) (q (w 0x302261cc30313a9 0x2c024dfcc39137e 0xd8c5c14c098986 0xcaa61dc2eb1873) (w 0xdac3f38b63056a 0x52c2458b0a987b 0x2c042558537081e 0x267449c838f01f2)))) (q (q (q (w 0x1d54357864b137a 0x30dc1dd87570e9e 0x15ec3fb88031292 0x1fcc3f487fd0a9a) (w 0x1ffc26183090c46 0x1e5c3f881910ff6 0x194c4fe448b96c6 0x20b42f5874d08b2)) (q (w 0x9fc26182830916 0xa401887ff0fda 0x2e0c36182ed01d2 0x8d411b80b30606) (w 0x30f41a383490456 0x1f9c3118a051876 0x2d8c3cb830906d6 0x81c4df82788917))) (q (q (w 0x122e2458a05041a 0x194e26183bd1291 0x15e227ac0e909e9 0x27523aac74d0796) (w 0x26745d1448b8916 0x1fa61af8c388eaf 0x27544a4c2bf185d 0x30d24dfc36b0fce)) (q (w 0x16c42e54ba38052 0x28140ef87e8985f 0x122c1b587e7060e 0x1ec3b847e993aa) (w 0x30d6141829904ee 0x1e5a61bca3d12b5 0x2bcc1908c3981b6 0x1cbc3578911071e))))) (q (q (q (q (w 0x1dc40c48a290e72 0x30d461b828100f6 0x77c1b587e70f76 0x1fdc2bf854b13aa) (w 0x200c3294af38ffe 0x1e5c4ad87ed0642 0x1b0c615802901d2 0x26fc3ff87f715e6)) (q (w 0x27540ef836b0fce 0x10dc2d886ca8ca7 0x15341da844913d6 0x26344fe877100ae) (w 0xa0c107829d0d86 0x27fc4a280650052 0xdac3f386230ca6 0x30643fd89d5137e))) (q (q (w 0xd3c3fa836506c6 0x1f9c3f489d50582 0xa02329ca0506d6 0x83c5fa46cb8052) (w 0x2e8c18282808fd3 0xd1c1a589bf140a 0xdac3f389d50ca6 0xbc05986c28ca7)) (q (w 0x1f9c02c8343060e 0x194c4ea848b06d6 0xc1c1058c18937f 0xd22579c1e90052) (w 0x2bcc3618c35857e 0x8ac4ea848b0fea 0xdac3f38a05046a 0x2752579c9bf0ca6)))) (q (q (q (w 0x26fc1b587e7186a 0xc845d887f0937f 0xa743fd87710ffe 0xa4183827f1832) (w 0x1fdc4df86c303d2 0x30ac3cb8af3131a 0x275424586230fea 0x8dc2a682350456)) (q (w 0x194c1b587e7140a 0x26fe1f684f68c47 0xc1c0ef835f1705 0x8ac4ea848b067e) (w 0x1f9c3118653140a 0x7ac183462386d6 0x7ac58c876a95e7 0x8dc31182c1162a))) (q (q (w 0xdac3f38a05046a 0x122e32989d50916 0x2e2a311c45916f9 0x4ec572465383ca) (w 0x2df61de856e8ed7 0x18a2119c2330ff1 0xbe2314c3170986 0x2e4c60b4bb1855e)) (q (w 0x301c1834c2b9722 0x15d42bd8a070426 0xd7c1a44c0783ca 0x25a43688438986b) (w 0x16402e8a609877 0x12940728b78987b 0x374071879a96f3 0x4400a879a987f)))))))) (q (q (q (q (q (q (q (w 0x31063d7800b0f5e 0x6b2621c22b1345 0x2622c0150016 0x2b9c2c84c4792fa) (w 0x312629f88c095cf 0x1c42625c3f31175 0x9c3d0471183a6 0x205a013c16b10ea)) (q (w 0x3136382881b09fe 0x4400a800b1035 0x2e061b58b80989f 0x314608681170f75) (w 0x1f225dac5231769 0x4400c47c98a46 0x313e4668c4e8033 0x4400a800b0dad))) (q (q (w 0x1a1421a4c5391b6 0x2dfc3124c5584d6 0x21ac0e988f296ff 0xf841f4890098af) (w 0xf741f2890087c3 0x24042b8856c98b3 0xf841d985871052 0x13c45328a5514c2)) (q (w 0x1dc21c456d88ea 0xdac2144571877a 0x161e48185ca8853 0x26242b585ef14e5) (w 0x24ac31a870f0c16 0x16ac1418c2e9053 0x2e72481c237166e 0x3343d54a738462)))) (q (q (q (w 0x8c61188962973b 0x5c2617c0770fe1 0xa341c54c5b8052 0xc440bd838898bb) (w 0x318615682fc98bf 0x6b24dacb591369 0x122a631c0cf01b2 0xfcc4764c6586e2)) (q (w 0x319e21b8435077a 0x17aa53dc31314f5 0x7045344c698582 0x22e41ba8aac94d3) (w 0x2ab63d388ab02d6 0x2622635c16b0c79 0xc8457d4c6d8d32 0x2d165a2876698df))) (q (q (w 0x22aa638c121132d 0x15fc639c16b168a 0x31de45a8c759172 0x31c64b68c7102e1) (w 0x1e043e580d10102 0x60c0c9818b0fda 0x112c5e84c7982e6 0x1e9a63dc5cf0b96)) (q (w 0x1a9a63cc19118f2 0x34c3f64c7d98d6 0x48c5ab4c7f8306 0x189463c8ada96af) (w 0x14e2640c16b1156 0x132435e844b008a 0x112c35e4c83898a 0x24ec4a385f1089a))))) (q (q (q (q (w 0x284c4ce892b1906 0x22ac3b389690eca 0x2cd4385854502d6 0x2214640831b070a) (w 0x20fc45c8811115a 0x320645a8c77051a 0x182c64182df0c65 0x284c4ce892b0c1e)) (q (w 0x22ac3b389690eca 0x32041c1837f02d6 0x15fc40888ad110a 0x31dc14b82931172) (w 0x186459b4c77916a 0x1aea640c2370b56 0x300a641c4c50992 0xd2c60c8135041a))) (q (q (w 0x97c30c83471346 0x20fc11b8c810b56 0x21c455d836f18ca 0x22bc4598c7706d6) (w 0x2d1263bc53d110e 0x14cc3074b458afe 0x2cd43a54c85871a 0x131416f85f7190f)) (q (w 0x32261c4860f0c16 0x17244a385b31905 0x1114641c7671426 0x322418d81b31917) (w 0xa4c14b883f18f2 0x1abc4958c75051a 0x22b444286250eca 0x15fc63b853f1022)))) (q (q (q (w 0x3236455816b1172 0x62c3f68b570f95 0xe341a781730306 0x26ca647c887070e) (w 0x1fb44d9c7cb0246 0x1e9c0b981830316 0x22d2648cc6f0712 0x4e423e4c8d991a)) (q (w 0x126c30a896f0692 0x2aec39b82c11502 0x32341b5887118ca 0x14f463b853f116e) (w 0xa6c14e881298ef 0x64463f87a6991b 0x324e20085ae98ff 0x2e2a558c4c91561))) (q (q (w 0x32562bd827f005a 0x1e9c3f689b30f01 0x6440c181930316 0x174416549b382e6) (w 0x32664ca87ec992f 0x2fd413c87e316b9 0xc2457989c896bb 0x301a64dcc790712)) (q (w 0x301e0f58bf50fc6 0x7ac5ed87e3132d 0x26340f587e8993b 0x840ee47e9980e) (w 0xd220eec26904d6 0xc1a15cc1270572 0x83c1098c9d016a 0x14f44c681eb17ea)))))) (q (q (q (q (q (w 0xe32603cc771162 0x301c4e48c7d98fa 0x290a64fc8ab18f2 0x327c59a83510546) (w 0x204445685410e16 0x22ac63c88b518ee 0x290e60389c910b2 0x72459a8b811765)) (q (w 0xa0c1c48b5d06a2 0x18f453d86350d4e 0x272452185970eca 0x22b463c8c0710b2) (w 0x31dc458853d1022 0x22e445a88ab02d6 0x32643d34a4390e2 0x31bc0c1831316bb))) (q (q (w 0x31ac353838b070e 0x20fc14688b91156 0x31ca5d9c8b51486 0xd4c1a886330b16) (w 0x22b42a0870b1766 0x21c445c8c771022 0x22d4521883f051a 0x15d42be8b429767)) (q (w 0x1cbc34382690392 0x2ecc110863d0c4a 0x21c4521883f051a 0x5ac63b88b10a7a) (w 0x260a521c8b51156 0x5ac6358b43888a 0x290c4d988b9116a 0x320441f4bb39156)))) (q (q (q (w 0x22cc5d98283051a 0x290c45a853d110e 0x13142f88608980f 0x175417c4c7398f6) (w 0x26222eacc890c16 0x72420584c50cba 0x15d4526859f128e 0x15f42c485c30b8e)) (q (w 0x1d9c34c871f0baa 0x204445688850c4a 0xa4c60389b302d6 0x1d3c37c8859052e) (w 0x32441a78b37042e 0x272445c8c6b0d4e 0x14f463b88b10fd2 0xa0c45582990f02))) (q (q (w 0x2ecc146883f1486 0x2d722eac887116a 0x2fd232ec1830322 0x18ca521c5750416) (w 0x1aea186c315061a 0x1fa441f4b5d898a 0x22c429e8abb06de 0x2d622eac5d518ee)) (q (w 0x82c3f18307005a 0x15ec5fa820f0426 0x22c2105c98d03d6 0x1fa6443820b18ea) (w 0x22ac63c816b14f5 0x1fa63f488591172 0xeca5d9caa11155 0x19745a14c0789be))))) (q (q (q (q (w 0x22ac0b582f318eb 0x32c4cb4c779172 0x3445d985b117ba 0x60c0c887ed0f4e) (w 0x1cbc63b89c912ca 0x1fa441f8c6b0d4e 0x7725d9c8b31156 0x31d20eec62d0ce2)) (q (w 0x31d645c88ab02d6 0x1a1c4bc806518e1 0x1f2c3d380d10c4a 0x62c0c888710fda) (w 0xe3464781730306 0x31ac3538c750626 0x5ac45588b91766 0x204a3f4c7e9107e))) (q (q (w 0x35c192832705fe 0x111455642ff910e 0x15340f58b1505fe 0x22ac4d987e90e9a) (w 0x2ab623d8a4485ff 0x2ece0d880b3047d 0x25b40b881210361 0xc4c5d84c7180ca)) (q (w 0x121c541465d8cba 0x180c30386bb15b2 0xd4c18f8c730366 0xe34225844d05ae) (w 0x1a6432e89830716 0x204445688850c4a 0x1d3c39786a70baa 0xe2c1a9895c8c07)))) (q (q (q (w 0x272418d831f18fe 0x173c2e5844b190a 0x22dc2a388b10afe 0x1fa440888ad0c06) (w 0x31ac3a7872f0d4e 0x22cc45c88ab02d6 0x21c44d98b428c07 0x5ac45588b90c06)) (q (w 0x344638460398d6 0x1fb43e587a712f2 0x60c0c58191107e 0x1a1c5a1817318f2) (w 0x1fa463588710c4a 0x22ac0b586031172 0xb044ed8bb28cbb 0x27241a78c3105fe))) (q (q (w 0x26cc647838b0612 0x31ac35388ab0cba 0x1fa430185970a9a 0x180e040817085ff) (w 0x15fc36f8bef0ad5 0x1fa620785c88cbb 0x26ce2ea83b90dbd 0x1af25a1c2af1071)) (q (w 0x143c1da84c512ae 0x162459a8573128e 0x32241a8857d0b8e 0x1abc367892b0712) (w 0x221431287670eca 0x21644e48b431172 0x22ac63c88870416 0xbfc146816b107e))))))) (q (q (q (q (q (q (w 0x16da5d9c8ad1022 0x8e413e45b7882a 0x16da638ca3d17df 0x29344a38c73898a) (w 0x25344d984451556 0x18f43b386f90e5e 0x5ac14988ad110a 0xa3441f88ab18f2)) (q (w 0x31d645c857f05fe 0x183c2e48c730a71 0x24ac509899d1366 0x1aa435586ad1222) (w 0x15fc45688850d4e 0x31d663a88b098e7 0x102c2944bb39766 0x19426284c90d7a))) (q (q (w 0x2cd413f89470a1e 0x21641a881eb088a 0x22b44428b430712 0x20fc63c82831022) (w 0x189435782ff051a 0x151c45b87670d9e 0x327406687a698ef 0xa0c63b89c90642)) (q (w 0x22e417f828d107e 0x5ac4558bb318ea 0x31cc6484bb39166 0x77c22288b11392) (w 0xd8c1af881303c6 0x8dc59b8279069e 0x22ac63c8bb310e2 0xa0c44388b902d6)))) (q (q (q (w 0x1e04146883f0526 0x2ece45982ff0532 0x137c2bd84ed0799 0x19746458674879b) (w 0x22ac3b38c79129a 0x1754456888502d6 0x15fc1798bb3052e 0xa3441f820b1162)) (q (w 0x197645c888705fe 0x322419785c30b39 0x24ac5a183891312 0x31e435786990e3e) (w 0x22ac31287670eca 0x22c464a81c902d6 0xa0c2ea8811115a 0x22e417f828d107e))) (q (q (w 0x2ecc32e89c910b2 0x1af42258c82865f 0x2d0e2f88b350366 0x26cc644860b06a2) (w 0x1abc4a6892b0712 0x18943b3876518f2 0xcbc2bf816b1156 0xa4c40888ad110a)) (q (w 0xbfc146883f052e 0x19744e488b91766 0x31ce27f850e865f 0x16743e588a90b8a) (w 0x85c4cb81270276 0xa8459b89db0692 0x1c7c6488989069e 0x18943b386af0d32))))) (q (q (q (q (w 0x22e45d985d5110e 0x21c432e89c910b2 0x32540f681c9065e 0x5ac14182990f02) (w 0xa3441f88ab18f2 0x17cc5a1432f85fe 0x24ac4d98c890c16 0x1d9c3b286af129a)) (q (w 0x204445688850c4a 0x27245d982970526 0xcbc458857f0cba 0x22ac63c816b1172) (w 0xcbe17f828d107e 0x29344a383f916b9 0xd442e385890366 0x22b444283891912))) (q (q (w 0xa5c14985d51022 0xcbc2a685d11172 0x20fc4558c790b2e 0x189435782ff051a) (w 0x1d9449587670e3e 0x2ecc0b58969133a 0x32741618c9a8cbb 0x1abc32e837f1392)) (q (w 0xa0c0b588ab0c4a 0x153417f828d107e 0x2ecc2cb832f0e9a 0x170c5a38b368cbb) (w 0x22b46488c89069e 0xa0c2ea88871022 0x174445c82990f02 0x21c42cb832f0a9a)))) (q (q (q (w 0x20fc4558c790cba 0x189435782ff051a 0x1d9449587670e3e 0x2c522eac16b1766) (w 0x1e0618489c903d6 0x1752408c07b141d 0x1d3432e88710f02 0xa3441f832f0a9a)) (q (w 0xbfe5d9859705fe 0x9fa197c71f0b39 0x29c22eac02903d2 0xbfc45a465d8242) (w 0x1e0611a871c85ff 0xd7c5728a231805 0xd1c098813506c6 0x21c44438781069a))) (q (q (w 0x20fc6328abb06d6 0x319242cc2ff06de 0x2aec1b7883f0f02 0x1e0617f836b10e2) (w 0x2e4c14080831805 0x2d8c53448b183be 0xd8c1a581351806 0xafc3c088b11832)) (q (w 0xdbc632883f10b2 0x21c444388af1576 0x189a17fc2ff06d6 0x11144a347818226) (w 0x147c0c18adc90b3 0x26ce14c8a289163 0x126e2f6849b08f9 0x9da4e4c06504fd)))))) (q (q (q (q (q (w 0x283e17e80650392 0x189a13dc21704f5 0x288e087811300e6 0x2d2a534c44b1865) (w 0x12242fc4abb89fe 0x28de1b58a368bf3 0x2b325a1c4451271 0xdac639465f8cbe)) (q (w 0x15bc1e98590968f 0x43c3c045918ad6 0x2d7626485348f03 0x293e1b58221149d) (w 0x17825d9c6a7070d 0x15042fcc5dd0bf2 0x18b4319866d0e96 0x31d62da8be698e7))) (q (q (w 0x1c6038806b0c5d 0x301a63bc0bd058d 0x2e2a603c5470bf6 0x1b9c2684c798a8e) (w 0x97c2d644d18cd6 0x88419b4c7b84a6 0x1f8c5ed8b5898ff 0x1782640c1eb060e)) (q (w 0x18f44c14c838a7e 0x32260668996990b 0xf8a3b0c2130ec1 0x16ec60343e38a8e) (w 0x183c24785f6980f 0x1cac2dc4c8b8c16 0x323e27c8a4c8e57 0x14fc3b1871b0b41)))) (q (q (q (w 0xb9c17583069923 0x325603b837685cf 0x2c8a64cc36b0c79 0xfcc52542c38586) (w 0x2c8e18987c29497 0x2b8a345c68b0565 0x293447e4ae3846a 0x14326811c9937)) (q (w 0x99413f8000800b 0x47614180650392 0x9960d380a90d15 0xc3c14ac2950719) (w 0xd6e351835a8c9b 0x18b2345c3bd0d41 0x8dc61646a18616 0x111c222878e8d47))) (q (q (w 0x29f60858a7c985b 0x9f264ec0671421 0x1043cf4c9f8536 0x72460040419456) (w 0x32861b7879c9803 0x3112651c28d1239 0x502622c1c70022 0x173a652c0150022)) (q (w 0xd7c62746db8db6 0x74c4e24ca786c6 0x29f627f8a7c938b 0x1e42654ca0d11cd) (w 0xc4c3bc4cab80d2 0x16945864cad8f26 0xa3455045a580ba 0x32be20085ac961b))))) (q (q (q (q (w 0x210a658c1ab060d 0x1bfc5264cb386de 0x267c4b246ff888a 0x140435e4cb5949a) (w 0xd5c3194cb78a06 0x189a65cc3890d7a 0x10b427484e50156 0x286a216c07500de)) (q (w 0x1912576c1d315da 0x7941654cbb89f6 0x155c2a986088597 0xc7c1a981b28c13) (w 0x285c48e86bb0636 0xc4c56e444f889e 0x2a4a56ec7ff0fca 0xe642b94cbd8c72))) (q (q (w 0x10242744cbf873e 0x13f43b1850f0dd6 0x330e117834a9983 0x50600380090281) (w 0x33160088c191869 0x6600580150031 0x32c2663c11710a5 0x13f43224cb1835e)) (q (w 0x332e51688f89993 0x29ea118c3630461 0x49c40d4ccd851a 0x18404c4ccf8256) (w 0x2e5629e8b9499a3 0x219a669c2af0851 0xa8441c4cd5949a 0x62c0c9876e99af)))) (q (q (q (w 0x336e1de86de99b3 0x2d7266ec0cd0d85 0x117c2734b5d8882 0x74c1f3445f89d2) (w 0xc4c25e860e87cf 0xd841ae8b8299bf 0x2c8e59187dc99c3 0x53e0a78313181d)) (q (w 0x338e25d8441128d 0x4400580150e01 0x162427e8cba99cb 0x2cb265dc75f0b16) (w 0x22243224ce78316 0x1912444c8bd102a 0x33a641588e1113a 0x32ee2228cbb0b9d))) (w 0x33ae08c811b0c5d 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,95663820357678),(2,1825580289944514897476308764278790),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,8412526040113757683728),(15,12215115830),(19,56220658967264800935460896),(25,8560329705972183711912),(26,36573585135081778856820761),(27,1058448728715903115),(32,12215058489),(34,500915750973232424705161973518060919259202),(47,123615100291544634567647238),(56,122406174417886809864421391),(68,1058448728716075162),(70,2434149150677748454006948261855266),(71,64986478135268016132923446),(72,122407096840658888262115334),(73,1441184319908610073),(78,12765628835850359627802),(83,14905419600110645796898),(86,916177787583101432530488442964),(96,212523165492200682788326650029407069528578917757329434),(97,986403780672577695),(119,117659959230603),(122,851283146058317978),(123,102816485294234),(142,423372453121941519),(153,128657558593683),(160,981871590655615111),(161,981886983952629915),(162,878304192523108507),(167,819754099772031033),(181,95),(186,86441664369572064660766745),(208,80273610948643),(213,873790146729820294),(214,873792345753075846),(215,873796743799586950),(216,124804368777350),(217,14905419600110310195234),(218,873791246241448070),(219,873793445264703622),(220,873797843311214726),(227,107214464712872),(231,13208413748962376736809),(236,10846928735012546469894),(237,10847144907794660253702),(238,3367551376800435427685103380448792050972033058),(248,819750800968704134),(249,1035927981128999046),(251,8966104026352293486731),(261,1040455771757142191),(273,2170465435547780508135207559380998),(275,163425616307353245215308726278),(276,2150183021712667094620374800023562),(280,1094503914618151085),(281,1094501713648107550),(286,8707921672960638042284),(287,8633918497494601515146),(288,70729023428980979902275750),(293,120409073991837),(296,284755528844466903997535723546),(298,21542715454),(299,436900844592824345),(300,34760565381074805980643366),(306,282270278373146871828672757766),(307,15237479035876024123439),(317,792729752825872427),(327,837753099548024890),(330,11806195461140087308305),(340,1040450275608510665),(345,11289920815357093109778),(348,846779546430840979),(350,5608467799828595417175),(353,1094498968963309715),(355,837769598330101906),(356,1089971177462849682),(357,73148535320217816925634729),(358,1089973376620322962),(365,113652751966364216383438932),(369,126034796609696959604080660),(371,103916131229862),(372,73450582456316567458594962),(383,1753174),(390,123617129618052973334986786),(396,1094503917571219669),(401,36269877760486248263516184),(404,118209916428351),(407,1914089222441812010),(414,3468267141473241481242),(429,247606446115881701997610811420),(441,10201276503),(442,14362542169),(443,10551947470165694996494),(459,29922832695026112912244742),(464,14794739153262386675778),(482,12027736550504451858438),(484,5829855740962542395422),(486,1040455773099180175),(487,126457260597382),(496,1094502817254269129),(497,1094503917570941109),(499,13208337187767973240879),(508,1630361895557636173),(509,36574175471422336863240230),(513,119860459298954),(514,128656552321162),(521,792729752825897095),(523,1058449279075868826),(527,62871706699349633019265160),(532,423371354281492506),(534,64640729241524933835089181479123828751),(551,16070122245269427078894987040542846904117840071812376382668817),(554,1712272),(555,13577348635934797389872),(559,57491443542418452453636184769801961478),(565,8633913992245169733770),(566,282280555275775397087943393298),(567,12470512453668838203410),(569,8080547694432385982598),(574,981902380739747986),(575,1089988771796639890),(576,1089990970819895442),(577,1089990970954113170),(581,10603716638),(584,1094503917571096746),(587,120960977551507),(589,8966135553199758000274),(592,1044962122311000233),(616,2434136767347830231678982132613144),(619,14564376781),(623,127008761258150),(630,127008760782983),(634,968374535802929182),(645,8412710713539151020189),(647,3579091739247529934880),(653,1540284404713799705),(658,10551929453568162258958),(660,1504264404458881038),(672,194620672491619),(673,194621209362531),(674,194621209395299),(676,68613440138143526198296711),(677,16242229475),(678,16242262243),(694,8966167083895043580058),(696,100949106390486918950674463),(706,2454431560583041301546289728946210),(707,911233885333066412979218939948),(710,2271889873848535090615370251567138),(711,13282196222757367775272),(712,891425031574052344718489354278),(714,15638003880),(721,3468267142023601274906),(722,15906463915),(731,269902968788200383292715319340),(732,1639371844329504812),(735,130307833036972),(746,100617126535303),(747,106696226868557072286023736),(749,13651113095330339184727),(751,1878064824006098994),(754,16443400371),(763,1675403390463148084),(764,112443752355270242096021554),(767,986391685037965471),(769,788217906391629969),(772,206716307021912),(782,1089954680358510679),(785,120406858768467),(786,28991799358),(787,14351864145614343323654),(788,36573843357957120254591001),(789,14499438098204019736582),(790,14315123789751604543522),(791,14942159955973048975366),(792,15089733908562725388294),(793,15089887040847405711394),(794,3449143),(795,34155991687202664580775968),(796,3514655),(797,3547451),(798,27716730942),(799,66196437098682903925309578),(800,1630361895557619754),(801,1544801199621603384),(802,2028448957264014187371642338213922),(803,3449113),(804,3514649),(805,3547417),(806,11806195460590331494417),(808,3416349),(809,8523413693229625057414),(810,3383583),(814,720663362090967179),(815,3468267126628559306769),(818,14499591230488700059682),(819,14647165183078376472610),(820,14794739135668052885538),(821,14499591248083033849922),(822,3187043),(823,6899902026121131114550),(824,3186983),(827,2028384577127457100133599765872650),(828,8966113030801762697370),(829,4169401061505434632224),(830,986391134678106271),(831,3383599),(832,15495544271484353822734),(833,20334755902),(834,2744623),(835,3547439),(836,3186995),(837,13208332681419566800943),(838,3187015),(839,3383607),(840,120410080518298),(841,10588867999156358742048),(842,120410080534685),(844,3547447),(845,783706608773414958),(846,3383611),(847,1612413468148555846),(848,117269494108169190139822114),(849,8670811983992216232071),(850,80273610948709),(855,3547457),(856,3252597),(857,2028448957264014187361744988487686),(858,14647165200672710262850),(859,3285347),(860,121508585685146),(861,14942313105852063088706),(862,15052993570294320398402),(863,3318099),(865,711649014735487006),(866,454634856505791657618867499522093308493890),(867,986391685037965469),(868,3813882065300745560858799776979027927192846367),(869,96218677297287),(870,12765561280205473407007),(871,3481935),(872,3514703),(874,8670987648018593210506),(875,1035908187906162790),(877,4169432586702020919344),(878,2842967),(879,13208413754460270772294),(881,3514711),(884,62476170255734852596722090179832643650),(885,3416411),(886,2332742054721546701964535277076506),(887,3514715),(891,1089951383434608754),(894,1094478076094660755),(895,4169432588352093552672),(896,80273610948720),(898,702641815480746012),(899,80273610948728),(902,1950092727203282982),(903,3449191),(904,31435871654545605244936239),(905,990912328102273183),(908,3383659),(909,3416427),(910,100615985381462),(911,3481963),(912,2974031),(913,127008760971399),(917,277331515718200797126260490274),(918,1053922586415644778),(920,8486475169637500256450),(921,7933054830278254051511),(922,1040456873416392902),(923,1099011914909311159),(925,3416435),(926,3449203),(927,34760233299147434503102514),(928,599229175598864247485581377675),(929,1540287703718494295),(930,125903880405126),(934,15705358563),(936,299612925157463746132197179424),(937,10551929453568162258970),(938,8634121186418619629703),(939,15827815375333311053856),(940,396364600662482975),(941,7896044177063005339680),(942,122408203798455938494070850),(943,508960090381549630),(944,1040455771153162409),(945,27918057534),(946,28186492990),(947,28454928446),(948,23019110462),(949,66195846802871445708161179),(954,12322906983029065572432),(960,117570471193471488694116358),(973,684627416971264024),(991,1026919683100868776),(996,1558304301049856026),(1008,11806195462790361382941),(1009,96768768655499),(1012,13577312604388730839117),(1024,73450951463264434129682626),(1025,8929278060856559296542),(1027,6715330999292930342966),(1029,837749804301860922),(1031,23287545918),(1032,842269899086766219),(1033,963869287847886934),(1035,981864992377716826),(1037,80273610948704),(1039,481935743771099198),(1040,963870386017157263),(1042,34156139261155254525624352),(1044,1042418959786412277014991396902),(1046,133605830860978),(1048,846779546229530781),(1050,2028456387322249135360833805762570),(1052,423372453591834674),(1054,1089975025887764626),(1058,73146911988722182323912850),(1061,8929066404872709161106),(1068,4169401061505166196768),(1092,539769061058762446553242501160),(1112,436883252742389791),(1152,1094495120471548102),(1153,7464508634273745836448484766392424),(1154,11678122033),(1155,1504264404458881094),(1156,196819561537603),(1157,196819561537571),(1158,1026942225639678146),(1159,79172891189297),(1160,3383655),(1161,2629919),(1162,11843233067773513162778),(1163,126451421356128),(1164,126454038577241),(1165,69518842983037269615321177),(1166,423372453860212768),(1167,1292567181942718496),(1168,10201464921),(1169,1288079525166710815),(1170,10552519497145815859297),(1171,28723388447),(1172,3468240113826955255822),(1173,3449209),(1174,36574175471422334782791712),(1175,7158165463547197513866),(1176,837722313356206107),(1177,1094503917638443206),(1178,8412692696941886718105),(1179,12215238719),(1180,2454451367624149564049094705676313),(1181,13872496542763753201752),(1182,29319698112933787565547546),(1183,601707171482019217629267410998),(1184,124806851977354),(1185,4464634535077439062072),(1186,1040428282691272873),(1187,3579091737048506679328),(1188,102816619511955),(1189,1035907085978312785),(1190,3481959),(1191,824245598999003160),(1192,36574286196931022201487422),(1193,269902968788159846498022473777),(1194,1026942225773822146),(1195,1504253958830006342),(1196,3547423),(1197,1058448728514674830),(1198,269902968788123804504984715298),(1199,91277699689437103546294314),(1200,279807092827383838476777897998),(1201,1094478076094898346),(1202,11806425148020624842784),(1203,981870488190722141),(1204,28723363902),(1205,85769423659067),(1206,87971601735822),(1207,1094478076094701715),(1208,8670739917045080899614),(1209,15839617219),(1210,12483739711),(1211,1053963273782313164),(1212,91277847263391892245962766),(1213,10604380193),(1214,12483674175),(1215,32342234076958385477247005),(1216,111225640025567413313937456),(1217,8356652372349728772538716555444256),(1218,1044962120431952007),(1219,8965991420966902775942),(1220,1396182408629731366),(1221,10551974489564368805902),(1222,1044962122311065775),(1223,3468258128225464737806),(1224,102816283861146),(1225,240188780772685955332860796945),(1226,87421442768950),(1227,963850593868234838),(1228,810743601982406719),(1229,1441184870067208224),(1230,3514721),(1231,2892097),(1232,707150362641645626),(1233,103366643761299),(1234,3416379),(1235,103914385702970),(1236,6862904954082770862138),(1237,3481903),(1238,1035927976296177703),(1239,1058472916629209118),(1240,14765744323),(1241,202317723664401),(1242,9003105589342206247046),(1243,1292567181607190566),(1244,1292567181674340390),(1245,3449175),(1246,3383639),(1247,120410617364555),(1248,2547999),(1249,819735405792378934),(1250,31133308122215975332732942),(1251,3247018815225808371782),(1252,96768768655375),(1253,129207784546474),(1254,117659958714422),(1255,3579064714900986708000),(1256,12214599737),(1257,14315123807345938333762),(1258,12215107647),(1259,788217906391629963),(1260,16309330098),(1261,103366643826827),(1262,13023680565607273906190),(1263,240188780772721977534689181728),(1264,9003105606939157643476),(1265,842273747042099354),(1266,842260551895662682),(1267,1058448728581857446),(1268,986391685037899935),(1269,1062978718233223343),(1270,12214599743),(1271,1094504467595583658),(1272,3383631),(1273,2892111),(1274,1094503917571162290),(1275,2744607),(1276,2941271),(1277,95668115324974),(1278,1044962120432017583),(1279,1040432130981970062),(1280,1035930179346415677),(1281,1089973374874959933),(1282,11678236735),(1283,15503745190),(1284,13208413754460270542886),(1285,1053905541636317280),(1286,16309330130),(1287,767576023550124885944691998735),(1288,423372451981025294),(1289,3481969),(1290,240188780772685948735791030298),(1291,11806195461140489961489),(1292,842269899086880907),(1293,12322888963682485272590),(1294,6494024117452704669832),(1295,1855549573910167608),(1296,102816753819802),(1297,117570471193471488694116367),(1298,16616688732438838669006218255830958086),(1299,2028404384168011861222355525255174),(1300,1657386792259026961),(1301,10201014327),(1302,837765196256469035),(1303,423372452987666463),(1304,79172421288017),(1305,837756402579406875),(1306,990912328639144095),(1307,11585073225236054728730),(1308,7158183480145334190214),(1309,129207784136843),(1310,129207784038539),(1311,11806461176817576706080),(1312,13872496541113814548536),(1313,1040455770481934478),(1314,990912328639144083),(1315,103915594293390),(1316,96218677321870),(1317,13355929156955450859567),(1318,1585329197751697440),(1319,3948026603128125538351),(1320,100953791944550283632787470),(1321,8412526042313250930856),(1322,14698438810),(1323,827042477460491792596444201032),(1324,1396214294936748087),(1325,1396207697866981431),(1326,9664077871),(1327,1058466323049701515),(1328,1094495120404332698),(1329,1094477525197996179),(1330,120410617782426),(1331,99517681959056),(1332,18777373921608059924081185396179214370),(1333,3023159),(1334,1058442130840871051),(1335,1914089222441615402),(1336,720663361889640587),(1337,129207784399021),(1338,1094477526070542490),(1339,711653962940539014),(1340,106389641527148872540094481),(1341,4464535438291236159520),(1342,240188780735828489385390891037),(1343,10551929457416452956186),(1344,1094498968359362743),(1345,3579091739248066805792),(1346,3468402267056396288026),(1347,12507189738243388162054),(1348,247615514018863101733507317766),(1349,127007620407462),(1350,4243215057748501389374),(1351,7505387856700126030729720984199195),(1352,133605830910133),(1353,86441553689108172293513230),(1354,2028466291749516060052333485178886),(1355,12765628834750780399645),(1356,10551960980964577107997),(1357,716158662280880270),(1358,1693419987324829721),(1359,129207784661197),(1360,1657386792527863856),(1361,986376289995956366),(1362,8929066404873044705419),(1363,133604756594739),(1364,3579064711052293357600),(1365,1657386792527921249),(1366,1094495670428459155),(1367,8966176068551893532811),(1368,12987052816779058946080),(1369,106389936675054052161355801),(1370,8486470663288422678617),(1371,4464535438291236175897),(1372,3468397747512306565151),(1373,104575662488404121520398365),(1374,14362935495),(1375,118761685926023),(1376,3579091739248066805785),(1377,36271648796553706417479720),(1378,12618036868861905264722),(1379,28413151371725998391779357),(1380,846779545021571211),(1381,12322934004627232448586),(1382,10551816850933027127313),(1383,423372451981025306),(1384,1657386792527462417),(1385,120960976576539),(1386,103371275130783227987025947),(1387,188022394642439),(1388,4280162592940142247998),(1389,1950092727538876448),(1390,55011954386965373527523358),(1391,1292567181942784032),(1392,824254399991857198),(1393,846779546028187787),(1394,7158129430352400441490),(1395,2434166482744992868098160277864488),(1396,1058449279075721355),(1397,1094504467595583690),(1398,2089320948200596040081642684276750),(1399,120410079993883),(1400,120960976511003),(1401,1040432681274720431),(1402,8929264583050610270409),(1403,120960977158219),(1404,1026942224498704541),(1405,11806353090426855424025),(1406,8634067138824306376842),(1407,118761685827667),(1408,1540294300586934359),(1409,8377170021389043374716794778116170),(1410,8929206035155875692742),(1411,10551960982614851190815),(1412,2089335797133173826439968242941962),(1413,247616118703174372530829410332),(1414,1657386792527863855),(1415,133605831139541),(1416,1058466873409224843),(1417,1058466873409249419),(1418,1094477526137757862),(1419,13761721467540317995042),(1420,14161338506),(1421,87971601793039),(1422,127008761233513),(1423,1094495670428213395),(1424,8929070911221921120426),(1425,100066027577372),(1426,109411734719749163661615131),(1427,1094478076094898330),(1428,53199119357155448965939336),(1429,1040450824424702118),(1430,3468267141473107181597),(1431,96218677100583),(1432,1062970472500002995),(1433,995415378108162204),(1434,15089945614031377539106),(1435,7158183480145401471146),(1436,1040456873416532166),(1437,123617129618052972596756514),(1438,299615645240557876847072182304),(1439,73449401725068866288173190),(1440,12323339334091656667223),(1441,299615645461932319828600946713),(1442,36574175471427285135376432),(1443,29319919523412165397839901),(1444,7969961822627082592394),(1445,104575551798932480008347677),(1446,7895990143215137570841),(1447,8966176092744169619654),(1448,13872771265090003206240),(1449,1062978719844090060),(1450,571996609764109550678333390903),(1451,7158183480144327598237),(1452,106664641511558),(1453,7932816107608004935704),(1454,12987052816779059101769),(1455,100062068351030),(1456,846779546028163211),(1457,12416393279),(1458,57128644878783260614418486),(1459,8966135548799832473746),(1460,8633913992245169840270),(1461,788223404419432497),(1462,1094498968963571890),(1463,837756402579759239),(1464,7158124910807975280774),(1465,981902926938194010),(1466,8523413684433464967302),(1467,981868288160776225),(1468,968361341260742680),(1469,69823878766432928203858114),(1470,1612345298024849446),(1471,3468267135425726201894),(1472,11437499272096421175334),(1473,810742502202261534),(1474,851276548451590279),(1475,7158151948349799022735),(1476,299616551934922590019721297952),(1477,1040455773099180166),(1478,1094503917571063974),(1479,1094503917638443174),(1480,102816753819818),(1481,101716571013289),(1482,127004733890631),(1483,8929066404873380405418),(1484,995415378779332754),(1485,1053962723422060682),(1486,100615179730968),(1487,129207784300717),(1488,842269349196808334),(1489,711653963074756638),(1490,833262149740863630),(1491,824254950485901447),(1492,716157561896435770),(1493,837722862978023449),(1494,702645111263797276),(1495,981868288160776281),(1496,11437499273745889951799),(1497,1855517135364096048),(1498,1504261105521393734),(1499,4169428084752198066208),(1500,788217355763310608),(1501,8634062633022300250250),(1502,8080642281020750913695),(1503,1491007),(1504,8486321992267675230262),(1505,8966104026349072146571),(1506,247615514129579596624601300998),(1507,127006881923171),(1508,819754099772031039),(1509,100066027626524),(1510,1058448728514478215),(1511,1053962719663906954),(1512,18112759891526742782501747786997104674),(1513,792729753027223687),(1514,463043982848657011876903919646),(1515,6457072074813548388382),(1516,788223404620783751),(1517,11812593799),(1518,129758144512139),(1519,13577348635934797389871),(1520,481935193276923918),(1521,7490215850328657715346),(1522,981871587366625310),(1523,13355929156955920621615),(1524,1094503917571219657),(1525,13208386729564038815782),(1526,153825742750172195952898288667683769876514),(1527,1058442681200525451),(1528,119860794843274),(1529,7158129430351393734795),(1530,127008760987814),(1531,6494042130751769624606),(1532,36574175471421785496813593),(1533,720663362090942603),(1534,788217906391654539),(1535,1053929180330811422),(1536,127558851551271),(1537,58639691477383589835980938),(1538,7158160955549053730954),(1539,606664070238193087282589221030),(1540,12618117945200271351833),(1541,1053968764226060393),(1542,4624869764775942602002249773301894),(1543,98967590600824),(1544,981871590655615114),(1545,819742004003143814),(1546,103366643826835),(1547,124806650757288),(1548,8412557571359201657000),(1549,564559297457987292910505246854),(1550,65893947393870761792094364),(1551,13872496542763753201720),(1552,8670843516337842946223),(1553,1099011914909573335),(1554,1094495120471548039),(1555,1932106369059225632),(1556,990912328102273181),(1557,8375664084311025746090),(1558,9664471121),(1559,86867861430287),(1560,1094477526137757831),(1561,2292159898610742275262896285294626),(1562,102816485359770),(1563,8670987630975357599883),(1564,968374535802044440),(1565,423379051601182734),(1566,1094495120404078731),(1567,824246153184886808),(1568,810742502202212376),(1569,846779546028318867),(1570,1026919682631098536),(1571,102266259095598),(1572,8486484121854260568154),(1573,119853948862539),(1574,8043483057952845250653),(1575,98967590600800),(1576,711654509138894875),(1577,1035926881885814886),(1578,232756908632441156741873614862),(1579,1035927977906790439),(1580,1094495120404390089),(1581,87971601793159),(1582,11806425148020893278240),(1583,11806195463340050079769),(1584,11437260581316103290899),(1585,968380583989420170),(1586,1294399),(1587,827014676889007141744320053262),(1588,1099011913835569335),(1589,3383358),(1590,1950125162796302374),(1591,11806461196059500052505),(1592,1058470169058599051),(1593,503637843795665278203456558679590902759458),(1594,109411956121223638827786285),(1595,950361788171845811),(1596,8966176092743229816966),(1597,129206173704365),(1598,34088618950688),(1599,94904624722236330264117295),(1600,8523269561548874842287),(1601,13651108587333000773682),(1602,299615645240557872449025605664),(1603,13761780040724289822754),(1604,7896030706401398538326),(1605,113652751966364216383176756),(1606,7896017208799139078230),(1607,1585388572453380128),(1608,34760565381074806249078826),(1609,1058470171944239243),(1610,10551947470166701637663),(1611,6863017558368784269427),(1612,27716730939),(1613,1585333046042394656),(1614,423372451981025297),(1615,788225053955334286),(1616,95667712679960),(1617,4169387533112218869792),(1618,564566551012904980684949651611),(1619,103916399558752),(1620,15369650290),(1621,1089950282311655439),(1622,100065222270992),(1623,1062978719373934731),(1624,7158165463545855164550),(1625,11677728831),(1626,34155733486828828175491104),(1627,123314123386407213708361757),(1628,29231147898225489307122972153248125339213305741341),(1629,33615887007519525387215374237451876149624236769314),(1630,129660651740331165289259022),(1631,15571148995),(1632,29319919523410516331724826),(1633,846779545893945483),(1634,68915671624570731414896779),(1635,6863008500583537827867),(1636,136129065544313701107162930590431700123682),(1637,1053944579064004651),(1638,36574175430875644418187296),(1639,842259452384034912),(1640,62870046285209169762017416),(1641,4243174508307478405146),(1642,12987327536356194172960),(1643,806196014507032631),(1644,85771571437601),(1645,13208413754460270772311),(1646,6752219983840722075678),(1647,13872496536165609562167),(1648,6973711525362110013470),(1649,3579091736498281103392),(1650,1026919682631073904),(1651,3579091722753446117405),(1652,33853022344527157685223464),(1653,122407096840672632358789126)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576113,get4 s2576113 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576113 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c761da8b1d1555 0x2a5a359c45d0d65 0x94c6224ced89fe 0x33c60e98bea99df) (w 0x21ec43f8c1f1105 0x13fc3498a92983f 0x2a4e22c881e8d27 0x33ce43f822111e9)) (q (w 0x1a4a67ac0770fcd 0x5e454c4693888a 0x85c2d8896099ef 0x33e60c887b492c3) (w 0x33ee0c181910f2d 0x54008800b102d 0x33964718ce499fb 0x1a4a67fc3bd11dd))) (q (q (w 0x3254462469380ee 0x22fc67e4d0190fe 0x340e266876c99fb 0x1e8200cc7890031) (w 0x111449047899756 0x1f625d5c5370a72 0xd2a0c3c7b5030e 0x26ec56a4d058246)) (q (w 0x2a0c27c8765159e 0x1ba256ac4bf02fa 0xdd442c4d078926 0x1e2467b8bac9a13) (w 0x38407481b09a17 0x343e22288fa9a1b 0xb2a688c4470f21 0x156c2b942cb837a)))) (q (q (q (w 0x71c0058c1a9a27 0x18f450f4c1b8022 0x232434987dc943f 0x15fc50f469391fa) (w 0x345e42c88b49a2b 0x341a68cc4450ff5 0x25443a7844b089a 0x15fc31e89471506)) (q (w 0x14ec13386f89a0f 0x1b8c5804267888a 0x347609487069a37 0x1b6a68fc4ab05fd) (w 0x248c3e646db8afe 0x1be45d54d219532 0x83c2ba4d238c7a 0x12fc45a4d2583ca))) (q (q (w 0x4dc0b84d278f6a 0x7bc4974d2980f2 0xdac50f4d2b9962 0x1c1c40587010afe) (w 0x5bc5d14d2d8dae 0x2de606a8b789747 0x15b261fc0d3187d 0xd7415c456d8ab6)) (q (w 0xce61b583388573 0xcda19dc36b0675 0xdac4bc433786d6 0x286e2938a1a92f3) (w 0x33da55dc5191575 0x66432e4cf78a3e 0x305605a8c148cbb 0x15c20bac37b02e9))))) (q (q (q (q (w 0xdb462f45278a4e 0x2ac628e8ab08ae3 0x26d227ac0e709e9 0xdbc50b49b58012) (w 0x19361b6864c942f 0x19da046c5530119 0x15542db4677834a 0x301e2af8c068b6f)) (q (w 0x33324e2c3791389 0x15543954c5f86f2 0xcf61b5833c8e57 0x1c4228fc51f1429) (w 0x1484633471186f2 0x29ee1b68a7a942b 0x29f2512c1a71449 0x14ac51745198a32))) (q (q (w 0x168e1b585a294fb 0x30ea596c36b1659 0x14ac32f4c3b8a46 0x10b6291842c8a57) (w 0x1ba232fc48b15b9 0x151c2f346e98c12 0x2e8e0598ba295bb 0x2ec2633c37b05f5)) (q (w 0xdbc4b24bb186d6 0x26d600b89b492cb 0xbe228ec51d16b9 0x148c04e4b5d86f6) (w 0x31fe1b58c7e813b 0x22c2290c5210e7d 0xdbc65a473f86e2 0x14660bc85189163)))) (q (q (q (w 0x2bb265ac37d14f9 0x148c22f4aed86f2 0x148e223843488bf 0x333607180dd0359) (w 0x11fc24c83ad15f9 0x13fc3b74afd9736 0xe742f34d2f8f06 0x34ce32e881a9a63)) (q (w 0x34b2147c28f10e1 0x346c4b44d35857a 0x34de1de88c09a37 0x6ba4f3c1df13cd) (w 0x7ac5fa4d39857e 0x21c425e88749a77 0x7ac5038c8090e3 0x220c3a888749a7b))) (q (q (w 0xe641d387328ea3 0x160c2c08644874f 0x34fe5d687ce8e67 0x13ba6a0c10d0139) (w 0x1a1c4bc4d4388ea 0x14ae08b852a9a8b 0x336a154c2a90765 0x90413c4cdb8a7e)) (q (w 0x303c25e8c4e8483 0x12f44694d479026 0x220a6a4c8fd116a 0x13fc464487190e2) (w 0x5c0598a389a97 0x8ac6224d4d81da 0xe8c1ce83a69a9f 0x11ce2398170874f)))))) (q (q (q (q (q (w 0x2f0a6a8c05d04f9 0x2f0e61e827d15ca 0x167a6a9c07b17dd 0x111450d4d559896) (w 0x3566190879a9aaf 0x25926adc28d04d1 0x357629d87030d5e 0x1e6a6afc1931771)) (q (w 0x357c0b881350322 0x33ec06e8cfb02e6 0x358e0c887a09ac3 0x1e846b2c3211685) (w 0x356469a4d6790f6 0x1d5e3ab86ac9a6b 0x35a61b880d30915 0xe2a6b5c36f1099))) (q (q (w 0x1fea3abc34f0eae 0xbfa6b6c18301a6 0x1b5a6b7c0db095a 0x1e2c3fb80dd0cba) (w 0x19743804d718faa 0x60c36d8d709ae7 0xa34299818b0326 0x32840c88d649ae3)) (q (w 0x28126b2c36f1092 0x13ca6b2cd6501a6 0x17439b849b0c3e 0x2abc1a4834d0e9a) (w 0xd2c1b18cc49aeb 0xa745db8c529aef 0xc140cf8277191a 0x5c41b2835f06c6)))) (q (q (q (w 0x4d40418a39069a 0x32360738013046a 0x1e6c6ac8b430dad 0x122c0698c8d01ba) (w 0x34c1ba4b4386e2 0x35826acc0e7191b 0x35645a18d6181a6 0x2c525a1c3710916)) (q (w 0x14c65281df174a 0xd341af8363027a 0x2e96160823512c6 0x359a5a1cb431ac9) (w 0xdc424580d306d6 0x34c6b14d599686 0x2d0c1b8848b1ab2 0xa7413b4b4386d6))) (q (q (w 0x35dc1b28305033e 0x20c51c834d02e2 0x1c040098235026a 0x122c6b488e301ba) (w 0x21fc1b78371109a 0x35d20cfc36b1686 0x8bc6624b438582 0x99c3d34cc59aee)) (q (w 0x2d0e0078b4284cf 0x15fc496832104cd 0xc842228d5c84cf 0x407382670f62) (w 0x19540b34267833e 0xa3422280771306 0xc846aec7971ab3 0x35643fb492d925a))))) (q (q (q (q (w 0x1882496c92d1acb 0x99c4964d678b62 0x3572133c19f0002 0x99c266837501ce) (w 0x2d5a133c19f0002 0x1e543d2892d86ca 0x5cc0c5819119f6 0x346c3f7426784ce)) (q (w 0x35646aec7fd0fda 0x34c06d8b431ad3 0x35d60cf800104ce 0x345c22283bd1551) (w 0x67c6ba874107da 0x99c06d8b43001e 0x99c06980011aca 0x346c4514d17833e))) (q (q (w 0xd2c1a481ad0582 0x346e28c870506ca 0x29540d68b590699 0x265c3618d1b102e) (w 0x6b268dc0db019a 0x35961a58349057e 0x67c0698d171a35 0x1d5c4b14d1784ce)) (q (w 0x16414680db1ad2 0x67c0008135027a 0x1b0a3abcd1704ce 0x41c06980cd159e) (w 0x99c0cf8d170eae 0x34c6ac87ec8eaf 0x99c0cf800101b6 0x32223abc757097a)))) (q (q (q (w 0x35c43af4c8981b6 0x3594027815d09f2 0x1eec3f583650696 0x99c0cf800101a6) (w 0x1d5c0c1818b02e6 0x4d409587ba84cf 0x33760698cdc9a2f 0x356609881230e09)) (q (w 0x35643dd81270d85 0x62c0c182671a2e 0x1da460442678eae 0xd3c3538afa8eaf) (w 0x1d0402e834b0c7a 0x2d0c47d8757118a 0x1d5e190800f116a 0x14dc170814b06b5))) (q (q (w 0x1be430680f918de 0xa1449586470d4e 0x59c49486590caa 0x1d5c07387fb00ee) (w 0x2384415832d0002 0xc844718cc503ea 0x99c0cf89210f6a 0x34c51787fa85c3)) (q (w 0x99c0cf82e10002 0x259c05b84f085c3 0x1ed23abc03509f2 0xd3c1b28757019a) (w 0xb8438080171aca 0x3522170c267033e 0x231428c892101b6 0x4ac09e87fb0fb2))))))) (q (q (q (q (q (q (w 0x2cc3804519826a 0x99c0cf82e10a32 0x14666b68cf885c3 0x2f42133c26705c2) (w 0x242c18f831b0aaa 0x25945ef844b1212 0x1a9c39789830e1e 0xa3431e87651946)) (q (w 0xa3464242e18afe 0x28044ef4757888a 0x23b4c4f90a22 0x1db23abc19f0eae) (w 0x1fda494c0d314e2 0x24a44efc4450db6 0xa340c981830322 0x67c000875702e6))) (q (q (w 0x341c2f889509253 0x24241708555098a 0x1cbc387844d17be 0xa3431e87650db6) (w 0x1fda170c0010afe 0x230443d80dd1572 0xc840ce87b0945f 0x28044a5896502b6)) (q (w 0x328c4a386a7069e 0x1da427880b10c7a 0x36c17f40b1851a 0x252e25e89190ed3) (w 0xb8436b8a2f0162 0x67c000892904ce 0xb8666e879a8163 0x64417080dd13bd)))) (q (q (q (w 0x24a414680b10306 0x1e52058c19f0002 0x277c090892981a6 0x60c0c58001051a) (w 0x67c05887570322 0x2d0e1468b44945f 0x2d0c36b811f0fa9 0xa3451789df0316)) (q (w 0x2c43ab81830002 0x297422740b1833e 0x259c27d865d0f1e 0x20ac4a38a83081e) (w 0x18f435388e1113a 0x2654490444f918a 0x347a3abc2f3097a 0x13e4278845901ce))) (q (q (w 0x43ab8a83089e 0x1d5e4b486e310fe 0x25a431c8d010001 0x9bc2b38438932b) (w 0x23d467985a100ee 0x168a4efc3ed0802 0x5941aa8ce704c6 0x144451982638fb2)) (q (w 0x1fec4ca89df09e6 0x1b44343871b0eae 0x25a431287630c72 0x99c0cf887f0002) (w 0x29a3abc0b111de 0x53435d838905b2 0x1314264835519ce 0x48422787d912ce))))) (q (q (q (q (w 0x1a9c470889d1056 0x2314660863d0c9e 0x34043fd414d820e 0x21fc000814d05b3) (w 0x1fea0a6c9690c72 0x53409b812d04c6 0x21fc00089690c72 0x2c40cf8757020e)) (q (w 0x37416c414d84ce 0xbfa131c9690c72 0x13c41f684770a4e 0x1b4454184f909e6) (w 0x322449042d992d2 0x1fec16c844f897a 0x2cc380826301ba 0x67c000814d0e02))) (q (q (w 0x53605888ef04ce 0x1e3c3fd80dd1ae5 0x62c0c981830fb2 0x3422058c0b1029a) (w 0x5360cf80e701a6 0x19403d8a110ee1 0xa0c14c830504ee 0x1f8a131c235123a)) (q (w 0xd3c13142678506 0x98e11a834b069a 0x18cc48e824f08ad 0xc6c24986bd166a) (w 0x242c68a8951063e 0x1c3c397857f1212 0x18f43a786090eca 0x36c685879685b3)))) (q (q (q (w 0x1e244918bae8a4f 0x322a327c0db0f2e 0x193c17f4757990e 0x18e442c84bd099a) (w 0x14fc547464f92d2 0x116423a87b30f6e 0x13cc27883ed0802 0x1e5c3c48511159e)) (q (w 0x25a431c80db0a4e 0x149e3b1873b0e36 0x265625e82ff099a 0xbfc4ca80db1231) (w 0x98c3278859097a 0x265611c8c9284c7 0x2c40cf814d04c5 0x98e07382fe829b))) (q (q (w 0x19ea4efc859097a 0x113416c4a2f89fe 0xb664a38a830896 0x12f42668acf129d) (w 0x28bc460494f85b2 0x4ac09e894f0faa 0x2cec39f4b43820e 0xa4c3ea8a01196e)) (q (w 0x143c4c1812d052e 0x225c411863d0c9e 0x41c4a787f711b2 0x2d0c22289470992) (w 0x5360a6819f13be 0x384327c0db0f35 0xb6425e84cd05fe 0x225e190894285b3)))))) (q (q (q (q (q (w 0x67c16c894b10b1 0xafc1a6414d829a 0x3cc19542d9846e 0x193c65881b50372) (w 0x60c3dd43a7874e 0x60c6ae464f8316 0x1444278494b897a 0x12ac4a58459129f)) (q (w 0x277e17f84bd0c9e 0x14f429a83f90089 0x122437485e70896 0x35bc25583bb08b2) (w 0x17bc25e86090afe 0x33ec4ef83bb8ba2 0x1cbc37c817313ae 0x25a4371863d0e9e))) (q (q (w 0x1c3c48487630e36 0x12f44a8857f0eca 0x275c67d80db05fe 0x60c3fb46e982e6) (w 0x5cc4eb86e913bf 0x60c0c882e08dd3 0xd946b242e18dd2 0x3740668cfa8dd3)) (q (w 0x534058819f05c2 0x62c0c8879485c3 0x252a500c0d30242 0x1cbc37c8cfb0776) (w 0x25a4371863d0e9e 0x1c3c48487630e36 0x12f44a8857f0eca 0x277c67d80db05fe)))) (q (q (q (w 0xeee500864f025a 0x2c46b080d31a69 0x53417083bb0166 0xb841dd871d033e) (w 0x1b0a484c19f029a 0x193c093894b8306 0x2424059894a9403 0x5340cf82e10776)) (q (w 0x22d46a4874285c3 0x23bc4b480e70dc6 0x1ed21ddc2e1033e 0x99c48e474381a6) (w 0xd2c662834f03be 0x225c3da4267846a 0x10bc5858d6f0926 0x22745418947081e))) (q (q (w 0x2ac44b486e311c2 0x352244bc63d0df2 0x231444b84cd0a4e 0x1fec54c81671246) (w 0x99c43f89690c72 0x346a133c8ef11c6 0xc8407087b51a92 0x67c6b2834f0e7e)) (q (w 0xb8438080170ff6 0x225e55c88c48a4f 0x116423b8ac51169 0x2a0c27c889709e2) (w 0x1c0422789690dc6 0x67c133852710fe 0xeec3fd88ef0162 0x67c56740b185c2))))) (q (q (q (q (w 0x41c17083bb0ff6 0x2c617085190162 0x16742fc85b5162d 0x8ec47f88f90a7e) (w 0xb5c15082c1042e 0xd3c4b283490696 0x328c353871b0e76 0x23a4419863d0ec6)) (q (w 0x23ac66281f506de 0x67e47e885111e6 0x67c651834f1ac9 0x23f4428836f114e) (w 0x160c2c08cc8833f 0x29e42e7850f091a 0x18f439786f908a2 0x214464a87fe84cf))) (q (q (w 0x29c2170c8c91106 0x99c3c982e10332 0x23a445288331192 0xd441a989690c72) (w 0x220c67387dd1946 0x214447e836f051a 0x16842b38b7e84cf 0x100447c8ccb120e)) (q (w 0x99c28884f307da 0x339c368871b0fba 0xa341b789690ec6 0x23cc44188fd10a2) (w 0x161a133c0b1033e 0x6cc1348583145a 0x1ac0388b090e52 0x1ffc08b83771982)))) (q (q (q (w 0x23a4452883301ba 0x18e431e872f0146 0xd4c312868712d2 0xdbc4418ca306a2) (w 0x22e2035c851051a 0x13c41f684771596 0x1ac4648511092e 0x25a467386d10fba)) (q (w 0x220c428828d06de 0x23f40cf82670e0e 0x2eda035c0b111e6 0x39c45c80d306ea) (w 0x3312038c3710ffe 0x1e4c03d827703be 0x1c448e82830532 0x23cc475834b069e))) (q (q (w 0x1ac11a80b111fa 0xdc406e87fe80e3 0x28bc37487dc833f 0x1ee2133c8fd114e) (w 0x1ffc45c8ad5019a 0x99c46480dd01c2 0x1c4383819f0e0e 0xb4461940718162)) (q (w 0x3304214844d090a 0x2d1c55d83891506 0xd5427f8ce7021a 0x25a4377863d0d4e) (w 0x13ec399419f86d6 0x111452685cf09fa 0x20cc48e835306a2 0x1cbc37c88e9114a)))))))) (q (q (q (q (q (q (q (w 0xdac47e88f30c7a 0x2c446480711106 0x1e4c32e892484cf 0x67c3ee82670532) (w 0x23a445288331192 0x220c1b589690c72 0x99e05888fd00e2 0xbfc0738a990ffd)) (q (w 0x1f7427983ed1596 0x2c2a13bc4f91106 0x1b4467183bd12ae 0x1be4526848d12d2) (w 0xb861b588590c7a 0x173c20a85811615 0x354427943bb8b9a 0xa0c14c879300f6))) (q (q (w 0x123413b81490776 0x111442c8a4d09f2 0x18e4368826709b6 0x18f44b486f90e5e) (w 0x23f447988e9114a 0x1c4441836b00d6 0x111428f406b8162 0x9de28887dc84cf)) (q (w 0x2b2c52684dd095d 0x1be445c88c9077a 0x25a437186d10c7a 0x23cc038888306d6) (w 0x2cd21ddc0b111fa 0x32dc39f842905a2 0xdac1aa8ce70212 0xb4406587fe85a3)))) (q (q (q (w 0x338c1708a4d06ea 0x1be41dd84db10b2 0x229441988b90c7a 0xdac47e88f311d2) (w 0x1ac38380711106 0x1ac38380e10162 0xdc4567406b8162 0x41c05881350ffe)) (q (w 0x484492407180d6 0x20cc464819f0fba 0x25a431c88e9114a 0x1ffa168c88306d6) (w 0x18e4168813714fe 0xdac08388b912d2 0x39c3ff42d19106 0x220c1b58107159e))) (q (q (w 0x23f4035807105a2 0xdac55c40718162 0x1c4059870685a3 0x1c1a035c06b0162) (w 0x1c1a038c131026a 0x1e4c3ff80dd0cba 0x62c0c981830fba 0x285a035c0b100d6)) (q (w 0x1782058c36f04aa 0x320a0d3c1a70352 0xe6c0d7425588c6 0xb6411b834d0b5e) (w 0xa5618f829485c3 0x1d021ddc41b0805 0x27a46b2805d001e 0x2d846b2444f94aa))))) (q (q (q (q (w 0x147e0b68c048a33 0x17b2293c1af047d 0x1cc205dc0b90176 0x6443b64567893e) (w 0x62c6ac45878326 0x4ac50046e9826a 0x62c38247338c9e 0x1d0629f86408e7f)) (q (w 0x113a44bc1830fe9 0x119c359444f81ce 0xa041068d4e8d67 0x8d41a6490984fe) (w 0x28061fe84ee9247 0x285e1ce83990965 0x6d465880d30655 0x344c59c432b8372))) (q (q (w 0xe8c1cc8734945b 0x1d160d887450656 0x172a500ca0112ed 0x1d841654a2f851a) (w 0x29fe14182788597 0x1ed255dc5b50c89 0x2fd2562c78f031a 0x2c4256ac1ab036a)) (q (w 0xa645684b09826e 0x240450b8b7a95a3 0x4c409a87009623 0xe7400b8b66962f) (w 0x28f40b84b39873e 0x197e0b5865e9677 0x2d0e0bf81770edd 0x2d163f7881f0ff1)))) (q (q (q (w 0x2d860b5811709cd 0x1e325bdc18311a1 0x19ec4624bb78326 0x2f7e0c187ee97a3) (w 0x203a5bdcb7b0ff1 0x1eca602c09d02d6 0x3945ac4c098322 0x320e06a8d629867)) (q (w 0x15c2642c31716a9 0x23422b8c16b122a 0x6343c24915976e 0x2dc22c3c5870f56) (w 0x3542c34bb781ca 0x324e0c8881a990f 0xaa264acbdf1175 0x330622c82a9941a))) (q (q (w 0x1cb2664cb611689 0x2ffc2724ce38cba 0x2c0e0b58b0297ff 0x1ed2680c16b0a1d) (w 0x2eda684cac10ebe 0x2ede040865d12da 0x2312685c75f19f1 0x2d2c3eb4d13888a)) (q (w 0x345e0b5836b103e 0x346e06f80e716cd 0xdac3b186eb1a2d 0x34843fc4d1782d6) (w 0x1d8c3758c51013a 0x5ac1b589690c72 0x23e455987b298a3 0x25a440f899d11a2)))))) (q (q (q (q (q (w 0x2ebc5414ab382d6 0x2aca68fc16b1176 0x2ebc5604ab389f2 0x2b060b588bb0f52) (w 0x207c604cc0911a1 0x2ace27c8ac11566 0x2b064688d410f9d 0x25a4375899d1756)) (q (w 0x3540b5836b0ec6 0x34d65e888ba9a43 0x34860b5836b1a42 0xed43ec89070f9d) (w 0x116404e84b3021a 0x25a468b86eb0da2 0x5ac1f9836b0ec6 0x350606a8c089a2f))) (q (q (w 0x62c45d4d179a2e 0x348468b8d4f8f9a 0x35045264d1789f2 0x207c4ce88d111ea) (w 0x11640b584f912d2 0xdac28a85130552 0x2dde5bb8d1e9a43 0x13e469088bb01aa)) (q (w 0x2aca68bcd1706d6 0x346c22c836b01aa 0x2ace1968d170e9a 0x23443e78a970fe1) (w 0x31443b1864f0dd6 0x1fc2628c16b06d6 0x193e32787cf02ee 0x13e43278c511a69)))) (q (q (q (w 0x31460b58ab306d6 0x234462586cd0fe1 0x2d9c05a85ec8d9b 0x33261b58cc89a2f) (w 0x346e22c80db1a2d 0xaa406d874d1a2d 0x1b345d58cc908b2 0x1d8c4b486eb133a)) (q (w 0x347e0b5832d06d6 0x2ffe0b58b6117fd 0x144c28a84f91a3d 0x11644078bfe9a3f) (w 0x14541b584f90552 0x33ea154c16b0a26 0x1bac3668cc91a36 0x5ac196836b0ec6))) (q (q (w 0x13e468f82a90e9a 0x19ea154cc511566 0xaa445d88c517be 0x5ac1b584f91566) (w 0xdac40786cc8553 0x185c40046cd82d6 0x234c48b8756901f 0xdac1c4838d06a2)) (q (w 0x2ace46b88191196 0x1d3c55980e713a1 0x203c312863d0d5e 0x5ac154836b0ba2) (w 0x2acc55c87f09567 0x145a559c16b06d6 0x20042a38427161e 0x2ace55988ba9573))))) (q (q (q (q (w 0x2cca5efca4d0fb1 0x3545d54b338752 0x13e44b4899d17ff 0x3146559836b02d6) (w 0x3464168c16b05a1 0x33260b5836b0a1e 0x5ac1b584f917a1 0x2acc62884f91992)) (q (w 0xdac56387ce9567 0x1cc422c8ac782d6 0xaa44078b3309f2 0x1b6c2178a0897a3) (w 0x217414689c503a6 0xcb45db80e7188e 0x5ac1b587650e1e 0xed434f8d16976f))) (q (q (w 0x11643d584b301b6 0x2edc3f88b6102f6 0x234c48b89b30f0a 0x1d9439786ef0e1e) (w 0x203c467863d12d2 0xdac27c8bd111ae 0x2acc0b982a9065a 0x173a34fc8bb02d6)) (q (w 0x15fc2628aab12a6 0x1f5428e84450ebe 0x1f743e887c70fb2 0x1be439786ef1696) (w 0x5ac1b5863d12d2 0x26ce0c587cc92a7 0x126428b840712a6 0x203c599873108b2)))) (q (q (q (w 0xaa4559859709f2 0xa341c347318d3e 0x321c32e8b7892a7 0x2acc34f87310322) (w 0x354c06c894a8e63 0x173c141828d188e 0x346431e857f0e5e 0x33c0c187ff0ff6)) (q (w 0x1cc44bd8cfb13be 0x1a7c196880f06d6 0xaa60b582a91566 0x1a7e5068a9311bd) (w 0x13e43b186eb1581 0x1f62398c16b06d6 0x5ac541875f0316 0xdac27c8731141b))) (q (q (w 0x10a2398c2a9096a 0xd5422c8951154e 0x234c56388cf021a 0x5ac1b588d70f9e) (w 0x13e43988ab9141a 0x10a615484b506d6 0xe2418980db10b5 0xd5429b87030d5e)) (q (w 0x232445d87cd0316 0x13e459984d90852 0xaa424f84b506d6 0x20e442e442982d6) (w 0x17bc2f580e70542 0x1b3440f894308b2 0x5ac468836b09f2 0x1b3646b87ab0642))))))) (q (q (q (q (q (q (w 0x1b345f48d15119d 0x2be449a87ab0642 0xdac46688d711a6 0x10a428a82a9096a) (w 0x24d468546cd82d6 0x5ac25a869f1506 0x5ac25a8d088e63 0x24d43af88e292a3)) (q (w 0x13e436684b512a2 0x10a428a82a906d6 0x22ec49a8b768d9b 0x10a428a86cd117e) (w 0xaa6154836b09f2 0xe32214c9fd188d 0x184c2f346cd8082 0xaa44a8c39f073a))) (q (q (w 0x24760b5891c8553 0x1efa4fec36f18b9 0x264a549c2bb0456 0x2b8c59f4993888e) (w 0x1a0e0b58682954f 0xd224c9c16b1325 0x104a549c34b1526 0x261c11f441383da)) (q (w 0x11b6262846c847f 0x2c9c02c81270359 0x320c3f34ab392c6 0x2342560c8750306) (w 0x49c0d84ac7903e 0x2d2e32e879a967f 0x15ea4c2c3cb1309 0xd1a5b0c3cb03da)))) (q (q (q (w 0x2a9c4c38127035a 0x4ac59f4aa795c6 0x2ace0748ab2967f 0x264a5bbc28d0dfd) (w 0x8d40d649938302 0x21d46b18026976f 0x159e24c8566804f 0xe24141834f166d)) (q (w 0x5ac1898a7b17a3 0x109c20d89ea988f 0x20a61898828884f 0x128e24c84a318d1) (w 0x5c40d681551829 0x219a0aac12301ca 0x22c2628c8ef03a6 0x343262ec1910622))) (q (q (w 0x10f42364c838472 0x1f9c0c185390a6e 0x147404e80ab01aa 0x25a401386f90dde) (w 0x1294441881f0c7a 0x21f443a887709f2 0x21cc2e8816b12ea 0x1abc65c40278552)) (q (w 0xa4c14b84c50992 0x293437f87510e06 0x13e4203887f0afe 0x220c43688771012) (w 0x21ec43a87c50316 0x11b60b582a91572 0x11b43a8c5670a2d 0x25d40138b331572))))) (q (q (q (q (w 0xaa444188530626 0x307c16f835a88db 0xa5c357892b0712 0x1bfc38186fb0526) (w 0x2b0443f857f149a 0x202427c880f10f6 0x25d443a802710ee 0xaa444188530626)) (q (w 0x22fa013c46d0292 0x26e4583446d8d3e 0x1a6452c469f82d6 0x207c22c86250bda) (w 0x2ffa4bac16b09f2 0x317c31e88d30df2 0x85c320463d82d6 0x1abc38f853d188e))) (q (q (w 0x116431287670bce 0x1cb24dcc16b103e 0xa6450c878d0826 0x1c0c357838d0506) (w 0x26e447a88d1149a 0x430d861312de 0x5ac18984f90c7a 0x41c66b86788c7b)) (q (w 0x11643b186eb013a 0x19e60b584f9103e 0x19e43eb818b11a1 0x143a31ec3130c7a) (w 0x23f446b84450316 0x2dc23c6c16b0fba 0x28643c18bb90826 0x186c4b782830532)))) (q (q (q (w 0x1c0c42086af071a 0x11140c585391162 0x18f43e688c51176 0x5ac27c878d0626) (w 0x25fc3f8463d804e 0x1e360b587cf11a2 0x111468c8a970fb1 0x5ac3b1850f0dd6)) (q (w 0x23d408582668a1f 0x1e3428787d70ff2 0x4740b242678c9e 0x1bf415981071312) (w 0x8d434481ad0146 0x1e0c59b862d0826 0xa4c14b834f06ae 0xe341c482830532))) (q (q (w 0x1c0c35789590d32 0xc4c4588a4d1082 0x23243f788c51176 0x174445e88150f9a) (w 0x18f4133816b0c9e 0xace01382a909f2 0x62c287c67b10cd 0xacc31ec7c310ba)) (q (w 0x2ad2159c16b09f2 0x5ac40f8a8308b2 0x1a9c34782fa8d13 0x1a3e18981d3071a) (w 0x1bae33c80d51455 0x34523c1c18b0fad 0x234c5638459156a 0x5ac46b88cf13a2)))))) (q (q (q (q (q (w 0x24e406a87b28f1b 0x23b447a8313088a 0x99c3c6868911f2 0x1314444426782d6) (w 0xe2430783570992 0xa4c14b86af1256 0x293437f87030df6 0x231445d857f0626)) (q (w 0x99c3e688c91182 0x1bac3c1878c84cf 0x99c6a7864f09f2 0x2c3c28b84071666) (w 0x13e401382b30e9a 0x99e0b584f90c7a 0x1be458180d509b1 0x99a159c3f3149a))) (q (q (w 0x15fc4144267977e 0x1eec0c487708c7b 0xd5c2628ce88d13 0x1bec1c485370a3a) (w 0xbea375c16b0d52 0xa2414286eb0c6a 0x234c18981d30d1e 0x13e447e87d911de)) (q (w 0x74c414468f880e 0x259446789170d52 0x1ffa375c3131162 0x22c451580d50d26) (w 0x13e434786eb11ae 0x15fc5bb468f82d6 0x1a4e42e886310ce 0xe32347c68f10d6)))) (q (q (q (w 0x62c46946ff97a2 0x3543d547838fb2 0x1a3a3c6c7cf030a 0x3443ca468f89f2) (w 0x1e3462e81ad0316 0x193c3c180df003e 0x109c00084f90d1e 0x145c20d85ad0476)) (q (w 0x185c55c8b330ace 0x106e0b5802704ce 0x106c49b84270ea1 0x9c1338ab91666) (w 0x235c62f88d284cf 0x1cc457f441b82d6 0x22c446288f5103e 0x19ec47e45678626))) (q (q (w 0x234220dc41b0ace 0x348c2b3c8bb12ea 0x5ac3a684f91456 0x23144ba88f48cf7) (w 0x1d3427c83130dd6 0x1fec0e9869e8d1f 0x13e418986eb11de 0x293403b89dc8d3f)) (q (w 0x235c62b87ff051a 0x1a7c34946eb91fa 0x19e446846938dd6 0x135466046799176) (w 0x19e40c18cfb168a 0x19e601384f90626 0x1a7e46b81830ffd 0x1cc642e81830fc9))))) (q (q (q (q (w 0xa3403b863d0d01 0x233c46987f103a6 0x54c04c829e8c7b 0x2a4c140825302a2) (w 0x164c1f5802917b6 0x2a9c0f689851516 0x54420d800082a3 0x13e42368af9078e)) (q (w 0x185c40083650a2a 0x143c42e415182d6 0x99c01384f902a2 0x1a3c375415182d6) (w 0x35406c8aa70002 0x99c1b281510cf6 0x54e0b584f9004e 0x54c42d881f10c9))) (q (q (w 0x13e43a685e708b2 0x5520a9c1510c26 0x43498b5702da 0x2ba420185ad13d6) (w 0x145427c815102a6 0x185c133802706ca 0x19e457c415182d6 0x145427c880108da)) (q (w 0x1cc434f86170a26 0x9c1b2817316ae 0x2d120a9c26702a2 0x179c2b384590306) (w 0x1a7c18984f90e9a 0x364067894a82ab 0x27ac000863d19f6 0x54c0aa8ae90806)))) (q (q (q (w 0x5cc5ab869f0e62 0x145430b861302a2 0x5ac133802706ca 0x27540728aa682a3) (w 0x99c1b28151126e 0x5ac5424027804e 0x54e5f287f882a3 0x21f4632897f0fcd)) (q (w 0x2c0a0aac16b0f8a 0x293415986f9093e 0x2ccc0c5815510fe 0xfcc27c87c510ea) (w 0x556154887d10e6 0x1be429c80db1ac5 0x5b60b584451606 0x24e4458842910f5))) (q (q (w 0xfa41ef87a10642 0x21fc222816d09aa 0x55457c88751582 0x21cc441887d07e6) (w 0x9c15484f910f2 0x1644b1415582d6 0x343439b416d964e 0xb0430d861313b6)) (q (w 0x1aa0aac02702aa 0x9c43a880f01d2 0x94e0b582a902aa 0xa3403b834f131d) (w 0xe9c46987f102da 0x27ec07080e900d6 0x193c0b580e7140a 0x2ae428b842701ce))))))))) (q (q (q (q (q (q (q (q (w 0x9c12981550946 0x5541b28ab282ab 0x9e4a8802704a6 0x2e220aacb430d11) (w 0x3840d6425382d6 0x5ac0b1426781d2 0x59e0b5816682c7 0x14ea154c16b0951)) (q (w 0x5ac29b42b382d6 0x5960b58164874f 0x13a20b4c16b02d1 0x5ac27343e982d6) (w 0x109e0b584e48837 0x14d2214c16b0a71 0x5ac256446d82d6 0x128e0b584ae893f))) (q (q (w 0x13aa254c16b0955 0x5ac4c144ab82d6 0x10d60b58434895b 0x10ca21bc16b086d) (w 0x5ac21c443382d6 0x12be0b5898e8873 0x2a0a272c16b1421 0x5ac53c44e782d6)) (q (w 0x13ae0b58a9889d3 0x2ada287c16b1071 0x5ac4a1451382d6 0x145e0b586248a2b) (w 0x1d8a29ac16b0ec9 0x5ac4b4453782d6 0x14ee0b587668a73 0xcf22b3c16b14ad)))) (q (q (q (w 0x5ac567433d82d6 0x16b60b589568b27 0x32622f3c16b0d89 0x5ac01a461382d6) (w 0x60b58000806b 0x251a30dc16b14a1 0x5ac12c462582d6 0x18f60b58ad884b3)) (q (w 0x2cb212bc16b04ad 0x5ac0ba467982d6 0x19ee0b58c5482eb 0x293a340c16b14f5) (w 0x5ac5a3468982d6 0x1a4e0b58c908d1f 0x2712362c16b16fd 0x5ac57646eb82d6))) (q (q (w 0x4760b5811c8ea3 0x32722d1c16b0b45 0x5ac5d5476382d6 0x1d9e0b58ce68ecb) (w 0x328a3c6c16b18bd 0x5ac66947bb82d6 0x203e0b58d069003 0x148a40ac16b1a29)) (q (w 0x5ac696452382d6 0x20e60b58a1e903f 0x2c2035c16b00d5 0x5ac0a640b182d6) (w 0x21660b58858829b 0x1b6a444c16b1679 0x5ac58346db82d6 0x5ae0b5819e9163))))) (q (q (q (q (w 0xafc18286cb035d 0x1b2e65e8538833f 0x34c249cc27d0001 0x1b8c24f4943873e) (w 0x254613f8000928f 0x29524abc3bd0945 0xac0f94145828a 0xfcc50a88b28057)) (q (w 0x25a603381669167 0x173c2e6824f0119 0x25d6030815892df 0x131e26384cb0d79) (w 0x19ea265c3b5086d 0xaca4bfc3f30442 0x32040004983933e 0x27f41c483090506))) (q (q (w 0x8b42a649858716 0xa6c20982791716 0x10a420a85cc9313 0x112e22586f90e5e) (w 0x263e21e84fd0851 0x5924cfcaf902bd 0x3c07649b98212 0x111415940ed800e)) (q (w 0x195437c82b2938b 0x9a24eac8b1088a 0x25640b349db83f2 0x27ce4f9842893bb) (w 0x772046c2010119 0x2940b149db93b6 0xd441c340a581f2 0x87c31781b30616)))) (q (q (q (w 0x9ac0e581d10432 0xdb4357868704da 0x1f403c86f693f7 0x28462008694940b) (w 0x32c068865d0ded 0x1edc3ed8791142b 0x6440c581930ffa 0x26742364a198306)) (q (w 0x1bda50fc4bd0a72 0x29460688a4f8196 0x41252bc07702d1 0x14e252cc159121a) (w 0xda53cc1690c72 0x3c5f94037826a 0x2a0e6358bb294f7 0x292250cca1911a9))) (q (q (w 0x11144c14a85846e 0xdbc3dd498392ca 0x2a5e141891c8f77 0x359a54cc2210679) (w 0x6643ed4ab3869e 0x2ade09d8bce956b 0x8d45d08a490021 0x2b060f5857a9573)) (q (w 0x542563c1c916d5 0x118c2554acf88c6 0x2ba629f88f895b3 0x2bb6369895902c9) (w 0x2e008800b1819 0xcea57fc2af10fd 0x221a19dc24f048e 0xa443194b03942e)))))) (q (q (q (q (q (w 0x2bb657684348523 0x106a583c1351989 0x118c251441b88c6 0x21d43f087ce965b) (w 0x24de49b80009667 0x2cf62d4841916a5 0x15c25a1c4f90851 0x8dc37f457182f6)) (q (w 0x2d1e509853a968b 0x26025abc4c30951 0x260629d8c7d1426 0x2dae063836705e1) (w 0x15d25bbc22d193d 0x31f25bfc1c90a7a 0x22cc21a4b89851a 0x177e2ef85369167))) (q (q (w 0x12ac0b484310945 0x2ece56d85169757 0x58a537ca6f0a75 0x171c15949139226) (w 0x1a9c37c860f071a 0x171e32c86551256 0x14ea5e7c07702c9 0x132c2bc4bd18e3e)) (q (w 0x9f401582788997 0x2f9622884288057 0x2fce28b869905f5 0x16422c6c1ff0b19) (w 0x1b4429c459185ea 0x29be1f98a6e97ff 0x2194606c4630f91 0x30343fe4c1f90b6)))) (q (q (q (w 0x2472606c7ef0ff2 0x12ec35e4c4782e6 0x29044314c55896e 0x2ffc3ba4a4190d6) (w 0x110c21f86bc8eeb 0xa0452481f298bb 0x6241aa891c98bf 0x251e4a385389903)) (q (w 0x2544cf4c91877a 0xb745134095807a 0x3e40fe801d0492 0x59c07d838d014a) (w 0x29654a82a8803b 0x7f62a281d50add 0xb762778be309e1 0x58463281770fc1))) (q (q (w 0x49c0958700933f 0x2e4c12d8ce4944f 0x3392175c2eb04f2 0xe22193c325064e) (w 0x18e4353801d803a 0x31ac2c980430c92 0x31940bd84e50a72 0x2384415889d0ff6)) (q (w 0x1c0458b89228c93 0x1f8a64cc0dd01c6 0xd3c56f4c9d841a 0x1941338d4d02ce) (w 0x227c4848b9317b6 0x5ec632830911c6 0x1ed41068c990ff6 0x33941818301193a))))) (q (q (q (q (w 0x1ec14f4adf864e 0x8d45c9c7e30502 0x130c3244c9d837a 0x2e441338ccd116a) (w 0x227c47e8adf193a 0xc9c3da83030612 0x8ac175834695bf 0xbae181830115be)) (q (w 0x244c1c54adf860e 0x2b941418c6502ee 0x41c3fd834f113e 0x2b7c0f48a270fb2) (w 0x244e4a48c99069a 0x1e3c3fd817f095d 0x19403d82830106 0xc141408279033e))) (q (q (w 0x12be44f834f1226 0xc141408053033d 0x12bc1a3834b033f 0xc8432444af913e) (w 0x19263da88b50986 0xc1c5ac80d701d2 0x227c11a8ccd11fa 0x1922175c4af05d6)) (q (w 0x7a438080cd01c2 0x8d466688fd05d6 0x1c02175c4af113e 0x14da257c0e101d2) (w 0x2f442d0464998ca 0x252618988829227 0x1f72513cc6518f9 0x45c43f4adf82ee)))) (q (q (q (w 0xc4c4b24b91918a 0x1eaa5e8c86911fe 0x2e744e84c998196 0x27b25cec8d70642) (w 0x2b6a4f6cc6501ba 0xd241a78517173a 0x27b64f680b50166 0x1f3c32781851931)) (q (w 0x21d41a489ed134e 0x21124d3c0b50166 0x145a422c0370476 0xabc19e470d8e1a) (w 0x128c242846e93db 0x1e043504adb893e 0x1a8651285930a1e 0xd4c187806d00e6))) (q (q (w 0x1a9c1c5838d09ca 0xdec245478198d6 0x106620c841e86f7 0x271220fc5111851) (w 0xd946824b9d8f12 0x322606b8c889853 0x55a5f8c05717e1 0xd944184c99824e)) (q (w 0x327603b84389063 0x2bba64fc0770001 0xa344a84aef87da 0x157431049518506) (w 0xfcc4894ca38abe 0x1eac0bd87f09973 0x282c4674cbd99f6 0x139c31184a89417))))))) (q (q (q (q (q (q (w 0x2cb2311c5351376 0xdbc5a64b2d877a 0x14e25a6cca11966 0x349c4694cb386de) (w 0x8d404182809983 0x334e27f8d009993 0x27de45889f71939 0x234a44bc8971199)) (q (w 0x25ea518cc2d1462 0x16aa66bc173012e 0xf5c0464ce7846e 0x288c2c94d058b96) (w 0xdec53c4a2389ca 0x12fc24f4a7982c2 0x294c0ef82409a0f 0x34264dd85348483))) (q (q (w 0x2a02685c10702b1 0x34560d681b1073a 0x1daa68bc963182a 0x7045cb4d1b8682) (w 0x347e25e893a972f 0xaca690c4bd074d 0x10f42144d23897a 0x188420e85be9a4f)) (q (w 0x13c4279822b0bca 0x58a20ec34b0692 0x5b468b45bf8b8e 0x345e4a7864e8b8f) (w 0x1b1a202c0610809 0x3c4da46c786ca 0x337606b8cdc936b 0x22c2696c1351ab1)))) (q (q (q (w 0x4c53d48b186fa 0xde61bc895e94f7 0x2d224afc36b1371 0xdb42b849b9942e) (w 0x2ade0078ab68ae3 0x356a3f0c36b0fc1 0xdac3b34b4986de 0x25fe1b5897e8ecf)) (q (w 0x8a2005c1c70015 0xdac64041c7834a 0x16362a9858c8453 0x2f0a0cfc343033d) (w 0x4d42274bc38026 0x2ae609a8ab8889f 0x2112359c3950d65 0xdc44ee4845801e))) (q (q (w 0x5ae0c5816a86e3 0x27524eec00f1785 0x20c55c437d86fa 0x247e48f816493ab) (w 0x15e2057c0af01e1 0x49462d4ab98426 0xd8c1af8c169787 0x34c609e89229903)) (q (w 0x10d269ac3130fc9 0x841324d4195ee 0x319c5ae83570086 0x1a641c485250ea6) (w 0x319a010c6af12b2 0xa0c4e44265823a 0x12ac2ec86409393 0x35362f785148bb3))))) (q (q (q (q (w 0x22cc21b8d371151 0x34de63586f89167 0x2eca6a7cd6310e9 0x34dc3b24d518622) (w 0x50c026815e9a6f 0xc84441404d828e 0xd9455341438f42 0x12841078944954f)) (q (w 0x1f2608b87c88943 0xaa6acc4ff0069 0xb142f6402b845a 0x14c0a3422d88f2) (w 0x240078086828f 0x6042238d009ab7 0x5cc0ae864e8303 0x358614c89809abb))) (q (q (w 0x234c46b891716a1 0x359669a87fe96a3 0x23f24a4c94910a5 0x23f26b3c8670626) (w 0x18e45e74d6990b2 0x8843204bcf8a72 0x35b63f787e70466 0x1dc63fd82990ee1)) (q (w 0x2c526b7c2991239 0x279e0ef89e7041a 0x8ce3f78cb90465 0x1c8632087210871) (w 0x56a65cc0770ff5 0xef4154404d809a 0x1be44f884329ae3 0x1f3c0c4878493e3)))) (q (q (q (w 0x10040fb418999b2 0x3366222887e83ef 0x2d6405981b10bd9 0x11d455f840109e2) (w 0xe4c2f34abf9a86 0x2e4a2f3c4330816 0x90c0e34b938472 0x35ce19c83370092)) (q (w 0x39c3cb83210ffd 0x39c61c4d7581b6 0x3061ea80c09873 0x12d425e8c2505fd) (w 0xa6c14e8b8287ab 0x2f541b28c149aef 0x2f560de8d770c9e 0xa026bcc48b14dd))) (q (q (w 0x35e43fc4d7b83da 0x32660628c989af3 0x12d406b8d650a29 0x122c17881050bde) (w 0x200c0e742f18ffe 0x2fd42da87f706b6 0x1fcc3ef854d1af2 0x200e3ff87f90ff6)) (q (w 0x2a4429e82330e99 0x253435383871006 0xc943f2853b18d6 0x85c13882f10612) (w 0xb3c196848b068e 0x143a119c7ef0506 0xa8415a87e51aca 0x49c361823304e3)))))) (q (q (q (q (q (w 0x2b8c0a4848b025e 0x30d2119cce1018e 0x8ce245823304e2 0x268c361802f0d45) (w 0x8cc196826112e2 0x2b8c3f587f5012a 0x2fda04ac0c719c2 0x338404a8ae30572)) (q (w 0x1fc01c8b28812b 0x35dc5c18c430d86 0x193c6708ae3012a 0x2560b98cbd17aa) (w 0x1c42119c0b50599 0x28fc47c4271877a 0x2fb447c42b590ca 0x160c2c08833114a))) (q (q (w 0x173c2e685530afe 0xb361f984348573 0x216a178c63902d1 0x2ae458a4325998e) (w 0xefc56d471183ca 0x31941788cb28feb 0xa342e6480380ee 0x22a466d88c092e3)) (q (w 0x235a454c8c91186 0x3041d348c39ad2 0x1be44cd83890852 0x195c32a86510d4e) (w 0x235a060c35506d6 0xd542d146518316 0x1e4a086c10d0caf 0x1e4a51fc8d70326)))) (q (q (q (w 0x16ba55cc7dd0332 0x8dc56dc39f0736 0x2ca61e886bc95c7 0x2f5628b86991761) (w 0x10442cd4bed86da 0xf642db44098812 0x2fa44dc84de97ef 0x2bea4dcc547078e)) (q (w 0x1eaa57dc7b91456 0x1f3a3cac7950316 0x14fc43d4cc7830a 0x2f044324ce190fa) (w 0x35a625e86249783 0x1a4a6bbc22106f1 0x1b4421c469387e6 0x35f668484a29af3))) (q (q (w 0xbea6bfc9870111 0x15ac2a2870b061a 0x145c34c853b129a 0x16a44b085ae861b) (w 0xc645f483b292c3 0x111c0c786248633 0x2d1e5a385ce831f 0x22f447285db1159)) (q (w 0x22222edc5570aa2 0x277c48b48ad8642 0x1a7c1468b470db6 0x1fec0c188d297d3) (w 0x8a25f4cbe91b03 0x2dc24d42298532 0x1e526c1c2c11502 0x3616327819101a6))))) (q (q (q (q (w 0x361e0c880cb0f29 0x193c0c880d10f29 0x64406a87949b13 0xa3449c4d8b8c9e) (w 0x296c3f149398506 0xe1c141828d0002 0x2c8c28b86af0d32 0x6f453343878f86)) (q (w 0x27540de8b0694cf 0x31945e587c50f82 0x36363e9836b06de 0x1c69680f713a9) (w 0x361448e4d8f846a 0x1ac0f587e30506 0x36343e78007070e 0x186402d834a9b0b))) (q (q (w 0x24a24f7c9ef0922 0x1eec494c64f0322 0x361400087cf070e 0x1cbc65d43879b1a) (w 0x12f41a9835118d6 0x2b243e587cd0f8a 0x193c0c48d8b1a52 0x1ef43e8878d02e6)) (q (w 0xe1c1a787dd0f8e 0x1f3c3e1828d06de 0x24a649487ce9593 0xdbc6c2c9810c49) (w 0x1f3c4948d91851a 0x1f3a564c7dd1592 0x31f2564cac9088a 0x363e3e98d8f0c9e)))) (q (q (q (w 0x1f2c3e684bd1975 0x6246c5872f1a52 0x1a0463581730c9e 0x363c3e2835306a2) (w 0x1f743e387bd0fa2 0x1f3c5918bcb0f86 0x1f2e1c38ac90f82 0xbfc6a184fd0f99)) (q (w 0x12f426484f90d7a 0x340459a87db098a 0x1741a88bed0c4a 0x1ec40889390f8a) (w 0xa0c14c83830ede 0x2c8c3e784450f96 0x1ef43e887c31796 0x1f041c387dd0f8e))) (q (q (w 0xa0c6c243879592 0x111403581eb0fc6 0x1f746c687cf1252 0xe1c56487c1000e) (w 0xbc39143878fb2 0x13b40f68a428e47 0x15d41098bf489db 0xfac10a85948edf)) (q (w 0xe341328524842b 0x99635789590d32 0x1c121f5c96d0e09 0x2eb417f80cf01b2) (w 0x1f3c3ee8387097a 0x37407187048f7b 0xe1c5e58c650f97 0x24a642c87d88f9b)))))))) (q (q (q (q (q (q (q (w 0x1c123e5c3870f95 0x1f645c48d891b0e 0x2c8c3e683870f9e 0x2041f54ac98f96) (w 0xe1c0b981891b12 0xe1e3e78ac90f82 0x1f3c1c388890fb1 0x2c8c3e687bd0fba)) (q (w 0x1ef449443878f96 0xe1c32787cf0f9a 0x308c30f834a870f 0xfae23a84f116ce) (w 0x1ef65ba84b116cd 0x1f2e090811f0e0d 0x28e44ea823501e9 0x2b040188b8a81eb))) (q (q (w 0x153407387cd83d6 0x256c04281ae9253 0xb6604482d914da 0x5c44eb80851015) (w 0x9cc2654ac981ba 0x1904413427380ca 0x235a265c1a50352 0x18a642e87ab0c52)) (q (w 0x9f25d6cc0511a1 0x3743834bcb8102 0x9e413e81e90106 0x332c3ff82170506) (w 0x32ee22388d6980b 0xa0c13c81c905f9 0xdac28b869910d6 0x85c5e54d859106)))) (q (q (q (w 0xdac6234bcb8ffe 0x1e4c5e582830c06 0x1ffc4418333020e 0x64c46b4bcb9996) (w 0x1ee2623c36b123a 0x1c1c48e818d0196 0x36126c3c0850106 0x85c5e58c47180a)) (q (w 0x220c19983351996 0x2f2e1b28962866b 0x1bda602c1350ded 0x311e072865d01be) (w 0x21a407188a30a31 0xc845fc451986da 0x21a411a8ccc97f3 0x31941b7836d109e))) (q (q (w 0xdac44088a3069a 0xdbc28c884e9b0b 0x14661b5888118ca 0x362604280830ded) (w 0x23c447f8bf90f6d 0x22dc6c489ff01a6 0xcfc43480e7057e 0xdbc28c836d109e)) (q (w 0x31946c2836b1102 0x21a407186f6857f 0x31941b681350262 0x23ec15f836b1102) (w 0x3446028170857f 0x1af228cc0cb140a 0x139c31284fb0882 0x14e44ce898f098e))))) (q (q (q (q (w 0xa2418e8c7c940b 0x213c5c488fa8513 0x23fa18eca19057e 0xc763db831d0642) (w 0x286442782bf14f9 0x3016088859294fb 0xfb427c89f30869 0x13ba4f9c4f709e2)) (q (w 0x19541f686f91686 0x27cc083816515da 0x2bb63dd88fa93e7 0x25c41ec82011575) (w 0x2aee29d8a13168e 0x29f43fe8a150639 0x3446948a4e942b 0x29f43fe831d0336))) (q (q (w 0x2864576884e949f 0x12341278bf695db 0x2f9427489710b9e 0x114414587030e72) (w 0x2d0e26488fe8e73 0x2354450824f0b6e 0x2f425fbc48d15da 0x1ff450c831d01a6)) (q (w 0x1ce4357884f14fa 0x2354450859711f6 0x293c3c88aed1432 0x123455d4739909e) (w 0x11442258be509d2 0x31ac37c80b10516 0xf643038ae689d3 0x13a447d4abb8402)))) (q (q (q (w 0x23dc57680b105ae 0x286452787910e72 0x239415f884f11aa 0x280a274c82f1142) (w 0xc740cd8a150a32 0xc765768a7d0ffa 0x23546888cab0599 0x14e4368831d118e)) (q (w 0x23dc15f84e9109e 0x1cbc5fb897089d3 0x11446358d010c4a 0x1e44274859711f6) (w 0x213c46a8a19063a 0x358447f431d857e 0x13a622882bf0c4a 0x146615f84cd1159))) (q (q (w 0x235415f84bd10b1 0x1ce647f88fb1432 0x354c20980cf0ded 0x21643c889810506) (w 0x22dc46a844509d2 0x23fc50c82bf0e72 0x2352274c8fb063a 0x13a43db8a190a32)) (q (w 0x1d5a274c8fb11fe 0x1466472882f06fe 0x173c18f841112b9 0xd4428c838d0b96) (w 0xafc472882f06a6 0xc7c4818880863f 0x165c18e88a30afe 0x1cbc3a788ff069e)))))) (q (q (q (q (q (w 0x286415f8c6b0d4e 0x13a42a588f111f6 0x65c5fe8a50863f 0x4c40444411863a) (w 0xc7445186f716b2 0x14640428bcc8a33 0x216447d4519863a 0x22dc30e8739857e)) (q (w 0x1d5e5288a1901ca 0x1e4427f8ab50c05 0x2adc273818f118e 0x4c406f88b70c3a) (w 0x14643db87570dee 0x286418e82bf14a2 0x228c47380f48a33 0x146409a8007063a))) (q (q (w 0x11144c088fe8a33 0x1e4440888fb0506 0x286415f87630e72 0x1ce618e85190ffa) (w 0x2d641a2834f0715 0x9f41408283005e 0x1394353810700ca 0xafc4518c6b0b26)) (q (w 0x17142cf4345863a 0x13e41f688fb1a02 0x42c4638a4509ee 0xd3c1b2891d0fb6) (w 0x14ec2c9871f1472 0x228c37b80b3016e 0x85c47b831d057e 0x14643fe8739068a)))) (q (q (q (w 0x293447d410b9432 0xafc63586f91432 0xe2c1a7841c8eaf 0x1a9c083875709f2) (w 0x1ff415f8c6b0b26 0x2f6c1418a190a32 0x2ed220ec31d0216 0x274c2a184410772)) (q (w 0x138431387091226 0x44427e809109f6 0x2394450882f118e 0xafc29c86d111ee) (w 0x13943ab8043083a 0xafc085801b0b26 0x1ff439c8345042e 0x256a048ca190a32))) (q (q (w 0x222085c02f0052 0x42c37b8b590166 0xc7445187390122 0x130c24f409191aa) (w 0x107626e8432868b 0x334a28cc4651755 0x311c45b47398316 0x18c230ec4110c3a)) (q (w 0xb340368073180a 0x2ed4594853b0d9e 0x23dc3abc53b0d9e 0x123447288a1105e) (w 0x1f6c30e87fd09fa 0xafc3128d0109fe 0xc7c2d147639432 0x85c11b8881022e))))) (q (q (q (q (w 0x1384294431f863a 0xc7c13e806502ca 0xc7430e87fd0ec6 0x14e431c853b0d9e) (w 0x340427f87db0c4a 0x308218fca19057e 0x133447f461d86ca 0x14ac3fe47638f6e)) (q (w 0x187444087630822 0x1f6c312831d1146 0x286415f8d0109fe 0x228441787568a57) (w 0x13f4312848d11ca 0x23dc50c82bf1a02 0xc7e18f87910a56 0xc7c3fe84110ec5))) (q (q (w 0x189468084ff0fb6 0x2aaa18fca19057e 0x16cc2d683f90ac6 0x220451187fc8823) (w 0x10444e9809101aa 0x2394450882f11e2 0x1c7c3678c6b0e5e 0x1324680848d0a76)) (q (w 0x13343db84bd116e 0x286415f862511fe 0x14a408e8bf28123 0x2864256853b0d9e) (w 0x47618982bf18d6 0x125c2798a7b0ded 0x82c434811d07da 0xc74451809117b6)))) (q (q (q (w 0x23dc2a68d0109f2 0xafc47f831f118e 0x13a447840919432 0x239445088ff008a) (w 0x165c15f8c6b0e5e 0x340424680911686 0x23ec50c82bf0c4a 0x1a0406d88688123)) (q (w 0x12f445b80910506 0xafc31284cd0f6e 0x1aa048c8ff1432 0x24208ec1e903d6) (w 0x8142bc40919a1e 0x7b435142bf841e 0x24604888d4863b 0x143a18fc25b1855))) (q (q (w 0x10462c98bb30662 0x9e4579831f068d 0x15f4139431f83d6 0x45c0b442739452) (w 0x13cc1f68a8e89d3 0x14ae4a7851108b2 0x1ad415584610bc1 0x1cac39287270c4e)) (q (w 0x9340ff85c30b72 0x1b141e980470046 0x145c3438beb04de 0x14dc39d853b129a) (w 0x11e29f8913081a 0x173a137cbff1769 0x10ca155c60b070a 0x128c25d8533178a))))))) (q (q (q (q (q (w 0x1b8c36883bd1922 0xefc21b44618a72 0x14bc2138a8900ea 0x109e25d8533096e) (w 0x158e27d84fd13a5 0x14cc50d807508c1 0x11b230ec5390da2 0x7f45e2441d883a)) (q (w 0x19b4216843907e6 0x110421e853113a6 0x1bbc4ce894d083a 0x118c1b78cb30a76) (w 0x11820fec3bd08b6 0x353c3cd836b0036 0x2ff43018123023e 0x33ec3ca87ad0f32))) (q (q (w 0x10760b985870f56 0x1e7465986d103f9 0x1eb43d18799083a 0x19745ad41fd8f56) (w 0x1a8e3d3842d81ca 0x161c67d879503fa 0x2de43d341fd8f56 0x33ec0b98bfd083a)) (q (w 0x1a8a20ec7950f56 0x10743ce8ca10c3a 0x1e543d6879903fa 0x7f62c387ab19f6) (w 0x1eac67d842d0f29 0xe0c2d1441d8b0e 0x1bc10f811b13f6 0x13f421e846c843f)))) (q (q (q (w 0x8fc4c389f488db 0x87c6b1812318b6 0x1eb43d1879904c2 0x87e67d81730f4a) (w 0x1e6c0178b8d08d5 0x180c0408123023e 0x11b454a821f0f3a 0xed41db83bf094e)) (q (w 0x33ec0b987ad0f32 0x118c048846508b2 0x14c402183e8843f 0xefe1fa84330872) (w 0x10f42998ad70149 0x2b72052c4330882 0xfcc3d98aeb0c22 0x87c1df80a507da))) (q (q (w 0x1b4437186ef01de 0x145c63585390df2 0x1eb43cc879f177e 0x11642c387ab0f2a) (w 0x118c04881fd0f62 0x2d2a052c41d0f4e 0x12a20fec0e301ba 0x1b4437186ef084e)) (q (w 0x1f43cd85390146 0x1e6421681710f4e 0x1e740fe8bbf0f5a 0x197467d81730c06) (w 0x12a43d3407d99f6 0x544371852f085a 0x33ec0fe8bbf0a72 0x7f4052807d020e))))) (q (q (q (w 0x161c3d58cfb0f2a 0x1e6c05b894e80fb 0x1f43d481251786 0x1e540b981fd01de) (w 0x10b42c387ab19f6 0x1eac2c38cfb0f2a 0x7f65b68090814b 0xabc4f68ad30bbd)) (q (w 0x122c31287f0843f 0x234c2bf8628877f 0x107646b89ad119e 0x2262213c5ed0121) (w 0x1cf46394441997e 0x122e03b84e888cb 0x89611283f70b41 0x9ca253c13713ad))) (q (w 0x59c32d8a130d9e 0xa0c03288fd0892 0x1ffc03d879302fe 0x5fc48e42738106) (w 0x1ec14184e98f26 0xd2c1a7828104f2 0x3dc4ea837b0ffe 0x14be53a886b11d6)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11677450286),(2,1825580289944514897476308764278790),(5,8412526041763293757582),(8,1026919682631073931),(10,1026919682631073939),(12,810742502202146832),(14,29233222134314316329596798736378567027281979711498),(15,12215115830),(16,589388002770738416113124974973249449615389),(19,133605495619799),(21,71032878224385271357874344),(25,8560329705972183711912),(26,4464548965583262547993),(27,1058448728715944075),(32,12215058489),(34,500915750973232424705161973518060919259202),(35,1282441229808002139230268479771888431241936930),(38,4462669911486872350414054800654482),(47,123615100291544634567647238),(53,126456119214177),(56,842260551895662712),(62,83568990887960),(68,1058448728716075162),(70,297137347494716231541116469282),(71,64986478135268016132923446),(72,1982578),(73,1441184319908610073),(74,6899870500373311791134),(78,1558304301117038618),(82,10200817688),(83,14905419600110645796898),(86,916177787583101432530488442964),(87,963870386419835014),(88,30789479956497),(93,133605830647955),(96,47688082829932397457917331615655370778),(97,986403780672577695),(118,117658348617867),(119,117659959230603),(122,564559297716255215792646348934),(123,102816485294234),(133,129205167054983),(134,50031738830877),(142,100617059360865),(153,128657558593683),(160,981871590655615111),(161,102264782405689),(162,986395533261389980),(163,8043618172539877081231),(166,69519986739721033346719776),(167,819754099772031033),(168,414381199000584218),(169,1053962170175938590),(170,86871888756769),(177,1288063580436160538),(178,10551816850933027127310),(179,1288063580436160526),(180,1288063580369010702),(181,279804675603064522010156875805),(182,1094478076094898315),(186,10551785325185745502233),(192,436899745550819345),(195,702645112270495777),(196,10470162465),(199,436897546527514641),(207,7158178974346952171675),(208,80273610948643),(211,203417369329699),(213,873790146729820294),(214,873792345753075846),(215,873796743799586950),(216,124804368777350),(217,14905419600110310195234),(218,873791246241448070),(219,873793445264703622),(220,873797843311214726),(227,262473513392659557448776220682),(231,13208413748962376736809),(236,10846928735012546469894),(237,10847144907794660253702),(238,3367551376800435427685103380448792050972033058),(248,819750800968704134),(249,1035927981128999046),(251,8966176086146227085451),(254,1017933926738837618),(261,1040455771757142191),(266,1908873),(271,544759810254353795049513738282),(273,2170465435547780508135207559380998),(274,1630361895557357579),(275,163425616307353245215308726278),(276,62126366629905),(278,1094498968694907027),(280,1094503914618151085),(281,133053390700723),(286,8707921672960638042284),(287,601709588411321238805166506118),(288,579424854020289055635369484460),(293,120409073991837),(296,284755528844466903997535723546),(297,36574286124867380446691360),(298,111829881547431942942285874),(299,53330005327897),(300,4243233078742872473638),(305,12282224726),(306,130869429986006400537722911),(307,968380584794873994),(311,481935193276989502),(312,3837386685925720252463),(313,69821997018355487220891710),(315,121510732693532),(317,792729752825872427),(324,279249018171949081),(327,963872585039945786),(328,123616354638624696366809105),(330,11806461176816637050897),(340,1540279456911474758),(341,931042135182645058132087799841),(345,1585320401054597152),(346,96722699465110240505495584),(348,7464506124238155085720052270759980),(350,5608467799828595417175),(351,127006882013353),(353,1094498968963309715),(355,837769598330101906),(356,1089971177462849682),(357,8929264587446643253417),(358,1504261105521393678),(360,50031738748959),(364,581890458266286577235151544474),(365,113652751966364216383438932),(366,66499000698567076326113426),(368,581900129672843494267743715462),(369,126034796609696959604080660),(371,103916131229862),(372,73450582456316567458594962),(373,102816619552880),(376,1932078327082991630),(383,1753174),(390,164715609238867092016240096428032042254370),(396,73450914551760238665105602),(398,8671010148973494280327),(399,69823841746828046554751146),(401,36269877760486248263516184),(402,8043618185727237677083),(403,833266547921461360),(404,118209916428351),(405,7158160946752088260742),(407,1914089222441812010),(410,8633913962000344662043),(411,1414163272303001642),(412,1414163272303001626),(413,1414190210337841178),(414,32438948806682),(418,1540297598853234713),(429,247606446115881701997610811420),(440,238046415151118),(441,10201276503),(442,14362542169),(443,10551947470165694996494),(444,11142297321521979711530),(445,10603716663),(446,4169401058203879604255),(451,1277980),(459,29922832695026112912244742),(464,14794739153262386675778),(467,1585320401323098144),(477,121510666264714),(479,711617125005131806),(482,12027736550504451858438),(484,5829855740962542395422),(486,1040455773099180175),(487,126457260597382),(490,8966103982366392066137),(496,1094502817254269129),(497,1094503917570941109),(499,13208337187767973240879),(500,1558296054712582170),(501,601707171482145318420981432466),(508,1630361895557636173),(509,36574175471422336863240230),(513,119860459298954),(514,8633995072431021236365),(516,1630361895557537869),(520,2287662008308016087071),(521,1040428282691068039),(523,1058449279075868826),(524,7564079388915934544008),(525,12765664863547799822362),(526,69519949927283933579821103),(527,120410080764061),(531,124258908258418),(532,1585320401323032608),(534,7932816110357723619352),(537,183623811153990),(538,183623811153934),(539,183623811121166),(540,183623408467982),(544,15570853990),(549,15200626076826045120544),(551,599229174639565999459586367622),(554,1712272),(555,13577348635934797389872),(559,7017998479299053705291418459914246),(560,2089335806503787954644974055989254),(562,573055446647536724749984978595671617896482),(565,8633913992245169733770),(566,1585320401255989325),(567,12470512453668838203410),(569,66195846712790655993757830),(574,981902380739747986),(575,1089988771796639890),(576,1089990970819895442),(577,1089990970954113170),(581,10551947471816774508575),(584,1094503917571096746),(587,120960977551507),(589,8966135553199758000274),(591,188022394642502),(592,1040455770481967273),(593,188022327492678),(595,986384536400289931),(596,188022394642514),(597,1558295504352788506),(598,1020099166546597742856253079584),(599,118209782038640),(611,123314123386405014953541657),(613,199027308847139),(616,2434136767347830231678982132613144),(619,14564376781),(623,127008761258150),(626,34087008198670),(627,436899747295903776),(628,5313202759272522711071),(629,1288061931168718877),(630,127008761045127),(634,118209782038558),(645,8412710713539151020189),(647,34088619008050),(649,544969643463688217),(650,544999332492329016),(651,3539006),(652,7018560560291902968508435598098451),(653,1540284404713799705),(654,1585333595798208585),(655,7158160955549188087946),(656,4243192539750364536882),(657,1504255606821888014),(658,10551929453568162258958),(659,579414578187675272742492520582),(660,1504264404458881038),(661,61484137579594074254026127533993844763),(663,601695382831887926519688945784),(666,3440702),(667,3407934),(668,3506238),(669,3473470),(672,194620672491619),(673,194621209362531),(674,194621209395299),(676,68613440138143526198296711),(677,16242229475),(678,16242262243),(689,117269494288334069109948482),(691,100957333674372041076719688),(694,1094502817254269082),(696,270246216292581401),(706,2454431560583041301546289728946210),(707,10201727009),(710,277330306866150144393750085666),(711,13282196222757367775272),(712,59822521210098784730594229708680224808),(713,34087008198682),(714,15638003880),(721,32989308600346),(722,15906463915),(726,183624683593798),(731,32947139713123221101887532),(732,1639371844329504812),(735,2454451365810428649105440345677850),(739,1094478076094898310),(746,100617126535303),(747,106696226868557072286023736),(748,7343088965789655503639749220188186),(749,1666464917665529957),(751,522480784197009458),(754,16443400371),(755,6774587281134563412350251209130054),(763,1675403390463148084),(764,112443752355270242096021554),(767,986391685037965471),(769,788217906391629969),(772,206716307021912),(777,3383355),(781,12323460930730765926414),(785,66194370657973198062600224),(786,436897547735777312),(787,14351864145614343323654),(789,14499438098204019736582),(790,14315123789751604543522),(791,14942159955973048975366),(792,15089733908562725388294),(793,15089887040847405711394),(794,3449143),(795,34155991687202664580775968),(796,3514655),(797,3547451),(798,522480785270915134),(799,66196437098682903925309578),(800,1630361895557619754),(801,1544801199621603384),(802,2028448957264014187371642338213922),(803,3449113),(804,3408030),(805,3547417),(806,1441182120080048145),(807,10604478497),(808,8053334045),(809,8523413693229625057414),(810,3383583),(811,32438411829274),(814,87421711687819),(815,819741997626818590),(818,14499591230488700059682),(819,14647165183078376472610),(820,14794739135668052885538),(821,14499591248083033849922),(822,3187043),(823,6899902026121131114550),(824,3186983),(827,247605539200129040543652315146),(828,32438814507037),(829,24181246789665060838260750),(830,986391134678106271),(831,3383599),(832,66524144861216),(833,2482238),(834,2744623),(835,3547439),(836,481918149437308975),(837,13208332681419566800943),(838,3187015),(839,3579078221850168524829),(840,120410080518298),(841,4243233078744281759786),(842,120410080534685),(844,3547447),(845,783706608773414958),(846,3383611),(847,10604183585),(848,1115127104774112050517557689388554705292050438),(850,80273610948709),(855,3547457),(856,3252597),(857,2332724718724998253256490438705158),(858,14647165200672710262850),(859,3285347),(860,121508585685146),(861,14942313105852063088706),(862,15052993570294320398402),(863,3318099),(865,711649014735487006),(866,279249568330498086),(867,120409074057373),(868,3813882065300745560858799776979027927192846367),(869,3357586662186302021646),(870,11806735945873339318304),(871,3481935),(872,3514703),(874,8670987648018593210506),(875,1035908187906162790),(877,4464621029225822404656),(878,2842967),(879,13208413754460270772294),(881,3514711),(884,6899798441129268748321),(885,463901001410535438),(886,2332742054721546701964535277076506),(887,3514715),(894,1094478076094660755),(895,792340264944765192415224463392),(896,80273610948720),(898,702641815480746012),(899,80273610948728),(902,34088551858214),(903,3449191),(904,8966158060200966676649),(905,990912328102273183),(908,3383659),(909,3416427),(910,100615985381462),(911,3481963),(912,32342381646398030214414350),(913,15503999111),(917,33853944681719847509622818),(918,1053922586415644778),(920,100066161770529),(921,6899793937529641377825),(922,1040456873416392902),(923,1099011914909311159),(924,436899197003218973),(925,3416435),(926,3449203),(927,5756041752418271895585),(928,13355960682153648021546),(929,100615985168408),(930,8523220008206595080326),(934,15705358563),(936,31133049948863736691679246),(937,10551929453568162258970),(938,8634121186418619629703),(940,396364600662482975),(941,7896044177063005339680),(942,122408203798455938494070850),(943,508960090381549630),(944,1040455771153162409),(946,1585350638228439072),(947,53330273763357),(948,12282175574),(949,66195846802871445708161179),(951,127008761127078),(952,86871082672158),(954,3948067152569081397310),(960,2028404387190879880142831814443039),(961,10469900321),(964,837753100084912186),(966,544997681010171936),(973,684627416971264024),(989,62126433886240),(990,4929197530297747504654026863165574),(991,1026919683100868776),(996,12765628834200420835359),(997,716158662817661048),(998,1040455773099319471),(1008,1441184320109936669),(1009,96768768655499),(1012,13577312604388730839117),(1018,103375628089504463476375559),(1024,517946946456313882),(1025,86864572964890),(1027,6715330999292930342966),(1029,837749804301860922),(1031,20106885910747251276235142890544152608),(1032,842269899086766219),(1033,963869287847886934),(1034,4464621029226359275576),(1035,981864992377716826),(1037,80273610948704),(1039,69520097474238018390523960),(1040,963870386017157263),(1042,34156139261155254525624352),(1044,127248408177052279909048358),(1046,133605830860978),(1048,102816283877533),(1050,2028456387322249135360833805762570),(1052,544992735422562360),(1054,1089975025887764626),(1058,73148682898672905106964619),(1061,8929066404872709161106),(1068,508960090112901152),(1080,117660227149882),(1092,36574175444400737421295648),(1099,15369224225),(1108,886435798775263908915116384346),(1112,157233317150751),(1113,100953940049995807582715918),(1121,65976603754528),(1152,1094495120471548102),(1154,11678122033),(1155,1504264404458881094),(1156,68915671633582329186009230),(1157,196819561537571),(1158,1026942225639678146),(1159,79172891189297),(1160,3383655),(1161,481939041164967978),(1162,128652524994593),(1163,126451421356128),(1164,126454038577241),(1165,69518842983037269615321177),(1166,34088887386144),(1167,18740564029505973734555662),(1168,10201464921),(1169,842270998598467723),(1170,10552519497145815859297),(1171,28723388447),(1172,8929278100994103042207),(1173,3449209),(1174,873801142785794205),(1175,7158165463547197513866),(1176,837722313356206107),(1177,1094503917638443206),(1178,8412692696941886718105),(1179,12215238702),(1180,765690009562366001),(1181,13872496542763753201752),(1182,29319698112933787565547546),(1183,601707171482019217629267410998),(1184,124806851977354),(1185,16376553667),(1186,1040428282691272873),(1187,48384350666814),(1188,102266795671609),(1189,5829828728713110102049),(1190,3481959),(1191,120410617389210),(1192,747675611052884017),(1193,11806425148020893351983),(1194,1026942225773822146),(1195,188023401275474),(1196,3547423),(1197,1058448728514674830),(1198,269902968788123804504984715298),(1199,10551803340134145040398),(1200,4766925866810822756533348409401358),(1201,1094478076094898346),(1202,1441214006924009504),(1203,981870488190722141),(1204,1288063580436160529),(1205,85769423659067),(1206,87971601735822),(1207,500915584819723041118006952914951292125218),(1208,1657386792527724591),(1209,15839617219),(1210,66496823744058005491163275),(1211,1053963273782313164),(1212,11142315338119512449038),(1213,10604380193),(1214,12483674175),(1215,32342123342433154566053902),(1216,36574175408367542355755040),(1217,4169401058204483706912),(1218,792351447766887042227961823264),(1219,8965991420966902775942),(1220,73148535446313658018480273),(1221,10551974489564368805902),(1222,1044962122311065775),(1223,1585320401255899168),(1224,102816283861146),(1225,436899746356125713),(1226,1058470171944280203),(1227,963850593868234838),(1228,810743601982406719),(1229,1441184870067208224),(1230,3514721),(1231,1441184320109928477),(1232,707150362641645626),(1233,103366643761299),(1234,3416379),(1235,9865789498),(1236,6862904954082770862138),(1237,3481903),(1238,1035927976296177703),(1239,1058472916629209118),(1240,14765744323),(1241,981870487184031777),(1242,16376553619),(1243,1292567181607190566),(1244,8966176092743297212554),(1245,3449175),(1246,3383639),(1247,120410617364555),(1248,2547999),(1249,819735405792378934),(1250,1585329197751664672),(1251,3247018815225808371782),(1252,96218407903247),(1253,129207784546474),(1254,117659958714422),(1255,3579064714900986708000),(1256,12214599737),(1258,8412557569709665673355),(1260,16309330098),(1261,3367551376800435435113348226649338853659590690),(1262,8966104026350548803723),(1263,1035914782559707169),(1264,9003105606939157643476),(1265,842273747042099354),(1266,842260551895662682),(1267,8966176068551893704873),(1268,986391685037899935),(1269,1062978718233223343),(1270,517946396431958042),(1271,8966176092741417910411),(1272,194069171617862),(1273,542281209391555000794339336206),(1274,1094503917571162290),(1275,2730433408970944413727),(1276,2941271),(1278,1441214007192444960),(1279,1040432130981970062),(1280,1053963273782313099),(1282,1010189298781438884200841478169),(1283,15503745190),(1284,13208413754460270542886),(1285,1053968764360220768),(1286,702614874358480958),(1287,767576023550124885944691998735),(1288,1058466319626903691),(1289,3481969),(1291,14497276099),(1293,1504258906229702670),(1294,6494024117452704669832),(1295,4464548965584940433470),(1296,102816753819802),(1298,2028404386284037923462673126735878),(1299,86865177083936),(1300,1657386792259026961),(1301,10201014327),(1302,127008761389254),(1303,1657386792527921199),(1304,1179729),(1305,837756402579406875),(1306,990912328639144095),(1307,11585073225236054728730),(1308,7158183480145334190214),(1309,129207784136843),(1310,129207784038539),(1311,9664659489),(1312,113647513365766309310562358),(1313,1040455770481934478),(1315,103915594293390),(1316,96218677321870),(1317,13355929156955450859567),(1318,1585329197751697440),(1321,8412526042313250930856),(1322,14698438810),(1323,1288063581442793498),(1324,310372248648528833011484091986929035346056),(1325,1396207697866981431),(1326,9664077871),(1327,1058466323049701515),(1328,1094495120404332698),(1329,1094477525197996179),(1330,120410617782426),(1331,12148154512),(1332,18777373921608059924081185396179214370),(1333,3023159),(1334,1058442130840871051),(1335,486447589735514154),(1336,720663361889640587),(1337,129207784399021),(1338,1094477526070542490),(1339,711653962940539014),(1340,30238650351630),(1341,96768768565387),(1343,96218677297201),(1344,1094498968359362743),(1345,34088887451696),(1346,1058448728514699406),(1347,12507189738243388162054),(1349,127007620407462),(1350,4243215057748501389374),(1352,133605830910133),(1353,73450656103665879947215002),(1354,2028466291749516060052333485178886),(1355,97310940299296),(1356,481917599077490714),(1357,716158662280880270),(1358,1693419987324829721),(1359,129207784661197),(1360,1657386792527863856),(1361,986376289995956366),(1362,8929066404873044705419),(1363,8965991420966634496134),(1364,3579064711052293357600),(1365,1657386792527921249),(1366,1094495670428459155),(1367,8966176068551893532811),(1368,1585333595798052896),(1369,134155183431741),(1371,128657558823059),(1372,725166959234351120),(1373,277330306792439746886575341625),(1374,14362935495),(1375,73450914502215694894686402),(1376,1040455772025577647),(1377,36271648796553706417479720),(1378,83572548304929),(1379,788223402808057895),(1380,56221802908629140711358522),(1381,12322934004627232448586),(1382,10551816850933027127313),(1383,4243165518152533000218),(1384,202317723697169),(1386,8523413682232025497734),(1388,12765664862997775466522),(1389,15772180650),(1390,1099011915513651410),(1391,85769960300575),(1392,824254399991857198),(1393,129205704024239),(1394,7158129430352400441490),(1396,1053908291220725859),(1397,1094504467595583690),(1399,120402764980251),(1400,120960976511003),(1401,1040432681274720431),(1402,8929264583050610270409),(1403,120960977158219),(1404,1026942224498704541),(1405,96719673919854027439833143),(1406,73148646149317537614151818),(1407,837732760126152755),(1408,1540294300586934359),(1409,14497112150),(1410,8929206035155875692742),(1411,8412557571358463352971),(1412,1058466873409265803),(1413,247616118703174372530829410332),(1414,1657386792527863855),(1415,133605831139541),(1416,601708682971479263127449272524),(1417,1058466873409249419),(1418,1094477526137757862),(1419,842260551895662704),(1420,14161338506),(1421,87971601793039),(1422,111229698818183583327068231),(1423,1094495670428213395),(1424,8929070911221921120426),(1425,100066027577372),(1426,109411734719749163661615131),(1427,1094478076094898330),(1429,1040450824424702118),(1430,1540294301392265303),(1431,96218677100583),(1432,1062970472500002995),(1433,96720928460580076518834208),(1434,15089945614031377539106),(1435,7158183480145401471146),(1436,133603750527158),(1437,8670987616130876784779),(1438,1062978719844090065),(1439,1022419930287661190),(1440,12323339334091656667223),(1442,792352656692724705340506439712),(1443,508963937866727472),(1444,1360149213027319846),(1446,963865987970179135),(1447,8966176092744169619654),(1448,1693479915943264352),(1449,1062978719844090060),(1450,571996609764109550678333390903),(1451,1540297598853333017),(1452,106664641511558),(1454,1396146674501828639),(1455,100062068351030),(1456,1040455773166362759),(1457,12416393279),(1458,57128644878783260614418486),(1459,8966135548799832473746),(1460,8633913992245169840270),(1461,9002839869819446337689),(1463,837756402579759239),(1464,7158124910807975280774),(1465,981902926938194010),(1466,8523413684433464967302),(1467,1058442131310518414),(1468,118208171425816),(1469,128653464518689),(1470,1612345298024849446),(1471,127558851780647),(1472,11437499272096421175334),(1473,810742502202261534),(1474,851276548451590279),(1475,7158151948349799022735),(1476,508940846511808544),(1477,1040455773099180166),(1479,1094503917638443174),(1480,981886980864598043),(1481,8670757939147554734219),(1482,127004733890631),(1483,1089973926376087722),(1484,995415378779332754),(1485,1053962723422060682),(1486,106392334999492059604664352),(1487,129207784300717),(1488,842269349196808334),(1489,10403045406),(1490,601707774764319385980985639051),(1491,824254950485901447),(1492,716157561896435770),(1494,8633508622643940016154),(1495,981868288160776281),(1496,1396179110363332663),(1497,34088887451680),(1498,1504261105521393734),(1499,7158178969948368552070),(1500,788217355763310608),(1501,8634062633022300250250),(1502,8080642281020750913695),(1504,8634112154473641828406),(1507,127006881923171),(1508,819754099772031039),(1509,1094477526070542493),(1511,279249017567961114),(1513,792729753027223687),(1514,517948045967949879),(1515,6457072074813548388382),(1516,788223404620783751),(1517,11812593799),(1518,129758144512139),(1519,12987210442765882359836),(1520,481935193276923918),(1521,7490215850328657715346),(1523,13355929156955920621615),(1524,8486213886632144527393),(1525,13208386729564038815782),(1526,63225878478903),(1527,1058442681200525451),(1528,119860794843279),(1530,127008760987814),(1532,4464621029226292174873),(1533,720663362090942603),(1534,788217906391654539),(1535,2744382),(1536,127558851551271),(1537,58639691477383589835980938),(1538,409861653098913811),(1539,74055672636498179599646886),(1540,128653061865505),(1541,1053968764226060393),(1542,856727655831627933377357922330),(1543,98967590600824),(1544,981871590655615114),(1545,819742004003143814),(1546,12617998483),(1547,124806650757288),(1548,8412557571359201657000),(1549,1026919682631073959),(1550,65893947393870761792094364),(1551,856725237389530740534217719834),(1552,8670843516337842946223),(1553,1099011914909573335),(1554,1094495120471548039),(1555,1932106369059225632),(1556,102815747006621),(1557,8375664084311025746090),(1558,9664471121),(1559,86867861430287),(1560,1094477526137757831),(1561,968380584526340234),(1562,102816485359770),(1563,8670987630975357599883),(1564,118209781153816),(1565,409868252719071246),(1566,1094495120404078731),(1567,100615985381400),(1568,810742502202212376),(1569,846779546028318867),(1570,1026919682631098536),(1572,8486484121854260568154),(1573,119853948862539),(1574,8043483057952845250653),(1575,98967590600800),(1576,1035927977369919527),(1577,1035926881885814886),(1578,123314123386405015691821122),(1579,1035927977906790439),(1580,1094495120404390089),(1582,15053052125886106181698),(1583,8486322025257252274310),(1584,11437260581316103290899),(1585,968380583989420170),(1586,1294399),(1587,1396146674501730335),(1588,1099011913835569335),(1589,3383358),(1590,1950125162796302374),(1591,11806461196059500052505),(1592,1058470169058599051),(1593,503637843795665278203456558679590902759458),(1594,109411956121223638827786285),(1595,950361788171845811),(1596,8966176092743229816966),(1597,129206173704365),(1598,34088618950688),(1599,11585037196439035723823),(1600,124807254859944),(1601,8670992149968684703915),(1602,571996609764109550678333382681),(1603,118208171474977),(1604,100615582728278),(1605,113652751966364216383176756),(1606,117660026396761),(1607,1585388572453380128),(1608,56630755123262),(1609,657601420891267097),(1610,119857371365409),(1611,6863017558368784269427),(1612,56826413324833400894414988),(1613,1585333046042394656),(1614,1504242962169978911),(1615,95661672620047),(1616,95667712679960),(1617,15369732284),(1618,564566551012904980684949651611),(1619,103916399558752),(1620,15369650290),(1622,100065222270992),(1623,1062978719373934731),(1624,7158165463545855164550),(1625,3506223),(1626,3154378783),(1627,123314123386407213708361757),(1628,86868935172111),(1629,8053727249),(1630,10604445729),(1632,117657945636953),(1633,846779545893945483),(1634,8412557571358463312011),(1635,85768349687833),(1636,842269348727087243),(1637,1053944579064004651),(1638,873798944500736138),(1639,842259452384034912),(1640,62870046285209169762017416),(1642,12987327536356194172960),(1643,6493965560761608634401),(1644,102261091606586),(1645,108203325485551235583762519),(1646,100615582728222),(1647,13872496536165609562167),(1648,8634112156672665083962),(1649,70728027219216661935603818),(1650,98967590600816),(1651,1062978719843836079),(1652,33853022344527157685223464),(1653,122407096840672632358789126),(1654,12765628837499559469085),(1655,1026919682966642856),(1656,108203104088588605979025455),(1657,1053944574902657067),(1658,837756396002205711),(1659,1288082823701585949),(1660,83570400698401),(1662,981883686357368922),(1663,126451354099783),(1664,436899746759032864),(1665,5608458783281008812048),(1666,500915584819737903047902408737638804979746),(1667,1540284404713701401),(1668,2809918),(1669,8117288054694178029595),(1670,124808999657610),(1673,119853277724753),(1674,73449143448125039587704966),(1675,986403777719517217),(1676,86867928817694),(1677,66195846811884692344004763),(1678,8080381054647694049400),(1679,113643491678320666228826199),(1680,12987052816778924843040),(1681,12987052816778589241376),(1682,1040455771018895529),(1683,1585320401323008032),(1684,986376289995858059),(1685,69822624248208381566926986),(1686,842260551895662620),(1687,8043483056850581823504),(1688,986391134678147211),(1689,5866771760855215292512),(1690,819742001720664094),(1691,684600475848785952),(1692,7158178974346951868550),(1693,1040455771018879144),(1694,1040432681274704047),(1695,85772108242972),(1696,12323415953562860650510),(1697,1094495670428688586),(1698,15975362285431414972430),(1699,963869287847886937),(1700,14362214489),(1701,981850695974756381),(1702,1103448435065339960),(1703,102264782405665),(1704,279256165937053721),(1705,1058442681200550027),(1706,13356424553465291472938),(1707,12322934004627232448526),(1708,36573585121554487165820953),(1709,86871284777103),(1710,8117414156033902870561),(1711,6457076578413041164321),(1714,100066161795102),(1715,12214730809),(1716,4464548962835691454496),(1717,11677859903),(1718,7342833985204507089199876830257182),(1719,508940846780121105),(1720,1540287703315832914),(1721,52174349017582079009859655311515041832),(1722,118209781375006),(1723,91277847448039477437923375),(1724,235850210787342),(1725,1040427732599685255),(1726,47834259308606),(1727,601709890642776143012215996550),(1728,10604118049),(1729,8966135553199758074039),(1731,433327073827522048849491656721),(1736,4464621025927287398432)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576113 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa840bf89b712d1 0x27541bd87ff069a 0x72443588eb01ee 0x7cc10288110f26) (w 0x14be2978a75000e 0x14c647c8be11191 0x145c34c8a0f09c9 0x1ffc1a7891d0506)) (q (w 0xd34150886b06f6 0x303a1bdca750696 0x5fc1b0879317b2 0xd2c07b837b15be) (w 0x2924607437b8ffe 0x261c1bd8085170a 0xd3407b834b0a5e 0x1fc274437b914e))) (q (q (w 0x38c3ff8c65174e 0xd3c41e81e914fe 0x13a61a5800906f6 0x13a627488a716b1) (w 0x14be07b89d518c9 0x1b2a2f6c8eb09d2 0x89c3ff8adf00e6 0x22e4123846901ce)) (q (w 0x95432085e10b36 0x30dc47c853f07e6 0xd9466287dd03be 0x14d429d873d0e3e) (w 0xcb447588a51192 0xd2c01f854b04c2 0x24415085ed154a 0xfe274837b11e6)))) (q (q (q (w 0x235c0c58a970fc5 0x92c66287dd03be 0xfc1a5834f11d6 0xdec27485ed154a) (w 0xd8c607403f869a 0x303a12ac0f70696 0x8dc07b8a851742 0x11a611b825486f7)) (q (w 0x2d62043c10b010d 0xd344538087010a 0xfc4a2829d06f6 0x9ca043c23708d2) (w 0x11a44a280870a5e 0x8dc475803f06f6 0x2e40858706810f 0x247a05cc08700a6))) (q (q (w 0x356c572828302fe 0x41c45380650ffe 0x2e41a3834f010e 0x1c205cc793046e) (w 0x2b7c0b24273810a 0x1c1c09385390c72 0x41c03280b900fe 0x21c13987ff00a6)) (q (w 0x21e043827318ca 0x1c1c1b680dd10d5 0x2e663280850106 0x2f45cd8cbb0a61) (w 0xa6447e437b8692 0x1941bd834f1b0e 0x1c1c04382730172 0x2043c98083010a))))) (q (q (q (q (w 0xdee0438ab684e7 0x11a603f807b0e0d 0x5fe3c9817f0ffd 0x18e42918af11599) (w 0x14ec29c84f90d9e 0x19446b84471a02 0x5fc3c987ff0172 0x5fe139837b08d2)) (q (w 0x235a139ca630121 0x19429888fd088a 0x21e043817f0172 0x2ec2f486150df9) (w 0x1dc451340b9858a 0x84c08240bb9aca 0x20e20bfc2150b2a 0x162422185cf070a))) (q (q (w 0xaa2109cc6b0e5e 0xc3fa437b9a12 0x11a660588f48007 0xfd608a83f50955) (w 0x35ca274c1110a31 0x7ee0fd82af0616 0x1ffa28cc0770fd5 0x11d404843c98792)) (q (w 0xade15b809088eb 0x24215dc2bb0121 0x17a4048452f8bfa 0x17a62f580908a63) (w 0x2422a3c5470121 0x17442a645eb930e 0x178e2f180908a9b 0x1202164c5d10591)))) (q (q (q (w 0x17ec04844818ba2 0x11c623880908bdb 0x120a23fc5d108fd 0x11ec04844838ba2) (w 0x11e623c809088f7 0x242160c2c10121 0x298404842c5858a 0x152e2e8854a8bf7)) (q (w 0x2422feca810121 0x17445824611955e 0x18a658780908c3b 0x242351c9330121) (w 0x174457a46f795d6 0x1c9e48080908e4b 0x2423abc9e10121 0x2c7c0484763969e))) (q (q (w 0xba617480908ee3 0x2423c8c5d11549 0x1bf40484795927e 0x1e6661280908dfb) (w 0x2423cecc230121 0x1cdc04847a79862 0x1ea64b180908e6f 0x2423d6cb150121)) (q (w 0x31a404847b1905a 0x1ede5b380908f67 0x2423edcc3d0121 0x3164048456d8ada) (w 0x1ff654880908feb 0x242416c9b50121 0xf8c04843e187c2 0x126e24d809087c7)))))) (q (q (q (q (q (w 0x242248c4910121 0x301c048482f955a 0x213e56e8090907b 0x242161c2c30121) (w 0x27740484869974a 0x113e2e8844e9103 0x242165c5d10595 0x350c0484027804e)) (q (w 0x5b60b680909143 0x242451ca930121 0x2c4404842318462 0x20a64148090915b) (w 0x24245bcb390121 0x29d4048423f847e 0x231e2e88afc9173 0x24246ac5d11641))) (q (q (w 0x17444c448e59286 0x23c64fa809091cf 0x24247bcb8f0121 0x174460648fb964e) (w 0x21162e8884491ff 0x242480cd150121 0x174442545c78b8e 0x240e4ec80909097)) (q (w 0x24248fc5d1172d 0x35b404847118e22 0x24fe55380909267 0x242119c5d10465) (w 0xf540484943957e 0x7de0fb809087ab 0x242116c22d0121 0x27bc048496393ce)))) (q (q (q (w 0x26265e58090930f 0x2424dac9b90121 0x174449443198632 0x17462e885da9253) (w 0x2422edc7bd0121 0x360c04847bd9afe 0xfae1f58090936f 0x2424dccc790121)) (q (w 0x91c1bc40918172 0x1c540d9858f0173 0x173c20a83d90d76 0x20cc50989ab12e2) (w 0xde614688e9114a 0x14c22c7c96b10fd 0x235a38acc810c2a 0xfcc2ec49719a96))) (q (q (w 0x1bf45db834a8bb3 0xc440c28bb28dfb 0x13d45bc866f1792 0xd3c0da8d2d02c2) (w 0x4c409a81b9036e 0x2edc0d7834701ca 0x6de09a80e50262 0x5bc62f8a2d142d)) (q (w 0x4d407281310362 0x5be07381b70732 0x13d65bc83110a1d 0x143c377871f0bb1) (w 0x2de418885390a76 0x5bc10b8343084e 0x1b5439689e5020e 0x6dc1ce81b10272))))) (q (q (q (q (w 0x4d4073866f06da 0x15ea0b7c0e50262 0x2de436b831114b6 0x6b448983990a7e) (w 0x5bc1f9884b042e 0x14d431a81b105e6 0x212a0dbc36d01ca 0x3940db8817177a)) (q (w 0x2e6a0dbc2f302de 0xa8427a45d988ea 0x109c1ce81ac89eb 0x5bc0db84f5069a) (w 0x6de07281b106da 0x8dc571884b0f79 0x5bc07281b70e5a 0x270a0dbc0df05e6))) (q (q (w 0x3940db80df01ce 0x11d465480f4836f 0x39c3c8801301ca 0x310227ac16f036e) (w 0xdb46538cfd1ab2 0xe1c52480f511d6 0xd3c49f8363003e 0x1e441a580f709ea)) (q (w 0x20c11a801301ca 0x6dc06a816f01ce 0xa7414d801082df 0x20c11c8c5e836f) (w 0x10463e44f5800e 0x14ec29f832e8cdf 0x29bc624859c865f 0x23224e9c53b0e3e)))) (q (q (q (w 0x1b124ebc8bb097a 0x96443d49d98392 0x15fc5f5425990fa 0x278668285cc93bb) (w 0x21f443d8cf110a5 0x27be2268a6893cf 0x1f24fac4f909cd 0x27ee627807d8322)) (q (w 0x21d2501c0e51a65 0x2aa2507c87f10b2 0xc445ea4a15888a 0x17a250cc7b510ce) (w 0x1cc0b44a239a9a 0x267428e845e944f 0x2c0222fc5390dde 0x40c04c451d9a12))) (q (q (w 0xa74040827e8207 0x7c3984a2d83c6 0xcd619a83368e63 0x21d2328c6510fb9) (w 0x23ca522c7c50316 0x17e2524c8831aee 0x18cc3a387170b22 0x1646185830f0cd2)) (q (w 0x2cca2fcc3551001 0xd9c6ae471793a2 0x252c4474a4f8c9e 0x1c12528c00d0026) (w 0x1fda0bcc81b02f2 0x296e0e481d309be 0x2caa530c4bd1029 0x64466343df87be))))))) (q (q (q (q (q (q (w 0x2e1c5f74a63814a 0x6e60dc81bd03e2 0x7c6467818b0fa9 0x24ec29e85ef0f39) (w 0x22b41da88630dbe 0x2902534c8610e4e 0x29a418c89350082 0x2184284850d10ce)) (q (w 0x24ac37c891110ae 0x1cc427c83a70df6 0x2d40fe46fb90d6 0x10412942e985d2) (w 0x12d449a886b10ba 0x1e742f788570e62 0x13e4532874d10c2 0x10a2488c47509e2))) (q (q (w 0x21743988b5f13e2 0xfb44888727076a 0x11d427885fb09f2 0x31942df88668853) (w 0x21ac3f287310082 0x41c393885d096a 0x4f43ca80d9146a 0x16fe23a82e909e2)) (q (w 0x1c0c4ac8c6502c5 0x1e6425a885d074e 0x4f409c87950fca 0x244627c82e90e62) (w 0x12d42bb86fb0851 0x15b43cc802f0062 0x1f6c1f5442990ba 0x7f416284291386)))) (q (q (q (w 0x41c48843eb85d2 0x2d7c55443eb87d6 0x1e543cc84b510ba 0x16fc1f6813d076a) (w 0xba41f588a109e2 0x13621f5c4750e62 0x1e641d483ad01b2 0xeb62a389768753)) (q (w 0x42c41b837d10cd 0xfac39883ad0e9a 0x11d451a87e5096a 0xdf63cc83a910ba) (w 0xdac07285930fc9 0x41c398837d10a6 0x270a1bec47509e2 0x13c402d837d0166))) (q (q (w 0x25541bec4751142 0x1d521d4c85710c2 0xbe09e81b1005e 0x1764003801f01d5) (w 0xfac37d8ab7005e 0x13541f084b510ba 0x1f0a017c37d0752 0x1cc469b43ad8a22)) (q (w 0x217427c885306d6 0xbc1be83a909aa 0x1be466a885c805f 0x1f943e184eb0caa) (w 0x297c09b81f710a6 0x13e439880b31386 0x11d4017879906fa 0x1b431884c6826f))))) (q (q (q (q (w 0x10e41d3843d00e6 0x195436786f90866 0x13ac1d641f78cb6 0x22c441b87bd10a6) (w 0x2154402885f03ee 0xed41be84f90e62 0x1e7c05183ed0e4e 0x6c406f87e5019e)) (q (w 0x4dc2fd840107d6 0x2174017879910ae 0x1d341e38954826f 0x2184017872707d6) (w 0xbe09b885706fa 0x4de22e84930c79 0x2174398885910cd 0x85c59782f683ef))) (q (q (w 0x18d451b89ed0702 0xabc29b89a50a6a 0x2146af881a86fb 0x32c5b843a98106) (w 0xe8c2ca8440875b 0xfae09a879087c3 0x35ea214c1b11715 0x11144e74439810a)) (q (w 0xed42eb44418322 0x130c0c88441138a 0x79442888430642 0x34c5708ca1160e) (w 0x4423883f109a 0x4c46014441926e 0x8dc16c8a6d1856 0x7ac503820b0a9a)))) (q (q (q (w 0x8dc21c842885b3 0x2fd427681b488bb 0x6d6503845d0a9a 0x2e2c2a68b590111) (w 0x281c0da80090262 0x6d622082d907d6 0x53c672818b1111 0x9541c38ca71a8e)) (q (w 0xdb461489a301ee 0x303a12ac131003e 0x329c0b98ce51112 0x5c41ba804106be) (w 0x95413a80cb182a 0x95600f836d0262 0x7b412a83e10355 0xfac2b081b503c6))) (q (q (w 0x1cb20dac44105b2 0x4c44f28ad907e6 0xc4c1c44255820e 0xb6623185de84eb) (w 0x23341f0c0e300d5 0x31942ac855b131a 0x7140df8bc91332 0x13e431044418386)) (q (w 0x13662208bb2898f 0x32a21fdc1d307f5 0x15b60e2890318ee 0x225c43080d30f5d) (w 0x1a2448e82af0322 0x15de2208001119a 0x156c2ac89d90ae9 0x16fe471828d0882)))))) (q (q (q (q (q (w 0x14440d98ceb117d 0x1f4c0e681d50c42 0x1b141a7835106a6 0x314c34487671532) (w 0x8f446f82210b7e 0x15742a7855f0ab2 0x21e44668891103a 0x414689030542)) (q (w 0x70c0e281bf0882 0x3a403541cd91c6 0xec42af875703ab 0x15642ad898d119a) (w 0x351c6b8454f8ada 0x26ec2a7879d1026 0x7344c68c530a6a 0x714654856d08b2))) (q (q (w 0x70c2af81bf0ab2 0x325a0e6c4410ab6 0x23ac08e8a610612 0x15640e2898d18a6) (w 0x11042ad81c3037e 0x153e0e688e3119a 0x15b618984bd1111 0x1f4c00c81250c05)) (q (w 0x5cc0c58193112e 0x23340e181c5037e 0x153c2b688608b7f 0x16fc47188cd0882) (w 0x26340ea45d791d6 0x177e466855b0ab2 0xd5431085110fa5 0x177c0a784d9069e)))) (q (q (q (w 0x157c2df85d7115e 0x70c0e281bf0aba 0x9bc46f44d990f2 0xebc2ac8b53088a) (w 0x238c46684410aba 0x27bc68043af917e 0x18741da83ae8b7f 0x11041d88889096a)) (q (w 0x53c47588e3119a 0x70c17981bf038a 0x225c06a89fa875f 0xec60e181c5037e) (w 0xec41d785df10c1 0x136445f81cd115e 0x11042b688ea875f 0xeb21d8c8e3119a))) (q (q (w 0x64068808117f6 0x64c44b89fb0fa6 0x21841d881730316 0x7140df88950a9e) (w 0x136445f88cd0386 0x8843494019875e 0xeb645f84410002 0x11145a486851769)) (q (w 0x15d42b981c9076a 0x156445f83ad11b6 0x88447188cd0ab6 0x18821d6c4410002) (w 0x15dc3e9834f0a22 0xa3446f83ad0ece 0x156400c8001047a 0x11040e1855d0abe))))) (q (q (q (q (w 0x73443c88e3119a 0x225c06a87ae8033 0x249a0e6c8cd0322 0x6fc0b78b83184e) (w 0x238c00c81c3038a 0x5321d6c1cd119a 0xa0c0a785d5131a 0x328c1a7838b1766)) (q (w 0x7342ad83ad09f2 0x23340e181c5037e 0x238c2ac8c6b0d4e 0x23320a6c8eb0882) (w 0x31ac37c81cd149a 0xd3c263844111c6 0x7340a680010f76 0x238c220855d0abe))) (q (q (w 0x351c0c58858829b 0x157c31083650fa6 0x238c46684410aba 0x7140e1814d0032) (w 0x351a00cc4f9037e 0x5340e181bf038a 0x238c46684410ebe 0x252c40d40198032)) (q (w 0x53e32184a8829b 0x146028805b02b1 0x193a02dc19d12e9 0x2e22028c17300a2) (w 0xbfa0dfc7fb1aca 0x11641da84b10946 0x65e0cb8bfc8387 0x9a0e1c6e30385)))) (q (q (q (w 0x641d941c58902 0xeb600c8934839b 0x1cd21d7c01912a9 0x6400a43b18032) (w 0x4600c8010802b 0x142a1d9c0191219 0x643b144418032 0x136600c8af88903)) (q (w 0x294a285c0190f7d 0x6460c454f8032 0x156e00c8ca48ab3 0x24222aec0191889) (w 0x64451455f8032 0x15de00c88ac8aeb 0x2962005c0190015 0x644ea45d58032))) (q (q (w 0x177e00c8b068baf 0x90231ec01919dd 0x6460d42418032 0xc6600c83188cb7) (w 0x21a207ac01901e9 0x640db46858032 0x6de06381568033 0x12140558a8708dd)) (q (w 0x1cc1de8c911afa 0x2ae27285930086 0x2232237c9d116b9 0x196c5fa4485920e) (w 0x8dc3fe8a730942 0xdb429c46898a8e 0xe4c1c884848d27 0x121634986d1113a)))))))) (q (q (q (q (q (q (q (w 0x1a262a3868905d1 0xdee1ca839106f5 0x2152349c4bd1149 0x221237dc48501ce) (w 0x221434986fb06f6 0x34c3d1437b8df6 0x1cd62428855097e 0x1df43aac1990c05)) (q (w 0x48c39a89c7088e 0xdac1b7886d1076 0xe4437d888506f6 0xdee44683950726) (w 0xe4c1c88a151139 0x22121cac6930316 0xdec3e3839501ce 0xdee446848510aa))) (q (q (w 0x25641c689c902cd 0x241c44e43958d5e 0x31945ff83930722 0x6aa1bdc88d06f6) (w 0x265457182e10276 0x4540b2439183d2 0xbac43f411580da 0x111e222893c8727)) (q (w 0x183c30685f30b19 0x13cc24b813e890b 0x1b0c5b88c9e827f 0x3dc005460f80ca) (w 0x1a4e11b8a851742 0x2942015c1bb0055 0x143c43346fb802e 0x16fa39ac36f1712)))) (q (q (q (w 0x13fc2dfc37b0706 0x1d5e149829706b6 0xa2414282d30c65 0x95c502850f1766) (w 0xa261bd81910622 0x12023b1c1850fc1 0x120600383cb136a 0x139c31284ff1a25)) (q (w 0x27f46b38bb28ecf 0x1df61b78c6b0d4e 0x1114526848d06f1 0x1e3418789d11186) (w 0xb5c65a8d65003e 0x14e44ce853b1712 0x359c17d43798efa 0x18d41bc886718a2))) (q (q (w 0xe4c6b543798a6a 0x1ac43a439386d6 0x38c405805913fe 0xdb44298ac901ba) (w 0x2e8c632836b12fa 0x214c4be81611592 0x1e561b58c6506da 0x21d23cfc36b10e1)) (q (w 0xdac4298c6507c2 0x147c63243e186da 0xdac429879510de 0x191228fc97d06da) (w 0xf6c1018495081a 0x16742d0860d049e 0x1d3c1c780fb01f2 0x26f4357864b0e3e))))) (q (q (q (q (w 0x12a40a786e50dc2 0x220c0b988771012 0xb3c10b828310fa 0x14f43ca879f05fe) (w 0x1e8400380e71716 0x27fc31e80d30286 0x147c53687e30106 0xf84632897d03d6)) (q (w 0xdec1b5836d10a6 0x3ec22c85e881f7 0x18f415b8af305da 0x29b43f189ff1252) (w 0xf840f5851f0106 0xdb41b5885318ca 0x273c43a408392fa 0x15e40c68449076a))) (q (q (w 0x1e841c982ff051e 0x90406980e7041e 0x214c0ef81bb037a 0x3194516877b06da) (w 0x3ee1b5808312fa 0x29b449789410ec1 0x77c4378c6501f6 0xdac429897d0106)) (q (w 0x177a041c3e106da 0x2dc69587ad03ca 0x3ee6328083073a 0x6d42418363089d) (w 0x2dc695800701f6 0x20c1b78c65073a 0x6ec2ef8ae081f7 0x20c1b78c65036a)))) (q (q (q (w 0x24a4536845c8287 0x31940a180dd03d6 0x8bc32d41438106 0x171c09a82ef13c6) (w 0x1e9c57981e50d36 0x1ecc16087ad01ba 0xdbc63280fb0286 0x3ee63280e70106)) (q (w 0xe4a0a1c0e718c9 0x34c650814f97f2 0x50c41f8c6510a2 0x50e07d836f1092) (w 0x222c2b789f91659 0x17f45cd83bd0a7e 0x1c7436b8c030e5a 0x319407180dd1632))) (q (q (w 0x50c044874d0392 0x248c07d83050106 0x77e18281430106 0xef423186ed1135) (w 0x1b5c60186d50bfa 0x27944a08b190e3a 0x77c08381350272 0x50c06e80fb0392)) (q (w 0x77e63280e30106 0x1c7461f814f0dad 0x37407d813500e2 0x53e0418c6501c6) (w 0x2e6c29f85211115 0xb8415e839d1136 0x3745ac871d0dae 0x319406980e30286)))))) (q (q (q (q (q (w 0x3ec04187ad0a96 0x53c0ef83070542 0x50c04181df1992 0x1b7412a40fb98ca) (w 0x27944ad89b7165a 0x38c1818ba31282 0x4d407d832902c2 0x50e63280830272)) (q (w 0x6141b782511085 0x31941948b4c829f 0x2b820efc0fb16c6 0x20c09a836f0286) (w 0x77c0a7414398ca 0xdbc65088410f82 0x4e408380fb16c6 0x53e63280830246))) (q (q (w 0xca40d887cd0dad 0x20c098813501f6 0x31940a780e318ca 0x25044db41438286) (w 0x4d407d83290286 0xbfc63280830272 0x50e07d8c650652 0xbfa0a7c0e318c9)) (q (w 0x77e63280fb0652 0x53c63280dd1201 0x1c82101c083046a 0xef45cd881707e6) (w 0x1cb436b839d0a7e 0x85c0ef8143035a 0xdbc03281b501ba 0x53c63280fb0652)))) (q (q (q (w 0x20c11b82350456 0x2884041414f8406 0x53c2af814301f6 0xe3a0a7c0fb0106) (w 0x1abc3bb818d120a 0x127c54586e50136 0x84438883b5157a 0x28841a78011041a)) (q (w 0xca418481b511f6 0x32840ef814318ca 0x13c11780fb16c6 0x13e0a7836f0106) (w 0x21241c98bf903bd 0x32840ef84c3009e 0x53c1b780fb16c6 0x2b840a7836f10a2))) (q (q (w 0x13e0a78c6506de 0x3194027805515c1 0xd32027c14f06de 0x20c0a1804f0602) (w 0x7c07d830301f6 0x213a027cc6506da 0x17bc29840838a5e 0x2df4411409b8542)) (q (w 0x14e207dc1a30352 0x13c28b4143809e 0x63625f82b2829f 0x9ba0efc04f0c49) (w 0x13c296856307a2 0xdec41a420386f6 0xbe44e081628423 0x4f4380422f809e))))) (q (q (q (q (w 0x163c5d942418276 0x24841294251809e 0xc5c27c88fd11a6 0x234a129c7b511fa) (w 0x17bc12987fb02fa 0x33c05a87b50bd2 0x11ec05984f101be 0x2cc4fa84f082fb)) (q (w 0x5f46a488d308f6 0x253c3c1804f10ce 0x139a0bec47b0166 0x13c427c88d31a92) (w 0x11ec0be80b301c2 0x3746c04253809e 0x18920bec17d04a6 0x94e0278947085e))) (q (q (w 0x60c45a84e51982 0x9e212ac04f11a6 0x5c5ac428f8b4e 0x1fea159c009001e) (w 0x1a0c4bc42b784aa 0xaf6027800111ea 0x3542167ccb50ff5 0x32c43387b5009e)) (q (w 0x5c167867d199a 0xb3e60a834f001e 0x3602170ccf911a5 0xb3e16782e10196) (w 0x3c167863f0001 0x63a167c04f0166 0x63e3da88d31982 0xace15980b7059d)))) (q (q (q (w 0x3402167c53f11e9 0x76c21e83bd0b5a 0x18bc318867518aa 0x1394089807304a6) (w 0x14e43688cb50b26 0x7e40c1837b009e 0x14d4287863505fa 0x234c470882b0146)) (q (w 0x5f4159887f055e 0x7e602787fb116a 0xadc0fc80cd10cd 0x7e400784ae83f3) (w 0x33c0278a18856f 0x5f4159887f056e 0xade06581f983f2 0xadc50c80dd03f1))) (q (q (w 0x13c0be82b310fe 0xfbc25b8aba82fb 0x186c1f38c9105f6 0x1b4447088ef18a2) (w 0x18d429d894d0a72 0x13c1bd88670a6a 0xace0278c6a83f3 0x2b3a15bc4dd1ae1)) (q (w 0x61c1d342e1809e 0xc443b1418792ce 0x234c660818685df 0x168c12785b8830f) (w 0x1aec08d8a4b0e52 0xedc10888f519e6 0x2c0423688f108b6 0x33040fc851b1a0e))))))) (q (q (q (q (q (q (w 0x1ed4470882b11a6 0x1b8c63586f9065a 0x22d429d871f0a72 0x4027837b05e6) (w 0x180c05b80b500ca 0x231408f80a302e2 0x13c06580df02fa 0x1e3c027818e8147)) (q (w 0x28e06580df0146 0x193404982911409 0x6643c788d304ae 0x31ac35380a302e6) (w 0x32c3da88e11056 0x13c1bd817d118a 0x24c06e88668127 0x31ac35382ee8127))) (q (q (w 0x24c3ec80cb0f6a 0x24e02780dd10ce 0x33e4273883112cd 0x22d4660851d0bd6) (w 0x5c00488d301be 0x32c0be88c5001e 0x3e027809310fe 0x1d6a049c04f0a29)) (q (w 0x13c13640a3809e 0x47e027826a8237 0xe320c7c04f04d1 0x13c1c541f9809e) (w 0x58e027816284d3 0x5920b3c04f02cd 0x13c0b44165809e 0x9ae02782f882d3)))) (q (q (q (w 0xe22136c04f05f5 0x13c2564291809e 0xbde02782f685df 0x139217cc04f05f9) (w 0xdec11142fb809e 0xbf6027850e8447 0x1d7a180c04f0a25 0x13c29a4303809e)) (q (w 0xc1e0278536860b 0x1d7218bc04f0a75 0xdec317432986f6 0xdb61bd863086d7) (w 0x2c2a022c37b0089 0xdec35a436f86f6 0xe2e1bd83a08713 0x1af21c6c37b0d75))) (q (q (w 0xdec335438f86f6 0xe861bd86268727 0x164a1edc37b0c55 0xdec36443e1809e) (w 0x11760278a8c87cf 0x201ac04f0069 0xdec02f4001809e 0x89e1bd822680bf)) (q (w 0x2d52236c37b0b09 0x13c680447b809e 0x1256027867a8907 0x30ea24fc04f18dd) (w 0x13c48e44ad809e 0x130e1bd8a24895f 0x1b1226ec37b0b6d 0xdec65b44e5809e))))) (q (q (q (q (w 0x161bd800489cf 0x143e1bd804f101d 0x772289c04f1029 0x13c41c41dd809e) (w 0x145e02786368a2b 0x222228dc04f10b1 0x13c36d451f809e 0x5ae1bd816a8a43)) (q (w 0x1b32297c04f1419 0x13c37f4535809e 0x14e60278c848a6f 0x276a0a8c04f02a1) (w 0x13c4b4453b809e 0x15be02789848abf 0x31f22c2c04f143d 0xdec350458f809e))) (q (q (w 0xdec00e4593809e 0x13c4c0401d809e 0xa5602782948b47 0x1e022dbc04f1921) (w 0x13422dcc37b009e 0x13c36544d186f6 0x18961bd8c548c37 0x244a313c37b18b9)) (q (w 0x13c537462b809e 0x18c60278b448c5f 0x188a31bc04f0ee9 0x13c0104623809e) (w 0x13c4fb402186f6 0x191602788c28c7f 0x35ba326c04f1a6d 0x13c5d9466b809e)))) (q (q (q (w 0x19ee02788248ceb 0xbc2341c04f18c1 0xdec06042f1809e 0xad602782b48183) (w 0x2eb234dc04f17d1 0x13c5c446a1809e 0x60602781808d6b 0x1aee1bd804f1409)) (q (w 0x2d1a35ec04f15f5 0x13c49c46c5809e 0x1b2e02789608d93 0x2542132c04f04c9) (w 0x13c4f946cd809e 0x1b760278c048db7 0x2f3a186c04f0619 0x13c39c46e1809e))) (q (q (w 0x122e027848a8dcb 0x11a230c04f08c1 0x158a023c37b009e 0x13c20e456386f6) (w 0x10460278410883b 0x9ba10fc04f043d 0x13c6b4426f809e 0x13a602784e88ddb)) (q (w 0x84a37fc04f12a5 0x13c0df4213809e 0x19be027866e837f 0x9d22b6c04f0ad9) (w 0x13c5304275809e 0x1c860278d7c8e3b 0x283a1bec04f06f9 0x13c52b4729809e)))))) (q (q (q (q (q (w 0x1d6e0278a268e73 0xcba22fc04f08bd 0x13c4e9432f809e 0x1d7e0278a228ebb) (w 0x1c3212cc04f04b1 0x13c541470d809e 0x7de02781f68ec3 0x4da28ec04f0a39)) (q (w 0x13c0554137809e 0x13c1ca40ab86f6 0x456027811486f7 0x183a1cac04f088d) (w 0x13c38b4447809e 0x16fe02785be8c1f 0xa2238bc04f0ead 0x13c3b34289809e))) (q (q (w 0xde602783788eaf 0x3d2027c04f05b1 0x1a6413640f5826a 0x219c0008c51029e) (w 0x262c021816285b3 0x1abc4ac864b003a 0x1ed41d38a2b0e06 0x3a406c84f910ce)) (q (w 0x11d441588e109e2 0x760c18799096a 0x1be407c814b074d 0x5d432c86550c8e) (w 0x3e60c183110ae2 0x1f6407c80d90f69 0x234c00e8107025e 0x3a44338799096a)))) (q (q (q (w 0x7407287fa803b 0xd3c01a88fc803b 0x234c06a89e90f6a 0x1f6c23a84f109f2) (w 0x74120817d0e02 0x3dc00c8880806b 0x12cc1da863f0002 0x3ac4c983ad0f1e)) (q (w 0x22e401a87fb1b02 0x29943ed83ed09f2 0x90438084f709e2 0x11d444f88d3003a) (w 0xa0c13f401d82fa 0x3543fd40358002 0x234c67c818301d7 0x5bc3fd837b01f3))) (q (q (w 0x53c31a826d0392 0x52e4338d67060a 0xa2465a80eb0f69 0x20ac47088d301f2) (w 0x4433801d118a 0x5ec17d401d8296 0x43da87fb1972 0x7417580db01ce)) (q (w 0x3ae3748732803b 0x261a07cc1c51731 0x113c0b6414b8476 0x3d600380f482eb) (w 0x1c820bdc16f0369 0xa6465641c588b2 0x53c35784af0522 0xe9e23a84f08483))))) (q (q (q (q (w 0x89a116c22d05d1 0xfcc320859b048e 0x113e2358000848f 0xa2e1458069023d) (w 0x19d22b8c34f0ce9 0x1e9c2e3463f8612 0x8041a8896e8b8f 0x1b142c784af0e5e)) (q (w 0xa9c17146478566 0xd4418d85f5017e 0x19cc1ed83930cca 0x12419c40bf83b2) (w 0x1cf42c841d9866e 0x163c29f8353129a 0x1a042578317060a 0xa9e41588e111ea))) (q (q (w 0xb8e1d183990761 0x1fea19cc5470f6d 0x60c3f345918306 0x2ec41c083368beb) (w 0xc140a786350c76 0xa34272464b855e 0x410b87010cb3 0xe64560857b0392)) (q (w 0xec22bdc1ad0362 0x6b41d183990362 0x11e023832e8733 0x40e986590001) (w 0x1b5c10b89c30e02 0x1ac40d43b18732 0xec61cc83b10cb3 0x1b0a374cacb113d)))) (q (q (q (w 0xb44405473385f6 0x1d0444d82370ec7 0x6b410b83170e3e 0x205c1cc86d70762) (w 0xcf415084268ecf 0xcfc07f815a867b 0x9c2138a170686 0x18942db4775873a)) (q (w 0x1e940ce8775132e 0x1b74382836d0d76 0x684571872d19da 0x263c37781b10d4a) (w 0x6b41d88143133a 0x1d8c40b83990dae 0x1dfc3b3881b102e 0x6b4033807300da))) (q (q (w 0x6c417987b68c4b 0x215a3b1c1ad073a 0x1d8e1cc876300d6 0x1b443744767835a) (w 0x1cb44cb814307e6 0x1b5c3b38ae302de 0x18943f588170732 0x6b444783b1035a)) (q (w 0x39c59689968dd3 0x1e6a3b3c1430dc6 0x75c06a836d0d76 0x206c59682f9132e) (w 0x27b415780430232 0x8dc40587671386 0x1c7c31a87411136 0x50c18b83050dc6))))))))) (q (q (q (q (q (q (q (q (w 0x85c31287eb0dd2 0xe6436b86a50342 0x4660d683b1102e 0x22da312c1731635) (w 0x41c09189a913da 0x6b410b89c30c4a 0x14cc40d46258232 0x202c19e84e30866)) (q (w 0x1c8436884631202 0x265c1de85b70286 0x6c410b862501ce 0x205c1cc86d7073a) (w 0x223a19ec119035a 0x46419e81ad0e7e 0xcf452881ac867b 0x293444f41198232))) (q (q (w 0x50c4ce89b109f2 0x6b408c8a511036 0x26c42888144867b 0x49432b8704828b) (w 0x202c10b8a55020e 0xe7419e84e38186 0x4660d681190736 0x6b41cd839d09c5)) (q (w 0x138e0838164867b 0x2954083894b02c9 0x1b0c08c81430c72 0xcf60d6833d1036) (w 0x14ce1de8d790285 0x265c0b7894b0e65 0xe6436b83f30a66 0x6b4571872d0232)))) (q (q (q (w 0x189619e88170762 0xdda32bc1ad0ec6 0x7ca1bbc6c31296 0x9fc073809f0412) (w 0x2ee414189970332 0x2b442e68a1b0efe 0x1c0422985b1088a 0x1b5c1d283a312e6)) (q (w 0x226c1bb810d0e0a 0x1cbc38f86570e82 0xacc18b86390da2 0x85c312880b0286) (w 0x205c08c83990dae 0x223c0d683b1067a 0x33fc1a2410d835a 0x8e465741198f6a))) (q (q (w 0x219a0f9cb090c2e 0x5c086423995fe 0x232133c26701d2 0x7e44e282d707b2) (w 0x23635386f904d2 0x10f421a840b0905 0x2321bbc1430da2 0xe8e2e785cd049e)) (q (w 0x29c1d2cd3d0001 0x2ddc00040a78506 0xf441d085628763 0x138421984350046) (w 0x732088c1150222 0x31c2ae43a18192 0x335c13e81590076 0x18403d817314f6))))) (q (q (q (q (w 0x17a2205c64f12f6 0x280a172c2ed05ca 0x29c440d42ed81be 0x39419680df1752) (w 0x158e52a8c3289c3 0xf1c06783af05b9 0x139230bc4750e4e 0x35140a74625935a)) (q (w 0x233a32bc8d110ea 0x25a35dc78b0326 0x32f204fc09f084a 0x233a06cc0e501b2) (w 0x17d443a46e993be 0xa04106863c8beb 0x4a468b463d84fe 0x1a42094c64f08ee))) (q (q (w 0x364094814d025a 0x296c38644778c9e 0x12543988077055e 0x64000822101b6) (w 0x26404b843b0506 0x2dec2a681cd007a 0xff41d380c70192 0x144096840100ae)) (q (w 0x4a40a6851100c2 0x193c65e80d902e6 0xe6c1f685f512f6 0x6445bc405188ee) (w 0x14406f80d91036 0x5cc6948586812f 0x146028809701aa 0xbb404bc0d514c5)))) (q (q (q (w 0x35403e8b728253 0x25c32e812900a2 0xe045f6407d990e 0xd9c00841299002) (w 0x36c65e436786d2 0x2fb42a3436980fa 0x9bc5bd85f5167a 0x325421d83b50e62)) (q (w 0x1f41ee80d9079e 0x108c22943cf80a2 0xf3c189869e87fb 0x1f41b4873107fa) (w 0xa0c66b436987ba 0xc4c1a781470ec2 0x3fc398804d02b2 0x5cc08080db019e))) (q (q (w 0xecc34f864f00a2 0x1f465e83ad084a 0x40623884b281ff 0x12cc24c8d0b0251) (w 0x406064810102e6 0x2dec34d86190ded 0x14c16680011aba 0x10ec0328bf100f6)) (q (w 0x25ec3278061192a 0x122c5e3893280a7 0xb3664a85f50d36 0xa0400c8059149d) (w 0x14c16680010fc6 0x1a7c189826d0392 0x193c03087310876 0x50c368863912f6)))))) (q (q (q (q (q (w 0xc5c38f814f0d32 0x3640a68cbd01b6 0x3fc25980f90c3a 0x1441b4807d0df6) (w 0x3640a680610202 0x1cc42fa897b0c9e 0xda437d80ff01b6 0x32f4067807d197a)) (q (w 0x1f465e405380fa 0x3fe319838e81f3 0x73c2ee85f30be2 0xee406d8731055e) (w 0x14fc2d985b50dbe 0xc14387857f1216 0xffc63141018aaa 0x1bec2d48b530b56))) (q (q (w 0xfcc080859a859b 0xe4c37341018a7e 0x144c305848f099e 0x232c1c2843f0886) (w 0x16c455584570b92 0x15fc0808b7b059a 0x32542a580f3094a 0xacc3a7872f0d3e)) (q (w 0x1ba4324873b0e36 0x14403e80f90bea 0x2080c07d1b02 0xa0c00c80650dd6) (w 0x31c07e80a10132 0xec1b342cd80c2 0x57c0a383678132 0x1cc4166836982b2)))) (q (q (q (w 0x1ba40a6806101b6 0x14c06c817312f6 0x144013807d0c9e 0x3e607c8101019e) (w 0x144013872509b1 0x193c07c84a51606 0xd3c400410180fa 0x1360ac804d020e)) (q (w 0x51c215861902b9 0x73407e809900ae 0x2c0c02981730192 0x33c0a68061094a) (w 0x1f44bd864f01b2 0x3e402887250202 0x5cc06d8731009a 0x53403085f500a2))) (q (q (w 0x25ec32780d9019e 0xda2026c10100fa 0x184028805302e6 0x193c06c80cf029a) (w 0x406080807d12f6 0xaf432b844512fd 0x154000849116f6 0xa0c00c806500ae)) (q (w 0x5cc07e80a10132 0x14464a85f500a6 0x33c0a6806101f2 0x31c026897b01b2) (w 0x13603e864f0202 0x35740af81470205 0x13644bd864f02e6 0x1bec02884d500a6))))) (q (q (q (q (w 0x364067814d00c2 0x1f4026897b0c9e 0x1bec26c864e8143 0x16ec5258b7a81f3) (w 0x1c6c07c842b0b62 0x193c03085f50c92 0x15c03d800112f6 0x7340288c9500a6)) (q (w 0x53437d84d309aa 0x1344bd80d9019e 0x184050836700fa 0x33c327897b029a) (w 0x14c03e80d902e6 0x3342026c07d197a 0x53401e87f500ae 0xe9c2fd80cf0882))) (q (q (w 0x32f406c8173025e 0x13437d897b0c9e 0x184013815c807b 0x14602681730256) (w 0x364029c0cf0299 0xd94028407d997a 0x193c03e897b007a 0xd946ae403d809a)) (q (w 0x31c1ae815680a3 0x5340958cc280fb 0x5cc03183611932 0x193c65e804d01b2) (w 0xd2c026406392f6 0x193c1b2804c8143 0x134327812b0142 0x1ba420f87248143)))) (q (q (q (w 0x36c39884e503a6 0x193c65e804d07ca 0x1084028403d807a 0x1754064803d039a) (w 0x404c8283041a 0x8d402e8055143a 0x4401d80a1042e 0x1340b9812b00fa)) (q (w 0x1bec4bd864f197a 0x32f406c805300c6 0x4403080528023 0x36465e864f12f6) (w 0xbb201dc0970023 0x35405285870322 0x205a008c0110076 0x5bc000803b8512))) (q (q (w 0xf606f81a10d4a 0x10b2026c5630cf9 0x39c4e180d5007a 0x37c0868123009a) (w 0x664270865d01ca 0x2a8c01d8b78807b 0xee06f81a10d4a 0x1b5c375828d0e01)) (q (w 0x134032803a809b 0xec4e1404d81be 0x39432e80df01ce 0xf4421b403b8332) (w 0xa34222851b0c8e 0x1c040a186d10f1a 0x1342b0803b00ca 0x202c4e180110002))))))) (q (q (q (q (q (q (w 0x39406f865d0342 0x9b201dc0e70332 0xc4412b8699158e 0x354040842d029e) (w 0x19744e1810d0076 0x39c07280df05da 0x83c04f403b807a 0x3440658ce2807b)) (q (w 0x302448a818b0fae 0x114526404d96f6 0x14626484c5088a 0x188a029c4450905) (w 0x1cc02f4055820e 0x1f610c84dc80c7 0x1d242fb82d505f9 0x15942a04097871a))) (q (q (w 0x13f41ad80ad1702 0x1afc1c6870b09ce 0x18aa04cc1b30c66 0x2024c0490096) (w 0x2e84000409f8456 0x2b654280008143 0xbea053c38d014d 0xd4c29d40d984a6)) (q (w 0x3e61a9899a81b7 0x1f3a07ec4ed0001 0x14dc00041018a22 0x51e34980008207) (w 0x55e03d807f0361 0x22ea0acc1c904d9 0xdfc0fd415f9262 0x1b40898a788333)))) (q (q (q (w 0xc540ed867307b6 0x1a641578bb105f2 0xb2c69d41a1829e 0x8362b688c483f7) (w 0x11141de85ad07cd 0x3524479820f949a 0x3ec28d822b897a 0x1c3c0a186e30da2)) (q (w 0x16dc4774253860a 0x1b4407d82530456 0xc1438781430dc6 0x359428f87fa81f7) (w 0x4f401f422b8ffe 0x1aca129c707046a 0xef403987210b5a 0x352441988e9149a))) (q (q (w 0x50c36882b30df2 0xf8402184bb097a 0x146c477404385f6 0x23e41f98aca8597) (w 0xb3625e8d4913ae 0x77a16ac51d1189 0x27340fb42ed889a 0xd764388728862b)) (q (w 0xaa1b3c753183d 0x111431b402b8536 0x23f447988f906d3 0x12f406c437f9192) (w 0x1ffc2af879281b3 0xe160a186ed0c72 0x2ae41980ab11e5 0xe3e2a2836d0e15))))) (q (q (q (q (w 0x23a213ec27d0001 0x34bc3c243938c12 0x1b4408883e0875b 0x146c0a184830c72) (w 0x21d443f83b3888a 0xf3e43988771012 0x34321edcc8313fd 0x281c10583db00f6)) (q (w 0x1da45d743db83d6 0x11141eec51b0dda 0xb4446488c51176 0xa9438b43cf879e) (w 0x1314340867505fa 0x214c4a4887510fe 0x21dc40487291106 0xbf21f2c3cf05a2))) (q (q (w 0xff615783e78626 0xf9443988c910b6 0x114417743cf879e 0x169c4ff43e58532) (w 0x252428f887487ff 0x1ce400044019106 0x4dc10887208843 0x4417f81fb0a7a)) (q (w 0x60c46588190842 0x1cc2210c14f12b2 0xfd41f784210252 0x1b8c37784e90956) (w 0x53c0a182e112b2 0x17d464a815f08c6 0x440c182ff02c2 0xb4443f42e1879e)))) (q (q (q (w 0x2342e743f5918a 0x151c105408d888a 0x20241d988748843 0x23221d9c2d110ee) (w 0xecc45d8d1307ba 0x131416987168767 0x146c340867505fa 0x214c441880910ee)) (q (w 0xecc168894910ea 0x104443943dd87ea 0xf74464885b0626 0x10821d9c3f50766) (w 0x17d21eec1eb140e 0x100a1fac3b302c2 0x26e424889cb000e 0x46c08f81c9042e))) (q (q (w 0xa3403b814f0d0e 0x151c1ee88d30002 0x16a201c1830022 0x27fc00c8059018e) (w 0x7ac032827f08d6 0x200c27c800105e2 0x58465e897b0d42 0x6da02dc143022e)) (q (w 0x16403080ed05ce 0x9fc23589ff0032 0x100c02d401983d6 0xb840b0864f07ea) (w 0x58464a83b30306 0x244dc405b8766 0xa84633849b0392 0x27440a782fd0d32)))))) (q (q (q (q (q (w 0x4439882e10a8e 0x150c1fc40618766 0x121c38486f50a0e 0x1f24036836b06da) (w 0x1a842748a790eb6 0x17d40af881916f6 0xbfc398864f0292 0x1bbc371814f12b2)) (q (w 0x584324871b0286 0xa0c13d40c78022 0xb842b080c681db 0xecc0c1805b00c2) (w 0x16e1d98161192a 0x23dc26f83a102fd 0x148a030c3190a8e 0xf84033818115de))) (q (q (w 0x50c36888750ef6 0x21c41ed800080cf 0x220c28d80671b22 0x19e43f8875088a) (w 0x180404c82d304d5 0xa4c14b84dd1556 0x131439786990e76 0x1bb434086750992)) (q (w 0xacc0a786490906 0x220c40488770802 0x25244298875088a 0x165c02d816100ce) (w 0xffc0fd406790fe 0x26603280770002 0x184c063c72f0119 0x23f4419856106a6)))) (q (q (q (w 0xdbc084833a82ff 0xf64246841509ba 0x26742e78a4d138a 0x1aac356869d1426) (w 0x5fc2b7867b0d4e 0x5840a2859709b6 0x5fe47e844511d2 0x169c3ee8511092d)) (q (w 0x354c13c81090e0e 0x7ec0f583e10826 0xa3414c80010f26 0x5fe47e817f0506) (w 0x1c0407480d704a9 0x58451985111626 0x6de02d818182fa 0x2c4c65880d70f69))) (q (q (w 0x25ac18483210a22 0x1954353826903f2 0x51403381b702c6 0x6de02d817d02c2) (w 0x9e43f18bdb0731 0x604370800103d6 0x16c0be81b70506 0x7ac14784f28303)) (q (w 0x13e4083828303f6 0x120c1f085a30002 0x604222851b1b22 0x5fe033805b02fe) (w 0x66463983510ce9 0xa4c14b863b0e76 0x16e40a78649051a 0x20cc43588fd055e))))) (q (q (q (q (w 0xc1a0c0c16111d2 0x1c2c2a085e10e76 0x1164380801b00be 0x28cc4a785111626) (w 0x20ac2cb8161020e 0x219c6b3822f02fa 0x17e2b0805b0472 0x1b0410f88050cc9)) (q (w 0x1b403983c5038e 0xd441b783770b5a 0x181c3008675133e 0xa5c26e8aab0aa6) (w 0x1a9c39786d10526 0x132426285a309f2 0x120c30981430dda 0x17c222851b1b22))) (q (q (w 0x136c2b0817f0302 0x17e033805b0b2e 0x20bfc4451b21 0x26417d418183f6) (w 0x41c3e7851109e6 0x223c2b783e106aa 0x26646986130d4e 0x6de42e89d11761)) (q (w 0x17c0a786990132 0x14a202fc05b00ce 0x1b2c1b883ed0da6 0x58467a8067851a) (w 0x21c40ef4099888a 0x26400084210d12 0x21bc43a887f088a 0x26602f854700b6)))) (q (q (q (w 0x1dc47e844500cd 0x71e314857680cf 0x71c10fc0d905fd 0x5840a28a9f0632) (w 0x4033805b0a8e 0x19e02f854707ba 0xa5c03680730b25 0x71e2dc82fb0526)) (q (w 0x31e35380f9018d 0x21ac07cc1c711f9 0x3644748833045f 0x16c03382e905fe) (w 0x19e04c805f0a8e 0x206cc9d10ce9 0x9561ee8239996a 0x234c12a81c710b9))) (q (q (w 0x26403388191196 0xc4c208405f80be 0x43c03981a080cf 0x12a425c82108133) (w 0x43c27884590e42 0x18e439c81070226 0x193a087c1430dc6 0x3340d841138a22)) (q (w 0x35020d0c1fb01ae 0x1ce40878107087e 0x30bc0a186d10c72 0x44c58981a10002) (w 0x32f417f805b11a6 0x44327869f0bea 0x5840c188cb1032 0x27445f6410f80be)))))))) (q (q (q (q (q (q (w 0x43c108c7310343 0x17c0b081830bea 0x7bc54f8060821f 0x2c6403041ef8a8e) (w 0x7bc19c8547153e 0x44c58987711036 0x1bec65e817300b6 0x17c0c181610c9e)) (q (w 0x14c43f405f821e 0x29343e7405390ea 0x5841f081091466 0x13e402986130df2) (w 0x1f7404c87c2821f 0xf8417d88b1034e 0x18e4259845919ee 0x266182873d0286))) (q (q (w 0x43a0f7cd211935 0x584089805b0a22 0x3474278410f80b6 0x1954275425581d2) (w 0x220c1aa856f0d4e 0x31c33f811e84f7 0x23f46658077051a 0x4419888311ae)) (q (w 0x21d40bf887e84ff 0xa3e61782fa82ff 0x17c2a681fb0471 0x20cc11788828473) (w 0xd5c59a422f91d2 0x101427942e189ce 0x6744d0840702ba 0x2d8417087c506de)))) (q (q (q (w 0x1234000877b069e 0xf94340827510e2 0x14c0bf8ab1173a 0x21d443f88530e52) (w 0x153426d88771012 0x57615986f90d4e 0x5fe4338d670821 0x4fc27980590d91)) (q (w 0x241c21b83ed00ca 0x15840b08099076a 0x12d422281430da2 0x2c742d640598a36) (w 0x15545554099882a 0x5241b7413f8aa6 0x293424684db00b2 0x1cbc09f851b0df2))) (q (q (w 0xbbc17f80990566 0x293428d8445097a 0x1be42a6805b1562 0x50c36882b30e5e) (w 0x5740db805f02fe 0x8e41828635045e 0x166087805f00b6 0x2660b082110be9)) (q (w 0x1dc087c28d0cad 0x26446981fb0002 0x17c2a680590306 0x11d4500825480b3) (w 0x15bc1f68b248133 0x41c357871909e6 0x27141ca87030df2 0x1c6c1fc836e82bb))))) (q (q (q (q (w 0x12ec25b86490906 0x14f404c82ff02ba 0x11143ee820b0a22 0x158447e827f04f6) (w 0x23a402c805b09b6 0x220c0b0869f114e 0x26602f88f911ae 0x3e20aec10907c1)) (q (w 0x58434f883311d2 0x26604c886b1106 0x7ac4ff87db08d5 0x1b6c0328cf50002) (w 0x1114051816108ea 0x16402f887510fe 0xf7c2bb40f980b6 0x280428683af0a12))) (q (q (w 0x11d407080e90362 0x12f402a83e0833b 0x82c0ce82ff00ab 0x6760b0814503d6) (w 0xb744af84f90181 0x23840be87d91466 0x1dc36d84451056 0x6c40fe40c182c2)) (q (w 0x14443b88a01035e 0x3a4060817d88ea 0x87c0b0814508ea 0x17c02d819d0002) (w 0x30607c809900b2 0xccc2888af70c55 0x41c084856f0f9e 0x14f415983e10d4e)))) (q (q (q (w 0x234c44788d10416 0x6760b0828e828b 0x3040ce81450001 0x30602f805b01f2) (w 0x3e600c81570415 0x3e40008c2f021d 0x60c46981130ee2 0x4437d864f12f6)) (q (w 0x17c0b080c102e6 0x1452060c05b00b2 0x5f430b40f98b1a 0x100425a83d50f12) (w 0x21fc22280a3116e 0x16402f805b02c2 0xba051c0c10132 0x19c18a402f80ce))) (q (q (w 0x16402d80a3005e 0x234a017c0c10132 0x2064465885d038e 0xbe060802f10ea) (w 0x130c3a5858b1915 0x29e43ad806d06da 0xacc3a783530662 0xa8c15681430c72)) (q (w 0x1bfc0ed40a385fa 0x18b436c86710006 0x1d841498297166a 0x50c37182b30d4e) (w 0xa8c63388d30146 0x274418282fd0c6a 0x60c39888191196 0xbc00882ff0bea)))))) (q (q (q (q (q (w 0x136c2b081610182 0xe04c805900b6 0xbe0d18b491055 0x16617d806307c1) (w 0x234445d8c4b15b1 0xe342738d2680b7 0x18e1ab81b30c66 0x41c084827709e5)) (q (w 0x42429587ce8133 0x93426e40a3820e 0x2ac422284fb0b46 0x220c02989c51556) (w 0x1cbc37c887f10ea 0x21ec439857f0566 0x165c001888310fe 0x18e40b089248183))) (q (q (w 0x146c16a410f8286 0x219a089c2ff097a 0x218c42f81f700a2 0x1be4087811303aa) (w 0x14600182b30e5e 0x14403382d11191 0x14416888ba80a3 0x21aa028c0c10b2e)) (q (w 0x83c17f81d5038e 0x220c479883311d2 0x1b4415986f911fa 0x165c46b81430dc6) (w 0x132402240c189b6 0x146c087c72f098a 0x111443b82b300a6 0x144060859710fe)))) (q (q (q (w 0xbfa089c00310f6 0x7540bf40fb81f6 0xc30986f901f6 0x3ee0ea80fa828b) (w 0x236441181c710c5 0x2ac4262804482af 0x4fc222851b149a 0x51407d8157008b)) (q (w 0x14406084db0b2e 0x44c309872f0df2 0x3a440d40fb8006 0x7144a7411381c2) (w 0xef408381090f9e 0x44c17f83e1028b 0x21d4467854b132a 0x16c431385c88227))) (q (q (w 0x17c41a78621166a 0x9d428885ef0be6 0x21743078b510d02 0x20640ce80010226) (w 0x304467857f1196 0x1cbc35388d300a2 0x3ec43a86130e9e 0x10c17f40518006)) (q (w 0x10e479864503aa 0x7546a485b705fd 0x17c41b740c191de 0xb2c1c9893b0292) (w 0x12f45b7840f089a 0xbfc46381ef0dda 0x2402180c103aa 0x1be40b0806b000e))))) (q (q (q (q (w 0xc02882b30e9e 0xdba021c3cf09b6 0x73c262829300c6 0x2ac41fc868104ea) (w 0x338402988530e52 0x220c43e887f10f6 0x1be435388771012 0x14e182870f0566)) (q (w 0xfe428280590de9 0x14fc526848d02ba 0x23cc47c88fd0c8a 0x16615986f91066) (w 0xa4c14b8025017d 0x1b1436f822507f2 0x27745588445149a 0x1be4432885f1782))) (q (q (w 0x15fc485871b0566 0x9aa012c3050e1e 0x94031c2af0626 0x14c02c817f02ae) (w 0xc1431a804306f2 0x1440b086490e36 0x961e784db0006 0xc1431a806310c5)) (q (w 0x173c07685a08087 0x67421784310002 0x14e03282b30e5e 0x277448b81650392) (w 0x233c46980a30dbe 0x282c468887511ae 0x1cf438d83cf004a 0xc1432486390e1e)))) (w 0xc0b080510286 0x874126859c804b 0xa3 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1425454),(1,15503671327),(2,222846737750257574251306500102),(5,810744151738220686),(7,10671513712),(8,1761313),(10,98967590600851),(12,318542681237272915438433690629870311317646),(14,118210050277488),(15,12215115830),(16,8782565635006407011434389515264029),(18,102262299164703),(19,121510666362994),(21,8671005642625088069777),(23,166029410254883),(25,8560329705972183711912),(26,91268994965550),(27,1058448728715944075),(29,118208171581585),(30,70427492918818678030581896),(31,8486344543255389225080),(32,12215058489),(33,8486321995566747009083),(34,911230258850787000569763209248),(35,2332742054721878693805620354924578),(36,58830448975883),(38,128649974784033),(39,522480784801194034),(40,13355924648405873598509),(41,492756451074608667916062319045973647810575),(42,8080218893171848118303),(45,104580717454739866810769434),(47,129208119935007),(48,4766938246818667280046804274716786),(51,544967994196099103),(53,126456119214177),(56,842260551895662712),(62,269902968529905427266192924715),(65,1058472920119418994),(67,102816082419832),(68,1058448728716075162),(70,68462706006797076615730122034721865760),(71,64986478135268016132923446),(72,124257364500594),(73,66528238829624),(74,6899870500373311791134),(75,289712427268365160154757791799),(76,8080583697384169791515),(77,124252666609715),(78,1558304301117038618),(79,102815948431406),(80,842268248410013742),(82,10200817688),(83,38385190794772798360790299043072188450),(85,69517662359878709220212767),(86,1058448728111824942),(87,963870386419835014),(88,30789479956497),(92,91277921235013572783104045),(93,819742003263963166),(97,986403780672577695),(99,8356649896469834682718156923093024),(108,100062001070112),(109,3367551376800415157656411500290138221190660130),(117,842258351462817825),(119,117659959230603),(122,873801143792427147),(123,102816485294234),(124,20106845318688828603590038584048320546),(126,127008760717358),(127,247613398103517349159771635746),(128,121510732496924),(129,96721223748137525847638048),(133,129205167054983),(134,94018043199622),(135,68457696234291698519862783501635625040),(136,3724613747799689189566023328769605180508594203),(138,1288079523354763275),(140,12618608857902633320535),(141,1360113478899384334),(142,100617059360865),(143,1360113478899417102),(148,517946396431884314),(153,128657558593683),(155,517967839459205205),(159,202317723639905),(160,981871590655615111),(161,428),(162,66192489085573528425848859),(163,1058448727105191982),(165,1058472918575571058),(166,711649014735487009),(167,432),(168,50583642456090),(169,1053962170175938590),(170,86871888756769),(172,170435509944375),(175,981886979790856219),(177,157232310509594),(178,1288047087694594062),(179,157232310509582),(180,157232243359758),(181,34155844189827211689476125),(182,846779546564911218),(183,118210050777247),(186,66195625441946408410243206),(188,5756041752418271371295),(189,69822365953252905672663086),(190,70730241089740674553659506),(192,8523413677836461826094),(195,12987489730268505505904),(196,10470162465),(198,12986944724889504055321),(199,1360113478899417126),(203,788217356501590155),(204,6368961373795883984928796530057262),(207,7158178974346952171675),(208,819718360542961719),(211,203417369329699),(213,873790146729820294),(214,873792345753075846),(215,873796743799586950),(216,124804368777350),(217,14905419600110310195234),(218,69823362131476081516896302),(220,4766846632606188583719929528860806),(223,819741996754403358),(225,28791431367),(226,14160683078),(230,116561924391106),(231,13208413748962376736809),(234,126458267099233),(236,1414163272303001611),(238,411078048925814595148352666896638757109794),(239,53332220182560),(247,1585320401323089952),(248,126454307012641),(249,1058466320700661899),(251,12214534198),(252,175925618933792),(254,1017933926738837618),(257,117269752556264099083411545),(262,65890921717961775450087456),(265,544997683224977441),(266,1908873),(273,264949393471234821048244518918),(275,17531121683048928624328710),(276,62126366629905),(277,6715326464903621115934),(278,8338914727844826472562),(280,1058448729051603058),(281,102266796662899),(286,8707921672960638042284),(287,579414578187675272741955616882),(288,819734304602423328),(291,7342497225312351914061631659786246),(293,120409073991837),(296,837755300114530336),(297,69521315144014809713918072),(299,53330005327897),(300,70730646787462470421659686),(305,12282224726),(306,15975272211790069760031),(307,118209782309002),(308,175925887369248),(310,170428060852262),(311,58829979648070),(312,3837386685925720252463),(313,842266599142613106),(314,1441218405239021600),(318,96768432914478),(324,30226724568573834835542041),(325,166029410254865),(328,175925887434784),(330,1441218403963764753),(339,579390699135406464953406062624),(340,1540279456911474758),(341,931042135182645058132087799841),(345,413),(346,11806970149549589790752),(347,103366958025214777635823691),(348,7464506124238155085720052270759980),(349,102816485367922),(350,8633859914407843594254),(351,127006882013353),(352,102816619585650),(353,1017933924591100018),(354,102816350888050),(355,837769598330101906),(356,819754100241612915),(357,1035883995898511392),(358,827014676446825722528316203095),(359,1053905542240329827),(364,1035927981531201592),(365,113652751966364216383438932),(368,2292159902540378378306198247325725),(369,15503999171),(370,115461137539186),(372,8338914727845095194738),(373,102816619552880),(374,508960090112991264),(375,124523824041332732282142752),(379,1396146674501828646),(380,170427993702438),(381,2147737614),(382,3758546994),(383,1753174),(384,66524144877593),(385,62128917282904),(386,420),(387,416),(390,20106885893416393068388679796971061282),(394,14362787894),(395,424),(396,8671010165468115255410),(398,8671010148973494280327),(399,69823841746828046554751146),(401,36269877760486248263516184),(402,8043618185727237677083),(403,833266547921461360),(404,14942407690241203429452),(405,7158160946752088260742),(407,517973337956999210),(410,6369256027704488171994453201109019),(411,1414163272303001642),(412,71032915243979706371031154),(414,986382336437338246),(418,1540297598853234713),(429,247606446115881701997610811420),(430,117660226895904),(435,57494912166266087438690674832132268058),(436,4169446102449846444119),(437,1823976541990764550),(439,30226576990133590396829724),(441,10201276503),(442,14362542169),(444,126456051392544),(445,15975668589030485000223),(446,52895744001403356337938458),(447,8634112174265186656343),(450,5829819698970712735776),(451,1277980),(452,1787984033285242952),(453,1805998431794724936),(455,34458297014635613919461382),(456,71032730817071915745009831),(459,29922832695026112912244742),(465,560846487607681651636061303832976388538400),(466,1040432681274703918),(467,990912328974418034),(468,788217355763310625),(470,981870490338172944),(472,1058441029919817774),(477,121510666264714),(479,711617125005131806),(484,711652310518538270),(486,1040455773099180175),(490,8080281956762583310425),(496,2147737626),(497,1058472918307479666),(498,15200662114420499152913),(499,8120623154),(500,1558296054712582170),(501,6899902034917492613235),(508,1630361895557636173),(509,299615645461891783583664103471),(510,66528171483191),(512,6863008512680447655968),(516,1630361895557537869),(517,544746816478765496445239910433),(521,1040428282691068039),(523,1058449279075868826),(524,7564079388915934544008),(525,12765664863547799822362),(526,8486322012607902048303),(527,120410080764061),(531,124258908258418),(532,8523359623643334262918),(537,183623811153990),(538,183623811153934),(539,183623811121166),(540,1040427732599824519),(547,7158048349614041513999),(549,15200626076826045120544),(551,8633913987295756763182),(554,1712272),(558,517970588104065111),(559,2454456318477612331858069003911174),(560,255045874817356928055368753158),(562,573055446647536724749984978595671617896482),(564,128658296356969),(566,299613227610234533879222730786),(567,11437801033612352962591),(569,66195846712790655993757830),(570,120410953375858),(572,118211661160562),(573,69823804902845404135489591),(574,981902380739747986),(575,963886882650996851),(576,1058472920454586482),(577,53332488618016),(578,511804786755282129721090455014657052999714),(589,8338910223695174844530),(591,1441218407722090521),(592,1040455770481967273),(593,188022327492678),(595,986384536400289931),(596,188022394642514),(597,1558295504352788506),(598,50032745693198),(599,4026925088),(609,247605841542286926641138581510),(611,134156257820765),(613,199027308847139),(616,297135835857889432578000748568),(619,14564376781),(622,4021867640762111950892),(624,7932942212797027197024),(625,1288114707726852110),(626,26391433527334),(627,15052993577442286829597),(634,8671005642625087955083),(645,98968060395688),(647,299615948062349129859136684064),(649,544997684231733304),(650,66527433523256),(651,4169432579003828797472),(652,107212987293711),(653,62128917250080),(654,63228026224727),(655,4464621025927824343072),(656,544997684231667760),(658,10551929453568162258958),(659,579414578187675272742492520582),(660,1504264404458881038),(663,85768417280088),(664,134155586650226),(665,56630687907854),(666,1441251946517626912),(668,69823804902845404135481369),(672,194620672491619),(673,194621209362531),(674,194621209395299),(675,129208120270962),(676,68613440138143526198296711),(677,15436898419),(678,15705333875),(679,810744701695393960),(684,842273747646120104),(685,65893098771575330949005467),(686,98967590625448),(691,100957333674372041076719688),(694,4464621025927757226016),(696,12684034080),(698,6936818041063652671602),(701,8523220014803664846982),(706,544988887400505424),(707,10201727009),(710,277330306866150144393750085666),(711,3758489632),(712,86868935581729),(714,15638003880),(721,4464621021529240895520),(722,15906463915),(726,183624683593798),(731,6912933975),(735,2292159902540341538861246558117922),(739,846779546632380530),(744,1666451723256750181),(747,842272098110136459),(748,8634062633022300176498),(749,4685796232327918672648607036915826),(751,842273746907816075),(753,134705409581170),(754,16443400371),(755,6774587281134563412350251209130054),(756,134154512908402),(757,7158178972145177116786),(758,16443416690),(762,102265185058849),(763,1675403390463148084),(764,517946396431851546),(766,1017928977057505394),(767,986391685037965471),(769,788217906391629969),(775,11806753976770831843360),(776,8670811988389457387634),(777,3383355),(781,409845160357371918),(785,8080367511959618904096),(786,8486321981818354917418),(789,58830449360938),(790,14315123789751604543522),(791,59380809293866),(792,96722736412686121257336864),(793,15089887040847405711394),(794,3449143),(795,481941791085092944),(796,3514655),(797,3547451),(798,833264898855452814),(799,12415631392),(800,1630361895557619754),(801,1544801199621603384),(802,8053784608),(804,3408030),(805,517946396431958049),(806,83569394024480),(807,10604478497),(808,10469965857),(809,8523413693229625057414),(812,1035928529408180358),(813,98967590600871),(814,87421711687819),(815,819741997626818590),(819,14647165183078376472610),(820,14794739135668052885538),(821,62126433763345),(822,3187043),(823,100065759068192),(826,4026990624),(827,247605539200129040543652315146),(828,32438814507037),(830,986391134678106271),(831,3383599),(832,66524144861216),(833,1396148323769171987),(834,56524034363531698291957874),(835,3547439),(837,13208332681419566800943),(838,3187015),(839,3579078221850168524829),(842,120410080534685),(844,3547447),(847,10604183585),(849,1058473471284658290),(855,3547457),(856,3252597),(857,2332724718724998253256490438705158),(858,62126165450784),(859,3285347),(860,121508585685146),(861,126453501706273),(862,11806600820294681067575),(865,711649014735487006),(866,62129386946608),(867,120409074057373),(868,93468018745393),(870,91268995489841),(871,3481935),(872,3514703),(874,8670987648018593210506),(875,1035908187906162790),(878,50029926801427),(879,13208413754460270772294),(881,3514711),(882,53332421509149),(884,126454441230369),(886,544988887064903712),(887,3514715),(893,13087522849),(894,58639839069350577686233202),(895,1441214007192518703),(896,80273610948720),(899,80273610948728),(903,3449191),(904,8523287577596651708530),(905,990912328102273183),(906,851283145856974962),(909,3416427),(910,4464621029226963460152),(911,3481963),(912,5839142982),(913,15503999111),(916,102260487438368),(917,33853944681719847509622818),(920,12214255649),(922,819685921862836256),(923,1099002566443196530),(924,157233317142554),(926,3449203),(928,13355960682153648021546),(929,100615985168408),(930,8523220008206595080326),(934,15705358563),(936,31133049948863736691679246),(937,10551929453568162258970),(938,788217356501598353),(939,981838050986557469),(940,396364600662482975),(941,157232243359751),(942,8486484121854327742506),(943,7748434218219788238904),(944,4026990640),(946,1585350638228439072),(949,66195846802871445708161179),(951,127008761127078),(952,990912325082046578),(958,100059585044512),(961,10469900321),(964,837753100084912186),(966,544997681010171936),(968,6899902034917157068915),(972,986407080079450226),(974,1099002568590942322),(979,842274297670066290),(980,846779546565165170),(982,842274297670320242),(984,124256962101362),(989,62126433886240),(990,581890458266250536891381235826),(997,716158662817661048),(998,1040455773099319471),(1008,1441184320109936669),(1009,96768768655499),(1012,13577312604388730839117),(1022,124257364779122),(1024,517946946456313882),(1027,6715330999292930342966),(1032,842269899086766219),(1037,80273610948704),(1039,69520097474238018390523960),(1040,963870386017157263),(1044,127243907139973097386860582),(1046,16375767154),(1047,990912327095312498),(1048,102816283877533),(1054,74055451266559894323773554),(1058,71031291804385585078034547),(1061,6899902032168378056819),(1080,117660227149882),(1104,990912328974811250),(1108,886435798775263908915116384346),(1112,157233317150751),(1113,100953940049995807582715918),(1115,107214867447922),(1116,842273747041992818),(1123,70730241085215083955568755),(1130,6936818044912748806259),(1138,16376160370),(1139,69823362077433436214272115),(1147,1058473471284396146),(1149,846779546565034098),(1151,856725237389422654143160631322),(1152,56524034345510701504708722),(1155,1504264404458881094),(1159,79172891189297),(1163,126451421356128),(1164,126454038577241),(1165,69518842983037269615321177),(1167,842273197487636595),(1168,10201464921),(1174,873801142785794205),(1183,7158178969947428929650),(1184,124806851977354),(1185,71032509456158976296632434),(1186,1040428282691272873),(1188,102266795671609),(1190,3481959),(1191,120410617389210),(1195,188023401275474),(1196,3547423),(1197,1058448728514674830),(1198,269902968788123804504984715298),(1201,8670811988390866919538),(1202,1441214006924009504),(1203,981870488190722141),(1205,85769423659067),(1206,87971601735822),(1208,119854821253149),(1211,1053963273782313164),(1212,11142315338119512449038),(1213,10604380193),(1217,4169401058204483706912),(1220,842273747042017394),(1223,1585320401255899168),(1224,102816283861146),(1230,3514721),(1233,103366643761299),(1235,9865789498),(1236,6862904954082770862138),(1237,3481903),(1238,1035927976296177703),(1239,1058472916629209118),(1240,14765744323),(1241,981870487184031777),(1243,8338910223695779127410),(1244,8671010163816297185394),(1245,3449175),(1247,120410617364555),(1250,1585329197751664672),(1256,12214599737),(1262,108203325485551235583762470),(1264,61146921975065661993044060364001869858),(1266,842260551895662682),(1267,7261682063565781206096727329161263),(1269,1062978718233223343),(1280,1053963273782313099),(1284,13208413754460270542886),(1285,1053968764360220768),(1288,1058466319626903691),(1289,3481969),(1293,1504258906229702670),(1296,102816753819802),(1300,1657386792259026961),(1301,10201014327),(1302,1040427732532715665),(1303,1657386792527921199),(1304,1179729),(1308,7158183480145334190214),(1309,129207784136843),(1310,129207784038539),(1311,9664659489),(1313,1040455770481934478),(1314,102265050841121),(1315,103915594293390),(1316,747785303825726813419417763887),(1317,13355929156955450859567),(1318,1585329197751697440),(1326,9664077871),(1329,10470228001),(1331,12148154512),(1333,3023159),(1334,1058442130840871051),(1337,129207784399021),(1339,711653962940539014),(1354,2028466291749516060052333485178886),(1357,716158662280880270),(1358,1693419987324829721),(1360,1657386792527863856),(1361,986376289995956366),(1365,1657386792527921249),(1368,1585333595798052896),(1369,134155183431741),(1372,725166959234351120),(1377,36271648796553706417479720),(1378,83572548304929),(1381,12322934004627232448586),(1384,202317723697169),(1386,8523413682232025497734),(1389,15772180650),(1393,129205704024239),(1394,7158129430352400441490),(1396,1053908291220725859),(1408,1540294300586934359),(1414,1657386792527863855),(1419,842260551895662704),(1421,87971601793039),(1425,100066027577372),(1430,1540294301392265303),(1432,1062970472500002995),(1434,15089945614031377539106),(1435,7158183480145401471146),(1437,8670987616130876784779),(1439,1022419930287661190),(1440,12323339334091656667223),(1444,1360149213027319846),(1448,1693479915943264352),(1451,1540297598853333017),(1452,106664641511558),(1456,1040455773166362759),(1458,57128644878783260614418486),(1460,8633913992245169840270),(1461,9002839869819446337689),(1464,7158124910807975280774),(1466,8523413684433464967302),(1468,118208171425816),(1469,128653464518689),(1471,127558851780647),(1472,11437499272096421175334),(1477,1040455773099180166),(1480,981886980864598043),(1481,8670757939147554734219),(1482,127004733890631),(1485,1053962723422060682),(1487,129207784300717),(1492,716157561896435770),(1495,981868288160776281),(1499,7158178969948368552070),(1501,8634062633022300250250),(1504,8634112154473641828406),(1513,792729753027223687),(1515,6457072074813548388382),(1517,11812593799),(1518,129758144512139),(1519,12987210442765882359836),(1521,7490215850328657715346),(1523,13355929156955920621615),(1526,63225878478903),(1530,127008760987814),(1534,788217906391654539),(1536,127558851551271),(1544,981871590655615114),(1545,819742004003143814),(1546,12617998483),(1547,124806650757288),(1550,65893947393870761792094364),(1552,8670843516337842946223),(1556,102815747006621),(1558,9664471121),(1559,86867861430287),(1562,102816485359770),(1564,118209781153816),(1569,846779546028318867),(1573,119853948862539),(1574,8043483057952845250653),(1575,98967590600800),(1579,1035927977906790439),(1587,1396146674501730335),(1590,1950125162796302374),(1592,1058470169058599051),(1593,503637843795665278203456558679590902759458),(1594,109411956121223638827786285),(1597,129206173704365),(1599,11585037196439035723823),(1600,124807254859944),(1604,100615582728278),(1605,113652751966364216383176756),(1606,117660026396761),(1607,1585388572453380128),(1609,657601420891267097),(1610,119857371365409),(1614,1504242962169978911),(1622,100065222270992),(1625,3506223),(1630,10604445729),(1638,873798944500736138),(1639,842259452384034912),(1644,102261091606586),(1645,108203325485551235583762519),(1646,100615582728222),(1647,13872496536165609562167),(1651,1062978719843836079),(1652,33853022344527157685223464),(1654,12765628837499559469085),(1657,1053944574902657067),(1660,83570400698401),(1663,126451354099783),(1665,5608458783281008812048),(1673,119853277724753),(1675,986403777719517217),(1676,86867928817694),(1677,66195846811884692344004763),(1679,113643491678320666228826199),(1680,12987052816778924843040),(1681,12987052816778589241376),(1682,1040455771018895529),(1686,842260551895662620),(1688,986391134678147211),(1690,819742001720664094),(1692,7158178974346951868550),(1693,1040455771018879144),(1695,85772108242972),(1700,14362214489),(1703,102264782405665),(1706,13356424553465291472938),(1707,12322934004627232448526),(1709,86871284777103),(1714,100066161795102),(1715,12214730809),(1720,1540287703315832914),(1722,118209781375006),(1728,10604118049),(1736,4464621025927287398432)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576113 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16620485b30b91 0x18e22281111499 0x202443b8b910a1e 0x1be4439887b1106) (w 0x50c36886390566 0x28e43a8003004a 0x143c25e8c89175d 0x22f40358007118a)) (q (w 0x23244608067064a 0xc051815f022e 0x323c1d34067804a 0x220c43b850f10e2) (w 0xacc37c887f10ea 0x28e012800310f6 0x235c0a186d11681 0x14441d382ff11fa))) (q (q (w 0x41c47980990fba 0x253c3e740998212 0x253c27c8bde817f 0xacc37c8475074e) (w 0xbfc25e86228183 0x28c04c81090182 0xc0128067020e 0xc0a288ce8133)) (q (w 0x2fc012847505fe 0x28c04c81070212 0x961f08067020e 0x19e319874b1915) (w 0x2662138a01035d 0x293425a84f91285 0x1fc00040a3938a 0x146c087848280ff)))) (q (q (q (w 0x1b8c59640bf8566 0xc37480c18286 0x9400882ff02c2 0x3b60128161192a) (w 0x3ee4798b2d1191 0x1b42db84c11529 0xbfc255853300e6 0xca416d41098022)) (q (w 0x5441f4845b07de 0x50c37782b30e9e 0x43e35b87470e12 0x16b40848329056d) (w 0x1b8c3688709021e 0xbfc1de81430dde 0x16b4084410f8022 0xbfc1de809d07e6))) (q (q (w 0x43c2a241098022 0x234c2bf86df0212 0x325400882ff077a 0x60c465881902c2) (w 0x1c3c0a186ef0da2 0x130416d4109860a 0x141c37886b10712 0x141c1c586f2821f)) (q (w 0x43c2d987e88227 0x1cbc25583e9090e 0x50c37782b30e9e 0x1ba40768108821f) (w 0x57c0b0869f0006 0x84a076c0250306 0x42600882ff0982 0x1ba4008814505fd))))) (q (q (q (q (w 0xaaa08bc18302c2 0x1b435985d3087e 0xbfc0b4875b0946 0xacc3a7872f0022) (w 0x4240a186e30c72 0x15fc0c188cb1032 0xef4182870f0dbe 0x4417f81610dd2)) (q (w 0x1c242cb8544828b 0x10fc20c832912ee 0xfb40a684330072 0x116468b84ef025a) (w 0x5a42db84a300ca 0x1b8c368863902e6 0x1b7c4bd8cbd0286 0xbfc1de83050e1e))) (q (q (w 0x58432787710022 0x1a7c37488d3028a 0x21d408b88cb02c2 0x60c0bb81010006) (w 0x7e2012c0ed004a 0x59a01cc30f052e 0x1e6404c40ed80e6 0x28c25a84f90e9a)) (q (w 0x26623a851b149a 0xacc39783a3095d 0x45e26b83188203 0x2342096c39f05c5) (w 0x8c504404d809a 0xc1438781d705f6 0x5160d4838e8047 0x88a0a6c4c905d9)))) (q (q (q (w 0xac415280470786 0x279c17c82590b06 0x21ec404887703a6 0x1c3c31a887d10a6) (w 0x12c2944047860a 0xd12025c06d02ca 0x354326406d8c86 0xef409f85e682af)) (q (w 0x12ec25b8445149a 0x57e51d8b3a82bb 0xb2a0b0c7890e51 0x1a342b3416788ba) (w 0x1fbc0a981698406 0x5fe3f981430da2 0x28e051815d05fd 0x1b442cb868f12e2))) (q (q (w 0x111444182b30e5e 0x5760a1899d149a 0x22840be80cf17c5 0xf5427c82ff074e) (w 0x146c24186ed0792 0x43456d40cf8ffe 0x5f600b800d0026 0x18aa0cecd19077d)) (q (w 0x1cf42f08459137e 0xf4407f41a3860a 0x6a6163853081ff 0x20dbc1b115a9) (w 0x7a400041c7846e 0x76e0f6800083af 0x20f0c1e10001 0x9e40004085810a)))))) (q (q (q (q (q (w 0x7b6140800083d3 0x20fdc2350001 0x20400041eb83d6 0x1ee03d80008103) (w 0x20f1c1e30001 0xa6c0004203853a 0x83e52380008417 0xca108ca6d0001)) (q (w 0x27ac000403384c2 0x8762a480008427 0x210fcb710001 0x9845ba42238f22) (w 0x8be4a28000844b 0x211acb370001 0x1b54000423795ca 0x9364ad80008473))) (q (q (w 0x212ac54f0001 0x28e400042598fc6 0x9de5ed800084d7 0x213ccc430001) (w 0x31c4000427b8ed6 0x8f6130823c84ff 0x2140c8110001 0x984293428f9a76)) (q (w 0xa762ba80008537 0x211fc261047d 0x104c00042a596c2 0xab630180008557) (w 0x2005c00b0001 0x22400042b1882e 0xade5cf80008113 0x2163c5d70001)))) (q (q (q (w 0xbac00042d191ce 0xb6e673800085ab 0x216ecc210001 0x67c00042e38c62) (w 0xb9e6988000833f 0x2175cd1b0001 0x2f5c0004095812a 0xbc65c9800085db)) (q (w 0x218ccbd30001 0x258c00043258942 0xcc613085da8653 0x2199c7cd0001) (w 0x3d4000433b8f7a 0xdb65fe800081eb 0x2085c10b0001 0xc7c000431d863a))) (q (q (w 0xfe01f8000863f 0x2043c0870001 0x1a14000437195c6 0xe2649f800086ef) (w 0x208ec11d0001 0x65c000438b976e 0xdf61be8000832f 0x21c6ca430001)) (q (w 0x1bf4000438f945a 0xe5627a80008727 0x21ccc4390001 0x5ec000416f82de) (w 0xe7e1f5800082f7 0x21d0c3a90001 0xdec00043a396d2 0xe461c8800086f7))))) (q (q (q (q (w 0x215ec2610579 0x98416c43a78eaa 0x7ce0f9800084c3 0x216cc63d0001) (w 0x102c000425384a6 0xae01580008753 0x21d7c4a70001 0x4417f40018032)) (q (w 0x16dc06883728033 0x1940b880b3043e 0x1b4400c81731436 0x13fc04e421f8286) (w 0x5cc4108170813b 0x6405f43b38022 0x1fec68c80bf8e3a 0x1ffc3f887f30b2e))) (q (q (w 0xbcc0128d650fee 0x7e41418276877f 0x1c7443f43c38d4e 0xd21e2c87510f6) (w 0x1a645c0858f0392 0x336405f43cf829e 0x21dc43a887b10fe 0x2fe2cb83fd0626)) (q (w 0xf3c14c80810f25 0x160426e43d18b1e 0x12bc36285cd06a6 0x120c24683d10332) (w 0x165c17983790c8a 0x235c22288f311d2 0x18ec309872f11fa 0x1a5407d43d5829e)))) (q (q (q (w 0x643288acb07da 0x50c36886e307aa 0x220c46b88fd11e6 0x1e2205fc3bf017e) (w 0x144c17f80fb81aa 0x21fc43d8875078a 0xf1617989491106 0x1a1c10c8287031d)) (q (w 0x74c2bf814f061a 0xa4c1a88066831f 0x1a0433a874f052e 0x2de2033c3130566) (w 0x15b428f82ff099a 0xefc17983950626 0x1eac1ba806c850f 0x245c033406d9156))) (q (q (w 0x21d414bc8191196 0xf0a143c0bf050e 0x3c380830d8566 0xbcc1ca8313050e) (w 0x32c40f4287877e 0x64425e80a501a2 0x32c40d43c38032 0x245c1de806d01a2)) (q (w 0xc4c1e188cf11a6 0xe5414380110032 0x1f2a036c3bf05e6 0xec156837501a2) (w 0xa1e3ee87931572 0x9042c0824f09b9 0x22c14c8a2915a2 0x1cbc0ae848d050e))))))) (q (q (q (q (q (q (w 0x165c15986450906 0x2fc47e88d7088a 0x23cc0be83bf05e6 0x23cc222821f00da) (w 0x5f403688d711fa 0x1b61df82f3072a 0x1b4045c2f306f1 0xc0c24984dc82bb)) (q (w 0x162437f8353161a 0x1a9c3978261097a 0xf1415985150126 0xefc25e831305e6) (w 0x165c036815d0032 0x233c0c788d282bb 0x57443a88191196 0x57603680bf0b2e))) (q (q (w 0x1c3c34181450d15 0x1bc0a783050d32 0x22c00c875100ea 0x23cc62b8445051a) (w 0x57444188d711fa 0x2fc2cb82f300da 0x22e1a784ae80db 0x1a6405fc1d304d9)) (q (w 0xbda0a2c313029e 0x344380409b8136 0x5f60cc80c682bb 0x63e2ab85510bb9) (w 0x2e041a881cb18e5 0x21ec41182af06a6 0xbe20ccc6ff017e 0x69410c8c7303a6)))) (q (q (q (w 0xe04187830b066e 0x666157818f0332 0xe9a0e9c45909dd 0x64c068877b1352) (w 0x87e43a8d4f148a 0x8aa130c10706f9 0xa1e3ff87f1097a 0x2322115c22b0fe1)) (q (w 0xbde45d820d841a 0x21d40b080d506b9 0xd7602f81618fce 0xbcc3ff8d3505f9) (w 0xdf6157806d00be 0x37c0f980e5036d 0x65c06f81b683e7 0xf4414c8d02877f))) (q (q (w 0xefc020866f1242 0xec17981df01ca 0x1e1414c858e8787 0xf0c1eac9d111a6) (w 0xf0e179803b1462 0x259c1d68229070d 0xf3a114ca310906 0x8a404080d50082)) (q (w 0x184c35383c30c1e 0xbcc1ae837d03e6 0x3941df41f380da 0x23f40be83d08453) (w 0x15842cb86ed1066 0x53c31d8613050e 0xabc182873d031e 0x1b402f82f306ba))))) (q (q (q (q (w 0x28c417983d502fb 0xa1c09283a706fb 0xe9e036805f05e6 0x5f429683130c89) (w 0x20430781ef079e 0x184c1be86a70df2 0x17c179835d050e 0xbfc1d3817d80da)) (q (w 0x28ac1198b6a874f 0xec41e7800b0612 0x13c1c780810bde 0xbdc14382af06fa) (w 0x17c1ae82ff074e 0xbfc0be82f300da 0x5f409681f282fb 0x34d45f6417d80da))) (q (q (w 0x1f9c17981f38ffe 0xab2119c06d00be 0xff451f808104c2 0x8cc10f826182e6) (w 0x32c383417d82fa 0x1f9a0cbc19701a2 0x8ce3ff8d3517da 0x5f4441878d10fd)) (q (w 0xbcc1898734855b 0xd7615682af02fa 0xc3c185835308c9 0x23f435a87bb060a) (w 0x165c1ae883311d2 0xabc0be806d0ac2 0x93c58642ad855a 0x1cbc16f858b06b6)))) (q (q (q (w 0xacc3b080930a2a 0x21c443a828d0316 0x5f4404887710fe 0x2fb418982ad0022) (w 0x119c2f0435d8626 0x19b40e8854106d6 0x8640d9862d05f2 0x18ec39e833703b2)) (q (w 0xe04187830b0d32 0xabc5f6814f060a 0xd74441883311d2 0x15842cb82ad0032) (w 0x14e20bec17d00da 0xce43c487a10962 0x26bc17980df01aa 0x1b40be854700be))) (q (q (w 0x29ac2e541b39106 0x16c42be892104da 0x1a8c23d81c90506 0x12c4108827f17ba) (w 0x35419c81b70082 0x3f417988b701be 0x17c0be89af0a8e 0x66c07741d980da)) (q (w 0x6e40af829f01df 0x20c3d880bd035e 0xadc5c581e30cb6 0x95a041c54701fa) (w 0x76446b87b90506 0x37c06a81b704fe 0x17c4d780fd0106 0xbcc03688b70a8e)))))) (q (q (q (q (q (w 0x21c44c1408382fa 0x252443f88750366 0xcc205ec08305e6 0x57e2a3848101be) (w 0x3524142835101f1 0x1ad434086751056 0xf5c28a40f98626 0x3e44698d490dda)) (q (w 0x3e618982ff0d6a 0x26bc041815f0ac2 0xbcc036817d00be 0x1ad447e40bd817a) (w 0x25744f0415f8106 0x1df4397844b06a6 0xa3447488330566 0x57c187830b11fa))) (q (q (w 0x165c05e888311ae 0xbcc03680830ac2 0x24c34c809a817b 0x15f447b409b829e) (w 0x151c04d85150392 0x23dc104803282bf 0x1a5a019c547042a 0x9b419c82250386)) (q (w 0x26bc0e480cb01a2 0x5f4041854700be 0x6a20d9c2f300da 0x6ec11e80cb107a) (w 0x26bc0d98bf5037a 0x20c2a388b700be 0x6a6179806d02fa 0xc4c0d4837502bd)))) (q (q (q (w 0x5f403680bd0022 0x6dc508847c82bf 0x32c06880c90672 0x2940d48309020a) (w 0x57c46b86510322 0x22dc02f89af022e 0xcc05e801102e6 0xbcc036817d0106)) (q (w 0x94401d878e80bf 0x20e10f85f480db 0x2f617980250465 0x11447640c9878a) (w 0x1be446888f511f2 0xe1a022c2b30e5e 0x13c408381250bf2 0x55c0f782fe824b))) (q (q (w 0x178422c812482bf 0x49615783050e7a 0x183a021c04311e5 0x49427c851102be) (w 0xbcc02280430a7e 0x32415986f90d4e 0x9ba092c05f017a 0xc4446484d10772)) (q (w 0x27142228bed0c0a 0x12240c782b30df2 0xc1439e85dd0bc2 0xc1c38d83f9055e) (w 0x5f617980430a7e 0x5f60be856d06fd 0x17cc558805119d1 0x5f447e82a7039e))))) (q (q (q (q (w 0xacc37c815f07f2 0x1224183871b0e1e 0x10c29f85dd0bc2 0xabc182873d05e6) (w 0x49417980450342 0x10e06480bd00be 0x231c028c1070251 0x440b983af0266)) (q (w 0x5cc02881708193 0x20451888b280a3 0x50c368805100ca 0x10c04180c90022) (w 0x23ba028c05f017a 0xcd440040bd859e 0x18ec15986a704ea 0x326157805f029e))) (q (q (w 0x17c179804710fd 0xc4c05f404780a2 0x1a9c47a88ed0332 0x53c31d86990566) (w 0x14402f83050e7a 0x2fe0218019008e 0x2fc092c2210c95 0x1440218019008e)) (q (w 0x10c00181608087 0xd540cb87dc808f 0xc0648a2b1aca 0x11c5f6831305e6) (w 0xc0f940518086 0x144041804305e6 0xe840658586817f 0x98405f40c98102)))) (q (q (q (w 0x6fa028c0510106 0xbcc02180510006 0xbe0d2802e8007 0x2fe47a828d0569) (w 0x25943c6808d13a1 0x1cbc3538561051a 0x53c343802f0566 0x236179877d06a6)) (q (w 0x1a0407c803b14b9 0xd5404687d911fa 0x10c2b082f30efa 0xe023800300a2) (w 0x56c24e80c508fd 0x2c32021c511129e 0x162c2f9835b0b6a 0x21c466f86ff0c1a))) (q (q (w 0x1a9c17988831292 0x21dc159874f0e5e 0x62c43a805f10fa 0x21fc00c801110ea) (w 0x53c343802f0006 0x494026404780a2 0xc028804700be 0x1f9c07d88708007)) (q (w 0xbcc43a80250802 0x146041804790fe 0x20e02383c50be9 0x16d45a48b7f0b39) (w 0xb7c046c35b0436 0x1d84049857d0b16 0x220c4a4887119be 0x4443b880905e6)))))))) (q (q (q (q (q (q (q (w 0x62c43f8051051a 0x53c34382b30e9e 0x21f443a83070e36 0x20c023801900be) (w 0x11242cc8434808f 0x1461458ad100d2 0x1fcc034c57f00cd 0x20e3fb87ff0fbe)) (q (w 0x209c234806711f1 0x1dcc034406791ba 0x1a0414c878b0f0e 0x34fc3e8850e80d3) (w 0x35401d87d50f9e 0x1a9c18987e100d2 0xa6412b40698566 0xec1dc879309a2))) (q (q (w 0x263c27d87dd04de 0x23240ab816b088a 0x23cc41988d70c8a 0xbfc174806911d2) (w 0x20c03382b30df2 0x11c01282f30e9a 0xa5a033c05f0006 0x74c39040698ada)) (q (w 0xef456584f907da 0x235c32282cd02be 0x19c252806911e6 0x1be400180470106) (w 0x940a186d10566 0xa54674406780be 0x13f427d878f1562 0xba40ab803b118a)))) (q (q (q (w 0x234c37c874d0006 0xbcc6b382510ff6 0x9d41a886810492 0x17c15986a711fa) (w 0x1a60338047004a 0x24c207849308d9 0x35246908d2319be 0x9241a8806905fe)) (q (w 0x23f46b3868104ea 0x19c41588ef11a6 0x1be4353804705e6 0x1c72033c2b30e9e) (w 0x1fc43fb869f1aca 0x347c5a840698032 0x14c455185ef03e2 0xc4c17e82a10936))) (q (q (w 0xacc3a7874d0006 0x2cc02f80190022 0x1a40b980c902e2 0xdfa041c2f3004a) (w 0x20c32888d71546 0x17c17980690192 0x19c00c8173004a 0x3161b6815c8107)) (q (w 0x1e0c3fd800f19f2 0x5cc012808311a6 0x1a43fd408380ce 0xc0c2d884c680d3) (w 0x1bfc2f7834f161a 0x292425e83130126 0x1a9c179828d0c4a 0x53c34382b30e5e))))) (q (q (q (q (w 0x11c04182210032 0x19e02f8067009a 0x19c477814511f9 0x33c0bf40678106) (w 0xd442c78d190b7e 0x1f7c3f9814d098a 0x8ac32f8d650ffe 0x17c3f882870ff2)) (q (w 0x22dc2b08025008e 0x20e00182f300ce 0x1e143b684cd0a3d 0x206a067c2290076) (w 0x204155865d1536 0x33c17f856d0f0a 0x1f841418299070e 0xacc35383130d02))) (q (q (w 0xec4878534819f 0x35435e403b8452 0xbcc01d87dd06aa 0xee46b82b30d4e) (w 0x356322819706e9 0xaac0cd84730d99 0x90435e82f70102 0x19e41aa816b0506)) (q (w 0xec17f80d50fba 0x33c474883311ae 0x11c17982b30d4e 0xc1798067116e) (w 0x31c46b403b8106 0x1a1c017828d0f1a 0x11c01d82b3029e 0x96201dc0670ac2)))) (q (q (q (w 0x1a64141870102b2 0x23f40a78681061a 0x1fec00782f31ace 0x1b407c4081804a) (w 0x359c3fd80810162 0x11c179803b11fa 0xee0338561004a 0x7242ce853d0135)) (q (w 0x170c36486cd042e 0x54a036c3070e36 0x19417685290ee2 0x1d8455985cc8103) (w 0xc0c27c808100da 0x12f404985ef1a32 0x1fc434f8d6519be 0x64179864f12f6))) (q (q (w 0x1b44159874f0e5e 0x14ba036c04d0286 0x19444d984ff097a 0x9b409089d1070e) (w 0x7240ed84730356 0x3244b681710746 0xbcc03388b700da 0x1a6400c81730006)) (q (w 0x9402f803b029e 0x124c2e0858480db 0x1d1c2a185f717ce 0xd4c31686690cda) (w 0x1bfc2c5809306a2 0x1f7c3f98cdf097a 0xbcc3f8869f1aca 0xacc3a786a70032)))))) (q (q (q (q (q (w 0x31d2041c3070e36 0x198c33686670a86 0xfc41b7409b8cc2 0x2c61108a4b0b3e) (w 0x124c05885b3012d 0x1c6c28a80930b12 0x12f409f8303060e 0x65204bc2b30e5e)) (q (w 0x232c04d84c30602 0xd4c028806f012e 0x72c0e8835506a2 0xa345a486ff12f2) (w 0x642b0802f0626 0x1a1c159872f0d4e 0x1c6c0a186d1029e 0x25e0268221060e))) (q (q (w 0xfb434a86411191 0x18cc38585430b42 0x20cc474835106a6 0x1bfc17a8c7e8137) (w 0x19445a481cb0136 0x1b41108083012e 0x1a9c343863b0e36 0x11c159814f060e)) (q (w 0xc0338561004a 0x1b602f803b009a 0xaa2041c00f0189 0x1d7c2c68459076e) (w 0xa1463f82a10546 0x18ec28a80190706 0x130c17e4097829e 0x1d403781cb06a6)))) (q (q (q (w 0x25c15e84e50ec2 0x20c6598cf30dc6 0x359c3fd8d4919f2 0x2384469878311fa) (w 0x44026806d1056 0x11c02f803b02e6 0xbcc0338561004a 0x15340c040038006)) (q (w 0x1a1c1a880da8077 0xa340a787bb0d6a 0x206446888d30442 0x14c2023c0031196) (w 0x17e47281b1035e 0x19e00180250fc9 0x1b608d8c01086d 0x1ffc28d84cd1871))) (q (q (w 0x19c3ff86ed05fe 0x943fd87f1088a 0xc5404781f680cf 0x20e033800310d6) (w 0x20c0738c8d0a35 0x214227408f80ce 0xccc035800703ae 0x3443da40078a9a)) (q (w 0x844380830d0642 0x23c47e800f023a 0x19c04180e7000e 0x19c001801e800f) (w 0xc073885c803f 0xdcc54e87aa8107 0x25e46b891701a6 0x7ac01d82111281))))) (q (q (q (q (w 0xc42e80970302 0x20c17f82b30e9e 0x1e003806711a6 0x20e03380e7003d) (w 0x21c425f83530645 0x3644362820105ae 0x111435a87bb0a36 0xa3404182ff0006)) (q (w 0x20cc080409b800e 0x2c6222828d1b22 0xc6c05340c58ac2 0x94425785010612) (w 0x1ac32e896b0fb2 0x28c421e80e30e02 0x20c17f86ed03de 0x23f430986f91562))) (q (q (w 0x21fc470882b003e 0x7e04d8067001e 0x20e19080d30f55 0x234c46b86b510ba) (w 0x19c0018007003e 0xc8432e8250800f 0x34c07187b50e02 0x39c17f86ed1462)) (q (w 0x23c433800f11fa 0x196a00fc0670006 0xf8c5ee86530b7a 0x98a047c5471372) (w 0x2174159874f012e 0x19c00f88d30006 0x235c190858e8137 0x206c12c82830f56)))) (q (q (q (w 0x3740f580e301a6 0xc00f885d00ce 0x11c43a40a78136 0x29c04d8561003e) (w 0x374047881a808f 0x26c073804701c6 0x1c00f800310ba 0x35c398400780ce)) (q (w 0x1fc465e806b0006 0x9400380030e62 0xc66e8730803f 0xea410182f0808f) (w 0x440f582d1008e 0x1c65e80030e62 0x4dc03e4047935e 0x15cc0e4853d09ca))) (q (q (w 0x1acc15483b50af2 0x15f4036806f00ea 0xa3458686c5082a 0x1b3c37184f9008e) (w 0x4242c2872f1356 0x26bc30983170286 0x1fcc3ef87e70b2e 0x643f884bd1a32)) (q (w 0xec0404047800e 0xc39881730002 0x13e400883170d9e 0x9468c87ff0b0a) (w 0x1d82000c0070032 0x162c0ee831b06a2 0x2c3411086c50b6a 0x284c4d58001051a))))))) (q (q (q (q (q (q (w 0x34640238b7b062e 0x1ffc00187f10c9e 0x1fcc3ef87e7000e 0x25ec00f8561004a) (w 0x34c2c34001800e 0x7e00180070e62 0x1c00180d30e61 0x37432e832a8077)) (q (w 0x11c01d8a62808f 0x1c398800101c6 0x7c000403b8006 0x6143da40018076) (w 0x38c02387d901a6 0x7c0698ac4803f 0x1cc401280010ff6 0x1a000c003000e))) (q (q (w 0x1aa00fc0010df6 0x4c006888f0e8a 0x1cc4000801f002e 0x324a000c0070006) (w 0x161c05280e30cba 0x1e19680008007 0x442584e30d85 0x181c56184d0803f)) (q (w 0x14042e683d303fe 0x2934079813f0a06 0x111455589070a36 0x359c02089d11646) (w 0x1be439786cf05c6 0x415983170d4e 0x16c412583ed0c9e 0x71c2a582db0b5e)))) (q (q (q (w 0x28c28d40258002 0x193c1718d6713a2 0x71c2cb84db0496 0xacc39786f90d4e) (w 0xee00083170d9e 0x4bc141864f095d 0xd1c1a6834f05d6 0xb8a023c001038e)) (q (w 0x193c43188f30626 0x940e3824b0076 0x9600082b30d4e 0x15642e682031461) (w 0xb5415980470e5e 0x16c40f480010506 0x152c16d8391056e 0xee0008025038e))) (q (q (w 0x1ea419482c10e29 0x40e380250076 0x10341ab872a804b 0xcbc13a83590c56) (w 0x1f6447a80bd039e 0x219c41588ef11fa 0xc5c4a682b30d4e 0x2ac41708a4c8077)) (q (w 0x2cc2023c68104ea 0x1b1c288894f0b4a 0x40978365083e 0xa8435c84f280cf) (w 0x431581a307da 0x14fc02388f280db 0x69c03685511782 0x1be43538b9b08b2))))) (q (q (q (q (w 0x1b6182873d0566 0x111436280290d99 0x25342bf89dd0392 0xf843ff406f862e) (w 0x11a037c06f00fb 0x218c479882311b2 0x41c09d833d00de 0xacc37c86a700da)) (q (w 0x40338387042e 0x17c41ac80fe808f 0x144c02c85690be6 0x282c5a8803904ea) (w 0x232c40c89d1122e 0x11c42e88d7119e 0x11403383870076 0xacc3a7872f0d4e))) (q (q (w 0x9418b871f129a 0x11e00081fb042e 0x11e02380670c9d 0xbbc27388051669) (w 0xacc0a683130636 0xd6415c88f280b3 0x21ac364830b095e 0x11142468059010e)) (q (w 0x274428d8a4d027e 0x193c1c381031ace 0x1be435380470496 0x401282b30e5e) (w 0x1b615d8000808f 0x2037c35f0001 0x71c00040818476 0x26e2f58000811f)))) (q (q (q (w 0x2051c13d0001 0x4bc00040a78276 0x31e09c8000817b 0x2067c1350001) (w 0x4ac00040d58686 0x3e6091800081b7 0x207dc1310001 0xd1c00040ff824e)) (q (w 0x46e1a580008203 0x208ec3490001 0xd34000412186ca 0x49616080008247) (w 0x204fc09f0001 0xb14000412783f6 0x4ae19f80008253 0x2097c3630001))) (q (q (w 0xd04000413186c2 0x4de4f28000826b 0x209cc5fd0001 0x84c000413b8c22) (w 0x51610e8000827b 0x20a9cb650001 0x268c000415784e6 0x56e111800082b3)) (q (w 0x2ea20aec007044d 0x8d4000415f800e 0x5ae11c800082c3 0x20bec24d0001) (w 0x92c00040a18142 0x606510800082ff 0x20c2c26b0001 0x3074000418b8e6e)))))) (q (q (q (q (q (w 0x65e0038676832b 0x20ccc7a90001 0x30d400041a18f5a 0x69613c80008347) (w 0x20d3c7fd0001 0x20bc00041a984f6 0x6e614080008367 0x120ddc00706b5)) (q (w 0x333c0004005800e 0x71e14d80008387 0x2038c0710001 0x2cfc00041cf9a5a) (w 0x5b60b6800083a7 0x2081c1030001 0x2c5c00041d9853a 0x7ce11f800083bb))) (q (q (w 0x20fbc8b90001 0xac400041fb91aa 0xde01b800083ff 0x2044c0890001) (w 0x1c4c0004201858e 0x8462ef80008413 0x269a109cc290001 0xb540004215800e)) (q (w 0x87616d80008433 0x210fc2dd0001 0x2b4000422191f6 0x88e60a8000815b) (w 0x20cfc19f0001 0x30c0004225908a 0x89e17380008187 0x2114c6c70001)))) (q (q (q (w 0x29cc000422b9902 0x8600380208467 0x211ac9010001 0x20c400042399096) (w 0x8f62ff80008477 0x211fc91f0001 0x1c440004095812a 0x92e19480008493)) (q (w 0x20a5c14b0001 0x3d4000424d8676 0x9464db800081eb 0x2085c10b0001) (w 0x2440004257863a 0x96618f80008123 0x201fc03f0001 0x21c00040f781ee))) (q (q (w 0x9861b88000810f 0x2118c2310001 0x24b4000426386ee 0x9b633e800084d7) (w 0x20bac1750001 0xe2400040eb81d6 0x9ce3d3800084df 0x213cc38b0001)) (q (w 0x5bc000427b8726 0x5ee0bd800082df 0x213fc39f0001 0x34e400041b5836a) (w 0xa2e4c480008503 0x20a3c1470001 0x1c123401d803a 0xa562e38000848f))))) (q (q (q (q (w 0x214bc9910001 0x1384000425384a6 0x1e003808c8003 0x236433866b0ef1) (w 0x5741218245095d 0x843ce82fe82bb 0x27445a887cf0bde 0x3542ec402190ba)) (q (w 0x154055424583fa 0x53c143874f0042 0x8617f84db0566 0x8202ac2030631) (w 0x11c093824500ce 0x2d42033c0250e9a 0xacc37c874f0132 0x74116879d0bde))) (q (q (w 0x943a680210e9a 0x86033817f008e 0x2e6a023c34f04e9 0x1ba405e83bd038a) (w 0x9400c81270c9e 0xa841f340678042 0x1a7c32780bd0246 0x86010873100ce)) (q (w 0x2409380e9118d 0xdd40ce406780d6 0x41c07480d707c2 0x77a033c06b00ce) (w 0x26622280d706ea 0x1d340358067048a 0x22aa033c1270432 0x233c0938cdb04ce)))) (q (q (q (w 0x2ae18b894d11a2 0x11644558b570f55 0x4e411a824501ae 0x50c37180ab0586) (w 0x943a6806711ae 0x19e09380210432 0x75c055c02903d9 0x14c17d417f80d6)) (q (w 0x282c4ee86df0392 0x235c46788d1122e 0x253438f817f0fe2 0x1aa029c219062e) (w 0xdca04cc2190132 0x206c4558d7101ae 0x50c3718099119e 0x4e411381fd08b2))) (q (q (w 0x19c02981250586 0x14e01280210e9a 0x492033c2290c9d 0x86434f806719b6) (w 0x6418b894d009a 0x9401080530dd2 0x12f44ab88f28043 0x23ca012c2ff0952)) (q (w 0x164464405395d2 0x33b409f8445149a 0x197c148803b1646 0x1abc1a7812101b2) (w 0xacc39786f9029e 0xee02281430dde 0x152c0b58217030a 0x16613b802102b6))))))))) (q (q (q (q (q (q (q (q (w 0x12341ec837f09a1 0x146c52686c505de 0x359c4e8844b088a 0xa0c33781f901e6) (w 0x474150818f00b2 0xacc37c86af0076 0x5ac0a783050e7a 0x85c010815b0a96)) (q (w 0x1ba43a08c9480b3 0x1c7c10b8059009a 0x56c2a5816b062e 0x12c0cb40598042) (w 0xa441218d670636 0xec06c865f04d2 0xa840fa864f031e 0x8fc00a834f0242))) (q (q (w 0x3dc08d81230472 0x1b4439e8059007e 0x50c18286af12b2 0x840ad816b029e) (w 0x9d4433403b8a96 0x48402a81d880b3 0x19e327897b04de 0x293413a815310b5)) (q (w 0x1be40a786af069e 0x32b41bd40998566 0x7840a780550176 0x26413d81d907ca) (w 0x2a5401240f38566 0x263c0768ab105fe 0x1fec462801d022a 0x84079882b11c2)))) (q (q (q (w 0x1be40a789590076 0x960a186e30566 0x1914464806307c1 0x23a441988fd0ffe) (w 0x256437c86d1004a 0x840a782b30286 0x32541b48590804b 0x9400c804d0dd2)) (q (w 0xe5a012c08f0042 0x45436e803905be 0x235c42e80d90046 0x53c4ac86af119e) (w 0x1d3c5a880670073 0x18bc31582b30b6a 0x1fc446888bb1896 0x85c047802511a6))) (q (q (w 0x162012c03b0042 0xd3c0a780990d5e 0x484327803f0077 0x364012811b0042) (w 0x46c1a781210c9e 0x1d4c17f4025804a 0x1663fd8867003a 0x18e431874110b5)) (q (w 0x182c24185ef098d 0xacc3a785c30b8a 0x1d0446240678b62 0xc4c033409991de) (w 0x1d0446440678d02 0x18c04c806711e6 0x23c09a80450eba 0xc5c38f8025042e))))) (q (q (q (q (w 0x28ec0b540638042 0x3b634087e48133 0xec0b0828307c2 0x94031810700fa) (w 0x15fc2e440638042 0x1f943fb8d1900ce 0xacc397803b07c2 0x1f40a7895900b2)) (q (w 0x84012810700c6 0xef43ac80948077 0x1a7c374897b097a 0xee01d87310032) (w 0x2d441498039048d 0x1d3c38f81f9022a 0x274436e86af12b2 0x53c15983170046))) (q (q (w 0x235c469885d11a2 0x5f2011c8bb119e 0x5942b580650392 0x53c18b8959129a) (w 0x41c01180990a7a 0x8e4698917119e 0x4042a5806d189d 0x23c04c802b015a)) (q (w 0x312c060810e8057 0x48403f802b11a2 0x193c4bd81770386 0x232c46787f1020e) (w 0x245c01180191176 0xec46987f111ae 0x5aa011c021004a 0x442012c09902b6)))) (q (q (q (w 0x111428d8a4d0996 0xacc37c814f12b2 0xc5c38f81430da2 0xae159872f027e) (w 0xe6608810b03a5 0x9201dc6dd048d 0x28f40a340258a96 0x842a5816b0132)) (q (w 0x664115809880b3 0x23c02c81f70496 0x22a202cc0230042 0x86418b894d03aa) (w 0x12c36e815c80c7 0x1b440a789590e82 0x86418b871f0286 0x5a2033c06b0036))) (q (q (w 0xfcc5268445097a 0x1be40a680670596 0x86409f81430da2 0xea033c2b30e5e) (w 0x256403380530096 0x1c7c0a186d1029e 0x1ac00d8219062e 0x3a43f6403b80c6)) (q (w 0xec3fb87ff19b6 0x1ac18b894d008a 0x336c34f403b8432 0xec00c804d0dd2) (w 0x8418b894d0432 0x12b201dc0590046 0x45412380730782 0x312c06080190dba)))))) (q (q (q (q (q (w 0x233c45d88d11416 0x256438f803b0fe2 0x8402c814f062e 0x9e414582628077) (w 0x94407480e10cb2 0x8402c874d0076 0x4bc0d240218046 0x18640ff4015802a)) (q (w 0x231a011c0c7043a 0x9fc0638b9b016e 0x842a5816f0046 0x12f40b3820c8047) (w 0x9417f837f062a 0x2cb445d403b82de 0x26ec01d8045919e 0x5bc01182ff060a))) (q (q (w 0x12f422e403b8042 0x9ac1bf81f11366 0xec17f81730042 0x84011816f004a) (w 0x8c18289bb008a 0x8e010816f05fe 0xe541268085028d 0xdd40688252804b)) (q (w 0x33fa01dc16f097a 0x116432282a90ada 0x13e40d984f10076 0x5bc17f831503de) (w 0xacc4dd86f9018e 0xee0118021060a 0x9ec022c0d10f55 0x3644dd834f068a)))) (q (q (q (w 0x8c0b782ff060a 0xef4025c8d70042 0x5bc17f803b119e 0xe8201dc021018e) (w 0xec0b981710266 0x8c01080c7004a 0x31ec1dd86208077 0x1b42f18c170b7a)) (q (w 0x214056822b0202 0x3ec11b80990362 0x840478395004a 0x472012c03b0046) (w 0x10417e82a10ae2 0x24413c405381a2 0x943a6802300a6 0x5bc18a40598042))) (q (q (w 0x9ec023803e80c7 0x1a9c011805300b2 0x8e01080630566 0x3e40388c4d1a41) (w 0x46201fc0fb019e 0x50c37180d10ada 0x23e404e87dc808f 0x3e401f80471192)) (q (w 0x1bbc0318023020e 0xbfc15981430df2 0x84012803b02de 0x57c1a280448047) (w 0xef40a1804b0dc6 0xbfc01188cf11ae 0x57a011c02102de 0x5c4068802581d6))))) (q (q (q (q (w 0x5cc13580c914c6 0x8e01080230077 0x5bc455874f012d 0x38c10c806b0566) (w 0x298a010c0230042 0xe06980dd0006 0x41c09b8c4d0835 0x8e07d80cf01f2)) (q (w 0xfe0478bbb04f1 0x9f40f682050015 0x216a005c0f70142 0x1b40d1404584ea) (w 0x12e07687fe808f 0x1572029c0bd0c9d 0x15604f827900aa 0x1ec1418155095d))) (q (q (w 0xd202cc00b03d2 0xa1c29284af00ca 0x9e201ac1430c72 0x1534010806381fa) (w 0xc52038c08900cf 0x11201ac2ff006a 0xe3403280870c36 0x78c01a803f070e)) (q (w 0x840d182970aba 0x1abc2a68127013e 0x197c0388009029e 0xfe08e8089069e) (w 0xfc022c2970c9d 0x11e402a8240807f 0x17a41a78035003a 0x15740f1811d0c2a)))) (q (q (q (w 0x8404f803f0346 0xfe14182aa806b 0xd609180450069 0x2172022c08f00cd) (w 0x2d4022406788de 0xafc13b4045806a 0x274413240718796 0x2ec0a78315070a)) (q (w 0x25ec039ca3105fe 0x4a40ec805500e2 0x4ac022809b00da 0x11601a8021024e) (w 0x142a02ac2031ab5 0x11401a823f01ee 0xb2402a81ec80e3 0x1c40de81e3045e))) (q (q (w 0x15602280350042 0xa840a78c6d0119 0x724043834f006a 0x76c0d5800b0372) (w 0x96c0ab802103d2 0x1c602a80450236 0x46c1a7826f00b1 0xb42f1805f03c6)) (q (w 0x2c0ab822f057e 0x1b4038850b064a 0x1140108055006a 0xafc01680f080b3) (w 0x193c098850b045e 0x46c00580590022 0x11402a815700da 0x3b2005c021006a))))))) (q (q (q (q (q (q (w 0x18a01ac0bb007e 0x2c2a68021014e 0x2cc13c403f811e 0x2c01082a5008b) (w 0x23fa02ac08f0a9a 0xfc02a82ff06ce 0x41c0a186390dde 0x16a01fc08f0016)) (q (w 0x41c02988ff0306 0x1560a186ef0032 0xfe047800b007e 0x1141f080350ffd) (w 0xd6010800b020e 0x3fc320853d0935 0x44327804d192a 0x35410b83170e3e))) (q (q (w 0xfc01a800b00a6 0x6dc0104035811e 0x2c01fc0a3014e 0x8fc15f829e808b) (w 0xb412b800b0352 0x8401a81db03da 0x299c0fd402d808a 0x80c53b80ac808b)) (q (w 0xf84025404d845e 0x41c115821f0506 0xd4026802d0132 0x112025c0210016) (w 0x95c0a082370242 0x84016804b0012 0x7a016c0350016 0x50c31c80fd088e)))) (q (q (q (w 0x2c01080a70146 0x7e016854d006a 0x1d5c68985a31191 0x1bbc6b389d119da) (w 0x36c1c381030286 0xad40808159035e 0xc9432d828300de 0x19415281ed04fa)) (q (w 0x41c1b3816505fe 0x50c37786390a9a 0x8fc010814f0d5e 0x1146b28102808b) (w 0x1abc00f80350016 0x6da00fc02d029e 0xb601080ff01b6 0x1160b0806f04a9))) (q (q (w 0x2f406d80390131 0x15400f800b0c9e 0x5200fc01f0016 0x8bc11b80450382) (w 0x5600580350042 0x156c036808b0201 0xa0c01682030416 0x2c01f8035002a)) (q (w 0x13542594039803e 0x17b40e68c13078e 0x9c21586210bca 0x97c12e807308aa) (w 0x196c10781950202 0x5453381ed03c6 0xfc016803914ee 0xd400f800b0042))))) (q (q (q (q (w 0x7e0ed80aa802b 0x560108035002a 0x54327801f0059 0x2e01a80210016) (w 0xa3c3b78d250749 0x186409e401583d6 0x46c0148b5900ae 0x15340be808f04b2)) (q (w 0x8400581eb002a 0x15340478259033e 0x7e010800b002a 0xa42bd86151059) (w 0x684110818105b2 0x163a013c12703d6 0x16541d5847d00a6 0x1b34124857905ca))) (q (q (w 0x15ec014803105b2 0x49c13380270166 0x4940d082590612 0x7ac10c8015003e) (w 0xafa005c0210016 0x21407e81450062 0x27c0bd826e802b 0x90200fc0210016)) (q (w 0x3c1a7801f0312 0xe3c00a827904f6 0x8404f817b0aba 0x8fc0da40158016) (w 0x84005801502de 0x55c10081b6803f 0x8400a8399003e 0x5ec02340158016)))) (q (q (q (w 0x2c01080150382 0xa0c01d8534802b 0x51406882b30d4e 0x6dc1cc80fd010a) (w 0x5406780fb0042 0x3d421440158016 0x540f580dd01c6 0x2e010800b02de)) (q (w 0x484021401586f2 0x8603b800a803f 0x9e18b89ab023d 0x2a010c02105f5) (w 0x1fc2016c021037e 0x843fd85610162 0x14843ff40318016 0x1fec14680310fee))) (q (q (w 0x1fc40108d190016 0x28bc47040318042 0x6b201ac5530aaa 0x1eec1a781010446) (w 0x7a01cc2810016 0x5cc3278cbd017a 0x44a00fc0310022 0x54402783ef0926)) (q (w 0x40408382a10956 0x50c37781210236 0x85c34f810908c6 0x234c617828d004e) (w 0x1cf42e8864f192a 0x60c0088019060a 0xc4005801f02ee 0x7c28e87ee8077)))))) (q (q (q (q (q (w 0xc400c87ff097a 0x71a00fc03b0fe2 0xee005817100f2 0x73c372844503b9) (w 0x4072803b026e 0x71a000c01f01be 0xee005803b01de 0xfe03c80ef02e1)) (q (w 0xa3401382170471 0x9e0b9817100ca 0x1c040c980790f1d 0x5c4014802711a6) (w 0x64410a402782e6 0x2c01380cb014a 0x1bbc0114027803e 0x3e4531814301a2))) (q (q (w 0x2742011c019018e 0xde42b086b50162 0x12140cd89208053 0x89452e82850002) (w 0x23f43808ab10b1e 0x158401488d31ace 0x50c4ce801f06f2 0x1a1c01782b30e9e)) (q (w 0x30b2000c00b029e 0x234c38081df007e 0x2c00080291a92 0xa40074001803e) (w 0x600f800b0002 0xa140728d490909 0x23f42b08ab103f2 0x1d3c41588d31ace)))) (q (q (q (w 0xa41bc899d0d5e 0x40a1814f0566 0x117a000c01f0016 0x1c0446289670036) (w 0xa401a88d311fa 0x1a1c01782b30e5e 0x31c07c80fb029e 0x2c0008107019e)) (q (w 0x5d401c4001803e 0x7c00587bb069e 0x127c3a1401b8002 0x53c0ba86af069e) (w 0x3c46988fd0e02 0x3e000801f0036 0x235a00dc0c500d5 0x2c35a801b0106))) (q (q (w 0x2c0200dc001003e 0x1b8c07388b51a92 0x3c00d88c50286 0x7c0718001003e) (w 0x8c01340018002 0x7c001801f0002 0x1446b340018002 0x297405f858f195a)) (q (w 0x1a1c3578cb30da2 0x3e159872f029e 0x52c0488723036d 0x260a00dc0010a8e) (w 0x2a00fc7f10792 0xa400e40239162 0x82013c0010016 0x1ad43fd402f997a))))) (q (q (q (q (w 0xbc3cb87e50622 0x1fea017c00b197a 0x18e40118d75003e 0xbc65e800b0286) (w 0x1fb468c818c803f 0x1fc43cb899d003e 0x32f40a186390046 0x12040a581b6803f)) (q (w 0x240f9402381be 0x161c07c803f0766 0x26000800b14c6 0x40928ccd04d9) (w 0xd60c880a4805f 0x8a01cc2891189 0x2e443540238002 0x12341ec891b09ba))) (q (q (w 0x260c55085171232 0x19fc1468765088a 0x26743558a130d4e 0x20a2021c9650d5a) (w 0x26b446788d7122e 0x10c000800b10ba 0x259435485970046 0x2c000801d0022)) (q (w 0x52011c041003e 0x2c00d841d006a 0x163a011c02305fe 0x104005828d0022) (w 0x188a01ac001003a 0x23844158039018e 0x1ad443388d30f6a 0xd417f800906ea)))) (q (q (q (w 0x7c00580230082 0x79431f81a08013 0x62c3a680010422 0x1741a782090c3e) (w 0x9b411e80030276 0x49400f80c7005e 0x942011c0010012 0x7c01b80e71282)) (q (w 0x8c0008009024a 0x24073801e805f 0xacc37c8186806b 0x79411540378d6a) (w 0xdc18481a1052a 0xbc01a82510e9a 0x49400f800b0476 0xc01180010012))) (q (q (w 0x1aa001c009003e 0x4469832704e6 0xc2428b40098006 0xa34035857f04e6) (w 0x1fc43fb87ff1a32 0x8c400d80090042 0x260058001005a 0x23dc1e6803d00c1)) (q (w 0x7e00085470006 0x79c10380af0209 0x8cc0d38c4f003e 0x2c2a381170066) (w 0x25ec00881730006 0x7e00080090c9e 0x7c374891704e1 0x6439881830626)))))))) (q (q (q (q (q (w 0x2c0048d810d3e 0x359425e83fa803f 0x7c4d787f10fee 0x4005869f1b02) (w 0x7e00480190e62 0x406680d70469 0xa2c04080218006 0x24327801f0002)) (q (w 0x1245ca8c9c8013 0x1ce4054800507ee 0x7444d683170d9e 0x20640338c670392) (w 0x2dec26d81830626 0x18d434f864f0292 0x2c6598639060a 0x1601887310012))) (q (q (w 0x6ec127821b1aa9 0x1a9c00586ff05a6 0x360440c88cb0566 0xc4c0338c670396) (w 0x193c0a48b7b0306 0x18d4324871b0d3e 0x1cc4004800b060a 0x1a002c0050062)) (q (w 0x360437f858b05be 0x1f7c327814916f6 0x1a9c324871b0fe6 0x24c18b89ab0566) (w 0x2c6b285150afa 0x143f884bd0012 0x1a401880190d3e 0x82002c031000a)))) (q (q (q (w 0x14145812102da 0x1600080310c9e 0x3440ee803f0e01 0xa400780078196) (w 0x9c00280030016 0x9401d40098036 0x44135818901a2 0xc00481730196)) (q (w 0x1d42004c01b000a 0x1b5c4038065088a 0x66c005803f02e2 0xbfc00180cb01a2) (w 0x1a007c03f1036 0x60018001003a 0x3a003c0090029 0xa34012800301a2))) (q (q (w 0x2400580d10002 0xc00380cb0022 0x3e458d4001800a 0x29740c48a310ea2) (w 0x6439880010d76 0x14005800702e6 0xc00280d30012 0x2001c00d0003)) (q (w 0x4c0004005873a 0x2600b8000800f 0x2005c39b0001 0x224c000400d901a) (w 0xc004810c801f 0x4b40004011800e 0x120c1098c4c8027 0x355c00c88b0802b))))) (q (q (q (w 0x223c0a186390da2 0x400988990e02 0x14640048003000e 0x120a00bc0010fd6) (w 0x26c405e84f902f2 0x24001888f09ee 0x140058001000e 0x6401581628037)) (q (w 0x18e400d888b0c6e 0x1c0444784450286 0x226c3f580131132 0x1c000801704c2) (w 0x5200bc0090006 0x5c44784450186 0xc00380110e02 0x2c00280010012))) (q (q (w 0x355c03a84608023 0x50c36880110032 0x4c44c8701111e 0x3400b80c31116) (w 0x2c0028001001e 0x360048003000e 0xfcc3688acb111d 0x5bc44d88870286)) (q (w 0x30c445800d04c2 0x1c040098899002e 0x1c00480010006 0x50016) (w 0x0 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h32 h39 h55 h59 h61 h75 h95 h96 h126 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576113 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3981,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z985 18),Z1898,Z3085⟩,⟨⟨Z334,Z4062,Z334,Z334⟩,(R (R Z1181 u95 95) u119 119),Z2115,Z3539⟩,⟨(R u75 Z600 75),(R u75 Z1370 75),Z2342,Z3763⟩,⟨Z786,(R u32 Z1618 32),Z2653,Z3907⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4004,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1038,(R u98 Z1942 98),(R u126 (R Z3228 u125 125) 126)⟩,⟨⟨Z405,Z4097,Z405,Z405⟩,Z1235,(R u98 Z2157 98),Z3596⟩,⟨Z646,(R u32 Z1413 32),(R u63 Z2394 63),Z3808⟩,⟨Z830,(R u34 (R Z1729 u2 2) 34),(R (R Z2726 u55 55) u61 61),Z3924⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4024,(R u1 Z201 1),(R u1 Z201 1)⟩,Z1074,(R u39 Z2016 39),Z3399⟩,⟨⟨(R Z483 u2 2),Z4127,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1274,Z2231,Z3644⟩,⟨Z666,Z1481,Z2511,Z3841⟩,⟨(R u82 Z910 82),(R u39 Z1765 39),Z2871,Z3943⟩⟩,⟨⟨⟨Z275,Z4043,Z275,Z275⟩,Z1129,Z2074,Z3469⟩,⟨⟨(R u75 Z554 75),(R Z4145 u120 120),(R u75 Z554 75),(R u75 Z554 75)⟩,(R u18 Z1308 18),Z2285,Z3721⟩,⟨Z724,Z1534,Z2594,Z3881⟩,⟨Z949,(R u98 Z1828 98),(R (R Z2938 u59 59) u61 61),Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3985,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z999 82),(R u34 Z1906 34),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨(R Z349 u103 103),Z4083,(R Z349 u103 103),(R Z349 u103 103)⟩,(R u32 Z1187 32),(R u34 Z2125 34),Z3553⟩,⟨Z621,Z1394,(R u126 Z2361 126),Z3773⟩,⟨(R u32 Z791 32),(R (R u32 Z1629 32) u64 64),Z2664,Z3911⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),Z4008,(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,Z1046,(R u98 Z1950 98),Z3318⟩,⟨⟨(R u1 Z423 1),Z4114,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1242,(R Z2191 u59 59),Z3616⟩,⟨Z651,(R Z1441 u96 96),(R u63 Z2401 63),Z3816⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1735 98),(R (R Z2747 u119 119) u125 125),Z3930⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4028,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1087 18),(R u39 Z2021 39),Z3437⟩,⟨⟨Z498,(R Z4131 u124 124),Z498,Z498⟩,Z1285,Z2240,Z3670⟩,⟨Z671,(R (R Z1496 u95 95) u125 125),Z2537,Z3848⟩,⟨Z917,Z1782,(R (R Z2880 u55 55) u64 64),Z3948⟩⟩,⟨⟨⟨(R u39 Z310 39),Z4047,(R u39 Z310 39),(R u39 Z310 39)⟩,(R Z1151 u55 55),Z2083,Z3491⟩,⟨⟨(R u75 Z558 75),(R Z4149 u124 124),(R u75 Z558 75),(R u75 Z558 75)⟩,(R u82 Z1323 82),(R Z2300 u61 61),Z3733⟩,⟨(R Z750 u11 11),(R u126 Z1546 126),(R (R Z2615 u55 55) u59 59),Z3885⟩,⟨Z960,(R u98 Z1839 98),(R (R Z2960 u123 123) u125 125),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3995,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1010 82),(R u34 Z1917 34),(R u128 (R u126 Z3214 126) 128)⟩,⟨⟨Z378,Z4088,Z378,Z378⟩,(R u32 Z1196 32),(R u34 Z2132 34),Z3574⟩,⟨Z631,(R u32 Z1400 32),(R u126 Z2365 126),Z3789⟩,⟨(R u32 Z796 32),(R u34 (R u1 Z1663 1) 34),Z2673,Z3915⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4012,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,Z1058,(R u39 Z1971 39),Z3327⟩,⟨⟨(R u65 Z441 65),Z4118,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1251,(R u75 Z2211 75),Z3620⟩,⟨Z656,Z1453,Z2450,Z3828⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1742 98),Z2753,Z3934⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4032 u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1095 18),Z2031,Z3452⟩,⟨⟨(R u75 Z543 75),(R Z4136 u112 112),(R u75 Z543 75),(R u75 Z543 75)⟩,(R u18 Z1290 18),Z2247,Z3686⟩,⟨Z701,(R u32 Z1501 32),(R u34 (R u18 Z2551 18) 34),Z3860⟩,⟨Z934,(R u34 Z1801 34),Z2912,Z3953⟩⟩,⟨⟨⟨Z317,Z4054,Z317,Z317⟩,Z1156,Z2093,Z3498⟩,⟨⟨(R u75 Z564 75),Z4155,(R u75 Z564 75),(R u75 Z564 75)⟩,Z1337,(R (R Z2325 u111 111) u125 125),Z3745⟩,⟨(R (R Z774 u95 95) u111 111),(R u63 (R u32 Z1563 32) 63),Z2623,Z3897⟩,⟨Z964,(R u39 Z1855 39),Z2968,(R Z3972 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z3999 u112 112),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1025,(R u98 Z1932 98),(R u128 (R u126 Z3218 126) 128)⟩,⟨⟨Z401,Z4092,Z401,Z401⟩,(R u32 Z1202 32),(R u98 Z2148 98),Z3579⟩,⟨Z637,(R u32 Z1406 32),(R u63 Z2385 63),Z3801⟩,⟨Z805,(R u98 (R u65 Z1689 65) 98),Z2710,Z3920⟩⟩,⟨⟨⟨Z172,Z4018,Z172,Z172⟩,Z1065,(R (R u39 Z1984 39) u55 55),Z3337⟩,⟨⟨(R u65 Z449 65),(R Z4122 u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1267,Z2226,Z3637⟩,⟨Z660,(R Z1470 u61 61),(R Z2459 u64 64),Z3832⟩,⟨(R u82 Z903 82),(R u39 Z1752 39),(R Z2779 u62 62),(R Z3938 u124 124)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4039,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1109 82),Z2064,Z3463⟩,⟨⟨(R u75 Z547 75),Z4141,(R u75 Z547 75),(R u75 Z547 75)⟩,(R u18 Z1302 18),(R (R Z2275 u112 112) u124 124),Z3706⟩,⟨Z719,(R u32 Z1514 32),(R u98 (R u82 Z2577 82) 98),Z3866⟩,⟨Z938,(R u34 Z1813 34),Z2932,(R Z3957 u120 120)⟩⟩,⟨⟨⟨Z328,Z4058,Z328,Z328⟩,(R (R Z1177 u95 95) u119 119),Z2106,Z3519⟩,⟨⟨(R Z588 u11 11),(R Z4160 u124 124),(R Z588 u11 11),(R Z588 u11 11)⟩,(R (R Z1364 u11 11) u59 59),Z2329,Z3758⟩,⟨Z781,(R u63 Z1571 63),(R (R Z2645 u119 119) u123 123),Z3901⟩,⟨(R u18 Z972 18),Z1877,(R Z2991 u62 62),Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3982,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z986 18),(R Z1900 u103 103),Z3086⟩,⟨⟨Z340,(R Z4063 u124 124),Z340,Z340⟩,Z1182,Z2116,Z3540⟩,⟨Z606,(R u75 Z1375 75),Z2344,Z3764⟩,⟨(R u32 Z787 32),(R u32 Z1620 32),Z2654,Z3908⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4005,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1039,(R u98 Z1943 98),(R u63 Z3246 63)⟩,⟨⟨Z406,Z4098,Z406,Z406⟩,Z1236,(R u98 Z2160 98),Z3602⟩,⟨Z647,Z1418,(R u63 (R u39 Z2396 39) 63),Z3809⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1730 98),Z2732,Z3926⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4025 u112 112),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1077 18),(R u39 Z2017 39),Z3412⟩,⟨⟨(R Z484 u2 2),Z4128,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1277,Z2233,Z3649⟩,⟨Z667,Z1490,Z2512,Z3842⟩,⟨(R u82 Z912 82),Z1766,Z2872,Z3944⟩⟩,⟨⟨⟨Z287,Z4044,Z287,Z287⟩,Z1132,Z2076,Z3471⟩,⟨⟨(R u75 Z555 75),(R Z4146 u120 120),(R u75 Z555 75),(R u75 Z555 75)⟩,Z1311,Z2294,Z3722⟩,⟨(R Z747 u11 11),(R u126 Z1535 126),Z2597,Z3882⟩,⟨Z950,(R u98 Z1829 98),Z2947,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3986,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1000 82),(R u34 Z1910 34),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z353,Z4084,Z353,Z353⟩,(R u32 Z1190 32),(R u34 Z2126 34),Z3560⟩,⟨Z622,(R u32 Z1395 32),Z2362,Z3774⟩,⟨(R u32 Z793 32),(R (R u32 Z1630 32) u64 64),Z2665,Z3912⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4009 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1051,Z1955,Z3319⟩,⟨⟨(R u1 Z424 1),(R Z4115 u112 112),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1245,(R (R Z2193 u11 11) u59 59),Z3617⟩,⟨Z652,(R (R Z1446 u96 96) u124 124),(R u63 (R u39 Z2402 39) 63),Z3817⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1736 98),(R (R Z2748 u119 119) u125 125),(R Z3931 u112 112)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4029,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1088 18),Z2025,Z3439⟩,⟨⟨(R u75 Z539 75),(R Z4133 u112 112),(R u75 Z539 75),(R u75 Z539 75)⟩,Z1286,Z2241,Z3680⟩,⟨Z690,(R (R Z1497 u95 95) u125 125),Z2538,Z3849⟩,⟨Z922,Z1792,(R (R Z2881 u55 55) u64 64),Z3950⟩⟩,⟨⟨⟨Z314,(R Z4048 u124 124),Z314,Z314⟩,(R Z1153 u55 55),Z2086,Z3493⟩,⟨⟨(R u75 Z559 75),(R Z4150 u124 124),(R u75 Z559 75),(R u75 Z559 75)⟩,(R u82 Z1325 82),(R Z2302 u61 61),Z3735⟩,⟨(R u75 Z751 75),(R u63 (R u32 Z1557 32) 63),(R (R Z2616 u55 55) u59 59),Z3886⟩,⟨Z961,(R u98 Z1841 98),(R (R Z2961 u123 123) u125 125),Z3968⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3996,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1011 82),(R u34 Z1918 34),(R u128 (R u126 Z3215 126) 128)⟩,⟨⟨Z379,Z4089,Z379,Z379⟩,(R u32 Z1197 32),(R u34 Z2134 34),Z3575⟩,⟨Z632,(R u32 Z1401 32),(R u126 Z2374 126),Z3794⟩,⟨(R u32 Z797 32),(R u34 (R u1 Z1666 1) 34),Z2683,(R Z3916 u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4013 u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1059,(R (R u39 Z1979 39) u55 55),Z3328⟩,⟨⟨(R u75 (R u65 Z443 65) 75),Z4119,(R u75 (R u65 Z443 65) 75),(R u75 (R u65 Z443 65) 75)⟩,Z1260,(R (R Z2217 u111 111) u123 123),Z3632⟩,⟨Z657,Z1455,Z2453,Z3829⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 (R Z1745 u66 66) 98),Z2756,Z3935⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4034,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1103 82),(R (R (R Z2058 u103 103) u112 112) u120 120),Z3458⟩,⟨⟨(R u75 Z544 75),(R (R Z4137 u112 112) u120 120),(R u75 Z544 75),(R u75 Z544 75)⟩,(R u18 Z1293 18),Z2253,Z3688⟩,⟨Z706,(R u32 Z1502 32),(R u34 (R u18 Z2557 18) 34),Z3861⟩,⟨Z935,(R u34 Z1802 34),Z2920,Z3954⟩⟩,⟨⟨⟨(R u39 Z318 39),Z4055,(R u39 Z318 39),(R u39 Z318 39)⟩,Z1161,Z2096,Z3500⟩,⟨⟨Z565,(R Z4156 u124 124),Z565,Z565⟩,Z1341,(R (R Z2326 u111 111) u125 125),Z3746⟩,⟨Z777,(R u63 Z1566 63),(R (R Z2641 u119 119) u123 123),Z3898⟩,⟨Z967,(R u39 Z1866 39),Z2969,Z3973⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4000 u112 112),Z88,Z88⟩,Z1027,(R u98 Z1936 98),(R u128 (R u126 Z3219 126) 128)⟩,⟨⟨Z402,Z4094,Z402,Z402⟩,Z1211,(R u98 Z2151 98),Z3582⟩,⟨Z638,(R u32 Z1407 32),(R u63 Z2388 63),Z3803⟩,⟨Z808,(R u98 (R u65 Z1692 65) 98),(R (R Z2721 u55 55) u61 61),Z3921⟩⟩,⟨⟨⟨Z184,Z4020,Z184,Z184⟩,Z1069,Z2011,Z3339⟩,⟨⟨(R u65 Z450 65),(R Z4124 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1268,Z2228,Z3639⟩,⟨Z663,(R Z1471 u61 61),(R Z2460 u64 64),Z3835⟩,⟨(R u82 Z906 82),Z1754,(R u126 Z2787 126),Z3940⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4040,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1113 82),Z2065,Z3464⟩,⟨⟨(R u75 Z548 75),Z4142,(R u75 Z548 75),(R u75 Z548 75)⟩,(R u18 Z1303 18),Z2276,Z3716⟩,⟨Z720,(R Z1525 u62 62),(R u98 (R u82 Z2583 82) 98),Z3868⟩,⟨Z940,(R u34 Z1815 34),(R (R Z2933 u59 59) u61 61),Z3958⟩⟩,⟨⟨⟨Z329,Z4059,Z329,Z329⟩,(R Z1178 u119 119),Z2109,Z3521⟩,⟨⟨(R Z590 u11 11),(R Z4162 u120 120),(R Z590 u11 11),(R Z590 u11 11)⟩,(R (R Z1366 u11 11) u59 59),Z2330,Z3760⟩,⟨(R u32 Z783 32),(R u63 Z1572 63),(R (R Z2646 u119 119) u123 123),Z3902⟩,⟨(R u18 Z981 18),Z1886,(R u126 Z2997 126),(R Z3977 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3983,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z997 82),(R Z1901 u103 103),Z3087⟩,⟨⟨Z343,Z4081,Z343,Z343⟩,(R u32 Z1184 32),(R u34 Z2119 34),Z3542⟩,⟨Z617,(R u75 Z1381 75),(R Z2354 u62 62),Z3765⟩,⟨(R u32 Z789 32),(R u32 Z1623 32),Z2655,(R Z3909 u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4006,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1043,(R u98 Z1944 98),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨⟨(R u1 Z411 1),(R Z4099 u124 124),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1239,Z2170,Z3613⟩,⟨Z648,Z1423,(R u63 Z2398 63),Z3810⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1731 98),Z2736,Z3927⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4026,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1081 18),(R u39 Z2019 39),Z3417⟩,⟨⟨Z486,(R Z4129 u120 120),Z486,Z486⟩,Z1280,Z2235,Z3661⟩,⟨Z668,(R Z1494 u95 95),Z2513,Z3845⟩,⟨(R u82 Z914 82),Z1770,Z2875,Z3945⟩⟩,⟨⟨⟨Z300,Z4045,Z300,Z300⟩,Z1135,Z2077,Z3488⟩,⟨⟨(R u75 Z556 75),Z4147,(R u75 Z556 75),(R u75 Z556 75)⟩,(R u82 Z1316 82),(R Z2297 u61 61),Z3724⟩,⟨Z748,(R u126 Z1536 126),Z2598,Z3883⟩,⟨Z952,(R u98 Z1836 98),Z2948,Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3990,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1007 82),(R u34 Z1911 34),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z361,(R Z4085 u112 112),Z361,Z361⟩,(R u32 Z1191 32),(R u34 Z2128 34),Z3564⟩,⟨Z628,Z1398,(R u126 Z2363 126),Z3784⟩,⟨(R u32 Z794 32),(R (R u32 Z1631 32) u64 64),Z2670,Z3913⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4010 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1053,(R u39 Z1962 39),Z3321⟩,⟨⟨(R u1 Z426 1),Z4116,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1247,(R (R Z2195 u11 11) u59 59),Z3618⟩,⟨Z653,Z1447,Z2446,Z3823⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1739 98),(R (R Z2750 u119 119) u125 125),Z3932⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4030 u120 120),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1089 18),Z2028,Z3445⟩,⟨⟨(R u75 Z541 75),(R Z4134 u112 112),(R u75 Z541 75),(R u75 Z541 75)⟩,Z1287,Z2242,Z3683⟩,⟨Z694,(R (R Z1499 u95 95) u125 125),Z2539,Z3854⟩,⟨Z924,(R Z1794 u103 103),(R (R Z2883 u55 55) u64 64),Z3951⟩⟩,⟨⟨⟨(R u39 Z315 39),Z4051,(R u39 Z315 39),(R u39 Z315 39)⟩,(R Z1154 u55 55),Z2088,Z3495⟩,⟨⟨(R u75 Z560 75),Z4153,(R u75 Z560 75),(R u75 Z560 75)⟩,(R u82 Z1329 82),Z2307,Z3738⟩,⟨(R u75 Z755 75),(R u63 (R u32 Z1560 32) 63),(R (R Z2619 u55 55) u59 59),Z3895⟩,⟨Z962,Z1852,(R (R Z2964 u123 123) u125 125),Z3970⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3997,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1012 82),(R u34 Z1922 34),(R u128 (R u126 Z3216 126) 128)⟩,⟨⟨Z391,Z4090,Z391,Z391⟩,(R u32 Z1199 32),(R u34 Z2137 34),Z3577⟩,⟨Z633,Z1403,(R u126 Z2375 126),Z3799⟩,⟨Z799,(R u34 (R u1 Z1668 1) 34),(R (R Z2699 u120 120) u124 124),Z3918⟩⟩,⟨⟨⟨Z159,(R Z4014 u124 124),Z159,Z159⟩,Z1063,(R (R u39 Z1982 39) u55 55),Z3333⟩,⟨⟨(R u75 (R u65 Z446 65) 75),(R Z4120 u120 120),(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,Z1262,Z2223,Z3633⟩,⟨Z658,Z1464,(R Z2456 u64 64),Z3830⟩,⟨(R u82 Z901 82),Z1746,Z2757,(R Z3936 u120 120)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4036,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1107 82),(R (R (R Z2061 u103 103) u112 112) u120 120),Z3460⟩,⟨⟨(R u75 Z545 75),(R Z4138 u112 112),(R u75 Z545 75),(R u75 Z545 75)⟩,(R u18 Z1297 18),Z2258,Z3697⟩,⟨Z713,(R u32 Z1503 32),(R u34 (R u18 Z2560 18) 34),Z3863⟩,⟨Z936,(R u34 Z1810 34),Z2921,Z3955⟩⟩,⟨⟨⟨(R u39 Z319 39),(R Z4056 u112 112),(R u39 Z319 39),(R u39 Z319 39)⟩,Z1167,Z2102,Z3505⟩,⟨⟨Z581,(R Z4158 u120 120),Z581,Z581⟩,Z1343,(R Z2327 u125 125),Z3749⟩,⟨Z778,(R u63 Z1568 63),(R (R Z2642 u119 119) u123 123),Z3899⟩,⟨Z970,(R u39 Z1867 39),Z2981,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4002,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1032,(R u98 Z1937 98),(R u126 Z3220 126)⟩,⟨⟨Z403,(R Z4095 u120 120),Z403,Z403⟩,Z1214,(R u98 Z2152 98),Z3589⟩,⟨Z643,(R u32 Z1411 32),(R u63 (R u39 Z2390 39) 63),Z3805⟩,⟨Z814,(R u98 (R u65 Z1694 65) 98),(R (R Z2722 u55 55) u61 61),Z3922⟩⟩,⟨⟨⟨Z185,Z4021,Z185,Z185⟩,Z1070,(R u39 Z2013 39),Z3341⟩,⟨⟨(R u65 Z452 65),Z4125,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1271,Z2229,Z3641⟩,⟨Z664,(R Z1473 u61 61),Z2488,Z3837⟩,⟨(R u82 Z907 82),(R u39 Z1763 39),(R u126 Z2788 126),Z3941⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4041 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1114 82),Z2067,Z3465⟩,⟨⟨(R u75 Z550 75),Z4143,(R u75 Z550 75),(R u75 Z550 75)⟩,(R u18 Z1305 18),Z2281,Z3718⟩,⟨Z721,Z1532,(R u98 (R u82 Z2586 82) 98),Z3875⟩,⟨Z941,(R u98 Z1826 98),(R (R Z2934 u59 59) u61 61),(R Z3959 u124 124)⟩⟩,⟨⟨⟨Z331,Z4060,Z331,Z331⟩,(R (R Z1179 u95 95) u119 119),Z2112,Z3524⟩,⟨⟨(R u75 Z593 75),(R (R Z4163 u120 120) u124 124),(R u75 Z593 75),(R u75 Z593 75)⟩,(R (R Z1367 u11 11) u59 59),Z2331,Z3761⟩,⟨Z784,(R u63 Z1573 63),Z2647,Z3904⟩,⟨(R u18 Z982 18),Z1887,(R u126 Z2998 126),Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3984,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z998 82),Z1905,Z3091⟩,⟨⟨(R Z348 u103 103),Z4082,(R Z348 u103 103),(R Z348 u103 103)⟩,Z1186,(R u34 Z2122 34),Z3543⟩,⟨Z618,(R (R Z1389 u95 95) u123 123),(R Z2355 u62 62),Z3771⟩,⟨Z790,(R (R u32 Z1628 32) u64 64),Z2656,Z3910⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z4007,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,Z1044,(R u98 Z1948 98),Z3317⟩,⟨⟨(R u1 Z415 1),(R Z4100 u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1241,Z2172,Z3614⟩,⟨Z650,Z1428,(R u63 (R u39 Z2399 39) 63),Z3813⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1732 98),Z2745,Z3929⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4027,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1083 18),(R u39 Z2020 39),Z3434⟩,⟨⟨Z497,Z4130,Z497,Z497⟩,Z1282,Z2236,Z3665⟩,⟨Z670,(R (R Z1495 u95 95) u125 125),Z2525,Z3847⟩,⟨(R u82 (R Z916 u66 66) 82),Z1780,Z2878,Z3947⟩⟩,⟨⟨⟨(R u39 Z309 39),(R Z4046 u120 120),(R u39 Z309 39),(R u39 Z309 39)⟩,Z1146,Z2080,Z3489⟩,⟨⟨(R u75 Z557 75),Z4148,(R u75 Z557 75),(R u75 Z557 75)⟩,(R u82 Z1319 82),(R Z2299 u61 61),Z3726⟩,⟨(R Z749 u11 11),(R u126 Z1545 126),Z2610,Z3884⟩,⟨Z953,(R u98 Z1837 98),(R (R Z2959 u123 123) u125 125),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3992,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1009 82),(R u34 Z1916 34),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z377,(R Z4086 u112 112),Z377,Z377⟩,Z1192,(R u34 Z2131 34),Z3572⟩,⟨Z630,(R u32 Z1399 32),Z2364,Z3787⟩,⟨Z795,(R (R u32 Z1632 32) u64 64),Z2671,(R Z3914 u120 120)⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4011,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,Z1057,(R u39 Z1965 39),Z3325⟩,⟨⟨(R u75 (R u65 Z434 65) 75),Z4117,(R u75 (R u65 Z434 65) 75),(R u75 (R u65 Z434 65) 75)⟩,Z1248,(R (R Z2196 u11 11) u59 59),Z3619⟩,⟨Z654,Z1452,Z2448,Z3826⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1740 98),(R (R Z2752 u119 119) u125 125),Z3933⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4031,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1094 18),Z2029,Z3451⟩,⟨⟨(R u75 Z542 75),(R Z4135 u112 112),(R u75 Z542 75),(R u75 Z542 75)⟩,Z1288,Z2245,Z3684⟩,⟨Z695,Z1500,Z2541,Z3858⟩,⟨Z926,(R Z1795 u103 103),(R (R Z2884 u55 55) u64 64),(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u39 Z316 39),Z4052,(R u39 Z316 39),(R u39 Z316 39)⟩,(R Z1155 u55 55),Z2089,Z3496⟩,⟨⟨(R u75 Z562 75),(R Z4154 u120 120),(R u75 Z562 75),(R u75 Z562 75)⟩,(R u82 Z1332 82),(R (R Z2323 u111 111) u125 125),Z3739⟩,⟨(R u75 Z761 75),(R u63 (R u32 Z1562 32) 63),(R (R Z2620 u55 55) u59 59),Z3896⟩,⟨Z963,(R u39 Z1854 39),Z2965,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3998,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1023,(R u34 Z1924 34),(R u128 (R u126 Z3217 126) 128)⟩,⟨⟨Z400,Z4091,Z400,Z400⟩,(R u32 Z1200 32),(R u98 Z2145 98),Z3578⟩,⟨Z634,Z1404,(R Z2377 u112 112),Z3800⟩,⟨Z804,(R u34 (R u1 Z1669 1) 34),Z2700,Z3919⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4017,(R Z164 u2 2),(R Z164 u2 2)⟩,Z1064,(R (R u39 Z1983 39) u55 55),Z3335⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z4121,(R u75 (R u65 Z447 65) 75),(R u75 (R u65 Z447 65) 75)⟩,Z1265,Z2224,Z3635⟩,⟨Z659,(R Z1469 u61 61),(R Z2458 u64 64),Z3831⟩,⟨(R u82 Z902 82),(R u39 Z1751 39),(R Z2778 u62 62),Z3937⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4037,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1108 82),(R (R (R Z2062 u103 103) u112 112) u120 120),Z3462⟩,⟨⟨(R u75 Z546 75),(R (R Z4139 u112 112) u124 124),(R u75 Z546 75),(R u75 Z546 75)⟩,(R u18 Z1299 18),(R (R Z2270 u112 112) u124 124),Z3704⟩,⟨Z718,(R u32 Z1512 32),(R u34 (R u18 Z2561 18) 34),Z3864⟩,⟨Z937,(R u34 Z1811 34),Z2922,Z3956⟩⟩,⟨⟨⟨(R u39 Z320 39),Z4057,(R u39 Z320 39),(R u39 Z320 39)⟩,(R Z1176 u95 95),Z2103,Z3517⟩,⟨⟨(R Z587 u11 11),Z4159,(R Z587 u11 11),(R Z587 u11 11)⟩,(R Z1363 u59 59),(R (R Z2328 u111 111) u125 125),Z3756⟩,⟨(R u32 Z780 32),(R u63 Z1569 63),(R Z2644 u123 123),Z3900⟩,⟨(R u18 Z971 18),(R u39 Z1868 39),(R Z2990 u62 62),Z3975⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4003,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1037,(R u98 Z1938 98),(R u126 Z3222 126)⟩,⟨⟨Z404,(R Z4096 u120 120),Z404,Z404⟩,(R (R Z1234 u96 96) u120 120),(R u98 Z2154 98),Z3591⟩,⟨Z645,(R u32 Z1412 32),(R u63 Z2392 63),Z3806⟩,⟨(R (R Z829 u96 96) u112 112),(R u98 (R u65 Z1695 65) 98),(R (R Z2724 u55 55) u61 61),Z3923⟩⟩,⟨⟨⟨Z194,Z4023,Z194,Z194⟩,Z1072,(R u39 Z2014 39),Z3352⟩,⟨⟨Z469,Z4126,Z469,Z469⟩,Z1273,Z2230,Z3642⟩,⟨Z665,Z1478,Z2499,Z3840⟩,⟨(R u82 Z909 82),(R u39 Z1764 39),(R Z2802 u120 120),Z3942⟩⟩,⟨⟨⟨Z261,Z4042,Z261,Z261⟩,(R u82 Z1115 82),Z2070,Z3467⟩,⟨⟨(R u75 Z551 75),Z4144,(R u75 Z551 75),(R u75 Z551 75)⟩,(R u18 Z1306 18),Z2283,Z3719⟩,⟨Z723,(R u126 Z1533 126),(R u98 (R u82 Z2587 82) 98),Z3880⟩,⟨Z948,(R u98 Z1827 98),(R (R Z2935 u59 59) u61 61),Z3961⟩⟩,⟨⟨⟨Z332,(R Z4061 u120 120),Z332,Z332⟩,(R (R Z1180 u95 95) u119 119),Z2114,Z3536⟩,⟨⟨(R u75 Z595 75),(R Z4165 u124 124),(R u75 Z595 75),(R u75 Z595 75)⟩,Z1369,Z2333,Z3762⟩,⟨(R u32 Z785 32),(R u32 Z1617 32),Z2652,Z3905⟩,⟨(R u18 Z983 18),Z1888,(R Z3015 u124 124),(R Z3979 u124 124)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
