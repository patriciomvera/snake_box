import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2241822 : Store4 := (node (node (node (node (node (lf 155655) (lf 139101174472861) (lf 8389566557) (lf 155655)) (node (lf 1253401) (lf 102158438020455122562727954) (lf 3473751) (lf 1253401)) (node (lf 18143888220177) (lf 6241820701) (lf 119857237147676) (lf 18143888220177)) (node (lf 102816619585683) (lf 131957302051020) (lf 119859653066816) (lf 102816619585683))) (node (node (lf 1812062219) (lf 811075) (lf 3293443) (lf 1812062219)) (node (lf 32437673615371) (lf 14295916693) (lf 3375473) (lf 32437673615371)) (node (lf 106113677861009) (lf 193520221225040) (lf 136350046027806) (lf 106113677861009)) (node (lf 1396146674501730326) (lf 1657386792527921200) (lf 119861129461846) (lf 1396146674501730326))) (node (node (lf 5570453523) (lf 4899528713) (lf 3309861) (lf 5570453523)) (node (lf 8043492070650799079562) (lf 66526426882121) (lf 86871082516496) (lf 8043492070650799079562)) (node (lf 126456052375686) (lf 1612345848116297766) (lf 15704899690) (lf 126456052375686)) (node (lf 106115288719513) (lf 1099011914909499570) (lf 133056342933606) (lf 106115288719513))) (node (node (lf 100615582834835) (lf 15973728464) (lf 3440961) (lf 100615582834835)) (node (lf 87971601793174) (lf 51133398278171) (lf 13087473688) (lf 87971601793174)) (node (lf 130853629149350) (lf 7315742819) (lf 138550679928886) (lf 130853629149350)) (node (lf 102816283967642) (lf 136905574121688) (lf 102816283967642) (lf 102816283967642)))) (node (node (node (lf 1597575) (lf 1441187618913386528) (lf 139104664527069) (lf 1597575)) (node (lf 119307817394327) (lf 133605092909203) (lf 3375457) (lf 119307817394327)) (node (lf 2214830097) (lf 105181121517887267174711324) (lf 138548935098396) (lf 2214830097)) (node (lf 1515699) (lf 16175194343) (lf 138551351017536) (lf 1515699))) (node (node (lf 17043571204103) (lf 11953940565911115726914) (lf 3514795) (lf 17043571204103)) (node (lf 87421711769739) (lf 1761367) (lf 3309941) (lf 87421711769739)) (node (lf 417827) (lf 1859683) (lf 12482723875) (lf 417827)) (node (lf 101167352037526) (lf 132507057856689) (lf 133055269191766) (lf 101167352037526))) (node (node (lf 14161207443) (lf 15638077641) (lf 3326247) (lf 14161207443)) (node (lf 51131384569883) (lf 136903762043093) (lf 117657408552976) (lf 51131384569883)) (node (lf 102816082649227) (lf 130857454854310) (lf 16912859260) (lf 102816082649227)) (node (lf 16711688377) (lf 139104933028083) (lf 138554169589866) (lf 16711688377))) (node (node (lf 118208171548823) (lf 5436448785) (lf 3178821) (lf 118208171548823)) (node (lf 122056462254230) (lf 121510733439131) (lf 126454038577176) (lf 122056462254230)) (node (lf 106114751783057) (lf 130857723322594) (lf 117660227125306) (lf 106114751783057)) (node (lf 68723570860061) (lf 1121530463204868280) (lf 68723570860061) (lf 68723570860061)))) (node (node (node (lf 2617368583) (lf 106115557105825) (lf 139104597278908) (lf 2617368583)) (node (lf 7969822190145161560200) (lf 8929206034056095482002) (lf 3514795) (lf 7969822190145161560200)) (node (lf 4362346513) (lf 139103053717661) (lf 105563719991326) (lf 4362346513)) (node (lf 1548473) (lf 1958123) (lf 14631329882) (lf 1548473))) (node (node (lf 97317584773257) (lf 1745097) (lf 3244315) (lf 97317584773257)) (node (lf 102814874558603) (lf 1540278906820018198) (lf 3424633) (lf 102814874558603)) (node (lf 56628540137479) (lf 133056343859394) (lf 12483674170) (lf 56628540137479)) (node (lf 66524816023607) (lf 1085498367919587504) (lf 126458467762266) (lf 66524816023607))) (node (node (lf 10537345173) (lf 14832771277) (lf 3326259) (lf 10537345173)) (node (lf 6936696433977169445004) (lf 136903761928345) (lf 138548129792016) (lf 6936696433977169445004)) (node (lf 102266259726474) (lf 136905372803303) (lf 117659958689846) (lf 102266259726474)) (node (lf 4094124083) (lf 16980549875) (lf 138554706460786) (lf 4094124083))) (node (node (lf 118208171532435) (lf 16174948557) (lf 3342661) (lf 118208171532435)) (node (lf 35736342749213) (lf 122060556427418) (lf 138548666662936) (lf 35736342749213)) (node (lf 131953275027600) (lf 129758144512170) (lf 128655343566906) (lf 131953275027600)) (node (lf 12953559227) (lf 1024059) (lf 12953559227) (lf 12953559227)))) (node (node (node (lf 11208417415) (lf 106115221553312) (lf 3162371) (lf 11208417415)) (node (lf 32437673631771) (lf 7852433429) (lf 3457383) (lf 32437673631771)) (node (lf 106113677910169) (lf 1827035) (lf 119857371365406) (lf 106113677910169)) (node (lf 1499191) (lf 1958063) (lf 16107044931) (lf 1499191))) (node (node (lf 1812111379) (lf 12027664485213765386246) (lf 3490079) (lf 1812111379)) (node (lf 102815008776331) (lf 122060220809366) (lf 3187075) (lf 102815008776331)) (node (lf 127005875364007) (lf 893029) (lf 14362722390) (lf 127005875364007)) (node (lf 66524816023577) (lf 7852679219) (lf 136354072559706) (lf 66524816023577))) (node (node (lf 47830836387863) (lf 15973728464) (lf 3522871) (lf 47830836387863)) (node (lf 1302559) (lf 1117012018962432152) (lf 100065759117336) (lf 1302559)) (node (lf 7315267629) (lf 131957033582792) (lf 128655075131446) (lf 7315267629)) (node (lf 102816351084699) (lf 1693419988130267224) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 7895918115861830975622) (lf 16174948497) (lf 3277139) (lf 7895918115861830975622)) (node (lf 2214846489) (lf 6241869909) (lf 102265050841116) (lf 2214846489)) (node (lf 12550856883) (lf 110016824868412175078228012) (lf 138550948364346) (lf 12550856883)) (node (lf 16980091067) (lf 876635) (lf 16980091067) (lf 16980091067))))) (node (node (node (node (lf 9518817198302440800262) (lf 16980091037) (lf 8389566525) (lf 9518817198302440800262)) (node (lf 84628054252200188107210772) (lf 133605361361107) (lf 3539287) (lf 84628054252200188107210772)) (node (lf 35736342732825) (lf 8389369933) (lf 128653330300956) (lf 35736342732825)) (node (lf 133603213631667) (lf 138554371817676) (lf 128655746220096) (lf 133603213631667))) (node (node (lf 11476885643) (lf 1728707) (lf 3350935) (lf 11476885643)) (node (lf 50031738740763) (lf 14832836821) (lf 3441009) (lf 50031738740763)) (node (lf 725166411895472272) (lf 193520221224992) (lf 138549069316126) (lf 725166411895472272)) (node (lf 1396146124410372118) (lf 1657386792527724592) (lf 126458199326806) (lf 1396146124410372118))) (node (node (lf 10134659219) (lf 5973352521) (lf 3326245) (lf 10134659219)) (node (lf 8043618172539877081226) (lf 66526426882073) (lf 11678122000) (lf 8043618172539877081226)) (node (lf 3288670247) (lf 1612345298024710182) (lf 16107552880) (lf 3288670247)) (node (lf 136902151184567) (lf 133605831098546) (lf 138553901154406) (lf 136902151184567))) (node (node (lf 118207768879251) (lf 1949918) (lf 3506497) (lf 118207768879251)) (node (lf 999887088878043286) (lf 6241869851) (lf 117657945423896) (lf 999887088878043286)) (node (lf 1450033) (lf 131407546245347) (lf 105565599039546) (lf 1450033)) (node (lf 1548349) (lf 136905574121656) (lf 1548349) (lf 1548349)))) (node (node (node (lf 1204363) (lf 1441187618644951072) (lf 139104127525053) (lf 1204363)) (node (lf 6789122479188201341064) (lf 133605361344659) (lf 3440993) (lf 6789122479188201341064)) (node (lf 4362346525) (lf 139103053766869) (lf 11678236702) (lf 4362346525)) (node (lf 1548467) (lf 1974511) (lf 14362001475) (lf 1548467))) (node (node (lf 1215980696489771014) (lf 1646787) (lf 3547567) (lf 1215980696489771014)) (node (lf 102815008792731) (lf 1540279456911474758) (lf 3342709) (lf 102815008792731)) (node (lf 811043) (lf 106994141370980030466244642) (lf 14630469667) (lf 811043)) (node (lf 100617260679318) (lf 132507057660081) (lf 136353804124246) (lf 100617260679318))) (node (node (lf 12013756563) (lf 15638143177) (lf 3162419) (lf 12013756563)) (node (lf 121506840682651) (lf 136903762043081) (lf 119856431841296) (lf 121506840682651)) (node (lf 129205167055019) (lf 130857387704486) (lf 102266795671606) (lf 129205167055019)) (node (lf 16711622809) (lf 136905641320661) (lf 133057014022256) (lf 16711622809))) (node (node (lf 100615582834823) (lf 7583965257) (lf 3227973) (lf 100615582834823)) (node (lf 1318945) (lf 122610245066907) (lf 128653061865496) (lf 1318945)) (node (lf 132504104607919) (lf 1071986469458690218) (lf 119859250413626) (lf 132504104607919)) (node (lf 35738221912093) (lf 1024115) (lf 35738221912093) (lf 35738221912093)))) (node (node (node (lf 4764852231) (lf 106115490054320) (lf 139104060407996) (lf 4764852231)) (node (lf 1269787) (lf 6241820755) (lf 3539297) (lf 1269787)) (node (lf 88521357631633) (lf 139103053652125) (lf 10603749406) (lf 88521357631633)) (node (lf 2007225) (lf 16040943791) (lf 15435874371) (lf 2007225))) (node (node (lf 114910844690577) (lf 1745101) (lf 3326235) (lf 114910844690577)) (node (lf 120409073885339) (lf 122610110881943) (lf 3449251) (lf 120409073885339)) (node (lf 10846928731713944436742) (lf 133056612294850) (lf 12886327360) (lf 10846928731713944436742)) (node (lf 66524279136297) (lf 1085498367919390896) (lf 128657491050586) (lf 66524279136297))) (node (node (lf 1237015) (lf 15906513101) (lf 3359031) (lf 1237015)) (node (lf 8117288054694580748428) (lf 1117012018962530504) (lf 85772107743256) (lf 8117288054694580748428)) (node (lf 128654538793098) (lf 132506789404873) (lf 119858981978166) (lf 128654538793098)) (node (lf 4094124059) (lf 16443662549) (lf 138555109113976) (lf 4094124059))) (node (node (lf 100615985488007) (lf 14027432081) (lf 3162439) (lf 100615985488007)) (node (lf 2214846493) (lf 120960977617050) (lf 86871887822876) (lf 2214846493)) (node (lf 131954281685136) (lf 130857656139946) (lf 131953878499386) (lf 131954281685136)) (node (lf 106115557187741) (lf 942187) (lf 106115557187741) (lf 106115557187741)))) (node (node (node (lf 84122371432583) (lf 1597507) (lf 3187075) (lf 84122371432583)) (node (lf 50029859676187) (lf 14564368595) (lf 3506535) (lf 50029859676187)) (node (lf 106113677910161) (lf 14967070879) (lf 126454441230366) (lf 106113677910161)) (node (lf 31339772698647) (lf 1974385) (lf 16241279043) (lf 31339772698647))) (node (node (lf 3422724115) (lf 12027736542807803314182) (lf 3522847) (lf 3422724115)) (node (lf 120407194820747) (lf 1777753) (lf 3383707) (lf 120407194820747)) (node (lf 127005338427527) (lf 958565) (lf 14631157850) (lf 127005338427527)) (node (lf 12953526455) (lf 134156727894226) (lf 138553095848026) (lf 12953526455))) (node (node (lf 47832447000599) (lf 1818832) (lf 3277117) (lf 47832447000599)) (node (lf 1288047087694594070) (lf 1117012018828214424) (lf 102264782405656) (lf 1288047087694594070)) (node (lf 97318524510375) (lf 136355080093896) (lf 131953610063926) (lf 97318524510375)) (node (lf 103366643826858) (lf 1693419988130267192) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 7896026205551489900690) (lf 1080978823225868432) (lf 3342675) (lf 7896026205551489900690)) (node (lf 35736342749201) (lf 6241869901) (lf 105563585773596) (lf 35736342749201)) (node (lf 12282388627) (lf 139104396091627) (lf 12885450816) (lf 12282388627)) (node (lf 139100906021021) (lf 876603) (lf 139100906021021) (lf 139100906021021))))) (node (node (node (node (lf 1138823) (lf 1581121) (lf 8389369917) (lf 1138823)) (node (lf 84628054252200188107210760) (lf 133604958691475) (lf 3244381) (lf 84628054252200188107210760)) (node (lf 2214830105) (lf 6241755165) (lf 133051376877596) (lf 2214830105)) (node (lf 133602945163411) (lf 138554573168844) (lf 133053792796736) (lf 133602945163411))) (node (node (lf 112159850864778) (lf 1859779) (lf 3449251) (lf 112159850864778)) (node (lf 85232590957988797898440714) (lf 16443449557) (lf 3457393) (lf 85232590957988797898440714)) (node (lf 864779649745617040) (lf 193520221159456) (lf 1425443) (lf 864779649745617040)) (node (lf 101167352135846) (lf 1657386792259289136) (lf 128657222615126) (lf 101167352135846))) (node (node (lf 10403111059) (lf 7047094345) (lf 3162407) (lf 10403111059)) (node (lf 1286173) (lf 8120901717) (lf 102264245534736) (lf 1286173)) (node (lf 3825606697) (lf 128108608643239) (lf 16241770610) (lf 3825606697)) (node (lf 136901614297241) (lf 2007157) (lf 133056611369066) (lf 136901614297241))) (node (node (lf 87421443301511) (lf 1712209) (lf 3522881) (lf 87421443301511)) (node (lf 122056529404058) (lf 6107586587) (lf 119856968712216) (lf 122056529404058)) (node (lf 62126769446957) (lf 130307900334251) (lf 12482797626) (lf 62126769446957)) (node (lf 35738222026781) (lf 136905573990584) (lf 35738222026781) (lf 35738222026781)))) (node (node (node (lf 106662426919046) (lf 106115557171377) (lf 139104597410012) (lf 106662426919046)) (node (lf 7969822190145161576596) (lf 8043744303020015894674) (lf 3473761) (lf 7969822190145161576596)) (node (lf 2214797329) (lf 139103053766861) (lf 100066161770526) (lf 2214797329)) (node (lf 1466517) (lf 16175194287) (lf 14362894422) (lf 1466517))) (node (node (lf 1187857) (lf 1679555) (lf 3244303) (lf 1187857)) (node (lf 120407194837147) (lf 1540279456911474710) (lf 3252619) (lf 120407194837147)) (node (lf 1315106069726691362) (lf 133606435250403) (lf 15704342563) (lf 1315106069726691362)) (node (lf 1515577) (lf 132506789224625) (lf 138552827412566) (lf 1515577))) (node (node (lf 14161240211) (lf 14564270217) (lf 3277107) (lf 14161240211)) (node (lf 121506572230797) (lf 136903762043033) (lf 128652524994576) (lf 121506572230797)) (node (lf 129204361715851) (lf 1908841) (lf 105565330604086) (lf 129204361715851)) (node (lf 136902151184537) (lf 16712114419) (lf 138554572243056) (lf 136902151184537))) (node (node (lf 118207768879239) (lf 5436416017) (lf 3260741) (lf 118207768879239)) (node (lf 18144022470681) (lf 122060556427474) (lf 133051108442136) (lf 18144022470681)) (node (lf 132503030849681) (lf 1071986469458690218) (lf 12483076154) (lf 132503030849681)) (node (lf 68723839311901) (lf 1024107) (lf 68723839311901) (lf 68723839311901)))) (node (node (node (lf 4765048839) (lf 106115490054304) (lf 1958111) (lf 4765048839)) (node (lf 17044376608787) (lf 7852466261) (lf 3162467) (lf 17044376608787)) (node (lf 106113677910173) (lf 995415378645057692) (lf 13087522846) (lf 106113677910173)) (node (lf 2007229) (lf 1958119) (lf 15704342595) (lf 2007229))) (node (node (lf 936836693155217544) (lf 116561924391106) (lf 3359007) (lf 936836693155217544)) (node (lf 102815008776339) (lf 122060287959250) (lf 3506553) (lf 102815008776339)) (node (lf 10847144904496058220550) (lf 827491) (lf 1425475) (lf 10847144904496058220550)) (node (lf 66524279136281) (lf 1085498367650955440) (lf 131956025983066) (lf 66524279136281))) (node (node (lf 17044108140563) (lf 15906611405) (lf 3424567) (lf 17044108140563)) (node (lf 8117414157133615939732) (lf 977398781112287384) (lf 86871619387416) (lf 8117414157133615939732)) (node (lf 128655344099466) (lf 136904835915977) (lf 12214640694) (lf 128655344099466)) (node (lf 3959840795) (lf 16980582645) (lf 3959840795) (lf 3959840795))) (node (node (lf 118208171532423) (lf 16174948553) (lf 3293511) (lf 118208171532423)) (node (lf 18144022437905) (lf 122060489244826) (lf 11678220316) (lf 18144022437905)) (node (lf 1466419) (lf 1941613) (lf 133053390143546) (lf 1466419)) (node (lf 139101174472891) (lf 942171) (lf 139101174472891) (lf 139101174472891)))) (node (node (node (lf 110511187435657) (lf 581699) (lf 3227907) (lf 110511187435657)) (node (lf 50031738724379) (lf 14832804051) (lf 3342701) (lf 50031738724379)) (node (lf 88521223381137) (lf 1827031) (lf 128653464518686) (lf 88521223381137)) (node (lf 1396146674501828646) (lf 62129454063665) (lf 16241942642) (lf 1396146674501828646))) (node (node (lf 3422773267) (lf 5436416071) (lf 3178789) (lf 3422773267)) (node (lf 120409073901723) (lf 8120901719) (lf 83572547584016) (lf 120409073901723)) (node (lf 127005875298439) (lf 57731273252903) (lf 1425509) (lf 127005875298439)) (node (lf 12416639129) (lf 134156727894194) (lf 15704342629) (lf 12416639129))) (node (node (lf 47832447049751) (lf 1949904) (lf 3350935) (lf 47832447049751)) (node (lf 1288047087694561294) (lf 1794139) (lf 105563317338136) (lf 1288047087694561294)) (node (lf 130853696299178) (lf 136355549880520) (lf 133053121708086) (lf 130853696299178)) (node (lf 103366643826842) (lf 1693419988130136120) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 7896026205551489900678) (lf 1728595) (lf 3359063) (lf 7896026205551489900678)) (node (lf 2214846481) (lf 8389369947) (lf 10469531676) (lf 2214846481)) (node (lf 16308953267) (lf 132507057873101) (lf 13087801408) (lf 16308953267)) (node (lf 12953559197) (lf 745531) (lf 12953559197) (lf 12953559197))))) (node (node (node (node (lf 1204359) (lf 1441187618913452064) (lf 68727329235005) (lf 1204359)) (node (lf 88520954929301) (lf 133605361377491) (lf 3318163) (lf 88520954929301)) (node (lf 35736342732817) (lf 8389369885) (lf 136349911810076) (lf 35736342732817)) (node (lf 133603213598867) (lf 16175194347) (lf 136352327729216) (lf 133603213598867))) (node (node (lf 112160656171146) (lf 696397) (lf 3482023) (lf 112160656171146)) (node (lf 87421711769747) (lf 16443482325) (lf 3506545) (lf 87421711769747)) (node (lf 319523) (lf 193519952724000) (lf 12214255651) (lf 319523)) (node (lf 101167352135830) (lf 132507057856721) (lf 131955757547606) (lf 101167352135830))) (node (node (lf 12013723795) (lf 14564335817) (lf 3309863) (lf 12013723795)) (node (lf 33537051025429) (lf 8120901657) (lf 105562780467216) (lf 33537051025429)) (node (lf 7046897705) (lf 130857454854370) (lf 16644423800) (lf 7046897705)) (node (lf 12953526425) (lf 13724936101522781798484) (lf 136355146301546) (lf 12953526425))) (node (node (lf 100615985504407) (lf 7583965261) (lf 3547567) (lf 100615985504407)) (node (lf 122056529404054) (lf 122610379350227) (lf 10201374744) (lf 122056529404054)) (node (lf 62126769446953) (lf 131407411962027) (lf 13087752250) (lf 62126769446953)) (node (lf 68723839311931) (lf 136904768684216) (lf 68723839311931) (lf 68723839311931)))) (node (node (node (lf 1006706695) (lf 106115557171361) (lf 139104597409980) (lf 1006706695)) (node (lf 7969822186296669536392) (lf 8929188018558074372242) (lf 3490145) (lf 7969822186296669536392)) (node (lf 4362346521) (lf 139103053766813) (lf 102265185058846) (lf 4362346521)) (node (lf 2007219) (lf 16040943847) (lf 14630469699) (lf 2007219))) (node (node (lf 114910844559501) (lf 1679561) (lf 3522841) (lf 114910844559501)) (node (lf 102814874558611) (lf 1540279456911376406) (lf 3375481) (lf 102814874558611)) (node (lf 1368103) (lf 128658297348290) (lf 12215238710) (lf 1368103)) (node (lf 35737953558553) (lf 1085498367919587536) (lf 14630559834) (lf 35737953558553))) (node (node (lf 14161436819) (lf 6241787981) (lf 3309875) (lf 14161436819)) (node (lf 121506840682645) (lf 136903762026649) (lf 133050571571216) (lf 121506840682645)) (node (lf 129205167022219) (lf 66528037642343) (lf 12214362166) (lf 129205167022219)) (node (lf 1531963) (lf 139104664576213) (lf 136355683172466) (lf 1531963))) (node (node (lf 100615985488019) (lf 7583965201) (lf 3293509) (lf 100615985488019)) (node (lf 18144022470673) (lf 999920078253867162) (lf 136349643374616) (lf 18144022470673)) (node (lf 132504104607889) (lf 130857723322538) (lf 126456320278586) (lf 132504104607889)) (node (lf 11658900734477227884572) (lf 1024091) (lf 11658900734477227884572) (lf 11658900734477227884572)))) (node (node (node (lf 10134560903) (lf 106115489988768) (lf 1949918) (lf 10134560903)) (node (lf 17044376608779) (lf 7852499029) (lf 3359079) (lf 17044376608779)) (node (lf 88521357598865) (lf 14967070935) (lf 117658348077086) (lf 88521357598865)) (node (lf 1098981675520901268) (lf 16040911023) (lf 15705071722) (lf 1098981675520901268))) (node (node (lf 936845489248239752) (lf 56630687883271) (lf 3440927) (lf 936845489248239752)) (node (lf 120407194820755) (lf 122060287959190) (lf 3539321) (lf 120407194820755)) (node (lf 100617059360903) (lf 860261) (lf 1597614) (lf 100617059360903)) (node (lf 66524816023593) (lf 1990771) (lf 133055537627226) (lf 66524816023593))) (node (node (lf 30238650343447) (lf 15906480269) (lf 3506487) (lf 30238650343447)) (node (lf 8117414155484147122316) (lf 1117012018962530456) (lf 11678187544) (lf 8117414155484147122316)) (node (lf 4094042157) (lf 136905372803273) (lf 126456051843126) (lf 4094042157)) (node (lf 103916399648923) (lf 2039929) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 118209782145159) (lf 14027399313) (lf 3162451) (lf 118209782145159)) (node (lf 35736342749209) (lf 1810525) (lf 100066027552796) (lf 35736342749209)) (node (lf 11289920815357025861650) (lf 62129722712109) (lf 136351925076026) (lf 11289920815357025861650)) (node (lf 12685107357) (lf 942139) (lf 12685107357) (lf 12685107357)))) (node (node (node (lf 109961364447366) (lf 680003) (lf 3285391) (lf 109961364447366)) (node (lf 32437673615379) (lf 16443416787) (lf 3285391) (lf 32437673615379)) (node (lf 106113677893785) (lf 1826975) (lf 133051511095326) (lf 106113677893785)) (node (lf 1396146674501828630) (lf 1657386792527921232) (lf 16643981379) (lf 1396146674501828630))) (node (node (lf 5570256915) (lf 7047028807) (lf 3260709) (lf 5570256915)) (node (lf 120409073868939) (lf 5973401625) (lf 85771570872336) (lf 120409073868939)) (node (lf 100067236438150) (lf 1612345848116297798) (lf 15436464230) (lf 100067236438150)) (node (lf 16711622839) (lf 134156727763122) (lf 16241279077) (lf 16711622839))) (node (node (lf 87421443301523) (lf 15973728464) (lf 3375425) (lf 87421443301523)) (node (lf 122606352326807) (lf 6241869907) (lf 10201096216) (lf 122606352326807)) (node (lf 130853696299174) (lf 1925227) (lf 136351656640566) (lf 130853696299174)) (node (lf 103366643761306) (lf 1693419987324829752) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 7896026205551422750854) (lf 63228026216531) (lf 3424599) (lf 7896026205551422750854)) (node (lf 4362346527) (lf 6241869853) (lf 117658213859356) (lf 4362346527)) (node (lf 16308986035) (lf 139104127639757) (lf 117660629778496) (lf 16308986035)) (node (lf 16980123837) (lf 2072701) (lf 16980123837) (lf 16980123837))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xde215ac2870569 0x91c11a43398672 0x1756132825e86f3 0x10d22ebc4bb092d) (w 0x36c22f84358976 0x176e05180da8bb3 0x16e4290857701fe 0x119621584648bbb)) (q (w 0x12c22efc09303b9 0x118623085e18966 0x128e25884b30945 0xd1a16dc24705b5) (w 0x12cc24545e3865a 0xc9c258c4b10bcb 0xf622f4c3dd0bcf 0x10d424445eb869e))) (q (q (w 0x17be25d84ae8bdb 0x98224cc4270931 0x17bc22945f18492 0x17ce11283688bdf) (w 0x12822fac28705d9 0x9dc11a44a18976 0x10ac21d427384e6 0x10ae0a5816084ef)) (q (w 0x6a22fbc183034d 0xda22fcc06b026e 0x175419345fb865a 0x17fe03280e68bfb) (w 0x18061fc83fb0ad5 0x125a225c4b90895 0x128c1d044978942 0xdec1d744a187be)))) (q (q (q (w 0x180e1e483be8947 0x38a302c1fb03b9 0x1a6285853900d2 0x123a303c58d0019) (w 0x182e23186098922 0xc92212c42508a9 0xfbc2bc44558bda 0x1644006460d8ad6)) (q (w 0x15f62be800c8c1f 0xbc2308c5670019 0xe642994613861a 0x185e11182ec8c2b) (w 0xf72229c4bb08a5 0x114c22f461988c2 0x10a422b461b8342 0x11fa214c4390342))) (q (q (w 0x115e21b84398966 0x12ec23e44b3855e 0x187e21284368c3b 0x15fc2a881b10b55) (w 0x188e18682348c43 0x18962a882bd0abd 0xf92313c61d0911 0x107c22642cd859a)) (q (w 0x8a220fc43f02ee 0x108c221444d88d2 0x17c0714423825a 0x38e1e483e480bf) (w 0x76a221c3cd07c9 0x822314c1dd0046 0x2f4074462b8c16 0x2e405a860e8c5b))))) (q (q (q (q (w 0x52c1b740b5817a 0x3a618f80e88173 0x84a317c399082d 0xf241de463182d6) (w 0x18d61e483e08c67 0x16ca31bc18b0349 0x1806300857107fa 0xd2231bc1390c6d)) (q (w 0x142231cc139072e 0xd2a31dc1e703ca 0x14dc006463d844a 0xec4124835a8c7f) (w 0x92c1da46418766 0x109c2524643848e 0x14e415e8546884f 0x19161298384894b))) (q (q (w 0x191e118823304f5 0x32324c17503b5 0xe0a038c07500e2 0x192e1da83b104e2) (w 0x19360c4819103b9 0x1062327c0bd01c9 0xc21e86518972 0x10640014653825a)) (q (w 0x17bc1ef44198836 0x6c4277441b8342 0x6c42994655835e 0x9d411a46578a5e) (w 0x196e0da83dc8cb3 0xbb232ec27504bd 0xdec1b5465f84fa 0x198e0a5815c8cc3)))) (q (q (q (w 0x19961e281e30821 0x39a333c37b0819 0xc2c311466980e2 0x11de25c84768617) (w 0x58c0af462388d2 0x19b60fa84108cd7 0x98a337c12f0341 0x6d42c346718722)) (q (w 0x19d61ca82628ce7 0x13ea33bc39504b1 0xb0c1ee41e983d2 0x19ee1ac83e08cf3) (w 0x85a33ec14d02c1 0x5c433fc2190322 0xc328846882e3 0xe4c19744698452))) (q (q (w 0x60c0d54651872e 0x1a0e1c0840c8d03 0xc8a342c2a50819 0x9bc193462b8c56) (w 0x124624884a68d0f 0x60c0ee8191034d 0x1a2615383ba894f 0xc8a345c39104b1)) (q (w 0x107c096468d857e 0x115c15643b98772 0x17b4191441f81b6 0x36a347c0db08af) (w 0x60c1e1469180b2 0x1a560bd81a68d27 0xf9234bc32d0775 0x186410346998322)))))) (q (q (q (q (q (w 0x189e31383268c33 0x1a6e0c7819503b5 0x36a2f6c5ed064d 0x179c1ef469d8132) (w 0x134a2f3c34f058e 0xae2077c4bd01de 0x45c07342b9863a 0x123e248848e8d3f)) (q (w 0x392248c1830779 0x187c0cf46a1815a 0x1a8e0c483e48c3f 0x11fe23f85e50645) (w 0x11f406d82e50559 0x122423384bb0876 0x17b406d443b8926 0x17425980da88fb))) (q (q (w 0x142c05484f48967 0x152225dc0f9020a 0x3e426b45e587de 0x1a960be83be8bdb) (w 0x1162238c4710451 0x123c190445988ce 0xd8c12f46a7873e 0x97620a825c8d53)) (q (w 0x60c29746ab84a6 0xbb618c82ec8d5b 0x36a357c387082d 0x121c25446b180ba) (w 0x1ace11483c708de 0xab235ac34f067d 0x69a35bc48b0872 0x1a6420846b98092)))) (q (q (q (w 0x11ae23582288d77 0x105a35ec1890779 0x175419046bf871e 0x1b0e1e4840c8d83) (w 0x18c2f6c5ed0a15 0x18e29b800d00e2 0x8a2038c3cd0d49 0x63c1e1446f88de)) (q (w 0x9c412f46a58776 0x13d405486688d8b 0x3fc08580690a16 0x1a6154853701d6) (w 0x17da334c18b081d 0x188c11446c7838a 0x2fc17a46238502 0x1b2e02e819e8d93))) (q (q (w 0x1b3605581f303b9 0x1b3e196838f06d1 0x692368c1b90c31 0xf92369c1a70032) (w 0x89419841c38386 0xa36111828c8663 0xa42147c223051d 0xc6430942918446)) (q (w 0x19de18e86768c27 0xf1a36ac31f0c5d 0x4a40bb43c78676 0x4ce093813282ef) (w 0x4d2140c21f0501 0x87411d4135824e 0x8e610e82388477 0x39a095c12b0655))))) (q (q (q (q (w 0x83431b432b863e 0xee619d83b8841b 0xa210c4210005 0x10f40964003883a) (w 0x10f621f812c883b 0x8a2096c4410259 0x119c217422988da 0x10fe25c8494885f)) (q (w 0x1112220c4b908e5 0x12b400144458972 0x119e256846a8007 0x8a221ec49f0879) (w 0x121c23a4229893e 0x1086243842088d7 0x10ca236c48708dd 0x1174224443388ba))) (q (q (w 0x114622e84508893 0x4ae19a82210255 0x3219ac225065d 0x86c006445d844a) (w 0x11ce1c9867c88df 0x3223ac5150019 0x4a41dc44878b2e 0x12561c584168773)) (q (w 0x82224fc02302a5 0x1084227420988ca 0x12b604982f0889f 0x1a2225cc09b0d61) (w 0xa7c1e14597853a 0xe2420b4637877a 0x19f605581dc8713 0xf7a344c04f0519)))) (q (q (q (w 0x58c1a6820b08c2 0x8521d7c3b3075e 0x16420f4461838e 0x1b66072850a8daf) (w 0xab236dc38506d1 0x19941ee46dd80b6 0x1b8625786df840e 0x1b8e241861d08ca)) (q (w 0x18aa372c1910821 0xc4c11a46e78216 0xa8c34243118622 0x1a1608782068627) (w 0xd1a034c06909ad 0x43c03446e986a6 0x1bae100853280d3 0xec61d982490761))) (q (q (w 0x1a922f1c38f0bc5 0xf1c1ec46ed865a 0x1bc61e883bc8ddf 0x14cc379c1ff0429) (w 0xc2237ac0eb0216 0xda2184c467090a 0x71c26b436986fa 0x42c08286f50a66)) (q (w 0x12161c384a288cf 0x18c03a806d0bd9 0x1b618b85f480c7 0x1d6103860b0645) (w 0x77a251c0bf05e1 0x1adc19145ed83ea 0x1ade05981dc8beb 0x4ca0f2c1e50dcd))))))) (q (q (q (q (q (q (w 0x62c0ef4133888a 0x89c377444583c2 0x108c24e84ab0672 0xe941ef8159028a) (w 0x123424584270bc2 0x5661a783210d4e 0x1212113c45501b5 0x77a19cc2470496)) (q (w 0x692058c14f0162 0x6b42fb44558306 0x12763328206890b 0x1b622fbc0ad09e9) (w 0x44c072466581d6 0xb2c16482348227 0xade03b82b68593 0x1a9e16882cf0469))) (q (q (w 0xde6151825106f1 0xf9236cc1e7040d 0x13d2373c3cd037e 0xbdc17f84110406) (w 0x1bde0c181dc8deb 0x1be61e6817f077d 0x142c059831b01c9 0x3ac08580ff09ea)) (q (w 0xeec34483bc8df7 0x142c2fb86648d13 0x39a2fbc0f9020a 0x142c33284bb00c6) (w 0xbb2031c0eb01f2 0xfd42a240e78536 0xe441f9854085db 0x19962a282630977)))) (q (q (q (w 0x1b7237ec1cb07c9 0x99412d46dd857e 0x63c0ca81dc8dff 0x1c0e24783a28e03) (w 0xda2073c2a301cd 0x12c419143698722 0x1c1611883148963 0x5960b281670845)) (q (w 0x17406e41678416 0x1c2637584f48e0f 0x6b432b81f50429 0x1c361f685408e17) (w 0x1bfc190470f8a92 0x1c3e338870e8643 0xa1c388c3f90a75 0x14dc33a832f0776))) (q (q (w 0x1c3c33885410792 0x142a389c6650a8e 0x60c297805d0c5a 0xab429d853100a6) (w 0xef413e83f907f6 0x187433a832f0776 0x15041e485370912 0x1c4c29c83210ce2)) (q (w 0xc8633285470e1e 0x105c1c883f90a81 0xd7c2ea81588c5b 0x17ac1e283bb065e) (w 0x14f429b848b0bc2 0x14fc2a183b70a4a 0xa1c1ff86c10e27 0x14cc0fa84608e2b))))) (q (q (q (q (w 0x18c03484d70e2f 0x14c4304832301d6 0xf142f583fb096a 0xe442a0832f0776) (w 0x18b429d82870e2a 0x18e29f85430a6e 0xd0420e819b0265 0xe941b08377028a)) (q (w 0x149429e8159073e 0xaac11b85d5069e 0x178413e83df055a 0x1c4c30e85d7084e) (w 0xedc244848d0916 0x1b042a1853f069e 0x1a6031853907fe 0x17426b81190a15))) (q (q (w 0x14bc32b870b00b6 0xef413e8183055a 0xf7c29883c50776 0x18742f083fb0bd6) (w 0x4661a784890916 0xfec29886fb0e2d 0xc8c07585f709ae 0xe442a0832f0232)) (q (w 0x14e4316853b00d2 0x1c3c33a853f00c6 0x150c33285370642 0x19ec124825a80c7) (w 0x1c3c1e483e10cea 0x18c15d86650a8e 0xd0400a823880d3 0x150415a87108267)))) (q (q (q (w 0x1a41eb84a50ce2 0x18e33280630576 0x1972034c6c50469 0x9c432c41458716) (w 0x8d20cdc25902b3 0x8de1bd83390626 0x176a031c49500c5 0x75c177423980ba)) (q (w 0xf3c14184110782 0x135a034c30b00d2 0x118212cc52f0d8e 0x14cc07c84d701d6) (w 0x179429d427181fe 0x12a2143c0630632 0xbb429d42ab88da 0x1ab2176c319056b))) (q (q (w 0x9f417283bf0d62 0x962177c3fd0a62 0xab4029805d00b2 0xf241fe853105de) (w 0x122430e849304ee 0x12141ee42598646 0x36c1e2852f00a6 0x14e417282ef0d62)) (q (w 0x14c418f850b063a 0xb9618c853b07fa 0x60c177c1bd034d 0x17402c852f09ae) (w 0x14c417282ad00a6 0x178412c854707fa 0x122424582770c3a 0x142c29c83230926)))))) (q (q (q (q (q (w 0xc64176853b063e 0x1bf426b4259863a 0xaec25282bf0792 0xc7429c825905cb) (w 0x966031828705da 0x3fc079870904e1 0xc7c285828704b2 0xc64131406380c6)) (q (w 0x98618c826084b3 0xa1e25a86090bf9 0x1b2176c3190ce1 0x4f41a4406d85ee) (w 0xc8618c86748627 0xbf429d82ed0e19 0x98a19cc54900c6 0xc6432f4361863a))) (q (q (w 0xe7e25d854486ef 0xad61cf82590569 0xce415a83d10de9 0xcfa1cfc53b00c6) (w 0x1b403141338266 0xe7a036c39f056a 0x94c130433f8642 0x12161fd85308783)) (q (w 0xe04130827500d2 0x18c17b840d0782 0x150429b832f0632 0xe7c19c82b505da) (w 0xa1c2f54069867e 0xcfc29f83190a86 0xf242a383c5073e 0xa1e19c82b500d2)))) (q (q (q (w 0xa1c0ac8261073d 0xce429b8069079e 0x123c1d24069856a 0x14e2130c26f0d0e) (w 0x75c242428785ca 0x10441de83810c26 0xc9a0ebc541081a 0xf242a381190dfe)) (q (w 0xcbc1c5854303ae 0xa1c17680690a82 0x1b429c833f0a7e 0xce415a839f0632) (w 0x1a603182f70a6e 0x9c2036c27f0559 0xc7c28580ff0dd6 0x14ec17f84f504c6))) (q (q (w 0x964034833900c6 0x8540c984108233 0x17fc31f41d78402 0x142c08980a70152) (w 0x14cc08780ff09ae 0x119c27a80eb03ae 0x4440b88532814f 0x10541c580a70986)) (q (w 0x1a407583390232 0xf92031c06305ee 0xf54208406987aa 0x2a61e88410814f) (w 0x44e13787030d0d 0xf8a08cc3cd07c5 0xcb436d4171832a 0x9c618d86a083af))))) (q (q (q (q (w 0xa1e00c80490019 0xdba15ac3f90ab1 0x6e42af42e5829a 0x7860a581e0865f) (w 0x1d616381b900e9 0xeea19cc2ff03c9 0x77a19fc2a50536 0xcc41b9439f8296)) (q (w 0x2e41d5815c8783 0x62c1df43ab8296 0x121614d828c88cf 0x1042247c14102c1) (w 0x5540b044a58316 0x12d60bf81da8953 0xb5e16b823105b1 0x1182155c2ab0ddd))) (q (q (w 0x61c0ee42d983fa 0x130e0fe82148977 0xef227ac24b0469 0x862285c17f079a) (w 0x12c0ed411b8236 0x424279452583be 0x125e24b83408a5f 0xd2c1a6812f0835)) (q (w 0xe2c0cd4347868e 0x14c630d820a8337 0x572299c0470019 0x4dc2544537871a) (w 0x14c60d785308a77 0x139209fc13f0695 0x2ec072453d821e 0x103c12a83148177)))) (q (q (q (w 0xc3c178453f8822 0x17aa056c0ad0a83 0x1cc2994543878a 0xa3a2a3c1a9034a) (w 0xcd41de428f853a 0x62427a83e28a93 0x157e1bf866889eb 0xeec2af822309e9)) (q (w 0x1a8c19f83c9077a 0xd2a27ac3c9077a 0x92c1ac455f8276 0x179602e82ac8bab) (w 0x131e28880fd098d 0xc8a2f5c39106e5 0x5a42c245f7860e 0x2dc02f44cf899e))) (q (q (w 0x2de0c983bc80bf 0xf7205cc3930171 0x6440ed44b18962 0x17fe14e828c8bfb) (w 0x14222fec1890bf9 0x58230dc2fd05fe 0xe640af462d8732 0xb1c2724657826e)) (q (w 0x9bc2f346598b72 0xc1c2dd45e7821a 0x103a183c61b0a02 0x11fc036461b8792) (w 0x197e12a83808cbb 0x1996208840f0296 0x76a334c1930bfa 0xe4c215468783f2)))))))) (q (q (q (q (q (q (q (w 0x1a860a583728857 0x12ee25d804d077d 0x197e207865f0821 0x19a410a46a38326) (w 0xba42ff466983e2 0x1b0600c815e8d5b 0xc2c18a46c5882a 0x946153831104a2)) (q (w 0xa9e1f185d507c9 0x77218ac15b0349 0x63c0ca869b0046 0xe861a783a08bab) (w 0x1b1e28f83f50a31 0x94620782510825 0x104e28c83f90a39 0x14621dac38b0769))) (q (q (w 0xdec20746db87fa 0x9e613c81228dd7 0x1212377c13902bd 0xd4c11a42c98592) (w 0x8bc0eb435386fa 0x75e1e8835306ba 0x5f41de8637079a 0x140a686cf027e)) (q (w 0x178c196838f0a2a 0x13c09d8474827f 0x142c1dd83bd02a2 0x4ec0a84353879a) (w 0xef4027817f08ea 0xf4c0eb41518776 0xd2c28a835302a2 0x4fc2f1832d071e)))) (q (q (q (w 0xcb41b9838f0bf6 0x97412d413f871e 0x75e124835c82a3 0x96e15e82bf09dd) (w 0x16ac163c2c709c5 0xe641b0425b84b6 0xf4e1c9841686a7 0x147a012c2570049)) (q (w 0x6ec109413f827e 0x77c0a4853288eb 0x444260450b83ba 0x8cc16a451581fe) (w 0x89419945ab845e 0x178e11286508667 0x131a143c223050d 0xc6c05644c78a2a))) (q (q (w 0xb6608f82d8815b 0x1a7a163c2bd058d 0xc6c02f451580ca 0xb2611182c880bf) (w 0xeaa2fdc3190d15 0xe6424743ab870e 0x1ec003807c891f 0x1f60c384ba80f7)) (q (w 0xaa03ac10f00e9 0x962015c003085a 0x8bc1c141878732 0xe361c684168707) (w 0x69a216c06f0d29 0xe0c1ad44bb8316 0xdb61c9836c86b7 0x8521c1c5970d11))))) (q (q (q (q (w 0x32328c1ff0376 0x173a2a3c547026e 0xd2a34fc5c1069e 0x95c013434b8666) (w 0x1b3e02281dc84af 0xdc224fc49f03b9 0x116a1b8c38f0662 0x17c41ac438f887a)) (q (w 0x52c1c9815c887b 0x17c6137870288b7 0xbd2322c64502a1 0xe4c1e046f58632) (w 0xdc61b8836e8df7 0x69a37fc18303b5 0x1c0e0c184550032 0xe02384c13702bd))) (q (q (w 0x1140d3470b86e6 0xd6e1ad864a8e1b 0x106a387c1390349 0x106e0da82c300b6) (w 0x135a388c1f903b9 0x5ec0d247138732 0x1c5e04c85008e2b 0x84c20783a907c5)) (q (w 0xf8a38cc1ff07aa 0x28c38b471b8792 0x1c660e487188e2f 0x198238ec1f503b5) (w 0x7d42074661870e 0xfdc1f985708e3f 0x17402b84e28e43 0x42408284bc8e47)))) (q (q (q (w 0x140aa815c8e4b 0x27405184f282ab 0x136402c8550813b 0x1740d040a38e46) (w 0x6bc07b82068e47 0x1754367800c8e4f 0x6940d38019032a 0x12aa2eac18f0326)) (q (w 0x5a410b445188a2 0x89411186a48e53 0x1cae0c183be8d4b 0xd9e2f1836702a5) (w 0x1a122f1c3fd0b41 0x6e4342472d88ca 0x1cbe0b485388d0b 0xdca398c06b0351))) (q (q (w 0xc642d04733829a 0x1cde1a883e28e6b 0xbca1bec37d06dd 0x18dc14642f38126) (w 0x58c0ae47398786 0x1cf61a2864a8e77 0x85239fc2d909fd 0xfec2d247418312)) (q (w 0x1d1617383be8e87 0x1d1e21a81d501b5 0x10421f3c6a707cd 0xc642f147498792) (w 0x29a2f1c5690c5e 0x72410a40a783fe 0x190c12a82348e97 0x178c29c46438766)))))) (q (q (q (q (q (w 0x1d3619684f48bc7 0x1d3e1bd83870765 0x190a3a8c0a30a2d 0xc7c35746438546) (w 0x64c0c8840e8ea7 0x1d0e3a185688eab 0xcb4378c17d0de1 0xf7c14a83c68eaf)) (q (w 0x6440d2429587b6 0xfbc2d943db8316 0xfbc2c0475987da 0x6c427b475b8b12) (w 0x1d7e1f585b68ebb 0x16e2227c44f02ed 0xf723b0c5d305fa 0x101e2578207080e))) (q (q (w 0x292012c02501ad 0x11ea001c0030862 0xfc14080a50866 0x87410f82b0814b) (w 0x4a401e844e81af 0x17430f86b0807b 0x7be1c781ee8253 0x1d7a16fc2df083d)) (q (w 0x134242438f87de 0x13cc18d85008863 0x113e18c85ba8867 0xe3c2dd83f50ba1) (w 0x11ee04d868e871f 0xa8c30fc24b05a9 0x1362347c3e507c6 0x1372197c655065e)))) (q (q (q (w 0x135232ac6550ce6 0x19ce15480a300b6 0x115a37ec3d50df9 0x171222bc4b905fe) (w 0x147a3afc3f507f2 0x53c1b7476387ea 0xbfc23d414f882a 0x127e24f81da88f7)) (q (w 0x11c23b2c3eb0b51 0xbba3b3c3050602 0x1041dc476982f2 0x1dae1f885ba8773) (w 0xcde19d833707b1 0xcee2d0805d0aa5 0x186216fc2e305bd 0xc8a171c4050802))) (q (q (w 0x1ce216fc43b05be 0x10060c1870308ba 0x1d7c2d983f30b6d 0xd61328034880b) (w 0x10ee00280070181 0x16ce00280070185 0x1daa028c0510115 0xc7c28c470387fa)) (q (w 0xd941c1475f8632 0x110a1c1c40f0822 0xfe42e444438396 0x7723acc7590b76) (w 0x1d74283476b82fe 0x1d760d885b88a0f 0x17123b6c0f309f5 0x1716390857507f6))))) (q (q (q (q (w 0x16a41f9c3f30b49 0x15dc1fd85c68e43 0x14741fd850e8edf 0x3cc07e84be8ee3) (w 0x1dd60ff865e8ee7 0x171e2e383f90b71 0x1dde0c581950779 0x15e22b8c3f10ae1)) (q (w 0x15623bcc3fb07da 0x148a2acc54b07f6 0x11823bdc51d07da 0x14bc260446183fe) (w 0x1c0c306452f8ee6 0x1b6e36d850e8c1b 0x17461fb83f10ba1 0x17442bc83eb0ae9))) (q (q (w 0x115e079845687d7 0x1d7a2e8c3d10cbd 0x1042381c31f0ec6 0xff42ba47638d1e) (w 0x3e426e477387ea 0xfdc2db477d81fe 0x13523b9c7730ad6 0x136a3bfc0ff021e)) (q (w 0x1e0e272878187fa 0x1e1627283f509d9 0x1e1e2a983fd0a95 0xb7e02c82bf05bd) (w 0x1e2607c80f309a5 0x1e2426a810509e5 0x1a60df80688f13 0x1e2e271810d0991)))) (q (q (q (w 0x1c94269810d097d 0x1e3600082808e4b 0x1e3e27882bf0b59 0x1e4607e810d09a9) (w 0x1e4426080f90979 0x17243bc8570897b 0xfc42e945718ef2 0x1a523bcc5770b93)) (q (w 0x176c280469580c2 0xa3c36447918d3a 0xafc2b4428f8946 0x66433944a389b6) (w 0xdf61c8837c8ce7 0x2ea364c4150e11 0x11c36740bb8636 0x1bbe1cb86ee8d9f))) (q (q (w 0x11ea155c3370555 0xfec26d447b81e6 0x88c1dd479389d6 0x1ce039832a8447) (w 0x135207ac0f5097d 0x3b407a40ef81de 0x35c2c540ed81de 0x6060c0800c81eb)) (q (w 0xc560bc831503b5 0x1a82195c2bd0ad1 0xd6c32044bf8726 0x4e41cb834a86b7) (w 0x130e0dd84c28697 0x15a6031816b0cfd 0x16c2350c2bd0b59 0x13023cac56f07fa))))))) (q (q (q (q (q (q (w 0x3b407784f30202 0x3be0ff847481db 0x15da080c62f00c5 0x11cc00644758656) (w 0x1df43bf85108983 0x5240fc86fe8efb 0x1e661fc85808f2f 0x17d20c0c18103b9)) (q (w 0xbd4178827d05ee 0x18441fe860e85e3 0x17d63b6851085eb 0x1602307c3930e65) (w 0x13ca399c56307fa 0x13ce2fa810b01fe 0x16d22fac0ff0e65 0x3a23b6c57307fa))) (q (q (w 0x49406a406f80de 0x13e02786b881ab 0x16b2074c18f0949 0xfec30841258eca) (w 0x1341e144a5890e 0x17d436d404b8096 0x4dc1cc84a88beb 0xa3e005828e8d73)) (q (w 0x123a339c6730ea1 0x19542a6448f8292 0x1d4607f85828cab 0x1d9628c80ff0b01) (w 0x1d2a28ec7510a39 0x3c4280474b83fa 0x14f42c040f18a32 0x1e6e0da83468a7b)))) (q (q (q (w 0x36a0b6c16d02bd 0xe1c1d844298852 0x8bc38243b186f6 0x160408585008e0b) (w 0x2be057800c8f3b 0x4f609e80770d01 0x1bfc37b8023015d 0xe5e1cb855e815f)) (q (w 0x1cb212ac2550171 0x42c2c1455f835e 0x1cec10546818a06 0x13ac1fc84e48e5b) (w 0xad615a855289d7 0x7d439dc1c70c61 0x1bdc01186fe8f3f 0x88e11282228f43))) (q (q (w 0x28e05186730a19 0x1e215bc31d056d 0x11a203cc0050016 0x36a234c293007e) (w 0xe602a80830072 0x19e202ac4cf0a89 0x10d42f0845f093a 0x1b7a24ec1b9086e)) (q (w 0x10dc21a85e108be 0x19e622f86e08ce7 0x17ea1b8c37f06e1 0x93400f46df848e) (w 0xf1c2288176849b 0xaf433b85a8878f 0x124c2af855c88a3 0x151419181630dde))))) (q (q (q (q (w 0x141408782ff0672 0x7e410185850aea 0x10442db81e303fe 0x13b415282a301ce) (w 0x167415d86a7046a 0x10341bc81508407 0x542152c59d07aa 0xa92101c203048e)) (q (w 0x1a1a101c20306fe 0x1012152c14b02f2 0xe3a152c2a50632 0x1dca152c2a50632) (w 0xbc2152c2a50632 0xc642c042ff857e 0x157e1ea86ba8673 0x18a2bac32f0ca9))) (q (q (w 0xc2c20845b78856 0xdec2f982508cab 0x15c07b853084a3 0xf542fe83e480af) (w 0x60c38684008a63 0x119e0ca84668803 0xc560f883150425 0x19de075872f0cfd)) (q (w 0x1a1e33b810b0afd 0x38403281f70a15 0x138c28b80630156 0x1a1c27f810f01fe) (w 0x163433b85e30afe 0x42439f406581d6 0x1e2c26481110afe 0x2ac0ef406580ca)))) (q (q (q (w 0x38617e83228157 0x89a088c3ef0b59 0xc9a01ac053006a 0x12241ef820b073a) (w 0x10dc21a85e108be 0xbf61fc85a0844f 0x4620b8c19102e1 0xfb42d641198392)) (q (w 0x169419082fc873b 0x134175828c85fb 0x1ddc0ee83c30c6e 0xcb435f84c982fe) (w 0x178a17ec5e305fa 0x4442d0450b8992 0xefc0ed82eb03f2 0x52c0bf869b03c2))) (q (q (w 0x142c19a81118bc6 0x1a9c07142fd85fa 0x145e13783248a17 0x19de0a583930e59) (w 0x16a417ec2fd0c5d 0x52c29845a98a72 0xdc435385e30a72 0x6bc27186210b1a)) (q (w 0x1c840a5857f0aa2 0x49429c85e3076e 0x19221b8c5a9076e 0x114c390819d0296) (w 0x117c33b87208c43 0x16a41db837100ca 0x1962f185390afe 0x154403281f90c41)))))) (q (q (q (q (q (w 0x16a41db85e30a72 0x4ec316406586e2 0xedc032812486e3 0xfcc2d440658b52) (w 0xbf617e853887e7 0xdc43038645029d 0x52c1cd852507a6 0x52c1c983730662)) (q (w 0x14e41f982fd03e2 0x5422a8c0650bc6 0x188629f85a98c8e 0x10ac09d8607017e) (w 0x1d04065815d02d2 0xe4c1cf852503b6 0x3a41e0839b0296 0x7c40ed818f0aa2))) (q (q (w 0xfcc0a5839305fa 0x1962f1853900ca 0xfca17ec3d50cbd 0x10ac2d2439b86be) (w 0x14e4032812f0736 0x1a6c20740658bc6 0x52c330439b83f2 0x1942d385e30e42)) (q (w 0xdec1cd43c1824a 0xccc0a5812507e7 0x1942d385e30782 0x1f435641258a72) (w 0xcce388866d077e 0x5fc3b586ad077d 0xf441e0c41100fa 0x178c0fc85e3024a)))) (q (q (q (w 0xba4026828c8aa3 0x52c19a429d853a 0x4442d2460783b6 0xe342a88125073a) (w 0x19629c80650b4e 0x4462c283f50b01 0x496134826d0899 0x1a4a134c5d9040d)) (q (w 0x115409c8287066a 0x1602136c1490296 0x6c42b140f181e2 0xc3c09142878aee) (w 0xc560dd8314871b 0x11442e0869f0265 0x110421f82bd0256 0x16fc2cd82c5089a))) (q (q (w 0x9942e782670486 0x4ce31785448257 0x198a121c6270559 0xf4c202426782c6) (w 0x7e434d8410858b 0x10141c787730296 0x2ae0fd80aa873b 0xdd41bd83a30b95)) (q (w 0x18a1d1c405071e 0x198c031439d873a 0x10fe20283910ee6 0x1dcc0b1845b00c5) (w 0x109c1d14441880a 0xe7417b8325091a 0x4ac19143a38882 0x117c23185d70c12))))) (q (q (q (q (w 0x172c13780548257 0x10141cd837b0746 0x1563b9838f087e 0x1dcc02a814b00c5) (w 0x18241924055880a 0xb12095c4630256 0x82c0d8855d054a 0xe7417b835f0256)) (q (w 0x18c2e780550882 0xfcc2e54055880a 0x18c0a5838f00aa 0xe3a02ac773080a) (w 0x1dcc202814b07e6 0xa9c10185308257 0x4ac05c84090bfa 0x1dcc031814b00aa))) (q (q (w 0x1561ce8405071e 0x2e6087810d099d 0x42c28f80ab0a09 0x13b4230811101fe) (w 0x18c0a5845b0172 0xe3c3b9805501d6 0x2ac2194055880a 0x8143b280ff0216)) (q (w 0x52c02a83f5071e 0x140205cc773080a 0x3ec08385190156 0x145405a80e481f7) (w 0x2e407d84cb0eca 0x1541fa838f040a 0x3ac3b984050296 0x7d42fe82148173)))) (q (q (q (w 0xe3c07580b90222 0x2e63b984050296 0xbdc1ba85f10a2d 0x5a426580e90736) (w 0x1e7c33185b502c6 0x3960a583930e3a 0x4ac1c780b902e6 0x1dcc20283930cc6)) (q (w 0xb6016805507ea 0x1b1a07dc14b0d35 0x474066808b006a 0xe3c382801d0156) (w 0x7617b80930ee6 0x10ec03f831d07a5 0x1494048808f022e 0x8d4151831102f2))) (q (q (w 0xe7c2fe818d003a 0x132c07482550172 0x1541fa8591005a 0x10140a581db071e) (w 0x1d7421440358ee6 0x4bc02986c7059a 0x10ac04680b500fe 0xa8c01a80310036)) (q (w 0x154c12a801d046a 0x3a42fe869b031a 0x24c01684cb02f2 0x198c1cf81db0a4a) (w 0x4440a583930b22 0x1541fa80b901ca 0x7e43b9838f080a 0x1dca00ec773071e))))))))) (q (q (q (q (q (q (q (q (w 0x99a016c38f03f2 0xc63b984050726 0x117c28081030415 0x67428c84530156) (w 0x5e42a981af00ae 0x76c0ba842b025e 0x1541fa838f005a 0x1e143b984050296)) (q (w 0x1962016c031003a 0xd6408982a307d2 0x2d409d853f0e0a 0x32c07585b503ea) (w 0x17f40b484cb0246 0x17b407480cb0d36 0xe6c1ba816b0cd2 0x52c1c986630e3a))) (q (q (w 0xc4016811102c2 0x1dcc1c9814b003a 0x1541fa8405071e 0xb60fd867c803b) (w 0x18a018c61d0db9 0xde4321401d803a 0x146c07c84e8806b 0x15e18c801c80ab)) (q (w 0x146c2d182df09d1 0x52c1b6408b8b62 0x18a4367863e811b 0x7c40bc86d3034e) (w 0x1712047c1bb062a 0x1c3c0ad833106d6 0x1d54077818f034a 0x2ae207841507a2)))) (q (q (q (w 0x2aa05ac41506c1 0xb9c34440ab811e 0x2aa05cc5970776 0xe3400e40ab83fe) (w 0x37c077816900d6 0x3a40be86510352 0x1c5426081bb034a 0x7fc318818f0eea)) (q (w 0x1672066c1bb034a 0x5f4066856707ee 0x33604781bb034a 0x1054112822d0e15) (w 0x65c204802481cb 0x69c09180450086 0x340bd842d0d2a 0x10e35580aa804b))) (q (q (w 0x11620883d10df5 0x65c06780870245 0x69c06f80450812 0x5f4198860e808b) (w 0x4e40218381008a 0x18c40ad80e5004a 0x3bc0b480cd026e 0x2ac0ff86510376)) (q (w 0x23c2bb85c9004b 0x11618f85208087 0x62c17780670a5d 0x70410a821902d2) (w 0x64408d406781d6 0x1c943c481690e52 0xbba033c0eb00ce 0xc7c291408782fa))))) (q (q (q (q (w 0x9416e860c8157 0x15aa066c08f00c6 0x37c13c40cf8632 0x15a40b583b30112) (w 0x39620a82a70386 0x1c3c239817d0695 0xfaa081c1bb0272 0x23c0d3817d004a)) (q (w 0xfc42e141078376 0xd3c130410d8ade 0x1a842e684d10223 0x131423a81108227) (w 0x43408983f10ae6 0x94021860d062e 0x5a40b58163011e 0xa0c044861e804b))) (q (q (w 0x1c43738119062e 0x41c04783eb0c1a 0x1d8a086c0eb004a 0x1a41ea82b30112) (w 0x6ec1088025021a 0x1e42034c0eb020e 0xc64280410d8632 0x43421a84890bee)) (q (w 0x1cd422782bd0ebe 0x1832067c0eb019e 0x334067410d8632 0x84c0fe808f0086) (w 0x41c029806901de 0xe9c01b40438376 0x8cc01382a701ca 0x93416a812300f2)))) (q (q (q (w 0xa9c0e183570112 0x41c06f804302e2 0x84c0ca81fd0d92 0x1832013c1bb00d2) (w 0x1a40778027062e 0x40c0064027811e 0x18f438a85f90087 0x6ec0138139082a)) (q (w 0x1e60eb815080d3 0x70c1aa85a905a9 0x63c0b5863900f2 0x1bbc0b480690e1e) (w 0x10a034c1bb004e 0x18f438a806900ee 0x105408380270272 0xa9c01240278376))) (q (q (w 0x8540338195041a 0x9c26185690432 0x13a012c0630376 0x124434987390326) (w 0x4e403140278306 0xafc02d82ae8087 0x96012810080cf 0x18a034c3c90cbd)) (q (w 0x18a03cc5b7026e 0xd9c05b40898732 0x197c0a9869a811f 0x1ac205bc1f502de) (w 0x3360d882bd0ce6 0xc8a02bc0570201 0x9cc0a840cf857a 0x4f41e0875881bf)))))) (q (q (q (q (q (w 0x105c19a845d05d6 0x23c248872b00fa 0x1bfc3d086f70326 0x9b40d3407d80ae) (w 0x15c37f849f00fa 0x1244021833480fb 0x15c03e819507b6 0x160407882688087)) (q (w 0xfec2c1407d8a32 0xaf42f1408f8ac6 0x14a42b2800281cb 0x74c010800f018e) (w 0x37401c80850106 0x119413b842f040e 0x3dc20f82ad0906 0xa0c1df400380b2))) (q (q (w 0x3fc047400f879e 0x13141fd84cc8073 0x3be17b8322818f 0x40402183190c01) (w 0x1d0c07282428087 0x3e007805681e3 0x2ee28a80bb0949 0x3de27c83fb0a05)) (q (w 0x1e4c300805f0175 0x1dc408480c7020a 0x1ca202fc0eb01e6 0x3dc06380630402) (w 0x1dc401c80f301fa 0x18042b880eb0636 0x15c10080a88177 0x3f63008571061e)))) (q (q (q (w 0x3f401c80ad0ee1 0x18042b8805f01ee 0x2cc2a040398176 0x7d432784f280bf) (w 0x1ca424f40ad81d6 0x2b4327852f09e6 0x1ada056c0eb00be 0x2dc10b40bb83f6)) (q (w 0x2f429784f30e52 0x2de07581dd017e 0x2da056c0ad0071 0xc6c05d84f303ea) (w 0x1a02056c039015a 0x147205bc79d07f2 0x2dc016876507f2 0x19a2016c0ad0072))) (q (q (w 0x774011815302d6 0xb40fa871d042e 0x3b2011c03901d6 0x2f40e3849f0e52) (w 0x3ac10a81dd0166 0xb40f88038805b 0xb601c80230eb2 0x142413880ff0ef5)) (q (w 0x1d6407585890216 0x1dea01cc02d0046 0x1d6407582710ea2 0xb401c83ed0046) (w 0x8c08585028047 0xb401c83ed0b06 0xb605a80b88047 0xb7a01cc319051d))))) (q (q (q (q (w 0x87c23440ad81f2 0x15602a808a8167 0x18a045c0ff0199 0x2de3ac80b5830e) (w 0x68c05cc33d0269 0x112423c82810082 0xc1414987670452 0xcd205dc23f0646)) (q (w 0xee41ee40bd8642 0x4401e40bf855a 0x4601087230d96 0xf1a066c7990b05) (w 0x20c0cf82990076 0xb0c02d81b50cb6 0x12bc2418459085e 0x1b5403140ed8c3a))) (q (q (w 0x3be077841081fb 0x914096856508d9 0x50c0e8824f052e 0xcdc1ee83df024e) (w 0x12bc0d0819f0646 0x120c30e84590912 0xaf415480f1055a 0xfec2b640f182ae)) (q (w 0x3c410541038b7a 0xab42418465040e 0x1592078c2bd0362 0xab2082c59507f6) (w 0x29c05b41078dc6 0x90401d8622814f 0x214041819f00ce 0x12bc21784590c3a)))) (q (q (q (w 0xf741278293096e 0x6d41e285e90962 0x15c1db876f077e 0x40c30082dd0046) (w 0x10c2ac805b020a 0x142a01dc27d057e 0x73405386a5061a 0x19e30080b700ae)) (q (w 0x3b40ea84590d95 0xec2f286d70906 0xffc0118057076e 0x1dc40218559016e) (w 0x1e4a01dc3d701fa 0x20e0d6803b038e 0x15c38c81ff00d1 0x1dbc15e808280d3))) (q (q (w 0xbc2034c0b700d2 0x15c1df841105d2 0x20e15e80b70046 0xf2405380670d1d) (w 0xea033c0b700ae 0x1a4379403b836a 0x5ac3ba4069816e 0x7d410b849f07a2)) (q (w 0x1a605b805700d2 0x12c2042c1f50665 0xf4404240ed857a 0x2dc02b82a9010b) (w 0xf143a280828213 0x8c02b876f01da 0x156407e877100ba 0x42430082f70086))))))) (q (q (q (q (q (q (w 0x20e034820f035a 0x1e4c17482e705fd 0x20c1e481cd077e 0x1dc402e802300ae) (w 0x1804021855901fa 0xf62041c109016e 0xf1422381a30172 0x6cc1df8421007a)) (q (w 0x44294827d0026 0x17941578097012a 0x178435887070d3a 0x122c13b84590c3a) (w 0xaf419184930912 0x3dc04180670ede 0x15c1db82f7061e 0x180415480b70046))) (q (q (w 0x3f43b8805d020a 0x19e02181090ab2 0x20e30082f30d61 0xf740a3878d0175) (w 0xc9c180812508ee 0xf642f282af0646 0x178421284390912 0x3dc0418437086a)) (q (w 0xedc090811f018e 0xb74082810300ae 0x20e15e805d0c02 0xaf4021803b0ab1) (w 0x42403380a70ede 0xc0420c81248077 0x1c1c19183270052 0x187429482770912)))) (q (q (q (w 0x26404b80950906 0xa602e841f055a 0x9f41df83c50105 0x47c06380f70052) (w 0xaf401d87930242 0x1564034802300ae 0x1dc408281030086 0x19c053876f01fa)) (q (w 0xb0c00140298212 0x8c13e80f08077 0x156407e877100ba 0x19e014808f0086) (w 0x194a034c2a901c9 0xfc0108013024e 0x179415781570286 0x82c35887070342))) (q (q (w 0x119413b84590c3a 0x18641ee84b7095e 0x19c1df83c500d2 0x40c01180570362) (w 0x174014808f020a 0x10c2ac80fd0ee2 0x1e4c309850a807f 0x78c1038727035a)) (q (w 0x1874232848901de 0x107c15680930906 0x15c1e4805d0c02 0xd540c8865480cf) (w 0x19c15d80e30c6a 0x1a941df833504fa 0xfc3b786330792 0x15643008771011e))))) (q (q (q (q (w 0x2dc011804300ae 0x171a01fc02901fa 0xa740ee4067816a 0xfc1e482a90822) (w 0x19c0fc8057016e 0xf0a033c03f016e 0x180c2e38069817a 0x19e02b80b700ce)) (q (w 0x8c1bb84ad083d 0xc64021854d00ba 0x20e0338029057a 0x18742f2827d00d1) (w 0x20c17b80cf0912 0x19c0118057057a 0x1a601480430a9a 0xac2041c33d0475))) (q (q (w 0x19a020c0830082 0x8401e4083857a 0x1c1c36580138026 0x1b8c3398453055e) (w 0x15c1db808b0cf2 0xfc0e780b70046 0x59a01ec05d00ce 0x12dc135876708ca)) (q (w 0x2561ee85e901da 0x82204bc5430779 0x59421184b703d6 0xc0413584710556) (w 0x2660678327049e 0x26424585e1012d 0xedc19a8557069e 0x6dc1ff802300ae)))) (q (q (q (w 0xfc18c805f0a0e 0x149c2a783d7016e 0x6c4021855b0aaa 0xc64041867500ce) (w 0x3c05b409980d2 0x97c1ca8548801f 0x2dc02b840d04a6 0x156c04c8094814f)) (q (w 0x149c2a780830046 0xf1402f84f70aaa 0x184c049808b014e 0xfc05b806700d2) (w 0x3c0cd83190086 0x512045c3190c2e 0xf1404a40a78632 0x29c2ad80990d06))) (q (q (w 0x153c293855509ee 0x1a403380230086 0x8d401f805f0106 0x185c05b800f0116) (w 0x87c01e400f8632 0x3c02e81b1020e 0x1a403380b70046 0x25c2ad400f8106)) (q (w 0xe541c583350aae 0x178412c804300ae 0x10c31280cf0916 0x19c1eb82a90046) (w 0xbc201ec00f05ee 0xf741e283bf053a 0x3c154802300ae 0x1a401e81b100ba)))))) (q (q (q (q (q (w 0x4c157400f80ce 0x1c1c35886cb01ea 0x12bc13b84590c3a 0x15c1db800f096e) (w 0xfc0e782a90046 0x1a401e81b100ba 0x44358400f80ce 0x4613b84590e0e)) (q (w 0xa540bb80010081 0x107423584ab0896 0x50c0f5812d0846 0x1c8c36582070416) (w 0x10dc21a842508be 0x3a000c1b100ba 0x3e0338319057a 0xb74007875f0201))) (q (q (w 0x4e0a180be801f 0x81c10582c103d6 0x120c25b845f0002 0x440948429086a) (w 0x1740d8809b0972 0x55c0a181ee807b 0x10d422f82070416 0x177c02e84290d62)) (q (w 0xf4281804183f6 0xffc0118057076e 0x6c401f81cf016e 0xa40668043056a) (w 0x3f4007841300ce 0xfe42ca85bd0a5a 0xfc38880b6807b 0x8c020850080bf)))) (q (q (q (w 0xfc0e780b707fe 0x19c01480cd0362 0x10c15a80fd0826 0x3c01e85af0a56) (w 0x17e049805e8083 0x117c16080130415 0x1ac40f584350002 0x17c03e81290852)) (q (w 0x3140088483096e 0x14ac2c785af0082 0x6c4209805d007a 0x19c00782b5019a) (w 0x3f4014803f039e 0x8c02b83b70086 0x18a000c0b707fe 0x4032800f86a6))) (q (q (w 0x60c30040018086 0x7fc05440118086 0x14641f785228027 0xa6143854a8047) (w 0x15e201ec1b10db1 0xfe31d84f903da 0xed2020c2490bf5 0x124c232820b02c6)) (q (w 0x1e4c3a1810f0d1a 0x8dc16882cb011e 0x1c6431a81ad06f2 0x8ac17b80570e36) (w 0xf82021c357045e 0x18342b883cd0dbe 0x10e02b83570086 0x180202fc6af0ae1))))) (q (q (q (q (w 0xf24111830b0d5e 0x10e02b804300be 0x17e1e482230615 0x15c02f86710c01) (w 0x5c43a6835880bf 0x1a60c4860280cf 0x10c27a83630879 0x15c300805f06aa)) (q (w 0x1c1402f407d8c6a 0x15c02086348107 0xbf4041805f0dbe 0xb4437e40418086) (w 0x104187807c8087 0x1a2203ec0570c36 0x1f412382cb0d52 0x186c020830f0c02))) (q (q (w 0x17c11880570792 0x10420587548083 0x1c6c12580e28083 0x10602b805f0082) (w 0x10602086710ae1 0x14c25d405f821a 0x115c23d853f0f0e 0x1bf40e582bb0546)) (q (w 0x1e0c021831109f2 0xc7c2b586db015a 0x159c18e85e30632 0x15c020805f0792) (w 0x14f423f86dc80bf 0x1e1c034811904fa 0x92c3c1868f037e 0x178c17b83110086)))) (q (q (q (w 0xaec02f83fd063a 0x15c1e482230082 0x1ccc0b181e480fb 0xbdc03381ff006a) (w 0x88c02f8041082a 0xaec30080570792 0x1f429f87050a02 0xff402b83c90546)) (q (w 0xf2434c403580be 0x20e02b803500fb 0x1ccc15f80030ebd 0x10c0e4827d0f06) (w 0x20c375867b00d2 0x178c01a80e3035a 0xcb402f83fd063a 0x1041e4802d0c02))) (q (q (w 0x434020831900ae 0xbb430640038082 0xdec03340358ae2 0x3a40b880010496) (w 0x1063a486c30abe 0xe02b80350006 0xc2bb83fd0b71 0x10e00c842a806b)) (q (w 0x5fc2e8838303b5 0x27427c405f83f2 0x19e38b856b0136 0x2034c1930dc9) (w 0x1d22041c05702fe 0xcb4025407d80fa 0x10540ae80628097 0x23e0f884b48117)))))))) (q (q (q (q (q (q (q (w 0xc4a04ac1c50e61 0x1a3c0744097872a 0x1cc3be4099834a 0x18a04dc02501d6) (w 0x15f401286150a76 0xbb4399409d804a 0x15f204ec09d004a 0x276012809d00f2)) (q (w 0x18c0c380250199 0x1cc263409d813a 0x72053c02501d6 0x1e405a80118022) (w 0xc1c01f862a80f3 0xcc01780d08153 0x57c012817302a2 0x6940c683db0732))) (q (q (w 0x35205bc137037e 0x9405b816d0d1e 0x6940c6818f07b6 0xe6425482ed0b66) (w 0x240df8547026e 0x2603c8005000e 0x2a43c783f10945 0x57c0b1809d0012)) (q (w 0x12a417680070136 0x1409b839900f2 0x6fc0d2818f0132 0xd8409b8095026e) (w 0x142003c0630732 0x6c03984f3037a 0x1ac01280eb014e 0x4418c84948013)))) (q (q (q (w 0x1e0c2fc80628037 0x14601a81ad0372 0xdec3aa817d0da5 0xbb400e80790c1a) (w 0x195c031401b8036 0x18c00286b880d7 0x1ce02b80010306 0xe44073836105a5)) (q (w 0xe940b1806a812b 0x1ae193848d084e 0xb5c14d80770571 0x1e5203bc00705b6) (w 0x25e1a6834f012e 0x2543b6803500d6 0xaec12380770012 0x994039801b000e))) (q (q (w 0x6c04b876c80ef 0x2404d4095806a 0x25415e806a8013 0x178c00d876d006a) (w 0x1dc15b82ed0012 0x1a2c00dc07304ca 0x58c384406b80e6 0x12dc232820b00c6)) (q (w 0x242f182bd07be 0x254035831d00a2 0x6c2fd80350e66 0x1e40398391004a) (w 0x13402484a68013 0xc740c984008037 0xfbc278400b8016 0xb1c368405189ca))))) (q (q (q (q (w 0x2c0f0806280d7 0xc640c180010e56 0xe12005c01b0202 0xa34119825d0756) (w 0x53c031879708ce 0x9c005845d0c52 0x60c18e83190002 0x2e02b80090202)) (q (w 0x15c0c282ed0001 0x6441b2840e8037 0x40d386f107a2 0x6c005860d030a) (w 0x1a94006401b80ae 0x6e00480570036 0x18441fd85eb090d 0x64c0d3402788ba))) (q (q (w 0x9c0c2828b077e 0x1ce004800b0036 0x1de00583d10c19 0x1cc3068069034d) (w 0x2c00d8027030a 0x182406740958012 0x1bc1a085f50936 0xd401281ab025e)) (q (w 0x25417b800b0f2a 0xefc02682890bc6 0xdec3b6834f00ee 0x183401a839106de) (w 0x419687950652 0x2400d8027030a 0x1834378800b00e6 0x6e02b800b00e6)))) (q (q (q (w 0x2d4008860f00c5 0x6b425040278036 0x1db40be834f034e 0xdbc0b1837506f6) (w 0xaf4031814d02ba 0x1e54080831d0bc6 0x18341c88027065a 0x2d400e8011006a)) (q (w 0xe8200dc00b0036 0xca40b1812f092e 0x534307815d02c2 0x1a42013c34f0722) (w 0x1274037c56b03a6 0xf1420480ad00d6 0x12403083bf0f06 0xdd401382f5008e))) (q (q (w 0x183401a801b0012 0x7418e85e30db6 0x1ccc18f85f500c6 0x9e012800b0022) (w 0x2b4035822700dd 0xefc3c183c50372 0xbd4299804900c2 0xaf400e80250e66)) (q (w 0x17cc17280350bc6 0xe4400d8009004e 0x17d403186db063a 0x940058011063e) (w 0x11e1c882e4804f 0x14cc02483d1077d 0xdec2f9804705ea 0x1e5403180270eda)))))) (q (q (q (q (q (w 0x74306801b0012 0x1d5c00580110722 0x4400e800b0c1a 0x2e05a81010013) (w 0x101a008c005091d 0x6e241861d08ca 0xe4c1b9808f0661 0xec412840278296)) (q (w 0x7418c8132808f 0x8601080a480c3 0x192a037c1f7073d 0x11c3a7407386a2) (w 0x1de1d48536808f 0x98a04ac31f0efd 0x135a04ac0950e26 0x7c01b40978e52))) (q (q (w 0x19340ec8084803f 0x7d4109815d06c2 0xf4433240378732 0x7d401b816b011e) (w 0x21611284be806f 0xe40a8870504f5 0x2140a58371001a 0x32c29284bf0662)) (q (w 0x197c1bf839f0296 0xdc0fa871f0cda 0xde0b5866902d2 0xdc0c780fb0001) (w 0x10ec13c801e806f 0x32c38282570246 0xc7c18c864d00d2 0x7d410981c7042e)))) (q (q (q (w 0x1a8c0a48755092a 0xdc10985fd0296 0x1dd200fc06303ea 0xfe419c403787a2) (w 0x115c19c40398b06 0xaec221406989f6 0xaf415f858709ba 0xc742bf854d00d2)) (q (w 0xaf4373858680d3 0x21618e857f0576 0x14c02c808709b9 0xbb42c0808508f6) (w 0xc742bf84fb00d2 0xa01cc0390a22 0xc7c3be40698106 0x21e3a58788810b))) (q (q (w 0x182047c17f00c1 0xf440304099879a 0x2761df80608137 0x182052c32d00c1) (w 0xedc14840a7850a 0x2de14580608153 0x18205cc18300c1 0xedc19840bb8796)) (q (w 0x1c60388060817b 0x18205fc63700c1 0x1b9c03040c78d12 0x34619f80608197) (w 0x18206ac6a500c1 0x38c03040e58df2 0x39e1db870281c7 0x182077c6bd00c1))))) (q (q (q (q (w 0xe0c03040f18eee 0x40634b806081ef 0x182057c0af00c1 0xb403041038992) (w 0x761db801c805b 0x18202bc3b700ad 0x4c030405f80be 0x10602080608027)) (q (w 0x182025c04b00c1 0xdc030407d80fa 0x4262218060806f 0x18201cc03900c1) (w 0x6c401a40618dda 0xe1c023410b8f0e 0x43615e85b8808f 0x19fa087c01f0ac1))) (q (q (w 0x294016411182d2 0x44e05284be805b 0x15ac19584570a1d 0x45e0cc806509f2) (w 0x18a08cc1ff0dd5 0x6c4103411b82da 0xfc0f48588823f 0x47c30580ce8247)) (q (w 0x48c01f8562824b 0x48e15e8242807f 0x12405a85a90519 0xc9415e8760824f) (w 0x10d421c8489055a 0x17742c3412b886e 0xf84091c12b0246 0x131c0a88265075a)))) (q (q (q (w 0xe2c02986c102d6 0x19413e80630086 0xa7c0938667090a 0x1fc05a85ff051a) (w 0x40a095c00b0092 0xeb41a4812d866a 0x54403186c50952 0xe2c00c8005092a)) (q (w 0x2c03f81270256 0x49e02480b50152 0x46e00c838b0235 0x4ae002812d0951) (w 0xfc3bc82bd0c55 0x3ac08e83070072 0x2fc07780e90122 0x34c279403f8212))) (q (q (w 0x99401780330246 0xfc1b28151081a 0x18c084816902c6 0xd2409580430186) (w 0x1b14316810906ba 0x46c044826300c6 0x8c4150829f024e 0x12142ff828d0152)) (q (w 0x1400c8017016a 0x14c03f806500f6 0x3c005804904fa 0x502002c0630daa) (w 0x5e012871900e6 0x66011801f0db5 0xbe2c5805d01e9 0xce1fc83210b1d))))))) (q (q (q (q (q (q (w 0x18a01fc0fd0a25 0x159427e809300de 0x165411c84b90d62 0x9dc18c858f0066) (w 0x162c02e80d70906 0xb6426f4043863a 0x3cc07c857b09fa 0x11a021c04301fe)) (q (w 0x82c08f816303c6 0x10c1c440478362 0x12636a85348087 0x163a01fc043007d) (w 0x10ac2b283fd04b2 0x1164391812f070e 0x144c02e80f50906 0xe1c1b0858b0ea6))) (q (q (w 0x86c1f340438a6a 0xf92037c14b06fa 0x23411a80bd0176 0x1bc0a5807706ae) (w 0x6bc2cf84df0d4e 0x116c0b5857b0362 0x86c29a814b06fa 0xfe02181ad007e)) (q (w 0x15941fe82ed0b1d 0x414041803f807e 0xd4c29a403f807e 0xc21580688087) (w 0x1ad41a1859f025e 0x144c01784810932 0x88410e80430092 0xfc2cc85930a6a)))) (q (q (q (w 0x12c05b86f4805f 0x163c307839708de 0x294089856507fa 0xcc2ca403f8a6a) (w 0xbe0178057007e 0x602019c0d1018d 0x19ac105403f8162 0x2c2a7404388ca)) (q (w 0x52c222402f805e 0x12e05382348093 0x2aa019c31d0065 0xbe43594057815a) (w 0x16b2034c02f05f6 0x15e18e85bb00ae 0x2ba037c24500d1 0xafc193407383ee))) (q (q (w 0x1ee2f783dc80ef 0xf7419180e100d1 0x10d411e85e10912 0x1ac4259847d086e) (w 0x384037406980ba 0x12241ee83df0646 0x11f421b84350bc2 0xbc184406f81b6)) (q (w 0xae017802a80ff 0x40a017c175033d 0x3640334089863a 0x2361c3825080cf) (w 0x3da02fc09b00bd 0x7cc3a04091863a 0x44425e40a78d9a 0x20407586d50efa))))) (q (q (q (q (w 0xc6400e408180c6 0x64c0c4809c803b 0xae098802a8153 0x2ae300801f0eb1) (w 0x2c6132860900ed 0xf1422c802f0139 0xbe19180ed0926 0xf92007c00f0155)) (q (w 0x178c2c681bf0baa 0x96a055c31d00ca 0x2d618e878f07aa 0xc74326829d01c9) (w 0xf942af8781016f 0x96c3c780b5003a 0x2ee27282bb063a 0x7405d82e70151))) (q (q (w 0x1e3c05a83e50abe 0x2a618e825b0576 0xc6405483ff00a1 0xaec055825a8153) (w 0x2a605482bf063a 0x1f603e80b701c5 0x2ae326870107c9 0x41a03fc24f00fd)) (q (w 0x2d613f865d05ee 0x11c1d780b108c5 0x2ba023c41506f6 0x119434240af83f6) (w 0x23403b81e30926 0xdec1d7826504ea 0x8203bc1b9082a 0x1a4406e81d30192)))) (q (q (q (w 0x12c425b829304ee 0x4041e283dd00d6 0x1640dc803b04fa 0x1d420180ec8043) (w 0x8201dc1b905c6 0x2a418e813f015a 0x28404f802a8043 0x179c35887070836)) (q (w 0x14ac2b58227069e 0x1b6c02380ad0b6a 0x8402a860d0f0e 0x1941978035003a) (w 0xc7c054800b063a 0x16e405680448043 0xae18e800b00ca 0x16c20a80a50f35))) (q (q (w 0x11643a3819e808b 0x1db2023c4b7095e 0xf7c1e28119069e 0x11402a80470cb6) (w 0xc7400c80ad0ad6 0x6d402d860d0152 0x11605283468033 0x1ccc3c3831f0031)) (q (w 0x19400e80210056 0x66300831d0016 0xbc244827d0061 0x105402240218646) (w 0x16e405685208057 0x154c056850c805f 0x15c03b805e8063 0x74054802f0076)))))) (q (q (q (q (w 0x2c00c831d00ca 0x114c0cf4045863e 0x417b81750cf2 0xc401d802100ae) (w 0x7405480a3005e 0x2c197831d00ca 0x8a000c31f008a 0x18a011c511003e)) (q (w 0x2b42c0802b004e 0xbc01881b50046 0x19400e80a90146 0x400c831d0016) (w 0xfbc00f85d2804f 0x1532015c5b90b0e 0xc7c013402f821e 0xc600f80cc804f))) (q (q (w 0x1d6c1838115014d 0x16c0da80210062 0x2b41f78023005e 0x64000802b003a) (w 0xc74054800b00ca 0x3c2c04019804e 0xc6400080270032 0x1e401f40018102)) (q (w 0x176c04984db03f6 0xcbc241827701b6 0x13bc27080b500da 0x11ec269831d09c6) (w 0x2ba007c0010152 0xf1403d401980f2 0x77c0ba8091033e 0x15d403780930c0a)))) (q (q (q (w 0x136c0fd801909b2 0x1384273800f07fa 0x11ec26984dd09de 0x14400080a909ca) (w 0x2c051400f8002 0x137418e8095001e 0xc7c18c800109aa 0xc641fe84e4801f)) (q (w 0xc74007801f09b6 0x12403140198002 0x36c2ed809309b6 0x7e070849304ee) (w 0x3ac25e81fd012d 0x28c22b84d3003e 0xc6418f84e509aa 0x9426c801909e2))) (q (q (w 0x427180a9001e 0xc64275400f863a 0x13fa000c001001e 0x168423d800700e6) (w 0x178c03280010152 0x1e18c831d0b1a 0x1c02981bf034d 0x19400085e30172)) (q (w 0xb22003c01d063a 0x1c40df85ab009e 0x3e000831d0196 0x193414d861f07c5) (w 0x9f436b80930156 0x2a418e800301ca 0x1c00e80010132 0xf)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,16644825240),(1,2039994),(2,1728663),(3,1004386281935069209),(4,14967062711),(5,183),(7,1004422575953215602),(8,1035930730847658123),(9,139102986444914),(11,616566986126455285820775784582),(13,849264650346164774728439889952),(14,1826931),(20,9150449853955188408377),(22,9003069580891253350514),(25,9003029044096224927858),(26,14631256184),(27,1139542662825123954),(28,8228112634874803667008),(30,96718677800160054364004384),(32,139104932823154),(33,130875001411683892525989920),(37,7785444843393597464690),(48,129208120131698),(49,174),(51,981886983817388059),(52,164715609117140443419357188074826734231578),(62,9335174020214291914866),(63,307039356319764441765715181596),(65,1917115),(66,122608432644129),(67,9187347831406973878305),(68,124259780747378),(69,14966718634),(71,12550824050),(76,16712114290),(77,16980549746),(78,134154512908402),(82,129208120270962),(84,14966521945),(89,2028471242300489109506482273075206),(91,9187482972932846067826),(103,1585333595462623264),(106,1597554),(111,14228668561),(114,136903292051570),(115,14966218782),(120,15168151666),(125,134705946517679),(132,136903694426226),(133,981886985562497081),(134,1117012560395837527),(137,1058472918575865970),(139,539806541522675632447970295863),(146,36573400636101000828477472),(148,26296202859679909463449626),(168,208),(170,8781704123664945242247),(172,132505379938498),(240,1058448728716075162),(308,19647258430245742634549270),(364,12953297049),(410,15705358563),(413,8043744286519219970071),(429,76171477306280565729444016),(436,132506923581645),(459,127008761045127),(536,981904030141407387),(553,3383607),(555,3357703786014794047517),(556,3547447),(560,139101174235289),(570,1117010367815032890),(753,14362820694),(754,12617969311018801094687),(762,981890284366577697),(770,1139513522008596634),(771,8486524694388450672815),(772,3514721),(774,16913219770),(775,129207784300683),(784,76473561182717035515445392),(791,1818799),(800,9150670558927857172656),(823,1396207697464320022),(839,9187577548526832779416),(877,119859250970654),(884,1085498367583994057),(923,1121530463808970936),(925,1085473625686270105),(926,623994626362167588364314083495),(943,14966013982),(948,102816619372694),(963,119859251167286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2241822,get4 s2241822 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2241822 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (w 0x39a00cc66f0085 0x2dc347401f800e 0x26418e80030082 0x1d7c1f785230002) (w 0x1e003831f003e 0x21c000401f810a 0xc7c00380eb003e 0x7e0ac8150800f)) (q (w 0x39404784310c09 0xfbc00184f100fa 0x136422b84d30002 0x1394054801d001e) (w 0x1354003831d09c6 0x618c831f000e 0xd6a003c4150dd1 0x7fc0aa815f002e))) (q (q (w 0x18c0b584150e76 0x26439b400f8002 0x5e00e80010396 0xb3c1f1801f06b1) (w 0x72c084809905a2 0x45c0e88268803f 0x42c3c3812900ba 0xe403380350016)) (q (w 0x2e00e831d0bc6 0xe5c003804b0019 0x294030860f06d2 0x116400c4007803a) (w 0x8f400a80b2801b 0xabc2f281a1064e 0xc0c05084530c12 0x9a422f84630036)))) (q (q (q (w 0x6c40f3803d024a 0x3620a800c802b 0x124c2f282e1019d 0x174034800d0906) (w 0x15b42bb802908ea 0x18c00e854b0ac6 0x241fe831d0bc6 0x8f4149807e8033)) (q (w 0xabc2f28327019e 0x5400684830926 0x15ac2dc810d0362 0x14ac2d785530676) (w 0x178c03180190b02 0x2400580c5063a 0x57c06f81728013 0xb3c01983e3068a))) (q (q (w 0x105408480990396 0x4031801d002e 0x2e00e800901aa 0x7406a801f0001) (w 0x1b6c2fa80090016 0x3c40ff873c8013 0x5ac39d800702be 0x7406a8001082a)) (q (w 0x4c04d802c800f 0x1c306801d006e 0x3c2003c00900c6 0x3c045864106ca) (w 0x7420a816b0e76 0x1882005c00100c6 0x11840ff809b0242 0x183400082d9003a))))) (q (q (w 0xc00480070016 0x44c0414003863e 0x1e031801d0006 0x1406087690021) (w 0x3ec0f0809d009a 0x4044808f066a 0x1c0018063003a 0x7dc3034001863e)) (q (w 0x400e8089011e 0xc640018063000e 0x630c5e 0x0) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h31 h48 h59 h61 h71 h90 h95 h99 h101 h103 h123 h125 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u112 := (R u48 Z2435 48)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2241822 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1542,(R u61 Z3183 61),(R u1 Z9 1)⟩,⟨Z565,Z2089,Z3721,Z565⟩,⟨Z788,(R u48 Z2342 48),Z3951,Z788⟩,⟨Z1273,(R (R Z2802 u86 86) u114 114),Z4069,Z1273⟩⟩,⟨⟨(R u1 Z205 1),(R u34 (R u1 Z1669 1) 34),Z3325,(R u1 Z205 1)⟩,⟨Z632,(R u98 Z2152 98),Z3826,Z632⟩,⟨Z820,(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3979,Z820⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z2881 u55 55) u64 64),Z4114,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z426 1),(R u34 Z1803 34),Z3495,(R u1 Z426 1)⟩,⟨Z666,Z2231,Z3897,Z666⟩,⟨(R (R Z967 u81 81) u84 84),(R (R Z2616 u55 55) u59 59),(R Z4029 u23 23),(R (R Z967 u81 81) u84 84)⟩,⟨Z1426,(R Z2963 u125 125),Z4155,Z1426⟩⟩,⟨⟨Z541,(R u103 (R (R Z2009 u71 71) u99 99) 103),Z3616,Z541⟩,⟨(R (R Z771 u71 71) u95 95),Z2283,Z3927,(R (R Z771 u71 71) u95 95)⟩,⟨(R (R Z1181 u71 71) u95 95),(R u61 Z2705 61),Z4049,(R (R Z1181 u71 71) u95 95)⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z3118 u123 123) u128 128),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z1630 u31 31) u64 64),Z3220,(R u65 Z27 65)⟩,⟨Z598,Z2106,Z3758,Z598⟩,⟨(R u48 Z792 48),Z2354,Z3960,(R u48 Z792 48)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R u127 Z2837 127),Z4078,(R u90 (R u82 Z1316 82) 90)⟩⟩,⟨⟨Z305,(R u34 (R Z1729 u2 2) 34),Z3337,Z305⟩,⟨Z646,Z2170,Z3848,Z646⟩,⟨(R u18 (R u1 Z838 1) 18),Z2488,Z3985,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2898,Z4121,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1837 98),Z3506,(R u65 Z447 65)⟩,⟨Z681,Z2252,Z3907,Z681⟩,⟨Z1063,(R (R Z2645 u99 99) u123 123),(R Z4033 u23 23),Z1063⟩,⟨(R u90 Z1433 90),Z2992,Z4161,(R u90 Z1433 90)⟩⟩,⟨⟨Z545,(R u48 Z2026 48),Z3632,Z545⟩,⟨(R (R Z776 u71 71) u95 95),Z2309,Z3934,(R (R Z776 u71 71) u95 95)⟩,⟨Z1216,(R (R Z2747 u101 101) u125 125),Z4054,Z1216⟩,⟨Z1510,(R Z3123 u128 128),Z1510,Z1510⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1646,(R (R Z3226 u125 125) u128 128),(R u1 Z100 1)⟩,⟨Z617,Z2116,Z3763,Z617⟩,⟨(R u48 Z797 48),Z2374,Z3966,(R u48 Z797 48)⟩,⟨(R u90 (R u82 Z1325 82) 90),(R u127 (R u103 Z2846 103) 127),Z4084,(R u90 (R u82 Z1325 82) 90)⟩⟩,⟨⟨Z396,(R u98 Z1736 98),Z3445,Z396⟩,⟨Z652,(R (R Z2196 u47 47) u59 59),Z3860,Z652⟩,⟨Z937,(R (R Z2538 u81 81) u114 114),(R Z4018 u23 23),Z937⟩,⟨Z1401,(R Z2907 u128 128),Z4127,Z1401⟩⟩,⟨⟨(R u90 Z497 90),(R u98 Z1942 98),Z3561,(R u90 Z497 90)⟩,⟨Z718,Z2269,Z3917,Z718⟩,⟨(R (R Z1070 u81 81) u86 86),Z2678,Z4039,(R (R Z1070 u81 81) u86 86)⟩,⟨(R u61 Z1454 61),(R u90 Z2998 90),Z4166,(R u61 Z1454 61)⟩⟩,⟨⟨Z551,(R u103 Z2040 103),Z3641,Z551⟩,⟨Z780,(R (R Z2326 u101 101) u125 125),Z3939,Z780⟩,⟨(R (R Z1231 u84 84) u86 86),(R (R Z2751 u101 101) u125 125),Z4060,(R (R Z1231 u84 84) u86 86)⟩,⟨(R u90 Z1527 90),(R u63 (R u61 Z3128 61) 63),(R u90 Z1527 90),(R u90 Z1527 90)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1657 u95 95) u128 128),Z3317,(R u65 Z128 65)⟩,⟨Z621,(R u34 Z2137 34),Z3789,Z621⟩,⟨Z809,(R u127 (R u103 Z2422 103) 127),Z3971,Z809⟩,⟨Z1341,(R u127 (R u103 Z2852 103) 127),Z4095,Z1341⟩⟩,⟨⟨(R u1 Z411 1),(R Z1768 u39 39),Z3465,(R u1 Z411 1)⟩,⟨Z658,(R (R Z2222 u99 99) u123 123),Z3866,Z658⟩,⟨Z961,(R u34 (R u18 Z2560 18) 34),(R Z4023 u23 23),Z961⟩,⟨Z1413,(R u61 Z2919 61),Z4131,Z1413⟩⟩,⟨⟨Z519,(R u103 (R (R Z2005 u99 99) u101 101) 103),Z3579,Z519⟩,⟨Z724,(R Z2274 u112 112),Z3923,Z724⟩,⟨(R u18 Z1089 18),(R (R Z2696 u84 84) u114 114),Z4045,(R u18 Z1089 18)⟩,⟨Z1490,(R (R Z3092 u59 59) u64 64),Z1490,Z1490⟩⟩,⟨⟨Z560,(R u103 Z2047 103),Z3703,Z560⟩,⟨(R u48 Z784 48),(R u48 Z2330 48),Z3945,(R u48 Z784 48)⟩,⟨(R u90 Z1262 90),Z2778,Z4064,(R u90 Z1262 90)⟩,⟨(R u90 Z1533 90),(R u63 (R u61 Z3138 61) 63),(R u90 Z1533 90),(R u90 Z1533 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u90 Z1545 90),(R u61 Z3184 61),(R (R u1 Z18 1) u2 2)⟩,⟨Z588,Z2096,Z3724,Z588⟩,⟨Z789,(R u48 Z2343 48),Z3956,Z789⟩,⟨Z1274,(R (R Z2804 u86 86) u114 114),Z4074,Z1274⟩⟩,⟨⟨(R u65 Z237 65),(R u98 (R u65 Z1694 65) 98),Z3328,(R u65 Z237 65)⟩,⟨Z634,(R u98 Z2154 98),Z3828,Z634⟩,⟨(R Z825 u112 112),(R (R u48 (R Z2458 u47 47) 48) u64 64),Z3980,(R Z825 u112 112)⟩,⟨(R (R Z1367 u31 31) u59 59),(R (R Z2883 u55 55) u64 64),Z4118,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z434 65),(R u34 Z1810 34),Z3496,(R u65 Z434 65)⟩,⟨Z670,Z2233,(R Z3900 u23 23),Z670⟩,⟨(R u18 Z971 18),(R (R Z2620 u55 55) u59 59),(R Z4030 u23 23),(R u18 Z971 18)⟩,⟨Z1427,(R (R Z2964 u123 123) u125 125),Z4157,Z1427⟩⟩,⟨⟨Z542,(R u103 (R (R (R Z2010 u71 71) u99 99) u101 101) 103),Z3618,Z542⟩,⟨(R Z773 u95 95),(R u61 Z2286 61),Z3929,(R Z773 u95 95)⟩,⟨Z1182,Z2727,Z4050,Z1182⟩,⟨Z1500,(R (R Z3119 u123 123) u128 128),Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1631 u31 31) u64 64),Z3223,(R u65 Z28 65)⟩,⟨Z612,Z2109,Z3760,Z612⟩,⟨(R u48 Z793 48),Z2361,(R Z3963 u23 23),(R u48 Z793 48)⟩,⟨(R u90 (R u82 Z1319 82) 90),(R u127 (R u103 Z2840 103) 127),Z4081,(R u90 (R u82 Z1319 82) 90)⟩⟩,⟨⟨(R (R Z323 u23 23) u39 39),(R u98 Z1730 98),Z3339,(R (R Z323 u23 23) u39 39)⟩,⟨Z647,(R (R Z2191 u47 47) u59 59),Z3849,Z647⟩,⟨(R u18 (R u1 Z840 1) 18),Z2513,Z3997,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2901,Z4122,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1839 98),Z3553,(R u65 Z449 65)⟩,⟨Z701,Z2257,Z3908,Z701⟩,⟨Z1064,(R (R Z2646 u99 99) u123 123),Z4034,Z1064⟩,⟨(R u90 Z1436 90),Z2994,Z4162,(R u90 Z1436 90)⟩⟩,⟨⟨Z546,(R u48 Z2028 48),Z3635,Z546⟩,⟨Z777,Z2315,Z3935,Z777⟩,⟨Z1217,(R Z2748 u125 125),Z4055,Z1217⟩,⟨Z1514,(R u63 (R u61 Z3125 61) 63),Z1514,Z1514⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1654 u95 95) u128 128),(R (R Z3227 u125 125) u128 128),(R u1 Z101 1)⟩,⟨Z618,(R u34 Z2122 34),Z3764,Z618⟩,⟨Z805,Z2375,Z3967,Z805⟩,⟨(R u90 (R u82 Z1329 82) 90),(R u127 Z2847 127),Z4091,(R u90 (R u82 Z1329 82) 90)⟩⟩,⟨⟨Z399,(R u98 Z1739 98),Z3449,Z399⟩,⟨Z654,Z2203,Z3861,Z654⟩,⟨(R Z938 u23 23),(R (R Z2539 u81 81) u114 114),(R Z4019 u23 23),(R Z938 u23 23)⟩,⟨Z1403,(R Z2909 u128 128),Z4128,Z1403⟩⟩,⟨⟨Z512,(R u98 Z1943 98),Z3572,Z512⟩,⟨Z719,(R Z2270 u112 112),Z3918,Z719⟩,⟨(R (R Z1072 u81 81) u86 86),Z2679,Z4040,(R (R Z1072 u81 81) u86 86)⟩,⟨(R u61 Z1457 61),(R u90 Z3001 90),Z4167,(R u61 Z1457 61)⟩⟩,⟨⟨Z555,(R u103 Z2041 103),Z3642,Z555⟩,⟨(R u48 Z781 48),(R (R Z2327 u101 101) u125 125),Z3940,(R u48 Z781 48)⟩,⟨(R (R Z1234 u84 84) u86 86),(R (R Z2752 u101 101) u125 125),Z4061,(R (R Z1234 u84 84) u86 86)⟩,⟨Z1529,(R u63 (R u61 Z3135 61) 63),Z1529,Z1529⟩⟩⟩,⟨⟨⟨Z172,Z1659,Z3318,Z172⟩,⟨Z622,(R u98 Z2145 98),Z3791,Z622⟩,⟨Z811,(R u127 Z2424 127),Z3975,Z811⟩,⟨Z1349,Z2859,Z4097,Z1349⟩⟩,⟨⟨(R u1 Z414 1),(R Z1769 u39 39),Z3467,(R u1 Z414 1)⟩,⟨Z659,Z2223,Z3881,Z659⟩,⟨Z962,(R u34 (R u18 Z2561 18) 34),(R Z4024 u23 23),Z962⟩,⟨(R u90 Z1421 90),(R (R Z2959 u123 123) u125 125),Z4132,(R u90 Z1421 90)⟩⟩,⟨⟨Z522,(R u103 (R (R (R Z2006 u71 71) u99 99) u101 101) 103),Z3602,Z522⟩,⟨(R (R Z747 u31 31) u47 47),(R Z2275 u112 112),Z3924,(R (R Z747 u31 31) u47 47)⟩,⟨Z1156,(R (R Z2697 u84 84) u114 114),Z4046,Z1156⟩,⟨(R (R Z1495 u95 95) u125 125),(R (R Z3093 u59 59) u64 64),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z561,(R Z2063 u112 112),Z3706,Z561⟩,⟨Z785,(R u48 Z2331 48),Z3946,Z785⟩,⟨(R u90 Z1264 90),Z2781,Z4065,(R u90 Z1264 90)⟩,⟨Z1536,(R u63 (R u61 Z3139 61) 63),Z1536,Z1536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1606,(R u61 Z3187 61),(R u65 Z24 65)⟩,⟨Z590,Z2100,Z3745,Z590⟩,⟨(R u48 Z790 48),(R u48 Z2344 48),Z3958,(R u48 Z790 48)⟩,⟨Z1277,(R (R Z2805 u86 86) u114 114),Z4076,Z1277⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),(R u98 (R u65 Z1695 65) 98),Z3333,(R (R Z296 u66 66) u86 86)⟩,⟨Z643,(R u98 Z2157 98),Z3829,Z643⟩,⟨(R Z828 u112 112),(R (R u48 (R Z2459 u47 47) 48) u64 64),(R Z3981 u23 23),(R Z828 u112 112)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2884 u55 55) u64 64),Z4119,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z443 65),(R u34 Z1811 34),Z3498,(R u65 Z443 65)⟩,⟨Z671,(R u48 Z2235 48),Z3902,Z671⟩,⟨(R u18 Z981 18),Z2624,(R Z4031 u23 23),(R u18 Z981 18)⟩,⟨Z1430,Z2965,Z4159,Z1430⟩⟩,⟨⟨Z543,Z2011,Z3619,Z543⟩,⟨(R (R Z774 u71 71) u95 95),(R u61 Z2295 61),Z3930,(R (R Z774 u71 71) u95 95)⟩,⟨Z1197,Z2733,Z4051,Z1197⟩,⟨Z1503,(R (R Z3120 u123 123) u128 128),Z1503,Z1503⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1643,(R (R Z3224 u125 125) u128 128),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z614,Z2112,Z3761,Z614⟩,⟨(R u48 Z795 48),Z2363,Z3964,(R u48 Z795 48)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R u127 Z2841 127),Z4082,(R u90 (R u82 Z1322 82) 90)⟩⟩,⟨⟨Z353,(R u98 Z1731 98),Z3385,Z353⟩,⟨Z648,(R (R Z2193 u47 47) u59 59),Z3854,Z648⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),Z2525,Z4007,(R (R u18 (R Z900 u2 2) 18) u26 26)⟩,⟨Z1394,Z2904,Z4123,Z1394⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1840 98),Z3559,(R u65 Z450 65)⟩,⟨Z706,Z2259,Z3913,Z706⟩,⟨Z1065,Z2647,Z4035,Z1065⟩,⟨Z1439,(R u90 Z2995 90),Z4164,Z1439⟩⟩,⟨⟨Z547,(R u48 Z2029 48),Z3637,Z547⟩,⟨Z778,(R (R Z2323 u101 101) u125 125),Z3937,Z778⟩,⟨Z1218,(R Z2749 u101 101),Z4057,Z1218⟩,⟨Z1516,(R u63 (R u61 Z3126 61) 63),Z1516,Z1516⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1655 u95 95) u128 128),(R u127 Z3260 127),(R u1 Z104 1)⟩,⟨Z619,(R u34 Z2131 34),Z3765,Z619⟩,⟨Z806,(R Z2377 u112 112),Z3968,Z806⟩,⟨(R u90 (R u82 Z1332 82) 90),(R u127 (R u103 Z2849 103) 127),Z4093,(R u90 (R u82 Z1332 82) 90)⟩⟩,⟨⟨(R Z401 u71 71),(R (R u98 (R Z1745 u66 66) 98) u114 114),Z3460,(R Z401 u71 71)⟩,⟨Z656,(R (R Z2217 u99 99) u123 123),Z3863,Z656⟩,⟨(R Z940 u23 23),(R u34 (R u18 Z2551 18) 34),(R Z4020 u23 23),(R Z940 u23 23)⟩,⟨Z1404,(R Z2910 u128 128),Z4129,Z1404⟩⟩,⟨⟨Z513,(R u98 Z1948 98),Z3575,Z513⟩,⟨Z720,(R Z2271 u112 112),Z3919,Z720⟩,⟨(R (R Z1074 u81 81) u86 86),Z2681,Z4042,(R (R Z1074 u81 81) u86 86)⟩,⟨(R u61 Z1466 61),(R u90 Z3004 90),(R u61 Z1466 61),(R u61 Z1466 61)⟩⟩,⟨⟨Z556,(R u103 Z2043 103),Z3649,Z556⟩,⟨Z782,(R (R Z2328 u101 101) u125 125),(R Z3943 u23 23),Z782⟩,⟨Z1235,Z2753,Z4062,Z1235⟩,⟨Z1530,(R u63 (R u61 Z3136 61) 63),Z1530,Z1530⟩⟩⟩,⟨⟨⟨Z185,(R u34 (R u1 Z1663 1) 34),Z3321,Z185⟩,⟨Z628,(R u98 Z2148 98),Z3817,Z628⟩,⟨Z814,(R u127 (R u103 Z2425 103) 127),Z3976,Z814⟩,⟨(R (R Z1363 u31 31) u59 59),Z2878,Z4098,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z423 1),(R u34 Z1800 34),Z3488,(R u1 Z423 1)⟩,⟨Z660,(R u48 Z2229 48),Z3895,Z660⟩,⟨Z963,Z2604,(R Z4026 u23 23),Z963⟩,⟨(R u90 Z1423 90),(R (R Z2960 u123 123) u125 125),Z4143,(R u90 Z1423 90)⟩⟩,⟨⟨Z531,(R u103 (R (R (R Z2007 u71 71) u99 99) u101 101) 103),Z3613,Z531⟩,⟨(R (R Z749 u31 31) u47 47),Z2276,Z3925,(R (R Z749 u31 31) u47 47)⟩,⟨(R (R Z1179 u71 71) u95 95),(R (R Z2699 u84 84) u114 114),Z4047,(R (R Z1179 u71 71) u95 95)⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z3094 u59 59) u64 64),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z563,Z2064,Z3716,Z563⟩,⟨(R u48 Z786 48),(R u48 Z2332 48),Z3947,(R u48 Z786 48)⟩,⟨(R u90 Z1265 90),Z2782,Z4066,(R u90 Z1265 90)⟩,⟨(R u90 Z1538 90),(R u63 (R u61 Z3140 61) 63),(R u90 Z1538 90),(R u90 Z1538 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1629 u31 31) u64 64),Z3196,(R u65 Z25 65)⟩,⟨Z592,Z2102,Z3756,Z592⟩,⟨Z791,(R u48 Z2345 48),Z3959,Z791⟩,⟨Z1280,(R u127 Z2834 127),Z4077,Z1280⟩⟩,⟨⟨(R (R Z298 u66 66) u86 86),(R u34 Z1723 34),Z3335,(R (R Z298 u66 66) u86 86)⟩,⟨Z645,(R u98 Z2160 98),Z3831,Z645⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R u48 (R Z2460 u47 47) 48) u64 64),Z3983,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2897,Z4120,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1836 98),Z3505,(R u65 Z446 65)⟩,⟨Z677,(R u48 Z2242 48),Z3903,Z677⟩,⟨(R u18 Z985 18),(R (R Z2641 u99 99) u123 123),(R Z4032 u23 23),(R u18 Z985 18)⟩,⟨(R u90 Z1432 90),(R Z2990 u26 26),Z4160,(R u90 Z1432 90)⟩⟩,⟨⟨Z544,(R u48 Z2025 48),Z3620,Z544⟩,⟨(R (R Z775 u71 71) u95 95),Z2303,Z3932,(R (R Z775 u71 71) u95 95)⟩,⟨Z1200,Z2739,Z4052,Z1200⟩,⟨Z1504,(R (R Z3122 u123 123) u128 128),Z1504,Z1504⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1644,(R (R Z3225 u125 125) u128 128),(R u1 Z89 1)⟩,⟨Z615,Z2114,Z3762,Z615⟩,⟨(R u48 Z796 48),Z2365,Z3965,(R u48 Z796 48)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R u127 Z2843 127),Z4083,(R u90 (R u82 Z1323 82) 90)⟩⟩,⟨⟨Z395,(R u98 Z1735 98),Z3439,Z395⟩,⟨Z650,(R (R Z2195 u47 47) u59 59),Z3858,Z650⟩,⟨Z917,(R (R Z2537 u81 81) u114 114),(R Z4017 u23 23),Z917⟩,⟨Z1400,(R Z2906 u128 128),Z4125,Z1400⟩⟩,⟨⟨(R u65 Z452 65),(R u34 Z1916 34),Z3560,(R u65 Z452 65)⟩,⟨Z710,Z2265,Z3915,Z710⟩,⟨Z1069,Z2652,Z4036,Z1069⟩,⟨Z1447,Z2997,Z4165,Z1447⟩⟩,⟨⟨Z550,(R u48 Z2031 48),Z3639,Z550⟩,⟨Z779,(R Z2325 u125 125),Z3938,Z779⟩,⟨Z1228,(R (R Z2750 u101 101) u125 125),Z4059,Z1228⟩,⟨(R Z1525 u26 26),(R u63 (R u61 Z3127 61) 63),(R Z1525 u26 26),(R Z1525 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1656 u95 95) u128 128),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u65 Z116 65)⟩,⟨Z620,(R u34 Z2134 34),Z3784,Z620⟩,⟨Z808,(R u127 Z2420 127),Z3970,Z808⟩,⟨(R u90 Z1337 90),(R u127 Z2850 127),Z4094,(R u90 Z1337 90)⟩⟩,⟨⟨(R Z402 u71 71),Z1766,Z3463,(R Z402 u71 71)⟩,⟨Z657,(R (R Z2221 u99 99) u123 123),Z3864,Z657⟩,⟨Z960,(R u34 (R u18 Z2557 18) 34),(R Z4021 u23 23),Z960⟩,⟨Z1412,Z2912,Z4130,Z1412⟩⟩,⟨⟨Z518,(R u98 Z1950 98),Z3578,Z518⟩,⟨Z722,(R Z2272 u112 112),(R Z3922 u23 23),Z722⟩,⟨(R u18 Z1087 18),Z2690,Z4044,(R u18 Z1087 18)⟩,⟨Z1479,Z3071,Z1479,Z1479⟩⟩,⟨⟨Z558,(R u103 Z2044 103),Z3697,Z558⟩,⟨Z783,Z2329,Z3944,Z783⟩,⟨(R Z1260 u26 26),Z2757,Z4063,(R Z1260 u26 26)⟩,⟨(R u90 Z1532 90),(R u63 (R u61 Z3137 61) 63),(R u90 Z1532 90),(R u90 Z1532 90)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R u34 (R u1 Z1668 1) 34),Z3324,(R (R Z191 u66 66) u84 84)⟩,⟨Z630,(R u98 Z2151 98),Z3823,Z630⟩,⟨Z815,(R u127 (R u103 Z2428 103) 127),Z3978,Z815⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z2880 u55 55) u64 64),Z4099,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z424 1),(R u34 Z1802 34),Z3493,(R u1 Z424 1)⟩,⟨Z664,(R u48 Z2230 48),Z3896,Z664⟩,⟨(R (R Z964 u81 81) u84 84),(R (R Z2615 u55 55) u59 59),(R Z4028 u23 23),(R (R Z964 u81 81) u84 84)⟩,⟨(R u90 Z1424 90),(R (R Z2961 u123 123) u125 125),Z4147,(R u90 Z1424 90)⟩⟩,⟨⟨Z539,(R u103 (R (R Z2008 u71 71) u101 101) 103),Z3614,Z539⟩,⟨Z757,(R u61 Z2282 61),Z3926,Z757⟩,⟨(R (R Z1180 u71 71) u95 95),Z2700,Z4048,(R (R Z1180 u71 71) u95 95)⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z3096 u59 59) u64 64),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z564,Z2076,Z3719,Z564⟩,⟨(R u48 Z787 48),(R u48 Z2333 48),Z3950,(R u48 Z787 48)⟩,⟨(R u90 Z1268 90),Z2787,Z4068,(R u90 Z1268 90)⟩,⟨(R u90 Z1539 90),Z3177,(R u90 Z1539 90),(R u90 Z1539 90)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
