import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2577049 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1450033) (lf 16309313715) (lf 138553498501216)) (node (lf 1204243) (lf 103916399665309) (lf 3375425) (lf 1204243)) (node (lf 8043618171440365453450) (lf 1728595) (lf 100065759117336) (lf 8043618171440365453450)) (node (lf 123708011454609) (lf 139103322218709) (lf 105565330604086) (lf 123708011454609))) (node (node (lf 4764917767) (lf 102816619585683) (lf 66528305946681) (lf 16912449648)) (node (lf 17044108140563) (lf 106115490054304) (lf 3391835) (lf 17044108140563)) (node (lf 1288047087694594062) (lf 1761367) (lf 105563585773596) (lf 1288047087694594062)) (node (lf 1876141) (lf 8634112179769926238370) (lf 13087801408) (lf 1876141))) (node (node (lf 2885902347) (lf 1396146674501828630) (lf 3195139) (lf 2885902347)) (node (lf 84628054252200188107210772) (lf 1745101) (lf 3391859) (lf 84628054252200188107210772)) (node (lf 53328528793625) (lf 123709622493337) (lf 13087522846) (lf 53328528793625)) (node (lf 11879653513) (lf 7181459531) (lf 15436636262) (lf 11879653513))) (node (node (lf 43432789811215) (lf 1414162721943142426) (lf 3195173) (lf 43432789811215)) (node (lf 102815008792731) (lf 630797) (lf 85771570872336) (lf 102815008792731)) (node (lf 106113677910173) (lf 1810525) (lf 15033720928) (lf 106113677910173)) (node (lf 11879686315) (lf 925775) (lf 16912449614) (lf 11879686315)))) (node (node (node (lf 1597575) (lf 97318524526737) (lf 66528306159669) (lf 16242221170)) (node (lf 10134659219) (lf 139100906021021) (lf 3522881) (lf 10134659219)) (node (lf 85837127663781805736280076) (lf 120410819158163) (lf 10201186328) (lf 85837127663781805736280076)) (node (lf 811043) (lf 9298154428528259072156) (lf 12214730806) (lf 811043))) (node (node (lf 10134610055) (lf 4094107701) (lf 13872496542763149099064) (lf 10134610055)) (node (lf 47832446984211) (lf 614467) (lf 3318163) (lf 47832446984211)) (node (lf 720663361889681550) (lf 1540278906820018198) (lf 119857237147676) (lf 720663361889681550)) (node (lf 88859811084653856798556166) (lf 860261) (lf 123158187999296) (lf 88859811084653856798556166))) (node (node (lf 10403045515) (lf 35737953558553) (lf 3449251) (lf 10403045515)) (node (lf 7969822186296669536392) (lf 1646665) (lf 3252619) (lf 7969822186296669536392)) (node (lf 18143888220177) (lf 136903761928345) (lf 15369224222) (lf 18143888220177)) (node (lf 90068884478223274941366282) (lf 129758144512202) (lf 16241942642) (lf 90068884478223274941366282))) (node (node (lf 96216999387275) (lf 103366643826842) (lf 3244331) (lf 96216999387275)) (node (lf 102814874558603) (lf 647243) (lf 102264245534736) (lf 102814874558603)) (node (lf 123705863954585) (lf 68725987057749) (lf 16241680498) (lf 123705863954585)) (node (lf 12685025453) (lf 876591) (lf 136353804124246) (lf 12685025453)))) (node (node (node (lf 1335443) (lf 106114751766673) (lf 2040051) (lf 128658296356966)) (node (lf 14161207443) (lf 139101174472877) (lf 3342663) (lf 14161207443)) (node (lf 121508719730837) (lf 7852433429) (lf 15369175064) (lf 121508719730837)) (node (lf 1859747) (lf 15101296856) (lf 12482887738) (lf 1859747))) (node (node (lf 110511187435657) (lf 16443154611) (lf 1711436585662906428) (lf 110511187435657)) (node (lf 87421443301511) (lf 1859779) (lf 3514795) (lf 87421443301511)) (node (lf 87421510402190) (lf 66526426882073) (lf 10469900316) (lf 87421510402190)) (node (lf 3288670247) (lf 1941733) (lf 12885819456) (lf 3288670247))) (node (node (lf 13624369291) (lf 106115288703129) (lf 3522841) (lf 13624369291)) (node (lf 32437673631771) (lf 50033081278475) (lf 3187075) (lf 32437673631771)) (node (lf 53328528777233) (lf 1558296054712647706) (lf 11678277678) (lf 53328528777233)) (node (lf 102816082649227) (lf 110016382146554406048989228) (lf 14630469710) (lf 102816082649227))) (node (node (lf 96217938911371) (lf 35738222026781) (lf 3506487) (lf 96217938911371)) (node (lf 120407194820755) (lf 5302214671) (lf 119856431841296) (lf 120407194820755)) (node (lf 88521223381137) (lf 123709890977997) (lf 13087653934) (lf 88521223381137)) (node (lf 15906349229) (lf 7584194665) (lf 14630649946) (lf 15906349229)))) (node (node (node (lf 1006706695) (lf 1466419) (lf 1990871) (lf 136355146301546)) (node (lf 86321931657363) (lf 1441187618913452064) (lf 3424599) (lf 86321931657363)) (node (lf 8117414157133615939724) (lf 16443449557) (lf 86871887822876) (lf 8117414157133615939724)) (node (lf 1417385) (lf 15101264032) (lf 15369453626) (lf 1417385))) (node (node (lf 900812294652502150) (lf 12685058197) (lf 139104597409980) (lf 900812294652502150)) (node (lf 118208171532423) (lf 1679555) (lf 3211625) (lf 118208171532423)) (node (lf 35736342749213) (lf 123709622509769) (lf 95668115193886) (lf 35736342749213)) (node (lf 11879653543) (lf 15504007335) (lf 1597518) (lf 11879653543))) (node (node (lf 1171471) (lf 136902151184537) (lf 3440927) (lf 1171471)) (node (lf 32437673615371) (lf 981896882577490058) (lf 3416479) (lf 32437673615371)) (node (lf 53330676293657) (lf 120960977617098) (lf 1597603) (lf 53330676293657)) (node (lf 6862972516324592599178) (lf 1067481769849749676) (lf 15704342606) (lf 6862972516324592599178))) (node (node (lf 720655664502898824) (lf 106115557187765) (lf 3440955) (lf 720655664502898824)) (node (lf 120409073868947) (lf 7584096335) (lf 85772107743256) (lf 120409073868947)) (node (lf 123708011454621) (lf 121510733455517) (lf 128654538260526) (lf 123708011454621)) (node (lf 96768768688294) (lf 1666395641519816754) (lf 128657893703776) (lf 96768768688294))))) (node (node (node (node (lf 1138823) (lf 35737416622097) (lf 1099011914909499570) (lf 15705350250)) (node (lf 1543675923) (lf 139100906021045) (lf 3408193) (lf 1543675923)) (node (lf 33537319477275) (lf 63227757764691) (lf 102264782405656) (lf 33537319477275)) (node (lf 7084274890716363292816) (lf 139103322218701) (lf 13087719478) (lf 7084274890716363292816))) (node (node (lf 4765048839) (lf 133603213598867) (lf 1693419988130267224) (lf 138555109113976)) (node (lf 30238650343447) (lf 106115489988768) (lf 3440987) (lf 30238650343447)) (node (lf 1288047087694561294) (lf 1540279456911474758) (lf 13087506460) (lf 1288047087694561294)) (node (lf 1876149) (lf 8929260084949279064226) (lf 12885540928) (lf 1876149))) (node (node (lf 5033385995) (lf 1396146674501730326) (lf 3227907) (lf 5033385995)) (node (lf 84628054252200188107210760) (lf 1876173) (lf 3424627) (lf 84628054252200188107210760)) (node (lf 35736342749201) (lf 136904298930377) (lf 10603839518) (lf 35736342749201)) (node (lf 15637815465) (lf 7181459499) (lf 15705071722) (lf 15637815465))) (node (node (lf 43433863667727) (lf 103916399583387) (lf 3227941) (lf 43433863667727)) (node (lf 120407194837147) (lf 14832738507) (lf 86871082516496) (lf 120407194837147)) (node (lf 123705863954589) (lf 68725987057755) (lf 15704809578) (lf 123705863954589)) (node (lf 12684992683) (lf 925743) (lf 123159664394326) (lf 12684992683)))) (node (node (node (lf 1204363) (lf 106114751783081) (lf 139104664576181) (lf 16643981413)) (node (lf 12013707411) (lf 106115557138589) (lf 3547567) (lf 12013707411)) (node (lf 121506840682651) (lf 8043744303020015894674) (lf 117657945423896) (lf 121506840682651)) (node (lf 1368227) (lf 1843297) (lf 136351656640566) (lf 1368227))) (node (node (lf 11208351879) (lf 4094074901) (lf 1693419987324829752) (lf 11208351879)) (node (lf 47832447049751) (lf 811075) (lf 3375457) (lf 47832447049751)) (node (lf 87971601793174) (lf 1777753) (lf 123155772080156) (lf 87971601793174)) (node (lf 127005338443943) (lf 893029) (lf 15369502784) (lf 127005338443943))) (node (node (lf 11476787339) (lf 66524816023607) (lf 3514795) (lf 11476787339)) (node (lf 7969822190145161576584) (lf 598087) (lf 3375481) (lf 7969822190145161576584)) (node (lf 35736342732825) (lf 9150562459341049888920) (lf 10604118046) (lf 35736342732825)) (node (lf 102816082665643) (lf 129758144512170) (lf 16644595832) (lf 102816082665643))) (node (node (lf 87420906365063) (lf 103366643761306) (lf 3359031) (lf 87420906365063)) (node (lf 120407060603019) (lf 647239) (lf 105562780467216) (lf 120407060603019)) (node (lf 106113677910161) (lf 68725987057741) (lf 16644333688) (lf 106113677910161)) (node (lf 11879686285) (lf 843855) (lf 123159932829786) (lf 11879686285)))) (node (node (node (lf 1597587) (lf 106114751733905) (lf 2040039) (lf 15435956326)) (node (lf 12013756563) (lf 139101174472861) (lf 3342667) (lf 12013756563)) (node (lf 6936696433977169445004) (lf 14564368595) (lf 126454038577176) (lf 6936696433977169445004)) (node (lf 10773348927599370633250) (lf 123709823844512) (lf 117660227125306) (lf 10773348927599370633250))) (node (node (lf 110512261177481) (lf 12685090997) (lf 1711436585126035516) (lf 110512261177481)) (node (lf 118208171548823) (lf 630857) (lf 3539297) (lf 118208171548823)) (node (lf 1318945) (lf 66526963769417) (lf 136349911810076) (lf 1318945)) (node (lf 3825541159) (lf 2007269) (lf 136352327729216) (lf 3825541159))) (node (node (lf 13624500363) (lf 136902151184565) (lf 3490077) (lf 13624500363)) (node (lf 50029859676187) (lf 99740291179273090748661770) (lf 3219847) (lf 50029859676187)) (node (lf 53330676293661) (lf 1558295504352788506) (lf 12215148598) (lf 53330676293661)) (node (lf 129205167055019) (lf 139104127639757) (lf 15033172046) (lf 129205167055019))) (node (node (lf 96217938911367) (lf 68723839311931) (lf 3522871) (lf 96217938911367)) (node (lf 102815008776331) (lf 5302181903) (lf 123154966773776) (lf 102815008776331)) (node (lf 106113677893785) (lf 139103322218715) (lf 11677581358) (lf 106113677893785)) (node (lf 1433647) (lf 925801) (lf 136354072559706) (lf 1433647)))) (node (node (node (lf 1543626759) (lf 63225878470707) (lf 1892567) (lf 138554169589866)) (node (lf 954862087250813074) (lf 1441187618913386528) (lf 3490135) (lf 954862087250813074)) (node (lf 1302559) (lf 16443482325) (lf 10940022812) (lf 1302559)) (node (lf 1482921) (lf 123709823844512) (lf 12483166266) (lf 1482921))) (node (node (lf 1006739467) (lf 16443220149) (lf 139104597278908) (lf 1006739467)) (node (lf 7896026202252887867526) (lf 1679561) (lf 3309929) (lf 7896026202252887867526)) (node (lf 53328528793629) (lf 136904298930391) (lf 100066161770526) (lf 53328528793629)) (node (lf 12416524455) (lf 1044962122311188646) (lf 14631329882) (lf 12416524455))) (node (node (lf 17043571204107) (lf 9150418326558640242840) (lf 3490079) (lf 17043571204107)) (node (lf 50031738740763) (lf 1053954476615417994) (lf 3539325) (lf 50031738740763)) (node (lf 53330676293649) (lf 120960977617050) (lf 639011) (lf 53330676293649)) (node (lf 4094009387) (lf 1135037413527748780) (lf 917582) (lf 4094009387))) (node (node (lf 792721505079378060) (lf 106115557187757) (lf 3506491) (lf 792721505079378060)) (node (lf 120409073868939) (lf 6510206993) (lf 86871619387416) (lf 120409073868939)) (node (lf 106113677861009) (lf 139103053766861) (lf 11677859886) (lf 106113677861009)) (node (lf 96768768688270) (lf 1666395641519685682) (lf 15033303136) (lf 96768768688270))))) (node (node (node (node (lf 1204359) (lf 62126769446929) (lf 2007157) (lf 917605)) (node (lf 1812111379) (lf 103916399599773) (lf 3440961) (lf 1812111379)) (node (lf 51129505521691) (lf 63228026216531) (lf 105563317338136) (lf 51129505521691)) (node (lf 319523) (lf 123709890863261) (lf 12214452278) (lf 319523))) (node (node (lf 9597689991) (lf 8929061901273753084066) (lf 1693419988130267192) (lf 9597689991)) (node (lf 47830836387863) (lf 106115221553312) (lf 3490139) (lf 47830836387863)) (node (lf 1288046537603203086) (lf 1540279456911474710) (lf 10469621788) (lf 1288046537603203086)) (node (lf 1026919682631073954) (lf 8929278099347788546210) (lf 117660629778496) (lf 1026919682631073954))) (node (node (lf 9597722763) (lf 1396146124410372118) (lf 3293443) (lf 9597722763)) (node (lf 6789122479188201341064) (lf 1026937276964864194) (lf 3506547) (lf 6789122479188201341064)) (node (lf 53328528793617) (lf 123709622395033) (lf 119857371365406) (lf 53328528793617)) (node (lf 12416524425) (lf 130307900334283) (lf 917571) (lf 12416524425))) (node (node (lf 81605370723237347941498886) (lf 102816351084699) (lf 3211559) (lf 81605370723237347941498886)) (node (lf 102814874558611) (lf 15906480331) (lf 10939924496) (lf 102814874558611)) (node (lf 88521357598865) (lf 53332555816989) (lf 917539) (lf 88521357598865)) (node (lf 11611234445) (lf 876647) (lf 126458199326806) (lf 11611234445)))) (node (node (node (lf 1335435) (lf 97318524493969) (lf 9298276040563618513076) (lf 16644874360)) (node (lf 10403111059) (lf 139101174472885) (lf 3178821) (lf 10403111059)) (node (lf 103914386186389) (lf 8929188018558074372242) (lf 119856968712216) (lf 103914386186389)) (node (lf 1400995) (lf 53332555800609) (lf 105565599039546) (lf 1400995))) (node (node (lf 13355835527) (lf 12416622771) (lf 2072701) (lf 13355835527)) (node (lf 47832446984199) (lf 1663171) (lf 3440993) (lf 47832446984199)) (node (lf 87971601793166) (lf 66526963769431) (lf 15369207836) (lf 87971601793166)) (node (lf 127005338427527) (lf 958565) (lf 126456722931776) (lf 127005338427527))) (node (node (lf 13624270987) (lf 66524279136281) (lf 3547567) (lf 13624270987)) (node (lf 7969822190145161560200) (lf 729161) (lf 3424633) (lf 7969822190145161560200)) (node (lf 53328528777241) (lf 1794139) (lf 136350046027806) (lf 53328528777241)) (node (lf 129204361732267) (lf 129758144315562) (lf 16913031292) (lf 129204361732267))) (node (node (lf 96216999387271) (lf 102816283967642) (lf 3408183) (lf 96216999387271)) (node (lf 120409073885339) (lf 647183) (lf 13087408144) (lf 120409073885339)) (node (lf 123705863954577) (lf 68725987057693) (lf 16912769148) (lf 123705863954577)) (node (lf 15906250925) (lf 843823) (lf 15369715802) (lf 15906250925)))) (node (node (node (lf 873787397950750854) (lf 797232803100295312) (lf 2040023) (lf 136354877866086)) (node (lf 14161240211) (lf 9298023808193998979228) (lf 3359063) (lf 14161240211)) (node (lf 8117288054694580748428) (lf 14832804051) (lf 10201464856) (lf 8117288054694580748428)) (node (lf 1417379) (lf 123709823844512) (lf 119859250413626) (lf 1417379))) (node (node (lf 110512261243017) (lf 12416622741) (lf 139104127525053) (lf 110512261243017)) (node (lf 100615985488019) (lf 11953940565911115726914) (lf 3309923) (lf 100615985488019)) (node (lf 18144022470681) (lf 66526963769369) (lf 138548935098396) (lf 18144022470681)) (node (lf 3288670217) (lf 1892455) (lf 138551351017536) (lf 3288670217))) (node (node (lf 918828891648401546) (lf 106115288604825) (lf 3359007) (lf 918828891648401546)) (node (lf 50031738724379) (lf 129207314784459) (lf 3375485) (lf 50031738724379)) (node (lf 35736342700049) (lf 121510733439131) (lf 12483584058) (lf 35736342700049)) (node (lf 129204361715851) (lf 139104127639725) (lf 1876046) (lf 129204361715851))) (node (node (lf 711647915559436422) (lf 68723570860061) (lf 3359035) (lf 711647915559436422)) (node (lf 120407194820747) (lf 6510207053) (lf 15369109520) (lf 120407194820747)) (node (lf 123705863938201) (lf 123709890977949) (lf 123156980039726) (lf 123705863938201)) (node (lf 97318524510351) (lf 925745) (lf 138553095848026) (lf 97318524510351)))) (node (node (node (lf 2617368583) (lf 102816485367955) (lf 1892535) (lf 16241279088)) (node (lf 954862087519248530) (lf 1441187618644951072) (lf 3539287) (lf 954862087519248530)) (node (lf 10551681742394114621454) (lf 14832803989) (lf 95667980976156) (lf 10551681742394114621454)) (node (lf 1876137) (lf 1859683) (lf 136351925076026) (lf 1876137))) (node (node (lf 1812062219) (lf 1499191) (lf 139104060407996) (lf 1812062219)) (node (lf 1253401) (lf 1745097) (lf 3309933) (lf 1253401)) (node (lf 18144022437905) (lf 123709622509721) (lf 102265185058846) (lf 18144022437905)) (node (lf 11342766217) (lf 108807456308923179341512744) (lf 15033983072) (lf 11342766217))) (node (node (lf 17043571204103) (lf 1414163272303001642) (lf 3522847) (lf 17043571204103)) (node (lf 87421711769747) (lf 1679437) (lf 3383707) (lf 87421711769747)) (node (lf 88521357631641) (lf 120960977551514) (lf 1335374) (lf 88521357631641)) (node (lf 7315234859) (lf 925803) (lf 16241279054) (lf 7315234859))) (node (node (lf 792721505079378056) (lf 106115557187741) (lf 3522875) (lf 792721505079378056)) (node (lf 6862900449933387776138) (lf 7583948817) (lf 10939990040) (lf 6862900449933387776138)) (node (lf 123705863905425) (lf 121510733389981) (lf 138550143057966) (lf 123705863905425)) (node (lf 96768768655502) (lf 1666395090623021106) (lf 133055940280416) (lf 96768768655502))))) (node (node (node (node (lf 1335431) (lf 106114751783085) (lf 68727597867123) (lf 1876080)) (node (lf 1812127763) (lf 139100906021037) (lf 3506497) (lf 1812127763)) (node (lf 85837127663781805736280084) (lf 63227757748243) (lf 13087473688) (lf 85837127663781805736280084)) (node (lf 352291) (lf 139103322218653) (lf 123157516910646) (lf 352291))) (node (node (lf 11208302727) (lf 8929043885775664726162) (lf 1693419988130136120) (lf 11208302727)) (node (lf 47832447000599) (lf 581699) (lf 3539291) (lf 47832447000599)) (node (lf 88521357615247) (lf 1540279456911376406) (lf 117658213859356) (lf 88521357615247)) (node (lf 1368103) (lf 827491) (lf 119859653066816) (lf 1368103))) (node (node (lf 10403029131) (lf 1515577) (lf 3326211) (lf 10403029131)) (node (lf 7969822190145161576596) (lf 98531217785703672605851654) (lf 3539315) (lf 7969822190145161576596)) (node (lf 53330676293663) (lf 136904298930329) (lf 123155906297886) (lf 53330676293663)) (node (lf 1400875) (lf 130307900334251) (lf 1597552) (lf 1400875))) (node (node (lf 87420906365067) (lf 103366643826858) (lf 3309863) (lf 87420906365067)) (node (lf 120407060603027) (lf 15906611405) (lf 100065222246416) (lf 120407060603027)) (node (lf 106113677910169) (lf 68725718605853) (lf 1335408) (lf 106113677910169)) (node (lf 15906218155) (lf 876623) (lf 14362214486) (lf 15906218155)))) (node (node (node (lf 1597579) (lf 106114751783057) (lf 9150688575524852891828) (lf 16913309820)) (node (lf 12013723795) (lf 106115557073053) (lf 3293509) (lf 12013723795)) (node (lf 121508719763613) (lf 7852466261) (lf 123155503644696) (lf 121508719763613)) (node (lf 1466531) (lf 1585320401323098144) (lf 13087752250) (lf 1466531))) (node (node (lf 11208417415) (lf 12685058227) (lf 1711436585663037500) (lf 11208417415)) (node (lf 87421443301523) (lf 1728707) (lf 3490145) (lf 87421443301523)) (node (lf 87971601760398) (lf 53332287348761) (lf 128653330300956) (lf 87971601760398)) (node (lf 8486322021408760414342) (lf 1876195) (lf 128655746220096) (lf 8486322021408760414342))) (node (node (lf 11476885643) (lf 66524816023577) (lf 3244303) (lf 11476885643)) (node (lf 1269787) (lf 14564270217) (lf 3449251) (lf 1269787)) (node (lf 35736342732817) (lf 1558296054712647754) (lf 138549069316126) (lf 35736342732817)) (node (lf 129205167038635) (lf 129207784521898) (lf 14362001486) (lf 129205167038635))) (node (node (lf 96217938927759) (lf 1548349) (lf 3424567) (lf 96217938927759)) (node (lf 102815008776339) (lf 5302214727) (lf 9664315408) (lf 102815008776339)) (node (lf 123708011454623) (lf 123709890978005) (lf 105564793733166) (lf 123708011454623)) (node (lf 12684992653) (lf 647215) (lf 128657491050586) (lf 12684992653)))) (node (node (node (lf 1105927) (lf 864788446778294416) (lf 1990887) (lf 15704391786)) (node (lf 14161436819) (lf 1441187618913452080) (lf 3408215) (lf 14161436819)) (node (lf 8117414157133615939732) (lf 14832836821) (lf 136349643374616) (lf 8117414157133615939732)) (node (lf 1482915) (lf 15101296800) (lf 123157785346106) (lf 1482915))) (node (node (lf 900812294115631238) (lf 16443187381) (lf 139104597410012) (lf 900812294115631238)) (node (lf 118208171532435) (lf 1646787) (lf 3342691) (lf 118208171532435)) (node (lf 18144022470673) (lf 123709622509781) (lf 10940039198) (lf 18144022470673)) (node (lf 7046832169) (lf 57731273252903) (lf 639043) (lf 7046832169))) (node (node (lf 918828892453707914) (lf 136902151184553) (lf 3408159) (lf 918828892453707914)) (node (lf 32437673615379) (lf 129207314768011) (lf 3391869) (lf 32437673615379)) (node (lf 53328528744465) (lf 121510733373595) (lf 12886237248) (lf 53328528744465)) (node (lf 129205167022219) (lf 1135037413930598604) (lf 15435874382) (lf 129205167022219))) (node (node (lf 6493974569610265067656) (lf 68723839311901) (lf 3391803) (lf 6493974569610265067656)) (node (lf 120409073901723) (lf 6510207049) (lf 9664593936) (lf 120409073901723)) (node (lf 123705863938193) (lf 139103053766869) (lf 126455514972206) (lf 123705863938193)) (node (lf 96218744414351) (lf 1990771) (lf 15369764960) (lf 96218744414351)))) (node (node (node (lf 4764852231) (lf 133603213615283) (lf 2039929) (lf 16643981424)) (node (lf 1237015) (lf 106115490054320) (lf 3359067) (lf 1237015)) (node (lf 1288047087694594070) (lf 16443416725) (lf 102265050841116) (lf 1288047087694594070)) (node (lf 1482925) (lf 106993846205060452603936802) (lf 138550948364346) (lf 1482925))) (node (node (lf 5033287691) (lf 1396146674501828646) (lf 3162371) (lf 5033287691)) (node (lf 48932092911641) (lf 1876169) (lf 3359091) (lf 48932092911641)) (node (lf 35736342749209) (lf 136904298930389) (lf 105563719991326) (lf 35736342749209)) (node (lf 12416589993) (lf 1925227) (lf 1876163) (lf 12416589993))) (node (node (lf 25840603766799) (lf 1414163272303001626) (lf 3178789) (lf 25840603766799)) (node (lf 87421711769739) (lf 761933) (lf 83572547584016) (lf 87421711769739)) (node (lf 88521357631633) (lf 120410617757850) (lf 14631067738) (lf 88521357631633)) (node (lf 4094042157) (lf 925799) (lf 16643981390) (lf 4094042157))) (node (node (lf 792721505079361672) (lf 139101174472891) (lf 3350935) (lf 792721505079361672)) (node (lf 8043492070650799079562) (lf 7584096273) (lf 95667712540696) (lf 8043492070650799079562)) (node (lf 123708011454617) (lf 139103053766813) (lf 102266795671606) (lf 123708011454617)) (node (lf 96218677297294) (lf 16443662563) (lf 136354475212896) (lf 96218677297294))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x187c2ff82f90bbd 0xf7c1f085d68c4b 0x184c1f185768baf 0xf7c1f6857a8aef) (w 0x137422a43ed8aee 0x47c2bbc48108ab 0x17ec19a85148c4f 0x36c08f46298c3e)) (q (w 0x122622684888c57 0x116c14e844b090d 0x18be26784cc8c5b 0x133c2564485890a) (w 0x11d2266c4cd095b 0x113422e447589ba 0x18c60e981fe88bb 0x18ce2f883650a61))) (q (q (w 0x14c231ac0ab0c55 0xf94309463784e2 0x50c279463987ba 0x88c00a463b828e) (w 0x5b40974223831e 0x18fe125823e8c7b 0x48a01cc0270071 0x1202320c1410146)) (q (w 0x191612e864388ea 0x48a323c16f025d 0xdcc2da464988b2 0xe5a2dac5a70b52) (w 0x692325c37302fe 0xd141cc464d84a2 0x15f403880148c9f 0x12ba2bec56d0b9a)))) (q (q (q (w 0x121e24384af8962 0x120a224c44908dd 0xa6c328c4d709b2 0x127e26e849e8ca7) (w 0x112c23d46558956 0x11de26c84768caf 0x195c252465988ae 0x16ec2af80148caf)) (q (w 0x196e24f84d48abf 0x17362b685cd0029 0x155e2d085570029 0x15862b085bd0029) (w 0x15562c785550029 0x19761c183810589 0xe5a326c2550c99 0x4c07e465f86e6))) (q (q (w 0xabc1ac40fd801e 0x13742354661855a 0x198e242842688d7 0x11c2332c46b0901) (w 0x116c12186678896 0x19a626784988487 0x19b6193866b88b2 0x132c24ac4dd0929)) (q (w 0x19c622484588cdf 0x154e2c185530029 0xa44339c2070545 0x19de1bd82c48ceb) (w 0x116a26bc4d909ad 0x15b4326444b8896 0x116e13d827f0c1e 0x19e60c6818f04cd))))) (q (q (q (q (w 0x19ee1d883b30871 0x692326c6790c9a 0x954326860f0ada 0xf842a1456d84a2) (w 0xf842d1464d8a96 0x4b233ec5b10cf3 0x2bc095467f80e2 0x1a0e13f82688d03)) (q (w 0x157a342c4870535 0x1a1e07b80f301de 0x4c2344c1d303f1 0x1a36079868b80e2) (w 0x4aa1e6c1d30799 0x1364250468f81e2 0xd42349c4970d23 0x133c3244695860a))) (q (q (w 0x44404e446f88de 0x4460448239063a 0x8e62b783ef0b45 0x522b7c62d0245) (w 0x522a8c5510ae2 0x185a2aec5b90aba 0x15ea1f2c3e507be 0x15e21f4c61707d2)) (q (w 0xfa61f483e307ba 0x14ac30083670bd5 0x6640cf825a8ae3 0x1806101829c8af3) (w 0x11e4261c4cf0985 0x12fe26e84be899f 0xa6226ec2ff09e1 0x11b2316c4310ca2)))) (q (q (q (w 0x8cc134446d89b2 0x134421f4649845a 0x64c000845f087f 0x1346203854c88bf) (w 0xda260c4d90981 0x106c2f44037859e 0x10542f246158c2a 0x153a2f2c6150826)) (q (w 0x92c28b44d189a2 0x113423e46158492 0x11f62038430889b 0x1a5e0c883af0745) (w 0xf3a34cc47509a9 0xf3a028c04f00a2 0x13ba34dc04b009a 0xbfc2ed469d85fe))) (q (q (w 0x69c0e381fe8d3f 0x1a8e0e981fa8d43 0x1a96202826f0875 0x4b2353c24b0a7d) (w 0xe8a025c04f0096 0x19da354c4130822 0x1a742ed467786ee 0xc64207469d8ba6)) (q (w 0xa6433282408633 0x1aae07c835a8ccb 0x78e0f181e903f5 0x97a356c1b903f5) (w 0xc6c21e46af8436 0xab4157835e8637 0x1ace0b7812a8d63 0x157235ac4070bc1)))))) (q (q (q (q (q (w 0x1744078857300e6 0x1ade097812b0092 0x16ca35cc27f0875 0xc541c845b3849a) (w 0xdc416243138626 0x1af618b82c48d77 0xb1235fc19f042d 0xb1219bc3370672)) (q (w 0x11b425043398686 0xdbe1b786ba88db 0x7fa35dc331084d 0x13f400a46c183aa) (w 0x8cc15144fd8a0e 0x67c10a86c3854a 0x10fc24646c58336 0x96a21fc2b50002))) (q (q (w 0x123615182a1037e 0xe62363c0670259 0x1b2615d82c10696 0x1b2e096808d0c8d) (w 0xb121d0c3af0741 0xe3a019c19d0066 0xb541ae46858d0a 0xb8c1ad46cd86f6)) (q (w 0x29408f46cf86be 0x136626c84568da3 0xe8e20c841b0745 0x86c1a8846d0481) (w 0x11bc120446d860a 0x198e331829888df 0x1282369c0f704d1 0xd0416244a189b2)))) (q (q (q (w 0xcfc19c44d9868a 0x8c411d82668673 0xcfe068811e8463 0x1b5626f813709f1) (w 0xe3a356c6ad03fd 0x124a32ac3510caa 0x4169844708fe 0x124e0b2812e85a7)) (q (w 0x126a0b2c1650251 0x1b5e12086678cce 0x47c338c6710481 0x1264256838e8db3) (w 0xc9433581228933 0x19b6336811e895b 0xa4c15046db8156 0x10ce32884328dbb))) (q (q (w 0xe6224dc4b10935 0x122c239465182fa 0x1b7e13a825e88e7 0x912370c17f0541) (w 0x2ac08f46e388e6 0x1b9e17383908dcb 0x1ba616a837106b1 0x129215ac48f0569)) (q (w 0x2ac120448f8962 0x1bae2428298894b 0xe62376c26f053d 0x4ba18bc397062e) (w 0x198a377c12b0092 0x18409046f1849e 0x1a5e15886968de7 0xe8201cc1bd0071))))) (q (q (q (q (w 0xabc18541bd8322 0xe861d9840e8617 0x89a1d2c1910749 0x6340ec4227831e) (w 0xb6615682d883b3 0x6ba157c2af0619 0xecc20641af8316 0x8960c78224861b)) (q (w 0xb6a1ecc3b107b1 0xec41ed42db855a 0xf5e1d883d687b7 0x1aa218cc3b30631) (w 0x6441d143b38322 0x7260c381c88747 0xf421dec3a90779 0x6140d443d18756))) (q (q (w 0xa9e15382c68353 0x1b020c4c189073d 0x116c2b642c780e2 0xaa615482d2873f) (w 0x2169c4450001 0x1104000440d888e 0x62218000881f 0x64a220c4610325)) (q (w 0x12c4229419388c6 0x111624584508887 0x1102207c4d3081d 0x1324000444189a6) (w 0x64e26481928003 0xad2169c4a905a5 0x11fc20642b58952 0x62e0c58014881b)))) (q (q (q (w 0x520cbc1970029 0x63400a41918322 0x63e0c78014831b 0x520cac1950029) (w 0x15a400a44478a6e 0x114e2b3801488a3 0x5222dc51b0029 0x158c00a44618ad6)) (q (w 0x56272801488c7 0x692003c0070349 0x440d2400d801a 0x6962ac81a48023) (w 0x6261d382ab0311 0xe920dec2b10379 0xac41d942ab875e 0xe8e15883a2874b))) (q (q (w 0x6920c8c2b10321 0x150422341a58b7e 0x111e2e484508767 0x116a228c5c708a5) (w 0x172c23044538a46 0x11862e1846288b7 0x1b7a00ac4ed0029 0x1c0c7446381aa)) (q (w 0x9c414c447f801a 0x109c33783248917 0x12c620684b68953 0x13261c28177072d) (w 0x121614e84850855 0x1bb2269c0050201 0x196c1a844e5848e 0x12a605384a88a37))))))) (q (q (q (q (q (q (w 0x14de2bd83e10ae5 0x10c22acc4a106a1 0x146e13a80d50a36 0x1b622b1c39f0541) (w 0x194c21845678436 0x15a6203836704ee 0x15a22b5c2890875 0xac0c54569829e)) (q (w 0x12a612684a88057 0x132c14c86a5084d 0x15b624e84950912 0xf461e882b50979) (w 0x12e622084b90779 0x4ba258c4b10311 0xd9c28d406b80d6 0x10be26b842e897b))) (q (q (w 0xe8228dc3e10af5 0x8ee21b843d0476 0x128c33482eb0645 0x15cc174834e8ae7) (w 0x121c1c742e9860a 0xb5c1ae44878532 0x15ee23381a88ae7 0x9b4135822f044d)) (q (w 0xd7404a82ae8b7f 0xb041b882d50dd2 0xf240e783da8b87 0x44406645c9879e) (w 0x9aa088c2a10196 0xe4a329c27b039e 0xb6c1ae4393867a 0x334044809c8cb7)))) (q (q (q (w 0xde4162409d8196 0x11a40e440cb86fa 0x96415240cd8326 0x72613982988327) (w 0x89a1bcc2730535 0xdf6133826b0126 0xa9a234c0a3023d 0x103415484910566)) (q (w 0xd440108043010e 0x861928323069e 0x8ea021c3d50871 0x82043c2c507a6) (w 0x13341c74021860a 0xace13f8562854f 0xa8a1a7c0ab0245 0x127c010449182c2))) (q (q (w 0x861c784ab092a 0x1992184c30906b5 0x131224fc2730436 0xb041ec44cd8936) (w 0x199618283248ac7 0x198a191c3050645 0xc142564663880e 0x2d409546a5814a)) (q (w 0x21e32e8086816b 0xe641cb83430cb9 0x1aa6051846e8687 0xd4236fc0a708d9) (w 0xbe42c346e981aa 0x93c2c546ed8b12 0x162e0e9826c849f 0xde237ac20f03f9))))) (q (q (q (q (w 0x75c13644338866 0x35c06c840c8def 0x1be607b835e881b 0x1bee135822f04d9) (w 0x161437ec3e10b11 0x19561b286548dff 0x7f2380c0610b09 0x74c135470380da)) (q (w 0x1ab40d781fe8e0b 0x3840b1812c835f 0x1c2610f82668e0f 0xf3c1e582e505b1) (w 0x1c3612a82a48e17 0xa2c387c2510541 0x1c460b582a48517 0x99a389c1ab03f1))) (q (q (w 0x15238ac26b0126 0x45608a811703de 0xd6a0f7c1510a31 0x8bc14a47178cee) (w 0x1c6e05c85608e33 0x1a3a38ec08f031d 0xbf4279468f816e 0x1c860e885be8e3f)) (q (w 0x1c8e0c6818b03fd 0x13f2392c0b70255 0x4b2393c50b016e 0x86c1fd472981ea) (w 0x1cb610d823e8e57 0x1cbe001800b0175 0x4b2398c315055d 0xb941e7473381be)))) (q (q (q (w 0xbe42d142e58796 0xbe42d847358b52 0x1ce605583248e6f 0x13aa39ac7350b61) (w 0x1cee2d4853f028a 0x1cf62a182f90a8d 0x1492376c6ed0b09 0x1cfe2c8854301a2)) (q (w 0x166c2a580d10a61 0x17ec1f085d28e83 0x1cf639e854a8e87 0x1d162a582f90a85) (w 0x18240068007088d 0x82c1038006888f 0x3400385548e8f 0x3dc13645558b32))) (q (q (w 0x1d26039812e81ef 0x3c4340474b8162 0x6340c581f88e9b 0x1d3e0d2800d000e) (w 0x7ec0fc80490055 0x155600885548057 0xaa3a8c0f304d5 0x443a747538e2a)) (q (w 0x1d4e3a9826a8e9f 0x1524003800d0765 0x155a3aac5490022 0x16ac003800d0022) (w 0xa9e15384268eaf 0x1d6607780f30aad 0x7e23adc23304cd 0xdf23aec1bf0376)))))) (q (q (q (q (q (w 0xc54185475f850e 0xc6e18d83a08617 0x1d860e581e304d5 0xc323adc22d0eb5) (w 0xbec34f430d8636 0xd8c1b285348637 0x14740a684fe86cb 0x174417c85f08a3b)) (q (w 0x1a7e06e87248a6b 0x1c923b1c3370731 0x1c400a472581de 0x13da3b2c07300de) (w 0x1b3c16d476785f2 0xbec2de42db86be 0x192411382688ed3 0x14a41b685f48ed7))) (q (q (w 0x1ad42ee436586ca 0x126624c86648beb 0x74c173c2e707b1 0x1d6c35ac43b0872) (w 0x2bc094476d846e 0x74c385412981de 0x1dc60e983ce8edf 0x174c38fc71f0bf5)) (q (w 0x17c417e85d08ee7 0xbec2fd477589e2 0xc6c3b384ee8eef 0xe223b3c7730637) (w 0x15c21c4c2bb057a 0xe241cb436586ca 0x10e4173843a8713 0xa822b8c23705cf)))) (q (q (q (w 0xc2a3b6c2790eda 0xc2e201841906aa 0xd56014802f03f9 0x3ae16b80eb06b9) (w 0xa7a0c0c1810731 0x1dce12b841984fe 0x12a23bcc0ed06b5 0xcc422d44a98662)) (q (w 0xcc4287477b89fa 0xcbc2ff477d865a 0x142a28bc77d0a2e 0x17a419ac5e3066a) (w 0xcbc2e745178a2e 0xbe428a45e98a12 0xe623bfc32f0bd2 0x94c3aa478189b2))) (q (q (w 0x13341fe478384ae 0x11a2266c3050cca 0x8741344469826a 0x138c0ad85468f0b) (w 0x74c118463b8c76 0x1e1e1ba83968463 0xe92155c2b10555 0xebc1d143a5875e)) (q (w 0x146e1f7851a8747 0xa2a31dc63b0e75 0x1df419a428b82e6 0x11fe008847e866b) (w 0xb6239dc19f0ed9 0x14e1e483cb00a6 0x1c821e4c1a508fd 0x79c1ec447f8016))))) (q (q (q (q (w 0x4227806483cf 0xee420086968003 0x113e2cc855480cb 0x14a269c00309a5) (w 0xebc029c2c30762 0x15560a685208587 0x7960fd81e500f5 0x1b72390c28d0ea9)) (q (w 0x1bc31e46dd82c2 0x1db613a847c8c7b 0xb961e582e507b5 0x343bec0110e45) (w 0x81c10581a50e8e 0x34008845a8f13 0x178a3c5c60d000e 0x17f42f1c5eb0cca))) (q (q (w 0x1e3604680fe8bfb 0x1d3a3c7c04900e9 0x9a23c8c27b04f2 0xe1419b4793811a) (w 0x1824203860e8f2b 0x101c22346098c1a 0x34008845b0b9a 0x642223c609000e)) (q (w 0xebc003800d0022 0x1826008818a8b9b 0x183631084070c39 0x1722307c1d30ea5) (w 0xae615882ad0572 0x15c2036c06d03fd 0xc3421c4571833e 0x1e5e19886648b93)))) (q (q (q (w 0xb9c2e485630741 0x7b41e543a1846e 0x12543cb41ed85ca 0x172610587128ac7) (w 0x4423ccc0f90055 0x5fc15283950382 0x7060e985c88223 0x17323cdc21b0481)) (q (w 0x1c9a3cec75b0eba 0x1422190c3210172 0x4427e472787c2 0x14440038511001a) (w 0x34003846089fb 0x1c52301c6030022 0x1c0c6479f8396 0x1c2ae47a18022))) (q (q (w 0x1e8e2ea8011001a 0x10e23d2c27f04cd 0x71c0fc443984fe 0x28c28547a7834e) (w 0x1c2b0450b8156 0x137a3d4c00d0022 0x13ca3d5c151029a 0x523d6c13d0282)) (q (w 0x17dc3d447af801a 0x1ec60b582a28f53 0x1ece124813f0531 0x17e62fc83dd0bf5) (w 0x1ed62ba83ef0ba5 0x17e101805f0add 0xe62101c3050e55 0x83c151456f868e)))))))) (q (q (q (q (q (q (q (w 0x1ede0b4864e8e57 0xad23dcc16f0259 0x6a21b4c36b06d2 0x37434041b18362) (w 0x1a06037812c86d7 0x1b1a3ddc1d503f5 0xf842f346c781be 0x13243c045cf8b9e)) (q (w 0xdd40bc83968f7b 0x1afe0cd86be8f7f 0x20c00d82cd087d 0x10c4170803b0622) (w 0x41c090811f071e 0x112c25784d50212 0x97c23d84750886 0x6e13a80d106da))) (q (q (w 0xee1c38175072d 0x20e39687a704b9 0x41e24084750d5d 0x1c32084c2510dc1) (w 0xce41cc42cd82ce 0xc2a170c397070a 0x32204ac403012a 0x5f41cb430b8062)) (q (w 0x18641f385de82fb 0x18e41f286108623 0x10fe12582988807 0x110e2d183e70b5d) (w 0x16be31183630be5 0x14c21fdc30507f5 0xfbc292461187ba 0xbe431046198a6e)))) (q (q (q (w 0xae01585368c47 0x1b9231cc1f90a6d 0x14c2370c0ab0ce2 0x1882396c52507c2) (w 0x1f062f087a787c2 0x74c135871904d9 0x1b60e9806c8e33 0x1f0e1f783e30bb5)) (q (w 0x17643e2c3dd0bb5 0x1f1e3e185368bb3 0x17c23e4c3e10bf5 0xcb41c747cb87ba) (w 0x1f161f387c48f9b 0x14023e7c3e30a29 0x1412127c615049e 0x1182280c6150b66))) (q (q (w 0x343d0446187ce 0x13041fd45b3834a 0x1e86335834e8c2b 0x17c23e8c04901fd) (w 0x121a069c53101a6 0x108a243c32d0496 0x12721d6c3ad0752 0x1407f46e38dc6)) (q (w 0x443d740ff8006 0x92c2ef47af800e 0x4422947d38b0a 0x11423eac00d000e) (w 0x1f5e00680070022 0xff23ecc1530a49 0x16ca3edc21b060a 0x34409041e183c2))))) (q (q (q (q (w 0x4ec0a284e08fbb 0x1c3e146870e8fbf 0x7be3ef81ef09c5 0x173438580530b65) (w 0x1f7e09b852a80a7 0x1f8628a81590b61 0x1f8e0a381410a09 0x1f960a3815909f5)) (q (w 0x4400680070abd 0x50409d84f88abf 0x13ec0a685188fcf 0x181c3eb47e78fce) (w 0x157e2f6855e8faf 0x1e923d8c2110f61 0x13d43d747e98b66 0x13e40ab84e08f5f))) (q (q (w 0x5343ea47ab8f56 0xa443d847eb89fa 0x1fb61b185e08f63 0x1fbe292836d0bc1) (w 0x13ea108c2110fad 0x137a3f8c14502ae 0x1fc63f884e30282 0x14923f9c16b0635)) (q (w 0x14c23fac509029a 0x14b23fbc515029a 0x13f63f584fd029a 0x44c08c831d0135) (w 0x1994335862a8137 0x69400386088233 0xa44021431d801a 0x10e14883d5061a)))) (q (q (q (w 0x179a148c52d0fa9 0x149a186c515065e 0x7621eac4f9065e 0x19c394404b8096) (w 0x2ce059832083b3 0x15c2108c2130421 0x67c02143218466 0x149e0af86c68087)) (q (w 0x4422b8c08f0f25 0xeac1e8411184aa 0xf460b887bc8757 0x6a02fc14300bd) (w 0x5bc365401b8276 0xc54160865a8c13 0x1aea18ac2db055e 0x145430f85e70c1a))) (q (q (w 0x1b1e1e487e88cb7 0x140a32ac0d50ca9 0xd2a365c4e902ae 0xc5e1c48399062e) (w 0x13ea1a5c13d09c1 0x4d429843898daa 0xdc43c046d58a96 0x4d41a5437182fa)) (q (w 0x7c4172434b8712 0x164c196859683e3 0x184c1f585da8b27 0x83c3b345d78bae) (w 0x74c15c87528e53 0x1e4e20e85d68573 0x7bc27987df0a8d 0x1ef61b1838e83df)))))) (q (q (q (q (q (w 0x1452339c28f0ce5 0x4d429546d58daa 0x1f7e1f185368fab 0x9d43f4c0d104bd) (w 0x1db61b3876c8fd7 0xe2428c814909c5 0xcb42fd434b8696 0x16721c4c61f0bce)) (q (w 0x82c15245938b26 0x1fee0e585b28ff3 0xb92034c0690f75 0x1f9429f47bb831a) (w 0x55c27547e58fc6 0x16b41ef85b08ffb 0xf7e1ef85128fff 0x114a249c06f0925))) (q (q (w 0x1412289c0ef01c2 0xfcc24248018ffa 0x51c2a143f587ea 0xdfc1ad44858b46) (w 0x31c01b80c49007 0xb8e17182d8806f 0x20160ad815909bd 0x9b2403c13f0a11)) (q (w 0x3c4184480983a2 0x14943f585908613 0x133c357480b8a86 0x20360a784de899f) (w 0x1422035c0b900d5 0x554270480f8662 0x203427c48118296 0x13dc0aa8514901b)))) (q (q (q (w 0x6560ca87ba9027 0x9de13b84070c59 0x15ca0cac1910329 0x7ac02b457381ea) (w 0xe520f5c07900fa 0x5bc1ca47bb82d2 0x3bc0798450902b 0x182405d8646902f)) (q (w 0x191e34d812c8c13 0x20322f7c7cb0bdd 0x14042c047cb9022 0x1186230855c8a03) (w 0x20363e283e10c2d 0x204630d83e70bc1 0x13860a1813909c1 0x128440cc0db06a1))) (q (q (w 0xf9c3d1481b8c56 0x143c3d68546903b 0x12142e947ad8fe2 0x176640685d8890b) (w 0x148428281350a7d 0x13e609f84f88fe3 0x165a3f0c2f90fc1 0x28c313481f85f2)) (q (w 0x55427946278f66 0x17aa3d9c8050a1e 0xf842e848058a6a 0x5dc1cc48218be2) (w 0x13e609c84f89047 0x17343fcc2550ff1 0x20960b9828b0ce6 0x168c2a1814309dd))))) (q (q (q (q (w 0x90e121811e904f 0x20063d988010b51 0x1eb2414c1370029 0x168a415c1330e56) (w 0x18dc2d847d98fb2 0x20b6127829c8c6f 0x13e427d814b0a31 0x4d428444f98fe2)) (q (w 0x72c1e447f18a4a 0x87e1358269043e 0x642381c1ad0e05 0x207c2cd482f81ca) (w 0x3a4417481f8b22 0x8041378752905f 0x5b41cc48318532 0x14640a784e29067))) (q (q (w 0x20c6418829c906b 0x17ea3ecc7d90ba5 0x185a41bc53102a6 0x1b1424643e787ce) (w 0xc6c0b5871e8c2f 0x5ae0b5869d02d6 0x177a270c4e11069 0x1a6423145f58bea)) (q (w 0x1a6423e469d8eda 0x19ac194469984be 0x1b1632b86e88cd7 0x95e12b82530e9d) (w 0x106413f825306f9 0x94c33d87fa8e3f 0x106413f87730e3e 0x1c7e03081228833)))) (q (q (q (w 0x2840608085023d 0x18741f085dc810b 0x177607986f68143 0x169a30ec1670255) (w 0x24416d45a78cca 0x19bc35d46f781f2 0x32337c797080e 0x7460e887610d5a)) (q (w 0x34610d80d10dc1 0xd4a356c667064d 0x8cc21d46bb860a 0x10ee26782028467) (w 0x1df2250c4a106a5 0xdf2267c00d000e 0x86c2cd475b8eb6 0x1dce0ff85368edb))) (q (q (w 0x160628280a70b01 0x912127c24f0a01 0x4c00a45018436 0x19dc184477d801e) (w 0x4fc3134309858a 0x1fee0e988308c4f 0x1f1a3e9c7d30b45 0x1fec29b483183a6)) (q (w 0x1c343c848358c02 0x9ec10387528e1b 0x25c113427b8396 0x19461a28650844f) (w 0xf323a9c17d0cba 0xb8a16ac3d305aa 0x6dc25c435786ae 0x1e6c2108202879b))))))) (q (q (q (q (q (q (w 0x129c23980ab0e72 0xc1425184c30cd2 0xa840df81e087a7 0x8ac22f41e18546) (w 0x3040da801903be 0x48c061829d010a 0x2160e985d88033 0x14ba00cc0190531)) (q (w 0x166a060c61b06ce 0x16a2061c5f101b6 0x162c29b41b58fc6 0x117e32c87ea8457) (w 0x1e6a253c3e109dd 0x29c19384b98cce 0xf1c3d2452f8662 0xffc20081bd0872))) (q (q (w 0x11402b41bd882e 0x78203fc07d00fe 0x9ac0b086dd0c92 0x18c20f0c0e10512) (w 0x6e60e981fb0372 0x1aa2049c0930fa1 0x1af21e3c249027e 0x31e06280c7059e)) (q (w 0x21e1a08345010d 0x6d20ebc1d70ea1 0x1f942878547027e 0xd062d385a4836b) (w 0x15d2186c30d0bf5 0x74c1e543458a3a 0x10063e1855087ff 0x16ca21cc4990be1)))) (q (q (q (w 0xc9a24cc1bb0c92 0xcfa28ec32f014e 0x202c2f0445f88be 0x150e40385428aa3) (w 0xf642bac19f0ebd 0x15c409841e783ce 0x14fc09b84ea87b3 0x144a270c4e10a42)) (q (w 0x5741b5451381e6 0x15c600586f686d7 0x3320d2c1a5099d 0xea41e640cd830e) (w 0xea6126852e830f 0xf5a043c347010d 0x3cc0e841e783ce 0x8240f241d180e2))) (q (q (w 0x18e031853683cb 0xc92104c169072d 0x5bc32f43cd8ada 0x1ae40de809487af) (w 0x173204ac27f04d2 0x20220dec2870506 0x1a9c29d44cf81f6 0x81c0f182a28a5f)) (q (w 0x9fc33d86c683c7 0x14c161800c8a77 0x26e022809a80a7 0x143a161c3e109ed) (w 0x6e22b6c7e70faa 0x19ca2d2c76f0d36 0x2c03a45a782e6 0x14bc2a6461b800a))))) (q (q (q (q (w 0x16c4125861e8a5f 0x92c0e446678b12 0x189e13986268393 0xd7a34dc7ed0ba1) (w 0x7ba1aec35d0e62 0x10ca0f7c7ad0516 0x195c130435f84e6 0x10ce182821b06a6)) (q (w 0x7fa01ac0350139 0x13243b1409d835a 0x132610d869c83ff 0x114a32bc3050951) (w 0x3c00985411052 0xa34084469d8012 0x136401a865c8213 0xe1c0cd819d04aa))) (q (q (w 0x99a01ac3830702 0xb8a049c26b0126 0x2074301404d809a 0x16842d5865c85c7) (w 0x14b4291865c8d4f 0x163c32e46bd870e 0x1c1429b458f8b32 0x84c019807e8b33)) (q (w 0x1fe1f085148067 0x14222acc559023d 0x9c42d1407f80fe 0xf842cd46c78a4a) (w 0x139435746f78b22 0x112422b84770f36 0xa4c24644e588b2 0x3fc2df47318f26)))) (q (q (q (w 0x6e429b4751800a 0x152c09c85308ebf 0x150e2a185a28f23 0xc9a119c2370465) (w 0x1164334823785d6 0x199434986e88fa3 0xab41e74693860a 0x14aa156c1d30562)) (q (w 0x88c2c542b18296 0xf3e328836e8447 0x152a328c2790e11 0x1c262d884f70286) (w 0xf4e18283d31031 0xd4e18280db06a5 0x1bc23eac4891069 0x4e42964335866a))) (q (q (w 0x1492378c5ab0a92 0x7c41e547e387c2 0x2cc0ab801483e3 0x1a02059c0b70172) (w 0x584269416d82da 0x2e605c812f0262 0xa8a0b0c1610d3d 0x5dc0ff470d8e1a)) (q (w 0x1f961c3839683ff 0x74c0f881ed0571 0x11a4126867083db 0x8d408941f18146) (w 0x193c1b783968573 0x1cbc028868a86df 0x1e4c0d7841b0772 0x1c40ea82c70006)))))) (q (q (q (q (q (w 0x6be06f867e8007 0xa601780290c61 0xbe3f586590fb9 0x1f44091c2ed0245) (w 0x1b60d6806c83ab 0x162a234c17f0f01 0x1c7a327c0cf0432 0x26c0964659827a)) (q (w 0x414081847c8137 0x106c1ef85148207 0xf7e0148536820b 0x86c239844d0105) (w 0x13fe3e784fe8107 0x63606f80dd0319 0x17621d0c3a105cd 0x252307c27f0c1e))) (q (q (w 0x6ec132853b0816 0x126613f867b0932 0x10a2273c70109cd 0x90c22c83b70c5e) (w 0x10142a0811d0db6 0x25402c81270b82 0x126413281fd082e 0x172c1518133048e)) (q (w 0x1044004800f0ef6 0xe7c28380a70026 0x173c13f829f085a 0x33c3c9860f0b06) (w 0x1d7432883c8801f 0x1da42dc409584ce 0x1aa42a0816f0eca 0x7f434180590432)))) (q (q (q (w 0x141c04a8499001e 0x91c33d842d073e 0x9fc1518133053e 0x183c3c985830026) (w 0x8643708540801f 0x87c1338167019e 0x91c0cc81cb0af2 0x3c3c985830266)) (q (w 0xa7c151860f0822 0x3e13f867b0b9e 0x14ec328840b0d69 0x9fc007820b040e) (w 0x1441ab8770801f 0x25635c827f0e0a 0x1c1402480650d81 0x12613f81d304ce))) (q (q (w 0x49c3a883730ecd 0x1240c781ad0c62 0x1c5415680950d2e 0x1c140e9810b04ce) (w 0x9fc3c986b905ce 0x14ec39d820f001e 0x8c42ec40498416 0x126105853b0092)) (q (w 0x10643ad81d30741 0x9fc3c98049053e 0x72c2ba4049801e 0x1f1c3c9800f0092) (w 0x1263c98616801f 0x19628a80a70b11 0x25628780a70bf9 0x17ec03286330871))))) (q (q (q (q (w 0x47605181048217 0xd6a0ccc4170141 0x139408f421f86e6 0x47608e850a8463) (w 0xcac19d86650b9d 0x99607a867e8487 0x1f5c0f683dd0c05 0x81c10582790b9a)) (q (w 0x1ebc17e87a284ff 0x1b4c18b42e78fae 0xa841738253045a 0x82c103820f04fe) (w 0xbf61f0861e84ff 0x4cc1b843178bbe 0xd5e27c84e10de2 0x19f409c87e30f21))) (q (q (w 0x83c0c941398c9a 0xdc619583248327 0xe7e271813f09bd 0xe7c0aa814309f5) (w 0x29419781d48287 0x7560b78766814b 0xe7e2fa869b054d 0xa9e2fa87ef054d)) (q (w 0xaba155c3f70555 0xfdc11242af87ee 0xe861fb8696844b 0x8ea18cc3f70631) (w 0xfdc2e1423b87ee 0xf261fb847e876f 0x18321eec3f70ed5 0xfdc223440587ee)))) (q (q (q (w 0xdf61fb837c8817 0x10a208c3f70cb5 0xfdc2fa404387ee 0xc561fb8314882f) (w 0x79a20cc3f70eb5 0xfdc2df41e787ee 0x21e1fb80868853 0xd7221cc3f70ae9)) (q (w 0x88c050435d87ee 0x88e1fb82268143 0xe7a04ac3f70129 0xfdc153422787ee) (w 0x5f61e7817c854f 0xc2a1cfc6370b35 0x5643fe430b8692 0x6443d281ec8693))) (q (q (w 0x74c07780f3031e 0xe8405043cf855a 0xebc2e681d10382 0xf3c37d82ad04f6) (w 0x106c2eb40a183a6 0x9de125827683a3 0x171a1d7c6c508c5 0x1e6a1fbc5b907c2)) (q (w 0x302223c48108d6 0x1fa060c3670c22 0x1ac2b0446382b2 0x12660b1878688ff) (w 0x6ac106806f03f9 0xe4e0ba839289bf 0x1af4004814f0ef9 0x261c182c50d4e))))))))) (q (q (q (q (q (q (q (q (w 0x1684291814b0a0d 0x10963758424858b 0x138e3e985df0b46 0x18ea212c24b0849) (w 0x51400a41ef83de 0x1fe43aa40158ac2 0x4cc339882b0a17 0x4cc29c872b03de)) (q (w 0x14e62a583e30526 0x17ec149882b0fbd 0x15d608d8387036a 0x14a428f83d30a65) (w 0x140c349850c8af3 0xd0c1958579026a 0xd2c09982b70302 0x15b43c986ff023a))) (q (q (w 0x46c27c800f0b9e 0x197409a85068303 0xdcc1b081810d7a 0x14b20c0c11b0ada) (w 0x1d8a1a1c511026a 0x60408281350a46 0x4cc2b683830686 0x5042ba41058236)) (q (w 0x20ac29b87cf020a 0x4141c381b50526 0x91c36b41058236 0xc3436e821b0cca) (w 0x3c2a5859b0be2 0x178c33284dc826b 0x1b2c2cb41818936 0x145c12987a88687)))) (q (q (q (w 0x1e6c2388181065e 0xa840df82470686 0x14dc339872b0546 0xa4c099813507c6) (w 0x1e4c37f80a7001e 0xe1c1bf807f0b9e 0x1f842d14135820a 0xe1c23187428303)) (q (w 0x6fc0c085a8837f 0x155a09ac387026a 0xd2434f852700d6 0x4cc0da807f0b52) (w 0x10020c0c135070e 0xa4c395852700d6 0x1c2c19041bf82c2 0x1e4c246804903ea))) (q (q (w 0x4bc05985608093 0x122059c1330172 0x2cc14983a3082a 0xa4c248838703c2) (w 0x6fc36e837f02c2 0x13d2024c133026a 0x2ce2fb851102ae 0x1ccc02282b90135)) (q (w 0x6fc059804901be 0xe1c09981610dba 0x41429c8293026a 0x6bc28d4045870e) (w 0x26e05b871a8093 0x4cc024869f08fd 0x1ecc0ac85d302b2 0x1140da807f0302))))) (q (q (q (q (w 0xac2022c387026a 0x15542d4404982b2 0x16b2024c07f0092 0x2ce2d183eb083a) (w 0xd44221864f0471 0x163423986910482 0xd04349849d092e 0x2cc37f8581049e)) (q (w 0xce419b85cf060a 0x52427588330656 0x16ac29085050b6a 0xb1427c8361085a) (w 0x1241b983830716 0x1cbc0f540b3808a 0x2e63e3863d00de 0x37e288814b0a59))) (q (q (w 0x4b209ac06f0c31 0x1e60f58079008e 0x1bc09a814b09fd 0x20cc167813300f2) (w 0x19743e5804909f2 0x1241c180b301be 0x2e2024c045058a 0x197441982cf066e)) (q (w 0x1e4c022813300f3 0x2fc34940b38706 0x2e606a80a70dbe 0x2e405fc1d10b9d) (w 0x1444296853b089e 0x1141b081a3033a 0x1243d887930dfe 0x3c05c858e81bf)))) (q (q (q (w 0x1e4c37f83610b9e 0xadc291850703a2 0x12402280df0166 0x17b42dd80788167) (w 0x1e4c02281330166 0x143203cc38306e6 0x2ce27885290292 0x173c00780b909d1)) (q (w 0x1d8c0a487930dfe 0x4cc0a484f509da 0x2cc1c1804906c2 0x1d8a06fc04506e6) (w 0x148c29683830266 0x14ca09ac0df008a 0x60612681618826 0x11c424d879702c1))) (q (q (w 0x147c2eb81810f36 0x4d42e7800f014e 0x1243c986ff01be 0x1141b980790166) (w 0x2e429e407980fe 0x14643b185cf001e 0x15042a484fb0a8a 0x4cc1b9838300f2)) (q (w 0x1bfc022810506c2 0x151a03cc0490f26 0xf8c1a240b38fce 0xa3439587f701bf) (w 0xcc27e41358266 0x5342918133026a 0x2cc3d882bd0576 0x124082804500f2)))))) (q (q (q (q (q (w 0x1bc1f7834482c3 0x4cc05b812f0fea 0x1dc0e287108303 0x11c09a84fd0426) (w 0x6042298067025a 0x5343d8813300d6 0x84c1238710808f 0x4d423984fd0f36)) (q (w 0x29c28f8665093a 0x11c2e7800f07aa 0x148c0b086770a52 0x1e4c37f814d0a5a) (w 0x11403c80b30f62 0xca023c049020a 0x37c2fd40338b7a 0xcc3d4828d0e56))) (q (q (w 0x2e42f5837706f6 0x4cc2e7800f0b2e 0x1ec43c986ff06c2 0x14ac02481050166) (w 0xce0228079008e 0x1ac0ec868f0ac1 0x106c1d0870a80ef 0x1c94037804b0bf2)) (q (w 0x1ec404d8561025e 0x7ea025c07700d6 0x4b402787b5041e 0x11c019804b00ce) (w 0x11403c80b30266 0xce03f8049020a 0x13cc28781490a55 0x11403c80330f56)))) (q (q (q (w 0x19d402183e88067 0x8542e38034808b 0x15bc02281f307c6 0xd609980330ece) (w 0x1fe43eb83e10f45 0x42402280350a6e 0x4cc01987670ade 0x106c18285ce806b)) (q (w 0x11ec2eb848f0dd2 0x113c10d80d504be 0xb34137855f0522 0x1141b080350546) (w 0x15bc3c986ff0212 0x4cc019876706e6 0x10b42b780450566 0xd63b380330266))) (q (q (w 0x1d5c3d7814f0521 0x263db8008808b 0xe040198045033a 0x22022c0350ece) (w 0xe0401980450346 0x22022c0350ece 0xcc01a80450342 0x13d2004c7670702)) (q (w 0x1af432e864d026e 0xd415f8468806b 0xe0c00484e10d3a 0x1c82004c0330ece) (w 0xd639586750ff2 0x892022c4350d55 0x7b42304047845e 0x16dc01040498252))))) (q (q (q (q (w 0xf842e8855b0043 0x173a025c7c50216 0x12a2025c04b0efe 0x12c2e7404f880e) (w 0x19e15385de8097 0x161c2cb80a70f35 0x1de1b182e880d7 0x12c203cc0f30791)) (q (w 0xca43ed80ad0152 0xb44177849b0986 0x984219847b08f2 0x14c204dc21b060a) (w 0xc5a054c59b0caa 0x86c37140ad865a 0x2e619586ff0cca 0x27206fc06f02c9))) (q (q (w 0x1f5424e409d80e6 0x25427985f90492 0x20042d485bd0b0e 0x11cc03541058b9e) (w 0x92404a849d020a 0x143c2e785870b52 0xbac19184f080d7 0xa74240849505f6)) (q (w 0x1b40c8876e812b 0xd9402585f8820b 0x15c15d80388097 0x7f40f2807b00fa) (w 0x15e1ce870a8073 0xf6203dc5af0bfd 0x1f6077871503ee 0x118403e828305c5)))) (q (q (q (w 0x1bec18e412980f2 0xffc0c583b101de 0xee409481d3055a 0x107403c81ab035a) (w 0x169402283fe8253 0xff41828774808b 0xa5c09ac481097e 0x53e37c867d0496)) (q (w 0xb6402682c10475 0x13410f8766809b 0x1141ce814f078a 0x9bc10c8097042e) (w 0x1e407787150b16 0xc5c03781d30402 0x64407b876e808b 0x18c404e8045031e))) (q (q (w 0x1e434481d3055a 0x4a420e86ff0826 0x1360778460808b 0x3c2e780450bb1) (w 0x59c33f40458a6e 0x1e634680f30e5e 0x1343a5827f0ecd 0x3843c9820f00f2)) (q (w 0xa41e740e1825a 0xa6096812f01c2 0xa2070c04d0261 0xa6022820f03aa) (w 0x17e2024c1670091 0x2ec077812d0fe6 0x6b407080490c12 0xaac3c9807903fa))))))) (q (q (q (q (q (q (w 0xa602280290d46 0x1bc17381c10bb1 0xa82024c02904f2 0x1e4c1358419024e) (w 0x28605082aa8177 0xf7404b82db0095 0x5bc0b3812704d2 0xa7c24882a30266)) (q (w 0x2840f680bb03ea 0x1e401480730092 0xa602283b50f26 0x1d92024c08503f1) (w 0x1a1c289857d0ad2 0x1c5418b804b8eb2 0x7d4039841304d6 0xa402280490402))) (q (q (w 0x89c04a87368093 0x145c127835b00d6 0x4cc0b1815d021e 0xa54111808f0256) (w 0x80437d826d0852 0x3bc025406b8b9e 0x1074209831700d6 0xa402281f90402)) (q (w 0x214024806f00e6 0x13437d82e28093 0x1c403983b903da 0x2042025c1f70356) (w 0x12c024406b8182 0x1a8c2ec4049808a 0x274077818a8097 0x74c31885dd0e32)))) (q (q (q (w 0x13203cc5a10886 0x98c04e8723055a 0xc52026c0ef01e6 0x1ac2f784cf0ae2) (w 0xa6c24184d708fa 0x1e42c583111022 0xa04117804b0402 0x4b4099813104de)) (q (w 0xcd4288404b809a 0x1d5c205878b034a 0x1ac0dc85d880d7 0x12c14a870702ba) (w 0x9bc026812d0266 0x1f404e818a8097 0x74c156863103ae 0xa4024804b0bb2))) (q (q (w 0x14dc2098029808a 0x7ec0c68038808b 0x83c037870300d2 0x12e1ba87788073) (w 0xfd2026c133072d 0xa8a035c24b065a 0xf84303407984fa 0xdd4330407d8baa)) (q (w 0x36c250408581fa 0x541d940958c56 0x28603e81fe802b 0x4205dc07d09b1) (w 0x1f4006401180fa 0x1e03e8006801b 0x1c5a060c07d0195 0x1f43a340cb80fa))))) (q (q (q (q (w 0x3be03e874e81c3 0xb82079c07d0f11 0x1f41e840f780fa 0x49e03e85b281fb) (w 0x692094c07d0f29 0x1f412b414f80fa 0x58603e830882bb 0x31a0b2c07d0ea5)) (q (w 0x1f418e40c780fa 0x21e03e808682cf 0xdba0c0c07d0e19 0x1f40be418b80fa) (w 0x1f603e846882fb 0x5cc2d3828b0a15 0x67620d800e8323 0x30606080e7022d))) (q (q (w 0x16da0d0c28b01dd 0x1fa20d1c5c507c2 0xc4c15741a584e2 0x6fe3c986fe836b) (w 0x61a0e2c2810f09 0x61e21584270812 0x15741d9872300c5 0x1bec0a7406380b2)) (q (w 0x53e0e981b90ec2 0x1414275813d0a7d 0x6642eb41438286 0x7560a5848a8373) (w 0x166a0aac1550c01 0x16c42c4861f0392 0xbac28e41d78c42 0x64a0ecc4590cd2)))) (q (q (q (w 0x33c0a7419382f6 0x7861a786e500b2 0x17ea0f5c1690ecd 0x7d61b083730f9a) (w 0x73e14281cf06f9 0x13da0fbc20f0b61 0x4ec09b85fb02ca 0x7fe298854b0daa)) (q (w 0x7c4109c4130c3d 0x166c10d85310a96 0x2ac394823083e3 0x7fc325841b0bce) (w 0x7c428a859b0a96 0x1bcc2ed41ff819e 0x112c0be84f7026e 0x6c3f585fb08f6))) (q (q (w 0x159400981ff0c42 0x86c298854b0c0a 0x39c0f885150b36 0x68c06780f101f2) (w 0x1b9421f85e48037 0x11ec23a844b0902 0x16c41cf8791034a 0x3c42a580cf0036)) (q (w 0x86c1da80e70a62 0x6e2c480f90b36 0x4dc2fd817d09ed 0x14c42a586d50276) (w 0x175c20e801a81cf 0x188200dc1b90f8e 0x200c1cf41ff9006 0x16242d881d7090e)))))) (q (q (q (q (q (w 0x187c3e684b30912 0x179c052851483af 0x1dda052c5fb028e 0x1840178621043e) (w 0x166c29881eb0a96 0xbe09984f70bb6 0xdc01781750eed 0x176c00d800509ee)) (q (w 0x5c422f8530805f 0x39c22f40378266 0xc406081718a62 0x22c10c8037018a) (w 0x1400580130e3a 0x5ec0eb40318a96 0x39c2fd8361018e 0x594367835b0616))) (q (q (w 0xc431080cb1006 0xbc249854b0156 0x1c7404582190036 0x25c002800b0026) (w 0x66c02385890b36 0x1f1c0dc8225045a 0xea2017c5e70f26 0x175c209861f05d6)) (q (w 0x14542f385db0b36 0x1e4c01781b90b12 0x5c42a5402f83a2 0x51c02585fa8063) (w 0x4cc095854b01ce 0x2c41882da806f 0xe82023c01b012e 0x11c3e383cb0382)))) (q (q (q (w 0x6e432987d707b6 0x2c16d86cf043a 0x84a023c01b012e 0x16241b0853104ee) (w 0x3061d085b10c42 0x12406380a50a95 0x12c0e7810f0f3a 0x1c140f683a10182)) (q (w 0xdc36781f3029e 0x22c0dc87c70b62 0x176c110821d0d56 0xbc0e8804705b6) (w 0x14005871d012e 0xb6c41880130036 0xbc00d80970016 0xf2c1d2861e806f))) (q (q (w 0x74c1378435090e 0x16c40a987c70e0a 0x87c00785310bf6 0x1aac1b080371006) (w 0x2c16d82210b12 0x179c017801b012e 0xfbc115400f83a2 0x101430f402f901a)) (q (w 0x176c00d802e806f 0x5d43c3400f801e 0x6940bf85b0808f 0x115c1b98477072e) (w 0x39c018833f0c42 0x4c023854b0a62 0x187a023c00f0b36 0x1841e3404981ee))))) (q (q (q (q (w 0x5e40bb85b109ee 0x162410d85db0f0e 0x1d040f885d68097 0x2ac02385150096) (w 0x166c3c985890436 0x179c2a581b9001e 0x7641768640808f 0x176c28a87930b12)) (q (w 0x12e2fd85e70a96 0xe22045c4130bad 0x48a04bc5d70826 0x29605587d1028e) (w 0xbac17687a1064d 0x9443eb40c18156 0x5cc15240c784aa 0x7e40e680c701ce))) (q (q (w 0x3040a284f7041e 0x69c04b80a50b62 0x179c2a585db0026 0x1764023804b0bf6) (w 0x8da025c7c30a6e 0x914238849b012e 0x176c10d80ab0096 0x11c2f3854b0b36)) (q (w 0x1622023c1b9001e 0x744023804b8f26 0x25e20d85e6808f 0x18a2052c5d700ca) (w 0x77c164818702c6 0x187c41681610532 0x127c31084130d9a 0x6c2b280130266)))) (q (q (q (w 0x176c1f585d90bae 0x75429884cb008e 0x2943cd846b0902 0x162412481b9017a) (w 0x7fa063c00f0b36 0x4ac4098091093e 0x75429880c70d02 0x2943cd846b0902)) (q (w 0x6e400d80bd0492 0x1f0c29b800f0b36 0x122a063c589008e 0x37c0f540cb888e) (w 0x31c28a80af0e9a 0x11c3e185370036 0x8dc2f340c78b62 0x6c359841b061a))) (q (q (w 0x1e6c238849b0bb6 0x934007859b014a 0x31c209861f0a2a 0x16240dc80470bae) (w 0xcc0fa40df8f26 0x2dc1ad85e70822 0x12bc26580df0122 0x9343cd847108d6)) (q (w 0x6e400d8515014a 0x187c2c4800f0b36 0x11c2eb87930826 0x3c057861c801f) (w 0x6c0238793018e 0x124c0f5812a801f 0x17ea00dc0af0f8e 0x3c1b086330412)))))))) (q (q (q (q (q (q (q (w 0xff2019c01b01ba 0x71c25184c300ae 0x159404d8695060a 0x68c10d85db0be2) (w 0x1f141f58199012e 0x33c00585d70bb2 0x3c00288170b36 0xcc3c985890036)) (q (w 0x7442f3401b8bb6 0x15e0af86808067 0x1f0c048c5370ece 0x55204bc0dd0716) (w 0xe1c08a409b8492 0x107c02786c90c42 0x22402485150bce 0x162400580130256))) (q (q (w 0x17ec06e8163016a 0x3c2f88305012e 0x12600d81b90bce 0x124027c16d0f8d) (w 0x12606e80970bf6 0x13c046863d0f8d 0x2263c9810a809f 0x13c2fd830d0fee)) (q (w 0x3c0dc85e70036 0xc34044404f8092 0x13dc0a4800f0bce 0x226298801b0a2a) (w 0xe6a04bc2490195 0x11c41b0849b06e2 0x296182879b0dbe 0x90c1a883611029)))) (q (q (q (w 0x1abc23d849b091e 0x934150861f04de 0x16c40b780a5048e 0x13dc0a480d5012e) (w 0x176a04bc3050b12 0x166c359808f005e 0x2243c98065012e 0x179c0248531009e)) (q (w 0x17c400d85150372 0x158c30f408f801e 0xfb404d84130902 0x86409a409b8a6e) (w 0x1dbc0178835073a 0x2c00985db0bb2 0x16c404d82490292 0x14c404b859b011e))) (q (q (w 0x2243c9858900ca 0x179c02784f70092 0x17c400d85150372 0x29c04b402f801e) (w 0x205c2cd804b047a 0x14c40278089005e 0x17c400285e70092 0x6e400d8515001e)) (q (w 0x15dc1a7401b83a2 0x30c313402f887e 0x4c07e40498b36 0x2262608202809f) (w 0x18402d83c10551 0x1f6c09286bb00ba 0x17c42b2859b0186 0x199c213405d8156))))) (q (q (q (q (w 0x1f9408b840504fa 0x1304265805d01ca 0x125c24a845d0d22 0xe141828739093a) (w 0x2ec2f3861f05ba 0x4c195833d068e 0x152c00785f10102 0x6e43c985890036)) (q (w 0x13c27b81750132 0x1760a78536809f 0x6c1f383ef0c36 0x5d4027839880c3) (w 0xe640948396809f 0x1842ed40818026 0x206c2ac859b019e 0x1e4c2c4811d06c2))) (q (q (w 0x13c28a84f7027a 0x179c182801b0a96 0x3c2f881b90102 0x78429b4061872e) (w 0x30c2a587c30bb2 0x842040c54b0da2 0x9f403c82a10c92 0x152c00780cf0186)) (q (w 0xbc42ed40798036 0x16c403c81250d76 0x11743488081027e 0xcac332849d092e) (w 0x18400d854b023a 0x13c28a87930b12 0x208c00785f10372 0x2842f3407980c2)))) (q (q (q (w 0x186009806100f2 0x184c1d081ed07c9 0x3c21680490836 0x1624124805f0a6e) (w 0x79a024c01b0a96 0xa2421e87050dce 0x159a03cc38701ca 0xc62040c59b0186)) (q (w 0x1e42b5833b038a 0x1882047c0e5070e 0x17c29b808f0092 0x924040817709ee) (w 0x4cc28a81790b62 0x1624027811d00c2 0x6c2a581b90f26 0x111400c4049801e))) (q (q (w 0x127402d848908ba 0x660d186650d4a 0x6c2a586590bb5 0x1fec209840280b7) (w 0x187c02d84550902 0x17c29b80130cde 0x5dc27b82490102 0x18409981790b62)) (q (w 0x6e43c98589023a 0x3c2f8801b0a96 0x1242f3804f0a2a 0xcac03c862080b7) (w 0x1242f3801900b6 0x92402f85370102 0x5e40bb85b109ee 0x145408e80610266)))))) (q (q (q (q (q (w 0x6e43c98589009e 0x3c2f886050aca 0xe4200cc01b0a96 0x1a5433283610656) (w 0x19a422b86910be2 0x64069811f08b2 0xcc00d854b001e 0x187c264859a8093)) (q (w 0x14dc10781930302 0x13dc0b286210f86 0x1e4436a81370b62 0x17c400980490266) (w 0x6c2a580190a62 0x2ac0194013801e 0x4e00d854b0026 0xb4a00cc1b90096))) (q (q (w 0x68c15a40338346 0x12e0d1840e8093 0xeaa027c1a30819 0x68c1b4405b8346) (w 0x60d1800080bf 0x186059811b0ad9 0x182203cc7930919 0x744014408f8f26)) (q (w 0x2ac33586e48053 0x974020825e812f 0x17ec07e85148083 0x1e443848147027e) (w 0x2662d8854b0b8e 0x20204dc1070535 0x1422040c2490146 0x13ba050c5df049a)))) (q (q (q (w 0x2ce0ab80a58586 0x1684381818d0259 0x1bc0fd86c30ffe 0x2de0d58612816b) (w 0x2dc07781cd1019 0x56409981fb016a 0xf841f580b300de 0x5341f081f70a62)) (q (w 0x96a05ac0b302b2 0xa9436181bb02ba 0x1bc3c9820f03ca 0x4cc05980b50b46) (w 0x7da059c159017a 0x1bc0fe820f0cf2 0x2d40ab84ee816b 0x2d416181590166))) (q (q (w 0x19340ac81570166 0x682059c7c70282 0x7f40fd81ab039a 0x2d414580f2816b) (w 0x1fc3e385d90bae 0x15741f08450816b 0x1c4039836b016f 0x2cc05a807f0f8e)) (q (w 0x13dc0a2854a80e3 0x19cc3fc87ae816b 0x1eb409981450516 0x2d41f185370716) (w 0xf8c29b819100e2 0xe2c03887ad016a 0x2940a8872c80e3 0x56c052407180e2))))) (q (q (q (q (w 0x124a052c0710cfa 0xf843ec40af815e 0x6bc05b40b5906e 0x14dc05780b50e96) (w 0x294099867d0f86 0x2be1c580b300fe 0x19a042c0850d61 0x174c3b380b300ae)) (q (w 0x19e126841f07c2 0xde20b83e1006d 0x1b6205ac76d0b11 0x982051c24d0146) (w 0x28a05ec63f0d42 0x190c21f40a38436 0x69c11f40c38d5e 0x71c14f81f9048e))) (q (q (w 0x11ec357826104de 0x1cc2063c21b08e2 0x4dc25340d38466 0x1c006801481bb) (w 0x360098450800f 0x4e24281470f91 0x2da00ac3e10909 0x14da00cc3e10032)) (q (w 0x72c29b40df84f6 0x254177809681ef 0x17cc2ef830501b6 0x25e1398662812b) (w 0x3f60d4803308cd 0x17c2083c3e10711 0x2ac280410b80d6 0x164c03b859e821f)))) (q (q (q (w 0x1de2e785950b22 0x153429783f50a95 0xbfc00041158a7e 0x45e05581188003) (w 0x25605580950b39 0x1a08cc2730875 0x1f342ef40078022 0xeb4305411d85f2)) (q (w 0x48e13980c2823f 0x177c2c281c90bc1 0x173a094c5a30b22 0x4de37081358836) (w 0x36c2c48667016a 0x1ac09a413d85f2 0x176c2ef813f8b0a 0x1d0c20e881f027a))) (q (q (w 0xec310413d900a 0x30c09185150c6e 0x1bdc06d85890102 0xbf41f0813d083a) (w 0x173c1c383928077 0x1b8436385090bc2 0x86c06180a30246 0xec2ef85850fa6)) (q (w 0x4f420e86f701b6 0x46c04c403b9042 0x46c00a40818076 0x164200ac0810076) (w 0x4642f0409987c2 0x150c4138165082e 0x26406d83e10b72 0x20840e885cf0236))))))) (q (q (q (q (q (q (w 0x20400a841d0dfe 0x108404440158076 0x45c31a86e108ae 0x66400a867c8077) (w 0xef402f84ba802b 0x18b42128333036e 0x17a040c4070cc6 0xff40c484b505ee)) (q (w 0xefc1b0835b0602 0x77417b805a80bf 0x1a14218835f061e 0x135c12e82f500be) (w 0x120c0678475097e 0xefc1bc809b0902 0x4d202dc2730436 0xa74240846b094a))) (q (q (w 0x18fc3e181b080bf 0x6241fe84c708e6 0x13c01984b708ce 0x3ac1808451002e) (w 0x35c3a0880306fe 0xefc08d80cf01b2 0x4dc00bc00f0aca 0x2d42c4866700be)) (q (w 0xbe41da82fd002a 0x4fa019c81f083a 0xcc2ed85df083a 0x16c13980808067) (w 0x18142c486670c42 0xed420e82f905fa 0x13e019881f002a 0x138c24183f1085d)))) (q (q (q (w 0x1784139841d0252 0xcc02785db082e 0xce0cc8743103e 0x1cd2027c0ab093d) (w 0x127c3d340338066 0xf8400b805e80b7 0x1bf4125821b0dc2 0xc5c20d85cf0dee)) (q (w 0x5e00a841d076a 0xa740bb820509dd 0x149423584810f0e 0x1f4c05580d10f36) (w 0x1bdc00b85db0b0a 0xcc20e841b0b9e 0x92c02d4017802a 0x1782019c6ff0156))) (q (q (w 0xcc2c287d3009e 0x106c2e786f7002e 0x19f40cc841d062e 0x5c08d8012802f) (w 0xd5c1ba804c8027 0x46c00a8013010a 0x187a009c67d002e 0x2f200ac7cd023a)) (q (w 0x32200bc46b08ea 0x35c00040338176 0x61407e4001807a 0x5fc0c5403d8366) (w 0x13e3de8534809b 0x19d4107870f01dd 0x91202dc17b0ff2 0x86c3cd80d7007a))))) (q (q (q (q (w 0xb7c024857a807b 0xe3c18182cb0046 0x126256811f064e 0x1bb202fc7bf0e7d) (w 0x122040c38b0f26 0x19a4255810f0366 0x116422a862f0892 0x86c055834f08de)) (q (w 0x7c35682448093 0x105c211401d803a 0x1d9c1f9862f00b6 0x1b9405184590a12) (w 0x3042ad85db0002 0x12400e85370716 0x1894055821b076a 0x20405687c30716))) (q (q (w 0x164c06040018b9e 0xe2c00085910afe 0x28a000c5cf0f26 0x174c026850900be) (w 0x46c1f785b90bbe 0x8a40ed8440803f 0x12c06c804104c2 0x8c0d981a908ca)) (q (w 0x47c0878327030a 0x11dc31784490cd2 0x11bc22b8459060e 0x86c055834f095a) (w 0xd6c1ba873e8047 0x1ce4193830105e6 0x36401e84710936 0x86c00e811b019e)))) (q (q (q (w 0xa2c2a8401d8156 0xbcc05084770212 0x19b436c845701e6 0x46c00e86e509ca) (w 0x16429b821b0156 0x7600f87430046 0xe5431083750061 0xcc428a817f0c96)) (q (w 0x149200fc32b0c3e 0xe542f0837508be 0xcc4284817f0c96 0x21400f83e10bbe) (w 0x7e195811b0e86 0x72011c80f0bbd 0x6fc055821b003e 0xed400086f70b9e))) (q (q (w 0xa82000c1990836 0xec04a401d846a 0x208409a80db0436 0x1bdc3c986ff0002) (w 0xeba000c4130332 0x7bc003401f86ce 0xa94105820f040e 0x83c07740318266)) (q (w 0x19cc14587f9000e 0xf0c06640078266 0xfc0d9822903b6 0x1e6c357826106a6) (w 0x11cc2268691024a 0x127424b83a708ba 0xcac05c8665099a 0x86c0e885cf0156)))))) (q (q (q (q (q (w 0x142201dc0db0dfe 0x11c1f08525000e 0x83c3818069016e 0x1764038813b0282) (w 0x14dc000811b0e86 0xe3433240078f86 0x31c123849b08da 0x1bfc0e885cf0062)) (q (w 0x2ac08d80db0f26 0x7442e787930dfe 0x1d0c038820f1042 0x1c3e185370dee) (w 0x1e1c3f840078002 0x5f438180690032 0xf62ec8133041e 0xdd407380dd0e59))) (q (q (w 0x46c042803d072e 0x1c3e185370266 0xf4c18b403d8002 0x208401d839506c2) (w 0x7442e78133007a 0x1c3e187930dfe 0x66437b84130002 0x49c17240018bae)) (q (w 0x1e412828b0ff2 0x17a201dc0010e79 0x17a4058855d0e9a 0x191a01ec34d0d6e) (w 0x1bc37a403f80a2 0x1d12023c7670083 0x3c405b40498002 0x14dc09586ef0e92)))) (q (q (q (w 0x4405b404b8f86 0xb1c146820b01c2 0x91c0d382a1054a 0x14dc10d879b048a) (w 0x41c01e404d8f86 0x16c01c403d8f86 0xc94180876706b6 0x541b08573007a)) (q (w 0x134238849b095e 0x1f0c29b804b013e 0x106c02185cf0dee 0xe62eb84130092) (w 0xf63a68727001d 0xf428b80670c49 0x14dc3a680f1001e 0x6b4023403d8f86))) (q (q (w 0x99401e8047816e 0xe43e185370836 0x1d0c2eb84130092 0x3d416b835c8073) (w 0x8cc03c400b8016 0xd8436e829306d6 0xcb432a80210a4a 0x6c1f0855b0bbe)) (q (w 0x11c29b4021860a 0xee4163403d8f86 0x14dc010803d007e 0x43a288210f86) (w 0x207c2e783b5077e 0x863a1841b0826 0x1ec196804f0c45 0x80a00ac0150d36))))) (q (q (q (q (w 0x12ac25f8821006e 0x7442e78077002a 0x104c2eb80390042 0x562ec87430bae) (w 0x6e2010c0010c99 0x561fb81bf002a 0x5600a816b0075 0x5bc36e838701a5)) (q (w 0x1d343a581948073 0x83c29b403b84ca 0x1ee4269808e807b 0x1cc00c80a0807f) (w 0x33c239812d0f36 0x86c23e869909b6 0x9d418b87c30a6e 0x27c1cb83610f82))) (q (q (w 0x126439686f70096 0xedc00583d700fa 0x11e0cc816f0836 0x21c084811100a5) (w 0x8c05386928093 0x641b087270a4a 0xc0398397001a 0x1bdc41087c30a6e)) (q (w 0x173c0248039007e 0x6640b7841b0086 0x74c29b4003808e 0xe60d68536801b) (w 0x14da01fc0730a6d 0x83429b404380de 0x12e1e485368093 0x14da026c0e10a6d)))) (q (q (q (w 0x1d2c29b404f8e26 0x16e3ae853680a7 0x14da02fc76f0a6d 0xd5429b40678c62) (w 0x1be31e853680d3 0x14da038c79f0a6d 0x1e6429b40738f3a 0x1ee339853680ef)) (q (w 0x14da03ec82b0a6d 0xb5429b40818e56 0x2260f18536810b 0x14da047c1af0a6d) (w 0x5b429b409583da 0x1b603685368133 0x14da041c0830a6d 0x137c29b4035806a))) (q (q (w 0x28608285368137 0x14da04ec09d0a6d 0x64429b40298052 0x15e02b85368147) (w 0x14da055c5c90a6d 0x1c29b40418082 0xc60188536800f 0x14da00bc0170a6d)) (q (w 0xdb434c403b8076 0x14642a784db0206 0x9bc05180350106 0x2cc01e808109f6) (w 0xd610d8133014a 0x1e0c030828f00f9 0x91c01a854d04b2 0x429e85470062)))))))))) (q (q (q (w 0x62eb8199002a 0x104361808902cd 0xc604d803d0086 0x401880a50e85) (w 0x600a81330bae 0x23c1b58053016d 0x1bfc3e18000802b 0xc2eb40018f26)) (q (w 0x104c2ec80210002 0x1ec00340038bae 0x7403c40078f86 0x10c4067826f0226) (w 0xe5c02a836106a2 0x1ec04780070d92 0x7c24784d50e5a 0xfec18284c5097e))) (q (w 0x208401881d10b9e 0x11c3e187c1006e 0x842eb800102de 0x176437b821b0006) (w 0x6fc1fb81b90116 0x3 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1581242),(4,9335047882586253582369),(5,8670956120620299018355),(6,129205167022126),(7,14698045552),(8,98967590600851),(9,9150643533478849101855),(10,720663362091032622),(11,8376986777851701318903018849419290),(12,123704320245839),(13,10671513712),(17,1116976276444995662),(20,74961924054136761634152494),(21,7158129427602614665262),(23,299607786041985620508739362830),(25,557134680053386916845965181064),(27,138555109056627),(28,127004801294382),(29,623992812272281708597267865646),(31,87420772081710),(33,87420906364974),(34,69823362131476081516896302),(36,97318121644078),(37,6899902023371278147630),(38,869293696008380462),(39,1040428282355720238),(40,129207784136843),(43,716158662750642222),(45,101716235460654),(46,1058448727105191982),(47,8670987648018592907310),(49,7158048349614041513999),(50,819738702582046743),(51,1058448727910498350),(52,96767157788718),(53,36574175444400187866800160),(54,8671010148971480932398),(55,1013397337400287278),(56,846779545893888046),(57,8375664084310824402990),(59,66195846802871445372493870),(63,1245208),(66,9335110967619747274798),(67,76473229073769164979773555),(69,249),(72,1008893738242752558),(73,65893393987035604224016527),(74,1135036313881763886),(75,309521584070535900715809177632),(76,1013397337668722734),(78,1040424983082360878),(80,581901641973834143579191197742),(84,460560846853634004508767567904),(85,1040437628204556334),(87,105563787370529),(91,9799024774),(95,86),(97,299616248522722925113529073690),(101,284745856257174233466464870422),(111,873804443132731438),(123,102815948431406),(127,981871590655615111),(133,539778430713542864487787716640),(138,74960485185573312805470238),(156,105563720744993),(161,864778000075456545),(178,1139534413803233425),(199,873796743799586950),(202,9298217465724473000070),(203,873797843311214726),(204,1892466),(206,139103724642491),(218,1013427578063700083),(222,1139535512979595432),(232,215),(285,9335169523761758765171),(395,2031736),(397,1179745),(446,6936818044912748806259),(473,711649014735487006),(486,42041297796418856933272514776873041942),(495,1058448726903808046),(507,195),(532,6899902032168378056819),(540,9334894774494520754291),(543,11806461178467179749408),(552,80273610948720),(554,3383583),(557,1116972981198831736),(588,123709756268701),(604,12654984380961251581974),(606,4612208486017445355549),(608,3416435),(616,9298275992726473170974),(627,819734300642762767),(659,87421711687819),(663,9150449851754554531870),(681,819735405792378934),(683,864771402066083904),(716,1058449279075696686),(742,124806650757288),(743,1753174),(747,230),(748,234),(778,15385107038258567241778),(781,86871284777103),(790,37783211921949166198521888),(795,864776897878794299),(796,96768433111086),(802,1445688469694595114),(806,1294366),(811,36574286205931623916429337),(815,139103322202272),(830,1572928),(863,105565264421008),(867,864776895597092923),(882,10551929453568162258970),(891,1523770),(893,102816485294234),(895,1490998),(918,1277980),(919,963870386017198219),(922,15033958464),(929,1835104),(943,1058448728111824942),(947,1835152),(953,93469629595694),(966,8043492070650799120522),(967,711653962940539014),(969,183),(971,103367622207080622914215958),(989,1013430876934234265),(992,2064508),(993,47),(997,702645114417717281),(1010,139103321718941),(1039,15033909306),(1040,1785946),(1047,1022419930287661190)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577049,get4 s2577049 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577049 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x1a4097815f0635 0xe240829d0402 0x452003c1690075 0x762a68547065a) (w 0x7e2f5810b0be5 0x242010c0d50185 0x4c11e801d01c6 0x4c2018c0010bae)) (q (w 0x32c01f80cf013e 0x18dc29884510186 0xc5c125806b001e 0x7400580310e86) (w 0x8f440f85cf0e6a 0x3e00085d70026 0x2dc06780170005 0x1d0c021852700ae))) (q (q (w 0x1d9c00d83170496 0x86c3a1831700d6 0x207c2e78735003a 0x8f42eb80010026) (w 0xcb403580a88007 0xc140018743062e 0x173c39a800f003e 0x1932001c1d10002)) (q (w 0x3e2eb80010026 0x29c09581690a11 0x30c06580cf013e 0x4e12586c70a4a) (w 0x27421f81c70c89 0x4c1f080190c6e 0x173c0058499062e 0xe1c1e6400b8436)))) (q (q (q (w 0x142404b80a70f82 0x1e5a00bc3170046 0xf8428a80650972 0x20841828015002e) (w 0x5e11e8163062e 0xf8431b80210a61 0x5c18b88210026 0x4c12583168027)) (q (w 0x3c37b867d0016 0x173c00180010bae 0x2bc3a1400383a2 0x2e001800f0002) (w 0x1f9401b865700fd 0xc5c00a84991042 0x1c0a5807e8027 0x1e099865f0e5a))) (q (q (w 0x21c0b280090f75 0x1cbc04681008013 0x7443e5806f0132 0x1f0425e872c802b) (w 0xc1400a8009006e 0x19f400980071042 0x4007800b0dee 0xc05f8133047a)) (q (w 0x175c0cc87c307ee 0x1e4c37f85d90116 0x2001c2790003 0x3400040078502) (w 0x2e07d80008013 0x2006c0f90001 0x3a4000400f81da 0x5613e80008027))))) (q (q (q (q (w 0x200bc0e50001 0xa24000401984ce 0x7607b80008037 0x200fc2870001) (w 0x12c0004021850a 0xc602f80008047 0x201ac0670001 0x1cc000403b80e2)) (q (w 0xfe03b8000807b 0x2020c82f0001 0x1664000404386fa 0x12e3af8000808f) (w 0x2029c0df0001 0x6f40004055810a 0x17e214800080af 0x2030c4390001))) (q (q (w 0x25400040658126 0x1a61ef800080cf 0x2035c06d0001 0x284000406d8df6) (w 0xa6014800080df 0x2022c0450001 0x1740004071833a 0xc602880308003)) (q (w 0x1063c680690081 0x7e008801f0075 0x139a01dc6bf0529 0xd2028c1210dca) (w 0x50a012c025004e 0xf42e680c50092 0x4cc003810d0042 0x2600485d8800f)))) (q (q (q (w 0x7c02780490c35 0x17c03680010bae 0xee431c401f8012 0x11c008802183d2) (w 0x7c033805f00da 0x13a008c5d70012 0x1403a80110092 0x175c000802300be)) (q (w 0x175c0cc85d90012 0x14641b3862c8003 0x14bc2a2854f09a2 0x6c02140118a7e) (w 0x5c0098197032a 0x173c0178556803f 0x6420d807104de 0x154c1d9818f032a))) (q (q (w 0x242eb845b00c6 0x2e000800b001a 0x10dc11d831f0065 0xd641cb83c50306) (w 0x106c3b38373036a 0x85c02d81c30776 0x3c038806100aa 0x1ac000803f001a)) (q (w 0x1dcc016802500d2 0x2c2eb80090072 0xec001804c801b 0xdc1fc402383d2) (w 0x173c02884570982 0x8c00c82190c9a 0x34033839d0836 0x3c01f800b00d6)))))) (q (q (q (q (w 0x2400080cf0bae 0x1243c7804a8017 0xee401a400d809e 0xc402b802380ca) (w 0x24006801f0016 0x1732013c5d70002 0x19f2001c0530006 0x115424086ff087e)) (q (w 0x1dcc02c83170242 0x9bc00180110772 0x7c0058031019e 0x175c0008009001a) (w 0x175c00f8023004e 0x400580310012 0x6c35f8042801b 0xbc33e401180e2))) (q (q (w 0x9bc00a86ff0c9a 0x208401b8614802b 0x864326812108ae 0x173c00880150032) (w 0x1dcc02c83170836 0x1ac01c80ff0056 0x175c005800d000a 0x17640048001019e)) (q (w 0xf400182a0800b 0x1c4055805300ce 0x10a001c1330bae 0x10401286bf000e) (w 0x7c018802b00de 0x175c00780170026 0x400181390006 0x6642ec80050012)))) (q (q (w 0x104c2eb841d0bae 0xa40cc40018bae 0x42eb801d0007 0x19c0108042800b) (w 0x17640e8804500c2 0x6642eb8001000a 0x67c00140058bae 0x104c00085d7000a)) (w 0x1f0c2eb841d0bae 0x7ee 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h40 h55 h59 h61 h95 h103 h120 h123 h125 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577049 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1182,(R u123 Z2953 123),Z4140⟩,⟨Z406,Z1532,Z3614,Z406⟩,⟨Z669,Z2064,Z3923,Z669⟩,⟨Z823,Z2367,Z4035,Z823⟩⟩,⟨⟨(R u1 Z103 1),Z1273,Z3087,(R Z4164 u120 120)⟩,⟨Z513,(R (R Z1655 u95 95) u128 128),Z3735,Z513⟩,⟨(R (R Z748 u31 31) u47 47),Z2170,Z3946,(R (R Z748 u31 31) u47 47)⟩,⟨(R u82 Z912 82),Z2537,Z4066,(R u82 Z912 82)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1364 u31 31) u59 59),Z3319,(R u1 Z211 1)⟩,⟨Z588,(R u98 Z1739 98),Z3835,Z588⟩,⟨Z784,Z2262,Z3968,Z784⟩,⟨(R u82 Z1008 82),(R u55 Z2712 55),Z4092,(R u82 Z1008 82)⟩⟩,⟨⟨Z309,(R (R Z1473 u31 31) u61 61),Z3489,Z309⟩,⟨Z647,(R u40 (R u34 Z1918 34) 40),Z3896,Z647⟩,⟨Z806,Z2329,Z4000,Z806⟩,⟨(R u82 Z1103 82),(R u63 (R u55 Z2814 55) 63),(R Z4113 u103 103),(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1211,Z2969,Z4148⟩,⟨(R u65 Z434 65),Z1536,Z3619,(R u65 Z434 65)⟩,⟨Z695,Z2097,(R Z3928 u103 103),Z695⟩,⟨(R u18 (R u1 Z840 1) 18),Z2380,(R Z4046 u120 120),(R u18 (R u1 Z840 1) 18)⟩⟩,⟨⟨(R u65 Z125 65),(R u18 Z1299 18),(R Z3095 u59 59),(R u65 Z125 65)⟩,⟨Z528,(R u34 (R u1 Z1666 1) 34),Z3756,Z528⟩,⟨(R Z771 u95 95),(R (R Z2196 u47 47) u59 59),Z3951,(R Z771 u95 95)⟩,⟨Z940,(R u34 (R u18 Z2557 18) 34),Z4070,Z940⟩⟩,⟨⟨(R u65 Z231 65),Z1400,Z3333,(R u65 Z231 65)⟩,⟨Z615,Z1799,Z3854,Z615⟩,⟨Z788,Z2269,Z3974,Z788⟩,⟨Z1046,(R (R Z2747 u119 119) u125 125),Z4098,Z1046⟩⟩,⟨⟨Z329,(R (R Z1496 u95 95) u125 125),Z3521,Z329⟩,⟨Z652,(R u55 (R u40 Z1961 40) 55),Z3902,Z652⟩,⟨Z810,Z2341,Z4012,Z810⟩,⟨(R u82 Z1113 82),(R u63 (R u55 Z2821 55) 63),Z4122,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1222,(R u127 (R u123 Z3045 123) 127),Z4153⟩,⟨(R u65 Z447 65),Z1541,Z3651,(R u65 Z447 65)⟩,⟨Z716,(R u34 Z2137 34),Z3933,Z716⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R (R Z2482 u104 104) u111 111) u128 128),(R Z4053 u103 103),(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨Z185,(R u82 Z1323 82),(R (R Z3200 u61 61) u64 64),Z185⟩,⟨Z543,(R u98 (R u65 Z1695 65) 98),Z3763,Z543⟩,⟨(R (R Z776 u95 95) u111 111),Z2233,(R Z3957 u120 120),(R (R Z776 u95 95) u111 111)⟩,⟨(R u18 Z971 18),(R u98 (R u82 Z2586 82) 98),(R Z4075 u120 120),(R u18 Z971 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1432,Z3439,(R u65 Z238 65)⟩,⟨Z621,Z1867,Z3866,Z621⟩,⟨Z792,(R (R Z2299 u47 47) u61 61),Z3982,Z792⟩,⟨Z1063,Z2776,(R Z4104 u103 103),Z1063⟩⟩,⟨⟨Z340,Z1503,Z3578,Z340⟩,⟨Z657,(R u55 Z1974 55),Z3908,Z657⟩,⟨Z814,Z2357,Z4021,Z814⟩,⟨(R u82 Z1120 82),(R u55 Z2860 55),(R Z4129 u120 120),(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1235,(R u127 (R u123 Z3056 123) 127),Z4160⟩,⟨Z486,(R (R Z1629 u31 31) u64 64),Z3719,Z486⟩,⟨Z721,(R u98 Z2157 98),Z3940,Z721⟩,⟨(R u82 Z906 82),(R (R (R Z2486 u104 104) u111 111) u128 128),Z4058,(R u82 Z906 82)⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1331 82),(R (R Z3225 u125 125) u128 128),(R Z191 u66 66)⟩,⟨Z556,(R u98 Z1731 98),Z3794,Z556⟩,⟨Z780,Z2254,Z3963,Z780⟩,⟨(R u82 Z997 82),(R u123 Z2635 123),(R Z4080 u103 103),(R u82 Z997 82)⟩⟩,⟨⟨Z300,Z1439,Z3463,Z300⟩,⟨Z632,(R Z1900 u103 103),Z3875,Z632⟩,⟨Z796,(R (R Z2323 u111 111) u125 125),Z3992,Z796⟩,⟨Z1070,(R Z2802 u120 120),(R Z4109 u103 103),Z1070⟩⟩,⟨⟨(R Z401 u104 104),Z1527,Z3593,(R Z401 u104 104)⟩,⟨Z663,(R u40 Z2019 40),Z3918,Z663⟩,⟨Z819,Z2362,Z4029,Z819⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2934 u59 59) u61 61),Z4136,(R (R Z1177 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1190,(R Z2963 u125 125),Z4144⟩,⟨(R u1 Z408 1),Z1533,Z3615,(R u1 Z408 1)⟩,⟨Z674,Z2067,Z3924,Z674⟩,⟨Z824,Z2369,Z4037,Z824⟩⟩,⟨⟨(R u1 Z104 1),Z1280,(R (R Z3092 u59 59) u64 64),Z4167⟩,⟨Z518,(R (R Z1656 u95 95) u128 128),Z3737,Z518⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z2191 u47 47) u59 59),Z3948,(R (R Z749 u31 31) u47 47)⟩,⟨(R u82 Z914 82),Z2538,(R Z4067 u103 103),(R u82 Z914 82)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1366 u31 31) u59 59),Z3321,(R u1 Z212 1)⟩,⟨Z590,(R u98 Z1740 98),Z3837,Z590⟩,⟨Z785,Z2266,(R Z3969 u103 103),Z785⟩,⟨(R u82 Z1009 82),(R u55 Z2713 55),Z4094,(R u82 Z1009 82)⟩⟩,⟨⟨Z320,Z1481,Z3491,Z320⟩,⟨Z648,(R u98 Z1936 98),Z3897,Z648⟩,⟨Z807,Z2332,Z4008,Z807⟩,⟨(R u82 Z1107 82),(R u63 (R u55 Z2815 55) 63),Z4115,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1213,Z2998,Z4149⟩,⟨(R u65 Z440 65),Z1538,Z3620,(R u65 Z440 65)⟩,⟨Z701,Z2112,Z3929,Z701⟩,⟨(R u82 (R u65 Z859 65) 82),Z2435,Z4048,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u65 Z126 65),(R u18 Z1305 18),(R (R Z3096 u59 59) u64 64),(R u65 Z126 65)⟩,⟨Z531,(R u34 (R u1 Z1669 1) 34),Z3758,Z531⟩,⟨(R (R Z773 u95 95) u111 111),Z2223,Z3952,(R (R Z773 u95 95) u111 111)⟩,⟨Z950,(R u34 (R u18 Z2560 18) 34),Z4072,Z950⟩⟩,⟨⟨(R u65 Z232 65),Z1401,Z3337,(R u65 Z232 65)⟩,⟨Z616,(R u40 (R u34 Z1800 34) 40),Z3858,Z616⟩,⟨Z789,Z2273,(R Z3977 u120 120),Z789⟩,⟨Z1051,(R (R Z2748 u119 119) u125 125),Z4100,Z1051⟩⟩,⟨⟨Z331,(R (R Z1497 u95 95) u125 125),Z3572,Z331⟩,⟨Z653,(R u55 (R u40 Z1964 40) 55),Z3903,Z653⟩,⟨Z811,Z2343,Z4014,Z811⟩,⟨(R u82 Z1114 82),(R u63 (R u55 Z2823 55) 63),Z4124,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1225,(R u127 (R u123 Z3049 123) 127),(R Z4154 u120 120)⟩,⟨(R u65 Z449 65),Z1542,Z3670,(R u65 Z449 65)⟩,⟨Z718,(R u98 Z2145 98),Z3934,Z718⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2483 u104 104) u111 111),Z4054,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨Z186,(R u82 Z1325 82),(R (R Z3201 u61 61) u64 64),Z186⟩,⟨Z545,(R u34 Z1719 34),Z3764,Z545⟩,⟨Z777,Z2240,Z3959,Z777⟩,⟨(R u18 Z972 18),(R u98 (R u82 Z2587 82) 98),Z4077,(R u18 Z972 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1433,Z3456,(R u65 Z239 65)⟩,⟨Z622,Z1875,Z3868,Z622⟩,⟨Z793,(R (R Z2302 u47 47) u61 61),Z3984,Z793⟩,⟨Z1064,Z2787,(R Z4105 u103 103),Z1064⟩⟩,⟨⟨Z343,Z1504,Z3579,Z343⟩,⟨Z658,(R u55 Z1977 55),Z3909,Z658⟩,⟨Z815,Z2358,(R Z4022 u103 103),Z815⟩,⟨Z1129,(R u55 (R u40 Z2865 40) 55),Z4131,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1248,(R u127 (R u123 Z3061 123) 127),Z4161⟩,⟨(R Z509 u66 66),(R (R Z1630 u31 31) u64 64),Z3722,(R Z509 u66 66)⟩,⟨Z724,(R u98 Z2160 98),Z3942,Z724⟩,⟨(R u82 Z907 82),(R (R Z2487 u104 104) u128 128),(R Z4061 u120 120),(R u82 Z907 82)⟩⟩,⟨⟨(R u1 Z195 1),(R u82 Z1332 82),(R (R Z3226 u125 125) u128 128),(R u1 Z195 1)⟩,⟨Z562,(R u98 Z1735 98),Z3799,Z562⟩,⟨Z781,Z2255,Z3964,Z781⟩,⟨(R u82 Z998 82),(R Z2643 u119 119),Z4084,(R u82 Z998 82)⟩⟩,⟨⟨Z302,Z1444,Z3465,Z302⟩,⟨Z634,(R Z1901 u103 103),Z3879,Z634⟩,⟨Z797,(R (R Z2325 u111 111) u125 125),(R Z3993 u103 103),Z797⟩,⟨(R u18 Z1081 18),(R Z2805 u120 120),(R (R Z4110 u103 103) u120 120),(R u18 Z1081 18)⟩⟩,⟨⟨(R Z403 u104 104),Z1528,Z3595,(R Z403 u104 104)⟩,⟨Z664,(R u40 Z2020 40),Z3919,Z664⟩,⟨Z820,Z2363,(R Z4030 u120 120),Z820⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2935 u59 59) u61 61),(R Z4137 u120 120),(R (R Z1179 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1202,Z2965,(R Z4145 u120 120)⟩,⟨(R u1 Z411 1),Z1534,Z3616,(R u1 Z411 1)⟩,⟨Z675,Z2076,Z3925,Z675⟩,⟨(R u18 (R u1 Z833 1) 18),Z2370,(R Z4038 u103 103),(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u65 Z115 65),Z1283,(R (R Z3093 u59 59) u64 64),(R u65 Z115 65)⟩,⟨Z519,(R (R Z1657 u95 95) u128 128),Z3739,Z519⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z2193 u47 47) u59 59),(R Z3949 u103 103),(R (R Z750 u31 31) u47 47)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2539,Z4068,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1367 u31 31) u59 59),Z3325,(R u65 Z221 65)⟩,⟨Z612,(R u98 (R Z1745 u66 66) 98),Z3840,Z612⟩,⟨Z786,Z2267,Z3971,Z786⟩,⟨(R u82 Z1010 82),Z2732,(R Z4095 u120 120),(R u82 Z1010 82)⟩⟩,⟨⟨Z323,Z1490,Z3500,Z323⟩,⟨Z650,(R u98 Z1937 98),Z3899,Z650⟩,⟨Z808,Z2333,(R Z4009 u120 120),Z808⟩,⟨(R u82 Z1108 82),(R u63 (R u55 Z2817 55) 63),Z4118,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1214,Z3013,Z4150⟩,⟨(R u65 Z443 65),Z1539,Z3632,(R u65 Z443 65)⟩,⟨Z703,Z2114,Z3930,Z703⟩,⟨(R u82 (R u65 Z862 65) 82),Z2448,Z4050,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1316 82),Z3177,(R u65 Z127 65)⟩,⟨Z532,(R u98 (R u65 Z1692 65) 98),Z3760,Z532⟩,⟨(R (R Z774 u95 95) u111 111),Z2229,Z3954,(R (R Z774 u95 95) u111 111)⟩,⟨Z962,(R u34 (R u18 Z2561 18) 34),Z4073,Z962⟩⟩,⟨⟨(R u65 Z233 65),Z1404,Z3339,(R u65 Z233 65)⟩,⟨Z617,(R u40 (R u34 Z1810 34) 40),Z3860,Z617⟩,⟨Z790,Z2276,Z3979,Z790⟩,⟨Z1053,(R (R Z2750 u119 119) u125 125),Z4102,Z1053⟩⟩,⟨⟨Z332,(R (R Z1499 u95 95) u125 125),Z3574,Z332⟩,⟨Z654,(R u55 (R u40 Z1968 40) 55),Z3905,Z654⟩,⟨Z812,Z2345,Z4016,Z812⟩,⟨(R u82 Z1115 82),(R u63 (R u55 Z2824 55) 63),Z4126,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z1231 u120 120),(R u127 (R u123 Z3050 123) 127),Z4156⟩,⟨(R u65 Z450 65),Z1552,Z3716,(R u65 Z450 65)⟩,⟨Z719,(R u98 Z2148 98),(R Z3936 u120 120),Z719⟩,⟨(R u82 Z902 82),(R (R Z2484 u111 111) u128 128),Z4055,(R u82 Z902 82)⟩⟩,⟨⟨Z187,(R u82 Z1328 82),Z3223,Z187⟩,⟨Z550,(R u34 (R Z1729 u2 2) 34),Z3773,Z550⟩,⟨Z778,Z2242,Z3960,Z778⟩,⟨(R u18 Z982 18),Z2594,Z4078,(R u18 Z982 18)⟩⟩,⟨⟨(R Z296 u66 66),Z1437,Z3460,(R Z296 u66 66)⟩,⟨Z628,Z1886,Z3873,Z628⟩,⟨Z794,Z2309,Z3986,Z794⟩,⟨Z1065,Z2788,(R Z4107 u103 103),Z1065⟩⟩,⟨⟨(R Z348 u103 103),Z1510,Z3589,(R Z348 u103 103)⟩,⟨Z659,(R u40 Z2013 40),Z3911,Z659⟩,⟨Z816,Z2359,Z4025,Z816⟩,⟨Z1158,(R u55 (R u40 Z2869 40) 55),Z4132,Z1158⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1267,(R u127 (R u123 Z3062 123) 127),(R Z4162 u120 120)⟩,⟨(R Z510 u66 66),(R (R Z1631 u31 31) u64 64),Z3724,(R Z510 u66 66)⟩,⟨(R Z746 u47 47),(R u98 Z2161 98),Z3943,(R Z746 u47 47)⟩,⟨(R u82 Z909 82),Z2488,Z4063,(R u82 Z909 82)⟩⟩,⟨⟨(R u1 Z205 1),Z1341,(R (R Z3227 u125 125) u128 128),(R u1 Z205 1)⟩,⟨Z565,(R u98 Z1736 98),Z3816,Z565⟩,⟨Z782,Z2256,Z3965,Z782⟩,⟨(R u82 Z999 82),Z2670,Z4086,(R u82 Z999 82)⟩⟩,⟨⟨Z305,(R (R Z1469 u31 31) u61 61),Z3467,Z305⟩,⟨Z645,Z1905,Z3881,Z645⟩,⟨Z804,(R (R Z2326 u111 111) u125 125),(R Z3994 u103 103),Z804⟩,⟨(R u18 Z1083 18),(R u63 (R u55 Z2808 55) 63),(R Z4111 u103 103),(R u18 Z1083 18)⟩⟩,⟨⟨(R Z404 u104 104),Z1529,Z3596,(R Z404 u104 104)⟩,⟨Z665,(R u40 Z2021 40),Z3921,Z665⟩,⟨Z821,Z2364,Z4033,Z821⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2938 u59 59) u61 61),Z4138,(R (R Z1180 u95 95) u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1210,Z2966,(R Z4146 u120 120)⟩,⟨(R u1 Z417 1),Z1535,Z3618,(R u1 Z417 1)⟩,⟨Z694,Z2080,Z3927,Z694⟩,⟨(R u18 (R u1 Z836 1) 18),Z2371,Z4041,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R u65 Z117 65),Z1285,(R (R Z3094 u59 59) u64 64),(R u65 Z117 65)⟩,⟨Z522,(R u34 (R u1 Z1663 1) 34),Z3741,Z522⟩,⟨Z752,(R (R Z2195 u47 47) u59 59),Z3950,Z752⟩,⟨Z917,(R u34 (R u18 Z2551 18) 34),Z4069,Z917⟩⟩,⟨⟨(R u65 Z225 65),Z1394,Z3327,(R u65 Z225 65)⟩,⟨Z614,Z1769,Z3841,Z614⟩,⟨Z787,Z2268,Z3972,Z787⟩,⟨Z1023,Z2733,(R Z4096 u120 120),Z1023⟩⟩,⟨⟨Z328,(R (R Z1495 u95 95) u125 125),Z3505,Z328⟩,⟨Z651,(R u98 Z1948 98),Z3901,Z651⟩,⟨Z809,Z2339,(R Z4010 u120 120),Z809⟩,⟨(R u82 Z1109 82),(R u63 (R u55 Z2820 55) 63),(R Z4120 u120 120),(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1216,Z3015,Z4152⟩,⟨(R u65 Z446 65),Z1540,Z3639,(R u65 Z446 65)⟩,⟨Z713,(R u34 Z2131 34),Z3931,Z713⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2458 u47 47) u64 64),Z4052,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1319 82),(R (R Z3199 u61 61) u64 64),(R u65 Z128 65)⟩,⟨Z539,(R u98 (R u65 Z1694 65) 98),Z3762,Z539⟩,⟨(R (R Z775 u95 95) u111 111),Z2230,Z3956,(R (R Z775 u95 95) u111 111)⟩,⟨Z967,(R u98 (R u82 Z2577 82) 98),Z4074,Z967⟩⟩,⟨⟨(R u65 Z237 65),Z1413,Z3385,(R u65 Z237 65)⟩,⟨Z618,(R u98 Z1840 98),Z3861,Z618⟩,⟨Z791,(R (R Z2297 u47 47) u61 61),Z3980,Z791⟩,⟨Z1058,(R (R Z2752 u119 119) u125 125),(R Z4103 u103 103),Z1058⟩⟩,⟨⟨Z334,Z1500,Z3575,Z334⟩,⟨Z656,(R u55 Z1970 55),(R Z3906 u103 103),Z656⟩,⟨Z813,Z2356,Z4019,Z813⟩,⟨(R u82 Z1119 82),(R u63 (R u55 Z2826 55) 63),Z4128,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨Z88,(R Z1234 u120 120),(R u127 (R u123 Z3055 123) 127),(R Z4158 u120 120)⟩,⟨(R u65 Z452 65),(R (R Z1628 u31 31) u64 64),Z3718,(R u65 Z452 65)⟩,⟨Z720,(R u98 Z2154 98),Z3938,Z720⟩,⟨(R u82 Z903 82),(R (R (R Z2485 u104 104) u111 111) u128 128),Z4056,(R u82 Z903 82)⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1329 82),(R (R Z3224 u125 125) u128 128),(R Z190 u66 66)⟩,⟨Z551,(R u98 Z1730 98),Z3774,Z551⟩,⟨Z779,Z2250,Z3962,Z779⟩,⟨(R u18 Z983 18),Z2604,(R Z4079 u103 103),(R u18 Z983 18)⟩⟩,⟨⟨(R Z298 u66 66),Z1438,Z3462,(R Z298 u66 66)⟩,⟨Z630,Z1898,Z3874,Z630⟩,⟨Z795,Z2311,Z3988,Z795⟩,⟨Z1069,(R Z2800 u120 120),(R Z4108 u103 103),Z1069⟩⟩,⟨⟨Z400,Z1516,Z3591,Z400⟩,⟨Z660,(R u40 Z2016 40),(R Z3914 u120 120),Z660⟩,⟨Z818,Z2361,Z4028,Z818⟩,⟨Z1167,Z2912,Z4134,Z1167⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1268,Z3071,(R Z4163 u120 120)⟩,⟨Z512,(R (R Z1654 u95 95) u128 128),Z3733,Z512⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z2163 98),Z3945,(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z910 82),Z2511,Z4064,(R u82 Z910 82)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z1363 u31 31) u59 59),Z3317,(R u1 Z207 1)⟩,⟨Z584,(R u98 Z1737 98),Z3833,Z584⟩,⟨Z783,Z2261,Z3966,Z783⟩,⟨(R u82 Z1007 82),Z2700,Z4090,(R u82 Z1007 82)⟩⟩,⟨⟨Z308,(R (R Z1470 u31 31) u61 61),Z3488,Z308⟩,⟨Z646,(R u40 (R u34 Z1916 34) 40),Z3895,Z646⟩,⟨Z805,(R (R Z2328 u111 111) u125 125),Z3998,Z805⟩,⟨(R u18 Z1087 18),(R u63 (R u55 Z2811 55) 63),(R Z4112 u103 103),(R u18 Z1087 18)⟩⟩,⟨⟨(R Z405 u104 104),Z1530,Z3613,(R Z405 u104 104)⟩,⟨Z666,(R u40 Z2031 40),Z3922,Z666⟩,⟨Z822,Z2365,Z4034,Z822⟩,⟨(R (R Z1181 u95 95) u119 119),(R u123 Z2940 123),Z4139,(R (R Z1181 u95 95) u119 119)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
