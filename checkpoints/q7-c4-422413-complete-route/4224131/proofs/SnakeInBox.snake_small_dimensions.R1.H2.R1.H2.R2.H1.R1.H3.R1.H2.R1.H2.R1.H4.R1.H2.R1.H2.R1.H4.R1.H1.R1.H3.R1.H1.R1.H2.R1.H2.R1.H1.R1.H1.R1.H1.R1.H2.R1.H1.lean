import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2551980 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 113260301500446) (lf 141838208024582) (lf 141838208024582)) (lf 1351139265865949226) (lf 1089990970954113170) (lf 2040039)) (node (node (lf 14161240211) (lf 128657222615126) (lf 14161240211) (lf 14161240211)) (lf 12685058197) (lf 51133398278171) (lf 3326211)) (node (lf 32437673615379) (lf 33539064504349) (lf 15101296856) (lf 3211591)) (node (lf 1482921) (lf 120410416455883) (lf 68727060930605) (lf 3359091))) (node (node (node (lf 891803995751956615) (lf 128654538260526) (lf 891803995751956615) (lf 891803995751956615)) (lf 97318524477583) (lf 1761367) (lf 13872528070710125199416)) (node (node (lf 30238247673863) (lf 136354475212896) (lf 30238247673863) (lf 30238247673863)) (lf 12416639127) (lf 1810525) (lf 3440927)) (node (lf 120409073885339) (lf 4228341815) (lf 57731273252903) (lf 3424599)) (node (lf 127005875364007) (lf 761933) (lf 70926084186217) (lf 3506553))) (node (node (node (lf 13624500363) (lf 1523770) (lf 13624500363) (lf 13624500363)) (lf 63225878454323) (lf 118211661586583) (lf 14020102025498824900668)) (node (lf 118208171548823) (lf 101717107974297) (lf 139103322218715) (lf 3359023)) (node (lf 103914654638235) (lf 56630151012359) (lf 66528037642281) (lf 3490145)) (node (lf 12416589993) (lf 113813011087502) (lf 1666395641519685682) (lf 3539327))) (node (node (node (lf 1204243) (lf 1917034) (lf 1204243) (lf 1204243)) (lf 1482805) (lf 119311441764505) (lf 778303)) (node (lf 101715631349909) (lf 11584834534455804051498) (lf 9298167940976408625308) (lf 3359035)) (node (lf 87421577519247) (lf 1035945575462789254) (lf 1630362445917470762) (lf 3359083)) (node (lf 129204361732267) (lf 50033618214931) (lf 68727329415221) (lf 100066027552796)))) (node (node (node (node (lf 9799024774) (lf 126454441230366) (lf 9799024774) (lf 9799024774)) (lf 12685025453) (lf 7852466261) (lf 1990871)) (node (node (lf 15944596496403) (lf 138552827412566) (lf 15944596496403) (lf 15944596496403)) (lf 31339772796951) (lf 12765570287955624935450) (lf 3482023)) (node (lf 50031738740763) (lf 68723570860061) (lf 15101264032) (lf 3244363)) (node (lf 30239724216359) (lf 129207314800843) (lf 139104396091627) (lf 3506547))) (node (node (node (lf 2885902347) (lf 102266795671606) (lf 2885902347) (lf 2885902347)) (lf 96768768688270) (lf 48934106488855) (lf 16712114393)) (node (node (lf 47830836371475) (lf 133056342933606) (lf 47830836371475) (lf 47830836371475)) (lf 12282290327) (lf 53332555816989) (lf 3178789)) (node (lf 120407194820747) (lf 4228309023) (lf 1612345298024710182) (lf 3359067)) (node (lf 1035927981531660455) (lf 15906480331) (lf 132507057856689) (lf 3375485))) (node (node (node (lf 112161729912970) (lf 123157785346106) (lf 112161729912970) (lf 112161729912970)) (lf 63225878437907) (lf 1777753) (lf 139104664527069)) (node (lf 118208171532435) (lf 136901614297241) (lf 139103053766861) (lf 3506479)) (node (lf 121508719730837) (lf 118211393167559) (lf 132506789404873) (lf 3309923)) (node (lf 1400875) (lf 794703) (lf 16443662515) (lf 100065759117336))) (node (node (node (lf 5570224147) (lf 2064508) (lf 5570224147) (lf 5570224147)) (lf 4094107701) (lf 136903762043081) (lf 8658067553)) (node (lf 7969822190145161576596) (lf 11584834533905444192282) (lf 6510338079) (lf 3506491)) (node (lf 87971601760398) (lf 15638143177) (lf 130307900137643) (lf 3506539)) (node (lf 129205167055019) (lf 12470512453668838203410) (lf 13724936103172250435636) (lf 117658213859356)))) (node (node (node (node (lf 4764917767) (lf 136350046027806) (lf 4764917767) (lf 4764917767)) (lf 8707709976289488486540) (lf 14832804051) (lf 1761463)) (node (node (lf 810733705035423890) (lf 131956025983066) (lf 810733705035423890) (lf 810733705035423890)) (lf 34638307581975) (lf 121510733439131) (lf 3277079)) (node (lf 87421711769747) (lf 103916399599773) (lf 194620672491619) (lf 3457359)) (node (lf 56628540203047) (lf 1053962173398221003) (lf 139104127639725) (lf 3277173))) (node (node (node (lf 10403029131) (lf 119858981978166) (lf 10403029131) (lf 10403029131)) (lf 132503030849705) (lf 12617996333166656798742) (lf 16711884985)) (node (node (lf 47832447049751) (lf 133056611369066) (lf 47832447049751) (lf 47832447049751)) (lf 66524279136309) (lf 68725987057749) (lf 3309861)) (node (lf 6862900449933387776138) (lf 21743960140) (lf 15504007335) (lf 3490139)) (node (lf 1384489) (lf 1695823) (lf 16175169712) (lf 3473789))) (node (node (node (lf 113811198697611) (lf 133053390143546) (lf 113811198697611) (lf 113811198697611)) (lf 102816485367955) (lf 53332287348761) (lf 139104597410012)) (node (lf 7895918115861830975622) (lf 1116994424628740264) (lf 123709890928797) (lf 3326259)) (node (lf 1288081172555055126) (lf 118210990497927) (lf 132506789159081) (lf 3457383)) (node (lf 32438747488267) (lf 925773) (lf 16309182643) (lf 117657945423896))) (node (node (node (lf 10134659219) (lf 126457662455886) (lf 10134659219) (lf 10134659219)) (lf 7852171285) (lf 136903762026649) (lf 3162371)) (node (lf 1269787) (lf 102816351084699) (lf 6376054863) (lf 3350935)) (node (lf 123705863954585) (lf 58829979623499) (lf 129207784521898) (lf 3309933)) (node (lf 1053944579064430763) (lf 120410819158163) (lf 134706483601589) (lf 128653330300956)))) (node (node (node (node (lf 13355835527) (lf 113261375242286) (lf 13355835527) (lf 13355835527)) (lf 166030416928806) (lf 14564368533) (lf 66528306077753)) (node (node (lf 1237015) (lf 126458870415456) (lf 1237015) (lf 1237015)) (lf 11437260579116744491030) (lf 990912328639266970) (lf 3391773)) (node (lf 102814874558611) (lf 139100905906333) (lf 16242262243) (lf 3293523)) (node (lf 100617059377319) (lf 1053962173398212746) (lf 1080994218401956012) (lf 3375481))) (node (node (node (lf 11476787339) (lf 131953610063926) (lf 11476787339) (lf 11476787339)) (lf 131953275011240) (lf 14564384967) (lf 2072701)) (node (node (lf 100615582834835) (lf 136355548954736) (lf 100615582834835) (lf 100615582834835)) (lf 66524279119897) (lf 105180088500219139439820828) (lf 3195179)) (node (lf 1286173) (lf 14228750536) (lf 1908841) (lf 3318163)) (node (lf 860201) (lf 13893189830) (lf 64329148424243) (lf 3408255))) (node (node (node (lf 113811198828687) (lf 1753174) (lf 113811198828687) (lf 113811198828687)) (lf 133603213598867) (lf 66526426865689) (lf 1139544861982818492)) (node (lf 48929945346069) (lf 1531963) (lf 139103053717661) (lf 3473719)) (node (lf 10551960982613777399830) (lf 127008023044231) (lf 1925227) (lf 3211625)) (node (lf 10994520702001000833034) (lf 50033618231379) (lf 68727597867123) (lf 128653061865496))) (node (node (node (lf 10403111059) (lf 138552290541646) (lf 10403111059) (lf 10403111059)) (lf 16443154611) (lf 136903761928345) (lf 3227907)) (node (lf 50029725442067) (lf 103366643761306) (lf 6510338141) (lf 3227973)) (node (lf 123156108132504) (lf 58829174300683) (lf 62129722712109) (lf 3408241)) (node (lf 1417261) (lf 1089990970954121427) (lf 1117027414004367540) (lf 95668115193886))))) (node (node (node (node (node (lf 1138823) (lf 117658348077086) (lf 1138823) (lf 1138823)) (lf 11879686315) (lf 1744981) (lf 2040023)) (node (node (lf 14161436819) (lf 131955757547606) (lf 14161436819) (lf 14161436819)) (lf 16443220149) (lf 50033349713947) (lf 3350935)) (node (lf 50029859659795) (lf 68723570860085) (lf 123709823844512) (lf 3260743)) (node (lf 1482925) (lf 129206509478091) (lf 13429788193594314408012) (lf 3391859))) (node (node (node (lf 204807) (lf 133052584837166) (lf 204807) (lf 204807)) (lf 96218744414351) (lf 52232775721043) (lf 13872528070710125068344)) (node (node (lf 47830433718279) (lf 138553498501216) (lf 47830433718279) (lf 47830433718279)) (lf 100617327796375) (lf 53332555817045) (lf 3473695)) (node (lf 102815008776339) (lf 4228341807) (lf 1612345848116297798) (lf 3473751)) (node (lf 127005338427527) (lf 893005) (lf 7584194665) (lf 3539321))) (node (node (node (lf 7453250302387237781643) (lf 113262180548666) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 32439284424723) (lf 14430134423) (lf 14020102025498824769596)) (node (lf 100615582834823) (lf 136901614297269) (lf 123709890977949) (lf 3408175)) (node (lf 121506840682651) (lf 56630687883271) (lf 1621357445551800360) (lf 3514795)) (node (lf 15637815465) (lf 6510207053) (lf 1666395090623021106) (lf 85772107743256))) (node (node (node (lf 3422724115) (lf 1966192) (lf 3422724115) (lf 3422724115)) (lf 3825639475) (lf 123709622509769) (lf 210015311609918)) (node (lf 119309428072601) (lf 11584834534455804051482) (lf 6510338139) (lf 3391803)) (node (lf 720663361889681550) (lf 1035945575865442438) (lf 1630362445917274154) (lf 3391851)) (node (lf 102815948431499) (lf 63227757748243) (lf 68727597867093) (lf 102265050841116)))) (node (node (node (node (lf 1105927) (lf 128653464518686) (lf 1105927) (lf 1105927)) (lf 11879686285) (lf 7852499029) (lf 1990839)) (node (node (lf 46731190542357) (lf 123159932829786) (lf 46731190542357) (lf 46731190542357)) (lf 34638441930791) (lf 12765561280206010400794) (lf 3514795)) (node (lf 50031738707987) (lf 11658900734477227950124) (lf 123709823844512) (lf 3342667)) (node (lf 56628003282983) (lf 120410416439435) (lf 132507057873101) (lf 3178869))) (node (node (node (lf 5033385995) (lf 1490998) (lf 5033385995) (lf 5033385995)) (lf 96768768655502) (lf 47834326425623) (lf 16712114361)) (node (node (lf 47832446984211) (lf 136354877866086) (lf 47832446984211) (lf 47832446984211)) (lf 828762948696850582) (lf 68725718605909) (lf 3195173)) (node (lf 120409073901723) (lf 4228243487) (lf 15638257831) (lf 3391835)) (node (lf 1035923583082487942) (lf 13758980237) (lf 16175169768) (lf 3391869))) (node (node (node (lf 112161730035853) (lf 126456320278586) (lf 112161730035853) (lf 112161730035853)) (lf 11289668611578937106450) (lf 53332287348821) (lf 139104664527037)) (node (lf 100615985488007) (lf 136901614280857) (lf 121510733389981) (lf 3522863)) (node (lf 8117414155484147122316) (lf 127007486189767) (lf 132506789404841) (lf 3359079)) (node (lf 32438747504683) (lf 925775) (lf 134706483716275) (lf 102264782405656))) (node (node (node (lf 3422773267) (lf 117661569302606) (lf 3422773267) (lf 3422773267)) (lf 3825639445) (lf 119311441666201) (lf 8658034801)) (node (lf 972878684850667668) (lf 103916399648939) (lf 6376087639) (lf 3522875)) (node (lf 87421510402190) (lf 127557845983430) (lf 129758144512202) (lf 3539307)) (node (lf 129204361715851) (lf 120410953392339) (lf 139104933028083) (lf 119857237147676)))) (node (node (node (node (lf 4765048839) (lf 138549069316126) (lf 4765048839) (lf 4765048839)) (lf 1433647) (lf 16443416787) (lf 1117025763931635894)) (node (node (lf 954862087250813074) (lf 133055537627226) (lf 954862087250813074) (lf 954862087250813074)) (lf 11437260579666835947558) (lf 121510733373595) (lf 3375385)) (node (lf 87421711769739) (lf 139100906021037) (lf 133606435250403) (lf 3490127)) (node (lf 56628003266567) (lf 981897982156300426) (lf 139104396091597) (lf 3309941))) (node (node (node (lf 11476770955) (lf 123157516910646) (lf 11476770955) (lf 11476770955)) (lf 97318457409704) (lf 12617996332616565440534) (lf 136905641238745)) (node (node (lf 47832446984199) (lf 136355146301546) (lf 47832446984199) (lf 47832446984199)) (lf 31339772715033) (lf 68725987057741) (lf 3326245)) (node (lf 8043492070650799079562) (lf 1679561) (lf 127008828350631) (lf 3539291)) (node (lf 3825541159) (lf 5302214727) (lf 16175136944) (lf 3539325))) (node (node (node (lf 96217938911367) (lf 136351925076026) (lf 96217938911367) (lf 96217938911367)) (lf 133603213615283) (lf 66526426882073) (lf 139104597409980)) (node (lf 7896026202252887867526) (lf 1116994424628740248) (lf 139103322218701) (lf 3359031)) (node (lf 10551960982613777399830) (lf 127008023109831) (lf 136904835670185) (lf 3506535)) (node (lf 58827831894059) (lf 925793) (lf 133605898215603) (lf 119856968712216))) (node (node (node (lf 10403094675) (lf 128656685744206) (lf 10403094675) (lf 10403094675)) (lf 12416622771) (lf 136904298930377) (lf 3187075)) (node (lf 32437673631771) (lf 846779546229620890) (lf 6376054815) (lf 3547567)) (node (lf 123705863938201) (lf 58829040082955) (lf 1941613) (lf 3342701)) (node (lf 1053937981860438154) (lf 133605361377491) (lf 139104933028053) (lf 133051376877596)))) (node (node (node (node (lf 11208417415) (lf 117659421818926) (lf 11208417415) (lf 11208417415)) (lf 1360121175480811558) (lf 16443482325) (lf 66528305946681)) (node (node (lf 30238247673875) (lf 128657893703776) (lf 30238247673875) (lf 30238247673875)) (lf 101717107957927) (lf 120960977617050) (lf 3522845)) (node (lf 120407060603027) (lf 851282596235411612) (lf 1892455) (lf 3375445)) (node (lf 96218610196615) (lf 1679437) (lf 1135037413930401964) (lf 3408249))) (node (node (node (lf 13624270987) (lf 133053121708086) (lf 13624270987) (lf 13624270987)) (lf 1466419) (lf 119311441649815) (lf 68727329366109)) (node (node (lf 118207768879251) (lf 138554706460786) (lf 118207768879251) (lf 118207768879251)) (lf 66524279021593) (lf 105181121517887267174711324) (lf 3244331)) (node (lf 1279072873654468628) (lf 1630279) (lf 66528037642343) (lf 3375457)) (node (lf 11879653543) (lf 113813011087502) (lf 63228563054643) (lf 3441023))) (node (node (node (lf 783713206178758790) (lf 1785946) (lf 783713206178758790) (lf 783713206178758790)) (lf 1089973376620331187) (lf 66526963769369) (lf 1139544861982818492)) (node (lf 48932092846103) (lf 33539064487963) (lf 139103053652125) (lf 3506487)) (node (lf 88521357615255) (lf 1035945575865450695) (lf 59930565173323) (lf 3260777)) (node (lf 10994736874783114616842) (lf 63227757764691) (lf 66528306159701) (lf 136349643374616))) (node (node (node (lf 12013723795) (lf 119861129461846) (lf 12013723795) (lf 12013723795)) (lf 12685090997) (lf 9150593986187843240136) (lf 3260675)) (node (lf 32437539397643) (lf 846779546229620890) (lf 8657838169) (lf 3293509)) (node (lf 123156108116120) (lf 58829979607051) (lf 68726792478797) (lf 3441009)) (node (lf 4094009387) (lf 981902380739747986) (lf 1135041812513849524) (lf 100066161770526))))) (node (node (node (node (node (lf 1204359) (lf 119857371365406) (lf 1204359) (lf 1204359)) (lf 12684992683) (lf 6241820755) (lf 2039991)) (node (node (lf 7748434236364146507923) (lf 133055269191766) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16443154581) (lf 12765570287955625001034) (lf 3416479)) (node (lf 32437673615371) (lf 33539064438813) (lf 123709823844512) (lf 3342663)) (node (lf 12081004712) (lf 129207314784459) (lf 13429734148749316948012) (lf 3424627))) (node (node (node (lf 335897) (lf 136351119769646) (lf 335897) (lf 335897)) (lf 792729753094504590) (lf 48934106587207) (lf 13872528070709319761976)) (node (node (lf 47832447000599) (lf 128658296356966) (lf 47832447000599) (lf 47832447000599)) (lf 12282388647) (lf 53332555817037) (lf 3490079)) (node (lf 120407194820755) (lf 4228341791) (lf 1612345848116297766) (lf 3490135)) (node (lf 127005875298439) (lf 7315628109) (lf 8657969261) (lf 3187075))) (node (node (node (lf 94568470126730) (lf 117660227125306) (lf 94568470126730) (lf 94568470126730)) (lf 63225878470707) (lf 14430036119) (lf 14020102025498287898684)) (node (lf 118207768879239) (lf 101717107875993) (lf 139103053766869) (lf 3440943)) (node (lf 121506840682645) (lf 1468220762757849094) (lf 1621361844068098088) (lf 3539297)) (node (lf 15637881001) (lf 647245) (lf 16443662563) (lf 86871619387416))) (node (node (node (lf 1812127763) (lf 1982578) (lf 1812127763) (lf 1812127763)) (lf 4094074931) (lf 136904298930391) (lf 8658067577)) (node (lf 828750302635278484) (lf 11584834534455803985946) (lf 6510338135) (lf 3440955)) (node (lf 87971601793174) (lf 14564270279) (lf 1630361895557480490) (lf 3441003)) (node (lf 129205167038635) (lf 63228026183699) (lf 68727597867061) (lf 1277980)))) (node (node (node (node (lf 581639) (lf 131951999451166) (lf 581639) (lf 581639)) (lf 15906250925) (lf 102762974726248130400632852) (lf 1892567)) (node (node (lf 99516071190675) (lf 126458467762266) (lf 99516071190675) (lf 99516071190675)) (lf 34638307680295) (lf 12765570287405265141786) (lf 3547567)) (node (lf 50031738707979) (lf 103916399665309) (lf 1859683) (lf 3408207)) (node (lf 56628540153895) (lf 129206509461643) (lf 132507057873069) (lf 3195253))) (node (node (node (lf 5033517067) (lf 113261912113206) (lf 5033517067) (lf 5033517067)) (lf 96218677297294) (lf 12617996333166656897094) (lf 16712016089)) (node (node (lf 30238650327047) (lf 138553901154406) (lf 30238650327047) (lf 30238650327047)) (lf 1515577) (lf 68725718605901) (lf 3227941)) (node (lf 120409073868947) (lf 11732412989545260630046) (lf 128108608413863) (lf 3440987)) (node (lf 1035927981128999046) (lf 15906611405) (lf 132506990739632) (lf 3416479))) (node (node (node (lf 96217938911371) (lf 128655343566906) (lf 96217938911371) (lf 96217938911371)) (lf 102816619602099) (lf 66526426882133) (lf 139104664395965)) (node (lf 118208171532423) (lf 136901614182553) (lf 139103053766813) (lf 3277107)) (node (lf 1302559) (lf 113812943986823) (lf 136905372803273) (lf 3408231)) (node (lf 58827026571307) (lf 7584096333) (lf 16309313747) (lf 1245208))) (node (node (node (lf 5570256915) (lf 119860592590926) (lf 5570256915) (lf 5570256915)) (lf 7852204085) (lf 136904298930389) (lf 8658034785)) (node (lf 972878685320454294) (lf 103916399648923) (lf 6376087631) (lf 3244349)) (node (lf 88521357631641) (lf 1663051) (lf 129758144512170) (lf 3178861)) (node (lf 129205167022219) (lf 118211795902611) (lf 139104664576213) (lf 123155772080156)))) (node (node (node (node (lf 10134610055) (lf 102266258800686) (lf 10134610055) (lf 10134610055)) (lf 1360121175480811558) (lf 14832836821) (lf 2039929)) (node (node (lf 954862087519248530) (lf 136354072559706) (lf 954862087519248530) (lf 954862087519248530)) (lf 11437260579666835947542) (lf 120410684874907) (lf 3522841)) (node (lf 102815008792731) (lf 139100906021021) (lf 15705358563) (lf 3211601)) (node (lf 56628540137479) (lf 1053955576194228362) (lf 139104396091565) (lf 3342709))) (node (node (node (lf 13624254603) (lf 126456051843126) (lf 13624254603) (lf 13624254603)) (lf 131953275027628) (lf 119311441748167) (lf 136905641238713)) (node (node (lf 84023517438318590189256710) (lf 138554169589866) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 66524279136297) (lf 68725987057693) (lf 3309863)) (node (lf 8043618171440365453450) (lf 1745097) (lf 15503777959) (lf 3244381)) (node (lf 7046766631) (lf 1504253957890457670) (lf 1990771) (lf 3359103))) (node (node (node (lf 113810124955783) (lf 138550948364346) (lf 113810124955783) (lf 113810124955783)) (lf 102816619585683) (lf 66526963769429) (lf 139104597278908)) (node (lf 7896026205551422750854) (lf 1116994424628641944) (lf 123709890863261) (lf 3408183)) (node (lf 1288081174635470874) (lf 118211393151111) (lf 1080992019110232232) (lf 3539303)) (node (lf 58827026554891) (lf 1513271053890732108) (lf 1099011914909499570) (lf 123155503644696))) (node (node (node (lf 12013707411) (lf 133054732320846) (lf 12013707411) (lf 12013707411)) (lf 12685058227) (lf 123709622395033) (lf 3195139)) (node (lf 50029859676187) (lf 103366643826858) (lf 6375989279) (lf 3178821)) (node (lf 88521290514584) (lf 58829979639883) (lf 68727060930667) (lf 3285391)) (node (lf 1053944578930204810) (lf 120410953375891) (lf 139104933028021) (lf 136349911810076)))) (node (node (node (node (lf 13355901063) (lf 119858445107246) (lf 13355901063) (lf 13355901063)) (lf 97318524510375) (lf 14832803989) (lf 70926621024345)) (node (node (lf 30238650343447) (lf 131956428636256) (lf 30238650343447) (lf 30238650343447)) (lf 12416639155) (lf 120960977551514) (lf 3359007)) (node (lf 102814874558603) (lf 1135011022429913260) (lf 57731273482311) (lf 3359063)) (node (lf 127005338443943) (lf 630859) (lf 1135039063399170220) (lf 3424633))) (node (node (node (lf 11476885643) (lf 136351656640566) (lf 11476885643) (lf 11476885643)) (lf 32439284441139) (lf 14564384919) (lf 68727329235005)) (node (node (lf 87421443301511) (lf 138555109113976) (lf 87421443301511) (lf 87421443301511)) (lf 11511025036863824265240) (lf 123709890978005) (lf 3309867)) (node (lf 1279072875734867994) (lf 56630687948871) (lf 62129454243881) (lf 3408225)) (node (lf 12416524455) (lf 13893189774) (lf 1666395641519816786) (lf 3473791))) (node (node (node (lf 927828394254614662) (lf 1835104) (lf 927828394254614662) (lf 927828394254614662)) (lf 1089971177462849682) (lf 123709622509781) (lf 1056863)) (node (lf 10330573028832560988180) (lf 33539064422427) (lf 8265136760400524181660) (lf 3522871)) (node (lf 88521357615247) (lf 963883583378350214) (lf 59930564976683) (lf 3309929)) (node (lf 102816082665643) (lf 63228026200147) (lf 66528306159669) (lf 138548666662936))) (node (node (node (lf 14161207443) (lf 123159664394326) (lf 14161207443) (lf 14161207443)) (lf 12416622741) (lf 9150562459341049888920) (lf 3285391)) (node (lf 50029725442059) (lf 102816283967642) (lf 12987084341976450695256) (lf 3342661)) (node (lf 160532187676712) (lf 12175328513094859710474) (lf 68726792478765) (lf 3457393)) (node (lf 7315234859) (lf 1089988771796639890) (lf 1135043461982617780) (lf 102265185058846))))) (node (node (node (node (node (lf 1204363) (lf 123155906297886) (lf 1204363) (lf 1204363)) (lf 15906218155) (lf 7852433491) (lf 1990887)) (node (node (lf 1220629) (lf 136353804124246) (lf 1220629) (lf 1220629)) (lf 1499191) (lf 12765570287955625000986) (lf 3449251)) (node (lf 50029859659787) (lf 68723570860077) (lf 15101296800) (lf 3162443)) (node (lf 1368103) (lf 120410282221707) (lf 13429788193594314162220) (lf 3473779))) (node (node (node (lf 1138699) (lf 138550143057966) (lf 1138699) (lf 1138699)) (lf 96768768688294) (lf 48934106587159) (lf 16712114409)) (node (node (lf 30238650327059) (lf 131956831289446) (lf 30238650327059) (lf 30238650327059)) (lf 12282388631) (lf 68725987057755) (lf 3522847)) (node (lf 102815008776331) (lf 4228309039) (lf 1612345848116068390) (lf 3539287)) (node (lf 819750800968704134) (lf 14832738507) (lf 1657395039200706664) (lf 3219847))) (node (node (node (lf 112160656171146) (lf 119859250413626) (lf 112160656171146) (lf 112160656171146)) (lf 63225610002451) (lf 972895731106496662) (lf 14020088509751603462204)) (node (lf 100615985488019) (lf 136901614297257) (lf 121510733455517) (lf 3457327)) (node (lf 121508719763613) (lf 1468229558850871302) (lf 136905372803303) (lf 3162467)) (node (lf 1044936280432255142) (lf 7584096335) (lf 16443662547) (lf 95667712540696))) (node (node (node (lf 3422740499) (lf 2031736) (lf 3422740499) (lf 3422740499)) (lf 7852171315) (lf 123709622509721) (lf 8658067569)) (node (lf 972865490711134356) (lf 11584825526706189451290) (lf 6510338127) (lf 3473723)) (node (lf 87971601793166) (lf 15638012103) (lf 130307900334283) (lf 3457387)) (node (lf 102816082649227) (lf 12470404365078758055954) (lf 13724918087124272185396) (lf 113260167282716)))) (node (node (node (node (lf 2617434119) (lf 133051511095326) (lf 2617434119) (lf 2617434119)) (lf 15906349229) (lf 14564368595) (lf 1892535)) (node (node (lf 99516339658901) (lf 128657491050586) (lf 99516339658901) (lf 99516339658901)) (lf 30239992635415) (lf 121510733439179) (lf 3383707)) (node (lf 85232590831888008332066826) (lf 139100906021045) (lf 63229100089443) (lf 3440975)) (node (lf 30239724199943) (lf 129207314768011) (lf 139104127639757) (lf 3228021))) (node (node (node (lf 9597722763) (lf 117659958689846) (lf 9597722763) (lf 9597722763)) (lf 132503030849709) (lf 12617996333166656897046) (lf 16712016057)) (node (node (lf 47830836371463) (lf 131957099724906) (lf 47830836371463) (lf 47830836371463)) (lf 31339772813337) (lf 68725718605853) (lf 3260709)) (node (lf 120409073868939) (lf 696397) (lf 15504007367) (lf 3473755)) (node (lf 1035927981531652230) (lf 1062970472097464460) (lf 132506990739632) (lf 3441021))) (node (node (node (lf 113810124955787) (lf 131953878499386) (lf 113810124955787) (lf 113810124955787)) (lf 100617462112403) (lf 66526963769431) (lf 139104127525053)) (node (lf 118209782210711) (lf 833265998702641304) (lf 139103322218709) (lf 3309875)) (node (lf 34636696870935) (lf 127008023060679) (lf 136905372803241) (lf 3424615)) (node (lf 58827831877675) (lf 794701) (lf 16309313715) (lf 113259898847256))) (node (node (node (lf 5570453523) (lf 123159127523406) (lf 5570453523) (lf 5570453523)) (lf 7852236853) (lf 123709622493337) (lf 8657969249)) (node (lf 972878685320454292) (lf 103916399583387) (lf 6376087583) (lf 3211583)) (node (lf 123705863954589) (lf 50033081294923) (lf 129758144315562) (lf 3244397)) (node (lf 837765199746654346) (lf 133605361361107) (lf 139104664576181) (lf 126454307012636)))) (node (node (node (node (lf 11208351879) (lf 1425454) (lf 11208351879) (lf 11208351879)) (lf 166030416928810) (lf 16443449557) (lf 66528306077785)) (node (node (lf 954862087519273109) (lf 138553095848026) (lf 954862087519273109) (lf 954862087519273109)) (lf 11437260579666835849238) (lf 120960977617098) (lf 3162395)) (node (lf 120407194837147) (lf 139100905971869) (lf 16242229475) (lf 3162451)) (node (lf 10847144907794660253702) (lf 1053962173263995018) (lf 139104127393965) (lf 3252619))) (node (node (node (lf 10403045515) (lf 128655075131446) (lf 10403045515) (lf 10403045515)) (lf 131953275027624) (lf 14564384979) (lf 1121530463204868280)) (node (node (lf 87421443301523) (lf 133057014022256) (lf 87421443301523) (lf 87421443301523)) (lf 66524279136281) (lf 68725718491165) (lf 3162411)) (node (lf 8043618172539877081226) (lf 1745101) (lf 1044962122311188646) (lf 3293533)) (node (lf 7046897705) (lf 113813078204559) (lf 64329148555315) (lf 3383707))) (node (node (node (lf 113811198697607) (lf 1687630) (lf 113811198697607) (lf 113811198697607)) (lf 133603213631667) (lf 53332287332377) (lf 139104060407996)) (node (lf 1253401) (lf 1116994424494424216) (lf 139103322218653) (lf 3424567)) (node (lf 1288081174635470870) (lf 127007486173319) (lf 1117020816129196200) (lf 3178857)) (node (lf 58827831861259) (lf 1728595) (lf 2007157) (lf 126454038577176))) (node (node (node (lf 14161191059) (lf 136353267253326) (lf 14161191059) (lf 14161191059)) (lf 12148170901) (lf 136904298930329) (lf 3219847)) (node (lf 32437539397651) (lf 103366643826842) (lf 1843297) (lf 3195205)) (node (lf 123156108132508) (lf 50033081278475) (lf 62129722712141) (lf 3375473)) (node (lf 1053944579064422538) (lf 133605361344659) (lf 1135043461982863540) (lf 138548935098396)))) (node (node (node (node (lf 13356032135) (lf 123156980039726) (lf 13356032135) (lf 13356032135)) (lf 97318524510351) (lf 9003002018649834406036) (lf 13872528070710125199448)) (node (node (lf 47830836387863) (lf 133055940280416) (lf 47830836387863) (lf 47830836387863)) (lf 12416639143) (lf 120410617757850) (lf 3408159)) (node (lf 120407060603019) (lf 1135011022027194524) (lf 57731273482279) (lf 3408215)) (node (lf 100617059360903) (lf 6241755211) (lf 1974385) (lf 3449251))) (node (node (node (lf 13624369291) (lf 138550679928886) (lf 13624369291) (lf 13624369291)) (lf 63225610018867) (lf 14430134471) (lf 14020102025498824900700)) (node (lf 100615985504407) (lf 11511308765289616048152) (lf 123709890977997) (lf 3375405)) (node (lf 88521223397517) (lf 47834057990151) (lf 66527500754985) (lf 3440993)) (node (lf 15637749927) (lf 13893157006) (lf 1666395641519816754) (lf 3506559))) (node (node (node (lf 927837190347636870) (lf 1884262) (lf 927837190347636870) (lf 927837190347636870)) (lf 1089973376486105234) (lf 136903762043093) (lf 1056831)) (node (lf 101715631349911) (lf 32439015923739) (lf 9298154428528259072156) (lf 3211577)) (node (lf 88521357582479) (lf 1035941177416278150) (lf 1630362445917470794) (lf 3342697)) (node (lf 96218878664843) (lf 63228026216531) (lf 68727329415253) (lf 86871887822876))) (node (node (node (lf 12013756563) (lf 126458199326806) (lf 12013756563) (lf 12013756563)) (lf 16443187381) (lf 1794139) (lf 3293443)) (node (lf 50031738724379) (lf 1548349) (lf 123709890961569) (lf 3162439)) (node (lf 1417385) (lf 12175328519691929477130) (lf 68727060930637) (lf 3482023)) (node (lf 7315365933) (lf 1089990970819895442) (lf 2040051) (lf 1294366))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a7245fc7b70e95 0x1e7c362469d8f6e 0x230e01c83bc9183 0x231644c853b1141) (w 0x1dea463c79f0f39 0xce23bdc79d0f3e 0x1e7c39f446b88d6 0x187a465c79d1193)) (q (w 0x1ed433148cd8a76 0x1edc3cc48cf8d1e 0x1ed63db87b491a3 0x1e62469c6630e76) (w 0x14ec4668523117e 0x235e3db86e091ab 0x1d4246cc3d31019 0x237629488db8d12))) (q (q (w 0x198c3dac7b50f31 0x1b4a470c8cd11bf 0xe2424b48d191a2 0x23961a983b891c7) (w 0x22473c3550771 0xef2474c0150076 0xe2c24e88eb806e 0x23be34686a691db)) (q (w 0x852478c1e90459 0x72417c48f38322 0x23de1e9889091eb 0x198a47cc25705e9) (w 0x1a343e048fb8f7e 0x1a8a353c6a70cc6 0xefa47ec6c70efe 0x48c17b48ff8676)))) (q (q (q (w 0x1fe40f487fc9203 0x21241e9884e9207 0x241e0c88218920b 0x218a484c0bd02d1) (w 0xc8c40b490b87a6 0x20ac19487fe921b 0x241fb8396921f 0x138c272887a9223)) (q (w 0x21f4275888a9227 0x4240aa49139226 0x138c2748804922b 0x222c2778806922f) (w 0x74c10b4917922e 0x246e12c80089233 0x155a48ec0cf02d5 0x190248fc3670a5a))) (q (q (w 0x248633285e50606 0x248e312877b0b4d 0x2496114803b0add 0x249e10282070ca5) (w 0x21a2494c17310b9 0x24ae42d885d0982 0x1be2496c5890b55 0x12e419887350f2e)) (q (w 0x1cd62c4856a8973 0x2102497c4750a11 0x1cf2498c869062a 0xbda499c7ab0f5a) (w 0x3040b44935862a 0x24e602c8166926f 0x1ea249dc04d0011 0x1d0c3a0493d8d1e))))) (q (q (q (q (w 0x24fe3bf87108e83 0x1b24389c7430e25 0x250e34386d69283 0x224a2c4eb1009) (w 0x1ca24a3c11b023e 0x252e39d89498f6e 0x1b8a374c68b0dd1 0x253e34f894d8f5a)) (q (w 0x21a2374c6e90e61 0x254e49489518cd2 0x255608c811d0011 0x224abc9490f51) (w 0x256e08889598226 0x1acc19886830df9 0x257e1fa800892bb 0x141a3ddc7bb0cc5))) (q (q (w 0x11d4237833909a6 0x133c19c49618a12 0xe2c42b496389a6 0x13241c0849c92cb) (w 0x1186230846a92cf 0x11ae40e805910d9 0x2076004804f10d9 0x1b1a4b4c4c10a0d)) (q (w 0x13c437496b8d12 0x13c004496d8012 0x25b4272886b12df 0x139c278887c92e3) (w 0x8624b8c97112e7 0xedc22349758d82 0x21bc02c881e92ef 0x25ee4af849e92f3)))) (q (q (q (w 0x25f642e84e510b1 0x139443580591035 0x13cc42c497f92f2 0x4a400449818ffe) (w 0x21ec4c2c1251307 0x225a4c3c4ed09e2 0x1b4a4c4c8a309c6 0x234414b498b8f6e)) (q (w 0x263645088330c46 0x1c8236dc68b0db5 0x2646350898f8f3e 0x1edc38e49938862) (w 0x1a824cac7990e3b 0xc943ff49979286 0x1b1c3bf87bc9333 0x266e10c86c78cc6))) (q (q (w 0x864365c68d0d95 0x132419c499d8e4e 0x20bc227883c933f 0x1eb43d549a19066) (w 0x1a2e34586a49347 0x5f436f87a70d55 0x269e02c816a934b 0x8a24d4c04f02cd)) (q (w 0x264c0a849ab80b2 0x26be37a8330935b 0x1aca4d8c2a90459 0x8b2341c17d0d06) (w 0x1fc14d8009006e 0x1ace0ee82f905ea 0x59a4d9c07d0935 0x26de40b89b5809a)))))) (q (q (q (q (q (w 0x20ac0048327024e 0x2dc0b249b99082 0x26e44dec1231377 0x26f400449b99082) (w 0x139440349bf9082 0x4ac0b549c189e6 0x212427288449387 0x271e0f38008938b)) (q (w 0x2726027804d1031 0x272e09381230011 0x5aa4e6c1e9044d 0x274609389cf809a) (w 0x205a4e9c96f10ad 0x20ac02c89d5864e 0x7a42b749d790ae 0x276e1c5800893b3))) (q (q (w 0x24ea4eec7990c45 0x24ee0b281670192 0x1c7c4efc7ad0e55 0x219a4f1c48713c3) (w 0x258c28049e58cca 0x27a61a983be93cf 0x219a4f5c349077d 0x19b443349ed8cd6)) (q (w 0x236c39149ef90ba 0x10c44f9c52713e3 0x27de02883be93eb 0x864460c8c10dad) (w 0x2524fdc29713f3 0x526140841d0292 0xefc1dc803b00b5 0xee41d3833893fb)))) (q (q (q (w 0x264c0ab49ff8a0e 0x280e3cf870e9403 0x21ea4a2c9451005 0x25164a284f309de) (w 0x2232502c1a10459 0x8b2503c8a907be 0xf7c4324a0983ce 0xcac40b4a0b90b6)) (q (w 0x14ec2934a0d8ffe 0x494275885a941f 0x261e4c389d310b2 0x270443e84e91005) (w 0x226427488089383 0x284e287880a9423 0x143c44d4a15901e 0x2854274889f142f))) (q (q (w 0x1fb407a888a9433 0x86447e81569437 0x3cc3f748fd8656 0x1efa50ec84b1012) (w 0x1a9635287bf8e86 0x16ca50fc6a702ad 0x1a243be4a2186d2 0x228c257888a8efb)) (q (w 0x15241b54a238fda 0x814107856e944b 0x28a63db8760944f 0x2dc4c14a2b8f32) (w 0x28b60b48167017a 0x25f2517c357077d 0x6041694a318842 0x108c31142d385aa))))) (q (q (q (q (w 0xbe403f825c85ab 0x1e7c3c2442385ea 0xb8c2df86e51467 0x188251ac309048a) (w 0x15d446285611456 0x1e0251bc8a10cba 0x48448b47b78f6e 0xb440bf831f022a)) (q (w 0x28e617a82fd04f6 0x16ca51dc1c50b65 0x166c1998a3d8aae 0x28ee51d8a3f8b62) (w 0xd541df4a418c1a 0x272c235886d1487 0x15c1df4a458256 0x4b40048a4786aa))) (q (q (w 0x13a427389171002 0x84c27384e3148a 0x592522c03d03e6 0x1ffc0608a4982da) (w 0x291417b827b063e 0x1844169885d09d2 0x5fc0c182d0948b 0x127c1d383949497)) (q (w 0x293e02c8a4d8936 0x2364528c21308d6 0x6f40f98a410456 0xbc416880070382) (w 0x2914139825d0106 0x217427484e709c6 0x29163088a4b0c12 0x200424f843f0781)))) (q (q (q (w 0x294e27484e7122e 0xe452980c102d5 0x29140fa803d0082 0x217430882d31496) (w 0xa8406f80d2948b 0x1c01c816b02ce 0x37c1694a558006 0x295e0b581670542)) (q (w 0x292c52cc25505ed 0x240f981f7040a 0x295452b805500b2 0x16414f822a94ab) (w 0x7d40fb82031496 0x21ac52a803d0256 0x28c452289131382 0x215a518c85d09ce))) (q (q (w 0x4d422384950782 0x6f40d68005003e 0x29163068611045a 0x6a252ac1c10465) (w 0xd5401041a9837a 0x2409288f694b7 0x290442b81a914b6 0x139c2718a4514aa)) (q (w 0x292c3068a3110ba 0x3040b480e302da 0x6a64be861105a6 0x28e4091827304b9) (w 0x216a47bc6110c12 0x25f447b81a90252 0x6a6518885d09c6 0x2247bc4e310b5))))))) (q (q (q (q (q (q (w 0x139c42b8a3180aa 0x6a401b8a3990ba 0x6a409288f68353 0x38c4bb41a990ba) (w 0x3241fa8165093e 0x25f43088a3105a6 0x38e0d48a57009e 0x216a0d4c4e710ad)) (q (w 0x217427181a901c6 0xedc230844681c7 0xfd405d849f0702 0x13a407187fe92ef) (w 0x290c40040e390ba 0x1ea2520c4e909ce 0x295e2af8a459452 0x126c26389eb0671))) (q (q (w 0xe2c1c0800907ea 0x245c520894714a6 0x13a44e084e71002 0x91417e87fc93d7) (w 0x15942df81c90476 0x1e6434787610f02 0x25dc3e2845b0c46 0x19741b6838b0012)) (q (w 0x18443fd84e71002 0x1d862748609101e 0x24028843f13f9 0x251c3b0849f07ea) (w 0x203c2ec84e71002 0x25d252ec4e90c12 0xfac19c49758cc2 0x112429c844706d6)))) (q (q (q (w 0x1a3c3cc86230c42 0x297e32e838112ea 0x1e0c530c7ad0da9 0x9142df829314c7) (w 0x64452f83b894cb 0xd5402b80150ff2 0x200448b89eb14ba 0x284430887fb09ce)) (q (w 0x182440785d90c1a 0x16a4f5c4e91382 0x239e4e0803711ce 0x29761dc843f093d) (w 0x16fc321893d0f01 0x24f632e82450612 0xdc004805711cd 0x1f7c49e87fd025a))) (q (q (w 0x18443fd8609101e 0x239e48b88131382 0x2452fc3550781 0x4b4473812f14cf) (w 0x24f43fe891714ba 0x182440785d90fbe 0x204c4e086110ff6 0x14096876091cf)) (q (w 0x29a625a893c8ec3 0xedc2708415088d 0xfd424f849b0702 0x1892535c0c9024a) (w 0x1a1c3d74a6d8f32 0x223cec79d0c86 0xe2c537c0cd0192 0x22538c49f02d6))))) (q (q (q (q (w 0x29ce09281291486 0x29d630686091151 0x29d443f86071109 0x29de00e83be94eb) (w 0x59c03c80cd1305 0x9ec17b4a7982d2 0x268c3cd4a7b84e6 0x29c253fc63f14fb)) (q (w 0x29cc538c16b0886 0x2a06301897c94e7 0x230414940e381c6 0x230612281d30436) (w 0x8140f94a838cc2 0x2a1e17b82fd150b 0x2a2602780551396 0xbdc17e80391509))) (q (q (w 0x21bc276888a950b 0x2a363d286709517 0x2a3e0be80010d52 0x188a548c1cd03aa) (w 0x15e42a24a938bb6 0x115c54981b902fa 0x15842b283730662 0x1a4400080b503aa)) (q (w 0x1aa437a87570cea 0x1c0c33986770cfa 0x441a286ff0e02 0x1d3c14b85250a52) (w 0x1a1c3cc87630dae 0x1b0c362868f0d0a 0x139c330865d0d82 0x2d628784e909ca)))) (q (q (q (w 0x8621b9ca8110cd 0x1984123823f016a 0x213205ac85d10ca 0x914439880b1512) (w 0x226c45884e709d2 0x2d611d8213016a 0x25f233ec45b0c45 0xa4a05ac0b50c12)) (q (w 0x198405a869193f2 0x1c0e2ec8810816b 0x24f447387611081 0x176400487df096a) (w 0x203c02b805113d6 0x204c40587f91022 0x245c27384e91002 0x1d864e086090c06))) (q (q (w 0x1ec32182ff05ed 0x112434784470f52 0x27414b898d0da6 0x127c3ea84a1076e) (w 0x197409689770936 0x22842ec82870cc2 0x21bc304889f0c06 0x1e0a473c3f509ea)) (q (w 0x2994424498d8f5a 0x15c028800911ce 0x227c27a85d910de 0x228c40f88071142) (w 0x180c3048a190ec2 0x2d433089c1122e 0x27ae1fa8a4c91cf 0x14c4458009024a)))))) (q (q (q (q (q (w 0xec42768973009a 0x29424b9c979103e 0x14c004812507ea 0x25e64e4846b1032) (w 0x8ec31188d10525 0x5143e3808508b6 0x29ac4bb849b02ca 0x176409280c907ea)) (q (w 0x208c41388250012 0x18244bc805900aa 0x25fc23589c90c06 0x239c4b984e309ce) (w 0x2d6330865d016a 0x188c2df87b70f31 0x1f1c042845b0476 0x25dc24d8165028a))) (q (q (w 0x49406483f514d6 0x2094004850f0bb2 0x1544108823104e 0x180c304897900b2) (w 0x139c4bf846b1392 0x51632e897309c6 0x19842df8a630529 0x166c2d8889c8f8f)) (q (w 0x72410f8205146e 0x91442482f705fa 0xe0404e87c70476 0x146c4bb849f0faa) (w 0x180c45085d91136 0x241fa889f1146 0x13d4437805100ae 0x28643b0881f100e)))) (q (q (q (w 0x5144e089170c12 0x21223e3c0b50322 0x251c09687ed146a 0x14400487c701e2) (w 0x13d42ec886f00ae 0x207c40388a1113e 0x182450c87611146 0x5144e089170c06)) (q (w 0x2d633080b50322 0x25f40a2c60d10bd 0x180444340b5816a 0x29d4444887f0bb2) (w 0x1f1e308882a8ec3 0x2a2205ac97d016a 0x15cc2d5481f84aa 0x1e0c3d6874c9043))) (q (q (w 0x1f144bb80089047 0x2002412c05900a2 0x24f43fe482792f2 0x243ef812d096a) (w 0x14448b8825128e 0x84c413805900ae 0x209627484e709c6 0x22473c03700b5)) (q (w 0xdc4738979824a 0x210453487e691cf 0x139c095811700aa 0x209427488e70ffe) (w 0xa1c30a851b0c26 0x217405a82b70b6a 0x2403980e4904b 0x1f4c0b0815d00aa))))) (q (q (q (q (w 0xdc412880510da 0x13a427384e301c6 0x38e05a82b710ba 0x215c42d89770f99) (w 0x25dc4ed482593a6 0x245c40087c514ba 0x13a43ff48e7904a 0x27e402a885693f3)) (q (w 0x139c27180e311ce 0x2d415b885d09d2 0x185428d86130a1e 0x2d643485b5050e) (w 0x2d4071c14510b1 0x2d61b9885d09ca 0xdcc0a2c5d910d1 0x1c0e381881286e7))) (q (q (w 0x2d643083730169 0x2164473c60910c9 0x217427280b5146b 0x20bc3058884816b) (w 0x1844304883a946f 0x1f1c4be483b946e 0x19c400040b5816a 0xe2c1de4a378ce6)) (q (w 0x32c063800894a3 0x299653b80d294c7 0xefa3bcc9a30ef1 0x26cc0b54a69803e) (w 0x17642e049b3824a 0x2a0610181f494d7 0x1b8c54ac7ad0d85 0x2a665288a62952f)))) (q (q (q (w 0x2a6e1168a810455 0x29ce4be80b514e5 0x2a7644f84e710e9 0x2a7e41984e71059) (w 0x2a8645084e710ed 0x2a8e43c84e71145 0x2172552c12b0935 0x10424f4aa78352)) (q (w 0x29ce5398aa69553 0x2a2c27184e710d9 0x2aae47b885c9517 0x29142b24a7394e6) (w 0xbf417f81c90c86 0x23d2522c65d05ee 0x1d94321856505fe 0x1e1434786870f52))) (q (q (w 0x291411d85bf0f02 0x126c24f84a106da 0x10fc1df48f58cba 0x2ab60c88296948b) (w 0x139c4008439077d 0x12d43214aaf89d2 0x48417a87df05fe 0x8ec12287fd11ea)) (q (w 0x1fe2558c4e90cba 0x1fe60c38191045a 0x14a404c833b088d 0x1fe436a874d0532) (w 0x2ac42df87830d0a 0x176430887fb0cc2 0x13a440786031022 0xc243fe47f98c12)))))))) (q (q (q (q (q (q (q (w 0x2432187df025a 0xd5401e84a1128e 0xdb41e08a53092e 0x1ebc3fc81c90aca) (w 0x284448b865d0eca 0x176427388010c1a 0x13a440786031022 0x223fccaaf0c12)) (q (w 0x23d4096812f1482 0x1e142df82450ffa 0x1fec48b87f90d0e 0x180c40885d90c22) (w 0x291430484e9101e 0x13a440088131016 0x284450c885d09ce 0x25f4306860914e6))) (q (q (w 0x13e431f40b5816a 0x20442ec865d0f52 0x15cc40788130c06 0x200448b83890ad6) (w 0x1824274851709ce 0x13e605a89c10c1a 0x1fe6330824505d1 0x1b843fc88f31205)) (q (w 0x198427c868f0d82 0x203c50886110ff6 0x15c452e80f10392 0xe2430686090a2e) (w 0x13a42738801016a 0x1baa27cc9c1122e 0x15cc322468d8d1a 0x145c25a83090ad6)))) (q (q (q (w 0xd541ab88890fd2 0x1bae272865d0782 0x2a84481c5d90c85 0x1f9c30184b50612) (w 0x24375886b1546 0x2d432e8125022e 0x16d427c84e509ce 0x44418487ea8dd7)) (q (w 0x17642b980090c82 0xf0444a856b06aa 0x2a2c301860d0a2e 0x197437589131312) (w 0x16d427c84e3016a 0x12d418486428dd7 0xadc31149178cba 0x5b422487d31423))) (q (q (w 0x3341aa8169088e 0x245c3f581110012 0x22542ec85c107ae 0x244c4c48a8b0c06) (w 0x91427c84e30cba 0x1b8434787a90f32 0x262637286870f0a 0x180c48b85d91541)) (q (w 0x45c4358aa30fce 0xf437589890712 0x13e427284e7016a 0x1bae370868f0f52) (w 0x245e1c485170ad5 0x26263f38a710fd1 0x139c4be8a7110ad 0xadc3e94a1989f2))))) (q (q (q (q (w 0x244c30180c1112a 0x5ac04c82951432 0x13e427186610dd6 0x1b8c34286d5048a) (w 0x11ac479888c8dd7 0x14c4124a198cc2 0x21dc40c82b7104b 0x17041eb849f0712)) (q (w 0x139c27180b506e6 0x20621b9c60309f2 0x13e427384e3104a 0xe2402a897a904b) (w 0x20942ec867c92f7 0xdcc4bd8aa310ee 0x1e6412280b50cba 0x1a1c3c286e10d1e))) (q (q (w 0x286430180390dca 0x1a1436186eb0c1a 0x138c27381c90dc6 0x15440c437389f2) (w 0x1b86092800900a6 0x183450c803906e6 0x1b8c34286c30dd6 0x13e427184e70392)) (q (w 0x21c4103891686e7 0x84c10d819103de 0x19843068a1906e6 0x13e427384e3016a) (w 0x1b0c16c85b50392 0x1bac01c86e30d0a 0x16fc286856a86e7 0xe240f78761040e)))) (q (q (q (w 0x21ac109821b0322 0x2d4330891312fe 0x72427c84e509ce 0x1a14361824505b2) (w 0x1b9434387850dc6 0x19f210dc6eb0072 0xdcc10d467d856e 0xe44bd88568437)) (q (w 0xdce27c84e7016a 0x1bae2218aa90011 0xdcc0b580cd0192 0x25f4271885b09f2) (w 0x72410d87f901e2 0xee429785168437 0x51c27083ad0ad6 0x1f4041816505ee))) (q (q (w 0x127c24e841107fa 0x21ac42283890256 0x139427380b51226 0x7a402f437389f2) (w 0x3240b5897b1086 0x139c05a8005000e 0x13e42da821b06e6 0xe44bd81a8904b)) (q (w 0x86c1b980b502d6 0x1baa48bc4f90b6a 0xdcc4128917019a 0x1bae27c85b50436) (w 0x241c4805514bd 0x4ac01e81251086 0x13e427380b50dd6 0x86e2da821b06e6)))))) (q (q (q (q (q (w 0x5aa375c0551485 0x86c47b48258132 0x244c30888308437 0x2402c8a5e922f) (w 0x4ac01e812503de 0xe242b5820714ba 0x1834416897f8a2e 0x1641de4a198c22)) (q (w 0xb6401e81ef1483 0x145c2b5820706e6 0x21ac1c4882f0c1e 0x139c27c85b51432) (w 0x138c10d891709ca 0x269c0f74a45816a 0x10441fe8007018e 0x81c522849f093a))) (q (q (w 0xb6430785170ad6 0x21ac1b9882f0712 0x16d410d89171432 0x139427384e3016a) (w 0x1544b8421b89f2 0xe2424f83f7077a 0x1541de4a19816a 0x286401e81250012)) (q (w 0x2d443588850712 0x139410d84f909ce 0x18244bf8874910b 0x13e427380b5110a) (w 0x139410d8a750a36 0x244c3048892910b 0x138c10d88851227 0xe2428b85708437)))) (q (q (q (w 0x644294488590ea 0x1a3c116874b1036 0xf043d4833b003e 0x2418480550c8a) (w 0x4a425089c50fd2 0x125c0958125022e 0x14342e68573093e 0x21ac1c485710ade)) (q (w 0x244c44286091112 0x197453a883b0a36 0x139427384e3016a 0x18fa3a5c21b09f2) (w 0x1a3c24e87a90942 0x16fc4b88781024a 0x20bc1e0824500aa 0x146c307852f0ec2))) (q (q (w 0x15bc28685170ae6 0x21ac1b983890ae2 0x139c05a865d1112 0x1d2c2da821b09ca) (w 0xe240d4437389f2 0x183428b857109f3 0x2d410d85b506e6 0x235c3d440b58e96)) (q (w 0x5a21b9c2e30437 0x2d447b474b80aa 0x1d8634486d8816b 0x15c205ac0b510b9) (w 0x190a40dc03d007e 0x15b21b9c30906e6 0xa4a41dc1c90ae6 0x198432e86210a3e))))) (q (q (q (q (w 0x25c61c483bc910b 0x25fe01c803b0ae1 0x18924e2c53b14d9 0x16242b64a198a76) (w 0x2aac27c885c948b 0x294e2eb865089f3 0x1952348c2450d21 0x194252ec5d705fe)) (q (w 0x13c4bd4a5f8b12 0x574533497b94e2 0x162446c4a67824a 0x2d427485170ad6) (w 0x2704306860909f2 0x27e64fc885c9383 0x215c4bd812914cd 0x13e442e897d09ce))) (q (q (w 0x1814450497b93f2 0x5741de4a679066 0x29d6029800894e7 0x594095812503de) (w 0x164453c803914de 0x183428b85710ad6 0x13e44bd88590c12 0x13e627289c1016a)) (q (w 0x25ee30085ff0a2d 0x2706305860f0a2d 0x13e655584f910b9 0x267a551c2f703dd) (w 0x2aa624b899f898a 0xd44557c985093d 0x110c0b54351887e 0xfd424f4ab18922)))) (q (q (q (w 0x19844794ab3825a 0x2ad603e816491e7 0x249a55bc3490771 0x17e255cc1830bf2) (w 0x251c24d4abb882e 0x9e432a4947899a 0x2afe1898184957b 0x15cc5294ac1861e)) (q (w 0xc3c12e4ac38b7a 0x1952562ca8505f2 0x126a563c4a10bae 0x1dfc3b34ac9825a) (w 0x1942566c6e71597 0x8a2567c6570506 0x8a2568c207041a 0x8a2569c2050412))) (q (q (w 0x2b5e0d68ad58376 0x8b40dd801b0359 0xf41164ad98452 0x1d843a84adb9536) (w 0x13241a883388ec3 0xef45458497098a 0x2b7621f89f9016a 0x195c32882830bf1)) (q (w 0xcdc570c3a915bf 0x2d454583950926 0xfc304860309f2 0xcdc1d38ae095c7) (w 0x180c27c80b5072e 0xd540044ae18c12 0xfc570812515c6 0x27e4222816b15ba))))))) (q (q (q (q (q (q (w 0x2b8612282e295bb 0x2b362b18acd05c9 0x2b8e56e83bf15c5 0x29c4572c4e3122d) (w 0x18444fc8a9f1066 0x2b741df8a8a95cf 0x6e40068a9095d3 0x159429482710112)) (q (w 0x1d4406e867d0c4a 0x1a2434987990ec6 0x1b5436c868f0d0a 0xadc0c882970da6) (w 0x1f3c40c850f08b6 0x2a8454e887310e2 0x2ba453889471312 0x2d4330865d09ce))) (q (q (w 0x1824301842109f2 0x304221809906da 0x240208ad915ce 0x2b8c0b580cd0192) (w 0x2174308860d13f2 0x6e63d68762801b 0x9c60b58443093d 0x2b7400683c10351)) (q (w 0xff2006c97d10ba 0x14542ea41a98826 0x2dc004467d8c0e 0x15923a8c0bd0d27) (w 0x1e7c3b248198a1e 0x16f42af87858f0a 0x16f43c285649313 0x29c62a485aa8f0b)))) (q (q (q (w 0x14da54ec17b02c9 0x2a543b14aa1830e 0x19842b28217152b 0x2b8e4bb8a9c95bb) (w 0xbe418a888d10e2 0x212c27184e71396 0x183400680b51132 0x2b9e4fc80c9000a)) (q (w 0x340bd897711ed 0x27e44be80c902ca 0x23dc5268a8a91ef 0x2a1c17c83150106) (w 0x1c10984f9016a 0x2b9c330890691ef 0x2b8c48b4ae992fa 0x138c4e582f9062a))) (q (q (w 0x2ba454f88331052 0x27e405a80050192 0x245e4be8611001a 0x2a7e30486111589) (w 0x2a7c42184e71091 0x2d40048037009e 0x2b1600689f909f2 0x1544b684e31039)) (q (w 0x210a4b6ca8b0762 0x212456284e700aa 0x2a7a545c00d13f2 0x2d44b68a8b0256) (w 0x25b600689f909f2 0xe9c1ca897702f5 0x3427c849f0936 0x25f40648165000e))))) (q (q (q (q (w 0xc545558a8b93f2 0x2d454282f90106 0x84c4b6800d09f2 0x15cc2af4a9f92fa) (w 0x127c427836d0b56 0x211c29c853b07ea 0x644271850f0a4a 0x20a4424885110a6)) (q (w 0x18243018611153e 0x1b0c342876315ce 0x245c36286870e9e 0x213e4be821312da) (w 0x48c42384e31091 0x25b44278917824a 0x84c4be89f903a6 0xadc348496d8392))) (q (q (w 0x25dc47b87d9109a 0x13c02a8009024a 0x139c0c8888f10e6 0x22cc45288b109c6) (w 0x7244b6889b106e 0x344fc84f90cc2 0x182430686030c22 0x251c545469192fa)) (q (w 0x25f41fa80b5000a 0x2264271888c9163 0x25b6572883291ef 0x244a458c8b11555) (w 0x1b8c3fc889f09c6 0x25b447986c30d0a 0x22c4078812511ee 0x1824306861113f2)))) (q (q (q (w 0x2132348c69112fa 0x245c27c884f153e 0x195a348c9f90d22 0x81c55c884f8836) (w 0x1a440f98205124e 0x180c27c80b5000e 0x1a46109897d0c12 0x22c64fc8a390019)) (q (w 0x344fc804f154d 0x1c5a348c6911162 0x5ea38bc6f50f4a 0xfd40b28977128e) (w 0x1540048a6f024a 0x139c413846b1392 0x25f4348897309c6 0x27e40a684f9016a))) (q (q (w 0x14e4291400d801a 0x13e63618216816b 0x1e9438346918d0a 0x13e633084f88e0f) (w 0x11aa413c5d910f1 0x5a40b280370dc2 0x22c60b887cc8dc3 0x29427c89810dc2)) (q (w 0x3433082950132 0x13e636a84eb09e2 0x127a370c8b10019 0x1f454488b18712) (w 0x59c00a80d300b2 0x1f4c3e5812b02ca 0x5405b896e91ef 0x28b2489c16502ce)))))) (q (q (q (q (q (w 0x244c09481251462 0x245e02a89089227 0x245c4e5881d02cd 0x23dc4898847137a) (w 0x1b8627584f10dc2 0x13c4330821708d5 0x212a235c6c309d6 0xce40c883690a6e)) (q (w 0x2a1428488150a32 0xe2425e84bf076e 0x1f4235849b093e 0x59c00a80d300b2) (w 0x61c06b800d02ca 0xa1c37080a5052e 0x11aa40ac6d50cc2 0x11ae01b805512f2))) (q (q (w 0x11ac0b4807914c9 0x1b8406b85b5102a 0xa1c27c823b048a 0x216c095884088d7) (w 0xa0c31b8612902b 0xc7c1b3834b14f6 0x130425f83bf0672 0x34c4d984ff097a)) (q (w 0x80c42082f714ee 0x340b7822d0456 0x2a1c420481d82d6 0x294440e83bd0712) (w 0x205a40ac81510b6 0x205402c881d842e 0x29414b818708d6 0x13ac33086e101ae)))) (q (q (q (w 0xa1c2da86d50d86 0x215c27c82450476 0xd9c0e3446b89e2 0x13cc23587fe89f3) (w 0x1b8602c881688d7 0x198410b88159302 0x124c0b548f78d86 0x244e415885b1532)) (q (w 0x1c0c40882d50f09 0x13043028a151016 0x25143fd88090712 0x16d4279800d0cba) (w 0xd2c280891306da 0x3447b83bf06ca 0xb56235879b09d6 0x1912235c65d1431))) (q (q (w 0x29fc44247038aea 0x176415b85730b7e 0x219428b88670ada 0x184430486031056) (w 0xfd43e6849b0942 0x217442d885902e2 0x2427384ed09e2 0x14c0ae804d10ae)) (q (w 0x1e04369865d00b2 0x180c42c47858a36 0xadc0528867110b 0x244e33082930532) (w 0x125c24e80811305 0xc7c5518570928b 0x5fc0c080830a2e 0x274c0d5849f07ee))))) (q (q (q (q (w 0xef402c804f130e 0x12fc26083390696 0x7c4a284c3097a 0x215c1c4898112fa) (w 0x2164275885b09e2 0x13c442b83890772 0x251e42c84eb10b6 0x216427883b910ad)) (q (w 0x25ce2d5886292db 0x218a4bbc5730aea 0x143c2ec845311aa 0x6ec43288670b66) (w 0x6bc0d583f70c0a 0x218432e805913a6 0x24ac24f833b128e 0xd2c42f836709ca))) (q (q (w 0xd9428481710f9a 0x127425e84bf0672 0x216c4b6801f130a 0x2164278885709d6) (w 0x215c1de898112fa 0x219a46ac85909e2 0xefc42b4979856e 0x216400f84f11307)) (q (w 0x7d418f82f69393 0x6b456c817f0302 0x13041df8535035e 0x31c03d816f0936) (w 0x240b5816700fa 0x26044be89c9130a 0x215c46a838b128e 0x2164275885b09e2)))) (q (q (q (w 0xbfc21188409393 0x15d42b1864103a6 0x27e6432865d0bb2 0x21a42808abb0ca1) (w 0x1ea43b189f91256 0x1b04361868f0d0a 0x16cc43185990432 0x6040dd886703e6)) (q (w 0x14ac303860102fe 0x61c33081af034e 0x251c43084e512fa 0x216c1c0838b06da) (w 0x260402a805909d6 0x13c442b89c9102a 0x2b72295c8d510b2 0x217c420850f03a6))) (q (q (w 0x182c307881f10ca 0xdb44a388610a56 0x1544e9881500b2 0x13c442b89c911aa) (w 0x22295c98110b2 0x140246ac03f0102 0x5aa4a3c40f0822 0x184429549c9892a)) (q (w 0x28561e5886293f3 0x1d3a50cc3f3093d 0x12fc2804a2d8f3e 0xfac1a484350672) (w 0x28e6231836a886b 0x10d642b84350771 0x1402532c4bf0671 0x2a1622e8a7f897a))))))))) (q (q (q (q (q (q (q (q (w 0xce2545c3090fc9 0x143c2944a99882a 0x2a8e25f8496953f 0x13bc42d8a850672) (w 0x29041dc87ff0692 0x239400689f9035e 0x7c1dd4aa78a56 0x2a9e5538aab802e)) (q (w 0x111c53c84ff092d 0x2abc00b801b003e 0x13b43ff885d10b6 0x2a9c42b84f509ce) (w 0x1544e94aa78a56 0x2abe1de89d390ae 0x13b427788570ffe 0x14ac1f583ed10b6))) (q (q (w 0x13bc3ff43ed954e 0x10d40d7885b1482 0x14ac42b88e51556 0x2ac221acaa713f2) (w 0x6fc1b54aab809a 0x2aac0d781a7069e 0x2425f833908c6 0x1ffc1f689f9128a)) (q (w 0x13b442d83f509ea 0xfb62958aa7086a 0xc242eb865510d1 0x1e0c17185c105fe) (w 0x244c36a86850dc6 0x21043f287cd048a 0x3c4095811702e2 0x5c1388a791562)))) (q (q (q (w 0x216c1f9886507da 0x10d427a84ed0ffe 0x20ac29581870cc2 0x9c655383d713f2) (w 0x215c3ff83f5155d 0x138c27384e910b6 0x14ac553827110ba 0x1b944a1891284e3)) (q (w 0x182443287f9048a 0x138c42e81710f9a 0x272c092884110b6 0x29bc0b5816901e2) (w 0x8a40e480410012 0x27e4415852b030e 0x2a1419c43ed84e2 0x217442d84358702))) (q (q (w 0xfb43ff84e909de 0xd240d781ad0376 0x9c44fc852b06a6 0x26140b543ed803e) (w 0x2b5c0d746d5803e 0x1fe653f83388f07 0x1041c38783069e 0x216c36a8a6f0876)) (q (w 0x139c27687ff10ba 0x14ac1f6885709ea 0xd3e00f827113f2 0x145c260859d0ad9) (w 0xe54304849b0b66 0xd9c111822102fe 0xd7c0d781ad0666 0xec00483f5076e))))) (q (q (q (q (w 0x216c092860d003e 0x139c27687ff10ba 0xec42b800909ea 0x14ac00f834f076e) (w 0x14aa1a7c27113f2 0x28e400643878c1a 0x6b40df834f0a56 0x215a1f6c9f9070e)) (q (w 0x13d442e885b086a 0x9c429584e909de 0x126c27f893a886b 0x216c1fa8125088e) (w 0x215c27384ed10ba 0x10d43ff8a6f00b2 0x241c381af07da 0x9c44fc852b0076))) (q (q (w 0x4940b541af869e 0x216c2768982870f 0xd3c2958a6f070e 0x260a1f6c009035e) (w 0xd3c1f687ff09ea 0x18343c143ed835e 0x14ac4fc81af0082 0x8e20d7c3ed04e2)) (q (w 0xd3c1df43ed8306 0x25ca21ac1af002e 0x1e64312846b0a72 0xce436983a90d1e) (w 0x112422e84631226 0x210422382b7048a 0x5c409584950f9a 0x5ac432886710be)))) (q (q (q (w 0x1824301860d14f2 0x13b43ff885d10b6 0x10d442b84f509ce 0xd3c0d780170036) (w 0x14ac4fc882b04e2 0x840d7c65d030e 0x1402138c16b130a 0x5ac24982710872)) (q (w 0xd243fc4271801a 0x215c1df83810872 0x3413887ff09ea 0x21a42ec837284e3) (w 0x21042508963048a 0x10e41a489cb0a02 0x5bc3f283bf06aa 0x1ffc0b5816901e2))) (q (q (w 0x216c27684ef10ae 0x34330865d04e2 0x182443286111056 0x155a138c60310ce) (w 0xd3e2d585b10386 0x158c2b9857510c6 0xb9437386890ece 0x2b321b9c6610612)) (q (w 0x194432a857305fe 0x11b420b837310d2 0xd5c1a683390a02 0x2a6c40b81d3077e) (w 0xe241c0884110c2 0x2614249812b0fca 0x215c42d80f1007e 0x13ac0b5816902de)))))) (q (q (q (q (q (w 0x9c442c898109e2 0xdb40d78661001a 0x1174231833884e3 0x10d60b7850686e7) (w 0x103c21dc4730671 0x14ae1b2833888d7 0x21a434785d913b9 0x2aec48986510da6)) (q (w 0x210454382510476 0x217c15b81911506 0x1824306882b10ca 0x218440b865d0c22) (w 0x11943e688670892 0x27fc280815d02e2 0xcdc1d383a90706 0x21641db803b0666))) (q (q (w 0x1641d889d309d6 0x1a2613884ef0ffe 0x80429d83a30b05 0x1c040be83450a4e) (w 0x19cc33b86a90eda 0x28400086710cea 0x244c14b80fd047e 0x1cac36b874f0916)) (q (w 0x1a3c34286870d7e 0x6c436086c30d8a 0xc3c0e4818511e6 0xbdc17e831305fe) (w 0x64430488650cc2 0xadc31c860d10be 0x180c43386111056 0x1caa050c4eb10b2)))) (q (q (q (w 0x914245891314c2 0x1f34050884101fe 0x5bc0b887e509be 0x10441eb88d50106) (w 0x140422385090942 0x219442f819106e6 0x1844304860d1056 0x18434483970ab2)) (q (w 0x16402a89d3102e 0x13ac27788590ffe 0xec401d836d10b6 0x111a050c271076e) (w 0x1a44371420186e6 0x160e0e986610917 0x2194338c2451055 0xa1413e867d0556))) (q (q (w 0xb8411d8085012e 0x19840e983090b06 0x1f944958861035e 0x160e3008866850b) (w 0x2894431467390be 0x158c287857510be 0x23dc34287630aca 0x169a33ac3b706da)) (q (w 0x14e42ba86450ef2 0x83c2d8836b10c6 0xbe417f831f0412 0x94443286750392) (w 0xa144208a871236 0xec32e850902e2 0x130c250838910c2 0x13dc23f892b0926))))) (q (q (q (q (w 0x205425e83390982 0x26044e9805500b2 0x2841c0848f0402 0xa161d88271076e) (w 0x260414284ff02c9 0xedc24784930402 0xa16050838104e2 0xab43b187ad05a9)) (q (w 0x184c28782ab0aca 0xce41b4853710be 0xfc423588650a32 0x6bc24d89110106) (w 0x21841db803b06da 0x274c02a88590712 0xdcc4c0815d0762 0x141c05083810a02))) (q (q (w 0x126a16ac271050a 0x74c42082fd0106 0x274c0ae82d50392 0x14041b98981102a) (w 0xe0443082850a0e 0x9c41d880a10712 0x1ffc1fa89d28143 0xa1627184e910b6)) (q (w 0xb5a050c0a10019 0x194443442d582fe 0x19d61d3849a88d7 0xf2c33bc57312e5) (w 0x1e6c34287ab0c7e 0xbf442046878cba 0x1e14344c23b048a 0x15a431f87a90d1e)))) (q (q (q (w 0x14ec43185ab0ae6 0x176415b86870c42 0x24ac1ca87cd00be 0xccc1b381710942) (w 0x26141af81650936 0xec32e843f0032 0x217427a87ff04e2 0x20ac276885b09ce)) (q (w 0x219c30488650c22 0x2164306885f0c06 0x1a1e050885709e2 0x1a461d3848f0401) (w 0x1a4424d815d0a0d 0x1b4e21b85008d7f 0x216434386910d7e 0x13c43ff885d10b6))) (q (q (w 0x215c27a84e709da 0x2102050c2710142 0x1b4c24b427183a6 0x15401046878142) (w 0x26042788857128a 0x2840d7868710b2 0x2841dc4687801a 0x216c276869190ae)) (q (w 0x14ec33b46878d0e 0x1ea4310863f0a72 0x205a33bc65d0f32 0x15c40e481e911e6) (w 0x143c12288611082 0x1b043c085bd0b82 0x1f3415b86770d1e 0x219c42f81710bb2))))))) (q (q (q (q (q (q (w 0x59443285171056 0xfcc30886030c1a 0x12fc10083d70922 0x1ffc42e885b1256) (w 0x1a4427a84e709da 0x25b434384a10142 0x12f453242018142 0x216c42c835107e7)) (q (w 0x13d427684f10ffe 0x19da1a8c2010142 0x25d43e6868f056e 0x21a40c885d902e2) (w 0x20ac43288670a12 0x180c21c896310be 0xd241a986110c12 0xbdc42046778942))) (q (q (w 0x1a4617f83090d0f 0x16ac430857510c5 0x188a35fc5730ad6 0x1b4e2ec86c188a6) (w 0x18141558867055a 0x25d43cd81911056 0x1ea43d5868f0d0a 0x145c34886bf0c8a)) (q (w 0x21941b3834b10be 0x1f341fb80830672 0x127c25e84bf0fca 0x216c495816f02e2) (w 0x21644c384eb02ca 0x29044e988170cee 0x128427b81af0cba 0xd4442b83bd0032)))) (q (q (q (w 0x216a0d7c2010142 0x2604277834907e6 0xd4442b81af0ffe 0x644a241af8402) (w 0x13ac42b885b077a 0x10e442c898109e2 0x80405081af0a02 0x8dc0bf8234835f)) (q (w 0x5ac142849e846b 0x13a43ff8355130a 0x215c271885b0142 0x25f4100885d09ce) (w 0x143c43040a1835e 0xdcc28041af90be 0x8de1de88568403 0xa5a142cac30abd))) (q (q (w 0x8b21a8c5270ec2 0xe3c24f44e783d6 0x216c53780cd130a 0x110c27a84ed0ffe) (w 0x13bc42d44e98142 0xee40af83890ffe 0x13a442b8509077e 0x28421e8445001a)) (q (w 0x1f9449e884089d3 0x130c24985d911ea 0x28422184a11256 0x1844415800d09ee) (w 0x217c287860310ce 0x216c30488650c1a 0x10f400685010cef 0xee427488610142))))) (q (q (q (q (w 0xefa006c0a1088a 0x13bc3ff8a6f009e 0x360508445001a 0x261424d8677093d) (w 0x13b43ff885b019a 0x2184006885709ea 0x36050844309d2 0x284249815b0a0d)) (q (w 0x13ac42d898112fa 0x191221ec00d10b2 0x2842222c65d14ae 0x19f443385d708a6) (w 0x1a14432879b0bfe 0x191422287ab0a1e 0x217c03d869112ee 0x741b3834b0012))) (q (q (w 0xdb432e815f077e 0x1d443e6838910c2 0x2841c58a631056 0x139449584a11302) (w 0x215c1c084bd0672 0x25f426187e509e2 0x13ac42d843d0936 0x158a222c00d10b2)) (q (w 0x74c3d884e99596 0x2a2434888410c8a 0x16440a88e900f6 0xd941b483bf12ee) (w 0x28432e84450a12 0xe24430836d1302 0xce4272892b0942 0x13c442b8381097a)))) (q (q (q (w 0x126c4be84c30fca 0x2164275885b087a 0x274c53b443d801a 0x298c21e807d01a6) (w 0x2604050838b0ea2 0x13ac42d84f110ae 0x2aba21ec00d10b2 0x215c4c080a100fa)) (q (w 0x10f4006885909e2 0x58400e83ba888b 0x111424f4161930a 0x215c4c080a102c2) (w 0x2164275885b09e2 0xf02006c43d001a 0x1ea432240a180b2 0x2a3437a41618d1e))) (q (q (w 0x8c1ddc3310002 0x22606e808b0112 0x22e32682830bf9 0x5f221ec25705f9) (w 0x122c172444592ba 0x105c328448b83a6 0x197620784968bfb 0xc7a27cc4f906c1)) (q (w 0x26f233bc64d0506 0xe241dc467d82e2 0x1a3e26086548d0b 0x54a33ac675093d) (w 0x1a7a348c4f3013e 0x1ed431146bf8f5a 0x1b5e2ec86d58cc6 0x1ee2371c8d309f9)))))) (q (q (q (q (q (w 0x198c24286e793be 0x138c33484a70deb 0x182430685168e03 0xdbc1bb83ba8ec3) (w 0x125c01f839486df 0xeb42cd43778936 0x1de609582f68ec7 0x1e062b282df0b85)) (q (w 0x58624281610e51 0x1ca629c85d70c3d 0x16ca3c1c5750abd 0xc940a947858a8e) (w 0x1afc39547b18212 0x42424487b10d7f 0xf841ec83ba8e57 0x11d4237833887c3))) (q (q (w 0x10ee236843a8f6b 0x1fe61ba80f50911 0x16cc2d5820d0ec5 0x1d9c3bf872e902b) (w 0xdd43b3c565090a 0x9e414182f491ab 0x23ce253848891d3 0x23aa47acad50459)) (q (w 0x252c27e48f7807e 0x552489c4871223 0x1e22352c6630d4a 0x24ee39885bd0e86) (w 0xdf434086f10e15 0x163c2b5470b8002 0x1b6c392493d8706 0xed24a2c2950db7)))) (q (q (q (w 0x1e7e390879f0e1e 0x13f24aec9970529 0x55a390c7211192 0x54a464c42f1322) (w 0x12a4371496d8d4e 0x25d64c9815292e7 0x1c9237ec6fd0661 0x1ec23dfc6630f7e)) (q (w 0x1cf427e46a78d4e 0x198a4bbc7ab0f5a 0x12d4371497d8f72 0x260e10381ee9303) (w 0x1ee24c3c4a70dc5 0x1eae33187ab0f5a 0x23dc17e47b98c7e 0x265e027816a9327))) (q (q (w 0x14224dec7430e49 0x1a343e049dd82e2 0x27fe33182e913f3 0x1ef43bf87110769) (w 0x1b7637986dc8e23 0x1dfe33182950f82 0xee2508c0a5056e 0xb8a51cc3bd0032)) (q (w 0x5c448b4a578612 0x29e6224850094c3 0xd82388c7110cc5 0x140253fc3b91472) (w 0x2c40a94a8388ca 0x2a261d68500950b 0x10ba546c53b0a45 0xcc2553c73f131e))))) (q (q (q (q (w 0x244424246f98df2 0x2aae2f586509223 0xce4557c38314fd 0x2a8e1c28aa29563) (w 0xcc255cc1090911 0x1ef433146fb8df6 0x14a40da85448f7b 0x1c5c1984ac38a46)) (q (w 0x2b1629c85aa8e2f 0x1d0c3984ad58a46 0x2b5e097849e8e63 0x2d24fcc9f90cc5) (w 0x1c943a185ab0ea6 0x1d0e05882948e4b 0x15b42b580410725 0x27e64fc82e295bb))) (q (q (w 0x1d3a571c38914fd 0xdb42b5474f9406 0x2b9622485089407 0x1b9e33186e7090d) (w 0x2b9e28384150a11 0x1e84312828b0a49 0x14e42d6428b8ea6 0x2ba64b186508f43)) (q (w 0x1492575c5470b55 0x106c0454aed830e 0x233633588cc8117 0x139a3d8c4ef0f61) (w 0x138c47944e7809a 0x2bbe0278a5091e7 0x243a542c3291509 0x138c4c349b99372)))) (q (q (q (w 0x244e2718912930f 0x233fc67f0001 0x19e400046818d02 0x633d80008cf3) (w 0x5f233dc6a902f9 0x1ab40be46a98d56 0x1ab6357817c8d57 0xcb20bec6b102f9)) (q (w 0x1bdc198432d8dde 0x103638d840c8663 0x1a62331c7c10cc5 0x1bcc34a46998f5a) (w 0x1a6e379869a8d2b 0x1bfa357c7a50e8d 0x1e9434b46b18f4a 0x1ade3d286b68d2f))) (q (q (w 0x1e3235cc7a70d71 0x1e9c35446ef8f4e 0xcc63d383308d53 0x19e2379c7970f1d) (w 0x1e5c35546798f2e 0x1bde3cb86f88d57 0x237cc7750eb5 0x1dd435640018eea)) (q (w 0x1bfe39c87188d5b 0x19fa38cc7390e6d 0x1ce437d467f8e72 0x1b4637886d08df7) (w 0x247a340c6f10d01 0x13cc54246f1837e 0x1cae277872a8e37 0x207a39bc669130d)))))))) (q (q (q (q (q (q (q (w 0x27c4291473980b2 0x1d6e22686fa8e8f 0x1c323bac0f906dd 0x5fc51e478d93be) (w 0x295a3c7c59b041a 0x86c320479781fe 0x1e9e4ef897c8f4b 0x16c237ac3750de9)) (q (w 0x14fc22247ad875a 0x1c0408a868f83 0x188c4ca842e903f 0x14040b8847c923f) (w 0x27c61c08a7e930f 0x189251ec3d70ba9 0x3d438d4a57918e 0x2bc62c9834e950b))) (q (q (w 0xe5a579c9e10919 0x2bd61df83b90076 0x16ac2d9820d0b35 0x1954107859895ef) (w 0x2bc054868095f3 0xdb41de4afb82ae 0x19144ab848895fb 0x2bfe18484af01fe)) (q (w 0x7ca580c4af0ff1 0x1e342464b038072 0x2c1e0028134960b 0x195a584c5471029) (w 0x8241194b0b8752 0x16c432b854b161b 0x126a587c5930b56 0xdba588c0f107ae)))) (q (q (q (w 0x1e342424b1387ca 0x2c564d1874c8f1b 0x10ba58bc957090d 0x27c58cc48713c2) (w 0x121a58dc3df08a6 0x247a58ec7890e62 0x1cc43a9491f814a 0xdd419e8523090a)) (q (w 0x3fc58b8642963f 0x156c31f4b218612 0x156e4d184850b7a 0xc591c361077d) (w 0x2c9e1cb8b258076 0x16e42434b2994fe 0x542595c6430f2e 0x104c32a4b2d9322))) (q (q (w 0x2cc618a8654965f 0x10ba599c2070b39 0x5c0044b35814a 0x247e15b891e966f) (w 0x23223cec79d0c45 0x1d7a59cc453013e 0x26342de4b3b8d02 0x1a9607a86a4967b)) (q (w 0x10b42af8acb0e45 0xf7c1ba833d0a1e 0x23345158782967f 0x26b2515c5d90a1e) (w 0x28e400449ad867a 0x2d0e24a88f71683 0x2c8249bc171126d 0x15fc2224b21895e))))) (q (q (q (q (w 0x2be43284b458b02 0x19425a3c5f315f3 0xdb424b4b498be6 0x3fc5954b4b87ae) (w 0xcf42914b2b895e 0x2d3e1418656969b 0x12125a8ca330e59 0xe9c2b5493b9276)) (q (w 0x157c0fe858696a7 0x2d5e0db854296ab 0x1c125acc50f0abd 0x136c19c4b5b8d02) (w 0x82432b44db89b2 0x1a0c3b94b5d8b62 0x17f620a85fc8ee7 0x15d431f4b5f95be))) (q (q (w 0x190c0ff858496c3 0x1dbc2c24b638c7e 0x2d96306834e8b0b 0x16aa5b3c5391041) (w 0xcfc1da4b6986ce 0x2dae289856a867f 0x10b4218806907d1 0x2db61d4839487d3)) (q (w 0x188a5b7c1170935 0x92a5abc61f16ae 0xe7c2af42898512 0x25dc321439f874a) (w 0x1bec3b88b6292ef 0x4bc1c7849c96c7 0xbf418981f296e3 0x2dd6058815696e7)))) (q (q (q (w 0x2b72553caa709f9 0x2dae2898b6b074e 0xbe45bbc27504b9 0x24b25bdc2fd16f3) (w 0x8ec14a4b7d86d2 0x47417c4b7f8dba 0x225c1c1ed1703 0xff2062c0c50176)) (q (w 0x2a8c5c2c49d0102 0x2a8e19b84bf070a 0x207a5c3c33d0859 0x2e261fe881f8106) (w 0x2bda5c5c4630a01 0x12725c6c3330a92 0x164c56f4b8f86da 0x2e4e1ca849c9723))) (q (q (w 0xddc1fe80070102 0x2b742a48516972b 0x2525cbc589125a 0x1c607680ef00e2) (w 0x3be26584c70671 0x15ac2b883ad1665 0x1aac35d81da8997 0x1aee2a6892c83b7)) (q (w 0xa12599c5930ca1 0x126c24e83d706da 0x2e6619e83b4850b 0xce25cdc58b0ad5) (w 0xce222fc46908be 0x16aa238c47908e2 0x2e1424b4b9d8b16 0x16441898656970b)))))) (q (q (q (q (q (w 0x17d41878654973f 0x19ec35b81d89743 0x1eec51985bc8d6f 0x2e9626085009747) (w 0x17ea5d3c1c10b65 0xc6432b42838506 0x14e44964ba98b22 0x2eb610182329757)) (q (w 0x3b25d7c4a10a01 0xf745894bb182e2 0x13f44a584889627 0x2e1e1ef8b869297) (w 0x2e1a5d9c0f102c9 0x83c32a47bf8f7e 0x2ede04e8152976b 0x2ee61d683a9092d))) (q (q (w 0x194a5ddc12b05f1 0x164c5554bbd8b2a 0x2efe1f7899f0672 0x29fa595c3091655) (w 0x238a5e0c3b906ca 0xe045c24bc3881e 0x26bc383837c978b 0x170c13385e886fb)) (q (w 0x114459a47078b7a 0x2d1e5a38338966b 0xce25e3c3371789 0x18da5a4c99f1692) (w 0x740754bc98bae 0xc3c0c24bcb86c2 0x10b40088346979b 0x163c56f4347885e)))) (q (q (q (w 0xe8c5b1458f8672 0x230c2b84b638c7e 0x2f0a5e8c38d179f 0xd2c1dc4bc3882a) (w 0x2e6e1c18b9a97a7 0x238c24e80811685 0x232c27e4b438712 0x137619a84dc9197)) (q (w 0x2f5629f818d0a49 0x179a5ebc5b90529 0x2a622f3c6fb0f26 0x10242f34793874e) (w 0xd9c1dc426f84de 0x179e1c683bc8813 0x9be322826f0c7d 0x2a661fb812d093d))) (q (q (w 0x2bda5ecc3a90b55 0x2aba5edc3390a9a 0x17f419c4aaf8666 0x11ea5eec58916fa) (w 0x1ec223dc333066e 0xea43c74bdf8162 0x2f865ec8af68f1f 0xbf23c7c78f069d)) (q (w 0x1b341254be384b2 0x2f9611d85c28d9b 0xe04291853915ed 0x2f9e1df83bd0676) (w 0x126a5f4c4a11685 0x75c2b24beb87e2 0x2fbe1b68a3897db 0x17025f8c9bd0f11))))) (q (q (q (q (w 0xcdc5c84bf38bae 0x69e0dd81a69723 0xefa5fac3370b31 0xf7c2174bf7869a) (w 0x2fee1ef842c97f3 0x23225fec91b05ed 0x592464c09f07be 0xf7c48f4bff818e)) (q (w 0x233c4e24c018bb2 0x12144f08432938b 0x1ba637482e49807 0x2e125e2c4bf1789) (w 0x301621d8465097e 0x2bd22c7c9630b1d 0x301e199836516fa 0x1b4612586d10df9))) (q (q (w 0x237c3124c0984ce 0x141c239896291bf 0x1c4c3b44c0b8a12 0x303e59e871e981b) (w 0x16aa608c68d05c9 0x196a609c339075a 0x16ac0e18633161a 0xce42078376961b)) (q (w 0x305e04183fc982b 0x164c32886330b55 0x306e10686529833 0x197c60ec4b512ed) (w 0x197c2ec879c983f 0x308e0e485609843 0x178e2f285e31689 0x121a1d5c3ab0091)))) (q (q (q (w 0xf2441645e581fe 0xf4c4194b459066 0x309e1e98838984b 0x22614c1e705f1) (w 0x309441c4c2b8222 0x30b60f482fc984b 0x1a02617c1ed05f9 0xce2618c101020a)) (q (w 0x1404268c4d509a2 0x30d61d185869867 0xbf261bc12b093d 0x16f261cc2f904ea) (w 0x8840d34c3b8bb2 0x12a448941a7802e 0x30fe18a82f8987b 0x8a2620c1e905f1))) (q (q (w 0x2dc0b54c43845e 0x1441e04c45824a 0x23d40d6822c988f 0x2fec1ef89e29893) (w 0x312e00f822c93c7 0x125a532c41514c9 0x89a626c49d0102 0x27c5004c4f83ea)) (q (w 0x2e765ce843a9403 0x314608a816f02cd 0x314e20a840f0935 0x184a62ac059077d) (w 0x29b262bc5150baa 0x12a44884a6d8e3a 0xcf43cf8b8698b3 0xf7c5798b868f3f))))))) (q (q (q (q (q (w 0x12344f0842c95e7 0x316e00f8c5493c3 0x15c42b683a90725 0x312462d822c98bb) (w 0x14ec52b4c5f80b2 0xe9c2954a578eca 0x6b2295c3bd077e 0x6fc0d64c618a6a)) (q (w 0xbe403f82f498c7 0x319e10485b098cb 0x31a607a84ef02a9 0x31ae4b3834b0671) (w 0x31b62e384130bf1 0x31be40683d3100d 0x126a56ac8db15a9 0x82c0224c71933e))) (q (q (w 0x31d641185bc98e7 0x2263bc27904b9 0x16c263cc07b002a 0x3241c34c7b845e) (w 0x31f613a831e870f 0x1ec0044c7f8412 0x320e2be86409903 0x290a642c1e716f5)) (q (w 0x1046244c8780b2 0xd4e1df83bd06a6 0x260e2b889830ad5 0x592644ca950ac5) (w 0xcec2944c8b8192 0x323e5658564991b 0x2a3a648c3890ae1 0x17020c5c1930316)))) (q (q (q (w 0x15cc2b74c93848a 0x26342e04c9586da 0x32661228292992f 0x159464dc1b90e99) (w 0x19341414c9d8a52 0x1936107859c8507 0x5aa64fc5d90c7d 0x1272650c12500fa)) (q (w 0xbda651c117099a 0x104424e4b7396e6 0x34a652cad707fa 0x1902653c003000e) (w 0x10441fe4a7d94fa 0x2bdc1b383be9953 0x13145978c709957 0xc0c1704b2f866a))) (q (q (w 0x1422181c321047a 0x2f40044cad88ee 0x32c602a8a2e995f 0xcc6198871507a9) (w 0x15821eac5970cad 0xd822cbc1d30a1e 0xd941b0471586ce 0x32d62a685aa9967)) (q (w 0x32de2b683a90ae1 0x217465cc3c710ad 0x32f61ad80209977 0x20aa363c6c70429) (w 0x6444cd49d593aa 0x32fe058842e9337 0x15b2660c11502c9 0xf1c4034cc38b1a))))) (q (q (q (q (w 0x218a406c80d1002 0xf4c42e4cbb9976 0x137a663c863198b 0x332628085090286) (w 0x32dc2b6864d05f1 0x76433f86bc8c9b 0x332e02981688d7b 0x4944dd4ccd817a)) (q (w 0x333e22789129377 0x5c01b8c650011 0x334617c8229044e 0xdc59b4cd383ba) (w 0x210a59bc229044e 0x49c17c4cd58792 0x124420883fe99af 0x194c20d85f88923))) (q (q (w 0x188266dc65719b3 0x61253ec65f14fa 0xf2c42b4cdd83ba 0x2cda670c05719bf) (w 0x33843594ce3845e 0xa6c6718863045a 0x210466e82f505f2 0xb140c28a0d1332)) (q (w 0x3374632890f0582 0xb1450689991082 0x29f2359c90f0582 0x89a53ec5750a76) (w 0x6143598209053e 0xb04162884119ba 0x1ace4cc8a0d121e 0x176453e85b110c5)))) (q (q (q (w 0xbfc42f860b10ca 0x614107820910ce 0x33861e4885c94fb 0xb1453e4ce382e2) (w 0x26fa53ec27b055a 0x89c11581e700a6 0x6f418f831d02da 0xb4452583210382)) (q (w 0x1acc53e89d51056 0x2b4a18ec27b0c72 0x6b41134a4b80a6 0x61410282091496) (w 0xc7416482cd13aa 0x275a18ec6b304f6 0x89c116822f142a 0x21044ea818519ba))) (w 0x525c82b0642 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(6,95),(56,65289816507438526505386137),(68,693273021172001792512934199306),(69,136355885326525),(80,932356186829086879),(90,1612416766616289350),(98,118207768879242),(113,835670),(119,121510733349021),(162,138546586230899),(164,121508719665298),(176,2596457946921700691196017059119164),(190,222104838832168),(197,31131758528153741401669642),(211,100067437764751),(212,1103514963975757970),(215,128658296430691),(220,3416427),(237,32038452888361113923944458),(256,123709823836364),(269,3121467),(282,16107577518),(283,13557153870),(311,7707632599821051413454918989324364),(312,102261762416683),(321,1103514964445528253),(322,7505387898412236316570225952514146),(324,92484965279565451658190866),(325,8681188259586815428834305442832439),(361,136351858475160),(362,1116994424494465176),(385,11585118260682304167978),(398,69520208330351091848667199),(406,14462531112454274269214),(408,504455940461412428),(415,12322848427437011320839),(419,846849518089057878094811643982),(423,1117025214578606280),(424,257522660594037598166517596182),(425,64987400576084182874284166),(439,3357685767219580125190),(441,123709622509772),(443,8634067138824709456076),(446,3911088088881178435594),(451,986406526565638286),(463,1630361895557636173),(469,111611974099082),(477,378344151349018630),(490,1139531665762648237),(496,3357699280217552535558),(500,6937420966373282454330931436748870),(502,131953543487656),(505,123709890977992),(516,128106997825737),(518,124523639479311455545344020),(529,8929070911221921120426),(538,123709823377565),(541,136904298930380),(542,1094477526070542490),(546,378344153630998568),(559,136903762043084),(560,119311441690777),(565,134156258082940),(568,136903761952921),(573,1117015867454570701),(581,3947882487940049657882),(584,1089992620019769490),(604,3542193746401240383516),(613,9298240006267967611082),(616,123709890822301),(621,139103053611165),(622,8265136760399987286172),(627,1058442130840871051),(628,1914089222441615402),(636,569517102945257209550647640198),(661,995414828889268366),(685,4650209049288385189583074884517069763633700946),(705,1892472),(706,14610325769466728251436),(711,76473708765686172778922184),(715,109412029912708484048576559),(753,4612231018311314153512),(754,104575551798932480008347677),(755,129206508961931),(766,139104060383445),(806,76171182131347188388020378),(814,990912329109119178),(817,237503102304318),(824,100063276130355),(825,983142),(826,120410617782426),(827,1103503417425625244),(828,218254266155014),(829,213308745809960),(830,1013412731167121555),(831,222652312666118),(832,224851335921670),(833,224853617901608),(834,129207314800838),(835,103366039650362),(836,765696606766293043),(837,3514655),(838,3547451),(839,1139544861244612796),(840,10551929457416385806361),(841,716156463526002822),(842,3547417),(843,3186971),(844,3416349),(845,3547421),(846,3383583),(850,4722789871266558107677),(851,38689094625415645897154582),(852,216057524879400),(853,218256548134952),(854,220455571390504),(855,3187043),(856,3187015),(857,101715430023231),(859,17531343052985563827470346),(860,3219755),(861,1139547611097555145),(862,17531121683048928624328710),(863,2842911),(864,113643749955257344492765209),(867,4722789855322632962086),(869,3547439),(870,14757656497436332810258),(872,25390246378244885212192786),(873,930969599781064652067789275161),(874,38690090862203211029659704),(875,316950433453550339013697060920),(877,2810167),(878,3547447),(880,113810124955694),(881,4722803383716721393726),(883,38689094629935189986885658),(884,12802319643320634392602),(885,118211392823431),(887,3219829),(888,136355079839911),(889,3252597),(890,316944992291134308760995618878),(891,26642907212),(892,3285353),(893,27179778124),(894,27381104716),(895,3318099),(896,4612122917624525439038),(897,114852675792884724251983932),(899,921139219441970303187357958226),(901,32039412254177976394006534),(904,4722789864670293966910),(905,3514703),(906,1049465171377447046),(907,22750593100),(908,3318109),(909,1288077325875011610),(910,3383639),(912,12655042948649678766168),(914,12655551931824233791558),(916,13873055053439984148568),(917,3394610777814538117142),(920,3514715),(922,1139543212648317130),(923,563003285842886718),(924,70729798241776068778418319),(928,3514721),(929,93694961032856553415655455),(931,1544791853705740358),(933,932333094467453063),(935,2941263),(936,87421443301514),(941,1824024375511933004),(944,1859799),(945,1135037413930541228),(947,264948790558054204299589271594),(953,200664362090536),(954,27506161805062801123926022),(956,986391685037965471),(957,3088753),(958,3481969),(959,38689094494807957900247062),(960,7505387856700126030729720984199195),(961,13356005721448725102666),(962,136905372786864),(966,12359741918334014865482),(967,76171477306278366437531848),(969,121510599155912),(971,94905288935628472513347613),(974,316950433453554841513812787256),(975,284757342343890301735884415050),(976,132506990280809),(978,11622025295916583190588),(979,190773858123838),(981,209465555796030),(982,132505983885488),(984,1288079525166702614),(986,123709622419609),(987,3383667),(988,38690238436163497690366014),(989,230906032537662),(990,233105055793214),(991,2596433186609757704566984049025086),(992,36573880323514957748928556),(995,1761334),(1020,856686849419560108616812060701),(1030,1080987069696950302),(1034,1135039612953886941),(1036,13355960682153647882282),(1037,129207784136843),(1038,166037933244458),(1039,1053958323832209555),(1040,16175136877),(1041,3039591),(1042,87421510336535),(1043,9298086821201158496334),(1053,129207783759915),(1063,1139545411738575036),(1090,2039894),(1112,1058466323049865370),(1119,3383655),(1120,284758550088974162865238171686),(1121,113813010866315),(1122,9150621011627119288416),(1123,3449209),(1124,284754622150102193027667976217),(1125,13909421545661928276056),(1126,13872496542763753201752),(1127,227057741840446),(1128,3088695),(1129,194072393007166),(1130,264948790558054204299589312554),(1131,3383611),(1132,131951999328286),(1133,3481959),(1134,1914086473058533414),(1135,38690090808160015501213752),(1136,316949224343254281396377288766),(1137,1058466873409683663),(1138,127008023109834),(1139,1761394),(1140,134702725243050),(1141,113813010735243),(1142,120960977592459),(1143,3547423),(1144,1058448728514674830),(1145,12765709902292852490266),(1146,96218677321870),(1147,13892804747),(1148,1094478076094898346),(1149,235304079048766),(1150,423364206046470166),(1151,13892698183),(1152,846779546229530771),(1153,114852675792889122835365948),(1154,131956429242426),(1155,1360143716475920431),(1156,720663361822507143),(1157,1966177),(1158,11677458491),(1159,12215107647),(1160,316941969976585272188461531210),(1161,38689205310399632647012378),(1162,10551960998558776647711),(1163,932333094467477639),(1164,1360145915499208751),(1165,1094477525801844870),(1166,968374535870169230),(1167,2596448045819238029366478682644505),(1168,14020088512500382261301),(1169,38690090848700109802897464),(1170,8707921645472109117579),(1171,139104596893867),(1172,88521223381088),(1173,121504357154906),(1174,139104396075240),(1175,123708548317337),(1176,103914385932346),(1177,3121505),(1178,1139513522008596634),(1179,1013428124329910414),(1180,932341340871843994),(1181,287236849347507371761057022026),(1182,1139539913509298381),(1183,3481935),(1184,2744623),(1185,3449143),(1186,12654745688531666354198),(1187,15101239507),(1188,3383643),(1189,316941969976585272188461465626),(1190,3416379),(1191,2580767),(1192,16912490593),(1193,1134995627320746113),(1194,102814874558598),(1195,3121499),(1196,716158662817759366),(1197,87421711769734),(1198,10588710352276196573206),(1199,986406530055225478),(1200,139103321718937),(1201,139103322218696),(1202,120410147479630),(1203,1139531116141191322),(1204,139103322202272),(1205,3481903),(1206,4722789855321559089174),(1207,932332543839166598),(1208,129207314800782),(1209,38689205319406831901589533),(1210,232759326963731768409197854742),(1211,316950433269001833483577524284),(1212,136343267500057),(1213,2040035),(1214,228707009282110),(1215,129207784038539),(1216,38690238350587407786033181),(1217,8670987639222433071242),(1218,120407194820742),(1219,614086269680433218555158470815),(1220,35063092006408789468790858),(1221,3383607),(1222,3416435),(1223,3449175),(1224,2810143),(1225,932347939149660299),(1226,3088727),(1227,932332544376094859),(1228,10603716667),(1229,4722830405312472080431),(1230,188570405298214),(1231,139103053766856),(1232,9150593984536427307062),(1233,3416445),(1234,172077059768360),(1235,932341340804694166),(1236,932333094467485835),(1237,932341891634380959),(1238,255044061096568093988077387798),(1239,26038927436),(1240,824254950485975182),(1241,990912325216264334),(1242,788217906391629963),(1243,720663361889591342),(1244,6715335502892288696378),(1245,986376289995923603),(1246,3514711),(1247,5903674260049710071866),(1248,1859767),(1249,986391133402873998),(1250,316949224232528776009641082936),(1251,842269349062525062),(1252,8080624275417260540046),(1253,102815008776326),(1254,1058448728581857446),(1255,788217356300238987),(1256,842269348257251467),(1257,87420973473870),(1258,12215238719),(1259,819742552953045055),(1260,1062978718233223343),(1261,986402131471908998),(1262,123709554942105),(1263,3416411),(1264,232760233695066539720165605402),(1265,284754622187009192525403045914),(1266,16644055165),(1267,139103322177736),(1268,127008023109774),(1269,70730241089747271422206090),(1270,16644055153),(1271,16644833409),(1272,8486488679886425268424),(1273,1544791853705510950),(1274,257522661479598424338324570134),(1275,113812742463627),(1276,38689094494810157191938074),(1277,2287648496958841339926),(1278,932353986195079302),(1279,38689094494809606832078874),(1280,28413003779752413135888409),(1281,129758144512075),(1282,1040432130981970062),(1283,8929260079443331440723),(1284,842269348726947979),(1285,133055537406035),(1286,11678236735),(1287,13208413754460270542886),(1288,316949223531480426020239458329),(1289,8633787858466026315806),(1290,1966159),(1291,8634085096041432768608),(1292,1094495120404332698),(1293,8265123215508995563547),(1294,8486340030308973068315),(1295,576512433510932502),(1296,132505715417264),(1297,9298167939323382202461),(1298,1085494518286459078),(1299,129206173802669),(1300,3383659),(1301,309521584070648513799190675530),(1302,3449191),(1303,127007485706375),(1304,932332543839166602),(1305,3449203),(1306,933974),(1307,213856219643910),(1308,13893189767),(1309,623996742093032377855052742828),(1310,1099011914909237331),(1311,623996742093032377854448730280),(1312,113813010899103),(1313,118211392684167),(1314,1139543212648317098),(1315,118211392954503),(1316,716158662750707862),(1317,6715425583133321584703),(1318,8634062630277010899082),(1319,579422134822602597914417160330),(1320,120410415939723),(1321,139104060407925),(1322,101716705263788),(1323,109714741041508151481532472),(1324,846779546565034131),(1325,7933032288087505485959),(1326,139102985822269),(1327,1139544862318485724),(1328,1013423726283399303),(1329,100615985488010),(1330,1013431426891849928),(1331,123153356161078),(1332,113810661818503),(1333,13651153631026661179442),(1334,12655042961844489355320),(1335,118208171532426),(1336,132506990731465),(1337,932356184345927835),(1338,788217355763310730),(1339,113809588076679),(1340,15101296729),(1341,102816753819802),(1343,1035945575932575944),(1344,1053944579265749130),(1345,136904298954967),(1346,10551947485560401289245),(1347,8633918497494601515146),(1348,130307229155533),(1349,85770296074299),(1350,13208413754460270772294),(1351,1918659564040838266886),(1352,32340684347767820887670790),(1353,113643749955256794804297784),(1354,2973999),(1355,2580783),(1356,1094495119531794579),(1357,8633913992245169733770),(1358,8264857503134874009750),(1359,13208386729563971436582),(1360,1044962122311188519),(1361,8929282601297611768013),(1362,990912328639144095),(1363,316941969976585270539126980630),(1364,1139531116342493384),(1365,1139547611231781084),(1366,93695551328666912121282582),(1367,1058472370632253645),(1368,8671005660219757420744),(1369,986406529451647123),(1370,950347492976967827),(1371,118211393175753),(1372,104575551798932479471476767),(1373,1117027414004408500),(1374,1139531664621740211),(1375,1139514622124392616),(1376,139100906021032),(1377,108816532174566936611143750),(1378,16175169641),(1379,139100838338653),(1380,990912328639144083),(1381,3481963),(1382,267427389981714209783853432858),(1383,139104060407989),(1384,130303873360014),(1385,103915594293390),(1386,15680817959912600256582),(1387,986403780672577675),(1388,8486322025257252348046),(1389,8633913992245169840270),(1390,8707921672962785788108),(1391,9335169527061367455956),(1392,94904919870141509616984090),(1393,8671005662968670707912),(1394,15100805209),(1395,15101239456),(1396,1139544861982859464),(1397,136905372827879),(1398,1612380482799722594),(1399,120410416078987),(1400,9335169526511208865992),(1401,2332732148481149351820365128089626),(1402,1053962173465329862),(1403,1135039612953886924),(1404,9335151511563212128460),(1405,123623217016592192866869258),(1406,13892698187),(1407,316950432973840415854866948125),(1408,856692290065372727563801321501),(1409,1053937981860438159),(1410,12359741917783655006234),(1411,8043618171440365387911),(1412,9298280541963685781725),(1413,1139531665762771132),(1414,626472924403067043765988761774),(1415,9335137995815588044974),(1416,120960976576539),(1417,4243161010154322354182),(1418,3121511),(1419,14056842373115293614106),(1420,232760536037206414168659542038),(1421,2454456316664039130489589294383129),(1422,13687907491641102581786),(1423,17780534069267299817583672046115242063),(1424,316950433268988321034756644893),(1425,8486466158039527440518),(1426,8486466158039729242251),(1427,579425459663930110101102878920),(1428,70730646931632093518201032),(1429,517286693199637728055689100903967705489437),(1430,1544786351315173398),(1431,1139531116543705242),(1432,1139544860908806301),(1433,1139544862318362829),(1434,103366736668787293322403865),(1435,792729753094414482),(1436,36573474423086641649541145),(1437,198463056855046),(1438,1878064824006230098),(1439,2332744531810993868252225357930575),(1440,113813010661514),(1441,129207382008015),(1442,123159128227894),(1443,76473745650166570851860680),(1444,9335174027361318961352),(1445,120960976576587),(1446,13208337187768711700559),(1447,1139545411738632373),(1448,3039579),(1449,1062978719844114637),(1450,7383693401798483610300883088785451),(1451,931039717589282765553613455448),(1452,13355960682703672369226),(1453,179771359182854),(1454,1139543212715376813),(1455,9335169527061367455961),(1456,114852675792886373922201692),(1457,940873120095325174620853338196),(1458,1117025214578483400),(1459,16174129257),(1460,132506990485703),(1461,73450951463264434129682638),(1462,1067481768373346442),(1463,990912328638914717),(1464,1058466873409495179),(1465,76473192009122789901680778),(1466,10551960996359753359391),(1467,1089975025887764626),(1468,73146911988722182323912850),(1469,8929066404872709161106),(1470,1139543212648243401),(1471,15975686546254390026262),(1472,846779545692643467),(1473,1058449279075721355),(1474,8929215044004330766538),(1475,846785747288966696202599587919),(1476,73148646126798443791212718),(1477,123709823836361),(1478,1135039612953878729),(1479,120960977158219),(1480,9335169527061703000269),(1481,70730278001249820706291850),(1482,599233709292125307270466224332),(1483,626470808782878213465056051401),(1484,12322888963682485264458),(1485,1085496717980852429),(1486,9187564045425740357849),(1487,1139539913106481325),(1488,1139547609687875765),(1489,38689906390261073732845630),(1490,139103322202328),(1491,132506721919145),(1492,1139539913106366621),(1493,139104396075113),(1494,97318457401512),(1495,15101263965),(1496,8302007711854551572630),(1497,87971601760283),(1498,1139544862049927341),(1499,86441664369585258934517785),(1500,130306826453197),(1501,986391685037899935),(1502,1139544862318100653),(1503,76473745663681217957617864),(1504,1035947225669820618),(1505,1058466323519676623),(1506,73148314107924214735036621),(1507,8929215044004330725581),(1508,1121523865061097589),(1509,569517707961641409315949715604),(1510,1139514622124327080),(1511,1058470171139195019),(1512,129207784562827),(1513,127007486197961),(1514,13208413748962376736809),(1515,767558189680284468151704805398),(1516,132506722083019),(1517,9298280541963685626060),(1518,1139543212648243404),(1519,10551947485560669921311),(1520,1135039612953886923),(1521,1094477525197996179),(1522,1666430276136091730),(1523,7261726632733512537841696343122018),(1524,129207314800733),(1525,990912328840200339),(1526,13355924648406880313355),(1527,13892640843),(1528,3039575),(1529,1666466560019677234),(1530,1080994218402029740),(1531,113812943519879),(1532,103367400751576146292432918),(1533,103367400751576146292432966),(1534,8965964399367460831366),(1535,824246703410593939),(1536,21270183533375360018037615293094092825),(1537,232760536037201907819716591638),(1538,75264561508572668794405066),(1539,9335137988668561154249),(1540,35364179619037747706486802),(1541,139104932864160),(1542,2974031),(1543,1544798451580813394),(1544,15975159623998677270554),(1545,1085495068377907400),(1546,70730278001255868154872008),(1547,1089988771796639923),(1548,9335174030110165246157),(1549,1139544858761240749),(1550,316950433269001833483308859421),(1551,309520072249205630018213347357),(1552,309521584070553927758970847288),(1553,1630397080600928354),(1554,131956429209654),(1555,131953609941046),(1556,846779546028163211),(1557,716158662817693830),(1558,1058448728716075162),(1559,1058448728715903115),(1560,1842004685268148230),(1561,123709555277981),(1562,1639378441600868396),(1563,986403780672577695),(1564,102816485294234),(1565,13651153631026661310546),(1566,38689205305894383349112858),(1567,1139513521471725722),(1568,1058449279075868826),(1569,1085463729074946190),(1570,986375739837407374),(1571,932356186829086859),(1572,8486322025257252274310),(1573,896312544523829383),(1574,120960977551507),(1575,70729023428980979902234762),(1576,1013412731167154318),(1577,120411087610010),(1578,113812742463647),(1579,614092012594657280801826586802),(1580,316941969976580766939164000285),(1581,932341341341606023),(1582,8670987648019868237962),(1583,8486434619096563007647),(1584,896316392680513670),(1585,1049465169229701254),(1586,103366643761299),(1587,132506990387373),(1588,1288079525368029213),(1589,76473081472792229632860314),(1590,136355885244596),(1591,131956429013022),(1592,1139531116342476954),(1593,97317249196170),(1594,1616856045618741330),(1595,1103514961828012178),(1596,98416425296010),(1597,132506990272685),(1598,1135011021960085660),(1599,1135011021960126620),(1600,98416425255046),(1601,114852675792886373519163437),(1602,73146911988719982226849931),(1603,968387731083485319),(1604,1364650067902414890),(1605,968361891486449811),(1606,1612398074918617126),(1607,1914088672081821738),(1608,1058470171944542378),(1609,13651113095329265180727),(1610,129204025663563),(1611,1878064824006098994),(1612,93695994050526330485137446),(1613,2974055),(1614,32342566145363964701524006),(1615,114852675792889122835497052),(1616,986404327542382734),(1617,1139531115805270173),(1618,599229175598864247485581377675),(1619,963870386017198219),(1620,1089992620221554834),(1621,76171219020321291960393870),(1622,136904298463385),(1623,716156463526068362),(1624,127007485845639),(1625,1035947225669755014),(1626,136905372827849),(1627,129207784546474),(1628,13825351777),(1629,16107962574),(1630,569517103203583678677785886855),(1631,103366625961301253300871199),(1632,842261101920100502),(1633,1085496717980573866),(1634,1835121),(1635,1966304),(1636,76170628652458287556034715),(1637,788217906391597191),(1638,788217906391621767),(1639,316949223642183424405699969050),(1640,846779546095444138),(1641,846779546095444141),(1642,113262180704314),(1643,846779545692659851),(1644,76473708765686722266103988),(1645,9335169527061367193780),(1646,842272098110234792),(1647,1687665),(1648,1835087),(1649,88521357598799)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2551980,get4 s2551980 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2551980 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2453ec67d19c1 0x8ac0f3805313ae 0x21044ea86b3044e 0x33960e0882b0642) (w 0x339e05b812302d5 0x2192484c9090d65 0x113c4f18913147a 0xf2442b8a5b10b2)) (q (w 0x5c442e80210676 0x216c3f284af1212 0x197c078812b022a 0x9fc2ac85150cc2) (w 0x9cc1658867017a 0x21043598ce51496 0x2417b882b0642 0x292c139822d03ce))) (q (q (w 0x2104359831d19ca 0x24264ea882b0642 0x2424489c04d14e9 0x9cc48086b313aa) (w 0xc844208ce51496 0x240618e86b31056 0xc2425a844f1841 0x5c4484c7e510ba)) (q (w 0x59442c886502da 0x296442086110c16 0x1acc05f831d055a 0x28f648082c910ce) (w 0x21941ef85d91641 0x216c308860b10b2 0x44409288410fca 0x198432f8a3d0246)))) (q (q (q (w 0x240416488670d66 0x205c4898ada947b 0x16f2525c8410646 0x1f941ef84af163a) (w 0x292c095811510b6 0x2102525c66101e2 0xbdc0b681711212 0x17642878a4b02ca)) (q (w 0x1844305885910ca 0x5aa484c0bf0ab2 0xf2442b4a4b9226 0x59252dc85d14b3) (w 0xa744844b1d99c6 0x24041648867147a 0xc7442f86b3055a 0x21741df8a58863b))) (q (q (w 0x24060298ccd02e2 0x1acc4ea81ad003e 0x188a484c31d037a 0x113c42c48cb9196) (w 0xc7414f8908947b 0x9cc13d8686863b 0x1a1e41582d10642 0x210417e820505ed)) (q (w 0x6840c288170646 0x6f434382c10536 0x9cc14d82d09213 0xc844dc4b21837a) (w 0x33964ea882b0346 0x205c4e583231081 0x21020d2c1a1034a 0x20ac0d183211396))))) (q (q (q (q (w 0x127a0d2c1a513aa 0xf244eb4ce98106 0x37c42e816b19d7 0xc740d28ce502e2) (w 0xb244844ce58d66 0xc7435981a519ca 0x339630789d69213 0x2a6c676c90d1081)) (q (w 0x5ac65888f71396 0x33be2ac885719ca 0x33c6190860f1055 0x37c42e83c919dd) (w 0x242418e86b302e2 0x33be307831c81bf 0x33bc4ea8a7d1225 0x1acc18e8ce51082))) (q (q (w 0x210218ec31d19e2 0x24116832103ce 0x2f405b89d51056 0x37c18e8169017e) (w 0xbd206fc6b31212 0x270414e856d041e 0x5c4662431d83ca 0xc7618e81849213)) (q (w 0xc8c16082c51082 0x37c430881713aa 0x216c0b889ba94fb 0x331625a84af10ba) (w 0x16442b8b1d0d65 0x216258eca7d0d66 0x1824672c85f067a 0xbe44204cef8c0e)))) (q (q (q (w 0x61419081e115a6 0xb2416582cd1056 0x1acc58e816a99e7 0xc84160882a963b) (w 0x70467ac841030a 0x8b411581e903c2 0x216c662848899ef 0x44409287310fca)) (q (w 0xfc29280090ea6 0x15bc29d850d06da 0x8bc10688630ada 0x1984160819f030a) (w 0x61c07880df10c2 0x2c740d2885f037a 0x331653e821d0d66 0xc8413d82f51081))) (q (q (w 0x874662882b05a2 0x2c8443381bd14fa 0x7a40f08cf4998b 0x218c4848ccc99eb) (w 0xb2c0d68185045e 0x2c740d28cc50592 0x6f467a82290d66 0x29f406f886119ee)) (q (w 0x33d44e08c5c9213 0x26fc190882b058a 0x134489815d024a 0x2c74484805900a6) (w 0x37c43086b314fa 0x29f667986869213 0x33dc42081bd1396 0x275441589130642)))))) (q (q (q (q (q (w 0x242405f80bd016e 0x37e35980df10c2 0x242667b81bd14f9 0xbd432985eb04b9) (w 0xb2c0c28313041a 0x2c7613d82f494fb 0x48c53e8b2105a2 0x20ac19088411212)) (q (w 0x8a406f88690d66 0xa7c67b81bd19ea 0x31ec431490999ee 0xb140c2859119be) (w 0x16406f88690582 0x89a53ec6b31212 0x614590c1c1037a 0x7a4632827b0626))) (q (q (w 0x29f441583211082 0x21a435989091226 0x33645cf490981be 0x95c53ec3130b22) (w 0x6140f2831305ea 0xb0416482c51082 0x242440b89d50646 0x17e2484c0df10d2)) (q (w 0x195c329841b0c16 0x37c43483130592 0x2e7e16082c5030a 0x2e7c103829d05e9) (w 0x61406f88690626 0x292a162c2c1058a 0x2c12525c91315b6 0xf7c5ff83b501e2)))) (q (q (q (w 0x2c163308ce306ea 0x2c1442d8ce31375 0x2164432885f067a 0x215c308860b0c1e) (w 0x292c0038a9b00b2 0x1acc05f890910c2 0xb144208323102e 0xf7c66742c5853e)) (q (w 0xd5442c43238cbe 0xf24191890110ae 0xbdc43380f11396 0x275413982cb04f6) (w 0xb1441583211082 0x1f940b8885d0952 0x3372480c6b302da 0x292e116822b0382))) (q (q (w 0x3374582c3130845 0x2e7e52581bd030a 0x5c442e8ceb1202 0xc8442089d50d66) (w 0x37c43482c51056 0x33344e5490190ca 0x1acc0c082cb0d0e 0x20ac190884113aa)) (q (w 0x2172480c901058a 0x3316489867d19d6 0x1acc4808ccf973e 0x21044ea80df10d2) (w 0x2406162882b0642 0xc844208cc513a9 0x306c1144cd99056 0xb4466e83130bd6))))) (q (q (q (q (w 0x306e52581bd030a 0x215c1d683971481 0x21741e486550ca6 0x272c05e816902e2) (w 0x9ec17a868703ce 0x604139827f0596 0x216c4808cd91836 0x21044ea89090d66)) (q (w 0x21a4162882b0642 0x244c60d468781be 0x212480c27304b2 0x26e405b83f701c2) (w 0x9ec60d80531226 0x21a44ea890105ee 0x1acc343812b01be 0xb1441583211082))) (q (q (w 0x21a413d8cce81c3 0x210435989d501be 0x384162882b0642 0x20c5278b9e9203) (w 0xbdc0f3827304ba 0x4ac070890105f2 0x20ac19088410d0e 0x21a435982c513aa)) (q (w 0x17e206fc90901be 0x2ed432840e1909e 0x8b40f08a9a858b 0x1ace1e488788d0f) (w 0x15b2427c59518f5 0x5aa480c1e10b22 0x2b4c17c490980a6 0x9cc58e49b983ba)))) (q (q (q (w 0x7040de8224963b 0x38607085f6844b 0x17de25384a90fed 0x33525cfc19f0459) (w 0x48c66a4bb5824e 0x21225dacbb50012 0x5c40b44c1b9396 0x30f632f8c3c999f)) (q (w 0x1f0e3fa845b0f85 0x336644a845b0fa5 0x2104675c3211055 0x212425487e299e7) (w 0x33de2c485ac99eb 0x89c02981bd0359 0x2b6c0b34cf98452 0x322e0918c8a99f7))) (q (q (w 0xe1a67ec0cd1211 0x33f400483f5149e 0xe1e0f481e70256 0x37c308860305a5) (w 0x59c06689ca949f 0x33fe645891302d2 0x5aa680c3c913a5 0x97417b4d038032)) (q (w 0x341e02f816a9a0b 0xed2681c0cd1a05 0x21b23c6c6610f1a 0x29ec6824d098792) (w 0x342e1e488769a0b 0x17dc3f584b5112d 0x209e41388748bef 0x49c0b3803905f1))))))) (q (q (q (q (q (q (w 0x343e12e82fc9a1b 0x114c330865f1801 0x2c663308b189803 0x31e60b38c7905ed) (w 0x20b2688c5eb0ca5 0x1c845fc4d13867a 0xadc2298c208e43 0x31e66868c789a2b)) (q (w 0x34364ea8ccd0f99 0x1f3a68bc3ad0b31 0x34344874d198792 0x346e4e581669a1b) (w 0x3476004812702cd 0x347409180b702c5 0x347648989d482c7 0x1f344ea8cc502c5))) (q (q (w 0x59a0b1cd0d121e 0x244c0b34cc58246 0x347e08a8d0d93aa 0x2172690c1e918b9) (w 0x348e25084a90a0e 0x2192572cae510b9 0x10c45fc8d2599de 0x11445724d278cc2)) (q (w 0x1224396898f1a4e 0xdd407881630cc2 0x741df88571a46 0x216c0b180a502d2) (w 0x20ac67f88590256 0x6c0b44ae593aa 0x2b9443088f119ff 0x275448987e50012)))) (q (q (q (w 0x2b9668681271a3e 0x315a686c1e90ae1 0x33145724c578c0e 0x1c55a8a4c998b) (w 0x258c1b481c6956b 0x302c283850905a6 0x88c0c283c910ba 0xbf4189830f043e)) (q (w 0x48c0b180d705ee 0x275466289d715ca 0xccc19a84de82c7 0x347e2ea886485a7) (w 0x218c2d887630a0d 0x87c1e4885d0796 0x48c17e81e903ba 0x275466289d715ca))) (q (q (w 0x1ec0b2416382c6 0x58e572812302c6 0x21ca511c5f71445 0x345c32a4ae58792) (w 0x345e13f8cc58ca6 0x8aa0b1c163121d 0x612691c0150036 0x34a61188d27845e)) (q (w 0x169a695c1e11985 0xe40fa4d2d8cce 0x6f40bf8b210456 0x14ec2d34d2f8382) (w 0x98c03382889a63 0x16245a78a5e84c7 0x17d418786528513 0x34ce2a785b2969f))))) (q (q (q (q (w 0x4f269ac2310b65 0x162432946998d32 0x85436587269a6f 0x34ee1ba84889a73) (w 0x148a69ec1210935 0x31d4291474f8e9e 0x34fe0e9856098eb 0x247a6a0c4a71009)) (q (w 0x128432b491f88a6 0x351601f81369a87 0x1ef24a8c95110b9 0x300a46ec50f11ba) (w 0x114c4334d4787be 0x184442c4d498f9a 0x1f226a6c82b1a97 0x353241ec83d08a6))) (q (q (w 0x17926a6c3211a92 0x18144154d4f87be 0xc861908d4d1aa3 0x14c065819f0041) (w 0x113c22987d49a9b 0x1f6c22888a08fab 0x116c3e847d58faa 0x208c2e147db90fa)) (q (w 0x28442b4d538a46 0x35562d88a148143 0x1f6e3ea87db110d 0x355e3e7845110d5) (w 0x1f6258acb150a49 0x89a6acc89b08a2 0x28f44334d5b8072 0x21746aec6050c22)))) (q (q (q (w 0x11244ee82d919e6 0x113c40143218642 0xc8619089989abf 0x24921a9c05106a5) (w 0x356c115492583d6 0x2fe45f885c29ab7 0x6fc1154bf187be 0xccc65541bf8386)) (q (w 0xccc1cb83bc9957 0x5ac11182fc9ac3 0x5aa6b1c0c704aa 0x79c6404d659396) (w 0x288a6b3c2f705f2 0x23a26b4c4a10936 0x130c2834d6b83d2 0xa0e20d82829adb))) (q (q (w 0xeaa248c0810921 0x275c48743ab806a 0x318600f8c6093af 0x240a55cc4ef1571) (w 0x199c38149038cca 0x32fe2798cbe8e07 0x1fe25fcc4eb17f1 0x13d40aa47f989da)) (q (w 0x2c062768b009adf 0x2e1a48ac4ef1229 0x13cc5ba4b8789da 0x29f60c18a7c96eb) (w 0x2c6a698c66b1a61 0x180c5b24b1b89d6 0x1efe27687be96cb 0x14aa1a9c00306a5)))))) (q (q (q (q (q (w 0x197c3ce452b882a 0x2ad60928ab48f3b 0x1b5a470c66b11c1 0x197c14546d78cca) (w 0x235627688d48517 0x27c219fc4f1067d 0x13cc59c49f18666 0x2bce2768af29673)) (q (w 0x300a4f0c4eb13c1 0x19a460e4c0389d6 0x232627788c8983b 0x2bea500c4f31401) (w 0x13c44d644f389e6 0x2bee2368c04935b 0x243a58fc4f1163d 0x139459a4c059a3a))) (q (q (w 0xc961928914966b 0x2dd248ac4eb17f5 0x1c6424b758652 0x1bd627686f497f7) (w 0x278a5cbc333172d 0x13c43cf49e389d6 0x32162758d468f3f 0x166259fc4f1167d)) (q (w 0x124c1cb4599840e 0x140984d1d807e 0xf7c61e41318006 0x35c6250849a9a8f) (w 0x2c1a6b9c50f0a49 0x14b46314b078006 0xf243f3452d803e 0x35de10381f49aeb)))) (q (q (q (w 0x290411485690082 0x18142ab4d7980b2 0x89c6ad8d769af7 0x2bfe1ba8afe9aef) (w 0x18444328b3f10b1 0x35f667583210c16 0x35f442d892b0939 0x7d41ca822902ba)) (q (w 0x18e443082d919da 0x35f64cc84f710ae 0x8a401e82a902d5 0x33b46758999009a) (w 0x28842ab4d7f85b2 0x36062d98c0b0a12 0x164c6c08d7f1af9 0x217c4cc8d790ae6))) (q (q (w 0x35dc2ca81990342 0xb646768ceb0b62 0x16c46bc885719c2 0x35f616c8ced1332) (w 0x33b40cc81a11af5 0x240a6bdcceb05b2 0x2194184850f162a 0x5bc250860b0fca)) (q (w 0x1534284850110ce 0xf2442e8d7b06d2 0x215c0c381a110be 0x16c429c8d791aee) (w 0x33b44cc8ceb0b66 0x35f4434886105b2 0x35ee62a8a589aef 0x16452c46f18de2))))) (q (q (q (q (w 0x12e2378c6f10456 0x190431f83db0612 0x1c744d1842d170e 0xcf430f87990f36) (w 0x217c43288590bb2 0x183c3058611078a 0x33ac19086610cbe 0x26646bc88570ae6)) (q (w 0x33b42d8858910d2 0x26643788d7705b2 0x219c29c82d919da 0x1bc667585b30c0a) (w 0x35de43c833d1159 0x6ae0c0860f0355 0x2ffa60fc661183d 0x35841b04d798222))) (q (q (w 0xef26bfcc551afb 0x18146754d818082 0x197c3d282e69b07 0x67c01e800885cf) (w 0x1fc489822b0452 0xcec1b689e08f4b 0x266442b8c55077a 0x21941ef82d919da)) (q (w 0x36161908ceb0c16 0x361e19e89f3170d 0x33b442c82231b09 0x164114885b05b2) (w 0x261442d8d8710ae 0x3c41908187033e 0xb64676861110b2 0x14ec30588651332)))) (q (q (q (w 0x218c675860f10be 0x361e6c188670de2 0x189442d8995170d 0x164156812510ae) (w 0x361c11582ab1226 0x182c42f88650a76 0x219c190865f0c1e 0x218c30888590f4a)) (q (w 0xb646768d830de2 0x2cda3d2cceb1332 0x32c0638009007a 0x33b44cc8ceb0f4a) (w 0x19844fa47a585b2 0xcec19e80a093eb 0x10442f853b13ea 0x8ac11481870342))) (q (q (w 0x31c42c89130012 0xc8404c80cb019e 0xb64676899919d6 0x360c378886310ce) (w 0x2844d38cde8143 0x266416c8ced0f4a 0x10c2050c6f110c6 0x197c19e853b14da)) (q (w 0x1b7c15e46f18cc2 0x14ec45e42bd8d52 0x176460e46df915a 0x1e9619086610612) (w 0x7ba536c0bf02c9 0x7be2b6856b0082 0xaaa60ec05517ed 0xd0c1f04d83849e)))))))) (q (q (q (q (q (q (q (w 0x252e254894a9b0f 0x23dc02089b1134d 0x219a6c4ca4100b2 0x27d429d8d8b8c0a) (w 0x26442c885f030e 0x269c48e8a05045a 0x290447b833b0082 0xc841e5885718aa)) (q (w 0x27d6486804d19d6 0xaaa6c6c3df13c1 0x8e40c081c104be 0x240cf80cb0d0e) (w 0x363442d4d8f9226 0xcec1b680f1024a 0x215c62a8a41134e 0x21646c780c70796))) (q (q (w 0x182c30889f510ca 0x284675832105b2 0x27d64cc859f121a 0x29da6c7c0510011) (w 0xc244814d9180ae 0x15b465b859c9b27 0x5a41548cfa8b3b 0x365655a891299f7)) (q (w 0x31c065881b0011 0x27040b4816719f6 0x12846a7892a99f7 0x365e18d86549a9f) (w 0x12326ccc0c702d5 0xdd42b24d9b86ea 0x367e3058cea9b3b 0x7ac0048a631b05)))) (q (q (q (w 0x8bc0c28571043a 0x243467580a10462 0x367c28b89f510c6 0x20842b04d8399e2) (w 0x61c29c822d0392 0x236c56585290a46 0xc8433084310e46 0xcf448689f510c6)) (q (w 0x143c675891d10b2 0x21844128cf110be 0x215c6cf88651b06 0x5aa410c90d1482) (w 0x208667588210542 0x5ac53180411361 0x20864868ceb1042 0x2096330865f1295))) (q (q (w 0x216c3088d8510b1 0x215c47b8009024a 0x252e41080f119d6 0x12bc430828910d1) (w 0x36344f183750942 0x8c411781850642 0x28448689f510c6 0x360e30588649363)) (q (w 0x216c3f2833d1362 0x1844092811110b2 0x33c442f8ceb0012 0x36164a5882101e2) (w 0x26c26c6c33506bd 0x21946a589b1867a 0x44c42d87e51b3e 0x217c6758d850252))))) (q (q (q (q (w 0x252c41080f119e2 0x216c4d887e49043 0x252e07881250222 0x17644348d4f0ca9) (w 0x277c3cc87e50c46 0x217438f871d02de 0x2141eb83c9085a 0x219c432894b17fe)) (q (w 0x9f4161860b067a 0x2164156827b04fe 0x93c30888570556 0x244c02c8221018e) (w 0xc84330865f1042 0x614678885f19d6 0x27d44318231045e 0x2172127c0a1121a))) (q (q (w 0x103c43487a50a02 0x6a41fe849114be 0x1e9643289f510c6 0x35321adc35b1a99) (w 0x208624b856916d2 0x15cc155823b05cd 0x124c3ce856b055a 0x17641ad88210942)) (q (w 0x218c67883210612 0x219411681c913ea 0x1f9409a87a501e2 0x32c0b5860510ce) (w 0x2a6c4e0860b0c22 0xb640018ceb033e 0x93c002890d00a6 0x1624249856a85cf)))) (q (q (q (w 0x4d417388690512 0x218c118822f030a 0x2a6c00280a113ea 0x67c0b589c105b2) (w 0x32c48680530006 0x21a2173cceb049e 0xa2442e8323094e 0x45c0a1816f10b6)) (q (w 0x3074571414381e2 0x21640a1813505ce 0x33ec0b5886510ce 0x2a6c30586050c22) (w 0x14029819f0196 0x8c40c2824f0006 0x33ac16c8863045e 0x33c44fa890d0142))) (q (q (w 0x50e1c48a388143 0x16c2050c0a11331 0x1e4099424f8b2a 0xc863b185b085cf) (w 0x2120f0c1e1044d 0x46417b435b87ae 0x1e9603c82f68f3b 0x16c215dc2bb0889)) (q (w 0x165432b48218b12 0x252e2a885b2921b 0x3862ca80e11779 0x19024ccc4d506e5) (w 0x197c2ba850f162a 0x3d42578b1a9363 0x11e023821093eb 0x612571c1e90ad9)))))) (q (q (q (q (q (w 0x10ec2804b15849a 0x20f641e882e9637 0xef2204c4090aa9 0x14ec3104555843e) (w 0x4b467482f6977b 0x33ae0f48cd099d3 0x2c5256bc38f15ad 0x33c617e82f90622)) (q (w 0x33ee186824d05e5 0x2fe268bc1831a2d 0x2fd42fc4d4d88a6 0x2b4a2fcccc519b6) (w 0x33ea5fac2fd006e 0x2fd417a4cfb823a 0x353e03c82fc97eb 0x19842578b171205))) (q (q (w 0x25fc478466187be 0x176429d89b0962f 0x17e41068cda9363 0x1674106856c9b0b) (w 0x36861b6849e9b3f 0x240a6b8c3d71ae1 0x240a3d5c6650f56 0x20026d1c4fd1266)) (q (w 0x113c3714da5867a 0xa0c27f86369b4f 0x36a612282948507 0x31926d5c30f05ed) (w 0x1b2c48c4dad83ba 0x3cc3f54daf8142 0x74c64489188fd7 0x157c54a82189913)))) (q (q (q (w 0x212c28783270322 0x322254ac8511052 0x2a5654a8c898142 0x2b3605081d31599) (w 0x36c643783751115 0x36ce05083271051 0x194a3f5c1090fd5 0x64446046358c6a)) (q (w 0x170a6dac3271183 0x7dc0234db796a2 0x2c404e87d0808f 0xd460c8835083ef) (w 0x20ba3e8c0a11931 0x7de0fb87c9013e 0x212444d88c11131 0x1f266d9889f1066))) (q (q (w 0x1ff404e819111f9 0x1b1a3e5c7cb1096 0x2844fc46c78322 0x20be19d80208ffb) (w 0x27ba121c2430531 0x324a44fc9510bea 0xcac3ff48c187be 0x324e0b88cac93f3)) (q (w 0x246441b81911149 0x5c449749198432 0xb560c182d49933 0x8aa374c6e90911) (w 0x23bc1924cad8336 0x31e663c81649b67 0x36e625984b10df9 0x65a6ddc38f0ae1))))) (q (q (q (q (w 0x72c3414197801e 0xad415886829b7b 0x37062d1863e9b7f 0x225fac1e717e9) (w 0x2b2c2b04dc38232 0x371e1c48c4c9b8b 0xb5a618cc3102a9 0x371216bcb21163a)) (q (w 0x41451b4dc98392 0x373605088ce9b97 0x198a2c2c6ab0b09 0xe0c2b74c119822) (w 0xe142b74dcf8b16 0x3c44d343858b16 0x374e1b68a409ba3 0x12226eac05912e1))) (q (q (w 0x2f122aec6450aba 0x253c0ac4bc5866e 0x28da0acc0a105ca 0x152c67b494f815a) (w 0x375e32785b099ef 0x318a3fcc6bf0ff1 0x252c19c4c63802e 0x376e0b985049bb3)) (q (w 0x17a26eec6990d3d 0x9d455e4ddf880e 0x37862a685b2957b 0x1ff2570c0a115c1) (w 0xc1433d4de3848a 0x379e3358bbc9bcb 0x2f3e1c48bcf1305 0xce22a2c5450a49)))) (q (q (q (w 0x37a62d88a21075a 0xa4a6f5c0a1042d 0x37aa6f6c2b50312 0x4046e54deb83a6) (w 0x253e053894e9b97 0x12fc6f7c43b0a11 0x13546f744bf8a0e 0x1abc28844d58a0e)) (q (w 0x377c2e146af8cf6 0x267c32a4ddf8b7e 0x37c62f686549bdf 0x37a26f9c1f71005) (w 0x8342b74de9882a 0x74c1704df58406 0x9fc13d86529bef 0x37e628785c284ff))) (q (q (w 0x196a627cd5b189d 0x24b232dc4a105fe 0x84c11a4dfb8386 0x1dce3b985869bfb) (w 0x15926ffc59515d5 0x3806287897d0372 0x258a701c5510671 0x2d7c2804e05972e)) (q (w 0x382626b84349c0f 0x1a3c55dcabb0a01 0x21a439b885a9c17 0x383e2278d0a9c1b) (w 0x2e02708cb750ffd 0xac1be4b8183ce 0x383e70784fc9c27 0xbdc17e8205063d))))))) (q (q (q (q (q (q (w 0x385e22480ea9c2b 0x2576058895d0e35 0x190a70cc05111e9 0x31f417e4e1b894e) (w 0x1ffa70ec1e905f2 0x15c1164e1f943e 0x35d425a86b29c43 0x1f32707ce0f1c47)) (q (w 0x129c6844e2588a2 0x25e43e64e2789fa 0x7dc05287c492f3 0x7946614e298842) (w 0xce42c986569c57 0x1a9443d4e2d89b6 0x38c63458c689c5f 0x16aa719c99116e9))) (q (q (w 0xc4c4864e358a9e 0x1042b48b6c9c6f 0x38e61c7856e96db 0x215a71dc44f10cd) (w 0x35044094e3d942a 0x1db651b876c9a83 0x1bf23fcc7f918d1 0xc644864e3f8896)) (q (w 0x21ec0588830921b 0x61458a8daa9c83 0x23e04780e49c87 0x16ca072c39d1c25) (w 0x9543ce4e138a96 0x122458984868f3b 0xc4418681849627 0x129425186fc9c8b)))) (q (q (q (w 0x22d4253888e9c8f 0x392e104824e9c93 0xafa726c9310fc9 0xf6c1dd42bf934a) (w 0x393e25487e4934b 0x1232728c12f05f9 0x39560838e5386f6 0x6124abc9570c7d)) (q (w 0x39660e18e578406 0x229272dc1911ae5 0x35d272ec873170e 0x204a72fc6b31302) (w 0x369a730c855064a 0x38bc4014da78952 0xc5c0c24e2f8fd2 0x1f3c22d88769cc7))) (q (q (w 0x22f23e7c4fd0792 0x1b8a732c7dd08b6 0x1aca733c4f71446 0x3992734c4fd094e) (w 0x39ae73487cf094e 0x1f5a736c1551009 0x16240f747d788a2 0xbdc5978c1683df)) (q (w 0x305e09084cd1a7a 0x39ac44b8cd91c4d 0x389e730889699b3 0x15c220dc41b0bf5) (w 0x33d442345fb83da 0x39862538da299eb 0xa12735c27701d5 0x1fcc3f882858a1e))))) (q (q (q (q (w 0x28760788a1d01e6 0x1f0a737c5750f71 0x22023e1ce65096a 0x44c4d44d599ab2) (w 0x34761d38d1c9353 0xb8a714c2871c51 0x28417242e38142 0xba605082e885cb)) (q (w 0xcb2170c0a105c1 0x2843cb432d8142 0x345e13d8d168f2f 0x1e92277c4ef1ca9) (w 0xca45db47a580f6 0x13c62788b98976f 0x382245c0a10915 0x48c6b140e18306))) (q (q (w 0x1ba605086e89733 0x266a4aec32912b9 0x2844ff499b864e 0x2466050891893ff) (w 0x287a1a8c32706a1 0x28460844f589ea 0x1c8627187209823 0x2caa60bc315182d)) (q (w 0x2845da4b2b8142 0x1c462768710976b 0x2f9a272c4e51c1d 0x138c3524be792e2) (w 0x1a960508da889c7 0x1d0a6b1c3271bd9 0x19a470d47438652 0x34ee2768d3a9b53)))) (q (q (q (w 0x2fc26f6c0a11bed 0xcac27a44eb89d6 0x13b62768b128657 0x2e4a27ac03b1949) (w 0x29341fe8411066e 0x2e4e27a80089627 0x59c0b28bff002a 0x34c44484bf18256)) (q (w 0x383e10381849bef 0x13d2607cc0f0859 0x26342ad4e1b800e 0x14742de455b93be) (w 0x231c5198e558c3e 0xf7c24389e30e5a 0x231c72a89149ccb 0x1ea43d7871d0f6e))) (q (q (w 0x25ac6f547af87be 0x1f746bb8a009cab 0x369440447dd9026 0x39c62b98d309b4b) (w 0x11f2705c4c11c15 0x1fda739c50915ce 0x6ac15547f781fe 0x31a43f941ab84ea)) (q (w 0x224e4fc880f1126 0x167273ac3d71a79 0x1dec4664e77841e 0x3d4596477b9a62) (w 0x39e612a8008965b 0x2116422844f1091 0x2372000c0010d99 0x222445a88ad1aee)))))) (q (q (q (q (q (w 0x1f7444446cd9176 0x212602885e68fbb 0x228e451844f1111 0x15ba73dc50f1169) (w 0x3cc1714e7d8aaa 0x12bc6c94e7f8612 0x22346fb88949b27 0x3a0626785009bef)) (q (w 0x1dea1a2cb5b0689 0x2d6e2eb86570ae6 0x371a596cb2d1a99 0x21144294e838982) (w 0x214e2ee87c0908b 0x359a742cdeb1149 0x34669180d100f2 0xbf26adc1991ab5))) (q (q (w 0xc441794e87854e 0x31c5cc82aa9d13 0x4bc0044b9984aa 0xbe41898e429d17) (w 0x3a3e25487209d1b 0x3a4617e8dab19b9 0x22749cd470fc9 0x1e7618a8b810f3a)) (q (w 0x3aa74ac44f1a95 0x390a0a4c4610292 0x22320f1ce8d03c6 0x118640487ef09c6) (w 0x59401c8c3f02f5 0x39e417b44e382d6 0x30fe3408e468fdf 0x12741eb84a1154d)))) (q (q (q (w 0x7ac6dd4aa7893e 0x7a412a82fc9b77 0x391e727885a9c87 0x1fba727c4cd0935) (w 0x366c42b4e8d862a 0x29426cdc86110b6 0x13448e4e9780a2 0x3a6e06389a69d33)) (q (w 0x3a3c04c8d0102d5 0x3a7642d8865000e 0x8ec253893105e5 0x10404c84eb0e42) (w 0xb6402783bd02d6 0x216442f850f14b2 0xdb425381609d3f 0x15c42b982ff1262))) (q (q (w 0xb640f6856d1706 0x2e0c74f88609707 0xf7c2278e9d0fca 0x145c432885b10b2) (w 0x5ac05f817a9707 0x3a7e0b68a6c9d3b 0x18443ff860b1705 0x113c07a8d469707)) (q (w 0x3a8643288590fca 0x369e42c8da70fc9 0x13f2751c60b1d42 0x2fe405780a9187e) (w 0x26f44328859089e 0x2a41dd4c3f8e82 0x23ea752cbf9015e 0x5340138a0d187e))))) (q (q (q (q (w 0x21a43c48c3a9d4f 0x1e7461f83df0a1e 0x217c432885910c2 0x30ee30580271d4e) (w 0x61475382310451 0x7b44bf8cc319f6 0x2e0c4858ea31876 0x2e0e42d860b0a2e)) (q (w 0x2e0a461c0411185 0x156c39e4b838c22 0x3a541ef85d909fa 0x219442c886110d2) (w 0x6ae53d81aa8e7b 0x21643f283df18b1 0x15ac1b68c3b90ca 0x24c262cc31f0b12))) (q (q (w 0x316417f88651cc2 0xbf410281f30356 0x31c3088d5d0fde 0x242c506800904aa) (w 0x1cda62cc51705b2 0x1b42730c8691aba 0x1845d185c30bba 0x22b4004850f07be)) (q (w 0x129472488891176 0x28cc37187370946 0xf7c6fc46d18f76 0x369c7468e609bf3) (w 0x31665c18c590c22 0x1cf643484a70e79 0xdd43ff8a4110ad 0x1e7461d8ea106da)))) (q (q (q (w 0x357462c873d10c2 0x390c004473d8c22 0x1b4651e86d09877 0xa1c368879d1b4d) (w 0x316461d873d05b2 0x216c30586111706 0x1e7605088408e7b 0xcec1b689d30781)) (q (w 0x74c70087ff10ae 0x218461f8b87122a 0x1c42f884110ca 0x216422789bd004e) (w 0x30fe192880e9707 0x1e7440b8b8311f5 0x3a944004b838e7a 0xc944044c59970e))) (q (q (w 0x1cdc4344da79096 0x2e0e3088b829c93 0x361e2188d87085d 0x398628b897f02d5) (w 0x361e5fc8d871151 0x1fcc5d4cba903dd 0x2ea42304e8d9176 0x3a3448a8c591aee)) (q (w 0x145c0138e6117a2 0x12946c38099089e 0x26f425084a30952 0x9c47d87370dc6) (w 0x2e0c3088859089e 0x1186485873d0f3a 0x237462c833b13ed 0x27de013880b101e))))))))) (q (q (q (q (q (q (q (q (w 0x1a2c752832510a1 0x129425188fb137a 0x230c11643258dc6 0x31640c380511707) (w 0x9c192880f13ee 0x129425188fb137a 0x2644e78da70dc6 0x1a2c4de84a51b0e)) (q (w 0x113c01388fb0dc6 0x1cf43ce861110b2 0x234c73449f788c2 0x2164227884911a7) (w 0x1cdc3458e269753 0x18445d44d8791f6 0x11844fb81eb148a 0x1cf448585170f3a))) (q (q (w 0x2bc419c44618c16 0x297c394892c93ef 0x1eec37188c70942 0x2ea61188d5a8e53) (w 0xf7c2e18c091745 0x352c604c7bb1466 0xa1c27e84a3094a 0x18467688cf0e76)) (q (w 0x356e425884d0a1e 0x13dc6ad86111089 0x3802422c8510012 0x218451b81d306f6) (w 0x2fe448a8011135e 0x316427788009ab7 0x369e1ef8b871cba 0x21946ad80610011)))) (q (q (q (w 0xcec48a8c3e9ab7 0x356c4224e2795ea 0x13f425284a308c2 0x26f442c88cf0e76) (w 0x1cf4676881711f6 0x4341bc848c9ab7 0x26bc3588a37068e 0x1845fc89150022)) (q (w 0x244548a07114a 0x1cc44de88591ab6 0x128c230884511f6 0x233c39d84fd094a) (w 0x3a54308873d19da 0x113c72448458c16 0x291410280e09153 0x22a46a54a0783de))) (q (q (w 0x1cf46768517140e 0x2116305890b108a 0x2134030850f1811 0x22a6425800910a2) (w 0xd3a604ce9b10ad 0x2bd41dc83330752 0x1efc6048da69ab7 0x245419d8d5b10be)) (q (w 0x128c252800910ca 0x23ec37189bd0e62 0x2164227879d1216 0x302639e8461108a) (w 0x24546bb8e9b1b0d 0x1cdc4de88bb0012 0x21643ce844f11f6 0x22ee39e8461108a))))) (q (q (q (q (w 0x6146d3c2310b61 0x24442508e498512 0x15ac1b6885107be 0x3922730c5170b12) (w 0x2ae44074e498b12 0x1cec1ef8e9b1292 0xe9c27e89110726 0x247308e490942)) (q (w 0x213c2c4856b06da 0x21642278c091176 0x242c42284610e7a 0x118630586110a2e) (w 0x1cf61188199044d 0x216a422c58d18f5 0x8140f7446188c2 0x1c65248bb948a))) (q (q (w 0x2eec3f78c098082 0x2419e89649c93 0x12741eb881f181e 0x25dc3f284a11a7a) (w 0x283472482ff183e 0x216443288610a1e 0x303e61487ee92cb 0x1cf43c381c9191d)) (q (w 0xf5c0c2836d0b7a 0x34f4188830d093a 0x307c4bb87e50942 0x143c4b28c0f05fe) (w 0x39d24b2c86510c2 0x1b8c5d187e50942 0x18444b24c299302 0x242c430850f1852)))) (q (q (q (w 0x32824b2c86510be 0x1274004838900be 0x1f942508d3d16e2 0x392417f8c1f12ee) (w 0xe3c6524977941a 0x10b25b8ce431876 0x34f430f83d70a3a 0x1f942508799137a)) (q (w 0x1b8c46788fb1852 0x21645b889771302 0x259430888650bb2 0x21942ec885f08c2) (w 0xbe24b2c8691aba 0x3a724bbc7ef1812 0x305c27b800709ea 0x39e45b944f597e2))) (q (q (w 0x127426481489303 0xe401d84e305f2 0x13d4527891d019e 0x283427b8981000e) (w 0xe2402f89c28293 0x29142b581ed14c6 0x145c50681490b12 0x138e14288608293)) (q (w 0x1ca42508a330372 0x219437187bb12fa 0x25940a484f590be 0x5266ae890b08c2) (w 0x126c5c883f11bb1 0x8c45d480091bae 0x213c607830f030a 0x242c23089650292)))))) (q (q (q (q (q (w 0xe3c4af88588293 0x143c28e8861085a 0x126c24e83d71746 0x1764371861f0942) (w 0x26f44208dcd0f32 0x2104050885f11f6 0x5244328d5d10d2 0x13d4230491d88c2)) (q (w 0x524676890b123a 0x269c1ca44f59d2a 0x5243ce495f939e 0x217c271886492cb) (w 0x287418b814a89c7 0x1dc0aa83ab030a 0xe2c0fa80090e7a 0x213440588731303))) (q (q (w 0x127424d833d050a 0x28dc20189ae850b 0x273e003802707fa 0xec41a38c310e09) (w 0x202405489cf072a 0x10bc21680111096 0x260443a470587ae 0xcf41428851101e)) (q (w 0x10b404c895f0e0a 0x12745c883d7085e 0x6e425083a10936 0x1b8c34589bd1466) (w 0x23ec3dd897d0e52 0x2164227884f12ca 0x242c27a891d0c22 0x215a0a4c14908c2)))) (q (q (q (w 0x2da41dc428599ca 0x526305814888c3 0x113c27ac6111c5d 0x47450685f70dc6) (w 0x283473345f7824e 0x28f400481230232 0x5242fb81490c22 0x33b474a8e0c8bef)) (q (w 0x3a8442d45f78bee 0xef472f87058ffe 0xdc093811d0c22 0x1c12394c149007e) (w 0x247600481230232 0xb6448e86d110b5 0x52414387290c22 0x1cdc36646d19d2a))) (q (q (w 0x1b4442d83bd0f3a 0xdc1168187007e 0x18440a4803d0bee 0x1e746c345f79d2a) (w 0x243ce8e670222 0x216c0a486d10bee 0x4b474545f79d2a 0x21a425a87e48d9b)) (q (w 0x1e7447b8e5e8da3 0x1b44371411f823e 0x47c3ce80090236 0x5242fb8e950d9a) (w 0x2408c8e66823f 0x247451e85171036 0x145c08f881b0c22 0x4b400445f78292))))) (q (q (q (q (w 0x145c0a4881b0bee 0x179c46945f7823e 0x52408f803710b6 0x1ca674a85f70f3a) (w 0x288c08881551a81 0x13dc47d86e30d16 0x1ca4004879d01e2 0x1ca674a81490bee)) (q (w 0x1b8c25088e31c45 0x1e7400480810236 0x1ca474a85171036 0x2060a4811f0bee) (w 0x1f9208fc6110e09 0x1f7a2fbc85b12e6 0x12a43f987e91d4a 0x26f43458e6d0946))) (q (q (w 0x184437183a111f6 0x9c093811d023e 0x1c160a4800901e2 0x48c08c811f0bed) (w 0x13d2382c1490e0a 0x49c08e811f823e 0x1c1422781490012 0x48c08c811e89eb)) (q (w 0x1c14227814909ea 0x323208fc1490d9a 0x61c39d8c47117e 0x8b428784fd176a) (w 0x212c428884d19ea 0xfc27b80a119da 0x4d42fb803d006e 0x5244ac811f0292)))) (q (q (q (w 0x12341ba8870826b 0x13d61ef8e5d18b2 0xef427a8325101d 0x3c442c885b0946) (w 0x4dc01b80271a8a 0x23ec39889bd0292 0x4d43ce86e30742 0x4d674a8611023e)) (q (w 0x21444238d470fc5 0x184442c85f70142 0x4d474a80f10222 0x389a09bc11f0292) (w 0xc966ad83610666 0xf7c72e8e5309e9 0x128c4548325187e 0x23ec39889bd0d16))) (q (q (w 0x1a2c73686e30742 0x1c078828711f6 0x4d409b879d1d2a 0x47c42c890b0292) (w 0x9fc15541358c22 0x369c2d8821d030a 0x31ec004807f00f2 0x16245228a071036)) (q (w 0x20428b8149026a 0x10b203fc11f1216 0x23dc24b83d7050a 0x128442c8009007e) (w 0x1e7437188fb137a 0x20608f807f0292 0x23ec34581550ffd 0x3c404081250f3a))))))) (q (q (q (q (q (q (w 0x1fe08f807f0292 0x217c420859710c9 0x9ec18d408190c2 0x3a54308807e823f) (w 0x207c042407f8c16 0x143c6ce413584aa 0x21840a4c857026f 0x2692192c86510b6)) (q (w 0x1fc43344f587c6 0x17de57883968b2f 0xff2366c3810875 0x9ec1554705928e) (w 0x1e765ad86548e53 0x1f7e0cf80571535 0xbf23f1c1210295 0x4bc65247f383ce))) (q (q (w 0x4945f5480f800e 0x117423189f6909b 0x7a411948a988ca 0x179e02785e691a7) (w 0xdca471c3f51591 0xe0c1b9491d8702 0x23b46268b4092b3 0x25ce7148df292cb)) (q (w 0x258a468c8d10d49 0x9433d49818692 0xc60188044804b 0xe5a21cc4391ab5) (w 0x329c0b549a58006 0x28f6640816a939f 0x16ac0e1820311a5 0x31820e1c5b10ada)))) (q (q (q (w 0x234e54d81f502fe 0x29fa527c6011561 0xfcc2834b418c02 0x2dc60b8850496b7) (w 0x108a5dac1e71891 0x2ddc17e4beb8bfe 0x3b413e809497e3 0x162456e409581ce)) (q (w 0x3b64bc882a81cf 0xe4213ec7f7112d 0x199c57f4391874e 0x218442b88690aea) (w 0x3443187e510b6 0x287e0068a1e8fef 0x1afc0068109090d 0x343d346bf8f62))) (q (q (w 0x1ec60668c808f4f 0xd3a363c00d0d8d 0x37d43d64add875a 0x199c4314aff874e) (w 0x307e0068dcc9813 0x1e0a371c00d0dc5 0x19a43714c2986ea 0x27b64f688629863)) (q (w 0x34076877f1055 0x311e32485aa987f 0xd3a26ec33309b9 0x19bc4314c598b12) (w 0x31ee23189628cdf 0x21a227ec00d09f9 0x94c66e49e593ca 0x2ff65c08bfc991b))))) (q (q (q (q (w 0x323617c8c8d05ed 0x30a63978acb1851 0x2e065c08dc317f9 0x21a25fec11519f9) (w 0xe9c4ec4c099812 0x64441c4c8f875a 0xdc41dd4839914e 0x1f943fc8860994b)) (q (w 0x1b9e00686e68ff3 0x1e5a413c82710ed 0x232a10dcd930436 0x340a94797801a) (w 0x55e006815682a7 0x552216c00d0859 0x340a84155801a 0x1226006848882a3))) (q (q (w 0x1212243c00d090d 0x342184485801a 0x10ce00684328863 0x1232217c00d085d) (w 0x341da448d801a 0x232e00688fc876b 0x1b5a0b0c00d02c1 0x343bf46d7801a)) (q (w 0x23f60068a108eff 0x1b52467c00d119d 0x3433146d5801a 0x1eee00687ba8cc7) (w 0x23ea4bec00d12f9 0x343de48fb801a 0x24ee006893a8f7b 0x27fa48fc00d123d)))) (q (q (q (w 0x341f449ff801a 0x25b6006896c87d3 0x1d9a508c00d1655 0x341a34767801a) (w 0x179600685e4868f 0x2e8a46ec00d11b9 0x344704b2b801a 0x2e8e0068bb691c3)) (q (w 0x1f2a3dcc00d0f71 0x343d547cb801a 0x1ff600687fc8f57 0x1572374c00d0dd1) (w 0x340ac455d801a 0x2ede0068e0082b3 0x387a4cdc00d1335 0x346084ced801a))) (q (q (w 0x1f3e00687ce9823 0x271267ac00d1bc5 0x3473249c5801a 0x351e0068e6e9a8b) (w 0x237a66cc00d19b1 0x342ad48df801a 0x361e0068da28ab7 0x366a03fc00d00fd)) (q (w 0x345964d9b801a 0x25d60068974965b 0x2a9a353c00d0d4d 0x344884aa7801a) (w 0x3600685969223 0x12322cbc015173d 0x38c447d4b9f81e2 0xcf41ba83b49b47)))))) (q (q (q (q (q (w 0x29fc1d48b269b4f 0x18b45ec4dc38b62 0x2bac53f4bd98876 0x197c04f89749b9b) (w 0x378e4de843092eb 0x25ce0fb89730ff5 0x35dc45687470859 0x11943668bc08e8f)) (q (w 0x82c09f80309be7 0x10ba018c5b1075e 0x10b209fc65f128a 0x5bc3f2494593e6) (w 0x1f2e3e5882893e7 0x1daa700c93f0769 0x26742184daf9b5e 0x267632f80a50322))) (q (q (w 0x2a5e6f58a971bd9 0x1d3e19e874f0769 0x27c41582c90f99 0x23bc0ab42c98162) (w 0x17fc4324e1f8e4e 0x21041848dec9c4f 0x37b643488610fca 0x10ca374c0ff0dd1)) (q (w 0xcf421949919322 0xd8e1b1836a9c53 0x4fa717c01906d5 0xfcc280413f814a) (w 0x394e00b81ac9c63 0x5624cec33d1339 0x2e7431b41598fd6 0x89c63182288fd7)))) (q (q (q (w 0x39761ba8c0298c7 0x1c0a22bc4570df9 0x1dc0a54e5f8942 0x39860908cf08297) (w 0xeee202806d0775 0x30ba732c04d1885 0x268c4be4c2f824e 0x387e70f842e9ccf)) (q (w 0x27fa734cc770ca9 0x319c18d4e6d83a6 0xd94342431b8cae 0x5344fc821698cf) (w 0x3c408a8e92842f 0x357403f80cb134e 0x210430888590cbe 0x1814433860f0142))) (q (q (w 0xcec5f789e093f3 0x269c07889cb18aa 0x2104308885910b6 0x2e0c5314e6f8142) (w 0x1f325c1c0590552 0x333c7378e7588a6 0x1644fc885d1706 0x216c308885907be)) (q (w 0x26fa4fcc60510ce 0x5c405f8ccd13a2 0x7624dfc0a11082 0xc9459f802903fa) (w 0xf7c05088611b36 0x1c7c4ef87231596 0x215c42d8865170e 0x2e0e1538c2e83b3))))) (q (q (q (q (w 0x39be4e08d2113a2 0x114c42e89bf0f99 0x27e473781d9089e 0x183c432886710be) (w 0x184442c860b0c0a 0x1ae40508841102e 0x766143814d065a 0x1c3c4c78a790859)) (q (w 0x3302196c4a1076a 0xcb467046b982de 0xdd43c6833d06ea 0x36409d432d867a) (w 0x1cb434d898f0866 0x127206cc4870e66 0x5c473a413b8256 0x1d840b1886710b2))) (q (q (w 0x7a42b889c112f6 0x37c05f8bb0937f 0x1f342298d8a9763 0x11244df89d51762) (w 0x26fc4ea861110b2 0x26fe1ba886106da 0x31c0658b830011 0x2ec612a8d009707)) (q (w 0x219c03f80051a01 0x197c307816b0c0a 0x67c4784cc19706 0x263c06c8b869a03) (w 0xa141ef84870e5a 0x39d642c885710be 0x20bc1ef80d913c5 0x56c0788e75034a)))) (q (q (q (w 0x14001813302ba 0x216c42c88650272 0x36467187cc81b3 0x14001813310ae) (w 0x18c65240d98272 0x15942778a930046 0x2b2c4ef879901ba 0x1c8c38f871d0d2a)) (q (w 0xf7c5fc84eb0e4e 0x542011c09f0cbe 0x10c2031c72711de 0x26b442b806311fe) (w 0x210442f8a7b01e2 0x37c3e6809f0142 0x2844208a4b0ffe 0xb0c5254063941a))) (q (q (w 0x2104031845310ce 0x1f344878a0d0142 0xdd442b406381be 0x6967108d8e82a3) (w 0x3392275c2551a9d 0x3d43f2482f8c1e 0x89c1178a14935b 0x338e1188a14994b)) (q (w 0x7a46a7c73d1429 0x21041da837510c2 0x363e4878a0d0142 0x366c4e08b171a41) (w 0x277c4c78433029e 0x1ffc6c7870d0e1e 0x182c43283df08fe 0x21044878a0d0332)))))))) (q (q (q (q (q (q (q (w 0x216441783b10142 0x178c2de414f921e 0x2b2c4c689310ac2 0x2cb4391871f0fca) (w 0x34443387cd1a9a 0x95415586050172 0xefc02b821f0012 0x6c43ff81c903ce)) (q (w 0x21941ef814f10ae 0x28340cc860b10b2 0x21840508841121e 0x95427582aa81a3) (w 0x6647108e190012 0x284420890f141a 0x218c4a58dc28363 0xaac287809901a2))) (q (q (w 0x24307825510be 0x21841df8057043e 0x243c0cc860b10ca 0x215c0d881e708fe) (w 0x28340508841029e 0x18642de40d18676 0x8c46d898d0a46 0x1f34391871f08a6)) (q (w 0x26405c88670866 0x217c155850f0c0a 0x15c004860f04aa 0x182c43283df0ffe) (w 0x21840f381c9121e 0x2844208a0d03d2 0x170c4118a8c8bc7 0xaac302823b10ce)))) (q (q (q (w 0x217c431801d0a1e 0xefc307823106c2 0x3442f1822b1ac2 0x6c40f381e910c2) (w 0x11fc1ef814f10ae 0x28340cc860b10ca 0x21640508841121e 0x159464d8a8c81a3)) (q (w 0xef4118836d10c6 0x244338057195a 0xaac302885f04aa 0x72448781990c1e) (w 0x2834050884103ce 0x24ac5158862829f 0x219c03f823108a6 0x18141b6885f09f2))) (q (q (w 0x1f3424f849b0c1e 0x2409680b900fa 0x182c432865f003a 0x21644878a0d0332) (w 0x28442080d110b6 0x53c287885e89f3 0x219419d84f90c1e 0x21040f3890f0c16)) (q (w 0x28320a7ca0d0142 0x130c70a44f99b22 0x1f442e849b0982 0x13e4004807f025a) (w 0x79c0c0865f054e 0x219c50680a11082 0x82153c90f0c0a 0xaac12a800900ae))))) (q (q (q (q (w 0x216c0a7860f054e 0x243c0cc886101a2 0x2834050884103ce 0x9541788b12829f) (w 0x28346718d22854f 0x1f452644f990ae 0x13e400445e3825a 0x53c15382ab0bc6)) (q (w 0x28340cc860b03ce 0x216c0508841121e 0x353c42b40d181a2 0x2834487814f8362) (w 0x7a40a740d181a2 0x2834050884101a2 0x3464878611121e 0x33ec08e8e890309))) (q (q (w 0xbd208ec0a11082 0x53e05088411582 0x3c4097866110b5 0xbd417e886705fe) (w 0x216430287e510d2 0x2104308811d029e 0x30a458041b18142 0x13e61ef8d4a854f)) (q (w 0x18662e18b510919 0x2184287837509f2 0x4bc01f885b0ae2 0x183c28b885f01e2) (w 0x79c43281b10476 0x34450680a11082 0x36dc5804823921e 0x217c28787ff09f2)))) (q (q (q (w 0x203a27cc90f0c1e 0x284420890f0c22 0x1e0c6218862905f 0x2b2c417836d0076) (w 0x218428788690f0e 0x31fc58a820f124a 0x33c40d88003181e 0x210406881e303ce)) (q (w 0x2834307885f0142 0x362a417c865121e 0x216c41785bf0bb2 0x2494430850f09f2) (w 0x21a43f28c7f041e 0x208c0f18cf1181e 0x8ec307885f0006 0x79c43281b1162a))) (q (q (w 0x2104068890f141a 0x13e6487860b0142 0x2184411c3df0659 0x145c3088d2110b2) (w 0x21040d0885f105f 0xec44878a0d0142 0x686432847f09f2 0x208c492c60f10bd)) (q (w 0x210400a88f110c2 0x21944878a0d0142 0x208c61d88609297 0x2403c860f10be) (w 0x68430888591296 0x284420860b10ca 0x252e27c890f141a 0x243c155860b0341)))))) (q (q (q (q (q (w 0x20bc43241a19296 0x183c42f81a104ae 0x2834050884108fe 0x68627c83b1121e) (w 0x93458a8cdd1949 0x28442080d10556 0x218a12bc90f141a 0x21844338a3f1362)) (q (w 0x21a40ee821d05fe 0xbf46078e430c0a 0x2412a812d1d22 0x219412b8187033e) (w 0x68442d84f901a2 0x183c42f80a11082 0x243c305890f141a 0x4b472185e284af))) (q (q (w 0x15845b38862905f 0x236c5658a8d0a46 0x143c22984310e46 0x217c14288670392) (w 0x218430786050b2e 0x5406188f10f9a 0x21644178009033e 0x264305861110ca)) (q (w 0x13e40d0885b04ae 0x283405088410762 0x364442b41a1921e 0x2f9a12bca0d0342) (w 0x1d94431885b145a 0x1f942b28a2b13ea 0xc34287836d08a6 0x303c42f83bd10ce)))) (q (q (q (w 0x1ffc10f860f0c0a 0x21640d08857121e 0x283466e81c910d2 0x13e606880a11082) (w 0x3446c58615147d 0x183c050884103ba 0x397a417c90f141a 0x252e4bb8ac905fe)) (q (w 0x10cc2e183430001 0x252c42d83df09de 0x263c51987310f52 0x15843b287691452) (w 0x143c41788630aea 0x98427c860f10be 0xca448781c919ba 0x218442c88650ffe))) (q (q (w 0x3a44434800900c2 0x283406880a11082 0x2e403e87cd09d6 0x95c0048c8100f2) (w 0x284420860b0132 0x2205cc90f0c22 0x2e40f484eb0b2e 0x243c50680a11082)) (q (w 0x28340f389928173 0xa8c050884110ae 0x2e40f38051045a 0x243c50680a11082) (w 0x6c205cc1a110ae 0x3443058865054a 0x215c028822d121e 0x2834050884103ce))))) (q (q (q (q (w 0xa9471041b18342 0x1f9212bc2550012 0x46417f885b0cc2 0x2443480f1025a) (w 0x53c17e82f5033e 0x215c06882570556 0x219c30888590342 0x6c430588650c0a)) (q (w 0x2844208a0d0172 0x23fc64e4119921e 0x61c11183bd06da 0x218458a850f0556) (w 0x4640e481e903ba 0x183c42f860b10ca 0x3440d088570172 0x243c50680a11082))) (q (q (w 0x10bc043835a8173 0x1e6434a871d01ba 0x218c29d86250f46 0x29ec0c281c50b66) (w 0x197c011885b025a 0x1ffc04f82d5055a 0x1f34302886708a6 0x18c10f81c901be)) (q (w 0x2e414f861110b2 0x28340f488610a1e 0x183c42f80a11082 0x8e487860b10ca) (w 0x1c8c46d80b50b65 0xa14378843110c6 0x8c16b408790ae 0x2e406f890f0c0a)))) (q (q (q (w 0x8e0508841141a 0x8c0048057010d 0x7a410f88610a1e 0x27c031845305ae) (w 0x217c42c886710ca 0x1844302860b053e 0x1ffc05088410c1e 0x1f34156890f141a)) (q (w 0x1b02011c0b901be 0x34844304063932a 0x210423f83df065a 0x8a043c8570142) (w 0x8e05c890f053a 0x79c01b829d05f9 0x243c05c8a0d0046 0x8da068c0a11082))) (q (q (w 0x219401f850f054e 0x2b4c43188f905e6 0x281442f87ff1886 0x53c434811d0fca) (w 0x894487822d0536 0x8c0f380b901a2 0x37650680a11082 0x216c06e8b1d0309)) (q (w 0x79c05c80d1044a 0x283405088410046 0x243c116829b1ca2 0x210401181e70172) (w 0x3760688a0d0142 0x2c7414d8bf50309 0x89406e886111e2 0x210401181e701a2))))))) (q (q (q (q (q (w 0x2e44878a0d0142 0x35342ec80628047 0x2e4150802280c7 0x7a46244023921e) (w 0x210442f80871afe 0x275421080230142 0x12bc4f940b990b6 0x180405c40d190ba)) (q (w 0x37e300851681bb 0x33740de81c10455 0x1ec09182fd14f6 0x31c0b1815f13aa) (w 0x46601180a11082 0xfcc141836718a9 0x17fc0a3802302f6 0x21a4260817a823b))) (q (q (w 0x114c62b88651842 0x19dc08e886701da 0x7a40ee82ff0bc6 0xbf417b84a1028e) (w 0x48c00384211592 0x1f344ea807d00f6 0x21040638163016e 0x46608c80230142)) (q (w 0x258c2428d6102a1 0x1c7c434885d13be 0x353403183df1d1e 0x128442d865f10ca) (w 0x3b462b845310c2 0x1f3421088670116 0x21040b181470fca 0x146406e411d8142)))) (q (q (q (w 0x4742ff80dd90ca 0x1c00280dc823b 0x8c0918c2d0bfe 0x376050884113aa) (w 0xcec62a8cef10ad 0x188c3cc871d0862 0x8c32f8c570bae 0x53e43389d50842)) (q (w 0xccc19b847d1511 0x21741188af90ca2 0x175c0ce8e8f0456 0x24c448f8e910fca) (w 0x18c1ef80b910d2 0x114c0a788650a32 0x197c06e886701da 0x20ac00380050842))) (q (q (w 0x2754616885b0f9a 0x28442080230246 0x30b40038005023a 0x2104011812313aa) (w 0x129c06840b98142 0x46405c82f681a3 0x1f405b816302be 0x210409180c700f6)) (q (w 0x2e604c80230142 0x21844118c010ce5 0xdd46778c0281bb 0x94c1188cdc8233) (w 0x114c378814f10c6 0x2b64691886701da 0x181c42f811d8bfe 0x374432811907ae))))) (q (q (q (w 0x3014415809901a2 0x2184050884102c6 0x215c05e87cd10b6 0x2e4004801d18aa) (w 0x47206ec9d50046 0x2f43e68c050132 0x2400e8c5510ae 0x21044ea80230172)) (q (w 0x476303885f0142 0x218404c811907ae 0x7462a885710b6 0x275401180b90012) (w 0x263c6a685828233 0x208c242885f0e5a 0x26408c886507be 0x215c1ba80bd0f9a))) (w 0x2e4004801d18aa 0x218442d89d50046 0x233 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,17531416866987303042629638),(6,9150620989088540393569),(17,1294399),(18,213308745809945),(24,72846488485888830205075611),(35,39216972464638635146480076288618102922),(49,2596457950851484363688857282224150),(56,65289816507438526505386137),(63,74961887142613322904313953),(64,109416715953224384858914863),(67,4584334654617059519960295563518015),(68,693273021172001792512934199306),(69,136355885326525),(71,6789217058629136621718),(74,65289816399338940839149714),(80,516155),(90,1612416766616289350),(92,83022993612863),(98,118207768879242),(104,725166959570427995),(108,40213568967687903653895219033510764573),(110,579421831558021928191512993855),(111,16712089827),(112,9335169527061702738093),(113,835670),(114,477427745224744987),(115,76473450479738995181469900),(118,136351656902713),(119,121510733349021),(140,579421831558021928189298401343),(142,601709589001594518520277426239),(143,851282596570955932),(152,837756402579759239),(154,579412462419916994552028889235),(155,109412029908202684592807978),(157,990912328102273183),(159,319415129713762427550740922393),(161,129207314800775),(162,138546586230899),(164,109415387251655096578826282),(165,66498705451566761984024716),(167,337600488032546759658990032351352756568086),(169,1288063580369010710),(170,157234323775514),(171,157234323775510),(172,65892212823396703455666198),(176,316950432973831408656149200956),(177,102816552321087),(190,222104838832168),(197,31131758528153741401669642),(203,10847144907794660253719),(210,7637740269920173834383),(211,100067437764751),(212,1103514963975757970),(213,467997858884264306003884032134),(215,128658296430691),(220,3416427),(223,128104850071694),(225,1085497268340801723),(236,981885334751535150),(237,32038452888361113923944458),(240,1058442681200779430),(241,9334894775043940892811),(247,76473450479738993033724076),(251,963870386016215063),(256,123709823836364),(267,166029410254879),(269,37783396492986988307562525),(282,16107577518),(283,13557153870),(289,93694038682141518159069203),(295,139104395591853),(305,1378133375638200343),(311,7707632599821051413454918989324364),(312,102261762416683),(318,9298140883638609731611),(319,139104060121269),(321,616567288136508743590943850657),(322,126458200178759),(324,1139543212648267957),(325,1059713247471715549821366951991),(349,36573105438651826991104025),(350,2103172047373022330904),(351,4427475311459307946008),(354,139104597278893),(356,1121498017879547927),(361,1135028616763613340),(368,1414163272303001642),(369,1414163272303001626),(370,1414163272302936090),(371,8043492070650799120522),(372,1414162721943142426),(385,11585118260682304167978),(397,76473450484239294126260380),(398,8670811989490915508392),(400,9298244509317503254700),(401,299616249703458678613350015002),(402,109416715953217789131284522),(405,576504186167091222),(406,32342566113845914941120575),(408,504455940461412428),(415,1504250109599760391),(418,3173191300482848604166),(419,103375185313602399407587406),(423,1117025214578606280),(424,31435871654542306642878486),(425,968387731553378443),(433,70126184012817579608973446),(439,3357685767219580125190),(441,123709622509772),(443,8634067138824709456076),(446,3911088088881178435594),(450,1085496717511073962),(451,8080642281020750913695),(456,1053963823470985419),(463,1630361895557636173),(469,13624508557),(474,183623744045126),(477,3431468238262302228486),(490,1139531665762648237),(496,3357699280217552535558),(500,846853145309220565352855535686),(502,131953543487656),(505,123709890977992),(516,8855486620551492485288),(518,124523639479311455545344020),(525,1135041812513923252),(529,8929070911221921120426),(534,1540279456911474758),(535,1540279456911474710),(536,1540279456911376406),(537,1540278906820018198),(538,123709823377565),(540,614091105900292572029438845135),(541,136904298930380),(542,1094477526070542490),(546,378344153630998568),(555,1837521980254421017),(559,136903762043084),(560,1085497266461556937),(565,134156258082940),(568,136903761952921),(573,1117015867454570701),(578,1558296054712647754),(579,1558296054712647706),(580,1558296054712582170),(581,481918149437284378),(582,1558295504352788506),(584,133055739748507),(604,3542193746401240383516),(607,136904298946720),(613,9298240006267967611082),(616,123709890822301),(618,136904298463389),(621,139103053611165),(622,1008927827197239452),(625,7505387898413048040905252072546458),(626,871585959134056323020663562327),(627,1058442130840871051),(628,1914089222441615402),(630,104576326562183575607918598),(631,12765628834200420605963),(632,1504258906229694538),(633,15090724729620757995530),(634,4243142995755611013126),(638,1585337444088905816),(661,121510599188622),(662,128106460790951),(674,891425031574052344718489354278),(682,932356185419800747),(685,8458081755156015649691427482067026),(686,63145347830456800377835441619514777626),(705,1892472),(706,33853944816841031007174696),(711,76473708765686172778922184),(716,1080994218401956011),(718,9298240006267967209642),(753,70730241049204429214081162),(754,12765561280206010277917),(755,129206509101195),(763,5132063720829772909830683074560138),(764,626472622208523650349258932396),(765,1058470170803527819),(766,139104060383445),(780,34760233285631686878838810),(794,9335174027362258354361),(806,76171182131347188388020378),(813,1139544861981777981),(814,990912329109119178),(817,28992077886),(823,16107184225),(824,100063276130355),(826,120410617782426),(828,218254266155014),(829,213308745809960),(830,1013412731167121555),(831,222652312666118),(832,224851335921670),(833,224853617901608),(834,129207314800838),(835,6862977020473640075402),(836,765696606766293043),(837,3514655),(838,3547451),(839,1139544861244612796),(840,10551929457416385806361),(841,716156463526002822),(842,3547417),(843,3186971),(844,1878051626175143962),(845,3547421),(846,3383583),(850,11437499272096421175318),(851,4722776344524556066838),(852,216057524879400),(853,218256548134952),(854,220455571390504),(855,3911169165217732329512),(856,3187015),(857,138552290541665),(859,17531343052985563827470346),(860,1013412731167154326),(861,1139547611097555145),(862,17531121683048928624328710),(863,3394610782212584628246),(864,113643749955257344492765209),(867,4722830387719816208426),(869,3547439),(870,9187491979034602627275),(872,138548934877277),(873,930969599781064652067789275161),(874,4722911482202137542712),(875,4612231017210124419128),(877,2810167),(878,3547447),(879,9298276032309361516649),(880,113810124955694),(881,576514084792107070),(883,4722780864068645797914),(884,27808651491857247890653213),(885,118211392823431),(887,3219829),(889,3252597),(890,38689574245281106435366974),(891,26642907212),(892,3285353),(893,27179778124),(894,27381104716),(895,3318099),(896,4612122917624525439038),(897,14020088508102268911676),(898,1089994819244810386),(899,921139219441970303187357958226),(901,32039412254177976394006534),(904,4722776353871411855422),(905,3514703),(906,1049465171377447046),(907,22750593100),(908,3318109),(909,1288077325875011610),(910,3383639),(912,316947410253454002462005059606),(914,12655551931824233791558),(916,6973693518111768363158),(917,3394610777814538117142),(920,3514715),(922,1139543212648317130),(923,563003285842886718),(924,70729798241776068778418319),(926,1085468127255675049),(928,3514721),(929,11437373169657520209951),(931,5111736734802547192873086609973330),(933,932333094467453063),(935,3837386691975114776650),(936,87421443301514),(941,1824024375511933004),(944,1859799),(945,1135037413930541228),(947,32342381650910976496189482),(950,200662080110598),(953,37480832969660159670714408),(954,27506161805062801123926022),(956,986391685037965471),(957,4464634545524142039128),(958,3481969),(959,4722645736836559159318),(960,7505387856700126030729720984199195),(961,13356005721448725102666),(962,136905372786864),(966,27808651527896491276943423),(967,76171477306278366437531848),(969,121510599155912),(971,38690090862204860565749816),(974,76472675504760985486155864),(975,34760417753075723381891146),(976,132506990280809),(978,103366643605651),(979,23287824446),(981,4612231017210392854588),(982,132505983885488),(983,7727915008215629694812498170675287),(984,968372336846889098),(986,123709622419609),(987,3383667),(988,4722929496601989447742),(989,28186771518),(990,28455206974),(991,316947410474810426097557692478),(992,36573880323514957748928556),(993,76171476923427309207920729),(995,1761334),(996,4908922549543589407519679718031407),(997,69520097636378601299853359),(999,106394622638973022024507484),(1000,11437499272096421175334),(1002,1117015863091470423),(1003,8486186877131357364311),(1005,1117015867252736089),(1006,5111736737223424341354502433734718),(1007,70729798237272470224715911),(1009,66499000599488434212601996),(1013,75264635367615354770301112),(1015,6936818045460759527558),(1017,842270998598467723),(1019,76171182126839191989092411),(1020,70727916245988002899673119),(1022,576493741612089370),(1030,1080987069696950302),(1031,8929210537655118815371),(1034,1135039612953886941),(1036,13355960682153647882282),(1037,129207784136843),(1038,166037933244458),(1039,1053958323832209555),(1040,139104396075184),(1041,34760565381073157854191679),(1042,29319808829433625991946266),(1043,9298276038911934242894),(1052,8855473083357954695207),(1053,129207783759915),(1054,9150548930945954291766),(1058,132506923163821),(1060,129206509232267),(1062,990912328840241299),(1063,139104395583661),(1065,299616854830509825973505589292),(1090,2039894),(1097,86447125308449252069752879),(1103,134705208270977),(1105,9298167937122211668057),(1108,9335137995266167873751),(1112,1058466323049865370),(1117,76473450479738993235148974),(1119,3383655),(1120,111829918476942290041921591),(1121,13892935819),(1122,9150621011627119288416),(1123,3449209),(1124,34759975017706604036612121),(1125,25841073643542),(1126,13872496542763753201752),(1127,27717009470),(1128,13909362977973501091862),(1129,579416089308092343225110610058),(1130,32342381650910976496230442),(1131,3383611),(1132,131951999328286),(1133,3481959),(1134,38689869460746876463071270),(1135,4722911475605067776056),(1136,4464634545523806371902),(1137,990912328974688403),(1138,127008023109834),(1139,1761394),(1140,134702725243050),(1141,113813010735243),(1142,120960977592459),(1143,3547423),(1144,1058448728514674830),(1145,12765709902292852490266),(1146,96218677321870),(1147,13892804747),(1149,28723642430),(1150,38690090731581227435180057),(1151,13892698183),(1152,1139539913509036205),(1153,14020088512500852293692),(1154,131956429242426),(1155,1360143716475920431),(1156,788217356300238983),(1157,1966177),(1158,1139543211641249949),(1159,12215107647),(1160,38689205310399632647012426),(1161,96217938935951),(1162,12618090910408166268998),(1163,932333094467477639),(1164,11142887389289425362991),(1165,1094477525801844870),(1166,8302021240799134081227),(1167,38690090862199362336251929),(1168,14020088512500382261301),(1169,38690090848700109802897464),(1170,1499238),(1171,139104596893867),(1172,88521223381088),(1173,121504357154906),(1174,139104396075240),(1175,123708548317337),(1177,3121505),(1178,1139513522008596634),(1179,1013428124329910414),(1180,932341340871843994),(1181,35063091961364546388115530),(1182,1139539913509298381),(1183,3481935),(1184,2744623),(1185,3449143),(1186,31435871735624144177905702),(1187,15101239507),(1188,3383643),(1190,3416379),(1191,1751930493697449994),(1192,16913268865),(1193,1134995627320746113),(1194,102814874558598),(1195,12802616916633994494044),(1196,8670983143871089336523),(1197,87421711769734),(1198,3209985700644520189978),(1199,70729687633364822512582806),(1200,139103321718937),(1201,139103322218696),(1202,120960977592522),(1203,1139531116141191322),(1204,139103322202272),(1205,3481903),(1206,576494839244472342),(1207,932332543839166598),(1208,129207314800782),(1209,963870386419859479),(1210,38991104701380416334151705),(1212,136349642858551),(1213,2040035),(1214,27918336062),(1215,129207784038539),(1216,9335065932723656450247),(1217,8670987639222433071242),(1218,120407194820742),(1219,614086269680433218555158470815),(1220,35063092006408789468790858),(1221,3383607),(1222,3416435),(1223,3449175),(1224,1292580927314640918),(1227,932332544376094859),(1228,1013431426757615773),(1229,70375656841263),(1230,319419663222502001200085721113),(1231,139103053766856),(1232,9150593984536427307062),(1233,3416445),(1234,1053962173263995015),(1235,932341340804694166),(1236,932333094467510411),(1237,932341891634380959),(1238,85768014127131),(1239,26038927436),(1241,990912325216264334),(1242,788217906391629963),(1243,720663361889591342),(1244,842269349196808334),(1245,986376289995923603),(1246,3514711),(1247,557129540826962599557821194303),(1248,1859767),(1249,986391133402873998),(1250,38690090848697359949873208),(1251,842269349062525062),(1252,8080624275417260540046),(1253,102815008776326),(1254,1058448728581857446),(1255,64684246680382504472526987),(1256,842269348257251467),(1257,87420973473870),(1258,12215238719),(1259,100065155334207),(1260,1062978718233223343),(1261,986402131471908998),(1262,123709554942105),(1263,3416411),(1264,27506309415048039130251290),(1265,34760011924706101771681818),(1266,16913465473),(1267,139103322177736),(1268,127008023109774),(1269,70730241089747271422206090),(1270,16644964481),(1271,16644833409),(1272,1035948325181448397),(1273,123705863954460),(1275,9335169526511208923336),(1276,65894094945298755523338303),(1277,2287648496958841339926),(1278,932353986195079302),(1279,576493191252230170),(1280,3247018808627530293273),(1281,129758144512075),(1283,626472622208528154501192302766),(1284,842269348726947979),(1285,133055537406035),(1287,13208413754460270542886),(1288,7708172398800220013494626989596701),(1289,8633787858466026315806),(1290,1966159),(1291,8634085096041432768608),(1292,1094495120404332698),(1293,8265123215508995563547),(1294,276899939471884560332918084593455772982487469420437531),(1295,70372905181206),(1296,132505715417264),(1297,1135030266030686301),(1298,1085494518286459078),(1299,129206173802669),(1302,3449191),(1303,127007485706375),(1304,932332543839166602),(1305,3449203),(1306,933974),(1307,213856219643910),(1308,13893189767),(1309,623996742093032377855052742828),(1310,6604650535400697315462),(1311,623996742093032377854448730280),(1312,113813010899103),(1313,118211392684167),(1314,1139543212648317098),(1315,118211392954503),(1316,716158662750707862),(1317,6899915548466227757198),(1318,8634062630277010899082),(1319,9187537012281761718472),(1320,120410415939723),(1321,139104060407925),(1322,101716705263788),(1323,109714741041508151481532472),(1324,1687649),(1325,1835214),(1326,139102985822269),(1327,1139544862318485724),(1328,1013423726283399303),(1329,100615985488010),(1330,1013431426891849928),(1331,123153356161078),(1332,113810661818503),(1333,13651153631026661179442),(1334,824246703410593945),(1335,118208171532426),(1336,132506990731465),(1337,932356184345927835),(1338,788217355763310730),(1339,113809588076679),(1340,15101296729),(1341,102816753819802),(1342,9335169527061300076717),(1343,1035945575932575944),(1344,1053944579265749130),(1345,136904298954967),(1346,10551947485560401289245),(1347,8633918497494601515146),(1348,130307229155533),(1349,85770296074299),(1350,13208413754460270772294),(1351,1918659564040838266886),(1352,32340684347767820887670790),(1353,113643749955256794804297784),(1354,599232499111760404161665515567),(1355,481918149437308975),(1356,1094495119531794579),(1357,8633913992245169733770),(1358,8264857503134874009750),(1359,13208386729563971436582),(1360,1044962122311188519),(1361,8929282601297611768013),(1362,990912328639144095),(1363,542278793643060787966204633110),(1364,1139531116342493384),(1365,1139547611231781084),(1366,93695551328666912121282582),(1367,1058472370632253645),(1368,8671005660219757420744),(1369,986406529451647123),(1370,8634062628074900676755),(1371,118211393175753),(1372,12765561280205473407007),(1373,9150688575524651630772),(1374,139102986346675),(1375,1139514622124392616),(1376,139100906021032),(1377,108816532174566936611143750),(1378,16175169641),(1379,139100838338653),(1380,990912328639144083),(1381,3481963),(1382,32644945066126123295170586),(1383,139104060407989),(1384,130303873360014),(1385,103915594293390),(1386,15680817959912600256582),(1387,1058466323049701515),(1388,8486322025257252348046),(1389,8633913992245169840270),(1390,9150670554528803823816),(1391,9335169527061367455956),(1392,11585073225236054728730),(1393,1062978719843836079),(1394,128656685744225),(1395,15101239456),(1396,1139544861982859464),(1397,136905372827879),(1398,1612380482799722594),(1399,120410416078987),(1400,9335169526511208865992),(1401,284757342233196325944452268058),(1402,1053962173465329862),(1403,1135039612953886924),(1404,9335151511563212128460),(1405,9187568543526937108682),(1406,13892698187),(1407,1085496717645291693),(1409,1053937981860438159),(1410,76473487157030168680571050),(1411,981886983818403975),(1412,9298280541963685781725),(1413,1139531665762771132),(1414,626472924403067043765988761774),(1415,9335137995815588044974),(1416,120960976576539),(1417,599233709255209296722970951818),(1418,842273747646120104),(1420,227808473537925018619830550550),(1421,136904298954956),(1422,102816753819818),(1423,2170475350252355925755882562535503),(1424,101716571013289),(1425,8486466158039527440518),(1426,8486466158039729242251),(1427,579425459663930110101102878920),(1428,70730646931632093518201032),(1429,4722888963654916128830),(1431,1139531116543705242),(1432,1139544860908806301),(1433,1139544862318362829),(1434,12618009843415447429145),(1435,792729753094414482),(1436,4464503924089430466585),(1437,198463056855046),(1438,1878064824006230098),(1439,284758853980834210783664201807),(1440,1121513968852615368),(1441,129207382008015),(1442,123159128227894),(1443,76473745650166570851860680),(1444,9335174027361318961352),(1445,120960976576587),(1446,13208337187768711700559),(1447,1139547610761617589),(1448,3039579),(1449,1062978719844114637),(1450,7383693401798483610300883088785451),(1451,931039717589282765553613455448),(1452,13355960682703672369226),(1453,123709756604576),(1454,1139543212715376813),(1455,9335169527061367455961),(1456,114852675792886373922201692),(1457,940873120095325174620853338196),(1458,132506990600392),(1460,132506990485703),(1461,73450951463264434129682638),(1462,130305953980587),(1463,990912328638914717),(1464,1013430876934234265),(1465,76473192009122789901680778),(1466,157236001693727),(1467,1089975025887764626),(1468,73146911988722182323912850),(1469,8929066404872709161106),(1470,1139543212648243401),(1471,15975686546254390026262),(1472,8965964399368870273158),(1473,1058448729051488407),(1474,8929215044004330766538),(1475,103367400792108542938767439),(1476,73148646126798443791212718),(1477,123709823836361),(1478,1135039612953878729),(1479,120960977158219),(1480,9335169527061703000269),(1481,599229175598796675348692066438),(1482,599233709292125307270466224332),(1483,76473487400253688167121097),(1484,6899911046515867771027),(1485,1085496717980852429),(1486,9187564045425740357849),(1487,1558330689328922698),(1488,1139547609687875765),(1489,1288059732078313497),(1490,139103322202328),(1491,132506721919145),(1492,1085468127255666827),(1493,139104396075113),(1494,97318457401512),(1495,15101263965),(1496,6899906540716143272033),(1497,87971601760283),(1498,69520134529876093897367686),(1499,38689869460746876731506730),(1500,130306826453197),(1501,986391685037899935),(1502,113643749955257346237980728),(1503,76473745663681217957617864),(1504,1035947225669820618),(1505,1058466323519676623),(1506,8929237562002467578061),(1507,8929215044004330725581),(1508,1121523865061097589),(1509,569517707961641409315949715604),(1510,1139514622124327080),(1511,8670987648569691291822),(1512,129207784562827),(1513,127007486197961),(1514,13208413748962376736809),(1515,767558189680284468151704805398),(1516,1121528813467672779),(1517,9298280541963685626060),(1518,1139543212648243404),(1519,10551947485560669921311),(1520,1135039612953886923),(1521,1094477525197996179),(1522,1666430276136091730),(1524,129207314800733),(1525,9187325328253854843050),(1526,13355924648406880313355),(1527,13892640843),(1528,73146985798218124566413458),(1529,1666466560019677234),(1531,113812943519879),(1532,12618090910408166268950),(1533,8929066404873044705419),(1534,7932942221043364503687),(1535,824246703410593939),(1537,27808651550416138681237526),(1538,100065357193279),(1539,9335137988668561154249),(1540,16913399937),(1541,139104932864160),(1542,2974031),(1543,6936818045462168944774),(1544,576493741612023834),(1545,1085495068377907400),(1546,70730278001255868154872008),(1547,9335142492817742848157),(1548,9335174030110165246157),(1549,8264857502583775559738),(1550,113812943659143),(1551,27717009467),(1552,309521584070553927758970847288),(1553,1630397080600928354),(1554,131956429209654),(1555,131953609941046),(1557,716158662817693830),(1558,1058448728716075162),(1559,1058448728715944075),(1560,563003285909995582),(1561,123709555277981),(1562,1639378441600868396),(1563,986403780672577695),(1564,102816485294234),(1565,71031291808897980798419078),(1566,29319808829438024038457370),(1567,74960116115567355374223382),(1568,1058449279075868826),(1570,986375739837407374),(1571,1139545412074275037),(1572,8486322025257252274310),(1573,896312544523829383),(1574,120960977551507),(1575,8633913992795529773222),(1576,1013412731167154318),(1577,120411087610010),(1578,113812742463647),(1579,614092012926716688527107997874),(1580,9335169526511544615112),(1581,932341341341606023),(1582,8670987648019868237962),(1583,8486434619096563007647),(1584,109413622153383),(1585,8597218666330316988586),(1586,103366643761299),(1587,1058466323519627465),(1588,1288079525368029213),(1589,76473081472792229632860314),(1590,136355885244596),(1591,131956429013022),(1592,1139531116342476954),(1593,97317249196170),(1594,35063091988392191936053318),(1595,1103514961828012178),(1596,846779545021571226),(1597,1139534415615697111),(1598,1135011021960085660),(1599,1135011021960126620),(1600,98416425255046),(1601,114852675792886373519163437),(1602,34760011924705551143452694),(1603,968387731083485319),(1604,486447588594638895),(1605,968376734960574611),(1606,8965964399368870363290),(1607,1058467422225785007),(1608,1058470171944542378),(1609,136904298455193),(1610,129204025663563),(1611,1878064824006098994),(1612,123708548309145),(1615,114852675792889122835497052),(1616,986404327542382734),(1617,1139531115805270173),(1619,963870386017198219),(1620,1089992620221554834),(1621,9298244509316563935374),(1622,792729753027199111),(1623,716156463526068362),(1624,127007485845639),(1625,1035947225669755014),(1626,136905372827849),(1627,129207784546474),(1628,13825351777),(1629,16107962574),(1630,569517103203583678677785886855),(1631,12617969311018801094687),(1632,71031291808889184705060927),(1633,1085496717980573866),(1634,9335151511563211866284),(1635,1966304),(1636,76170628652458287556034715),(1637,788217906391597191),(1638,788217906391621767),(1639,1013397337601654926),(1640,846779546095444138),(1641,846779546095444141),(1642,113262180704314),(1643,846779545692659851),(1644,871585959134110393705593569377),(1645,9335169527061367193780),(1647,1687665),(1648,1835087),(1650,126458199138375),(1651,842260551761551502),(1652,986399381686542483),(1653,1058449279075877039),(1654,86870009036822),(1657,12483739711),(1658,4722884429816101527578),(1659,9335137998015349260457),(1660,69520060742900351029821599),(1662,968370137823658119),(1663,752189109372567687),(1664,8670811988390866698375),(1665,968383331963191431),(1666,73146948904731627220058258),(1667,62266099893248066636038278),(1668,119860592648282),(1669,136353267253345),(1670,1058470170803527855),(1671,73146911988722732079726738),(1672,1139547611231781052),(1673,7600878270131204579382),(1674,2535600816705977771697889553604633),(1675,1139542662825058485),(1676,113259899002904),(1677,842261101919977606),(1678,128657693171867),(1679,1099002567986659442),(1680,71032730812578761746538634),(1681,96768768532615),(1682,7651057735),(1683,1085466478122492072),(1684,132503232192687),(1685,1085496717980590253),(1686,1657393389933265000),(1687,1053944579802652841),(1688,1657391190910009447),(1689,136905372336297),(1690,132506721837225),(1691,1139544862318485692),(1692,1544768760203001894),(1693,12765628834750780792858),(1694,990912328639144093),(1695,13355929156955920621615),(1696,9298140884736309698590),(1697,139104060145757),(1698,21270102391357545350548015330831818778),(1699,38690238436166247341850686),(1700,136349643120727),(1701,1499222),(1702,103367622207080622914215958),(1704,2039862),(1705,34760454700612563551961138),(1706,15839133775),(1707,7896134288640320413774),(1708,8634085150470546735193),(1709,74962293200719308108980422),(1710,12281716825),(1711,7895918098815776399390),(1712,8634058125027780444298),(1713,11437526291494759424041),(1714,842260551560183942),(1715,6936818041062713122950),(1716,9298167934925336166493),(1717,1103511113872875695),(1718,123709756276893),(1719,1288072928298262554),(1720,120406858768467),(1721,13208386729564038815782),(1722,113260167438364),(1723,9298194954321929101383),(1724,824246703410618515),(1725,108863396503649),(1726,4746653365566915461945481910894726),(1727,38884584370724171464149310769110007942),(1728,113810930253963),(1729,1499250),(1730,626472622208523650349258932401),(1731,316950433453550340663233151036),(1732,932345739924988043),(1733,1499256),(1734,1035945026109628550),(1736,113811198763143),(1737,114852565094406981922807837),(1738,70730241049197832748392591),(1739,76473561092627450245251228),(1740,824246153319178382),(1741,12766200861180406939674),(1742,13355924648408021327914),(1743,9298240006267967250602),(1744,120410617364555),(1745,576510784243490845),(1746,8486430102296889712670),(1747,12322906983029065572431),(1748,14020088509750865256508),(1749,1139513522210095258),(1750,846779546028318867),(1751,199568541573167),(1752,8265123242997524987979),(1753,238050374803487),(1754,34760565381055563587575855),(1756,224308761469021),(1757,1058470171944280203),(1758,15089702393262884872232),(1759,1842038771873669164),(1760,114852675792886373922185308),(1762,1914089222441812010),(1763,1058466873409659027),(1764,1914123857125269602),(1765,1751932692720738310),(1766,75264524664621367826137288),(1767,1085496716705767594),(1768,932341340804661275),(1769,113811198828619),(1770,1058466322848276639),(1771,1139543211708489904),(1772,1085484072120484009),(1773,1013430876934217881),(1774,1292583674616979482),(1775,921139219441970303187357696050),(1776,136905372541104),(1777,1932092624492609558),(1778,14314948153214964662301),(1779,13872496542763753201720),(1780,132505983983792),(1781,166033436925999),(1782,94909975052706117683920943),(1783,1139544860841803964),(1784,1139544311153205436),(1785,9187514500331408662735),(1786,129206173704365),(1787,111230326070596813047300186),(1788,111829881547431942942285874),(1789,1139543212647915689),(1790,16107577391),(1791,1139547611097522349),(1792,233651523108934),(1793,1085495617529675945),(1794,626470808782878217314353496270),(1795,9335169527061367496924),(1796,139103321710749),(1797,76473708765680674817933492),(1798,1135026959375073342),(1799,130304208887976),(1800,157240766685239),(1801,132506654736553),(1802,9298001285247925452954),(1803,828746454143238233),(1805,73148092724462484783751307),(1806,76170997447705630625464474),(1807,3247018815224600059926),(1808,932341341542989959),(1809,1135020366264803421),(1810,83569393999959),(1811,2039922),(1812,12618036865013211848726),(1813,1085496717980688557),(1814,9335137985368885264541),(1815,1044953874295808135),(1816,123709756735688),(1817,188572083085343),(1818,136905372827817),(1819,1139543211641364653),(1820,1062978719373934731),(1821,136345952133207),(1822,1966286),(1823,1837521980254511180),(1824,8043744286519219970071),(1826,103916399558813),(1827,119857237205085),(1828,4908885406505379406583762569609350),(1829,139104395698349),(1830,103912170799132),(1831,1139531116342124698),(1833,1035927981128999055),(1834,233653402034223),(1835,98967926169768),(1836,128105185681579),(1837,108203104088588605979025455),(1838,264946977058621794967429365782),(1840,8080516178031825715357),(1841,1139514621117661341),(1842,8892118868581959327883),(1843,25569525822),(1844,76473487305652255052947602),(1845,7969822201691778523286),(1846,4722848400468722704410),(1847,71032435610619941236367519),(1848,1657454963121332327),(1849,9150598488137263218840),(1851,76171182140359338062487722),(1852,842273747645841542),(1853,9298212923639857995875),(1854,8707921662516351344815),(1855,11585118260681968443421),(1856,139103322177749),(1857,9335110970919221846163),(1858,11142887389284056653871),(1859,842273747041992855),(1864,9334894772295631700122),(1866,100613434908761),(1867,120410416210059),(1868,7932924206644854997131),(1869,7637776301465502171283),(1871,824246153520562329)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2551980 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x614748830f1cd1 0x217c4dc8537037e 0x275443285191046 0x2844208861180a) (w 0x217c1eb832c82a3 0x5444308607023a 0x37443481190942 0x744ea8c5510ae)) (q (w 0x56c42d80090036 0x8c050884102c6 0x26e40c240dd8172 0x79c17e825311ea) (w 0x2fec05088410233 0x2e460289d501ba 0x284420816302b6 0x364400440dd8046))) (q (q (w 0x21040b1815b17f6 0x2c4c4ea80230142 0x275405c842117f6 0x374011816302b6) (w 0x275208ec0a11082 0x54605c80091b22 0x14e45f088150939 0x1c7422987990c4a)) (q (w 0x17fc219886701da 0x3234303830f050a 0x108432f8231030a 0x1f34050884113aa) (w 0x2644dc8d23142a 0x47405e8c0513aa 0x3740ad8a4d07ae 0x2e4004815110ae)))) (q (q (q (w 0x8c050884102c6 0x30144ea811d0232 0x21040b1815b0172 0x61206ec0230142) (w 0x26e447a8b7704a6 0x3740f48c41185a 0x27540b18c0502b6 0x2e401180a11082)) (q (w 0x216a08cc60b01bb 0x242108823101e 0x2e0c43080b90196 0x8c050884101ba) (w 0x46442b892510ca 0x8c0af83bd01ba 0x21044e58e868233 0x2408c80410142))) (q (q (w 0x2e401180dd0196 0x59c01c8e868233 0x28442089cb0232 0x37405c80cb0012) (w 0x9545c940b98046 0x4ac724820505fa 0x7946618a1481bb 0x1402a89d31626)) (q (w 0x5ac21080dd0006 0x284420812b0172 0x37630785170046 0xc7c26087051549) (w 0x2ec408cc85d02de 0x3740b282fd049a 0x210409580b902d6 0x108400280230142))))) (q (q (q (q (w 0x29ec6608118823b 0x59408e82eb0556 0x154589801701ba 0x4ac00180b902d6) (w 0x1401180a11082 0x6a455241198842 0x362a08ec4c10d1e 0xed4386898d14d6)) (q (w 0x4ec552836d07ae 0x54601180a11082 0xfcc1b585511429 0x474434815109fe) (w 0x8ec58a8bb110ba 0x274c142811905ee 0x108400280550032 0x4ac05c816502d6))) (q (q (w 0x183c01180a11082 0x2e6200cc0dd10ca 0x46609581ab14f6 0x15a41d4895f0269) (w 0x2a94426807715be 0x5bc18f84c10276 0x464302800d10ba 0x39245c9825505fa)) (q (w 0x108432f80dd0032 0x4ac05c816502d6 0x183c01180a11082 0x140454e40198c16) (w 0xc3419c80eb0f5a 0x6142a6862d0c5e 0xf2c4318d330b66 0x293403b83f113ae)))) (q (q (q (w 0x30144ea89a7009a 0x2e4095816b0032 0x37605088410046 0x4662e1828d0a51) (w 0x29341fb80dd0c25 0xbdc61681dd043e 0x269c0268c0505fa 0x5ac00c842113aa)) (q (w 0x2e405088410256 0x193c63e40dd8046 0x31042b68147041e 0x145c5648a4d03d2) (w 0x59406e82590106 0x269c0b5804d180a 0x4ac05c801913aa 0x37605088410046))) (q (q (w 0x1f343008d1510cd 0xf2442e892b02e2 0x20c4328ac90942 0x31046168be305fe) (w 0x3014415816503d2 0x5ac00c89d513ae 0x2e405088410256 0x47642d80dd0046)) (q (w 0x5c44958d150f99 0x2194415816509ee 0x180443382f705fe 0x13452683f70106) (w 0x5ac08e8c05134e 0x2e405088410256 0x37400c89d50046 0x275c67084a110b6)))))) (q (q (q (q (q (w 0x284420812b02d6 0x216c00c80230172 0x2e541d48d5481bb 0xbf410f80dd0276) (w 0x293404183f107ee 0x275c02689a7023a 0x5ac00c89d5180a 0x284420885b0256)) (q (w 0x6605c84210046 0xcdc1e4898710b9 0x59401d83930666 0x2e4210802302d6) (w 0xec430a801908fe 0x141c06880d881bb 0xf2442e858f10d2 0xe643f28333066e))) (q (q (w 0x49c4e581150726 0x8c050884101ba 0x642da847f0842 0x123206ec3b10c2a) (w 0x1a544ef808901fa 0x2946a687270e3e 0x18541ef882b01da 0x1e7c42f860f0f9a)) (q (w 0x5bc0b884490fca 0xf2442e85070a02 0x47600c8023078a 0x162443480d1193d) (w 0x4d6011865f0ae6 0x27642b589c113a9 0x245438f89a3026a 0x217428385010892)))) (q (q (q (w 0xecc1e583c910c6 0x210400c837510c2 0x57447841518142 0x2946a641a1985a) (w 0x54408e41a98f9a 0xc6b240dd81ba 0x210442f8517010e 0x6405c80230142)) (q (w 0x315208ec3b10b6a 0x113c61e415186ae 0x10844fc86128363 0x269c4e581510b6a) (w 0x8c05c801908fe 0x6f630a80a11082 0x1ebc09a877b10c5 0x4d62b980190cbe))) (q (q (w 0x381c2b48bc10a01 0x1fbc17e81ab1c2a 0x15402782550e72 0x5940b5816f13a6) (w 0x2e421080a11082 0x183c01188570c2a 0xdb424641e593aa 0x1ddc17789490ae2)) (q (w 0x218c29d85a70f3a 0x210432f85730b12 0x336a112c0f10142 0x8942b68acf05de) (w 0x89630a80a11082 0x95e30a85b51c0d 0xbb445f8aed0555 0x248c3ce8777055a))))) (q (q (q (q (w 0x28e2146c53b0b4e 0x15cc14688630bee 0x21846b0850f04ae 0xf7c23f865f044a) (w 0x217c4e086150032 0x274c09389d50c1e 0x1f3422980b90246 0x6f40f289cb14c2)) (q (w 0x215c05088410b6a 0x3512112c02301ba 0x89443485d901a2 0x1d2c53087cd08a6) (w 0x217c0f280f11396 0x284420865f0c1e 0x16d400c80b90046 0x37442b81bd13aa))) (q (q (w 0x4540d887e483cb 0x210402a816b01e2 0x8c00c80b90142 0x6c4307800c8363) (w 0x6f44ea81e510ba 0x197c30a80dd10ae 0x275206ec01907be 0x180408e41b18c0a)) (q (w 0x28442081231226 0x2a7c43041bd8046 0x20ac64288f10522 0x181419d801f06da) (w 0x54442f8c551482 0x1cbc46d81bd10ae 0x244c3f284a9090e 0x3c409189cb022a)))) (q (q (q (w 0xf7c01180a11082 0x5460d8885d0032 0x145c08e804d010d 0x16d400c802310be) (w 0x269c52d408790ae 0x6c405c802302a2 0x46208ec0dd10ce 0x1c8c38f88db131a)) (q (w 0xefc287833b0866 0x16400c83df10c2 0x32dc58d41198046 0x20ac052811903d2) (w 0x16466787cd0c0a 0x180442f8517010e 0x16d405c80a11082 0x374433811d0046))) (q (q (w 0x195406888688233 0xfe404b8084823b 0x219c08c81b0837b 0x46671380dd81ba) (w 0x1c8c0d8c93f1b4d 0x114c00c833d0862 0x896303885e83cb 0x1f3441580a503ca)) (q (w 0x182c433802302e2 0x2104305816283cb 0x61c0d042578142 0x1c8c46d85290b9e) (w 0x144c42f8ce50862 0x2944e88d210a1a 0x114c305882b13aa 0x5c40f287cd10c2))))))) (q (q (q (q (q (q (w 0x2e4210802304ae 0x284420801908fe 0x33840d0c8670762 0x374432811903cb) (w 0x113c6e988248233 0x104c08e8b18851b 0x2940a783d707f6 0x5c43e680ed08a6)) (q (w 0x17fc433828d10ba 0x7c71082ef05e2 0x48c0788421077e 0x374432825702ba) (w 0x275441581150fca 0x11fc4e5811910ae 0x28442080230032 0x47462d88f0823b))) (q (q (w 0x95c0ae89cb13aa 0x374432811910ae 0x182c01180a11082 0x275208ec0dd10ca) (w 0x4744d3814f8c16 0x374432811910ae 0x6f206ec0b90046 0x217470a8171099e)) (q (w 0x3412a81470356 0x13c02a89d30fde 0x284420865f0762 0x181430580dd0842) (w 0x2e40b581650c1e 0x11fc01181d90426 0x176c3ba41198032 0x2c3f2813513c6)))) (q (q (q (w 0x217402f816f137e 0xdb4660897f0ad6 0xa14411878d10c2 0x217c109811910ae) (w 0x7640b2816b10ce 0xf7c30289c10c1e 0x284420860b10ca 0x11fc05c84210046)) (q (w 0x46606e84a10032 0x8c08c890913a9 0x263c0d4411d8172 0x121442e872d02e2) (w 0x37425083750792 0x28442081631056 0x269c42b801907be 0x2e4011811913aa))) (q (q (w 0x289c327831e826b 0x9440a3839313b2 0x323c5fd80091882 0x47409a8861185a) (w 0x58c06e801908fe 0x269c43280a11082 0x4644ea80b90046 0x269c43280870b06)) (q (w 0x2e4011811913aa 0x269c0f28856810f 0x2e4011811913aa 0x21e04385ff010e) (w 0x31542ff81a110ad 0x35ec42e41198046 0x244c478801f0232 0x8c04389cb0246))))) (q (q (q (q (w 0x4660a780a11082 0x6469d81b10e5d 0x21c07880dd0942 0x8da08ec11910c2) (w 0x301406e81191a3a 0x284420860b0246 0x89208cc0870046 0x58a08cc119023a)) (q (w 0x272c1d880d90c1e 0x4543f280dd0942 0x6423f8023010e 0x28442081190842) (w 0x21744df83b481b3 0x217c6728b870792 0x8c050884101b2 0x263c397893f0842))) (q (q (w 0x21941ef84870e5a 0x128404380f10232 0x219a06cc01901ba 0x6442e81510646) (w 0x219407880dd0942 0x219a08ec0870232 0x10cc22980a51aa2 0x1f341df833b122a)) (q (w 0x274c3a5811d02e2 0x1cb44c780d910ae 0x46443283df090e 0x21c07881231396) (w 0x2e400c80dd0942 0x6601180a11082 0x21e1aa815d077d 0x28442089cb10ae)))) (q (q (q (w 0x2e6011801910b2 0x188c54981fd10a5 0x231c14583250abe 0x1cbc39687311596) (w 0x2194430850f0cbe 0x2b7c2c98a1481b3 0x36469d80d110d2 0xdcc430839b06ea)) (q (w 0x348442f844908ba 0x1d84304860d0a02 0x4ac42d812701e2 0x28442080b90762) (w 0x3b443389d51056 0x5c400c88591506 0x124422340d98046 0x33406c860909fe))) (q (q (w 0x6442c89cb0c22 0x36605088410046 0x7241da8c0d0649 0x217c19d83b1045a) (w 0x23c4430837506b2 0x27540ae80d9003e 0x6442c89cb0c22 0x2104011812b10b6)) (q (w 0x216205cc0b90142 0x2e400c80d98c12 0x37630881628173 0x193208cc0191a95) (w 0x293208ec56d0b1a 0x130463e811d134e 0x2ddc3d883f51592 0xbf43b0860917f6)))))) (q (q (q (q (q (w 0x2e40b783871776 0x8c00c885901ba 0x4644ea80a11082 0x218c3278b68826b) (w 0x111c1af83cb05a6 0x14c4eb816f09fe 0x269c0b58c050106 0x37405c8bfb0f62)) (q (w 0x4d408c89d50046 0x183430480a11082 0x157a0a7c01910b2 0x27dc2b9886314ae) (w 0x143c433865f16be 0x546224885f10ca 0x54443480d11841 0x1404224846308ba))) (q (q (w 0x219430682ff029e 0x5c430180ed10ce 0x269c690886106ea 0x275c09a885b0ec2) (w 0x18245fd87b102d6 0x216406e80b913aa 0x8c05088410032 0x37a432a414f8232)) (q (w 0xcec4348863088e 0xed42eb85d90796 0x1da451987130b7e 0x72410f83250eca) (w 0xdd4287814f18ca 0x275c690808310c2 0x1ec40b589a7180a 0x1d8409a885b0476)))) (q (q (q (w 0x2e43048bfb10ca 0x284420802301ba 0x183442f811913aa 0x6442c860310ce) (w 0x5ac0428c04829f 0x2164537802282a3 0x117428041638032 0xa0470a8097099e)) (q (w 0x3740b8816f02a2 0x2ebc242409785ee 0x25c1eb843702a3 0xc941ba87690e62) (w 0x58c0b589a713ae 0xbf461681c910c2 0x18345fd885f029e 0x216406e80b90c12))) (q (q (w 0x28442080230032 0x4d442d811913aa 0x21c4e5409799c2 0x2164050884101ba) (w 0x58a043c0230032 0x275c043816b06a6 0x216430889d510ae 0x6604b80230032)) (q (w 0x2572011c3df0dcd 0x23243ff4087848a 0x2e6701892c812f 0x37608480f51c99) (w 0x10ca08cc3df0919 0x143c45941359c66 0x58e1188816829f 0x1f720d0c50f163d))))) (q (q (q (q (w 0x1194224865f0c02 0xcec50041a988ee 0x232442d41ab8772 0x204c0d481ab0d9a) (w 0x389c32f84d502de 0x1f3423288590892 0x6a64a889e508ee 0x25444f28bd91811)) (q (w 0x279423984651682 0x15ac45a41ab92a2 0x145c29c87470a1e 0x2bac2d583df115a) (w 0x16d453283ad10b6 0x216423984491c4e 0x30244f2843b08ca 0x25120dec1ab12a2))) (q (q (w 0x12640c3885b07be 0x13401983fd045a 0x1141198175000e 0xebc29c854f0416) (w 0x16d42d580310b62 0x11b423b84491c4e 0x10ec283846510b2 0xc64a88c0913ca)) (q (w 0x22d459f8afb10b5 0x35dc01885730b16 0x112471385b5115a 0x215c0d4846510b2) (w 0x279421d81bd0356 0x279430089511812 0xce5c48aa48063 0x1d3a022c76d0b0d)))) (q (q (q (w 0x143c0dec5ab0a72 0xdb442b8e27116a 0xc41d48aeb115a 0x119442c8c090876) (w 0x7660d5895113ca 0x2bcc13e81c310a9 0x145c0ec8aa310b6 0xdb41d48aeb115a)) (q (w 0x6a40d588570062 0x21642248e270b6a 0x30244f2843b08ca 0x1e7c42b403192a2) (w 0x1124239846d1562 0x216c5ce854710be 0x302471385b51546 0x279423288590876))) (q (q (w 0x34428341a992a2 0x280c0d441ab8942 0x2e742c585470a2e 0x279421d8e270b6a) (w 0x2f020d4c9511812 0xdb41ba88570c02 0x2946a841d988ca 0x1f342248bf903cb)) (q (w 0x389c232885908ee 0x1212105c95113ca 0x82c38f89df03b2 0x6a401888610356) (w 0x389c232885907be 0x197c04b895113ca 0x119442c84491c4e 0x25444f284770f9a)))))))) (q (q (q (q (q (q (q (w 0x6ae65083fc8063 0x2bec1b683a90379 0x389c2da885f0a1e 0x6a4430846510b2) (w 0x279421d803110b6 0x180442b89511812 0xc442d8bc513ca 0x389c2da84650876)) (q (w 0x1faa018c95113ca 0x6a60c081c10836 0x15c40dec21f1759 0x82e1c4897103b3) (w 0x1ffa0ecc1d90779 0x8345ba823300b2 0x23bc302882b0b56 0x7641b684850e66))) (q (q (w 0x82c42d83df0942 0x145c2d988150352 0x389c2da85010c02 0x2544604803113ca) (w 0x31841168232846f 0x7642b48237077e 0x205410686050352 0x180428b85b30b56)) (q (w 0x389c2da80310a02 0x7664a889e51812 0x1ffc0ba82c91795 0xce420e8c330a12) (w 0x216c19d8c85074e 0x29fc1b684a107e6 0x180442c81d90a9a 0xc44a88e270a02)))) (q (q (q (w 0x1f3211bcc0913ca 0x321411b89dd03ca 0xdb442d84a10676 0x14043008a7f07e6) (w 0x15344a880311c4e 0x30244f2885903b2 0x8cc5d68cc283cb 0x16d4300851700b2)) (q (w 0x8de4f28c091c4e 0x1ffc12bcb751aa1 0x153c0f283bf046e 0x23bc1d38b25072e) (w 0x29fc1b684850e66 0x389c1ef84a10c02 0x7642a683f310b6 0x254428089e510b2))) (q (q (w 0x279211bc0311812 0x1a2414c425784ae 0x205c4158191014a 0x1640ae86050f9a) (w 0x197c12b87ff13ba 0x389c300885f0a12 0x95e018895113ca 0x15a412b81e5077d)) (q (w 0x23bc36e82370b62 0xf7c24283970e66 0x216c1b68b25074e 0x7642a683f314fe) (w 0x389c28084a10c02 0xc44a889e51812 0xe9c1c941d990b2 0x1f340b887fe83cb))))) (q (q (q (q (w 0x8de4a880a50162 0x1ccc3468ae11aa1 0x1f9407f85e50612 0x279471383df10d2) (w 0x34e4219425790b6 0x142432f8191046e 0xc4300885f067a 0x21641ef81d910ae)) (q (w 0x20ac4a889e51c4e 0x15c440b81c90c0a 0x79412b88411a42 0x16d430085170942) (w 0x216c018850103b2 0x25444f28e2710b2 0x17ec12b884084fb 0x216c11b8c8506da))) (q (q (w 0x9f46a889e51c4e 0xcf428b84a10a12 0x16d4280860110be 0x279401889511c4e) (w 0x95e42c81d910ae 0xb2c4c68bf30fd5 0x6ac21981750e3e 0x180442f833d07ae)) (q (w 0x153425e81d910ae 0xfcc302882b046e 0x302471385b50a02 0x2544018850913ca) (w 0xc24323427d90b2 0x1fac2eb88690fca 0x250c3d486a5055a 0x3c417486e511ae)))) (q (q (q (w 0x724707827d093e 0x180428b84a10ae2 0x37840d48cb50ae6 0x216428482370a9a) (w 0x18144158841048a 0x16d4280825707e6 0x302401889511c4e 0x31841b5423793ca)) (q (w 0x23c42b4823684fb 0x6a413e8233045a 0x32d46f086050b1a 0x140412b83f30a9a) (w 0xc44a88e270b6a 0x210211bc9e51812 0x8cc13e86bf11e2 0x16340d481f707be))) (q (q (w 0x37843ff885b0c0a 0x130c4a9854d196a 0x216411b84d102de 0x16d428084a10a12) (w 0x302401889511c4e 0x68443041a993ca 0x15341f9885b07be 0x215c42c88150a72)) (q (w 0x180442f84a103b2 0xc44a88e270a02 0xd8a0fbc9e51812 0x134411bc54d1c5e) (w 0x8dc1f9428b8c02 0x7dc0d4828b04ae 0x279460485010c02 0x180c0ec803112a2)))))) (q (q (q (q (q (w 0x19bc42e403193ca 0x76672581848353 0x21844328db51055 0x9ec0ec41f790be) (w 0x95e0fb8816846f 0xc45a78abf0ca5 0x20840de856c8517 0xefc6ad85890172)) (q (w 0x133c26989630692 0x27b445485010982 0x1d84306860313de 0x171432940b98062) (w 0x8cc5228e4b0a2e 0x21020dec031175a 0x3ac18780990e56 0x171413f808d0ca6))) (q (q (w 0x291428b81850012 0x15c10f87ff02ea 0x12840de884f18aa 0x16c442d850909ae) (w 0xec1b685ab0aa2 0x2da46ad83b9077e 0x14044b18a710982 0x23601889ed13de)) (q (w 0x21844328b5910bd 0x1ffc55c872f1596 0x31241b6860b1b12 0x6f642d83bd1ac2) (w 0x9fe1eb83df1a3d 0x21945ef860b1055 0x148c4ee850f0ffe 0x10b4229861d0f9a)))) (q (q (q (w 0x1cb447788db131e 0x1f942f287330e5e 0x1284430886710be 0xd2c19d885b09ae) (w 0x258c26984c115ea 0x21644f780310a02 0x205c02c81bc851b 0x2a1417487ff03a6)) (q (w 0x3fc43088ef0d1a 0x187429341bd90b6 0xf8405981950862 0x1d54244837b06e2) (w 0x20ac0de87270e66 0x1f9443280ff0c16 0xf7c430886710be 0x145442c827f0476))) (q (q (w 0x135c250828d10b6 0x2bd41a5834d0676 0x14044b184d30982 0x4ca0dec9ef0062) (w 0x31944e5828d91ee 0x2e40de884105f2 0x193c324857309ae 0x2342c48af5069a)) (q (w 0x14044b184d30982 0x6f64f689ef0062 0x230c0f9821f1ac1 0x2bd41b385b3037a) (w 0x258c04685950b12 0x27b428084c109a6 0x7ca046c03113de 0x80c46183970aaa))))) (q (q (q (q (w 0xa4601884d3037b 0xccc2c983a71b99 0xc414881a9037a 0xa6e3138b328523) (w 0x6f40d485930b56 0x2e414880310a02 0x1446c04291811a 0x121a0f8c1f103ea)) (q (w 0x2c0c6c0429d81e2 0xe5c53f429f83e6 0x16cc46185930a9a 0x5d2150c7850b62) (w 0xa7c0c28a41059a 0x23431b8d17124e 0x6a428084d70a12 0xf7c49542a78062))) (q (q (w 0xc431c82c990b2 0x3c59d42d58cde 0x26f42948ac30866 0x1e1c3c4837b11b6) (w 0x229c28785bd0ece 0xb5e4418891115e 0x31d43c385a11b89 0x218442f850f0b7a)) (q (w 0xa9c2eb82d505ae 0x2403085ff10ca 0xe5c19d8a390e2a 0x72430a88c315ea) (w 0x6a428084d30942 0x2e404682910542 0xa4604686010062 0xa8616682cb0309)))) (q (q (q (w 0x1f3441580a51805 0x128401886391256 0x3154520833b06da 0xa9e0d4866f02e2) (w 0x210441580b10d7d 0xc431c892b0ffe 0x216415382d78942 0x10ca153c66f03d2)) (q (w 0x5c419d87cd014a 0x2a141b687ff0772 0x277c4c7868b090a 0x85436186c50d92) (w 0x1f94495882b0322 0x18e432f885910be 0x6a426b84a10cde 0xb5415388170062))) (q (q (w 0x180430285ff10ca 0x23405c85010a12 0xa9e0d482910392 0x153c14586e91081) (w 0x2cd43e682a10c6e 0xf7c242872d131e 0x20ac2b5886506da 0x2174302897b0bfe)) (q (w 0x136c4b182ff0fca 0x249c52f86530942 0xba601885890392 0xc8e19c8aeb155d) (w 0x216442d82e90be6 0xba60188589196a 0x232191ccb50645 0xa4415380b905d2))))))) (q (q (q (q (q (q (w 0x2194043882a8523 0xa9e58e8422810f 0x18142ff81f71082 0x153c5d342e9855a) (w 0x164c2a68b288653 0x20842d887850b66 0x8de11b8030865b 0xd5619685a90c69)) (q (w 0x1643ff8109010d 0x318417a822d1082 0x61457a860504e6 0x17fc2ca85930466) (w 0x8dc1aa892d0b56 0xcb4148885910b6 0xca415680310172 0x6444154355811a))) (q (q (w 0x2043b586cb042a 0x217c118881703a6 0x108c420818510c2 0x181430085f50c96) (w 0x16542c485a90c6e 0xc42ff865f0ae6 0x195c56781d8842b 0xe5c1d383578062)) (q (w 0x145c2a78b25148a 0x32d457585ab14fe 0xcb41aa85ff042a 0xa4404680b90062) (w 0xbc01a83bc86ab 0xa0c3248211008e 0x2bd44b183670c6e 0x140426b84d30a12)))) (q (q (q (w 0x1814582402f8bfe 0x6a41488235005e 0xc404685ff06aa 0x216402c82d6805f) (w 0x18043028b051892 0xbc57a8963069a 0xb54269866f0522 0xd540d4850110ca)) (q (w 0xc404685ff0172 0xd64bd856c805f 0x234148802f0b22 0x2d442f2402f8062) (w 0x108c41588411182 0x18dc30282830bae 0x216c3f289630aa6 0xa44017818510b2))) (q (q (w 0xb5426b84a10a12 0xc404685ff10ca 0x2e41aa81a90a02 0x26ac4838816805f) (w 0x1b2c4778a850ffe 0x20ac42f84850e66 0x197c42c885b0fca 0x1804204836d0172)) (q (w 0x17d411c86370c0a 0xb5401781810306 0x23405c85ff10ca 0x140426b84a10522) (w 0xbe1aa81a90062 0x11e40b819113f5 0x1c9c40b86dd1559 0xb541b684331482))))) (q (q (q (q (w 0xd2c4328c8510be 0xdac2ff80a50676 0xb340e281750f9a 0x1284284808d0cbe) (w 0x216401782ad09ae 0xc44b1885b0172 0x7161aa81a90a02 0x197c42f8cf9008d)) (q (w 0x20ac01782ad0522 0x5d43e680a50c02 0x7140c282390596 0x135c284808d1056) (w 0xc405c8859005e 0x11e1aa81a90a02 0x11c16182c70309 0x232023c02f011a))) (q (q (w 0xb2471341c58c0a 0x3d434f89df090e 0xb3c0b887ff150a 0x216c3f281c51056) (w 0x23405c863910b2 0x140426b84a10cde 0xd540d485090062 0x11c0bf8183005e)) (q (w 0x11e1b68118805f 0x8e20e2cba50351 0x71401842118302 0x34bc12b41c5805e) (w 0x107a11ac2ad1082 0xca431b42398122 0x25cc21942578a9e 0xa461df81670676)))) (q (q (q (w 0xb0e3ff897302ad 0x197c0bd829100aa 0x2e9442c808d0c0a 0xb1e05c8031005e) (w 0x15400a817701d1 0x263c1638bcb077e 0x2043b5876511de 0xfc424a88170012)) (q (w 0x7c420f8c6307ae 0x2e8414083170b52 0x95c11b81850c6e 0x297c2b988ed14fe) (w 0x17cc5a48655058a 0x18043028335066e 0x2e9404680b90bfe 0x3a6018802f038a))) (q (q (w 0x227c0f8c2cb0c6d 0x61419480ea846f 0x263427142c7846e 0xa44391871f1596) (w 0xdac1db81ab02f2 0xff403b807d058e 0x2164302849b07ae 0x16542a683890c02)) (q (w 0x2e141c08339196a 0x2e9407480b90bfe 0x714018808d005e 0x854156808682f3) (w 0x4944208a810ffe 0x2fda0d5c0f11592 0x6ac00482159c5e 0x15342d98179092a)))))) (q (q (q (q (q (w 0xe2c1c48339196a 0x18140748b850702 0x71442c808d0bfe 0x10a074c0b9005e) (w 0xe2c47b88c300a2 0x250c35287e08087 0x55c04386a101e6 0x33a43ff89731082)) (q (w 0x2164302865f1482 0xab432785ff10ca 0x10c00486370596 0x132402585b30466) (w 0x95c0c280b9099a 0x85465a85950c92 0x3a44cf808d0a9a 0x21e0e28031005e))) (q (q (w 0x124c1db8a7b1535 0x8cc1b58043010e 0x95c31b818504fa 0x19242c485b30096) (w 0x133465a854d0b2a 0x714074899f0992 0xc4046802f0c0a 0x27b423981a8805f)) (q (w 0x31b440f8d968087 0x126c11981810012 0x5d460e815d00b2 0x16ac2ca83bf1442) (w 0xd94342804306d2 0xc4260850708e6 0x1f8a025c02f08ea 0x24c6448841062a)))) (q (q (q (w 0x8cc02d8181000a 0x126a043c031102e 0x24046c11b0296 0x8c402b8185062e) (w 0x12c21a8861010e 0xefc51084c108ea 0xd943428573066a 0x16541d5838b06da)) (q (w 0x10c01883690b56 0x32240b1404b805e 0xc5c18a8841030a 0x18a432a40878062) (w 0x288426680870127 0x16ac2ca836d0ae6 0x27bc021803106d2 0x27bc0498030810f))) (q (q (w 0xb0a049c02f0096 0x2a5440b40e98cbe 0x23bc074805918f2 0x217c287855f0ed6) (w 0xdb42b988650c02 0x1a14430808702f6 0x11e405c8365077e 0x27bc04986050926)) (q (w 0xda402185ab0096 0x12c4f785ff005e 0x205c0198a94810f 0x1dac47780e900b2) (w 0x219442f850f0abe 0x193c30285ff0c02 0x27bc4308479010e 0x15cc05c836d0096))))) (q (q (q (q (w 0x10c1df83690b56 0xd943428031066a 0x10c1dc8c07005e 0xce017803106ca) (w 0xefc074884d1461 0xc44cf838b0172 0xe0423880330672 0x389a021c605005e)) (q (w 0x1a7c0dc855f0a1e 0x1804430885f0086 0x17f42b9838906da 0xbc01983810672) (w 0x5740ba40438062 0x141c3da83bf0282 0x105c32a804313de 0xce42078c71133e))) (q (q (w 0xc4019802f0702 0x205c00f8a9a8087 0x2a944208acd0012 0x1ed40a08175109a) (w 0x103c4f788610a0e 0x195417f85fd0ae6 0x12e0788031082e 0x2b34043c22d102d)) (q (w 0x2184552884103ea 0x1ffc4ba87cc8127 0x1804659801f0126 0xedc025847110b2) (w 0xbfc07880430676 0x19542b9859518e2 0xce420b85fd081e 0xbc22480b9133e)))) (q (q (q (w 0xe041b680310066 0x6a2021c3890716 0xe0402189ed0876 0x17fc5c24043805e) (w 0x27b40d484c108da 0x10c018802f0172 0x103c5df83fc8097 0x2e44cf8aa9189a)) (q (w 0x10c0188033005e 0x13044b2404b8096 0xc4021804b13de 0x216450087cc8087) (w 0x13c58787ff0f6a 0x112405c865f00a2 0xcc0188963005e 0xf7c09f404b93de))) (q (q (w 0x5cc63985b08127 0xce423e8593075e 0x3b4049411b92c6 0x183c11d88651056) (w 0x5740af80850c0e 0x21643e68a010ffe 0x46c207841908de 0x112432f804b0012)) (q (w 0x28e4021885b005e 0xee419d80b914fe 0xc44b18507077a 0xcc5a089ef0066) (w 0x2e45e0404b8172 0x12c4f68601005e 0x2b2c2d2855e8097 0x16f2049c50f0f0e))))))))) (q (q (q (q (q (q (q (w 0xf7c287809314a6 0x10ec1d48aab10ca 0xdb401881a910c6 0x10c42d80b910b2) (w 0xcc017804b0f26 0x164c586832c8127 0x10c01780b90062 0x10c05c8093164e)) (q (w 0xbc025879310be 0x24e2ac82130066 0x46e4f68af1164d 0x2e401885590126) (w 0x24e02580430066 0xce44f6846d0351 0xbc018838317ba 0x374209fc04b0066))) (q (q (w 0xcec65989e1003a 0xf7c04b844918aa 0x1f341d48aab10ca 0xc40d484770876) (w 0x2e442c836d0892 0x12c3c9804310b6 0x24c40b8033005e 0x24e32f813f10c2)) (q (w 0xc45928c19072d 0x12c3c980430172 0x24c09f8033005e 0x2e4018813f0236) (w 0x24e02580430066 0x24c04bc60113dd 0x4244f987fe8237 0x183c5f8414181fe)))) (q (q (q (w 0x27820a5c0310caa 0x216442083df0282 0x21920bcc5b50296 0xcec0bc81ab8c0e) (w 0xec01f83bf15ce 0xe5c42d80070082 0xcdc20b8415027e 0x10c01784490172)) (q (w 0x46c049804b06da 0x27b458780308087 0x8bc5678184827f 0x16c42d5854b027e) (w 0x11f43da87930752 0xbc05c803113da 0x46c049804b0066 0xbe04986010086))) (q (q (w 0x2f02019c36715e9 0x2bd422f8cb3134a 0x12e3988d3a8087 0x1c92049c02f10ad) (w 0xcf459f8b870ae6 0x101437b40b98a1e 0x377c16f8d3b091a 0x8bc379818504c2)) (q (w 0x74c2c388170ede 0x6e44c68d9d039e 0x148c3a9874d0e62 0x27bc30a80310c72) (w 0x24c1ba81a90b3e 0x92430c411b8a1e 0x73c022413f87ca 0x196c69d404583ae))))) (q (q (q (q (w 0x1a34398817985ca 0x1146ce876b0ed2 0x7161ba8639027e 0x2354519840b0b79) (w 0x26bc6ce83dd0eca 0x4340858a37008a 0x18e408d8341038a 0x24c0d4859f0062)) (q (w 0x102c4c440458a1e 0x1d9451984810e0e 0x75c0bc411b8abe 0x42c09f4179821a) (w 0x123408d84848217 0x1a043ca86fd07ba 0x148c00981790216 0x1a3451687310a4a))) (q (q (w 0x157c3b587650ed2 0x14e4319854f008a 0xe6c2c985b10b56 0x143c05c885908be) (w 0x6a422480310c72 0x24c1ba89ef0c2a 0x4e4f7885b1c4e 0x1164cf8c191829)) (q (w 0x205c05ccdaf0101 0x218416c81a90462 0x218416c80b88217 0x25cc6ca81688173) (w 0x73c354413f8132 0x2b0c2b081b50eb2 0x236c56585230a52 0x5ec09f84310e46)))) (q (q (q (w 0x1814085818504c2 0x143c0d4859f0c2a 0xcf423c886110ca 0x2e54266809310be) (w 0xc419a8333005e 0x11a442c80b9102e 0x15cc2ca844913de 0x17fc0228a21196a)) (q (w 0xbc01888610026 0x4e42f81a913de 0xc4009862d1259 0xa2a009c1a913de) (w 0x24b405cce350c66 0x6a44f780310b12 0x27bc05c85aa8217 0x2cfc71340b98352))) (q (q (w 0x24c4f7844910b6 0x734354417990b2 0x2b0c2b081b50eb2 0x236c56585230a52) (w 0x2eec58189c2838b 0x1c8c218809912e6 0x377a0e2c817038a 0x72437782f50476)) (q (w 0x263456185610eb2 0x1c8c38f88db1596 0x7140bd813f0862 0x1124017863904c2) (w 0xcf40d4859f0c2a 0x305c302809310b2 0x17fc432850f0062 0x203a09fc86113de)))))) (q (q (q (q (q (w 0x108c11881f30082 0x2e54327813f030a 0x15cc01786050bfe 0x164c22f84710b2a) (w 0xcd44f780310352 0x17ac3248b94827f 0x11409f8a20838b 0x15cc2c9845f02f2)) (q (w 0x210408588610172 0xbc018885f0026 0x27bc30081a913de 0x17544e08c568027) (w 0x1f34052882a808b 0x20ac07682948173 0x2e421887270dba 0x181c305885f067a))) (q (q (w 0x112432f80450476 0x24c237840f082e 0x2164018833717ba 0x42e009846d08ba) (w 0x52c29b800506b9 0x7242a585b30376 0x2cfc2b1818510be 0x19542b98595061e)) (q (w 0x3c40a0884116be 0x1c7c56589df091a 0x105c19a84490e46 0x2184049837515ce) (w 0x42c43283df0a32 0xddc42d845d10b2 0x105419b840f17ba 0x4c2368031005e)))) (q (q (q (w 0x2fe430780b8827f 0x4fc5c3885f08de 0x112422e88590126 0xddc42d810b10ca) (w 0xbc20a840f17ba 0x42e19b80130062 0x4fe0ff81fd05c9 0x12120a5c4c11729)) (q (w 0x15cc4ef8b5f0942 0x2e1c59f83df0e3e 0x21640a5885b06ea 0x1124018837310be) (w 0x218401788570026 0x6a62698b9082f3 0x1c9c36e82971055 0x61c07680b917f2))) (q (q (w 0x52c29b885b0c1e 0x14641b4836510b2 0x5e419c83730f6a 0xc432f81a917ba) (w 0x21940858449005e 0x4c21d814b8026 0x9260fe877282f3 0xc40bc84d31831)) (q (w 0x27da0a5c0130296 0x389c08580310a36 0x5e61b4814b0b6a 0x5e442f854b03b1) (w 0x16ac0188657159e 0x11244ce822482f3 0x2164415802f10ae 0x182c009814b06e6))))) (q (q (q (q (w 0x164c3da87cd102e 0x4c0a5803102f2 0xf141bc808883b3 0x24fc3e687e5076a) (w 0x10b439387230d2a 0x182c19e80ed0172 0xc5c1eb860710be 0x17bc55e8655008a)) (q (w 0x7645108231030a 0xdcc3da833910b2 0x21840bc85950b26 0x215c018810b0892) (w 0x52c2da8e27005e 0x8240c240898026 0x2084144854b0cae 0x2df44fb8589125a))) (q (q (w 0x389c018810b0112 0x52a044c14b0b6a 0x2dfc13f410b8c0e 0x2e42188c030e4e) (w 0x197c305882b01da 0x311c0bcc85910b6 0x42c28a885f067a 0x216c430885906ea)) (q (w 0x31ec23a8b7d06d2 0x22425089630982 0x52c2da8e2710ae 0x4c224802f0062) (w 0x4c50a80928027 0x135c0b785048027 0x7f411f87728113 0xe7c2af85bf17aa)))) (q (q (q (w 0x26345168d3b064a 0x1c3438789df0372 0x18e432883b50bae 0x28542cf802f0062) (w 0x143c1ba85b508fe 0x2b54397410b90c2 0x285408584a11a76 0x1bf2085c8610a1e)) (q (w 0x240138681078a 0xd0422380c9019a 0xf941ee83d70676 0x1c4c1da40278026) (w 0x15cc2af87690297 0x143c013810b03b3 0x20ac433886106ea 0x39c306885f0c22))) (q (q (w 0x16d430189ef0352 0xbc50a847f0ec2 0x16240e140278062 0x9c42c410b8062) (w 0x7245bd402787be 0xa5c36c8acb0aca 0x245fd88170322 0x197c04c80c9019a)) (q (w 0x7645b440cd9056 0x111c19d8d0306be 0x42c430850f019a 0x18343b080ed10be) (w 0x50442081710c22 0xbc4f788590a12 0x3c42da8a150026 0x7041398184819b))))))) (q (q (q (q (q (q (w 0x15346f082f70c6e 0x42e2ca89630c9e 0x9c24188850199 0x10c2013c3d707be) (w 0x148c3a989bd1a92 0x194c13a827f0a1a 0x205c42781850bde 0x2e429c855106a2)) (q (w 0x182c2d5882b01da 0x29c442c885f067a 0x219428089630c12 0xc4009850902e2) (w 0x28540138e2713de 0x1d455e8090819b 0x133c2f6841f008a 0xa540d886d88123))) (q (q (w 0x182c41e842701da 0x197c28d851502f2 0x1284430837508fe 0x8ec4f780130a02) (w 0x8941eb8421008a 0x5c42c485010c92 0x4c4f788650a12 0x9c7138031019a)) (q (w 0x289442f4141942a 0xce40a0833b067a 0x219404484210122 0x27bc009850902e2) (w 0x164c1eb80271c4e 0xc450a80cd0b12 0x9e013886501b2 0xc44f78ba510b5)))) (q (q (q (w 0x2b3c18d40918026 0x16241bb40cd8062 0x45c06680d98b26 0xc4017849b154a) (w 0x33465a899e819b 0x244018885b0283 0x5e650a83d7004e 0x6c600380411a1d)) (q (w 0xba40b58ad9102d 0x124c1ca80410076 0x181401884c9005e 0x244c13e822c8387) (w 0x8d40fa81f7102e 0x49409581291082 0x181415681c3093e 0x193c32486010c6e))) (q (q (w 0x17fc0bc85950b12 0x216c066899f0a9a 0xc41eb80270122 0x2a6a013ca150026) (w 0x8d440b827d1226 0x180431b82e90c0a 0x1654327864903ea 0x27bc009854d0bfe)) (q (w 0x3344cf8cb50062 0x49401889ef142a 0x15aa0bcc12b0252 0x127c0bc858901be) (w 0xc44f78a150bfe 0x33435d899e81bf 0x5e601889ef142a 0xc450a814113dd))))) (q (q (q (q (w 0x18040e186368283 0x5e40a0864f0c92 0x3344cf854d01be 0x27bc50a80130062) (w 0xcd430183fc819b 0xe5400389ef0bfe 0xbc01885890b26 0x6140d8823481bf)) (q (w 0x2cbc31b827b0c0a 0x37c19c85f30c02 0x16540178495072a 0x4c2ff85890b26) (w 0x18da06fc03113de 0x17cc09d8655023e 0x27bc0098339133e 0x2a7208fc0311946))) (q (q (w 0x33a411a8185046e 0xff4248864f00fa 0x18dc3028603172a 0x17fc2c4802f0c02) (w 0xcd465189ef0026 0xc42ca8593023e 0x4ec30181c48277 0xbc06f811f066a)) (q (w 0x16242c9859513de 0x9146a940df8062 0x20ac42c8841067a 0xfac4328ba10a1e) (w 0x2efc0c2885f0c0a 0x153c2a38339133e 0x218406f85390a9a 0x28542ca85930b12)))) (q (q (q (w 0x33401889ef004e 0x2d244cf829a819b 0x16ac01889ef0a9a 0x2852066ca15019a) (w 0x1be456140df8b56 0x46c42c8791067a 0x1cc424684850c06 0x157c3b28769145a)) (q (w 0x28542cf86390a1e 0x17fc43283750c2a 0xd5a08dc03113de 0x15ac07383a71c6a) (w 0x47e4f7802f0062 0xcf410487a118e9 0x2b3c42c85d7030a 0xc430186570ca2))) (q (q (w 0x47c430850f004e 0x25c42f85b50a2e 0x285406689ef1c4e 0x4ee50a89ef1c6a) (w 0x170c27d828f14cd 0x263c51989150a52 0x1cb419e8c0311b6 0x180c24288590e5e)) (q (w 0xdd4287813b0942 0x1854013811f10c2 0x25c28b885f10b6 0x3344f78e270b6a) (w 0x46c430411f942a 0x217c08f85730b12 0xc4066885b012e 0x279a04bc027142a)))))) (q (q (q (q (q (w 0x1cc40a840cd8a9a 0xdd4287855f0ed2 0x389c300857310be 0x46e0098027012e) (w 0x14c3918dc90459 0xcf413e83630866 0x21ec0e08233014a 0x181430185b31062)) (q (w 0x140419c86490c6e 0x164c2ca8573005e 0x22342878027019a 0x5c43e98e270c02) (w 0xc40098a150a12 0x25c740811b012e 0x42a08dc0310026 0x1c7c54d89df053a))) (q (q (w 0xd8c219800300a6 0x8cc052833d04fa 0x16cc41b88810382 0x192431b86050c06) (w 0x3a0428083390942 0x229428481710fb2 0x1654017811b111e 0x180406685890b26)) (q (w 0x4c50a8027012e 0xc40098ba50062 0xdd449d40cd812e 0x37e06680de8217) (w 0x37c313854d15d1 0xc450a8097019a 0x18443388840819b 0x6840c28859061e)))) (q (q (q (w 0x16ac72585390aa2 0x157c2e185730ca6 0x2b2c0188a150a1e 0x12143968a330e5e) (w 0x2a8206fc02706ea 0x2e421982970676 0x183c32f882b01da 0x217c2a4860d10b2)) (q (w 0x1cb436e898f01be 0x14641ba84850e66 0x12844b18b9710c2 0x14240b88027005e) (w 0x25c0188013142a 0x1404066885b0b6a 0x42a06fc013012e 0x39c430850f175e))) (q (q (w 0x4c017851b0a2e 0x25c2da81a9004e 0x33442d8031142a 0x258a085c0df0bae) (w 0x217c280864914e2 0x285404b80130216 0x24206fc0df0062 0x24606680df08fe)) (q (w 0x397442d40cd8356 0x9c01884a10982 0x2e419e8501012e 0x5c4304860b10b2) (w 0x219404b80130a12 0x2184066885f0122 0x10cc30580b881bf 0xcf42918753137a))))) (q (w 0x39c304850d10b2 0x24b426084d30a72 0x33442f80df0a02 0x9c017809110ca) (w 0x4c50a850902e2 0x13c0970062 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17531416866987303042629638),(6,9150620989088540393569),(9,1777793),(12,63),(17,38689869393186286123597850),(18,213308745809945),(19,10671366223),(23,1695873),(24,2064513),(25,8634125685069908115657),(26,136905037275306),(33,75264266383184937822576844),(34,74962403921718345767469234),(35,12766061192959392145434),(37,15827788350986566361114),(49,2596457950851484363688857282224150),(56,65289816507438526505386137),(63,74961887142613322904313953),(64,109416715953224384858914863),(67,93469629595694),(68,1139534415279677597),(69,136355885326525),(70,8117553784115227156620),(71,6789217058629136621718),(73,1056846),(74,65289816399338940839149714),(80,516155),(90,1612416766616289350),(92,100065759387671),(98,118207768879242),(104,725166959570427995),(108,76473450488742895968469198),(110,851248505401106459),(112,9335169527061702738093),(113,835670),(114,477427745224744987),(115,76473450479738995181469900),(116,10552501480548283383937),(118,136351656902713),(119,121510733349021),(140,12765664862997775466522),(142,76170997623352613229904026),(152,837756402579759239),(154,3210102802481504575510),(155,109412029908202684592807978),(159,1414190210337841178),(161,129207314800775),(162,138546586230899),(164,109415387251655096578826282),(165,235850546364486),(167,9150638968851158327395),(169,1288063580369010710),(170,157234323775514),(171,157234323775510),(172,65892212823396703455666198),(176,316950432973831408656149200956),(177,132503030800430),(190,222104838832168),(197,31131758528153741401669642),(203,10847144907794660253719),(210,7637740269920173834383),(211,100067437764751),(212,9335169527061703041229),(213,1892466),(215,128658296430691),(220,3416427),(222,8634058125027982057643),(223,128104850071694),(226,42041886293351530485229595102545559756),(237,32038452888361113923944458),(240,1058442681200779430),(241,9334894775043940892811),(242,995415378242396298),(247,76473450479738993033724076),(248,9187577554574280925337),(256,123709823836364),(261,8670987648569691218088),(264,131953543487660),(266,1044953874698936455),(267,166029410254879),(269,37783396492986988307562525),(283,75264192569185943292158081),(284,4949452702198146668784348896100498),(289,93694038682141518159069203),(292,37480832969660159670706216),(295,139104395591853),(299,1121530463808848041),(305,1378133375638200343),(311,7707632599821051413454918989324364),(312,102261762416683),(318,8560262138233877758119),(321,616567288136508743590943850657),(322,126458200178759),(324,1139543212648267957),(326,8043712748132119044242),(335,1053956123936522411),(336,136901614207129),(339,8929070911222122463402),(349,36573105438651826991104025),(350,2103172047373022330904),(351,4427475311459307946008),(354,139104597278893),(361,1135028616763613340),(368,1414163272303001642),(369,1414163272303001626),(370,1414163272302936090),(371,8043492070650799120522),(385,11585118260682304167978),(398,8670811989490915508392),(400,9298244509317503254700),(401,75264524664632913168072911),(405,576504186167091222),(406,76473745654661373983580336),(408,504455940461412428),(415,1504250109599760391),(418,3173191300482848604166),(419,103375185313602399407587406),(423,1117025214578606280),(425,968387731553378443),(433,70126184012817579608973446),(439,3357685767219580125190),(441,123709622509772),(443,8634067138824709456076),(446,3911088088881178435594),(450,1085496717511073962),(456,1053963823470985419),(463,1630361895557636173),(474,183623744045126),(477,3431468238262302228486),(490,1139531665762648237),(500,846853145309220565352855535686),(502,131953543487656),(505,123709890977992),(518,124523639479311455545344020),(529,8929070911221921120426),(534,1540279456911474758),(535,1540279456911474710),(536,1540279456911376406),(537,1540278906820018198),(538,123709823377565),(540,614091105900292572029438845135),(541,136904298930380),(542,1094477526070542490),(546,378344153630998568),(555,1837521980254421017),(560,1085497266461556937),(565,134156258082940),(568,136903761952921),(573,1117015867454570701),(578,1558296054712647754),(579,1558296054712647706),(580,1558296054712582170),(581,481918149437284378),(582,1558295504352788506),(604,3542193746401240383516),(607,136904298946720),(613,9298240006267967611082),(616,123709890822301),(618,136904298463389),(621,139103053611165),(622,1008927827197239452),(625,7505387898413048040905252072546458),(626,871585959134056323020663562327),(627,1058442130840871051),(628,1914089222441615402),(630,104576326562183575607918598),(631,12765628834200420605963),(632,1504258906229694538),(633,15090724729620757995530),(634,4243142995755611013126),(638,1585337444088905816),(661,121510599188622),(662,128106460790951),(674,891425031574052344718489354278),(685,8458081755156015649691427482067026),(686,63145347830456800377835441619514777626),(705,1892472),(706,33853944816841031007174696),(711,76473708765686172778922184),(716,1080994218401956011),(718,9298240006267967209642),(753,70730241049204429214081162),(755,129206509101195),(764,626472622208523650349258932396),(766,139104060383445),(814,990912329109119178),(817,28992077886),(826,120410617782426),(828,218254266155014),(829,213308745809960),(830,1013412731167121555),(831,222652312666118),(832,224851335921670),(833,224853617901608),(834,129207314800838),(835,6862977020473640075402),(837,3514655),(838,3547451),(840,10551929457416385806361),(841,716156463526002822),(843,3186971),(844,1878051626175143962),(845,3547421),(846,3383583),(850,11437499272096421175318),(851,4722776344524556066838),(852,216057524879400),(853,218256548134952),(854,220455571390504),(855,3911169165217732329512),(856,3187015),(857,138552290541665),(859,17531343052985563827470346),(860,1013412731167154326),(862,17531121683048928624328710),(863,3394610782212584628246),(864,113643749955257344492765209),(867,4722830387719816208426),(869,3547439),(872,138548934877277),(873,930969599781064652067789275161),(874,4722911482202137542712),(875,4612231017210124419128),(877,2810167),(878,3547447),(879,9298276032309361516649),(880,113810124955694),(881,576514084792107070),(883,4722780864068645797914),(885,118211392823431),(890,38689574245281106435366974),(891,26642907212),(893,27179778124),(894,27381104716),(895,3318099),(896,4612122917624525439038),(897,14020088508102268911676),(901,32039412254177976394006534),(904,4722776353871411855422),(905,3514703),(906,1049465171377447046),(907,22750593100),(908,3318109),(909,1288077325875011610),(910,3383639),(912,316947410253454002462005059606),(916,6973693518111768363158),(920,3514715),(922,1139543212648317130),(923,563003285842886718),(924,70729798241776068778418319),(926,1085468127255675049),(928,3514721),(929,11437373169657520209951),(936,87421443301514),(941,1824024375511933004),(944,1859799),(945,1135037413930541228),(953,37480832969660159670714408),(956,986391685037965471),(958,3481969),(959,4722645736836559159318),(960,7505387856700126030729720984199195),(961,13356005721448725102666),(967,76171477306278366437531848),(969,121510599155912),(971,38690090862204860565749816),(978,103366643605651),(979,23287824446),(981,4612231017210392854588),(986,123709622419609),(987,3383667),(988,4722929496601989447742),(989,28186771518),(990,28455206974),(991,316947410474810426097557692478),(992,36573880323514957748928556),(993,76171476923427309207920729),(995,1761334),(996,4908922549543589407519679718031407),(997,69520097636378601299853359),(999,106394622638973022024507484),(1000,11437499272096421175334),(1002,1117015863091470423),(1003,8486186877131357364311),(1005,1117015867252736089),(1007,70729798237272470224715911),(1017,842270998598467723),(1019,76171182126839191989092411),(1020,70727916245988002899673119),(1022,576493741612089370),(1030,1080987069696950302),(1034,1135039612953886941),(1036,13355960682153647882282),(1037,129207784136843),(1038,166037933244458),(1039,1053958323832209555),(1040,139104396075184),(1043,9298276038911934242894),(1052,8855473083357954695207),(1053,129207783759915),(1054,9150548930945954291766),(1058,132506923163821),(1060,129206509232267),(1062,990912328840241299),(1063,139104395583661),(1090,2039894),(1097,86447125308449252069752879),(1105,9298167937122211668057),(1112,1058466323049865370),(1117,76473450479738993235148974),(1120,111829918476942290041921591),(1121,13892935819),(1122,9150621011627119288416),(1123,3449209),(1125,25841073643542),(1126,13872496542763753201752),(1127,27717009470),(1128,13909362977973501091862),(1129,579416089308092343225110610058),(1132,131951999328286),(1133,3481959),(1134,38689869460746876463071270),(1135,4722911475605067776056),(1136,4464634545523806371902),(1137,990912328974688403),(1138,127008023109834),(1139,1761394),(1140,134702725243050),(1141,113813010735243),(1142,120960977592459),(1143,3547423),(1144,1058448728514674830),(1145,12765709902292852490266),(1146,96218677321870),(1147,13892804747),(1149,28723642430),(1150,38690090731581227435180057),(1151,13892698183),(1152,1139539913509036205),(1153,14020088512500852293692),(1154,131956429242426),(1155,1360143716475920431),(1156,788217356300238983),(1157,1966177),(1158,1139543211641249949),(1159,12215107647),(1160,38689205310399632647012426),(1161,96217938935951),(1162,12618090910408166268998),(1163,932333094467477639),(1164,11142887389289425362991),(1165,1094477525801844870),(1166,8302021240799134081227),(1167,38690090862199362336251929),(1168,14020088512500382261301),(1172,88521223381088),(1173,121504357154906),(1174,139104396075240),(1175,123708548317337),(1177,3121505),(1178,1139513522008596634),(1179,1013428124329910414),(1180,932341340871843994),(1182,1139539913509298381),(1183,3481935),(1184,2744623),(1185,3449143),(1187,15101239507),(1188,3383643),(1190,3416379),(1191,1751930493697449994),(1194,102814874558598),(1195,12802616916633994494044),(1196,8670983143871089336523),(1197,87421711769734),(1200,139103321718937),(1201,139103322218696),(1203,1139531116141191322),(1204,139103322202272),(1205,3481903),(1206,576494839244472342),(1207,932332543839166598),(1208,129207314800782),(1209,963870386419859479),(1212,136349642858551),(1213,2040035),(1214,27918336062),(1215,129207784038539),(1216,9335065932723656450247),(1217,8670987639222433071242),(1218,120407194820742),(1221,3383607),(1222,3416435),(1223,3449175),(1224,1292580927314640918),(1227,932332544376094859),(1228,1013431426757615773),(1229,70375656841263),(1231,139103053766856),(1232,9150593984536427307062),(1233,3416445),(1235,932341340804694166),(1236,932333094467510411),(1238,85768014127131),(1239,26038927436),(1241,990912325216264334),(1242,788217906391629963),(1243,720663361889591342),(1244,842269349196808334),(1245,986376289995923603),(1246,3514711),(1248,1859767),(1249,986391133402873998),(1250,38690090848697359949873208),(1251,842269349062525062),(1252,8080624275417260540046),(1253,102815008776326),(1254,1058448728581857446),(1255,64684246680382504472526987),(1256,842269348257251467),(1257,87420973473870),(1258,12215238719),(1259,100065155334207),(1261,986402131471908998),(1263,3416411),(1268,127008023109774),(1269,70730241089747271422206090),(1271,16644833409),(1272,1035948325181448397),(1278,932353986195079302),(1279,576493191252230170),(1283,626472622208528154501192302766),(1284,842269348726947979),(1285,133055537406035),(1287,13208413754460270542886),(1288,7708172398800220013494626989596701),(1289,8633787858466026315806),(1290,1966159),(1291,8634085096041432768608),(1292,1094495120404332698),(1293,8265123215508995563547),(1294,276899939471884560332918084593455772982487469420437531),(1295,70372905181206),(1297,1135030266030686301),(1299,129206173802669),(1302,3449191),(1303,127007485706375),(1305,3449203),(1306,933974),(1307,213856219643910),(1308,13893189767),(1309,623996742093032377855052742828),(1310,6604650535400697315462),(1311,623996742093032377854448730280),(1312,113813010899103),(1313,118211392684167),(1314,1139543212648317098),(1315,118211392954503),(1316,716158662750707862),(1317,6899915548466227757198),(1318,8634062630277010899082),(1319,9187537012281761718472),(1320,120410415939723),(1322,101716705263788),(1324,1687649),(1325,1835214),(1326,139102985822269),(1329,100615985488010),(1332,113810661818503),(1333,13651153631026661179442),(1334,824246703410593945),(1335,118208171532426),(1337,932356184345927835),(1338,788217355763310730),(1339,113809588076679),(1340,15101296729),(1341,102816753819802),(1342,9335169527061300076717),(1343,1035945575932575944),(1347,8633918497494601515146),(1348,130307229155533),(1349,85770296074299),(1350,13208413754460270772294),(1351,1918659564040838266886),(1352,32340684347767820887670790),(1355,481918149437308975),(1356,1094495119531794579),(1357,8633913992245169733770),(1361,8929282601297611768013),(1362,990912328639144095),(1363,542278793643060787966204633110),(1368,8671005660219757420744),(1369,986406529451647123),(1370,8634062628074900676755),(1371,118211393175753),(1372,12765561280205473407007),(1373,9150688575524651630772),(1374,139102986346675),(1376,139100906021032),(1377,108816532174566936611143750),(1378,16175169641),(1379,139100838338653),(1380,990912328639144083),(1381,3481963),(1383,139104060407989),(1384,130303873360014),(1385,103915594293390),(1387,1058466323049701515),(1388,8486322025257252348046),(1389,8633913992245169840270),(1390,9150670554528803823816),(1391,9335169527061367455956),(1392,11585073225236054728730),(1393,1062978719843836079),(1394,128656685744225),(1395,15101239456),(1397,136905372827879),(1399,120410416078987),(1400,9335169526511208865992),(1402,1053962173465329862),(1403,1135039612953886924),(1404,9335151511563212128460),(1406,13892698187),(1407,1085496717645291693),(1410,76473487157030168680571050),(1411,981886983818403975),(1412,9298280541963685781725),(1413,1139531665762771132),(1416,120960976576539),(1417,599233709255209296722970951818),(1418,842273747646120104),(1422,102816753819818),(1424,101716571013289),(1425,8486466158039527440518),(1426,8486466158039729242251),(1427,579425459663930110101102878920),(1429,4722888963654916128830),(1432,1139544860908806301),(1433,1139544862318362829),(1434,12618009843415447429145),(1435,792729753094414482),(1436,4464503924089430466585),(1438,1878064824006230098),(1441,129207382008015),(1442,123159128227894),(1443,76473745650166570851860680),(1444,9335174027361318961352),(1445,120960976576587),(1446,13208337187768711700559),(1447,1139547610761617589),(1449,1062978719844114637),(1450,7383693401798483610300883088785451),(1451,931039717589282765553613455448),(1453,123709756604576),(1454,1139543212715376813),(1455,9335169527061367455961),(1456,114852675792886373922201692),(1457,940873120095325174620853338196),(1458,132506990600392),(1460,132506990485703),(1461,73450951463264434129682638),(1462,130305953980587),(1463,990912328638914717),(1464,1013430876934234265),(1465,76473192009122789901680778),(1466,157236001693727),(1468,73146911988722182323912850),(1469,8929066404872709161106),(1470,1139543212648243401),(1472,8965964399368870273158),(1474,8929215044004330766538),(1477,123709823836361),(1478,1135039612953878729),(1479,120960977158219),(1480,9335169527061703000269),(1482,599233709292125307270466224332),(1483,76473487400253688167121097),(1484,6899911046515867771027),(1485,1085496717980852429),(1487,1558330689328922698),(1488,1139547609687875765),(1489,1288059732078313497),(1490,139103322202328),(1492,1085468127255666827),(1493,139104396075113),(1494,97318457401512),(1497,87971601760283),(1498,69520134529876093897367686),(1499,38689869460746876731506730),(1500,130306826453197),(1502,113643749955257346237980728),(1504,1035947225669820618),(1505,1058466323519676623),(1507,8929215044004330725581),(1508,1121523865061097589),(1509,569517707961641409315949715604),(1510,1139514622124327080),(1511,8670987648569691291822),(1512,129207784562827),(1513,127007486197961),(1514,13208413748962376736809),(1515,767558189680284468151704805398),(1517,9298280541963685626060),(1518,1139543212648243404),(1519,10551947485560669921311),(1520,1135039612953886923),(1521,1094477525197996179),(1522,1666430276136091730),(1524,129207314800733),(1525,9187325328253854843050),(1526,13355924648406880313355),(1527,13892640843),(1531,113812943519879),(1532,12618090910408166268950),(1533,8929066404873044705419),(1534,7932942221043364503687),(1535,824246703410593939),(1539,9335137988668561154249),(1541,139104932864160),(1543,6936818045462168944774),(1544,576493741612023834),(1545,1085495068377907400),(1547,9335142492817742848157),(1549,8264857502583775559738),(1550,113812943659143),(1551,27717009467),(1553,1630397080600928354),(1554,131956429209654),(1555,131953609941046),(1557,716158662817693830),(1558,1058448728716075162),(1559,1058448728715944075),(1560,563003285909995582),(1562,1639378441600868396),(1563,986403780672577695),(1564,102816485294234),(1565,71031291808897980798419078),(1567,74960116115567355374223382),(1568,1058449279075868826),(1570,986375739837407374),(1572,8486322025257252274310),(1573,896312544523829383),(1574,120960977551507),(1575,8633913992795529773222),(1576,1013412731167154318),(1577,120411087610010),(1578,113812742463647),(1580,9335169526511544615112),(1582,8670987648019868237962),(1583,8486434619096563007647),(1584,109413622153383),(1585,8597218666330316988586),(1586,103366643761299),(1587,1058466323519627465),(1588,1288079525368029213),(1589,76473081472792229632860314),(1591,131956429013022),(1592,1139531116342476954),(1595,1103514961828012178),(1596,846779545021571226),(1598,1135011021960085660),(1599,1135011021960126620),(1600,98416425255046),(1601,114852675792886373519163437),(1602,34760011924705551143452694),(1603,968387731083485319),(1605,968376734960574611),(1606,8965964399368870363290),(1608,1058470171944542378),(1609,136904298455193),(1610,129204025663563),(1611,1878064824006098994),(1612,123708548309145),(1616,986404327542382734),(1619,963870386017198219),(1620,1089992620221554834),(1621,9298244509316563935374),(1622,792729753027199111),(1623,716156463526068362),(1624,127007485845639),(1625,1035947225669755014),(1626,136905372827849),(1627,129207784546474),(1628,13825351777),(1629,16107962574),(1630,569517103203583678677785886855),(1631,12617969311018801094687),(1634,9335151511563211866284),(1635,1966304),(1636,76170628652458287556034715),(1637,788217906391597191),(1638,788217906391621767),(1640,846779546095444138),(1641,846779546095444141),(1642,113262180704314),(1643,846779545692659851),(1644,871585959134110393705593569377),(1645,9335169527061367193780),(1647,1687665),(1650,126458199138375),(1651,842260551761551502),(1652,986399381686542483),(1653,1058449279075877039),(1654,86870009036822),(1657,12483739711),(1658,4722884429816101527578),(1659,9335137998015349260457),(1662,968370137823658119),(1663,752189109372567687),(1664,8670811988390866698375),(1666,73146948904731627220058258),(1667,62266099893248066636038278),(1668,119860592648282),(1669,136353267253345),(1670,1058470170803527855),(1672,1139547611231781052),(1673,7600878270131204579382),(1675,1139542662825058485),(1676,113259899002904),(1677,842261101919977606),(1678,128657693171867),(1679,1099002567986659442),(1680,71032730812578761746538634),(1682,7651057735),(1683,1085466478122492072),(1684,132503232192687),(1685,1085496717980590253),(1686,1657393389933265000),(1688,1657391190910009447),(1690,132506721837225),(1691,1139544862318485692),(1693,12765628834750780792858),(1694,990912328639144093),(1695,13355929156955920621615),(1696,9298140884736309698590),(1697,139104060145757),(1699,38690238436166247341850686),(1701,1499222),(1702,103367622207080622914215958),(1706,15839133775),(1707,7896134288640320413774),(1708,8634085150470546735193),(1709,74962293200719308108980422),(1710,12281716825),(1711,7895918098815776399390),(1712,8634058125027780444298),(1713,11437526291494759424041),(1715,6936818041062713122950),(1716,9298167934925336166493),(1717,1103511113872875695),(1718,123709756276893),(1719,1288072928298262554),(1720,120406858768467),(1721,13208386729564038815782),(1722,113260167438364),(1724,824246703410618515),(1726,4746653365566915461945481910894726),(1727,38884584370724171464149310769110007942),(1729,1499250),(1730,626472622208523650349258932401),(1731,316950433453550340663233151036),(1733,1499256),(1734,1035945026109628550),(1736,113811198763143),(1737,114852565094406981922807837),(1740,824246153319178382),(1741,12766200861180406939674),(1742,13355924648408021327914),(1743,9298240006267967250602),(1744,120410617364555),(1745,576510784243490845),(1746,8486430102296889712670),(1748,14020088509750865256508),(1749,1139513522210095258),(1750,846779546028318867),(1752,8265123242997524987979),(1753,238050374803487),(1756,224308761469021),(1757,1058470171944280203),(1758,15089702393262884872232),(1759,1842038771873669164),(1760,114852675792886373922185308),(1762,1914089222441812010),(1763,1058466873409659027),(1765,1751932692720738310),(1767,1085496716705767594),(1770,1058466322848276639),(1771,1139543211708489904),(1772,1085484072120484009),(1773,1013430876934217881),(1774,1292583674616979482),(1775,921139219441970303187357696050),(1776,136905372541104),(1777,1932092624492609558),(1778,14314948153214964662301),(1779,13872496542763753201720),(1780,132505983983792),(1781,166033436925999),(1782,94909975052706117683920943),(1783,1139544860841803964),(1784,1139544311153205436),(1785,9187514500331408662735),(1786,129206173704365),(1787,111230326070596813047300186),(1788,111829881547431942942285874),(1789,1139543212647915689),(1790,16107577391),(1791,1139547611097522349),(1792,233651523108934),(1793,1085495617529675945),(1794,626470808782878217314353496270),(1796,139103321710749),(1797,76473708765680674817933492),(1798,1135026959375073342),(1800,157240766685239),(1801,132506654736553),(1802,9298001285247925452954),(1803,828746454143238233),(1805,73148092724462484783751307),(1806,76170997447705630625464474),(1807,3247018815224600059926),(1808,932341341542989959),(1809,1135020366264803421),(1810,83569393999959),(1811,2039922),(1812,12618036865013211848726),(1813,1085496717980688557),(1814,9335137985368885264541),(1815,1044953874295808135),(1816,123709756735688),(1819,1139543211641364653),(1820,1062978719373934731),(1821,136345952133207),(1822,1966286),(1823,1837521980254511180),(1824,8043744286519219970071),(1826,103916399558813),(1827,119857237205085),(1829,139104395698349),(1831,1139531116342124698),(1833,1035927981128999055),(1834,233653402034223),(1835,98967926169768),(1836,128105185681579),(1837,108203104088588605979025455),(1840,8080516178031825715357),(1841,1139514621117661341),(1842,8892118868581959327883),(1843,25569525822),(1845,7969822201691778523286),(1846,4722848400468722704410),(1847,71032435610619941236367519),(1848,1657454963121332327),(1849,9150598488137263218840),(1851,76171182140359338062487722),(1852,842273747645841542),(1853,9298212923639857995875),(1854,8707921662516351344815),(1855,11585118260681968443421),(1857,9335110970919221846163),(1858,11142887389284056653871),(1859,842273747041992855),(1866,100613434908761),(1867,120410416210059),(1868,7932924206644854997131),(1869,7637776301465502171283),(1871,824246153520562329)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2551980 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fe2048c4c11c09 0x258c4958609172e 0x18e432f84a10982 0x13dc01387ff005e) (w 0x14040188a1513de 0x27bc009850902e6 0x9c26b8174812f 0xc400989ef0a12)) (q (w 0x4c4f78501012e 0x1f340b987e4812f 0x197c0ab8c69013e 0x2d3442f40cd93de) (w 0x39c5b585390a1a 0xbc2c48091125a 0x3343508a2d09a6 0x216428084c110b6))) (q (q (w 0x28544f78509012e 0x9c3ff80310026 0x130426b885b0ff2 0x1ffc32f85010942) (w 0xc400989ef004e 0x180c0e28b688123 0xbc52a863706d6 0xce42a685b3125a)) (q (w 0x285404884c9098a 0x32d204bc0310026 0xce404b80cd8b2a 0x285404884c9098a) (w 0x6e461140978062 0x3a4717869f045a 0x217c301850f06c6 0x8dc302860104fa)))) (q (q (q (w 0x8bc65a81850ae6 0x21842d980970462 0x2194013802f125a 0x131419c854d0bfe) (w 0x2440098a150992 0x242009c0310982 0x2d2c1da402f8c0a 0x1a8c4c7893f0866)) (q (w 0xc65ba80b10d42 0xcf4018802f1055 0x4c048860110be 0x24444280270ffe) (w 0xf7c19e89908027 0x20ac42c8b750162 0x17fc43286050c06 0x4c42d80270ffe))) (q (q (w 0x4e048860110be 0x24a013c3df1101 0x49c0f140138026 0x212c4cd8828805f) (w 0x2464b580319232 0x211a049c3df090d 0x25cc0ac8851190a 0x2f2c58389a70ffe)) (q (w 0xefc19d8715003a 0x2d3c42c88bb043e 0x291420e81c9030a 0xbfc72583970672) (w 0x2c941d384a109b6 0x29fc328865306da 0x153c313862f0b52 0x25ec30285ff0a9a))))) (q (q (q (q (w 0x287a04bc603065a 0x3a64b980df8026 0x181467982cb0ffe 0x16ac2c981bd163a) (w 0x18dc301832d125a 0xe5a085c5f5012e 0x46e1de8d1d139e 0x42c08d80590465)) (q (w 0x18dc13d82cb0caa 0xcb430281810bea 0x164c2ca892d0c06 0x242085c0970b56) (w 0x243de864b18ca 0x15440b8a550c6e 0x4c4eb8059009e 0x46e1ef84328123))) (q (q (w 0x192c40b84230061 0x25ac0c282570462 0x16542ff86050f7a 0x164c301832d037a) (w 0x47e3028013121e 0x205c4be81b90101 0x312412e82fd13aa 0xe5c001800711ee)) (q (w 0x42c08f8091077a 0x15cc2ca8593037a 0xcb404b892d0b56 0x180c30285ff0026) (w 0x192412b40818c02 0x95a04bc1851366 0x2fdc0c283390be6 0xef41c580970012)))) (q (q (q (w 0x16ca04bc60313e2 0xa7c0c2854f0122 0x1804302809700b2 0x213204bc5890102) (w 0x1b8a085c339133e 0x312440b87c91c4a 0x21640fa84a10122 0xb2c53d865519e6)) (q (w 0x16cc31b82ad04f6 0x24092810b0a9a 0x2e9430285ff0026 0x1804301808113e2) (w 0x24604b85f50b12 0xa0400e89c9083d 0xce44cf8def077e 0x24460e8a3900aa))) (q (q (w 0x180c4f880970bea 0x246300808115de 0x138a04bccb51691 0x1eec4be8a330372) (w 0x6145d083170262 0x195448785890026 0x42e2ca85f304ae 0xa0400483f1083d)) (q (w 0x195412b810b030a 0xce44cf838b0be6 0x165430285ff14fe 0x42e30189f1012e) (w 0x192c08fc2570309 0x28744b641318b2a 0x25cc3e58a330372 0x5dc03887bb12fa)))))) (q (q (q (q (q (w 0xa7c40b808d0846 0x240c282310092 0x23b409886550c56 0x27c45d285ff0026) (w 0x181448785890c06 0x1262d985950ffe 0x16540248649023d 0x18dc16580e88093)) (q (w 0x153410a80490bea 0x243c3ff810b066a 0x27c404b85950122 0x180430286030102) (w 0x1c61178cd28093 0x291457f82050cad 0x28cc3dd40818b2a 0x215a048c5bf011b))) (q (q (w 0x8c43a40978092 0x114c04f842e81d3 0x47e4de88fa8217 0x1902098c9bd0865) (w 0xc4c1ea413b9cce 0x34ec01388928283 0x23ec37389df0d16 0x9e00c801312fa)) (q (w 0x54647d868b02a9 0x2e8a0accc9712f9 0x13a43de417981ea 0x24bc26885068343) (w 0x6f625384fc8363 0x4ea0e1cacb0f79 0x89a09dc5750cce 0x25820e2c2291ca6)))) (q (q (q (w 0x4c4cd41d982e2 0x7de041825c83c7 0x1232102c013119d 0x17d466242158b76) (w 0x6041f642258306 0xc3c4748652846b 0x95e0f48a44846f 0x1b520d8c1730361)) (q (w 0x69c1df4273856e 0xdd40d041a78a6e 0x9ee5058d9a8343 0x20dc1ef83750919) (w 0xca13ec831105a 0x183421c40338666 0x29fc1d38b2684ff 0xa3e07981508517))) (q (q (w 0x29fa148ca8d10bd 0x25ec28a834f0ace 0x2840a8429b8ec2 0x2fec3038ad8853b) (w 0x146429b42c383ce 0x36444d342c78c0e 0x312429a822c8593 0x10446942cb80b2)) (q (w 0x1641df83bd0596 0xb366f188fa8597 0x4c47d42cf867a 0x293216bc9bd05ab) (w 0x4c3dd42df87ee 0xc6e2ec87b885d3 0xbf2192c50f1655 0x345c2fc42a5854a))))) (q (q (q (q (w 0x4c00c896c8653 0x4c00c897c865b 0x70e0e18564869b 0xd4661781ed16f1) (w 0x126a1aac71b100d 0x17242e382f70116 0x193c3b1408b8bfe 0x39543de4357841e)) (q (w 0xd6e12289fe86b3 0x1a921aec66711f5 0x2f7404b435f8db6 0xdae4cd881686c7) (w 0x2082191c58b0645 0x7be52281ef0406 0x15c2101cdb30cc5 0x29321b8c38d03d6))) (q (q (w 0xe1e003812d103e 0xe56050809d0d4d 0x23c21cccdfb1041 0x6ee0f482290376) (w 0xe9e23784750b1d 0x4d21d5c1ed19ad 0x349c11341358162 0x2421d7c24d0e7a)) (q (w 0x37e443540918a1e 0x21b443a887310e2 0xf5650b8898878b 0x263c3718d71085d) (w 0xcf408d43e18f76 0x50626981408237 0x28221f6c0dd10b5 0x6447d43f9809e)))) (q (q (q (w 0x19b43cb44098026 0x210c61b886c881f 0x10660528430882f 0x16449c807902d1) (w 0x107629685b28837 0xe0c1dc852f0535 0x2ac214dc3331736 0x2124531441f97ee)) (q (w 0x11761ef86be8873 0x21644328df910b5 0x219222fc86110be 0x4c430885f0122) (w 0x118e2a78d348123 0x2c12232c2311c25 0x13245c844698306 0x1206075817a88df))) (q (q (w 0x13f2248c4c10401 0x1540b54495889e 0x13166738cae80ab 0x32c0b544c982d6) (w 0x5aa268c12b00a6 0x77c73244d38f4a 0x6f633481bc83bf 0x1b4a03fc66d00fd)) (q (w 0x1c2f144e38cca 0xb7e00382de89d3 0x29fa275c60517d5 0xccc56e44f9964a) (w 0x36009800c89f7 0x9fa031c66500c5 0x11dc1d3427f8c06 0x13fe00189fc874f))))))) (q (q (q (q (q (q (w 0x351a289c0591afd 0x19946c3452d8cce 0xd4600383508a5f 0x33b2048c0190121) (w 0x4c61f45358032 0xa3e050828e8a8f 0x271203fc61500fd 0xc9c36345538cd6)) (q (w 0xc6e332831a864f 0x14d22aac12f1c35 0x642a345358026 0x4760f4811c8a8f) (w 0x17522b2c20f0b35 0x15c656408b8116 0x163e05e89088acf 0x103a2c9c1171491))) (q (q (w 0x4bc3f94597889e 0x16960588e288b43 0x1b8a2ddc3071905 0x2af40c245bd9c46) (w 0x16c472c85aa8b8b 0x2e022e4ccb70b16 0x16545ae45cf862a 0x14003805c8bab)) (q (w 0x17962e480e68bc7 0x4c42d82031081 0x17b600c87ff0bd7 0x2122fbc4a710f1) (w 0x17dc43640bb8176 0x17ee19e842c8bef 0x127a0d2c1a50459 0xd3a2ffc49d1952)))) (q (q (q (w 0xefc1b1860786ce 0xe645d6821f1736 0x291449688210b12 0x1e9c24246098762) (w 0x24a43f2461987be 0x217425084af0a06 0x3c5078b630c3b 0x1f343a4836f0a22)) (q (w 0x1134229875b00ce 0x28b448a84330892 0x56459589bd0f52 0xdd447d88cf0f76) (w 0xf7c2ec8019073a 0x376c3e646278026 0x128442e844908a6 0x2cf2315c4af0fca))) (q (q (w 0x10b43df871f0a22 0x12ac37d87490c56 0x176400c86190742 0x189e313801307be) (w 0x23ec31589bd0859 0x6400986270dea 0x255c242462787be 0x14b4198839d0746)) (q (w 0x47c48a844d0c56 0x4c1ef85d90032 0xac37346338c4e 0x18ac30c839d06fa) (w 0x4c1ef8019089a 0x10b21bec6330c4e 0x641be811f823e 0x47a1bec01307be))))) (q (q (q (q (w 0x64009837d089e 0xe8c2c2411f87be 0x18fc0db81ff04d2 0x1ea430f86231b52) (w 0xdf625385d90f32 0xe7401583b30e15 0x121c53580670022 0x25243db842f090a)) (q (w 0x113c25383df0e3a 0xdf46e0861e8767 0x17641d987990f52 0x25f21d9c44f094e) (w 0x176425383b30ab6 0x14e45f043b387be 0x215c3cd83b90c3e 0x6400986f50ab6))) (q (q (w 0x121e2ac85d90c72 0x1d74467879916ad 0x12ac19886fb067a 0x176443184870742) (w 0x47c1d9833b07be 0x5f2243c0130032 0x1b3c13185410b76 0x1ea437d842f0c3e)) (q (w 0x12ac13489bd0f32 0x233c0ac86d70742 0x121c296813b11f6 0xf7c2ec80190026) (w 0xcc41cd8af484c7 0x18ac37a852d10ae 0x17642ac8263089a 0xecc19d83df08fe)))) (q (q (q (w 0x98e0098019023e 0x9a416d806b0495 0x36fc0ac80230d9e 0x16043ad86fd0c42) (w 0x190c5b1857f0b46 0x233c3cc87a90c7e 0xf7c2ec844d0c56 0x4c00c811f0766)) (q (w 0x168c5b1424b84c6 0x1e643d4861f0c7e 0x16121cdc5d9119e 0x9ac0db85a303fe) (w 0x187c311863f0c86 0x17643cc87a9081a 0xf7c1cd88cf065e 0x2cac28e851084d7))) (q (q (w 0x1d2446787990c3e 0x9ac1d084ab0df6 0xf7c08f82630496 0x47e2ec80190026) (w 0x92e40b81c9064d 0x98e22c82b90575 0x187424489ad0ffd 0x1f341b6817102e6)) (q (w 0x160443082630ad6 0x13dc2b985750afe 0x17644708bbd1a5a 0x1ddc42d851b0a2e) (w 0x25f44ef88cf0f32 0x142400c80130b6a 0x1ffa135c8670a76 0x4c42d81d91b46)))))) (q (q (q (q (q (w 0x57c22342bb8032 0x5e424287ff07ae 0xefc1dc882b06da 0x57e42d83490c22) (w 0x1a0437e83a31a61 0x3e407e80110bb6 0x8c6a68915119a 0x1f340af885908a6)) (q (w 0x258c26b87e50576 0x9ac43485010942 0x1e643bb885b10ce 0x277c3dd898f119e) (w 0x4c47d868b12fa 0xd3a07cc5090032 0x311400440fd9716 0x36444e4415f8b1e))) (q (q (w 0x2a6a0bcc059077a 0xb24095805914d2 0x5ea135c05912e2 0x164269814702be) (w 0x261449c80091592 0x2da4108415f84d6 0x57c26083f31c2a 0x7740a3835718aa)) (q (w 0x2a6c11584d31592 0x22c402c8939045a 0x26144d3800900f6 0x604630421184d6) (w 0x51c2608e1518aa 0x1642698ac902be 0x2403d8e9b1272 0x8441358985134e)))) (q (q (q (w 0x261445882ca82bf 0x26140048e9b02be 0x5e4004415f84d6 0x2bbc0af80591942) (w 0x3124299857082bf 0x2401f803d09ce 0x106c21c8c55003a 0x5e602c816902ce)) (q (w 0x23c4091801f0011 0x20d405888088423 0x61c0c8808684d7 0xb2620a8c128577) (w 0x10b465f8d1304d5 0x9ae2168da5085e 0x10b2165cdb909f9 0xe9425c432f8676))) (q (q (w 0xece6f98e308737 0x216210dc2450435 0x36c219440d8c1a 0x219a20ac3df122a) (w 0x1e64431885f177a 0x1ef2216c013119e 0x1e9c13d44599c02 0x2974460427b8026)) (q (w 0x121e4c6894d15c2 0x1ffa255c23119ed 0x640aa44b982aa 0x157a288c7ff09cf) (w 0x21841ba87bd1596 0x2aea28ec01310b6 0xb1616281830c0a 0x4cc5e08a730a11))))) (q (q (q (q (w 0xbe468e861111ee 0x183c103831318ca 0x14b616284d70982 0x14b4299c60519b5) (w 0x29f2296c3130306 0x14b629685418c0a 0x14ce18981830a65 0x6420b80e910d5)) (q (w 0x224400c802281d3 0x3a41e58883116e 0xb6400981330c22 0x3c463283910942) (w 0x9c6fb40e985f2 0x2b443de88170efa 0x128400986110c0a 0x6417c803701e2))) (q (q (w 0x31941ff80e9005e 0x14cc2b98207099e 0x135c26085410a5a 0x9e0bf8313058a) (w 0x21d4011861110d5 0x3c400c802710da 0x4c299820705f2 0xb1426084a10626)) (q (w 0x382013c60f0a5a 0x182c18980270c0a 0x35d42548d08804f 0x744193402f8dc6) (w 0x3a60558242806f 0x81e2368473149d 0x1c744c58bd7085d 0xe741d1855e8487)))) (q (q (q (w 0x6dc0d98524858b 0x6de19b83228367 0x37c2191cde10671 0x317c42b439189b2) (w 0x2f0c633833887ff 0x11b600c8e0c882f 0x2dea239c8f7132d 0x20ac00989130496)) (q (w 0x21841ba8bb68497 0x205c4d38d2110ae 0x217c00c8013064e 0xf2c12444d988fe) (w 0x28b42af8bd50746 0x143c2ee85d90372 0x2444be87bb06ea 0x269c69083ff10c2))) (q (q (w 0x11fc2da80190026 0x20ac26c81c910be 0x72417e823b06d6 0x217c125800709b2) (w 0x180c306876110ce 0x20ac0b585b50026 0x20841cc82328493 0x4c67284588467)) (q (w 0x78c42f424b8032 0xe8e48d8c2c86d7 0x92a1e5c24b10ad 0x92e42d886106ea) (w 0xffe2c48b5301cd 0xdaa22ccc2b02c9 0x184426cc82b0c1a 0x14ce0f1882a8a5b)))))))) (q (q (q (q (q (q (q (w 0x218223ac4750a05 0xd6442045039bd6 0x21842a0c0190026 0x156c3ef88168ab7) (w 0x32c02a45858012 0x3c408487ff0b47 0x1cc45f7848c8c33 0x186400c801311f6)) (q (w 0x182c43283df1082 0x242c2814310b6 0x85c41d8d308b0b 0x113c1be421790c6) (w 0x6c4119885d10d2 0x1f3410b859f1c56 0x205c2ac80131672 0x362c3bb83df0032))) (q (q (w 0x1a2c4b58c690fca 0x145c46788fb0f7a 0x182c432801310be 0x274c3ff860f0032) (w 0x3e210bc3b10b0a 0x15cc434841f0bfa 0xf4c698811f10ba 0x2164431860510ce)) (q (w 0x233c3bb886510b6 0x182c00c801310be 0x1c04256833081f3 0x18241b68869090a) (w 0x23ec39883df1472 0x167c1d880190026 0x2fdc5cd83390806 0x85c517851701f2)))) (q (q (q (w 0x2164004860b10ca 0x15c68040f990b6 0x47c0a180f8823f 0x3e642c85850012) (w 0x47e078812b0971 0x13f40c585e11255 0x287c215842711ba 0xf8c00988cf0e76)) (q (w 0x11fc00c87ff0942 0x7340ea849b0b46 0x170c0488bb707ae 0x2a1c2ff823b06da) (w 0x2634204868b023e 0x217c287801312fa 0x182c43280090c1e 0x21642c28019102e))) (q (q (w 0x123208fc0f910c2 0x274c2d180f115fa 0x182c432885b07be 0x2a40a941cd8762) (w 0x13bc000806b02a7 0x2cac13381cd0ffe 0x47c22f885b07be 0x2634307885f0a1e)) (q (w 0x10244be868b0e62 0xa1c00c860b10ca 0xb64004800b0026 0x3e443088590b0a) (w 0x128431d846a823f 0x158403585730046 0x1ef41bd8acb0002 0x16dc307885f176e))))) (q (q (q (q (w 0x4c143801910ca 0x218416c800b10b2 0x182c13385d710b6 0x1ae0cf8e210392) (w 0x182c307808d08bd 0x1ae009801900d6 0x2194307832510bd 0x1ac43080130032)) (q (w 0x216c305886507be 0xb04525406b90b2 0x7434882ab0f9a 0x17fc1e080f105e2) (w 0x2edc47d836d0d16 0x1ffc432860f10be 0x724035815f0c16 0x47c02b819f1c42))) (q (q (w 0x242c280f910c2 0x1ae009801910b2 0x1aa046c0050006 0x37e440540f9800a) (w 0x29da08fc809100a 0xb0415541cd802a 0x10ba0eace57162a 0xb040474217937a)) (q (w 0xaac305825e811f 0x99e00187de84bf 0x1e603e80791161 0xc9600180511769) (w 0x67c0ee822f044d 0xdee1eb8a6a8663 0x27a21bece770ad9 0x1f5c44c442780b2)))) (q (q (q (w 0x10be0b78d788857 0x33aa235c17114d9 0x12b60f4837d1b3e 0x123225cc92f16b5) (w 0x1cc4081896d00d2 0x392c070448d91f6 0xdb447942338466 0x161602b8a2e89df)) (q (w 0x23c22dbc1131369 0x34aa00dc01b002a 0x10741df46098a62 0x114c20c441d8456) (w 0x182e6ee81548833 0xd841de80411ac1 0x97c55e82aa8c33 0x30e00280c3033e))) (q (q (w 0x318a30ec5a90a6d 0xccc57845a98b52 0x18ae07f87e48c4f 0x1eaa319c36d0f01) (w 0x176409d46358612 0x190e00986f48277 0x1ff2323c01312f9 0x11f2325c6670612)) (q (w 0x11f62c48b7d0bfa 0x129625184a5135d 0x17f608a831518f1 0x19360958ce90bfd) (w 0xf7c3e984531129 0x20e232ac4310866 0x2dd442c43d387a6 0x197e04e87cc8cb7)))))) (q (q (q (q (q (w 0x16aa330c4c10935 0xd9c6ad436986d2 0x16d430945578aae 0x69e0d385b28c27) (w 0xc2a332c2131305 0x121a185c6ab0dda 0x87c4b844878942 0x9fc54446679922)) (q (w 0x19a609489b484ff 0x157c37a863b1655 0xdd400c87bd1596 0x4c0a8463b8026) (w 0x15562aa8b1282a3 0x37a335cbe310c9 0x4ec431466d8162 0x368a09dc86910c2))) (q (q (w 0x40c0a9466f8026 0xa46148886282a7 0x103a0f0c22f03c1 0x1b8a207c8270bee) (w 0x4c22d8273158e 0x94e12988648bef 0x21922f8c5f110c9 0x246c43245ef8bde)) (q (w 0x14662da85188ce3 0x21922e5c5cb10c9 0x173443245d38ba6 0x9762da825c8b9b) (w 0x188a27ec01309f9 0x4c31246238026 0x187e009861e8c4b 0x2192310c0130c41)))) (q (q (q (w 0x16d41fe43ef87de 0x10062da840087fb 0x21921fbc3f710c9 0x4c31f45d18ba2) (w 0x191600986448c7f 0x19022d3c0130b4d 0x171c43246418026 0x96e2da825a8b8f)) (q (w 0x219212cc25910c9 0x16d428b46739432 0x58600981608a2f 0x1dfa33bc0130dc5) (w 0x4c47e46898026 0x1a562da8ade8d1f 0x198a351c01316ad 0x4c3de46638026))) (q (q (w 0x1aae009891e8d4f 0x284235dc01313fd 0x4c13746bf8026 0x1b0e2da8b9484df) (w 0x2192362c5b51709 0x16d455146c79532 0x1b3600987be8d93 0x307a367c5b516bd)) (q (w 0x16d45fd46d38026 0x1b6600988dc8dab 0x2caa36dc5b51a09 0x16d407046e38026) (w 0x1b96688886481c3 0xa0a374c5b519b5 0x16d42fc42838b6a 0x1bb62da8d848bf3))))) (q (q (q (q (w 0x1c42360c0130d81 0x4c2ae46ef8026 0x1bc60098bb68abb 0xcaa379c01316c5) (w 0x4c608432b8026 0x1be600987208deb 0x1f3a272c01309c9 0x16d421147058026)) (q (w 0x1c1e0098cf48847 0x3362385c5b51c15 0x4c46f470d8026 0x1c462da8c168e1f) (w 0x2a9a38ec5b5140d 0x16d4237471f8026 0x1c86009891088df 0x2192193c013064d))) (q (q (w 0x4c3734723991a 0x6a62da81a88dcf 0x2192011c0130045 0x16d4589443d887a) (w 0xa9e2da82a68e4b 0x2192018c0130061 0x16d463b4045808a 0xd6e009835a8e57)) (q (w 0xe5214ec0130539 0xb7c43243958026 0xb3e00982ce85bf 0x6820e1c0130385) (w 0x4c14741a18026 0xd462da8350851f 0x1252396c5b5178d 0x4c1f044958026)))) (q (q (q (w 0xb3600982cc87c3 0xf1222fc5b508bd 0x16d404843c58b6a 0x1cbe2da8b7a8123) (w 0x16f21d3c5b5074d 0x4c0ac45bd8026 0x22e045886482b3 0x11a22ddc0130b75)) (q (w 0x16d42ff44698b6a 0xbe009802e8bff 0x219213dc5b504f5 0x4c73645cf8b9e) (w 0x1d1e0098b608e67 0x80a139c01304e5 0x4c16542038026 0xde00980368597))) (q (q (w 0x8ca1c8c39110c9 0xe8c43242338b6a 0x7de2da81f68747 0xd62246c0130919) (w 0x16d419440138026 0xd662da864c8653 0x103a2aac5b50aa9 0x52442d440f8b6a)) (q (w 0x16d6430814990be 0x321c353864d9596 0x14c11688f10392 0x4ac47380190c1a) (w 0x7f43e0474999fa 0xf7469d839f0a3a 0x215c2878d730292 0x216c43088671b36))))))) (q (q (q (q (q (q (w 0x3b4149823f10be 0x180c02980f1126e 0x1cc43a481870c1a 0x1a9c56588db05aa) (w 0x20ac00c82e91286 0x4ac64388e70c22 0x391c69d474b99fa 0x216c42e88570e9b)) (q (w 0x1d2c16a873101e2 0x33f40958bfd190e 0x12a4276474f8032 0x226c44787f110e6) (w 0x2c643874b0e9e 0xb5439880f117fa 0x33f409588e70032 0x13b462a8d2089db))) (q (q (w 0xc3b08749003e 0xb52276ccfd0256 0x12e00c84af0096 0x223a4c4ed1395) (w 0x15cc32244ed89da 0x145c1e48ae31256 0x216c471860d0942 0x6410287a90492)) (q (w 0x13b463282ff0192 0x269c42b8749050e 0x218427680c90e92 0x1d2c0f488608e97) (w 0x92442d474b91ce 0x239c1438a4d0493 0x1d2427680c9134e 0x9223a5c74b0ab2)))) (q (q (q (w 0xa1c473874b07ea 0x1f1c3a484ed0192 0x274402682c28493 0x9263a482491d32) (w 0x12bc184855d05c9 0x7ac62442c381fe 0x1f92172c003009a 0x143c6e244ed8d7e)) (q (w 0x113c44a455d8d4e 0x28400947499116 0x20ac12280908027 0x218472d882a8143) (w 0x914399474b90be 0x1d3e07f80228e67 0x1b123a9c4b50c69 0x5c4076465d8cba))) (q (q (w 0x240c1cd86408eab 0x5bc6b6439b8bb2 0x1d7616b8bf88eb7 0x28dc0aac10702a9) (w 0x2a40578677094a 0x1d8616a868b0eba 0x150a3b2ce3b0ced 0x1aa430f8759120e)) (q (w 0xad415886cb118e 0x12542cb87450e7e 0x640fc885d089e 0x194c2eb8867102e) (w 0x16542cf822f0412 0x21642d884c10942 0xd3a2a1c8e70b2a 0x150c5ae47678356))))) (q (q (q (q (w 0x267a2a1ce270b2a 0x3822eac5d5019a 0x150c2ea87699c96 0x60c18986e88a87) (w 0x243406684da8bab 0x33418c80e0819b 0x217424a8a3481c3 0x128426b82050e76)) (q (w 0xc642ca80e10cae 0x33606688670032 0x3860bf81dd0389 0x20407383b106c5) (w 0x205c562874a8103 0x204420831300e2 0x28b428b8595050e 0x1c62a1801905d2))) (q (q (w 0x1c42ca85d51081 0x194c2eb80a080e3 0x1c1c0e482ff148a 0xa1c42d80ff06b6) (w 0x1c428b85430b2a 0x216a038c0cd0fca 0x37fc3b440818c56 0x1b943b3407180e2)) (q (w 0x195c2a1807109ba 0x3342ca824f0412 0x239c3b2885881cf 0x1f94040813c81ff) (w 0x3342a186630d36 0x16545ae84a10032 0x71671b8840827b 0x231c127cac50c41)))) (q (q (q (w 0xc4c32985d705d2 0x165400c813d1082 0x1ffc07a860a8633 0x1f9418c89791932) (w 0x1284066854310b6 0x389c09e81c512c6 0x219c00c80e700e2 0x215a066c0711c4e)) (q (w 0x93c43340e78496 0x175c00c82e9118e 0x33417f86e50ca6 0xc2a09ec0710b2a) (w 0x216c4338203056a 0x9a44bc8c990ffe 0x7e431c8963027a 0x1c437280190a86))) (q (q (w 0x165406682ff0cae 0x6407f885c827b 0x1b9432b813d0942 0x1c42ca80cd05fe) (w 0xa540cb829280e3 0x3fe2c28008819b 0x1b8a09ec64f1591 0xd1a0cbc3db0816)) (q (w 0x6fc0c241c587be 0x7e613a825a837f 0x1b52125c5d90d55 0x68c116424f824e) (w 0x355c437425b80a6 0xf7c59a885c8617 0x88c269431990b6 0x2f34111c12318ca)))))) (q (q (q (q (q (w 0x6121a3c24f0012 0x68c1a344db9872 0x38f20cec60f033a 0x7a46328ac10462) (w 0x23c412d800900b2 0x183c12789cd03d2 0x34a471e4347833a 0x87c53a81231872)) (q (w 0x355226ec059049e 0x215c43081a10ae6 0x94400441a190b6 0x6822a1c30f05ee) (w 0x16426e82270392 0x215a0d0c60f0032 0x11940c244dd80b2 0x20c6d584dd142a))) (q (q (w 0x272c0d08a4d0aaa 0x183c127805300b2 0x1b042dc832e8343 0x1f342a382c708a6) (w 0x263c26481bf01da 0x5ac1748099118e 0x1804127830f05de 0x8b41a3860f0032)) (q (w 0x8c40c241bf833a 0x1872197c6ed058f 0x9e42a18653003a 0x132628c816b05ee) (w 0x1376078812b04f5 0x9ea264c0190992 0x9e417b877901e2 0x6fc19784c9198a)))) (q (q (q (w 0x6841158019049e 0x21640ce8601068e 0x6fe30088670c1e 0x339c03e866102f5) (w 0x134c18a816702d6 0xb5c32a42798246 0x26413c8c550676 0x271c673812302d6)) (q (w 0x68411681bf1962 0x180400c819d068e 0x92a0cec81710b2 0x216c3e6886907be) (w 0x20ac02c8ce702be 0x160c307824f01fe 0x19f465d40ff90b2 0x119412e868f0f9a))) (q (q (w 0x216400c88670302 0x5620d0c23b0c1e 0x6840c241bf87be 0x272c17b800904a2) (w 0x3fc30786011056 0x6860268053033a 0x126c42e83c9081d 0x5b40a387db01da)) (q (w 0x7dc03d816502de 0x30e417e872f063e 0x183c30088671396 0x684029819d01fe) (w 0x3b433e885c8497 0x14e472286210da2 0x17642d98e13118e 0x21a409d82e90f56))))) (q (q (q (q (w 0x219c00c891305fe 0x7a410f860f0c02 0x6860ce81a10496 0x216c3f284af0f55) (w 0x3284392424b90d2 0x4ac2d08aa5185a 0x1eac25084af10b6 0x9e643488670fca)) (q (w 0x9e216bc25b0011 0x6417f830d04ea 0x1194663427581fe 0x9d418f8c51030a) (w 0x4ee09d886684eb 0x23c41d5822305ad 0x88c004427983d2 0x139441941a38346))) (q (q (w 0x8144a1873b0532 0x5b40b8823b05d2 0x26d465382f30132 0x68c0f389d1024e) (w 0x68e00c8859030e 0x1a2444a823b0ef1 0x14dc29c882b0e1e 0x88e3ae82cd0676)) (q (w 0x216426280ed0fb6 0x79c13c85190032 0x56c28442d7845a 0x20f4344823b05ee) (w 0x216407682230892 0x2f40b88d1a82b7 0x146400c82d702b6 0x13740b5415b84f2)))) (q (q (q (w 0x88c04c815a8447 0x68c13c801910b2 0x6740d080ff04ea 0x205c307860101ff) (w 0x676545886882b7 0x562049c4af0125 0xf7c38380230c7a 0x268c32341a1848a)) (q (w 0x15d42ae41a38e06 0x9d62618d3c8447 0x37a13cc26700fd 0x1ffc04c80df8032) (w 0xbce006885c85af 0x22f2098c13105a9 0x67442042d59146 0x1440f18816833b))) (q (q (w 0x2bbc2008d8280a3 0xcd40d584f8865f 0xb5a1a3c40107f6 0xb5c067832f14c6) (w 0x6409840cf80fa 0xcbe1eb80990263 0x33c03e81cd01a5 0xcdc1c083fa819f)) (q (w 0x33e22180ce87f7 0xb5c067838d0ea1 0xfec1a38396871b 0x33c1c6807d0182) (w 0x1f405e89db05ae 0x16da060c2d7019e 0xcec19740cf82da 0xc9a197c44110b2))))))))) (q (q (q (q (q (q (q (q (w 0xcbc1dc434783a6 0x1b2c01840c18182 0x28dc1808de48063 0x91407d80f7152e) (w 0x3de0c4818f0e66 0x196a0c4c1c90de9 0x174424d418f8c1a 0x2df428043018982)) (q (w 0x251c1fe432f8982 0x640d781c2871b 0xc9c41543fb8ab2 0x9ee13d885887fb) (w 0x2b3a207c72905e9 0x2af412e44418926 0x6ec4dc84da88cb 0x116c33b44c583d2))) (q (q (w 0x6f4499863e8993 0x1468344d3894e 0x136e0638111000e 0x1a521ffc3ff0511) (w 0xdbc1da44dd96da 0x11341b786ee89f3 0x390406f436f8032 0x14de00c866c889b)) (q (w 0x14ba215c42b10fd 0x1792184c4b50612 0x6440e44b587fe 0x81600c82048a5f) (w 0x64353896b0a5d 0x14be109852e8a73 0xbca011c0190045 0x266428345438c0a)))) (q (q (q (w 0x2d546ce45558a12 0x6410c458386ea 0x55e00c81568433 0xa5a14ac0190529) (w 0x6414942978032 0xa6600c82988527 0x19da2c2c0190d21 0x6438045958032)) (q (w 0x175600c86d68b43 0x1a222f2c0190e6d 0x64347460b8032 0x18ae00c86628c3b) (w 0x1a9a174c01905d1 0x6432146478032 0x13ce00c84f28c87 0x1b32329c0191add))) (q (q (w 0x6436c46638032 0x19de00c86e28cdb 0x1eaa344c01911c1 0x64377468f8032) (w 0x1a6e00c86f08d23 0x154a353c0191861 0x6438745538032 0x1b0600c86e68d57)) (q (w 0xb3a18dc0190635 0x6433742cf8032 0x70e00c81c28cdf 0xf821aec01906b9) (w 0x6416643e18032 0x16f600c85bc859b 0xba0acc01902b1 0x642f5402f8032))))) (q (q (q (q (w 0x10b600c842c8bd7 0x1472121c0190485 0x64139451d8032 0x3a600c80e884e7) (w 0x1232101c0190405 0x640a8448d8032 0x54e00c815282a3 0x92a2fbc0190bed)) (q (w 0x643a9424b8032 0x88e00c82228d9b 0x1d7231ac0190c69 0x643a746d78032) (w 0x68e00c81a28db3 0x4ea2aec0190ab9 0x64066413b8032 0x1b8e00c8760819b))) (q (q (w 0x387a0d0c0190341 0x640cb46e58032 0x55600c8154832f 0x132213dc01904f5) (w 0x640df44c98032 0x6fe4ef834c8033 0x81a373c0f10659 0x240408e42078c06)) (q (w 0x84610884c4823b 0x3fa0f0c60903c1 0xa3c3f240ff8492 0xd2c27f428f9082) (w 0x108447b85fe89ff 0x352c6c1838b000e 0x5fe0bf81ac8843 0x6b642087071055)))) (q (q (q (w 0x13fe74b84ff07e5 0x20aa304c38b0939 0x2164374c0df0162 0x1fec02888088ddb) (w 0x182427f84210dda 0x18aa028ca51009e 0x2adc02840318062 0x1461c5860907e6)) (q (w 0x145c5e8872f0061 0x205c210800711ca 0x19cc52880391d2e 0x1b9440340318716) (w 0x2544b987d50e3e 0x1446358cb31c4e 0x108400180d510b2 0x1c2ff8a51009e))) (q (q (w 0x127c20883d70062 0x2561c5849d099a 0x309c05883d31195 0x5dc04a83b881ab) (w 0x144528804f099a 0x165204ac38b093a 0xcec5ed81351342 0x14406a83b913e2)) (q (w 0x12841eb803110b2 0x127c04a849d0822 0x3a5c40b84210716 0x35429b883281ab) (w 0x1084018885900a2 0x26845758c2481ab 0x20fc1d688330d4e 0xcec1a581350672)))))) (q (q (q (q (q (w 0x216402880d50772 0x12841eb80310842 0xe2c24f849d0822 0x2da41b040d5812a) (w 0x20441dc85731612 0x113c46c83cf04de 0x204c10286a70f52 0xc04a80d5100e)) (q (w 0x21640288a51009e 0x128401880070bfe 0x2f42028c38b093a 0x17fc24f80510b9a) (w 0x23ac1c58031000e 0x371c00440318716 0x37c40940518062 0x157c0fe86bc812b))) (q (q (w 0x85a06ac3751b3a 0x9cc30584090b72 0x12e209ac2b7014a 0x25ac10c417782e2) (w 0x270469042178c8e 0x17b2139c0570006 0x89a139c27300a6 0x6c43e642b79b3e)) (q (w 0x1ffc06f828f013e 0xa3e029861110b2 0x1cf41d7840f0309 0xc721a5c19f0662) (w 0x541a582351642 0x67c14781e9044e 0x1c2c176849a863b 0x1844256838d0982)))) (q (q (q (w 0x183c15586050a2e 0x89c1a58235063a 0x9cc14781e91b06 0x560cf8005002a) (w 0x8ac12f81c10309 0x70411a822a8383 0x5447880030d0e 0x8211ac005033e)) (q (w 0x1424739825f86ca 0x33240b585ec84e7 0x23c4199833504be 0x183c65e819f002a) (w 0x97e0cf80150c22 0xef45fb8569069d 0x183c302825f051f 0x540cf822d046a))) (q (q (w 0x704116828f07fe 0x183c28b80030d0e 0x1411a8d830c0a 0x97e0cf801511e2) (w 0xd3a147c4c10511 0x140432e856906d2 0x1844302860f045a 0x360c0cf801504be)) (q (w 0x39ac15542ed846a 0xb060cf82c10f6a 0x5ac07886f51081 0x674160827302ea) (w 0x1b2414782ed0986 0x360c302861104be 0x1a1c00281c1046a 0x8b40e4800311e2))))) (q (q (q (q (w 0xb5a00ac19f002a 0x2fb200ac0150196 0xa417141c186f2 0x9c4430422d85c2) (w 0x97e67f8008846b 0x26a448b841b0011 0x9ce666845884e3 0x2f92160c1c90a71)) (q (w 0x5fc54d42d78906 0x3c4273417f83ea 0xcf40a5840885db 0xc760f58e388297) (w 0x139a1a5c51f0b7d 0x1a021a7c74511de 0xd041da43658206 0x216c084884086d3))) (q (q (w 0xe2e253831a86f3 0x16fa1c6c21b0fc9 0xdfa1d6cd630d5e 0x165a1bfc6790e12) (w 0x3c41f043af8bb2 0xf3e07285a08773 0xa6014802b0385 0x205a1e9c2450531)) (q (w 0x77440b43ff845e 0xcc6198881683bb 0x10aa207c3750295 0x26e440b4411867a) (w 0x2d628680b48843 0x2fe20ddc1bb102d 0x12a42ca435f86be 0x12e6262881688b3)))) (q (q (q (w 0x1292262c02909cd 0x16544de81c50d62 0x198c40241c58812 0x13fe40188091002) (w 0xe84258871707d1 0xfa61748595131e 0xb3228fc98f05d1 0x205a166c0df1b4a)) (q (w 0xac0a5446388c6 0xe842fd84f509ce 0x165405788ef131e 0x52e167862b05d2) (w 0x1ad21d0cd0d102d 0x2c41e945398cfe 0x1a2c5ba883487a7 0x3822b4c8090812))) (q (q (w 0x1c6c13e40e1845e 0x9f629b8858845f 0x205a2dcc5370ffd 0x123451b42298452) (w 0x55441b89af06ea 0x1a3a2f6c4090d16 0x253c33d46098942 0x1976227840c8c17)) (q (w 0x1f32101c20310b5 0x267c5a146738832 0x19ee306827c8cf3 0xfca343c60f1056) (w 0x67448146a797a6 0x128426184c11256 0x1032357c4f708fe 0x115416546b1892a))))))) (q (q (q (q (q (q (w 0x55a165c3c30dfa 0xee419646b5815a 0x2b405386808773 0xf5c31946e581be) (w 0x52e0a588588c67 0x129c2f284550de5 0x1582377c2050f52 0x205a2b0c1cf0afa)) (q (w 0xefc0f246f184f2 0x195c10f832f16d2 0x7ac2c4882118b2 0xcbe1978c5883d7) (w 0x216a379c4c300a1 0x128455c8a590cce 0xdb42c488210cae 0x8c473146578e6a))) (q (q (w 0x1bd407988210fca 0x21140e4865705fe 0x210428b871d148a 0x8c634384090e62) (w 0xb74308858510b1 0x7fc3b945858aba 0x3b4264839f0b0a 0x1a2c43388410f9a)) (q (w 0x6cc1a681b90812 0x1a1c42f82e9145a 0x182c15e458584d2 0xb416e81fb065a) (w 0x28b40d9855f0aba 0x1dca0fdc26905d2 0x35c0fd81ff058a 0x6e442082690b0a)))) (q (q (q (w 0xba451681b3069a 0x215a06bc68710be 0x217c13c86110296 0x3c45c783788297) (w 0x74c24581fb87f6 0x1324250814b102e 0x1a1c3e680ed08b6 0x9a643088671082)) (q (w 0x186c42c86110141 0x1cec4208595092a 0x12741bc4279840a 0x30c03f42bd81e2) (w 0x9e425082bd035a 0x34fc2af881706da 0xab41a681b91082 0x4fa061c861035e))) (q (q (w 0x7ee42081fd03f6 0x1dcc2ee82410121 0x9e4250839f03f6 0x6cc06b82690186) (w 0x210411881af10c2 0x167c434885f10ce 0x18ac34682e9145a 0x30e343834d0372)) (q (w 0xde414782c71041 0x7240f582ff0dea 0x1c7452288450e6a 0x35e42086870a2e) (w 0x7ae1bc84c10579 0xde40f586330cc1 0x218414e81eb81e2 0x30c42e80d7035e))))) (q (q (q (q (w 0xba451988691082 0x30e343834d0372 0x35e11880d710b9 0x21042ae82dd09cd) (w 0x2184204868b10be 0x115437d87708463 0x9a62ca82c5186a 0x8c42b981ff1a86)) (q (w 0x6e4434859f05fe 0x7fe43081af069a 0x1844415894f0d49 0xb1422a8859135e) (w 0x81439d8595092a 0xb442082e91286 0x15741a681b90abe 0x35740a5402d90be))) (q (q (w 0xb425082bd035a 0x34fc2af881706da 0x6bc1a681b91082 0x13343f2402d90c2) (w 0x4fc0fd837901e6 0x100c34a414b9082 0x210408480f30976 0x1c6427384a110d2)) (q (w 0x9a41cf85870ee2 0x7fc01685730296 0x1024345859f10ce 0xd340dc862b0d1a) (w 0x218434381af0186 0x2102016c86901ae 0x6e41748a3303d6 0xb442e84e7069a)))) (q (q (q (w 0x1a2c06b81af10c2 0xb643486870812 0xa4419d86850405 0x215c1748a2d10ce) (w 0x35e25186f68187 0x216c1bc82150d75 0x15b41b683890392 0x102439888410ad6)) (q (w 0x215c0618e710297 0x210428b885d078e 0x1ddc42f886710c6 0x30e343802d040a) (w 0x217c4338d3110c5 0x1a1c01682050eee 0x19442098694805b 0x3c41bc86610982))) (q (q (w 0x30c016857309ce 0xb6204868b10d2 0x133472786330579 0x3c41bc80f30fca) (w 0x6e41748a331082 0x218427380c3869a 0x1024345802d035e 0x126a016c68710d2)) (q (w 0x16fc1eb82db0c12 0xba451985d90cee 0xdec24d41eb81e2 0xc6c32084a105b6) (w 0x20aa0fdc0f10bb2 0x1a04372800b001a 0x15cc0a588570596 0x41408081eb03f6)))))) (q (q (q (q (q (w 0xb443388410a2e 0x28cc10287a90e76 0x1f1a082c68705d2 0x113c42c8db91b7e) (w 0xc1c3e086210c3e 0x190449084b30962 0x1e642ec88410636 0x139a0a5c2050f52)) (q (w 0x1764377885b020a 0x10243458867005a 0x2162082c59f0ab2 0xf5c3e6810b01fa) (w 0x7ec24d81730ae6 0x3cc35785070fca 0x219c42080f106f2 0x10244de82050f52))) (q (q (w 0x139c34382e91466 0x1a2c016810510ba 0x372c0a840fd8812 0x36fc415807f0016) (w 0x11542c089af0dfa 0x379c420814b079a 0x218c34482050f32 0xb42ec868710be)) (q (w 0x24a4285410590ce 0x15fc2c082630f9a 0x3cc35787e503f6 0x8143d4884106f2) (w 0x217422482e91466 0x1a246f3810509ce 0x176442f80fd10c6 0x8143cc8867005a)))) (q (q (q (w 0x3f634384090d16 0x13f430f84b10f81 0x217c0a5857b1d2a 0x17642dd87990e76) (w 0x210412082050f52 0x1a3c202839a820b 0x139c08480f305b6 0x19dc43080a1020a)) (q (w 0x176407e8091035e 0x219c01682050f52 0x1a1c204868b1082 0x3f623a8338805b) (w 0x4162c486071259 0x24b2084ca47102d 0x205a05ac4b5016a 0x2fa424a414b84ce))) (q (q (w 0x32ac3c783bc82e7 0xe74015837e83d7 0x19e2015c0af076a 0xe640c241fb88c2) (w 0xe242c481fa83ff 0xf5c2eb804483f7 0xa1404f8130808b 0x239c3e683d710b2)) (q (w 0x1f9426181b10936 0x194c42080f101e6 0x27e204868b10ae 0x2c4101cd831055) (w 0x239c42c844f0772 0x85601685eb10ce 0x3cc24d84c30fc9 0x24a407e423181e2))))) (q (q (q (q (w 0x42c24e87cd0702 0x1f941eb83ef0986 0x217407880f30462 0x3cc38d820281e7) (w 0x217404f88e710b2 0x102434589bd042a 0xb442088670bd6 0x2bc1b7402d8d0e)) (q (w 0x198c19e81530236 0x27e20489bd0d16 0x2be2448c950c89 0xb2079c1af0521) (w 0x180c22640fd9c4e 0x2be45dc865082a7 0x16fc2e185d707ae 0x98e0c883d2842b))) (q (q (w 0x99e1e08c4b1891 0xd12147c36d0d35 0x29e05880ad014e 0x2b6123823f1521) (w 0x91e20487410d61 0x16420d825f15b5 0x176437740599272 0x317c01e805884bf)) (q (w 0xb94004403d9272 0xe3c2ff42918836 0xc22094c0070252 0x64206429d889e) (w 0xfa200cc2450bb2 0x29045e742bd8bca 0x1f6c2ea42c78712 0xb76520881685b7)))) (q (q (q (w 0xc262de87c30e09 0xc2e2de83c90615 0x170c1eb8da10385 0x69a18dc2e91466) (w 0x148435541a78a92 0x1f441a58620868b 0x4d21a5c2450bb2 0x644742413588a6)) (q (w 0x121c0114217842e 0x26ec666800886df 0x153440a437b8cd2 0xdfe6f983b30a02) (w 0x5a21c0c1b10fc9 0x66440b438f803a 0x7a60f488168333 0x205a0cfc19f102d))) (q (q (w 0x66c40b405780ae 0x14e02988168337 0x16a02fc21300bd 0x89c40b405b8426) (w 0x8ae1158816844f 0x205a0f9c21303e5 0x13440b41e783ce 0x8861108816809b)) (q (w 0x205a10fc21f102d 0x2b6c40b421d843a 0xe7e56988168737 0x207a1dac8f5102d) (w 0x312440b43b98426 0xd4e1a988168783 0x205a1e6cc55102d 0x84c5b943d38daa)))))))) (q (q (q (q (q (q (q (w 0x100e666881687d3 0x205a202c84f102d 0x34a440b440d99a2 0x106e59b88168827) (w 0x205a230cb21102d 0x23c440b44759a42 0x122e6b38816890f 0x205a251c9a7102d)) (q (w 0x144c40b44b19b22 0x12ee6d688168967 0x1c72264ce7d102d 0x84c5e744cd8426) (w 0x144e39e88168a17 0x7ba2a4cc0f102d 0x2ea440b41ef8426 0x15ae6dd88168a9b))) (q (q (w 0x205a2bfcc3b102d 0x2e6440b458193a2 0x161e39188168b0b 0x205a2f5c213150d) (w 0x39bc40b460798c6 0xa7e109829e8c13 0x205a305cc41102d 0x47440b461b985a)) (q (w 0x77e0ef8816823b 0x205a310c939102d 0x95c40b463395c6 0xdc61b8881684af) (w 0x205a1c3c213070d 0xfe440b44d189a2 0x163e2c7881687f3 0x205a21cc439102d)))) (q (q (q (w 0x57c40b45678ace 0x6960d2881682bf 0x205a0bcc179102d 0x35ac40b42118422) (w 0x7860f088168c8b 0x205a119c2130465 0xe8c40b465398be 0xc9619288168747)) (q (w 0x205a2dbc5b7102d 0x387440b44ad895a 0x6e00d88168caf 0x205a2d4c5a9102d) (w 0x173c40b441d883a 0x199e4e388168b9f 0x205a067c0cf102d 0x38440b4427884e))) (q (q (w 0xb96172881681c3 0x205a12dc25b102d 0x3fc40b42498492 0x93e127881681ff) (w 0x136a33ccc4f102d 0x34d440b44db8426 0x9ce13988168d13 0xb0218ec31d102d)) (q (w 0x5fc40b42138426 0xb06665881682ff 0x205a00ac015102d 0xadc40b427184e2) (w 0x1a6e6ea8816856f 0x205a255c4ab102d 0xa4440b405980b2 0x99e13388168523))))) (q (q (q (q (w 0x205a01ec03d102d 0xdec40b46698cd2 0x72c18382e086f7 0x1a3451982b1075a) (w 0x18ac17485d50dba 0xb43ff4307848a 0x9c60b68270875b 0x3c4410821f02d5)) (q (w 0xb944208a6f06b6 0x13343098a450392 0xf32266c517050e 0xeb46638105820a) (w 0x2eac29246b194b6 0x14341748a2d0a4b 0x1ac442f819103de 0x113c51a46b1998e))) (q (q (w 0x216c236825f0d77 0x1b56434855902be 0x2164227817308d9 0x81439d86d50a5a) (w 0x2174663859f075a 0x1d442c941738d62 0xd2c3f2885b01da 0x167c2ac86cd04be)) (q (w 0x1e6442e885f198e 0x28cc31586dd040a 0x2104358886905d2 0x1b361d6828705ca) (w 0x2164142844f0579 0x217436682bd91ce 0x1b360b986b110d2 0x149c193853f1b79)))) (q (q (q (w 0x19c11e86810682 0x18ac36e8293052e 0xdc0c882e9145a 0x36fc0e58326806f) (w 0x1cec16586cd006e 0x21a40b98857040a 0x1ac4420885f10ba 0x72415d403790ce)) (q (w 0x216447387d106b6 0x1b843e6808108a6 0x112404481d902be 0x18ac36e855319be) (w 0x5ce0ec80ec80cf 0xa1c42f886300ce 0x19e42083ad006e 0x5bc2aa81b108f9))) (q (q (w 0x349405a423d8112 0xcbc0828857099a 0xba4516806710be 0x2162033c3ad006e) (w 0xa5c21480b58a5a 0x283c31586dd0d56 0xba4516853b0322 0xa1c42f886302e6)) (q (w 0x217c0c8852482e7 0x28b40b981ef0a1a 0x19c1d6803705d2 0x100c349827280cf) (w 0x9ce2298a3482e7 0xaee0b781730f9a 0x216c04080d10d31 0x10a63f2817902be)))))) (q (q (q (q (q (w 0x2042578189015d 0x1cc410287a910b6 0xdea057c7e50812 0x674057418982e2) (w 0x2164142867286f7 0x5bc2aa81b102f2 0x10640bb87cc88fb 0x2bc4738d2510b2)) (q (w 0x76a257c409137a 0x190415a82b103fa 0x17641a5822d05c2 0x10a442b84af048a) (w 0x217c434847d033a 0x1e641a685591082 0x1a3436e82050f52 0x28cc20489bd0c56))) (q (q (w 0x19c1d6803705d2 0x6c405c88588563 0x28d215ac16f0aaa 0x67405781770172) (w 0xa1c1a58297056a 0x18ac36e82050f32 0x217c42082e91466 0x5dc1bd40af90d2)) (q (w 0x64405780ed0362 0xa1c420885f10d2 0x19c15883ad006e 0x13ec20b84de806f) (w 0x19e284850715ce 0x219a057c5210831 0x196c6374037806e 0xdc31588ef0c06)))) (q (q (q (w 0x2cd413887cc8563 0x216c1b783df0102 0x21744318cb902be 0x10244de834d1082) (w 0xac4713860310b2 0x5b40b94271806e 0x21640f185688563 0xdc13882870c06)) (q (w 0x28dc3c585e88697 0x1214205826d0166 0xa4c14c80e9021a 0x6441b783df1182) (w 0x210442f885b048a 0x18ac36e834d0c72 0xba451984090e62 0x21642f3866506da))) (q (q (w 0x185428b850b0c06 0x9c41a58e27006e 0x216a074ccbb006e 0x38240af808106de) (w 0x23bc1a688411c22 0xdc30188590c56 0x1b643f2410d81d2 0x224138c4a11256)) (q (w 0x2e43ff847716e2 0x18e414386a50e86 0x8c2149c24509ee 0x1c6c098837907ae) (w 0x210431588ef0162 0x2dc415882708463 0x29e2138c4f708ee 0x2e420a82cf1256))))) (q (q (q (q (w 0x1ffc17282710f9a 0x216414282930462 0x210442f88570c06 0x3a427b8639050e) (w 0x10244de862b0dba 0xda074c10d006e 0x3a4713410d8c06 0x2212074c36b006e)) (q (w 0x384444242718e86 0xa4e01b862b11de 0x1421a5c6030cb5 0x50e1c481430996) (w 0x142c42d8bb30341 0x64414c80990a2e 0x1b74420824510be 0x5bc276436f8c56))) (q (q (w 0x2104163817910b6 0x1d6c0ce42c790d2 0x61c15b81c905c2 0x9140c480b90532) (w 0x180c42c86dd1082 0x331c28b862b0d1a 0x626143803701d2 0x1f9405c816f02e5)) (q (w 0x62442d86bf0236 0xb1c42b860310b2 0x331c28b828705ca 0xd7439889bd1082) (w 0x3a4434885f10c6 0x18ac34682050f52 0x3a61b58293006e 0x1ffa0b9c16f09a9)))) (q (q (q (w 0xda0c4c85f04c6 0x3a607482639c4e 0x16842ef80e50341 0xd8c1ef88c110d2) (w 0x1564301829b10b2 0x3960af885b0762 0x1f3442c816d06dd 0x1afc06d87e50c06)) (q (w 0x11b442d87d10532 0x7bc285819110d2 0x2174122829301ca 0x1ea4074884110be) (w 0x18ac34686dd040a 0xba451984090e62 0xd8a06dc517006e 0xf3a072c3b1127a))) (q (q (w 0x6861ef80230896 0x16c206dc0db04c5 0x98e2c583830992 0x2f2215bc21f0b65) (w 0x582163c6410b52 0x15c42b6836d0ae6 0x11c44b986f882c3 0x37821aec8590892)) (q (w 0x82e23183b30416 0x1ffc42d80b108b9 0x128430188591082 0x82c131843b0a02) (w 0xdc07480db0a2e 0x734583805486df 0xde4301836086f3 0xdbc0b983cd05a6))))))) (q (q (q (q (q (w 0x14041b185170416 0xdc1d882630876 0xdc71380e901b6 0x210404087068417) (w 0x142c1498173033a 0x36c105851701ca 0xdc713803701d2 0xbfc2fa8d3681b7)) (q (w 0x208417081631cae 0x204a072ca450392 0x7f4163420b8a6e 0xb840e481db0ada) (w 0x296a0edc559045a 0xabc0ed426381b6 0x67435282ad0566 0x5c40b787cd0172))) (q (q (w 0x1b24118843b0ffe 0x8143d48263097e 0xa1414388590dba 0x1a340728869021a) (w 0x145c42082450c56 0x76e01b80e901b6 0x46c3ff82b50fc9 0x76c42d8bdf0d7e)) (q (w 0x43442c80e510d2 0x23bc34689bd0e62 0x81431584090f52 0x210442f8857048a) (w 0x36c0748037050e 0x2e206dc51704c6 0x180c42c81891926 0xa1c42f81910532)))) (q (q (q (w 0xdc31586dd04c6 0x389c06d8841048a 0x57c3ff4037806e 0x39634d87fe81b7) (w 0x712074c4270ffd 0x219c42e885b089e 0xdc08dc51b021b 0x1a1c07288590762)) (q (w 0xdc34380e9006e 0x33e06782b081cb 0x6263f280e98f9a 0x1ffa072c0e51975) (w 0x76e01b81c58d0e 0x337a118c60d006d 0x18743e6817102f2 0x218c433824510b2))) (q (q (w 0x8c407281db1082 0xfe01f82dc81cb 0x256a044c3a70111 0x175c2cb41798806) (w 0xa2418b84a11a6e 0x12ac306818510b2 0xac405c426380e2 0x216c36e81290d4a)) (q (w 0x165c31184a70f46 0x21a442c85d9089e 0x98e14382630c1a 0xa1c13180cf01d9) (w 0x14e4066426390ce 0x189417f81b5045a 0x34dc05980ab0fa2 0x90c36e868d118e))))) (q (q (q (w 0x1d1439d873f0bae 0x113c25084fd0b2e 0x18340c288590512 0x91428d80710956) (w 0x1b441d78858819b 0x336066860d10d2 0x2424780b70109 0x7242c781290ade)) (q (w 0xb8c17080f10102 0x21617f81f90502 0x34dc2eb8bab0c3d 0x1cfc34688c7010a) (w 0x113c25084fd0e8a 0x18340c288590512 0xa1c03885890956 0x2162042c245006e))) (q (q (w 0x2143068869053a 0x98c3f280cd01da 0xdc143886710ba 0x2160ed884101ca) (w 0x21a43e6806310b5 0x21640768867056a 0x8f40d885550eb6 0x24aa066c28702de)) (q (w 0x614229828906be 0x18e414387cd0172 0x14240b8875500e2 0x12ac3068bdd10b2) (w 0x7e627b82870352 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,17531416866987303042629638),(6,1117019163707097185),(9,7181131823),(10,1058469619772219438),(12,69820078313762045165002807),(13,1058448726903808046),(17,517964540790104090),(18,213308745809945),(19,1139534413333717165),(20,58830448975883),(21,55497418982293728893644783506000371730),(22,16644522015),(23,981897978934206552),(24,14698537099),(25,1053970420540760265),(26,136905037275306),(27,129208052826167),(30,579425459257975625943077871662),(31,932332544443113518),(33,75264266383184937822576844),(34,74962034856201689546768467),(35,12766061192959392145434),(36,9335174030109896728654),(37,4612167953620597448730),(38,87420772114478),(40,1058466873409659014),(41,87420772081710),(42,932332544376094855),(43,113809051148334),(44,70729798237259824767254574),(45,711647365468045359),(47,927820147581829167),(49,309521584070549423609117614102),(51,5111781311226158132898731801182364),(53,963884131992879242),(56,139104395567159),(60,1058466322848080019),(63,1035928528602734689),(64,119857236893723),(66,74962071794730231151386670),(67,93469629595694),(68,76473229073737276659540083),(69,68312389427989571186147442),(70,117661637206151),(71,6752323570481717518486),(72,1053968764427460658),(73,104576695600647841765367834),(74,138549069316118),(75,1139547611097399374),(79,36574249258400280969076767),(80,8634112154473709068347),(83,2878011861310883684362),(86,284758549830683712087677796358),(87,846787560751523624636607946777),(90,704559),(92,100065759387671),(93,64987511238522682488291475),(96,14161666199),(97,76471420797393502849982491),(98,118207768879242),(102,614091105937163509739100725303),(103,87421711753262),(104,725166959570427995),(106,60149737269758787654810196241998233606),(107,1787982384621903948),(108,76473450488742895968469198),(109,120410415153182),(110,851248505401106459),(111,253974),(112,8892366574258851520558),(113,835670),(114,74962256311710564147978286),(115,1053968771273375950),(116,87421710876696),(118,136351656902713),(119,121510733349021),(121,108207716346633456483983430),(123,34760565182894980355907613),(124,963884131992813703),(126,12483182623),(127,614088081851533394453029871662),(130,626472622171607642005954617390),(132,118211392626734),(133,12618117929806504124441),(134,74961665939299978242089038),(140,12765664862997775466522),(141,74961924220795233661280334),(142,8670987630975223283758),(143,7505070978810781734718419558088734),(148,8670956120620299018355),(152,47834259308566),(154,544998782669348889),(155,109412029908202684592807978),(157,9298276037814301646908),(158,76473302833720013427794067),(159,1414190210337841178),(160,1139534414541709485),(161,9298240006267967594703),(162,138546586230899),(164,109416273159295822887477290),(165,8634008573885799260206),(167,9150638968851158327395),(168,253978),(169,1121516166197231647),(170,157236269932555),(171,19193389078),(172,63779392602162),(173,69823362131476081516896302),(175,120410416078894),(176,581900129045392941349270601788),(177,132503030800430),(185,136904298455197),(187,123709756268697),(188,5903674262249874333742),(190,222104838832168),(191,4746653355894328151246808166744110),(196,87414261645336),(197,31131758528153741401669642),(199,157245665370143),(203,517967839459205205),(204,100616656707630),(205,92919940833326),(206,138550948626493),(207,100616522227758),(208,2535585958705607742975805462601806),(209,563012083009683516),(210,932338592495321134),(211,72846304045470790318604470),(212,9335169526510873321587),(213,1892466),(214,837769593967050778),(215,128658296430691),(216,15100780697),(217,1612345298024603689),(219,9187564045424532250829),(220,3416427),(221,1058448728111824942),(222,1585335794821455960),(223,347),(224,13355924648407215857675),(225,58830449360938),(226,1892510),(230,13892771975),(234,3793263735438554786575352534868118),(236,139103321710745),(237,129205099806775),(238,102815948431406),(239,1085462628623540270),(240,1085496718316118062),(241,6912663599),(242,995415378242396298),(243,102815813951534),(244,129205167022126),(245,76171477306278366437564558),(247,9335137998015013797935),(248,9187577554574280925337),(249,1053936882281431087),(251,950359589014364275),(252,2821381867769869709633778936686029454470209582),(253,1139543212648259791),(255,1139543212647940268),(256,123709823836364),(257,933942),(258,413),(259,1121525514932789455),(261,1134993975838171191),(264,71031734548761351438811182),(265,1400879),(266,7505118023555179703296150748282930),(267,11142887389281170939951),(268,20267261990),(269,37783396492986988307603485),(270,97318256042030),(271,97318255845422),(272,97317987409966),(273,4612203994514123972650),(274,9335174029561348718773),(275,96768433111086),(276,96768432914478),(277,96768164479022),(278,1414163272303001611),(279,57494912166266088324436146942078345242),(280,129207046193207),(281,9335169526511543672879),(282,128655343083563),(283,1139540460647653546),(284,4949452702198146668784348896100498),(291,127001713975388),(292,118210050646062),(293,9298140883638408863804),(295,6899902026120057217070),(297,102816485367922),(299,9335137998015013806126),(300,102816350888050),(301,1040424983082360878),(302,819754100241612915),(303,37783396492998536334155867),(307,69520872489714884996612142),(308,60150082127673639507913222190715863084),(309,846820507706706249576388157522),(311,940872213216484013512659247180),(312,11438102752797154230303),(313,66528104620057),(314,1013430326775996573),(316,579425458482919604033629683769),(317,8634058128876406464538),(318,14361747487),(319,596758736424455115553405264077),(321,616564265563687257995042103411),(322,126458200178759),(324,1139543212648267957),(325,70730646945145091893354696),(326,8043712748132119044242),(327,914293953456300074),(328,581901339336528359999671418926),(330,1396146674501828630),(331,1396146674501730326),(332,1396146124410372118),(333,132506923425997),(335,1053956123802296367),(336,136901614207129),(338,842273747042099354),(339,6936818046562150465651),(346,1013409982388084759),(347,1085495065021898798),(349,557121078272650007635781427246),(350,8486430084157229908065),(351,4427475311459307946008),(352,720663361621123118),(353,940939013525403961419945697309),(354,199018786078797),(356,1085495068377948360),(357,15054128499943426236495),(358,8486430102296956952598),(359,463919145969901590),(362,9298276029016866521177),(363,111832242766699426004688923),(365,614085967227338115002395418680),(366,113813010767918),(367,8634062628074497925234),(368,1414163272303001642),(370,8671005642624014049326),(371,8043492070650799120522),(372,420),(374,19194404895),(377,1117019166458962054),(384,9335065931621728469106),(385,11585118260682304167978),(387,20771641892938202008934586470543843375),(388,106394770402106484743929953),(389,76170591740950240310788193),(396,103371422700243762840789017),(397,66194370739048437453832234),(398,1062978719373680686),(400,9298244509317503254700),(401,1121528812595151024),(402,8486434621845811585070),(403,56628540203050),(404,626472622134709627167687671923),(405,43433863667734),(406,2080587798),(407,76473708761182573487202523),(408,8892172917275247042606),(415,1504250109599760391),(418,4464575984982607462439),(419,481941788937347119),(421,157246873329695),(422,416),(423,23689682970),(424,71031291804385585078034547),(425,968387731553083438),(426,86446460955412531392208922),(427,130307833176253),(428,66196584740194986375766131),(429,517946396431958042),(430,41376623181589497702882569849320210523),(433,9335174030111171772494),(434,15089846496904746188806),(436,1504258905692782599),(437,15435489327),(440,1058470171138678830),(441,123709622509772),(443,8634067138824709456076),(446,9298240006267967348906),(447,623997044324487281515031126223),(448,15100747804),(450,1085496717511073962),(451,8634062628076712517679),(453,4612231017211466883163),(454,47152719195987748139262007),(455,896304297448423559),(456,1139527816330846322),(458,409860005374976025),(460,139104396075177),(461,8633913987296629211182),(463,103915459821614),(464,1058470170803527726),(465,71031291678273249297186862),(467,9335110970919087186035),(469,1058449279075737739),(470,16644522142),(474,93469830922286),(476,1053958323831988271),(477,3431468238262302228486),(480,8486322022506594091054),(482,7505070978810781986970028349177906),(485,126458200178762),(486,113812742332462),(489,6899902023371278147630),(490,8634112177563386011744),(496,8080367511959618904086),(500,76473192009122788559372335),(502,981888630937346075),(503,120410819158130),(505,123709890977992),(507,120410684416114),(508,7637794310916209205294),(509,1035891143395065898),(510,100062470725674),(511,132503030833198),(512,981902380672106611),(513,720663361822449710),(514,139104395567150),(516,428),(518,846779546095403054),(519,481941791085092943),(520,569520125813064405312535650375),(521,132503232192558),(524,12618117929805699014681),(525,792727003308638254),(526,8892262988718240022574),(527,71032878368520252790259847),(528,842268248410013742),(529,6936818044912748806259),(533,8486511197880870289497),(534,1117024664419205176),(535,1013410532143898771),(536,1540279456911376406),(537,1540278906820018198),(538,123709823377565),(540,8670902060382340440110),(541,136904298930380),(542,842273747041992818),(544,9335115471219240378523),(546,378344153630998568),(550,981902378725490719),(555,1837521980254421017),(556,53332421574685),(559,111834272426527470155358258),(560,101716235460654),(561,136905372278830),(562,9335043393282626437235),(564,9334894774494520754291),(565,1013410532143874201),(566,138553095626840),(567,9335169526510470668403),(568,136903761952921),(569,113810125013131),(570,71032730812578761746235438),(573,1117015867454570701),(576,67707815720609928902262932),(578,1558296054712647754),(579,1058448727910498350),(580,1558296054712582170),(581,6936818029517639565358),(582,50032745373715),(584,1139534415481462988),(586,1585333595798208599),(593,932332544376094766),(594,213311766110299),(598,9298240006267967332398),(600,113809588019246),(601,4746653365566915461923491409870894),(602,9335137998015014060238),(604,1058448727105191982),(605,846779545893888046),(610,1288088323876970507),(616,8080516178031087247406),(617,4612208495364301086808),(620,14429896751),(621,7600882804521855770671),(622,626472621396740794924316057715),(625,113643639274792352479641625),(626,106394770402106484743479383),(627,19193389082),(628,8634062628076712550547),(629,1121499673859096746),(631,12766061198457352970266),(632,1504258906229694538),(633,1842129483596029962),(634,4243142995755611013126),(636,100948663623588755332546566),(639,569518312424578215683681878046),(641,166041959751727),(645,8670987648569691291695),(648,19194429466),(649,1085468126920122414),(651,15436898419),(652,15705333875),(654,1053962166820683855),(655,343),(661,121510599188622),(662,1761327),(663,20267261994),(665,12214657071),(666,1294358),(667,5838921759),(672,12483125295),(673,126458871079046),(674,891425031574052344718489354278),(675,1116992773346967574),(676,6936818045460759494702),(678,1085468126852767790),(681,544997684231733304),(682,123709487841437),(683,614091105900306089425457766568),(685,15704997935),(686,517973337956999210),(688,13356005718149585920045),(690,1135037413930401981),(691,932341891231440942),(693,1058470171943985198),(703,71031291808886434852552750),(704,842260551560159278),(705,7383693401798483610300884095459404),(706,6899911046514793930798),(707,6936818037214422122542),(711,716157013416009774),(713,986375740105891990),(714,6510313560),(716,1080994218401956011),(718,9298240006267967209642),(721,932345738851205255),(722,103366957998188231465033759),(723,202317723697256),(724,72846525437937515333238830),(730,109416420787298211269074986),(731,720663362090917934),(732,10603913271),(733,14020088509751536082989),(734,1135020366264803416),(738,1139531664017686696),(739,16443400306),(740,1085496717980836020),(741,134705409581170),(742,15235440754),(743,9334894760748007702574),(744,14161436786),(745,124808731189362),(746,563016481593032760),(753,113260302065807),(754,68725987041368),(755,129206509101195),(757,8633918497493259206703),(758,4746534484934952562687072639639558),(759,139104664068210),(760,134704470073458),(763,9334899244553942261785),(764,626472622134709627167352127603),(765,12618036865563303231567),(766,1139513520800653469),(767,8080637785666051260531),(771,8597218666330316947502),(772,71032435610619941236236334),(773,1058449279075696686),(777,1117019165787865203),(780,4746653365566915461945483857084550),(781,1058448728715903022),(782,544983387359035417),(783,1693419988130267224),(784,932333094467485742),(787,1139547061341700301),(789,432),(793,1062978719843835950),(794,4612231017210392829981),(797,37783175096033157212422223),(799,1711436585663037532),(800,1711436585663037500),(801,481935743771099215),(802,1103511113872875566),(803,424),(805,4612194957624229470234),(806,128457002446228620770697258),(809,8486434619096227373102),(810,846825948315481241548315213846),(811,76170997447703980284264494),(814,127001713975385),(815,83566574952471),(816,1139534415481421978),(817,4243215057748501389391),(818,8670987639222432776239),(819,842267148361449518),(820,986376289995808814),(821,842266599142613106),(822,517972787932479526),(823,6107160605),(824,842271545871089778),(826,120410617782426),(827,63779392733266),(828,8633913992795328397358),(829,15502598175),(830,1013412731167121555),(831,222652312666118),(832,224851335921670),(833,224853617901608),(834,129207314800838),(835,1892383),(836,132506721787950),(837,3514655),(838,3547451),(839,563016481593065532),(840,50033081270342),(842,9335169523761758765171),(843,3186971),(845,1058466322848145454),(846,3383583),(849,113652309244507547402813528),(850,11437499272096421175318),(851,8523409193480704614602),(852,216057524879400),(853,66527433523256),(854,220455571390504),(855,114856254893638867550675059),(857,138552290541665),(858,157233854013447),(859,17531343052985563827470346),(860,1013412731167154326),(861,66528104685657),(862,17531121683048928624328710),(863,940939013525403965817992208413),(864,50583642456090),(865,579422437386274564424498511987),(866,8117553798412569755763),(867,986399381619105906),(869,3547439),(871,9335169523761758806131),(873,3383355),(875,517963990832963606),(876,4243165518152532975645),(877,56826413437437135541125235),(878,3547447),(879,9298276032309361516649),(880,113810124955694),(881,4243188036150737166367),(883,10402127894),(884,12214525983),(885,118211392823431),(886,14362787871),(888,579425459257975626490215931950),(889,8670983144970063683718),(894,27381104716),(895,3318099),(898,12987624833859011223644),(899,517946946456313882),(902,106394770402113085169139809),(904,9335038907275722072179),(905,3514703),(906,1049465171377447046),(909,1288077325875011610),(912,3579082731499056414794),(914,579422134970316159343226077299),(917,1103481976277581939),(918,8117553798412234236019),(919,6899902032168378056819),(920,3514715),(922,1139543212648317130),(924,70729798241776068778418319),(928,3514721),(931,14020088509751939129436),(932,9150593986729276547159),(933,108207494967663784778072111),(934,856720399398518237010145697818),(938,9150598470542459920441),(941,123709756268701),(945,1135037413930541228),(961,13356005721448725102666),(969,121510599155912),(978,103366643605651),(986,123709622419609),(992,36573880323514957748928556),(1000,11437499272096421175334),(1005,1117015867252736089),(1019,76171182126839191989092411),(1030,1080987069696950302),(1034,1135039612953886941),(1036,13355960682153647882282),(1037,129207784136843),(1040,139104396075184),(1090,2039894),(1112,1058466323049865370),(1121,13892935819),(1122,9150621011627119288416),(1128,13909362977973501091862),(1133,3481959),(1137,990912328974688403),(1139,1761394),(1140,134702725243050),(1143,3547423),(1147,13892804747),(1151,13892698183),(1154,131956429242426),(1157,1966177),(1162,12618090910408166268998),(1163,932333094467477639),(1166,8302021240799134081227),(1173,121504357154906),(1178,1139513522008596634),(1184,2744623),(1187,15101239507),(1188,3383643),(1191,1751930493697449994),(1194,102814874558598),(1196,8670983143871089336523),(1201,139103322218696),(1203,1139531116141191322),(1204,139103322202272),(1207,932332543839166598),(1209,963870386419859479),(1213,2040035),(1215,129207784038539),(1216,9335065932723656450247),(1223,3449175),(1227,932332544376094859),(1232,9150593984536427307062),(1239,26038927436),(1243,720663361889591342),(1246,3514711),(1248,1859767),(1249,986391133402873998),(1253,102815008776326),(1257,87420973473870),(1263,3416411),(1269,70730241089747271422206090),(1272,1035948325181448397),(1289,8633787858466026315806),(1293,8265123215508995563547),(1297,1135030266030686301),(1299,129206173802669),(1302,3449191),(1305,3449203),(1307,213856219643910),(1309,623996742093032377855052742828),(1310,6604650535400697315462),(1311,623996742093032377854448730280),(1313,118211392684167),(1314,1139543212648317098),(1318,8634062630277010899082),(1324,1687649),(1325,1835214),(1329,100615985488010),(1333,13651153631026661179442),(1341,102816753819802),(1351,1918659564040838266886),(1362,990912328639144095),(1369,986406529451647123),(1370,8634062628074900676755),(1371,118211393175753),(1376,139100906021032),(1377,108816532174566936611143750),(1380,990912328639144083),(1381,3481963),(1387,1058466323049701515),(1394,128656685744225),(1402,1053962173465329862),(1403,1135039612953886924),(1411,981886983818403975),(1413,1139531665762771132),(1416,120960976576539),(1418,842273747646120104),(1422,102816753819818),(1425,8486466158039527440518),(1432,1139544860908806301),(1433,1139544862318362829),(1434,12618009843415447429145),(1442,123159128227894),(1443,76473745650166570851860680),(1458,132506990600392),(1460,132506990485703),(1462,130305953980587),(1463,990912328638914717),(1466,157236001693727),(1478,1135039612953878729),(1487,1558330689328922698),(1488,1139547609687875765),(1490,139103322202328),(1504,1035947225669820618),(1512,129207784562827),(1514,13208413748962376736809),(1517,9298280541963685626060),(1520,1135039612953886923),(1531,113812943519879),(1532,12618090910408166268950),(1535,824246703410593939),(1539,9335137988668561154249),(1541,139104932864160),(1549,8264857502583775559738),(1554,131956429209654),(1563,986403780672577695),(1564,102816485294234),(1570,986375739837407374),(1574,120960977551507),(1577,120411087610010),(1582,8670987648019868237962),(1586,103366643761299),(1592,1139531116342476954),(1598,1135011021960085660),(1599,1135011021960126620),(1600,98416425255046),(1605,968376734960574611),(1616,986404327542382734),(1619,963870386017198219),(1621,9298244509316563935374),(1625,1035947225669755014),(1627,129207784546474),(1629,16107962574),(1635,1966304),(1636,76170628652458287556034715),(1642,113262180704314),(1647,1687665),(1650,126458199138375),(1651,842260551761551502),(1652,986399381686542483),(1668,119860592648282),(1669,136353267253345),(1676,113259899002904),(1679,1099002567986659442),(1693,12765628834750780792858),(1696,9298140884736309698590),(1701,1499222),(1702,103367622207080622914215958),(1707,7896134288640320413774),(1708,8634085150470546735193),(1709,74962293200719308108980422),(1711,7895918098815776399390),(1712,8634058125027780444298),(1713,11437526291494759424041),(1716,9298167934925336166493),(1724,824246703410618515),(1726,4746653365566915461945481910894726),(1729,1499250),(1734,1035945026109628550),(1737,114852565094406981922807837),(1740,824246153319178382),(1749,1139513522210095258),(1752,8265123242997524987979),(1763,1058466873409659027),(1767,1085496716705767594),(1771,1139543211708489904),(1772,1085484072120484009),(1775,921139219441970303187357696050),(1780,132505983983792),(1782,94909975052706117683920943),(1785,9187514500331408662735),(1786,129206173704365),(1788,111829881547431942942285874),(1790,16107577391),(1793,1085495617529675945),(1802,9298001285247925452954),(1803,828746454143238233),(1811,2039922),(1814,9335137985368885264541),(1821,136345952133207),(1822,1966286),(1823,1837521980254511180),(1826,103916399558813),(1827,119857237205085),(1840,8080516178031825715357),(1852,842273747645841542),(1853,9298212923639857995875),(1855,11585118260681968443421),(1857,9335110970919221846163),(1859,842273747041992855),(1871,824246153520562329)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2551980 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f3405c88d109c5 0x216442d817701da 0x1f94434860d0436 0xdc0fc821b850e) (w 0x76c0428841019a 0x2dba042c86701ca 0x29ac42d83d70986 0x1f3404488690032)) (q (w 0x1ffc11888590c3a 0x28cc4338cc7048a 0xdc343884105d2 0x1284588885a8113) (w 0x1b62066ca6b0c96 0x25a4282885b0942 0x33431a40e5874e 0x5c40728869071a))) (q (q (w 0x8c442c861d0f9a 0xba451980890fca 0x1a1c3ff886710c6 0x331c4208245006e) (w 0x21a42ec83068113 0xe641448184819b 0x125425080cd00e2 0x1cec1188859089e)) (q (w 0x21428d85590da6 0xdc43388410112 0x394434408590ba 0x6c442d87e50032) (w 0x18743e6817102ee 0x1ffc433823110b2 0x210412280370d0e 0x6ac01b4019810a)))) (q (q (q (w 0x180401b40198032 0x49425140198032 0x216429b80da806f 0x2032042c3ad0c06) (w 0x180c42c80850a6e 0x30c0a84085875a 0x22600c8861035e 0x30e31588ef0695)) (q (w 0xeb4061811f1109 0x28cc4828245010a 0x5fa042c01905d2 0x128c00e861906a6) (w 0x7241df835b01e2 0xa1c370815f0ca6 0x241465d80c38032 0x6bc10a4085810a))) (q (q (w 0x641748a330982 0x3364208245010a 0x130c24c865f0dcd 0xdb43f283d70362) (w 0x6bc3c18e7f0b86 0x21a443180db10c2 0xba4519862b0d1a 0x21400c834d0372)) (q (w 0x38f40668841048a 0xb46fc8884810b 0x217c3ff885b10c2 0x30c00c82e91466) (w 0x30e4208245010a 0x219c5ea85dd0889 0x15e42bb84070c06 0x28428e845f0b86))))) (q (q (q (q (w 0x218c42b8861035e 0x914516828710be 0x210406182e91466 0x2a3a042c019010a) (w 0x148c1f181b5032a 0x7042e185e10cda 0x6bc05082850ac2 0x217c434885710c2)) (q (w 0xd340dc8a2d050e 0x2861748a33048a 0x2162042c36b0109 0xec406d860d021a) (w 0x151a061ccbb0a36 0x18340ec88590172 0xa1c34387ff0186 0x18044208245010a))) (q (q (w 0x63c3ff40c3810a 0x33631588ef010a 0x4ec30e80e90339 0x1804061801910ce) (w 0x334042860d10b2 0x642ad8841048a 0x1ffa061ce27010b 0x154a066c02d03b2)) (q (w 0x3963e680ed04e6 0x219c0d5885f019a 0x331c0428863050e 0x2ad400440cd8186) (w 0xf43fb80e98cd2 0xa1c0b880cf0806 0x39466388410032 0x219c431808510be)))) (q (q (q (w 0xf6143802d0ffe 0xb0c42d80db01d1 0x5c406784030fca 0xf2072c7ff10c2) (w 0xf606680850356 0x5cc42d82c30fc9 0xf2042c14d01b6 0x16dc02c403d8186)) (q (w 0x156c01e405982de 0xc14170403d8032 0xe6c25140c3839e 0x26452c80cd8dc2) (w 0x1f4435280e9830e 0x6431586dd1082 0x391c1238278823f 0x219c08f8a5901b6))) (q (q (w 0x47e00c802d0ffe 0x3b42a380e90fa1 0x18ac36e811f019e 0xb43ff8019050e) (w 0x3a642e8841048a 0x391c1e480db10ad 0xa5a08fc7ff019e 0x1f3405c86ab015e)) (q (w 0x26f42ca811f01da 0x113c31584090dba 0x239c0d5885910be 0x219c143885d01d2) (w 0x11bc24840af805a 0x75c51b802481d3 0x204383835b060a 0x58c0c2826101d2)))))) (q (q (q (q (q (w 0x61c42c87e50cf2 0x187415a800f0136 0x18ac36e85470fa2 0x914433886100e2) (w 0x7643e6828701da 0x210401687ff015e 0x1062007c019007a 0x2e414b8453068a)) (q (w 0x26f40ec80ed0f9a 0x217c31584090dba 0x3c47381ab10b2 0x1ffc4338287015e) (w 0x644308541005a 0xad407b87e4801f 0x1b7414386a50fa2 0x2e444240258c56))) (q (q (w 0x20606782870d4a 0x120c014806d021d 0x1ab40e783fb06b6 0x377c3c587910d2e) (w 0x1f3404082af0566 0x185431c8139019e 0x1ffc430862b0dba 0x91400c81af0b86)) (q (w 0x20600782e91466 0x98451b878b1bbd 0x58c42b81850382 0x2640348679019a) (w 0x1f443528187032a 0x1b7430a80710c72 0x21841a681b90c56 0x28cc12285c30032)))) (q (q (q (w 0x1c6007803d05d2 0x377c3c880c30d59 0x1f94038826d0366 0x6bc04487ff0102) (w 0x64430809110be 0x18ac34686150c72 0xba45198245145a 0x3c7138841001e)) (q (w 0x217a038c00f0c02 0x85a040c861068e 0x210431586cb0032 0x3c30080710113) (w 0x61c04c80cc801f 0x1c600c87d10d4a 0x26e19982c91665 0x2be43381450121))) (q (q (w 0x640078841048a 0x18ac47784c48187 0x3de1228270819b 0x1bfc196810107cd) (w 0x2dd40be809d072a 0x170c07b81b3057e 0x1ffc2ef85e10ac2 0x24442f81af10d2)) (q (w 0x18ac36e88ef10c2 0x18541a681b9145a 0x2761748a33048a 0x63403481c1151d) (w 0x1f443528857032a 0x2184434856100e2 0x19fa034c019001e 0xa1c0d6822d00da))))) (q (q (q (q (w 0xb1422b406d848a 0x654036863d0b2a 0x1aa434187590a8a 0x1a40d982bf02fa) (w 0x21a42f085610b86 0x2174048885f035e 0x1a3436e859f10c2 0xd340dc8a2d0c56)) (q (w 0xba451982450c2a 0x3c0618841013a 0x2102034c019007a 0x1a600c80690102) (w 0x1b630180a110b1 0x2bc03680850139 0x21044308869048a 0x1a3410287a900d2))) (q (q (w 0x3c20487310c56 0x1ffa034c0890032 0x622036c06901fa 0x11b442d845b0586) (w 0x57c15e407190d2 0x8143d4806900e2 0x1024398862b0d1a 0x64430806d1082)) (q (w 0x219a040c00f10d2 0x217404080859c4e 0x114c167408180d2 0x239c42b8859014a) (w 0x22642f806902be 0x215c42c82bb059d 0x5bc02c85550b6e 0x216c16187e5056a)))) (q (q (q (w 0x217c43082870112 0x18ac34680e50f9a 0x1cc443482050f52 0x1a40a6800f0812) (w 0x20403480850032 0x1a61b5884100da 0xf32036c9f117b5 0x57c52c40818676)) (q (w 0x8143d4885d00e2 0x1024398862b0d1a 0x33c2a3407190ce 0xa1c10d8245056a) (w 0x1ffc03881ab10ce 0x218401680691082 0x1a8a042c019001e 0x16ec341875f0cba))) (q (q (w 0x167c12285d91ac6 0x1e64034851b007a 0xc0c36e82050f52 0x2104315868d03a6) (w 0x1a40d5800f10d2 0x3b40d88dec807b 0x3c1438025048a 0xb43ff88410032)) (q (w 0x219c01e885d0356 0x2184315868d00d2 0x1a2007c0850032 0xeea007c00f0c02) (w 0x2c1c0064019874a 0x96016885d01b6 0x222c1b681bf0231 0x216434d890b077a))))))) (q (q (q (q (q (q (w 0x128c07886e10c22 0xeb4007882b0872 0x1a6007882a807b 0x1fec40886f1100d) (w 0x3092016c02d001e 0x23fc2914085801e 0x227444c83d5118a 0x28b401686e11216)) (q (w 0x80a016c03d05d2 0x1a2016c02d001e 0x1814016803d8c1e 0xdc004402d810a) (w 0x1a201bc03114c6 0x18141d640858c0a 0x11c1de408980d2 0x1b8442d861110b2))) (q (q (w 0x3c40168015006e 0x22403484390946 0x1a46c184090e62 0x2763088068808f) (w 0x128c04c80810ca9 0x27442c84b311ee 0x52c01b802d03b2 0x2243028409137a)) (q (w 0x4ea040c04700d2 0x1643028081033a 0x11c034802d0112 0x11e6be83be805b) (w 0xf4034802d1b05 0xb40828088805b 0x11cc154808680b3 0xef431383971186)))) (q (q (q (w 0xb402c814b006e 0x16604486e100d2 0xfc00481110049 0x1a404484390946) (w 0x10e4251803f01f2 0x1a430880690112 0xd8419a8cc8804b 0xf341c186111966)) (q (w 0x1a6c0128015077a 0x1b8403484390946 0x1640f580590112 0x181404486e1005a) (w 0x3662012c03d00d2 0xf7c004836d173e 0x184442c85e7077a 0x9428b850b10b6))) (q (q (w 0x14308806a805b 0xf742e0403f8006 0x1a042ee82410dfa 0xf440e881cb0316) (w 0x86403081930a5e 0x216c01f802d13a6 0x2104431885f10ce 0x1cc428b850b0762)) (q (w 0x28cc31586cb0812 0xeb4012806905d2 0x14ba02cc0691b06 0x18ac3658059046a) (w 0x10bc3f24059804a 0x21a4285885b0d7e 0xb4119851713a6 0x21041d683b11b06))))) (q (q (q (q (w 0x1cc4006885d00b2 0x1a3410287a90812 0x140c03480250c56 0x94420862b0d96) (w 0xc375806a804b 0x1a41d68025000a 0x9604280690c1e 0x54004402d99be)) (q (w 0xb6016886280b3 0x2d12030c0cb0581 0x5aa007c025001e 0x298c0b181850882) (w 0x291418e8821043e 0x10142c484b50e6a 0x1ae0168089004a 0x81439d84e510b9))) (q (q (w 0x164c42c8081804a 0x3a7a04ec0bf0c22 0x352a050c16d02f2 0x20600780a10102) (w 0x5ac029807f1a15 0xc2c08b83e10132 0x184442c87db10ba 0x286040800f004a)) (q (w 0x9439d870d10b9 0x2040508205014b 0x224007851700d6 0x14c0fa808680d7) (w 0x10141798003033e 0x1ac044800f005a 0x2b940388cd48103 0x1ac040885d004a)))) (q (q (q (w 0x7bc04e406b8112 0x1ac0348517005a 0xab416d40718112 0x5ac00b82ab0c22) (w 0x1fc53580cb0476 0x126c1eb86b310ce 0xc2438281170942 0x1d04519885d00e2)) (q (w 0xb40f7840905d2 0x1ac03480250a2e 0x9466a40718112 0x27630887248103) (w 0x1c603580710ab5 0x23c33285c90725 0x2fc74f816d0226 0xb40f780a509ca))) (q (q (w 0x1a430888590a2e 0x942048741040a 0x94073408f90ba 0x2b9400980808143) (w 0x1ac038885d011e 0x3a009c089004a 0x222007c0130c1e 0x11bc1bb4013886a)) (q (w 0x1ae0168025065e 0x1f0427a80fb027d 0x187c32084b70572 0x6742ec86350baa) (w 0xf5c1ed806b10d2 0x114c16785fb0146 0xf4308885f10b2 0x5dc3e6802510ae)))))) (q (q (q (q (q (w 0x18ac34687990112 0x4c3f28409137a 0x210436987a90d5e 0x4e007806910ce) (w 0x217c3e684530cc5 0x6c4012885710b6 0x3c034861110b2 0x12d4434400f8026)) (q (w 0x216c3f280a11b26 0x145c01680251082 0x1ea40348611001e 0x1f32007c013040a) (w 0x3a009c85b1a9a 0x21443380690c1e 0x612007c0691b06 0x3a012c1df0a9a))) (q (q (w 0x124c232402d85b2 0x1b1c02b8008807b 0x7a4192838904ce 0xe8428b8d83001e) (w 0x1cba034c00f0712 0x4f201ec00f007a 0x3c01e8c650106 0x22ac11188bc807b)) (q (w 0x7dc526406b9172 0x3c61c82fd07a6 0x206111881280e3 0x3a042c50f1159) (w 0x9440074089849a 0x286129800e811f 0x3a051c30f001d 0x7b400740a5861a)))) (q (q (q (w 0x33e0f4800e8187 0x3a06dc671001d 0x4b400740e5825e 0x3e6090800e81ef) (w 0x3a07dc12b001d 0xbc400740fd824e 0x41608a800e8203 0x3a087c123001d)) (q (w 0xbe4007411185ea 0x45617d800e8227 0x3a08bc2f7001d 0xbf4007411f862a) (w 0x48e0ee800e8243 0x3a092c1e7001d 0x954007412784b2 0x4b6175800e8257))) (q (q (w 0x3a097c313001d 0xbbc00741398622 0x4fe4e5800e827b 0x3a0a2c739001d) (w 0x19f4007414b94f6 0x5b6474800e829b 0x3a0bcc3b9001d 0x270c007417d9742)) (q (w 0x626564800e82ff 0x3a0c5c66b001d 0xf4c007418d98ca 0x6561f4800e831f) (w 0x306a0cec02d0d79 0x103400741ad805a 0x6d6673800e8367 0x3a0dfc6db001d))))) (q (q (q (q (w 0x121c00741c188ea 0x73e210800e8397 0x3a0e8cc8b001d 0x122c00741d3963a) (w 0x76658a800e83af 0x3a0edcad7001d 0xb435b41dd8f4a 0x79e674800e83bf)) (q (w 0x3a0f4cdab001d 0x255400741ed8976 0x7d6722800e83df 0x3a0fcc711001d) (w 0x15fc00742038a92 0x85e2c0800e842b 0x3a10cc585001d 0x3854007421b8b0e))) (q (q (w 0x8c62f5800e845b 0x3a11ac609001d 0xa9c007423d887a 0x90e211800e8483) (w 0x3a122c60b001d 0x2a9400742478c36 0x47608e800e849b 0x3a128c4e9001d)) (q (w 0x398400742539d0e 0x8de11b800e84ab 0x3a12cc633001d 0x6ec007425784ae) (w 0x9861c3800e8377 0x3a131c2a5001d 0x13ac007426786a2 0x5060a0800e84db)))) (q (q (q (w 0x3a138c3ab001d 0x30dc007427391c6 0xa26560800e84f3 0x3a149c4d1001d) (w 0x1cbc007429787f2 0x22e045800e853b 0x3a152c469001d 0x8440074027804e)) (q (w 0xa9e598800e8423 0x3a154c645001d 0xc9400742ad8746 0x60168000855f) (w 0x3a158c4ad001d 0x195c00741d583aa 0xad6198800e8567 0x3a00dc01b001d))) (q (q (w 0xd6400742b99872 0xaf62fe800e8577 0x3a15fc5cf001d 0x38400742c18cce) (w 0x9d613a800e81c3 0x3a124c249001d 0x93c00740ff81fe 0x56e0ad800e849f)) (q (w 0x3a161c6b9001d 0x2acc00742c59cf2 0xb3e25c800e858f 0x3a016c02d01a9) (w 0xed40c2400f926a 0xfdc04540d5839e 0x232169c2c101b6 0xca415542d98212)))))))) (q (q (q (q (q (q (q (w 0x9cc0b18dd685b7 0x3840518613030a 0x3bc2a8868885c3 0xfc470142e384e6) (w 0x62439682eb8d12 0x216443384950942 0x384052818505c6 0x296102873b0582)) (q (w 0x16543e6845b10cd 0x184c1fa8d690176 0xb84052822d0502 0x29666381170582) (w 0x184a05dc1630acd 0x294140c0571486 0x22ac2d28876814b 0x9ac4d0844f1022))) (q (q (w 0x29452c42e190b2 0x23bc28840a590ba 0x294171c0f10c56 0x2fdc4f88338814b) (w 0x147c17042ef80ae 0xfbc42e800905de 0x49404583d707ee 0x33c28a80a511ce)) (q (w 0xfbc2f88d1e85e3 0x239c05d82ef030a 0x16c432480d885eb 0x13942f7818502c6) (w 0x216417083d71a3e 0x81439d80f911ce 0x2417a8409137a 0x29409282f101ee)))) (q (q (q (w 0x33c66380e10a2a 0x3641aa883281b3 0xbc4078862b11de 0x29605288e710b2) (w 0x37a422383b70839 0x62452684130c26 0x3204041808f03ce 0x4040928cc70582)) (q (w 0x36606780a5025a 0xf5418d41898502 0x3ac38242f19136 0x171421b84430942) (w 0x9dc0c0812d037e 0x143928a4d04ba 0x81439d8101024a 0x53c45541bf819e))) (q (q (w 0x176473d88ac829f 0x28cc2e181bf029e 0x29341eb82e902b2 0x38406c82f10312) (w 0x49406781c9198e 0x36605281010476 0x86c05d85d11499 0x40409680d901b6)) (q (w 0x331c0678125014a 0x2ee0348a5a814b 0x36616785e30539 0x23bc415871b0ffd) (w 0x614303868881b7 0x53e07082b90826 0x3dc07282810011 0x296466380a5029e))))) (q (q (q (q (w 0x36c315415990ba 0x239c07888590313 0xd5c2d741bf8242 0x66c004803b093a) (w 0x106c0d982290c0e 0x49c2098185044e 0x2ec0ac81bf0142 0x29666380e1014a)) (q (w 0x10c205dc0cf01b1 0x11c44b980d9850a 0x74c39386370892 0x216418f80db02da) (w 0x25cc16640db819e 0x1cac31b844908e2 0x3dc06d82410222 0x16a405d80f101f2))) (q (q (w 0x1a41c2803504ae 0x180c42c80e1019e 0x2946638e2712f6 0x87c65983be8177) (w 0x124629832305de 0x1261d8860312ce 0xef41b683fb10c1 0xcdc2cd85b1043e)) (q (w 0x53c0e4804900da 0x389c05d860301c2 0x622024ccc7014a 0x180c42c804901e2) (w 0xea43614049814a 0x153c6eb85ad189a 0x180c0f4818502c6 0x296a052c1171c4e)))) (q (q (q (w 0xb6417940498092 0x12602486050177 0xaaa06dc263044d 0x3e651f8a3b0332) (w 0x20fa024c04914b5 0x11b2093c8350446 0x15c06a4159889e 0x5b60c582b90012)) (q (w 0x702084c1090581 0x63c0e041899036 0xb5c0e1419b8312 0x21cc3f3850f001e) (w 0x21c40e482e91466 0x6fe3f3811f0226 0x253c05387571585 0x8ec00740a781be))) (q (q (w 0x1c6c6fc80f11436 0x20cc713860310b2 0x8dc0ff400f9116 0xb3a0e1c0cf0b12) (w 0xf5c0788447076e 0x2641b684850912 0x2164477894902ae 0x112422787b30f52)) (q (w 0x176425384d30c7e 0x15c42b9885b10d2 0x3840e185170ada 0x16ca0f4c0cf10ce) (w 0x6f443441ff8c0e 0x113c5ba869d0e76 0x3840e188e710b2 0x331c43381e910b6)))))) (q (q (q (q (q (w 0xd3c24a421b8092 0x20fc25388e710b2 0x5b4078885b0436 0x3840e182af03d2) (w 0x33c4338049198e 0xd0c51b41e98ffe 0x41c25384a5115a 0x46421984850206)) (q (w 0x277c4c7885b07be 0x2c45ba869f0d42 0x33c4bd857106da 0x1f1415481f08163) (w 0x1c8417f845104da 0x204c1ef835d02c2 0x20ac05888051a82 0x15c442c85a906da))) (q (q (w 0x389c4bd8603006a 0x70c0678dcf03d2 0x21740248cc701c2 0x40e28b819a8163) (w 0x20ac08188e704f9 0x2c602480b10ffe 0xdb42b98ab716c9 0x217c43083fb0aba)) (q (w 0x139a08cc1c90c26 0x3aa0b0c63901ba 0x1f34110852b018a 0x58c0d285c504ee) (w 0x90c2fb818d0482 0x23bc0b081b30222 0x184c07082af0c56 0x20ac42d811910ce)))) (q (q (q (w 0x331c05880490ffe 0x15c5fb8e2c818b 0x46608f82bf0722 0x1f8441889a108b1) (w 0x239c42c81190b72 0x3166638049018a 0x18a4316809b0085 0x2172021c3b1012e)) (q (w 0x2c40248043018a 0x15ec2224043998e 0x2f5411f84550afa 0x2bc434846d0aba) (w 0x236c42f8861035e 0x15f40ef40c58c8e 0x2f5411f838b019a 0x6bc0578869018a))) (q (q (w 0x191c46d885f10c2 0x10c3ff886710b6 0x31641580490162 0x10c43386bb08d9) (w 0x29a021c0c50092 0x217c43081af019a 0x236c1d8859f0ffe 0x2c402186150c8e)) (q (w 0x10c713882b198e 0x12442d404390ba 0x12340fe819c814f 0x147409b81550d6a) (w 0x217c43081af06ea 0x23bc053882b10ae 0x1243238acb0c56 0x9a2053c0b10086))))) (q (q (q (q (w 0x160c0fe876f01ae 0x4dc1ba83c30abe 0x202c40288011426 0x2b2c05388091022) (w 0x331c2cf80490c8e 0x29e31c80b10086 0xdd41e1833f0bd9 0x1c4c42c8837105a)) (q (w 0x216c1ec8b750812 0x102447789bd05c2 0x1ffc47388590c56 0x2c40218049014e) (w 0x3161f2802c814f 0x54435a815506c9 0x20ac42b885b0596 0x18ac477886910ce))) (q (q (w 0x29c3ff82050e76 0x29e42e80430092 0xf0c13584f31c7d 0xf7c08380f5037e) (w 0x8bc07889bd089a 0x1cc431588ef10b2 0x3c44d40cd8812 0x1ffc30180cd1132)) (q (w 0xba4519862b11de 0x31431d400f9c4e 0x6bc43081550d6a 0x18ac477886910ae) (w 0x389c062c6471596 0x3c3ff882b02a6 0x2c40218049014e 0x10e16c800c801f)))) (q (q (q (w 0x10c0e080030019 0x7bc33787ec814f 0x3c16c8371042a 0x12444588070a2e) (w 0x6244bf82ce8163 0x145c05380b10382 0x3c6c1800f0092 0x2c605d800e814f)) (q (w 0x2ee435844f0dc5 0x1bf425283dd0c85 0x5542468681146e 0x342405d83750786) (w 0x2ee31588ef15ca 0x184405d8d5f09fd 0x124433807f0016 0x1fe05880a7001e))) (q (q (w 0x55401683410d21 0xf546d8886f091a 0x201c44c888b1136 0x191c4778acb00fe) (w 0x12405380b10c56 0x3c302800f1b06 0x61409781ec801f 0x143c1b4802c8093)) (q (w 0x924309402d86ea 0xf32053c00f00ff 0x8a058c6e10422 0xe3c02340bb8952) (w 0x92437082af079a 0xab402982ce819b 0x57c00740d785ca 0x85c029800881eb))))))) (q (q (q (q (q (q (w 0xf84083c09902fe 0x3d407d82df1c76 0x216405380fb01ae 0x3d642e800f0492) (w 0x46600782e50161 0x16446fa81e50cb1 0x44405085cb030a 0x14a445540a18512)) (q (w 0x191c227842511b6 0x216c43485e50d82 0x61c0508a2310ba 0x2402981cb0376) (w 0x106c08c81890a1a 0x35c0788105021e 0x92442c80cf05ca 0x28607a80a7001e))) (q (q (w 0xb741458b0b072d 0x4663708d610492 0x1d2416a84ef05b9 0x92420485950e62) (w 0x41407888591446 0x74251813d0232 0xf3412486e1008e 0x3d405082af0ca6)) (q (w 0x362097c85d001e 0x163c0b587db0132 0x10244de885900a6 0x391c24a40d98492) (w 0x216406c82bf10ce 0x81439d80f5014e 0x29e0078249025e 0x34ea017c44f005d)))) (q (q (q (w 0x21dc3fa80d98952 0x41401788951166 0x102439880a701e2 0x4bc07a824910b2) (w 0x21ba017c00f0142 0x2264445889b081e 0x3c1248859005e 0xbe050812f01ea)) (q (w 0xbc42c815910cd 0x217400780f50492 0x33400d8290805f 0x296a00dc6e102d2) (w 0xbc0078293006e 0x2fc3ed86d6806f 0x21f40d684a30132 0xb646c180431116))) (q (q (w 0x14c0b540438492 0x29e00680a18196 0x21ec43580d90fd1 0x2ec3f340bf9102) (w 0x58c0ea40bb90da 0xad4043822b02f6 0x2fc05d83c710c6 0x360c0e584090e62)) (q (w 0x32c029819f00c2 0x41407e810f0012 0x10c12480a701e2 0x14c02682c480c3) (w 0x19da026c2cf048e 0xf7c33185230c2e 0x191c6c1850f11b6 0x226419e888b1136))))) (q (q (q (q (w 0x21bc11a80a790fa 0xdc02180611142 0xbe017800f0492 0x2b2c6ac88190855) (w 0x22c42c864707c2 0x2464081c9188a 0x145401882490782 0xef41b6809900d2)) (q (w 0x3ec25180c10dc2 0x3ec25184b1001e 0x118c2ce4037801e 0x96424d81850c9e) (w 0xae428b81f7023a 0x33c06b8247048a 0x10e00780fb005e 0xfc401780a51975))) (q (q (w 0x186007808301f6 0xa840308e170b79 0x20ac59a8d190b26 0x293412883d700ee) (w 0x1c412781230582 0x26f407d8859005e 0x10c00782490812 0x1860178e27006e)) (q (w 0x4c41f084111aad 0x5fc1eb809910b2 0xc029858f149a 0x92401b804300c2) (w 0xde42e800f01f6 0xb3c1e6801d008d 0x92437082af0946 0x7408180d6803b)))) (q (q (q (w 0xdc00e80e70087 0x462030c00f0492 0xb7205fc00f01fa 0x8c446888f051e) (w 0x194c0e4824910b2 0x4f405f8a231c4e 0xdc01780b10ca6 0x18407e810501e2)) (q (w 0xf2405d40bf801e 0x414078803710b2 0x3c12480bf00c2 0x13e2030c02f1c4e) (w 0x1c4c05980ab032e 0x10241ea81310c86 0x20cc08183df1136 0x2264437833d1116))) (q (q (w 0xdc03080bf1c4e 0xbc007824910b2 0x252007c02f0c0a 0x2640ee82ff0d1e) (w 0xfcc1a4844710ce 0x9cc330891d0942 0x184c00783f5058e 0x1984057402f8582)) (q (w 0xae4090823b03ee 0xa04034800f005e 0x33c4f582c0805f 0x1c402e82ce806f) (w 0xbc309818f006e 0x130426e849c806f 0xc6c535808480bb 0x4ec17f81170476)))))) (q (q (q (q (q (w 0x1740e4886100d6 0x28cc1eb800f07d6 0x33c3928a4d05d2 0x14017818f053a) (w 0x8740104061806e 0x14043b185b1043e 0x110c21b843f00c2 0x29341f5805d0246)) (q (w 0xa740c780cf0e4a 0x3c0178037000a 0x12f41f7849a805f 0x239c17782d2806f) (w 0xc4034816d0a2a 0x15aa01bc00f006e 0x9d202ec1db0b9a 0x104c15982b10ba6))) (q (q (w 0xab400b82270412 0x91415c830100ba 0x3c06782cf048e 0x17609282d2802f) (w 0x1ffa030c2b901a9 0x1744090406b8dd2 0x5c28a805d010b 0xec0304095805e)) (q (w 0x2404a849f0077 0x5c28a805d0316 0x26f41354061805e 0x130428084090892) (w 0x24aa04aca4d07ae 0x128443088630346 0x26414284328157 0x28fc5b4821d0042)))) (q (q (q (w 0x8b40c080ab06ae 0x112428084c307e6 0xbfc20489bd04d6 0xf5c23f84f7022e) (w 0x5c0018095149a 0x3c01b88e710b2 0x8601780610246 0x2ae2ba820b107d)) (q (w 0x128413786170e8d 0xdb41ce86df093a 0x9ac05585630b4e 0x26f4565886310c2) (w 0x102432387770f52 0x174401040ab840a 0x5c0308003149a 0x1402010c02f006e))) (q (q (w 0x112405580b38642 0x8410f851f04d6 0x48c0e48a4d07ae 0x5c0308003012a) (w 0xbc01b88e710b2 0xc5268085001e 0xbc01b801700c2 0x14044ac86128043)) (q (w 0x104c0ff402f8c9e 0x96415c802f0562 0x33c08182450ae2 0xfb408b402f8a2e) (w 0x1a2c3ff84e70c72 0x17e2030c0210812 0xbc030808f025a 0x18600781230042))))) (q (q (q (q (w 0x6a4100898115e9 0x2140308108810b 0x3c010802f0c26 0x256326864680c3) (w 0x2ae007802f0392 0x2ee2238d8d1bb1 0x18601080610155 0x20640480811015)) (q (w 0x223444b8223111d 0x19bc1c0865e8157 0x1a2c430812702ae 0x3c43180ab0812) (w 0x72443180810392 0x84007802f00c2 0x1c5413f859a8103 0x15c10f85b30b62))) (q (q (w 0xbc04081eb1ab6 0x184091800f0042 0x186055889080af 0xbc0e480570129) (w 0x216a02bc00f0042 0x2ba040c11302c2 0x4ec17f81150476 0x2ac04087fe8157)) (q (w 0xbc204868b00ae 0x2ea040c021001e 0x1ec0248413010a 0x184c1b980050106) (w 0x6a414e82b90242 0x21a2042c00f005e 0x2f0423380ed0baa 0x20545f085010892)))) (q (q (q (w 0x31442d40ab8aae 0x58c05587ff1056 0x219c040808503fe 0x84007802f00ae) (w 0xbe03588588043 0x86171802111ce 0x1bb202bc28501e5 0x8601087ff0c06)) (q (w 0x1ae1bf8df31749 0x10ec31686290135 0xa2c01988148103 0x2f043168be08067) (w 0x219a019c0330a02 0x1fc01040138026 0x216142813080ff 0x5940b3805301a5))) (q (q (w 0xf5c04240ab8492 0x41c14a823b0116 0x18ac36e80ab0eaa 0x3c0bb882b05be) (w 0x145401b824910b2 0x8407d807f002e 0x10b40228130802f 0x4f408c81eb0172)) (q (w 0xf34329833b0202 0x740b887550162 0x3c37082af0036 0x1fc010824910b2) (w 0x26dc0044017802e 0x6e0b8814d0806 0x1f3443382850831 0xde20489bd10b2))))))))) (q (q (q (q (q (q (q (w 0x20ac00b82490036 0x4fa00dc021001e 0x8400781710806 0x20ac1248036808b) (w 0x8400b801b008a 0x1d6c01e8c7c802f 0x10c08e8247048a 0x25ec2b880351c4e)) (q (w 0x33c00b8021001e 0x3ec05881888037 0x84172897b0036 0x52c141401b802e) (w 0x12c41b381d7063e 0x93433083f3079a 0x128c71380c1039e 0x5cc3708621003a))) (q (q (w 0x7600b8021001e 0xd60108177001d 0xde1248ca7042d 0x2ca01ec01d1c79) (w 0x29410f85b30c5a 0x1c940418ca107e2 0x9240708e27029e 0xdc526800f002e)) (q (w 0x7400d8021006a 0x9240734035807a 0x8400d8035003a 0xf7c05c8130803b) (w 0x4f408c803300c2 0x389c0b8833b0392 0x216406683cd0ca6 0x3ec07e800f0492)))) (q (q (q (w 0x7400b801b0042 0xd6078827a8067 0x6c00e80fb0066 0x21a200dc0210492) (w 0x215c42d87e50096 0x6c713401d90c2 0x11841554017802e 0x28c17381850332)) (q (w 0x6e0678111023e 0x61403981d301d5 0x6c43da82e70266 0x7d40ba80668043) (w 0x6c15885130042 0xb1410a8111041e 0x181412c8cb706e2 0x540348d830a2e))) (q (q (w 0x6e0678017001e 0x8f4162851712fd 0x3c00a82cf048e 0x22010c0cf002e) (w 0x3c00a80f701ca 0x360a00ac021002e 0x5c00a81890a2e 0x1a5200ac0210036)) (q (w 0x4ec260866107e2 0x27c42cc820305fe 0x4841608611001e 0x360c16c8031058a) (w 0x5c3028015002e 0x8617f813a8037 0x1a2c3ff83ed09cd 0x80c00d86390812))))) (q (q (q (q (w 0xbfc09d801705b2 0x360c00a82d90406 0x6e00b8605002e 0x198405182eb0091) (w 0x159410f85b08067 0x27c4160803303d6 0x80c16286110242 0x3c00b82d90062)) (q (w 0xde30880168067 0xdc0238715056d 0x356c00b82d9024a 0x10e0ec8120807b) (w 0x144c2ab85b307fe 0xce00b8033007a 0x6c0198605002d 0x1b3c2e3401b802a))) (q (q (w 0x12742808b6d0ca2 0x494526800f0982 0x5c0108202807b 0x6c28a805d007a) (w 0x1c946c14045802a 0x5c0928045000a 0x11600a801b006e 0x4ac2ff803b0e49)) (q (w 0xdc022823d0242 0xee00b80150036 0x6c00b80951b05 0x1160e4803b002a) (w 0x117a023c19f0011 0xec090823b0c22 0x11411e82e91466 0x10a01dc015002e)))) (q (q (q (w 0x181401d4027804e 0xf42da403b802e 0x360c3238acb007b 0x72400a801b002e) (w 0x6140a582aa8087 0x4ac07c821d02c6 0xdc526872500fa 0x49409180171b06)) (q (w 0x2b2c0e480430b6a 0x5c01d8d830c8e 0x36a01bc0150036 0x954089812118fe) (w 0x554246802c8087 0x218442b885b06ea 0x1024389868b10be 0x10c3ff86471596))) (q (q (w 0x6c01b8513004e 0x3c01d8d83002a 0x5600b8605002e 0x5200dc05710cd) (w 0x6c6c1401585c6 0x236c0928a630946 0x92400b804d0c8e 0xb60908027802a)) (q (w 0x85c15182970035 0x9c11e802d058a 0x134050864711b6 0x6e00a8249002e) (w 0x360c16c82db0039 0x40409e8a630582 0x3ec07880cf0246 0x3f40878047020a)))))) (q (q (q (q (q (w 0x7600b80150036 0x9e08780fd00b1 0x3ec12482d90965 0x14c043402d81fa) (w 0x43c023801d027e 0x5400b801b01fa 0x87c01e8a3a8037 0x298c160816b0432)) (q (w 0x360c0e48123024a 0xcc3238acb0142 0x5400b804d0036 0x94162401d8242) (w 0x5c050801d0112 0xd200dc01b002a 0x3ec1248027005a 0x3c6c180150036))) (q (q (w 0x3e00b8605002e 0x56007860d005d 0x1b1200bc0210225 0x6e1b68497128e) (w 0x76434809310b5 0x56007860f0029 0x6aa010c601001d 0x3c091802581fe)) (q (w 0xe7c0894027802a 0x14c4113402d8dc2 0xa9415882430412 0x54013824902b6) (w 0x56c1528017001e 0x3c00a80270492 0x9200bc00f0356 0x5400780170306)))) (q (q (q (w 0x48c12d8008802f 0x5408780fd001e 0x3c00b8025004f 0x5e0078601002a) (w 0x9641580b90531 0xbe12481e102b5 0x44c17f81390495 0xb40178071054a)) (q (w 0x9240ad812310ce 0x3c0ad80270042 0x6ac00b80150492 0x3e007860f001e) (w 0x217a00ac47101d5 0x14cc42f401787fa 0x2b2013c00f0043 0x19b429e82990686))) (q (q (w 0x21843a581910446 0x1902016c85f10d2 0x4132868f0032 0x44336400180de) (w 0x139c01480010326 0x1ea4204868b01be 0x8141748a330b7e 0x461be82428003)) (q (w 0x145c00782131489 0x1ffc33d80268033 0xb545fc402f9056 0x6c2784033912e) (w 0x27c054802a8037 0x216429a828502a2 0x1c4c42f885710ce 0x433b402b8812))))) (q (q (q (q (w 0xd605182248003 0x14ba01bc605005d 0x72442c84f11282 0x1cd4522861106da) (w 0x24201dc857001e 0x28dc11d89af0bb6 0xf0c001800b032a 0x2162005c867001a)) (q (w 0x215c07484c10036 0x72406e81128037 0x217400d814910b6 0x3c403281b90016) (w 0x5441a680290e26 0x21840d784090656 0x3c28b88690076 0xaa005c85f10ae))) (q (q (w 0x200dc5590c22 0x176400d8861035e 0xa1c42f88670016 0x7140078e3d005e) (w 0xc04e4001806e 0x600087fe8017 0x8c200dc66f0fc9 0xc400482c501ee)) (q (w 0xb141184029801e 0xee00780310057 0x50c02886391255 0x6c400d403d88fe) (w 0x21741ef810b0f9a 0x26f4433885910b6 0xf4308801b8812 0xf601f85171216)))) (q (q (q (w 0xf4014890b0035 0x401b81c50c22 0xbc000803f005e 0x22540de88bc8053) (w 0xbb401d403d9142 0xef2021c4090d16 0x234007838900b6 0x3400d404597a2)) (q (w 0x145c3088045011a 0xbc0008037038a 0x116308802e8037 0x44a023c08d05e5) (w 0x135c14f818d051a 0x14041068af706ae 0x32cc2d985ab0666 0x11c6ad871506c2))) (q (q (w 0x6c022808d0086 0xbc0078029038a 0x63ff80370002 0x6e0e4823b0241) (w 0x28f2014c2130539 0x7ca017c00f00be 0x8c414e825d0306 0x24064816a806f)) (q (w 0x4133800f00be 0x3c01782308087 0x11441f08318808b 0x10244de80b90f9a) (w 0x8a023c82b10ba 0x8e42e885b1c8e 0x126003805f0369 0x3a025c52d001d))))))) (q (q (q (q (q (q (w 0x17c0b540298052 0x14600380c9009b 0x144024804710b1 0x14600780010052) (w 0x14e00082670011 0x14402bc0050051 0x5ea02cc61100a3 0x245ff84db0092)) (q (w 0x183c1e54049801e 0x12400285ff06da 0x14400080590252 0x1c3474f84e48093) (w 0x16e4e084b480b3 0x21ec443825f1111 0x10243a0805b00b2 0x15642cf80490c22))) (q (q (w 0x14466380010c0a 0x183c2a1404990ba 0x12413080510016 0x29c450400b801e) (w 0x1814006886f00b3 0xf12006c60f0c22 0x1641748a330792 0xba451983c50c0a)) (q (w 0xc118823b0c22 0x2c007860f001a 0x3aa005c0510092 0xc7c0db847b0296) (w 0x51c0bd81fb09c2 0xfc403b8165144e 0xe246e381e707ea 0x8ca006c8b100f2)))) (q (q (q (w 0xec4007829b06c6 0x21a2024ccc70016 0x2174433885b04be 0x15642cf860300a3) (w 0x331c0058053001a 0x11a02cc0490002 0x11e42c8001016e 0x21a423680d10341)) (q (w 0x11c0b2885d10b6 0x216402485590762 0x331c0058053001a 0x152006c0590002) (w 0x2c000800d039a 0x11e26c800e801b 0x1260078c810329 0x12400388c30539))) (q (q (w 0x25a024c00d0016 0x69c309405988f2 0x9e40bd83b700b2 0x331c1d881f918e2) (w 0x11c40bd40598002 0x301c164809b054e 0xec404b862d0c52 0x17408d861280bb)) (q (w 0x594004817900b2 0x3c024899702d6 0x331c00583b10002 0x3402388590a32) (w 0xc464082308093 0x32ac5914031801e 0x1ec118405992de 0x3c3008059000e))))) (q (q (q (q (w 0x3466380470092 0x43202ec0010016 0x34018805d0762 0x17e02388590016) (w 0x12402f851b00b1 0x2c0068cc7008e 0x175401e40598002 0x16405b87db01da)) (q (w 0x264018805d0066 0x1d044de800b0002 0x3402388590812 0x540bd40318092) (w 0x1b45f084c70c5e 0xb4424040158c02 0x2e342a5879301de 0x19d400a80af17c2))) (q (q (w 0x23c03a8279049a 0xdc11881790476 0x11c0068cc7001e 0xc40b289970092) (w 0x8200ac0010016 0x46a018c00f0c02 0x5401880210762 0x2c007804710b2)) (q (w 0xc0028036802b 0xe007800d002a 0x406385e70011 0x561098120801b) (w 0x344cb8021858a 0x2006c001001e 0x104129403194c6 0x4018804f077a)))) (q (q (q (w 0xaa018c0030016 0x3c0068031132e 0x168c00580030002 0xe000800b0006) (w 0x180c306801900a1 0x331c00180fb0b3e 0x2162005c5590002 0x3c4005800d8046)) (q (w 0x400180fb020a 0x216c3a688608017 0x1024398885d10ae 0x3ec08280f10016) (w 0xa005c0010006 0x43758001027e 0x3c4006400b8016 0x400180fb020a))) (q (q (w 0xe414e40038016 0x3f41098c5c8017 0x2e0058036801b 0x5200cc6110085) (w 0x4a400ac00f005e 0x219a00cc0010032 0x99c00a40238496 0x16c71e40158002)) (q (w 0xbfc30280228057 0x4015800904e2 0x1c063804c8047 0x6400a8023005f) (w 0x219a00cc001001e 0x30c1294023826a 0xb0c00a8d790012 0xc000801902de)))))) (q (q (q (q (q (w 0x442c68c7c802b 0xae409082430ada 0x4e05c80128023 0x9200cc0031d06) (w 0x217c0c883270036 0x1b7400c86011056 0x3c204862b137a 0x1c54141401990b2)) (q (w 0x8b430986850296 0x20c15d86a702ca 0x22c41c48dc700f2 0x6e02980030002) (w 0x10244de86010025 0x440e48016804b 0x6400d80250a2e 0x14c0258859001e))) (q (q (w 0x18c4334011802a 0x1f3443480b910b6 0x1bcc0e8885901da 0x440b782bd02e6) (w 0x4001801500a6 0x442f380208023 0x46000800f002a 0x401480070089)) (q (w 0xdb42ff40158022 0x184430783cb01ce 0x540178011002a 0x2200ac001001e) (w 0x5402580d3132e 0x180422f40178002 0x8ec00cc2e91466 0x5e43308007032a)))) (q (q (q (w 0x216420489bd0026 0xc00781790cc2 0x4e02380170022 0x1804035802d10c5) (w 0x28b431586dd001e 0x6e415800305d2 0x6c00c823b0461 0x2164003800f0172)) (q (w 0x440098017002a 0x8c3e64007808e 0x216400380139056 0x23fc32a4007808e) (w 0x244cb804f0132 0x216420489bd0076 0x5400386110c0a 0x3662004c0110002))) (q (q (w 0x540038009028a 0x15c003c0010022 0xdb42ff885a8013 0x26f467283cb122a) (w 0x219c204860f08a6 0x18443e6885710b2 0x18140658055000a 0x1600080070012)) (q (w 0x59405e80530015 0x11ac0b88167029a 0x1400780010006 0x1e000813f000b) (w 0x180428b80fb0019 0x260008005001e 0x20ac00981e301c5 0x24006c00f0017))))) (q (q (q (q (w 0x400280fb0056 0x4e00e87e48023 0x5642c84090e62 0x24008800b0c22) (w 0x3ec08280f1001e 0x9ea004c001000a 0x3ec00480118a5a 0x3c00280f10002)) (q (w 0x3c4008800e8013 0xe9c284401181f6 0xc000800902e2 0x1cc400980b48013) (w 0x3c400780090812 0x400280fb020a 0x2600080050022 0x133c2f9817d0471))) (q (q (w 0x574200813f083e 0x302c3008603040e 0x1407d810f020a 0x4600080090006) (w 0x4409f803f0015 0x40048005001e 0x18c431681c68023 0xefc2808185003e)) (q (w 0x35844b18b470282 0x57407e80351bfa 0xc0048c0b027e 0x400280fb0022) (w 0x20404b4011801e 0x4400483b10006 0xfc003400d801a 0x36004800d0023)))) (q (q (w 0x41407886030029 0x34000800501f6 0x3c008800a800b 0x1a002c0050012) (w 0xc0028171122e 0x360c000c0010012 0x9c00081aa8007 0x6)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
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
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h6 h7 h8 h16 h24 h32 h55 h59 h61 h95 h96 h123 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2551980 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3969,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R (R Z1100 u6 6) u24 24),(R Z2116 u97 97),(R u127 (R u123 Z3049 123) 127)⟩,⟨⟨(R u65 Z450 65),Z4119,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1331 82),Z2283,Z3327⟩,⟨Z630,Z1506,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3644⟩,⟨(R u82 Z907 82),Z1880,Z2768,Z3833⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4029,(R Z139 u68 68),(R Z139 u68 68)⟩,Z1161,Z2170,(R Z3093 u59 59)⟩,⟨⟨Z520,Z4139,Z520,Z520⟩,(R u123 Z1377 123),Z2329,Z3463⟩,⟨Z654,(R u63 Z1566 63),Z2604,Z3719⟩,⟨Z961,(R u40 (R u34 Z1916 34) 40),Z2870,Z3863⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4050 u32 32) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1242,Z2211,(R Z3199 u61 61)⟩,⟨Z545,Z1423,Z2358,Z3536⟩,⟨Z700,Z1765,Z2665,Z3762⟩,⟨(R u82 Z1007 82),(R (R Z2010 u111 111) u119 119),(R (R Z2935 u59 59) u61 61),Z3886⟩⟩,⟨⟨⟨Z406,(R (R Z4074 u32 32) u96 96),Z406,Z406⟩,Z1288,Z2253,(R u63 Z3246 63)⟩,⟨Z603,(R Z1469 u61 61),Z2381,Z3589⟩,⟨Z761,(R Z1796 u97 97),(R (R Z2722 u55 55) u61 61),Z3801⟩,⟨Z1053,Z2077,Z2972,Z3944⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3975,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1113 82),(R u34 Z2131 34),(R u127 (R u123 Z3056 123) 127)⟩,⟨⟨Z460,Z4123,Z460,Z460⟩,Z1344,(R Z2300 u61 61),Z3335⟩,⟨Z634,Z1510,(R (R (R Z2486 u104 104) u111 111) u128 128),Z3665⟩,⟨Z922,Z1892,Z2781,Z3840⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4034,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1179 u95 95) u119 119),Z2179,(R u123 Z3100 123)⟩,⟨⟨Z525,Z4155,Z525,Z525⟩,(R u123 Z1387 123),Z2333,Z3488⟩,⟨Z659,(R u63 Z1572 63),(R (R Z2620 u55 55) u59 59),Z3733⟩,⟨(R Z965 u81 81),(R u98 Z1937 98),Z2898,Z3873⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z4056,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,Z1254,Z2223,Z3220⟩,⟨Z551,Z1430,Z2363,Z3542⟩,⟨Z716,Z1777,Z2679,Z3773⟩,⟨Z1023,(R u40 (R u8 Z2020 8) 40),(R u123 Z2942 123),Z3923⟩⟩,⟨⟨⟨(R u1 Z421 1),(R (R Z4078 u32 32) u96 96),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1299 18),Z2257,(R u63 Z3267 63)⟩,⟨Z614,(R Z1473 u61 61),(R u63 Z2392 63),Z3595⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1839 98),Z2736,Z3808⟩,⟨Z1064,(R Z2089 u33 33),(R Z2991 u50 50),Z3950⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3979,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1126,(R u98 Z2148 98),(R u127 (R u123 Z3063 123) 127)⟩,⟨⟨(R Z506 u66 66),Z4129,(R Z506 u66 66),(R Z506 u66 66)⟩,Z1358,Z2309,Z3427⟩,⟨Z645,Z1534,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3684⟩,⟨Z935,(R Z1899 u97 97),Z2788,Z3847⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4040,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1215,(R Z2195 u59 59),(R u123 Z3107 123)⟩,⟨⟨Z531,Z4159,Z531,Z531⟩,Z1398,Z2341,Z3495⟩,⟨Z665,(R (R (R u34 (R (R Z1729 u2 2) u33 33) 34) u36 36) u50 50),(R u123 Z2635 123),Z3739⟩,⟨Z970,Z1958,(R (R (R Z2909 u104 104) u119 119) u128 128),Z3877⟩⟩,⟨⟨⟨Z342,Z4062,Z342,Z342⟩,Z1267,Z2230,(R (R Z3224 u125 125) u128 128)⟩,⟨Z560,(R Z1442 u96 96),Z2368,Z3561⟩,⟨(R (R Z746 u7 7) u16 16),Z1781,Z2692,Z3789⟩,⟨Z1037,(R u40 (R u8 Z2027 8) 40),(R u123 Z2954 123),Z3929⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4108,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u18 Z1308 18),Z2265,Z3317⟩,⟨Z618,Z1490,(R u63 Z2399 63),Z3613⟩,⟨Z810,Z1860,(R (R Z2752 u119 119) u125 125),Z3816⟩,⟨(R Z1071 u81 81),Z2097,Z3001,Z3956⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4022,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R (R Z1154 u7 7) u24 24) u55 55),(R u98 Z2158 98),Z3086⟩,⟨⟨Z512,Z4135,Z512,Z512⟩,(R Z1367 u59 59),(R Z2324 u111 111),Z3452⟩,⟨Z650,Z1546,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3704⟩,⟨Z948,(R Z1904 u97 97),(R Z2802 u114 114),Z3858⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4046,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1234 u72 72) u96 96),(R u123 Z2204 123),Z3177⟩,⟨⟨Z541,Z4163,Z541,Z541⟩,Z1410,Z2351,Z3519⟩,⟨Z671,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2647,Z3756⟩,⟨(R u18 (R u4 Z986 4) 18),(R (R (R Z2005 u104 104) u111 111) u119 119),Z2922,Z3882⟩⟩,⟨⟨⟨Z346,(R (R Z4068 u32 32) u96 96),Z346,Z346⟩,Z1280,Z2239,(R Z3228 u125 125)⟩,⟨Z569,Z1447,Z2374,Z3577⟩,⟨(R Z750 u7 7),Z1792,Z2700,Z3794⟩,⟨(R Z1044 u17 17),Z2065,Z2966,Z3935⟩⟩,⟨⟨⟨(R u65 Z443 65),Z4113,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1323 82),Z2269,Z3321⟩,⟨Z625,(R (R Z1497 u95 95) u125 125),(R u40 Z2437 40),Z3635⟩,⟨(R (R Z828 u72 72) u96 96),Z1868,Z2757,Z3827⟩,⟨Z1076,(R Z2111 u97 97),(R Z3015 u114 114),Z3963⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3970,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1103 82),Z2117,(R u127 (R u123 Z3050 123) 127)⟩,⟨⟨(R u65 Z452 65),Z4120,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1332 82),Z2294,Z3328⟩,⟨Z631,Z1507,(R (R Z2483 u104 104) u111 111),Z3647⟩,⟨(R u82 Z910 82),Z1881,(R Z2774 u50 50),Z3835⟩⟩,⟨⟨⟨(R u8 (R u4 Z146 4) 8),Z4031,(R u8 (R u4 Z146 4) 8),(R u8 (R u4 Z146 4) 8)⟩,Z1167,Z2171,(R Z3094 u59 59)⟩,⟨⟨Z521,Z4140,Z521,Z521⟩,Z1381,Z2330,Z3464⟩,⟨Z656,(R u63 Z1568 63),(R (R Z2615 u55 55) u59 59),Z3721⟩,⟨Z962,(R u40 (R u34 Z1917 34) 40),(R u40 Z2871 40),Z3864⟩⟩,⟨⟨⟨Z244,Z4053,Z244,Z244⟩,Z1247,(R u123 Z2212 123),(R Z3200 u61 61)⟩,⟨Z546,Z1424,Z2359,Z3538⟩,⟨Z701,Z1766,(R (R Z2670 u36 36) u50 50),Z3763⟩,⟨(R u82 Z1009 82),(R u40 Z2013 40),(R (R Z2938 u59 59) u61 61),Z3918⟩⟩,⟨⟨⟨(R u1 Z414 1),(R (R Z4075 u32 32) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u18 Z1290 18),Z2254,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63)⟩,⟨Z610,(R Z1470 u61 61),(R u63 Z2385 63),Z3591⟩,⟨(R Z771 u95 95),(R Z1798 u97 97),(R (R Z2724 u55 55) u61 61),Z3803⟩,⟨Z1057,Z2080,Z2977,Z3945⟩⟩⟩,⟨⟨⟨⟨Z88,Z3976,Z88,Z88⟩,(R u82 Z1114 82),(R u34 Z2134 34),(R u127 (R u123 Z3057 123) 127)⟩,⟨⟨Z472,Z4124,Z472,Z472⟩,Z1346,(R Z2301 u61 61),Z3337⟩,⟨Z637,(R Z1522 u32 32),(R (R Z2487 u104 104) u128 128),Z3670⟩,⟨Z924,Z1893,Z2782,Z3842⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z4035 u32 32) u96 96),(R u1 Z212 1),(R u1 Z212 1)⟩,(R (R Z1180 u95 95) u119 119),Z2185,(R u123 Z3101 123)⟩,⟨⟨Z528,Z4156,Z528,Z528⟩,(R Z1388 u95 95),Z2335,Z3489⟩,⟨Z660,(R u63 Z1573 63),(R u123 Z2629 123),Z3735⟩,⟨(R Z966 u81 81),(R u98 Z1938 98),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3874⟩⟩,⟨⟨⟨(R (R Z299 u66 66) u72 72),Z4059,(R (R Z299 u66 66) u72 72),(R (R Z299 u66 66) u72 72)⟩,(R Z1256 u17 17),Z2224,Z3221⟩,⟨Z555,Z1436,Z2364,Z3543⟩,⟨Z722,Z1778,Z2680,Z3784⟩,⟨Z1025,(R u40 (R u8 Z2021 8) 40),Z2947,Z3924⟩⟩,⟨⟨⟨(R u1 Z423 1),Z4103,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1302 18),Z2258,(R u63 Z3269 63)⟩,⟨(R Z615 u68 68),Z1478,(R u63 Z2394 63),Z3596⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z1850 u68 68) u104 104),(R (R Z2747 u119 119) u125 125),Z3809⟩,⟨Z1065,Z2091,Z2992,Z3951⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3980,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1129,(R u98 Z2151 98),(R u123 Z3068 123)⟩,⟨⟨(R Z509 u66 66),Z4130,(R Z509 u66 66),(R Z509 u66 66)⟩,(R Z1363 u59 59),Z2311,Z3432⟩,⟨Z646,Z1535,Z2525,Z3686⟩,⟨Z936,(R Z1900 u97 97),Z2793,Z3848⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4041,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1229 u72 72) u96 96),(R Z2196 u59 59),Z3111⟩,⟨⟨Z532,Z4160,Z532,Z532⟩,Z1402,Z2343,Z3496⟩,⟨Z666,(R u98 Z1735 98),Z2636,Z3741⟩,⟨(R u18 Z972 18),(R u40 Z1959 40),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3879⟩⟩,⟨⟨⟨Z343,Z4063,Z343,Z343⟩,Z1268,Z2233,(R (R Z3225 u125 125) u128 128)⟩,⟨Z562,(R Z1443 u96 96),Z2369,Z3572⟩,⟨(R Z747 u16 16),Z1789,Z2693,Z3791⟩,⟨Z1038,(R u40 (R u8 Z2031 8) 40),Z2958,Z3930⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4109,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1316 82),Z2266,Z3318⟩,⟨Z621,(R Z1494 u95 95),(R u63 Z2401 63),Z3620⟩,⟨Z816,Z1862,Z2753,Z3817⟩,⟨(R Z1072 u81 81),Z2102,Z3003,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4023,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1155 u7 7) u55 55),(R u98 Z2160 98),Z3087⟩,⟨⟨Z515,Z4136,Z515,Z515⟩,Z1369,(R (R Z2325 u111 111) u125 125),Z3458⟩,⟨Z651,(R Z1547 u96 96),Z2594,Z3707⟩,⟨Z949,Z1905,(R Z2804 u114 114),Z3859⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4047,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1235,Z2205,Z3194⟩,⟨⟨Z542,Z4166,Z542,Z542⟩,Z1414,Z2354,Z3521⟩,⟨(R (R Z693 u6 6) u16 16),Z1746,Z2652,Z3758⟩,⟨(R u82 Z997 82),(R (R Z2006 u104 104) u111 111),Z2932,Z3883⟩⟩,⟨⟨⟨(R Z347 u72 72),(R (R Z4069 u32 32) u96 96),(R Z347 u72 72),(R Z347 u72 72)⟩,(R Z1283 u81 81),Z2242,(R Z3229 u128 128)⟩,⟨Z575,Z1453,Z2375,Z3578⟩,⟨Z751,(R Z1793 u97 97),Z2706,Z3797⟩,⟨(R Z1046 u17 17),Z2067,Z2968,Z3938⟩⟩,⟨⟨⟨(R u65 Z446 65),Z4114,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1325 82),Z2270,Z3323⟩,⟨Z626,(R Z1498 u125 125),(R u40 Z2452 40),Z3639⟩,⟨(R (R Z829 u72 72) u96 96),Z1872,Z2761,Z3828⟩,⟨(R u18 Z1081 18),(R Z2112 u97 97),(R Z3016 u114 114),Z3964⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3971,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1107 82),(R u34 Z2122 34),(R u127 (R u123 Z3051 123) 127)⟩,⟨⟨Z455,Z4121,Z455,Z455⟩,(R u82 Z1334 82),(R Z2297 u61 61),Z3331⟩,⟨Z632,Z1508,(R (R Z2484 u111 111) u128 128),Z3651⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1886,(R Z2776 u50 50),Z3837⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z4032,(R u8 (R u4 Z158 4) 8),(R u8 (R u4 Z158 4) 8)⟩,(R Z1176 u95 95),Z2172,(R Z3096 u59 59)⟩,⟨⟨Z522,Z4153,Z522,Z522⟩,(R u123 Z1382 123),Z2331,Z3465⟩,⟨Z657,(R u63 Z1569 63),(R (R Z2616 u55 55) u59 59),Z3722⟩,⟨Z963,(R u34 Z1922 34),(R u40 Z2873 40),Z3866⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u72 72),Z4054,(R (R Z294 u66 66) u72 72),(R (R Z294 u66 66) u72 72)⟩,Z1248,(R u123 Z2216 123),(R Z3201 u61 61)⟩,⟨Z547,Z1428,Z2361,Z3539⟩,⟨Z710,(R (R Z1768 u33 33) u36 36),(R (R Z2673 u36 36) u50 50),Z3764⟩,⟨(R u82 Z1011 82),(R u40 (R u8 Z2015 8) 40),(R u123 Z2940 123),Z3919⟩⟩,⟨⟨⟨(R u1 Z417 1),(R (R Z4076 u32 32) u96 96),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1293 18),Z2255,(R u63 Z3265 63)⟩,⟨(R Z612 u68 68),(R Z1471 u61 61),(R u63 Z2388 63),Z3593⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1827 98),(R (R Z2726 u55 55) u61 61),Z3805⟩,⟨Z1058,Z2083,Z2978,(R (R Z3946 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3977,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R u82 Z1115 82),Z2140,(R u127 (R u123 Z3061 123) 127)⟩,⟨⟨Z488,Z4127,Z488,Z488⟩,Z1352,(R Z2302 u61 61),Z3339⟩,⟨Z638,Z1532,Z2488,Z3682⟩,⟨Z926,Z1894,Z2783,Z3843⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4038,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1181 u95 95) u119 119),(R Z2191 u59 59),(R u123 Z3105 123)⟩,⟨⟨Z529,Z4157,Z529,Z529⟩,Z1394,Z2337,Z3491⟩,⟨Z663,(R Z1574 u32 32),Z2630,Z3737⟩,⟨(R Z967 u81 81),(R u98 Z1948 98),(R (R Z2907 u119 119) u128 128),Z3875⟩⟩,⟨⟨⟨Z340,Z4060,Z340,Z340⟩,Z1262,Z2226,Z3222⟩,⟨Z556,Z1440,Z2365,Z3559⟩,⟨Z724,Z1779,Z2690,Z3786⟩,⟨Z1027,(R u40 Z2025 40),(R u123 Z2952 123),(R (R Z3925 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z424 1),Z4104,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1303 18),Z2261,(R u63 Z3270 63)⟩,⟨(R Z616 u68 68),Z1479,(R u63 Z2396 63),Z3601⟩,⟨Z804,Z1852,(R (R Z2748 u119 119) u125 125),Z3810⟩,⟨Z1069,Z2094,Z2997,Z3952⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4018,(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z1151 u24 24) u55 55),(R u98 Z2154 98),Z3071⟩,⟨⟨(R Z510 u66 66),Z4131,(R Z510 u66 66),(R Z510 u66 66)⟩,(R Z1364 u59 59),Z2320,Z3439⟩,⟨Z647,Z1536,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3690⟩,⟨Z937,(R Z1901 u97 97),Z2794,Z3849⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4044,(R u65 Z227 65),(R u65 Z227 65)⟩,(R (R Z1232 u72 72) u96 96),Z2198,Z3112⟩,⟨⟨Z534,Z4161,Z534,Z534⟩,Z1403,Z2345,Z3505⟩,⟨Z669,(R u98 Z1736 98),(R u123 Z2640 123),Z3745⟩,⟨(R u18 Z974 18),(R (R Z1984 u7 7) u55 55),Z2912,Z3880⟩⟩,⟨⟨⟨Z344,Z4064,Z344,Z344⟩,Z1273,Z2235,(R (R Z3226 u125 125) u128 128)⟩,⟨Z564,(R Z1445 u96 96),Z2370,Z3574⟩,⟨(R (R Z748 u7 7) u16 16),Z1790,(R Z2696 u114 114),Z3792⟩,⟨Z1039,(R u40 (R Z2032 u36 36) 40),(R Z2963 u125 125),Z3931⟩⟩,⟨⟨⟨(R u65 Z440 65),Z4111,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1319 82),Z2267,Z3319⟩,⟨Z622,(R (R Z1495 u95 95) u125 125),(R u63 Z2402 63),Z3632⟩,⟨(R (R Z824 u72 72) u96 96),Z1866,Z2755,Z3823⟩,⟨(R Z1074 u81 81),Z2103,Z3004,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z4024,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1156,(R u98 Z2161 98),Z3088⟩,⟨⟨Z518,Z4137,Z518,Z518⟩,(R u123 Z1371 123),(R (R Z2326 u111 111) u125 125),Z3460⟩,⟨Z652,(R Z1548 u96 96),Z2597,Z3716⟩,⟨Z950,(R u40 (R u34 Z1906 34) 40),(R Z2805 u114 114),Z3860⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4048,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1236,(R u123 Z2206 123),Z3196⟩,⟨⟨Z543,Z4167,Z543,Z543⟩,(R Z1415 u32 32),Z2356,Z3524⟩,⟨(R (R Z695 u6 6) u16 16),Z1763,Z2654,Z3759⟩,⟨(R u82 Z998 82),(R (R (R Z2008 u104 104) u111 111) u119 119),(R (R Z2933 u59 59) u61 61),Z3884⟩⟩,⟨⟨⟨(R Z348 u72 72),(R (R Z4070 u32 32) u96 96),(R Z348 u72 72),(R Z348 u72 72)⟩,(R Z1285 u81 81),Z2250,(R u63 Z3235 63)⟩,⟨(R Z588 u16 16),Z1455,Z2377,Z3579⟩,⟨Z752,(R Z1794 u97 97),Z2710,Z3799⟩,⟨Z1051,Z2070,Z2969,Z3939⟩⟩,⟨⟨⟨(R u65 Z447 65),Z4115,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u82 Z1328 82),Z2273,Z3324⟩,⟨Z627,(R (R Z1499 u95 95) u125 125),(R Z2458 u16 16),Z3641⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z1875 u33 33),Z2762,Z3829⟩,⟨(R u18 Z1083 18),(R Z2114 u97 97),(R Z3017 u114 114),Z3965⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3972,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1109 82),(R u34 Z2125 34),(R u127 (R u123 Z3055 123) 127)⟩,⟨⟨Z459,Z4122,Z459,Z459⟩,Z1341,(R Z2299 u61 61),Z3333⟩,⟨Z633,Z1509,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3661⟩,⟨Z917,Z1887,(R Z2779 u50 50),Z3839⟩⟩,⟨⟨⟨Z194,Z4033,Z194,Z194⟩,(R (R Z1177 u95 95) u119 119),Z2174,(R u123 Z3099 123)⟩,⟨⟨Z524,Z4154,Z524,Z524⟩,(R u123 Z1383 123),Z2332,Z3467⟩,⟨Z658,(R u63 Z1571 63),(R (R Z2619 u55 55) u59 59),Z3724⟩,⟨(R Z964 u81 81),(R u98 Z1936 98),(R (R Z2881 u24 24) u55 55),Z3868⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),Z4055,(R (R Z295 u66 66) u72 72),(R (R Z295 u66 66) u72 72)⟩,Z1251,(R Z2218 u111 111),(R Z3202 u61 61)⟩,⟨Z550,Z1429,Z2362,Z3540⟩,⟨Z713,(R (R Z1769 u33 33) u36 36),Z2678,Z3765⟩,⟨(R Z1021 u68 68),(R u40 Z2019 40),(R u123 Z2941 123),Z3922⟩⟩,⟨⟨⟨(R u1 Z420 1),(R (R Z4077 u32 32) u96 96),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1297 18),Z2256,(R u63 Z3266 63)⟩,⟨(R Z613 u68 68),(R Z1472 u61 61),(R u63 Z2390 63),Z3594⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1828 98),Z2732,Z3806⟩,⟨Z1063,(R Z2086 u33 33),(R Z2989 u50 50),Z3949⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3978,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1120 82),(R u98 Z2145 98),(R u127 (R u123 Z3062 123) 127)⟩,⟨⟨Z497,Z4128,Z497,Z497⟩,Z1355,Z2307,Z3341⟩,⟨Z640,Z1533,Z2499,Z3683⟩,⟨Z934,Z1898,Z2787,Z3845⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4039,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1212,(R Z2193 u59 59),(R u123 Z3106 123)⟩,⟨⟨Z530,Z4158,Z530,Z530⟩,Z1397,Z2339,Z3493⟩,⟨Z664,(R u34 Z1723 34),(R u123 Z2634 123),Z3738⟩,⟨(R Z969 u81 81),(R Z1955 u104 104),(R (R Z2908 u104 104) u119 119),Z3876⟩⟩,⟨⟨⟨Z341,Z4061,Z341,Z341⟩,Z1264,Z2229,Z3223⟩,⟨Z557,(R Z1441 u96 96),Z2367,Z3560⟩,⟨Z736,Z1780,Z2691,Z3787⟩,⟨Z1032,(R u40 (R u8 Z2026 8) 40),(R u123 Z2953 123),Z3928⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4105,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1306 18),Z2262,(R u63 Z3272 63)⟩,⟨(R Z617 u68 68),Z1481,(R u63 Z2398 63),Z3608⟩,⟨Z807,Z1854,(R (R Z2750 u119 119) u125 125),Z3813⟩,⟨(R Z1070 u81 81),Z2096,Z2998,Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),(R (R Z4019 u32 32) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R (R Z1153 u7 7) u24 24) u55 55),(R u98 Z2157 98),Z3085⟩,⟨⟨(R Z511 u66 66),Z4132,(R Z511 u66 66),(R Z511 u66 66)⟩,(R Z1366 u59 59),(R (R Z2323 u111 111) u125 125),Z3441⟩,⟨Z648,Z1545,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3697⟩,⟨(R Z940 u17 17),(R Z1903 u97 97),Z2799,Z3854⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4045,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1233 u72 72) u96 96),(R u123 Z2199 123),(R Z3123 u128 128)⟩,⟨⟨Z539,Z4162,Z539,Z539⟩,Z1404,Z2349,Z3517⟩,⟨Z670,(R u98 Z1739 98),(R Z2643 u119 119),Z3747⟩,⟨(R u18 Z985 18),Z1997,Z2921,Z3881⟩⟩,⟨⟨⟨Z345,(R (R Z4067 u32 32) u96 96),Z345,Z345⟩,Z1274,Z2236,(R (R Z3227 u125 125) u128 128)⟩,⟨Z565,(R Z1446 u96 96),Z2371,Z3575⟩,⟨(R (R Z749 u7 7) u16 16),Z1791,(R Z2697 u114 114),Z3793⟩,⟨Z1043,Z2064,Z2965,Z3934⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4112,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1322 82),Z2268,Z3320⟩,⟨Z624,(R (R Z1496 u95 95) u125 125),Z2435,Z3633⟩,⟨(R (R Z827 u72 72) u96 96),Z1867,Z2756,Z3826⟩,⟨(R Z1075 u81 81),Z2109,(R Z3013 u114 114),Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z4025,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1158,Z2166,(R Z3092 u59 59)⟩,⟨⟨Z519,Z4138,Z519,Z519⟩,(R u123 Z1376 123),(R (R Z2328 u111 111) u125 125),Z3462⟩,⟨Z653,(R Z1552 u96 96),Z2598,Z3718⟩,⟨Z960,(R u34 Z1910 34),Z2859,Z3861⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4049,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1239,(R u123 Z2210 123),(R Z3198 u61 61)⟩,⟨Z544,(R Z1420 u32 32),Z2357,Z3527⟩,⟨Z699,Z1764,Z2656,Z3760⟩,⟨(R u82 Z1000 82),(R (R (R Z2009 u104 104) u111 111) u119 119),(R (R Z2934 u59 59) u61 61),Z3885⟩⟩,⟨⟨⟨(R Z349 u72 72),(R (R Z4073 u32 32) u96 96),(R Z349 u72 72),(R Z349 u72 72)⟩,(R Z1286 u81 81),Z2252,(R u63 Z3236 63)⟩,⟨Z597,Z1464,Z2380,Z3582⟩,⟨Z755,(R Z1795 u97 97),(R (R Z2721 u55 55) u61 61),Z3800⟩,⟨Z1052,Z2076,Z2971,Z3940⟩⟩,⟨⟨⟨(R u65 Z449 65),Z4118,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1329 82),Z2276,Z3325⟩,⟨Z628,Z1500,Z2474,Z3642⟩,⟨(R u82 Z906 82),(R Z1877 u33 33),Z2767,Z3830⟩,⟨(R u18 Z1094 18),(R Z2115 u97 97),(R u127 (R u123 Z3045 123) 127),(R (R Z3966 u32 32) u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
