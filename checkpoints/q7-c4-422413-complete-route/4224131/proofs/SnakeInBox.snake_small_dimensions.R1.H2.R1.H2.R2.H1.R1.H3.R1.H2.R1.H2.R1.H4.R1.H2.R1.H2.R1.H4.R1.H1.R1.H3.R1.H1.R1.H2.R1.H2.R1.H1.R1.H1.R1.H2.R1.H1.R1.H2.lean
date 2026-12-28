import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2577069 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 15033983072) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 4094009387) (lf 1540279456911474710) (lf 3514795)) (node (lf 12013756563) (lf 1499191) (lf 139103322218701) (lf 3490127)) (node (lf 32437673631771) (lf 35738221977629) (lf 136904835915945) (lf 10940022812)) (node (lf 319523) (lf 50033081294923) (lf 133605898215603) (lf 102266258800686))) (node (node (node (lf 11208351879) (lf 13825253454) (lf 11208351879) (lf 11208351879)) (lf 97318524477583) (lf 999917328870719638) (lf 3178789)) (node (lf 47830836387863) (lf 1515577) (lf 1008928926440472734) (lf 3309923)) (node (lf 837756402512576650) (lf 12953518256) (lf 15235375275) (lf 136349911810076)) (node (lf 1482925) (lf 183623744045126) (lf 9298276040563618513076) (lf 105565330604086))) (node (node (node (lf 11476885643) (lf 15033172058) (lf 11476885643) (lf 11476885643)) (lf 1080969475564880044) (lf 136903762043033) (lf 3309875)) (node (lf 118209782161559) (lf 136902151184567) (lf 827491) (lf 3342709)) (node (lf 157232243359766) (lf 1745091) (lf 132507057627309) (lf 131951999451166)) (node (lf 127005875364007) (lf 794701) (lf 136905573990584) (lf 13087752250))) (node (node (node (lf 927837190347636870) (lf 16241279077) (lf 927837190347636870) (lf 927837190347636870)) (lf 133603213598867) (lf 6107586587) (lf 3506497)) (node (lf 119307280507029) (lf 4094124083) (lf 128108608413863) (lf 105563317338136)) (node (lf 999886538786652302) (lf 113812943986823) (lf 132507192074417) (lf 14362632278)) (node (lf 15637881001) (lf 6241820755) (lf 139104664527069) (lf 12885639232)))) (node (node (node (node (lf 1597575) (lf 15436636262) (lf 1597575) (lf 1597575)) (lf 11611234445) (lf 119311441748167) (lf 3293449)) (node (lf 86321931657363) (lf 1396146674501828630) (lf 139103053652125) (lf 3424599)) (node (lf 50029859659795) (lf 68723839311901) (lf 132506789159081) (lf 105563585773596)) (node (lf 1368227) (lf 13758980235) (lf 133605831098546) (lf 113261375242286))) (node (node (node (lf 13356032135) (lf 133054732320846) (lf 13356032135) (lf 13356032135)) (lf 1071953480082833550) (lf 53332287348761) (lf 3309861)) (node (lf 30238650327047) (lf 66524816023607) (lf 123710025212065) (lf 3457383)) (node (lf 121506840682651) (lf 1597507) (lf 129757540335786) (lf 100066161770526)) (node (lf 1368103) (lf 1071978770998051014) (lf 2039929) (lf 117659958689846))) (node (node (node (lf 112711552966797) (lf 16107044954) (lf 112711552966797) (lf 112711552966797)) (lf 32439284424723) (lf 136904298930377) (lf 3473719)) (node (lf 100615985488007) (lf 106115288703129) (lf 1908965) (lf 3449251)) (node (lf 88521357615247) (lf 1745101) (lf 16175194343) (lf 11677319203)) (node (lf 8486322024707362447522) (lf 50033618231379) (lf 1024091) (lf 123157785346106))) (node (node (node (lf 3422724115) (lf 16912449637) (lf 3422724115) (lf 3422724115)) (lf 3557187605) (lf 53332555817037) (lf 3195205)) (node (lf 101715631349909) (lf 3959840795) (lf 1071984270166999206) (lf 117657945423896)) (node (lf 106113677910169) (lf 127008023109831) (lf 132507124990128) (lf 1335397)) (node (lf 102816082665643) (lf 14564368595) (lf 16980476124) (lf 126456722931776)))) (node (node (node (node (lf 1335443) (lf 16241942642) (lf 1335443) (lf 1335443)) (lf 1062946280693907596) (lf 122609976631495) (lf 3522841)) (node (lf 117108525703317) (lf 101717107957911) (lf 1135030266232406172) (lf 3244381)) (node (lf 87421711769739) (lf 175926223011896) (lf 9150634525732254580904) (lf 117658213859356)) (node (lf 368681) (lf 893005) (lf 139104933028083) (lf 11677769774))) (node (node (node (lf 2885902347) (lf 123159664394326) (lf 2885902347) (lf 2885902347)) (lf 106114751783081) (lf 123709622509781) (lf 3162411)) (node (lf 87421443301523) (lf 66524816023593) (lf 1013431976714764448) (lf 3244397)) (node (lf 8117288054694580748428) (lf 811075) (lf 16980517101) (lf 13087522846)) (node (lf 88859811120682653817520134) (lf 1071978770998018190) (lf 13872496542763149099064) (lf 15369420854))) (node (node (node (lf 113810124955787) (lf 15369764960) (lf 113810124955787) (lf 113810124955787)) (lf 100617462112403) (lf 9150593986187843240136) (lf 3309881)) (node (lf 6715326495144419672198) (lf 136902151184553) (lf 57731273252903) (lf 3416479)) (node (lf 87421577519247) (lf 1630279) (lf 1958095) (lf 12482723875)) (node (lf 3825541159) (lf 102158438020455122562727954) (lf 745531) (lf 131953878499386))) (node (node (node (lf 5570453523) (lf 136354877866086) (lf 5570453523) (lf 5570453523)) (lf 7852171285) (lf 68725987057749) (lf 3162439)) (node (lf 972865490711134356) (lf 12550815898) (lf 1908841) (lf 15369175064)) (node (lf 123705863938201) (lf 7896134315035445444742) (lf 7852679251) (lf 16107462768)) (node (lf 12550774955) (lf 14832836821) (lf 3162371) (lf 138551351017536)))) (node (node (node (node (lf 581639) (lf 16913031292) (lf 581639) (lf 581639)) (lf 20267261994) (lf 999917878962176198) (lf 3440927)) (node (lf 1237015) (lf 101167352135846) (lf 15101321375) (lf 3490145)) (node (lf 102815008776339) (lf 21475369016) (lf 15906660555) (lf 15369207836)) (node (lf 1482915) (lf 15906611405) (lf 139104664576181) (lf 133052584837166))) (node (node (node (lf 13624254603) (lf 131955757547606) (lf 13624254603) (lf 13624254603)) (lf 132504104607913) (lf 136904298930391) (lf 3440943)) (node (lf 100615985504407) (lf 101717107974297) (lf 1859683) (lf 3457393)) (node (lf 990879889489035404) (lf 1859779) (lf 16980484269) (lf 123155906297886)) (node (lf 100616656707719) (lf 7584096335) (lf 136905641107641) (lf 136351656640566))) (node (node (node (lf 113811198697607) (lf 136354475212896) (lf 113811198697607) (lf 113811198697607)) (lf 133602810945683) (lf 6241869907) (lf 3350935)) (node (lf 7896026205551422750854) (lf 9150449853405433594024) (lf 1612345298024710182) (lf 10939990040)) (node (lf 720663361889681550) (lf 12027736546106338197510) (lf 16040714415) (lf 1597603)) (node (lf 12416524455) (lf 963886882651390098) (lf 8389566525) (lf 12885450816))) (node (node (node (lf 14161191059) (lf 138554572243056) (lf 14161191059) (lf 14161191059)) (lf 12416622741) (lf 68725987057693) (lf 3342667)) (node (lf 972878685320454292) (lf 35738222026805) (lf 136905372803303) (lf 136349643374616)) (node (lf 1008894837821505688) (lf 15638012103) (lf 7718199347) (lf 16644333688)) (node (lf 11745452171) (lf 14832803989) (lf 3326211) (lf 14362894422))))) (node (node (node (node (node (lf 1138823) (lf 1597541) (lf 1138823) (lf 1138823)) (lf 7315234859) (lf 1540279456911376406) (lf 3547567)) (node (lf 14161240211) (lf 31339772796967) (lf 123709890863261) (lf 3539279)) (node (lf 50029859676187) (lf 68723839311925) (lf 128108608430249) (lf 95667980976156)) (node (lf 352291) (lf 50033081278475) (lf 134156727894226) (lf 105564793733166))) (node (node (node (lf 13355835527) (lf 15369617486) (lf 13355835527) (lf 13355835527)) (lf 792729753094504590) (lf 1777753) (lf 3195173)) (node (lf 47832447000599) (lf 35737953558581) (lf 1843297) (lf 3342691)) (node (lf 1286173) (lf 12953518240) (lf 130857723248842) (lf 138548935098396)) (node (lf 1876141) (lf 122609439695047) (lf 9150688575524852891828) (lf 12214362166))) (node (node (node (lf 13624369291) (lf 827482) (lf 13624369291) (lf 13624369291)) (lf 1080969475564880040) (lf 136904298930389) (lf 3326259)) (node (lf 100615985488019) (lf 101717107875993) (lf 860261) (lf 3252619)) (node (lf 19193389082) (lf 1679561) (lf 139104127393965) (lf 133051511095326)) (node (lf 127005338427527) (lf 925773) (lf 136904768684216) (lf 113262180548666))) (node (node (node (lf 927837191354310794) (lf 16242221170) (lf 927837191354310794) (lf 927837191354310794)) (lf 6863008549520194945170) (lf 6107521051) (lf 3522881)) (node (lf 101715631349911) (lf 4094124075) (lf 131407143526567) (lf 10201096216)) (node (lf 88521357631641) (lf 127008023060679) (lf 132507057856689) (lf 737315)) (node (lf 1044936280432255142) (lf 5704933397) (lf 139104597410012) (lf 123158187999296)))) (node (node (node (node (lf 1204363) (lf 16107044931) (lf 1204363) (lf 1204363)) (lf 15906218155) (lf 119311441748119) (lf 3178773)) (node (lf 99516071190675) (lf 1396146674501730326) (lf 1135030266232471756) (lf 3473751)) (node (lf 32437673615371) (lf 95509714830349899919687724) (lf 136904835670185) (lf 10469531676)) (node (lf 1400995) (lf 13893197963) (lf 2007157) (lf 117659421818926))) (node (node (node (lf 891803995751956615) (lf 136353267253326) (lf 891803995751956615) (lf 891803995751956615)) (lf 1071952929991475342) (lf 66526426882073) (lf 3326245)) (node (lf 47830836371463) (lf 66524279136297) (lf 123710025179297) (lf 3506535)) (node (lf 121506572230805) (lf 581699) (lf 130857051963562) (lf 102265185058846)) (node (lf 30239724199943) (lf 999912930287337614) (lf 1693419988130267224) (lf 12214550582))) (node (node (node (lf 112160656171146) (lf 16241279066) (lf 112160656171146) (lf 112160656171146)) (lf 63225878470707) (lf 123709622395033) (lf 3506487)) (node (lf 118208171532423) (lf 136902151184565) (lf 1941733) (lf 3539321)) (node (lf 122606352326811) (lf 1876173) (lf 16175194319) (lf 11678277678)) (node (lf 8486285992611741450374) (lf 63227757764691) (lf 1024059) (lf 12483076154))) (node (node (node (lf 1812127763) (lf 16913309820) (lf 1812127763) (lf 1812127763)) (lf 7852171315) (lf 68725987057755) (lf 3227973)) (node (lf 119307817394325) (lf 3959775259) (lf 1044962122311188646) (lf 10201284632)) (node (lf 123705863954585) (lf 118211393151111) (lf 132507124957360) (lf 1876131)) (node (lf 96218878664843) (lf 14832804051) (lf 139104597410012) (lf 131954281152576)))) (node (node (node (node (lf 1597587) (lf 16643981379) (lf 1597587) (lf 1597587)) (lf 1433647) (lf 122609976631447) (lf 3391773)) (node (lf 117110136316053) (lf 101717107859607) (lf 1135028616360984732) (lf 3318163)) (node (lf 102815008792731) (lf 175926223011896) (lf 9150666052578913616040) (lf 10469720092)) (node (lf 10773348927599370633250) (lf 14832738507) (lf 136905641320661) (lf 15369355310))) (node (node (node (lf 5033517067) (lf 14362124374) (lf 5033517067) (lf 5033517067)) (lf 132503030849705) (lf 136903762043093) (lf 3244331)) (node (lf 100615582834835) (lf 66524816023577) (lf 123709958095008) (lf 3285391)) (node (lf 990879889489084564) (lf 1630403) (lf 16175177933) (lf 113260301500446)) (node (lf 100617059377319) (lf 8781650092016033906830) (lf 1693419987324829752) (lf 126456051843126))) (node (node (node (lf 113811198697611) (lf 126458870415456) (lf 113811198697611) (lf 113811198697611)) (lf 133602945179827) (lf 8265118743802991411352) (lf 3244349)) (node (lf 7895918115861830975622) (lf 136902151184537) (lf 1612345848116297798) (lf 3383707)) (node (lf 122606218076311) (lf 56630687948871) (lf 1958063) (lf 12483584058)) (node (lf 466985) (lf 133605092925651) (lf 2072701) (lf 133053390143546))) (node (node (node (lf 10134659219) (lf 138553901154406) (lf 10134659219) (lf 10134659219)) (lf 12416622771) (lf 53332555767837) (lf 3211591)) (node (lf 7969822190145161576596) (lf 12550750362) (lf 66528037642343) (lf 126454038577176)) (node (lf 123708011454621) (lf 8486430125394151096454) (lf 7852679219) (lf 16241279011)) (node (lf 11611234443) (lf 16443449557) (lf 3195139) (lf 13825065027)))) (node (node (node (node (lf 2617434119) (lf 117661569302606) (lf 2617434119) (lf 2617434119)) (lf 20267261990) (lf 999917878962176150) (lf 3473695)) (node (lf 17044108140563) (lf 101167352135830) (lf 14967038159) (lf 3514795)) (node (lf 102815008776331) (lf 175926223011896) (lf 15906660523) (lf 126454307012636)) (node (lf 1417385) (lf 15906480269) (lf 134706483601589) (lf 136351119769646))) (node (node (node (lf 10403045515) (lf 133055269191766) (lf 10403045515) (lf 10403045515)) (lf 864788446912544936) (lf 123709622509721) (lf 3457327)) (node (lf 118208171548823) (lf 136901614297269) (lf 13060808269526108487714) (lf 3482023)) (node (lf 1302559) (lf 1459221260487196738) (lf 15906480301) (lf 10604027934)) (node (lf 127005875314855) (lf 794703) (lf 136904835801273) (lf 138550679928886))) (node (node (node (lf 113811198828687) (lf 138553498501216) (lf 113811198828687) (lf 113811198828687)) (lf 102816619585683) (lf 51133398278171) (lf 3375425)) (node (lf 1253401) (lf 9150418326558640242840) (lf 131407277777123) (lf 95667712540696)) (node (lf 999887088878043286) (lf 12027736550504384708614) (lf 1974385) (lf 13825064995)) (node (lf 15637749927) (lf 1089987672217763986) (lf 8389500989) (lf 13087801408))) (node (node (node (lf 10403111059) (lf 136355683172466) (lf 10403111059) (lf 10403111059)) (lf 16443187381) (lf 105181121517887267174711324) (lf 3359055)) (node (lf 1269787) (lf 35738222026797) (lf 132506789404873) (lf 138548666662936)) (node (lf 1008911880453079196) (lf 15638143177) (lf 134706483716307) (lf 16912449571)) (node (lf 12550758539) (lf 16443416725) (lf 3350935) (lf 737347))))) (node (node (node (node (node (lf 1204359) (lf 1876163) (lf 1204359) (lf 1204359)) (lf 7315365933) (lf 1540278906820018198) (lf 3383707)) (node (lf 14161436819) (lf 31339772698647) (lf 139103322218653) (lf 3293523)) (node (lf 50031738724379) (lf 35738221912093) (lf 136905372803273) (lf 100066027552796)) (node (lf 417827) (lf 12175256454401242972170) (lf 134156727894194) (lf 11677491246))) (node (node (node (lf 11208417415) (lf 126457662455886) (lf 11208417415) (lf 11208417415)) (lf 1071953480082866342) (lf 53332287348821) (lf 3227941)) (node (lf 30238650327059) (lf 35737953558569) (lf 193520556802136) (lf 3359079)) (node (lf 1279072875734867994) (lf 12953452704) (lf 130857723248810) (lf 10940039198)) (node (lf 1876149) (lf 122609439694991) (lf 9298262528114529304756) (lf 13087719478))) (node (node (node (lf 13624500363) (lf 1876058) (lf 13624500363) (lf 13624500363)) (lf 1080969475564863656) (lf 123709622493337) (lf 3359031)) (node (lf 118208171532435) (lf 136901614297257) (lf 958565) (lf 3375481)) (node (lf 19193389078) (lf 1745097) (lf 9298240007367613317292) (lf 136350046027806)) (node (lf 127005875298439) (lf 925793) (lf 1121530463204868280) (lf 117660227125306))) (node (node (node (lf 927837191354310790) (lf 16643981413) (lf 927837191354310790) (lf 927837191354310790)) (lf 8929043885775664726162) (lf 1810525) (lf 3547567)) (node (lf 119307817394327) (lf 4094124059) (lf 127008828350631) (lf 13087473688)) (node (lf 106113677910173) (lf 118210990497927) (lf 132507124990184) (lf 1335386)) (node (lf 1400875) (lf 6241820693) (lf 16980541676) (lf 12885729344)))) (node (node (node (node (lf 1335435) (lf 16107724912) (lf 1335435) (lf 1335435)) (lf 15906250925) (lf 122610110881991) (lf 3211543)) (node (lf 99516339626131) (lf 1396146124410372118) (lf 1008927826794610844) (lf 3490135)) (node (lf 50029859659787) (lf 95509714816837451367415836) (lf 9150666052579048063144) (lf 13087506460)) (node (lf 1466531) (lf 927853687049044106) (lf 68727597867123) (lf 11677679662))) (node (node (node (lf 145138219417606) (lf 138552290541646) (lf 145138219417606) (lf 145138219417606)) (lf 106114751783085) (lf 66526963769429) (lf 3309863)) (node (lf 47832447049751) (lf 66524279136281) (lf 123709890961569) (lf 3539303)) (node (lf 121506840682645) (lf 614467) (lf 1941613) (lf 105563719991326)) (node (lf 56628540203047) (lf 1071970524325265550) (lf 1693419988130267192) (lf 123157516910646))) (node (node (node (lf 112161729912970) (lf 16643981402) (lf 112161729912970) (lf 112161729912970)) (lf 92487031319405306755432466) (lf 136904298930329) (lf 3522871)) (node (lf 118209782210711) (lf 136901614280857) (lf 2007269) (lf 3187075)) (node (lf 122606352326807) (lf 1876181) (lf 16175194287) (lf 12214255651)) (node (lf 8486322021408760414342) (lf 63228026216531) (lf 942171) (lf 15369453626))) (node (node (node (lf 3422773267) (lf 131956831289446) (lf 3422773267) (lf 3422773267)) (lf 4094107701) (lf 53332555816989) (lf 3293509)) (node (lf 119309428072601) (lf 102816351084699) (lf 1071984270166769830) (lf 123155503644696)) (node (lf 123708011454623) (lf 127007486173319) (lf 132506990739632) (lf 15436374118)) (node (lf 11745468587) (lf 16443416787) (lf 1958111) (lf 133053792796736)))) (node (node (node (node (lf 873787397950750854) (lf 16644595832) (lf 873787397950750854) (lf 873787397950750854)) (lf 166029410254886) (lf 118211661586583) (lf 3359007)) (node (lf 954862087250813074) (lf 100617327796375) (lf 15101321431) (lf 3375457)) (node (lf 102814874558611) (lf 175926223011896) (lf 16040960227) (lf 123155772080156)) (node (lf 1384611) (lf 15906480331) (lf 136905641320629) (lf 126455514972206))) (node (node (node (lf 10403029131) (lf 15369683030) (lf 10403029131) (lf 10403029131)) (lf 132504104607919) (lf 119311441764505) (lf 3309867)) (node (lf 118207768879251) (lf 94300641405253634983526424) (lf 123709958062240) (lf 3375473)) (node (lf 990879889489084556) (lf 1663171) (lf 16175177901) (lf 117658348077086)) (node (lf 96218610196615) (lf 6510207053) (lf 136905641238745) (lf 131953610063926))) (node (node (node (lf 96217938911367) (lf 131956428636256) (lf 96217938911367) (lf 96217938911367)) (lf 102816485367955) (lf 9150562459341049888920) (lf 3277117)) (node (lf 7896026205551489900690) (lf 136901614182553) (lf 1612345848116297766) (lf 85772107743256)) (node (lf 122606218076303) (lf 56630687883271) (lf 16040911055) (lf 12885426211)) (node (lf 7046897705) (lf 133604958691475) (lf 8389566573) (lf 136351925076026))) (node (node (node (lf 10403094675) (lf 133057014022256) (lf 10403094675) (lf 10403094675)) (lf 12148170901) (lf 68725987057741) (lf 3227975)) (node (lf 972878684850667668) (lf 102816283967642) (lf 13282196222757368004648) (lf 131951596797976)) (node (lf 123708011454617) (lf 8486466154191170060422) (lf 64329148424243) (lf 16241680498)) (node (lf 102816082649227) (lf 14564368533) (lf 3227907) (lf 13826023502)))) (node (node (node (node (lf 4765048839) (lf 13825163342) (lf 4765048839) (lf 4765048839)) (lf 166029410254886) (lf 972895731106496662) (lf 3490079)) (node (lf 17044108140551) (lf 101167352037526) (lf 14967038111) (lf 3539297)) (node (lf 711654513434574986) (lf 106115288670369) (lf 15906463915) (lf 131951865233436)) (node (lf 1482921) (lf 1062970472097464460) (lf 139104933028053) (lf 138550143057966))) (node (node (node (lf 11476787339) (lf 136353804124246) (lf 11476787339) (lf 11476787339)) (lf 8855301943827497320616) (lf 136903762043081) (lf 3506479)) (node (lf 100615582834823) (lf 106115288719529) (lf 16309346531) (lf 3539313)) (node (lf 157232243359766) (lf 1646787) (lf 139104396091597) (lf 15369224222)) (node (lf 127004935774343) (lf 925775) (lf 136905574121688) (lf 105565599039546))) (node (node (node (lf 783713206178758790) (lf 15436914790) (lf 783713206178758790) (lf 783713206178758790)) (lf 133603213631667) (lf 6241869851) (lf 3440961)) (node (lf 10330573028832560988180) (lf 9150449853405299277976) (lf 128108608643271) (lf 100065759117336)) (node (lf 999887088878043278) (lf 118211393167559) (lf 202317723697256) (lf 13825761358)) (node (lf 12416589993) (lf 1744981) (lf 8389369917) (lf 113262583201856))) (node (node (node (lf 12013723795) (lf 138554706460786) (lf 12013723795) (lf 12013723795)) (lf 16443154581) (lf 139103322218709) (lf 3440975)) (node (lf 17044376608787) (lf 35738222026781) (lf 132506789404841) (lf 86871887822876)) (node (lf 1008911880453079192) (lf 127557845983430) (lf 134706483716275) (lf 16912769148)) (node (lf 6862972516324592599178) (lf 1761367) (lf 3449251) (lf 1597530))))) (node (node (node (node (node (lf 1335431) (lf 15435874371) (lf 1335431) (lf 1335431)) (lf 11879686315) (lf 122610110882003) (lf 3211529)) (node (lf 10182981059645553156114) (lf 1396146674501828646) (lf 139103053717661) (lf 3359063)) (node (lf 32437673615379) (lf 68723839311917) (lf 136905372803241) (lf 102265050841116)) (node (lf 811043) (lf 13893214411) (lf 134156727763122) (lf 13087653934))) (node (node (node (lf 13355901063) (lf 131955220676686) (lf 13355901063) (lf 13355901063)) (lf 1071953480082866318) (lf 66526963769431) (lf 3260709)) (node (lf 47830836371475) (lf 35737953558553) (lf 123710025212121) (lf 3424615)) (node (lf 88521223397525) (lf 106115221553312) (lf 130857723052202) (lf 95668115193886)) (node (lf 1026919682631073954) (lf 122609439662223) (lf 9298276040562678857908) (lf 113261912113206))) (node (node (node (lf 112710479093899) (lf 15435874394) (lf 112710479093899) (lf 112710479093899)) (lf 1466419) (lf 136903762026649) (lf 3424567)) (node (lf 118209782145171) (lf 136901614297241) (lf 1876195) (lf 3424633)) (node (lf 88521357615255) (lf 1876169) (lf 1974511) (lf 138549069316126)) (node (lf 6715398561535624495238) (lf 1728595) (lf 1024115) (lf 12482986042))) (node (node (node (lf 7600842271574514024582) (lf 16644874360) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 8929061900174174208146) (lf 53332555817045) (lf 3178821)) (node (lf 119309428007063) (lf 3959840811) (lf 1071984270166999238) (lf 113259898847256)) (node (lf 123705863954589) (lf 127007083520135) (lf 1085498367919587504) (lf 15033720928)) (node (lf 10994520700901422022666) (lf 7852433429) (lf 16980541660) (lf 15369502784)))) (node (node (node (node (lf 1597579) (lf 16241279043) (lf 1597579) (lf 1597579)) (lf 15906218125) (lf 122610110881943) (lf 3424537)) (node (lf 99516339658901) (lf 101717107957927) (lf 1135030266232471708) (lf 3539287)) (node (lf 50031738740763) (lf 1581121) (lf 8855486620552901755048) (lf 113260167282716)) (node (lf 1859747) (lf 761933) (lf 112434676543674628493180980) (lf 123156980039726))) (node (node (node (lf 1138699) (lf 14362034262) (lf 1138699) (lf 1138699)) (lf 132503030849709) (lf 66526963769369) (lf 3326247)) (node (lf 84023517546404981246148614) (lf 66524816023605) (lf 123709958095064) (lf 3342697)) (node (lf 720662262378037388) (lf 680003) (lf 13429788191944442740780) (lf 10603749406)) (node (lf 56628003266567) (lf 1071978770998050958) (lf 1693419988130136120) (lf 12214640694))) (node (node (node (lf 96217938911371) (lf 16912449626) (lf 96217938911371) (lf 96217938911371)) (lf 102816619602099) (lf 136903761928345) (lf 3211577)) (node (lf 118209782145159) (lf 106115288604825) (lf 1892455) (lf 3219847)) (node (lf 122606352326799) (lf 1026937276964864194) (lf 1958119) (lf 12215148598)) (node (lf 1384489) (lf 50033618214931) (lf 942139) (lf 126456320278586))) (node (node (node (lf 5570256915) (lf 133056342933606) (lf 5570256915) (lf 5570256915)) (lf 7852204085) (lf 68725718605853) (lf 3342661)) (node (lf 828750302635278484) (lf 12550815914) (lf 1071983720075411622) (lf 10201374744)) (node (lf 106113677893785) (lf 127008023044231) (lf 1990771) (lf 16107044899)) (node (lf 102815948431499) (lf 14295916693) (lf 1949918) (lf 136352327729216)))) (node (node (node (node (lf 1105927) (lf 16912449603) (lf 1105927) (lf 1105927)) (lf 166029410254886) (lf 122609976533143) (lf 3408159)) (node (lf 954862087519248530) (lf 828762948696850582) (lf 15101321423) (lf 3440993)) (node (lf 102814874558603) (lf 21475369020) (lf 16040960171) (lf 10469810204)) (node (lf 1417379) (lf 13758980237) (lf 139104664576213) (lf 131953073193006))) (node (node (node (lf 11476770955) (lf 126458199326806) (lf 11476770955) (lf 11476770955)) (lf 132504104607917) (lf 123709622509769) (lf 3359023)) (node (lf 87421443301511) (lf 106115288719541) (lf 123709823844512) (lf 3441009)) (node (lf 990878240020267148) (lf 1728707) (lf 16980484301) (lf 10603937822)) (node (lf 127005338443943) (lf 7583948877) (lf 136905641238713) (lf 133053121708086))) (node (node (node (lf 113810124955783) (lf 133055940280416) (lf 113810124955783) (lf 113810124955783)) (lf 133603213615283) (lf 9150593986187708924056) (lf 3309885)) (node (lf 7896026205551489900678) (lf 7084382990303170461848) (lf 1612345848116068390) (lf 86871619387416)) (node (lf 122606218043535) (lf 12027664488512300269574) (lf 16040911023) (lf 12886237248)) (node (lf 11879653543) (lf 133605092909203) (lf 8389566557) (lf 138550948364346))) (node (node (node (lf 12013707411) (lf 136355548954736) (lf 12013707411) (lf 12013707411)) (lf 16443154611) (lf 53332555702301) (lf 3342663)) (node (lf 972878685320454294) (lf 102816283967642) (lf 13282196226605860028456) (lf 133051108442136)) (node (lf 864779649745649816) (lf 14564270279) (lf 7718330419) (lf 16643981347)) (node (lf 12550791339) (lf 16443482325) (lf 3293443) (lf 14362001475)))) (node (node (node (node (lf 10134610055) (lf 123159127523406) (lf 10134610055) (lf 10134610055)) (lf 97318524510375) (lf 999917878962077846) (lf 3522847)) (node (lf 30238650343447) (lf 100617260679318) (lf 14966972575) (lf 3162467)) (node (lf 837755303000948874) (lf 106115221553312) (lf 16040878251) (lf 133051376877596)) (node (lf 1876137) (lf 1695823) (lf 139104933028021) (lf 102266795671606))) (node (node (node (lf 13624270987) (lf 138552827412566) (lf 13624270987) (lf 13624270987)) (lf 1080961229026328744) (lf 119311441666201) (lf 3522863)) (node (lf 118207768879239) (lf 106115288719513) (lf 8929260084949279064226) (lf 3309941)) (node (lf 157232243359766) (lf 1679555) (lf 139104396091565) (lf 126454441230366)) (node (lf 100617059360903) (lf 7584096333) (lf 136905574121656) (lf 12482797626))) (node (node (node (lf 927828394254614662) (lf 16108003440) (lf 927828394254614662) (lf 927828394254614662)) (lf 133602945163411) (lf 6107586635) (lf 3473729)) (node (lf 88520954929301) (lf 1531963) (lf 131407277777063) (lf 102264782405656)) (node (lf 999887088878010510) (lf 127007486189767) (lf 132507192107185) (lf 14362001443)) (node (lf 15637815465) (lf 5973385299) (lf 68727329235005) (lf 117660629778496))) (node (node (node (lf 14161207443) (lf 138555109113976) (lf 14161207443) (lf 14161207443)) (lf 1098979476296319124) (lf 123709890928797) (lf 3457359)) (node (lf 17044376608779) (lf 68723839311931) (lf 136904835915977) (lf 10469269532)) (node (lf 1008911880453062808) (lf 1663051) (lf 134706483585203) (lf 100067235512366)) (node (lf 1417261) (lf 1540279456911474758) (lf 3482023) (lf 15033172035))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2164440c3b91055 0x221636986a49107 0x1b4c30a48878cb6 0x504445c65b1113) (w 0x223e3648638911b 0x224e10b88918d4e 0xeba44ac1ad09b2 0x13cc42c4897807a)) (q (w 0x1b4c32d489990a6 0x227644583169137 0x21dc42a842f0de9 0x22860878140913f) (w 0x198a451c03d00b9 0x229618c86638c06 0x1b2430c48a78d5a 0x180433048a98d4e))) (q (q (w 0xbc2455c61d0632 0x1b2436348ad81f6 0x16b4458c65d115f 0x1b2435b48b38632) (w 0x7c1d846b78d8e 0x22de25e84e6916b 0x18da45cc43f069d 0x1b2434b48bb8da6)) (q (w 0x16aa45fc6c7117b 0x222434a48c189e6 0x1b12462c1451187 0x1b4c34a48c78da6) (w 0x232e44286c49193 0xc62466c3c50e81 0x17fc35448cf8cba 0x234e0ec829a91a3)))) (q (q (q (w 0x97c00a48d5853e 0x236644d863691af 0x148a463c8c70c89 0xea246dc3350672) (w 0xda41d448dd86a2 0x23860ed851291bf 0xeba471c6d30d69 0x180c30f48e58076)) (q (w 0x189436186b091cf 0x7dc115452f8a5e 0x23a60d682168d63 0x3ec475c1e505e5) (w 0x18dc476c1430432 0xa6a30ac6050c2a 0x6fc14e463784ba 0xf1442448ef817a))) (q (q (w 0x23ce45d86b491e3 0xbba47ac0fb05e5 0x11b438e48f784ba 0x1aec30d48f99092) (w 0xbf438948fb8c76 0xf143e848fd862a 0x24060d6821a91ff 0x107a481c0b30535)) (q (w 0x43c0a14905817e 0x6341308014920f 0x20bc1b488469213 0x243606681609217) (w 0xc4a487c2a9050d 0x9ec2d3431385fe 0x238e47186a49223 0x244e2d986b70ab9))))) (q (q (q (q (w 0x50a48ac8fb0285 0x18ec2ff861b115a 0x246604f8144922f 0x179248dc27304c5) (w 0x5b40af491d8416 0x5c43f1491f8932 0x14c42b2492182de 0x249622085c29247)) (q (w 0x148a493c5910b0d 0x222c0a249298a62 0xb240d3492b862e 0x24be22584b4925b) (w 0x24c63fc87610029 0x198434cc69b0d31 0x19fe35d867e9267 0x1a0235dc239064d))) (q (q (w 0x191a49ac63d0d36 0x17243eb45fd8bfa 0x1ff249cc7c7126f 0x5249dc8190b92) (w 0x45c3b2c7fd0eca 0x5249ec7c7022a 0x5249fc77d1032 0x523abc7db0eae)) (q (w 0x523b3c7671002 0x19ba3a9c7c10ea6 0x2506315833b0bf6 0x11141a784810965) (w 0x250e24b84b50896 0x2516240847d069d 0x251e2f4820d0649 0x22e2496c2cf1259)))) (q (q (q (w 0x14440e48b9886a 0x17fc31d49498eca 0x252e32f821b0c77 0x132c4a6c4cd0bc9) (w 0x1dae3b58014929f 0x1b4c3224951869e 0x255645885ae92a7 0xa2c4abc9530cb5)) (q (w 0x256e300864a92b3 0x178a4aec61d0516 0x1a224afc4cb099a 0x258e30c89618d92) (w 0x1b4c34349658806 0x18624b4c6c512cf 0x256c146496b8bfa 0x1ec06c496d8c3a))) (q (q (w 0x1e943a7801492df 0x180e301863e8e9f 0x8b4192463f8436 0x1ea4154883c92e3) (w 0x70414f49738fbe 0x1ea421387b892eb 0x180430e49778f5a 0x25ee0ed81a692f3)) (q (w 0x216244dc89b0d0d 0x25f63d687e30552 0x64c32786cf0c45 0x46c028815c8c47) (w 0x1e9c4a187ba8c9f 0x4fa4bfc7a50f62 0x180431e498192ca 0x69a300c61d0436)))))) (q (q (q (q (q (w 0xcea30ec8350ec2 0x63417747618cce 0x253c49649838316 0x1df40d3492d9306) (w 0xb3c496877d90d6 0x17ec31549838592 0xec11545fb8326 0x261634384028c57)) (q (w 0x261e08c80b102b5 0x17ba4c4c5910b81 0x81c177498b892a 0x16544bd498d8642) (w 0x6242e085c3099a 0x131c266858492f7 0xbc402082ee931f 0x264e49983169323))) (q (q (w 0x26560c4818d053d 0x265e08d81190ec9 0x10824ccc1f70449 0x149a4cdc333066e) (w 0x8d4190499d83ee 0x14be2978192933f 0x14924d0c5910b09 0x252c18b49a3897a)) (q (w 0x269e24b85ee934b 0x4f233dc6d30cf5 0x13e443c49a992d6 0x239c09e49ab90e6) (w 0x26b62c885bc827b 0x26be41c84f9106d 0x26c60db84fd09d9 0x191a4d9c8d10d15)))) (q (q (q (w 0xa2c10d8647911e 0x26d611b8324911f 0xafc4dbc1750645 0xea401f805c9373) (w 0xccc1ba49bb8762 0x26fe4b28144937b 0x8aa4e0c7270f16 0x97439549c38382)) (q (w 0x1d1c2e385cb0e86 0xbfc17e8722938b 0xccc19c84ee938f 0x272e27984d69393) (w 0xad24e6c8ab0289 0x18ac17946238c46 0x52315c5ed03ea 0x524e7c74b0f0e))) (q (q (w 0x25a4cac99b132a 0x274603a83f90256 0x1d763fa875d0029 0x21024e9c275012d) (w 0x160a4eac7150206 0x89a4ebc4c7099a 0x5124ecc05303ea 0x72a4edc21b11f6)) (q (w 0x76c2b541cb8312 0x6cc118822893bb 0x278612782ee93bf 0x278e26484cd0b7d) (w 0x2796059825b0535 0x1ae24f3c37b0ad5 0x10c29349e98bfe 0x1e2c213879a93d7))))) (q (q (q (q (w 0x216c237884093db 0xdb41d8446f8e2a 0x66c0d082da93df 0x27ce4a5831893e3) (w 0x18144fac65b0631 0x23ce479855c8c0b 0xec24fbc1e10ad5 0x58c0ad49f986d6)) (q (w 0x68416c49fb8176 0x77411d49fd8336 0xccc19a83a893ff 0x1eac0d688469403) (w 0x281612382ee9407 0xf1441c4a0783ca 0x282e01383b09413 0x872506c27305e1))) (q (q (w 0x1b342f846478c8e 0x64c00086210be3 0x284627885ac941f 0x25a509c42f0b5d) (w 0x196c18b4a1587ea 0x86446c8316942f 0x286e01483b09433 0x287614588c70b65)) (q (w 0x191250dca1b0455 0x287e14486058c0a 0x288615382a90df1 0xc820e4c1890391) (w 0xaa43c14a238472 0xab42d74a258efe 0x284e1568a12944f 0x12fa514c1ad09b1)))) (q (q (q (w 0x57a25fc18f098e 0x17fc3244a2b80ae 0x104021852a945b 0x28c61de8854945f) (w 0x28ce01e803f0a55 0x209a51ac2a90631 0x13cc2d94a37878a 0x28ee29885249473)) (q (w 0x12322ffc5ff0cbd 0x17fc35c4a3d87ee 0x179a35cc3190bff 0x14c42f14a3f8b16) (w 0x290e154872c9483 0x29163ed82a91029 0x862523ca37103d 0x255c14448f391e6))) (q (q (w 0xa22524c31512af 0x9dc2f34a4b9352 0x293e2328a3e949b 0x1aa2528c1d7044d) (w 0x162c2f246a9945a 0x294e15e8320945b 0x159252ac52d0bd1 0xf1443a4a5789f6)) (q (w 0x296e1fb85e894b3 0x1b8252ec0a30dd9 0x13c42d94a5f8632 0x298e2b5874094c3) (w 0x1fba532c9670d69 0xd7c2734a67855a 0x29ae1ae841e94d3 0xef43f54a6d886e))))))) (q (q (q (q (q (q (w 0x1a9e36486a694df 0x29c62aa83690765 0x108246fc55511bd 0xd3a539c0250052) (w 0x77c2884a7587e2 0xd3a53bc5650ad2 0x108253cc431086e 0x59c2594a7b86d6)) (q (w 0x29fe224834e94fb 0x1352540c19b05b9 0xfac1a748cb9196 0x2a1621585ae9507) (w 0x906121819b0481 0xa2a121c9530d69 0x143a543c4d70d52 0x2a262de85c103c2))) (q (q (w 0x8aa545c1df0b85 0x71c2744a8d83f2 0x2a4631d8218951f 0xece2ac805b0765) (w 0x2a4e14d81d90395 0x1b6400a4a95853e 0x8fc19246d98dca 0x199a54bc19d0342)) (q (w 0x17c619d80010be2 0xb6a0cac1950029 0x199e192832303ba 0x212254cc4b90b09) (w 0x97414f4a9b877a 0x2a7e12e82f6953b 0x64a550c2bd0645 0xfcc2f149419282)))) (q (q (q (w 0x2a96323828c9547 0x1292553c37706e1 0xd2424849939326 0x17443c6448f891e) (w 0x2a743bf44918f02 0x2aae1de87969553 0x17bc2a885470f12 0x241645c8904955b)) (q (w 0x261a557c3f70b05 0x1292558c49902d6 0x10f42de4ab38852 0x7842e04ab58a16) (w 0x179c3ce4ab78b7a 0x2aee2e888489573 0x10024d1c54f1345 0x129255ec14112c6))) (q (q (w 0x2b060a08abf9186 0x1622561c0a10281 0x94414d4ac584ba 0xe041c185f0958f) (w 0xe0e25e85828703 0x2b26144896b0289 0x168a565c3090629 0xc52566c2770afe)) (q (w 0x162c2d5495592aa 0x139c2c18acf89e2 0x2b4e27c856a95a3 0x5bc1914ad58bda) (w 0xf3c1e485f095af 0x112c222834e95b3 0x29fe2218a7e95b7 0x1ad636986b50ab9))))) (q (q (q (q (w 0x50256ec27705dd 0x10a44b24adf8202 0x10824b2cac30142 0x8aa570c49b06d2) (w 0x2b8e2ac8a5194a2 0x148a472c04311c9 0x1612572c3870a6e 0xbcc1314ae784ba)) (q (w 0x14e42d34ae984ee 0xa3c0d385c315d7 0x162413b8ae90376 0xde41ec84e90b06) (w 0x14941b88aa7068a 0x144a553c4bd0bda 0x164c0d38ae98a6a 0x17045744aed8b36))) (q (q (w 0xfa4129828f034e 0xd3c57685830b0a 0xee43c74ae983b6 0x2bbe3c383d9092a) (w 0x162413b8aeb034d 0x13fc3cb8aef0b06 0x71c574834509f6 0x1d2c27384ef03b6)) (q (w 0x12f42f687870f26 0x2bae2e4879c95d3 0x160c1a78aef8b2e 0x2ba4553841106c6) (w 0xe2402187890f1a 0x1d2c29585250716 0x12f42f687870f26 0x166c13143898016)))) (q (q (q (w 0xe242c1858903f6 0xe26005874b097a 0x1a32553c2470b0d 0x2ba6144895b92b6) (w 0xfcc2c382471591 0x2a9a578c09f083a 0x16bc553c2890b16 0x1b4c34d86c50c96)) (q (w 0x10ac20186870d1a 0x27c578878b06a6 0x1e54005872701a2 0x1dfc36d82ad0712) (w 0x2bce1dd878e95e3 0x2bca57ac789092a 0x2a9c5094af78932 0x1b4c34d86c50c96))) (q (q (w 0x28c20186870d1a 0x1e2c3c783530856 0x2bc4156849d0932 0x1dfc1c487950db6) (w 0x2a9e4b582889427 0x161c08182471495 0xa8404883fb0e06 0x1e72578c0f701e2)) (q (w 0x28944e64af98a62 0x111457881750f06 0x1c9c25080d9015a 0x1e34509877f0016) (w 0x2bd43c5878706e6 0x1e2457b83890f12 0x9cc29a81a6888b 0x284e2e08ab71512)))))) (q (q (q (q (q (w 0x13c42df82a10511 0x1a6c32586ab09a6 0x91c3bf84030d1a 0x111c05186da95e3) (w 0x10cc3c5835315e2 0x161c25c8a130846 0x1e4c3a585930b06 0x1e5a578c7950efe)) (q (w 0x22f42524af795f2 0x11143cd46898d12 0x11161c4878915e2 0x22f624d849f1381) (w 0x1a1c0a084610801 0x1a5433286d30c3e 0x1a1e056861f8d3a 0x12941e2846b15ed))) (q (q (w 0x161c50984230d0e 0x1e343c9874b0b26 0x127c39384970f1e 0x5124e0c49b0f16) (w 0x2be62008af192c6 0x22f41aa83c115b2 0xbc3c887490f0a 0x125c3c7878d0f2a)) (q (w 0x1e2c24f8727015a 0x126c4e089ed0936 0x1dfc22284970f1e 0xdd41d643558712) (w 0x284c2c343898936 0x1e5a222c5930866 0x17243ce85310772 0x27060568980917b)))) (q (q (q (w 0x134c2e484f315ed 0xe0c2224ad98d56 0x7ec54f44458b26 0x2bee27e84e895ef) (w 0x19bc19d4afd8376 0x2bfe57b84908cdf 0x1e22580c5d10f01 0x75c0e54b038776)) (q (w 0x2bfe57f8354960b 0x2c021d6c5ed0759 0x2bfc020878d11ee 0x2bbc2c1435586aa) (w 0x162428d82f695ff 0x12463c384911212 0x2c1e3ce85c90f19 0x124404085870b2e))) (q (q (w 0x1d2c3c38355002a 0x1246369898486ab 0x1294369c46b1571 0x2c0412e877f0d0e) (w 0x261624f878d0e4e 0x1e3c4c28af30f11 0x284c2118a7f07e2 0x164c22285870f16)) (q (w 0xd243c387930e96 0x261628d82ee888b 0xa72509cac504ba 0x2c02584c1b90586) (w 0x1b4a509c78d1426 0x1a1c25246d388ca 0x284c3bf8aef0da6 0x1e34393878f13da))))) (q (q (q (q (w 0x126c24f84970f16 0x1b4e07d81408d0f 0x2c0412e8aef0b0d 0x12e457f4a138f1a) (w 0xe041d04ad995b2 0x1a043468405079e 0x1dfc0568ad90d36 0x12643c687271426)) (q (w 0x1e2c1a98b030f1e 0x1e6c343878915ea 0x1e443a48785088a 0x1e541aa801707ba) (w 0x15140de8afa802f 0xa42744381834e 0x66c57684e7088b 0x160c2cd85970702))) (q (q (w 0xd5400b8349097a 0x5e3c9874b0bda 0x17ba1aac5510bdd 0x1912340c551002e) (w 0xa24322c4a51192 0x1d260ba89428d0f 0x1e462c185150bdd 0x1a32464c3c50f2d)) (q (w 0x7ec484468d8d36 0xfcc1fb84ae8d37 0x1ad43524a13802e 0x1e3c50987908d4b) (w 0x1e343408789117a 0x198c5654017802e 0xee43c446818d3a 0x1936332864c8d6b)))) (q (q (q (w 0x1e4620c80270835 0x22f61d780230751 0x27de11c89f70641 0x1b4a509c0b701e1) (w 0xdcc20c46d39186 0x22f41ba4acb8f22 0x17b41c443758752 0x13cc35284d28713)) (q (w 0x22f621c84ae8d4b 0xa6c56cc0250395 0x9743bf4aed8532 0xa6c0ce8ad895df) (w 0x14dc5754ad98532 0x1e4c3c38017069e 0xf143c740178f1a 0x2b40a04af58f2e))) (q (q (w 0x2bfe1cc84ae95f7 0x1afa580c537160d 0xcec2c7866d0d26 0x1e342e48ab89617) (w 0x2c041a783ed07d6 0x5e00b87870f26 0xa7255cc4f309a5 0x25842004b0183ba)) (q (w 0xa62587c697161b 0x1fc14d4b11857a 0x2c562a785ee9627 0x140427481d90b85) (w 0x14040dd84e8962f 0x165412985849633 0x19ae335833a9637 0x139c274802906e1)))))))) (q (q (q (q (q (q (q (w 0x2c7e1b684ee963b 0x238627388e109dd 0xa72590c4f90b79 0x16442f14b238582) (w 0x2c9e44b8526964b 0xa6a35ac6b50f2d 0xe1c1ba4b298b72 0x76c28743758aa2)) (q (w 0x165412985869657 0x10840608456965b 0x19b419d4b2f8832 0x162413b85a68cdb) (w 0x5b425a4b318b06 0x1e744a285e89667 0x1e1c464878f0b92 0x2cd63c680170f26))) (q (q (w 0x17ba59bc4391595 0x16442f24b398a8e 0x2cf616386369677 0x29dc00b8b3b15d5) (w 0x2cd42a38793002e 0x2cfe1038568966b 0x2c0a59acb350f19 0x2cfc2934b03893e)) (q (w 0x2d060568288967f 0x2b2a5a1c54714ed 0x1a0425244318862 0x148c022838c8d03) (w 0x1a5c2524b458a4a 0xe2c5934b4788d6 0x165c23e85e2964f 0x2d2e11b81a69693)))) (q (q (q (w 0x2d3625983f10969 0x178a5a7c11305e1 0x144c5474b51928a 0x540fe825f0336) (w 0xe32547c36d1212 0x12ba5a9c0450f0e 0xfdc5a98b55892e 0x2d5e2c1834907e6)) (q (w 0xe4c3c685e915d5 0x1e4c5ab8b59869e 0x12f42a785230f0e 0x2d5e00b8b351346) (w 0x1d2c4708a8f0d69 0x1ad602287870f26 0x2892547c34916a5 0x2b442d7836d11ae))) (q (q (w 0x27b45a386c90d8e 0x162c2c487870e96 0x1062363c79b0b06 0x13f45a548d786d2) (w 0x126c27385690d8e 0x2a3c3c685ef0746 0x165c2c9879d0d6a 0x268c02287930e96)) (q (w 0x148c2c1858904ee 0x2cd42a78017097a 0x1e1c5ac8b570f1e 0x5c25e85230f26) (w 0x159235acb350a9e 0xacc4aa46c789f2 0x289615383188e97 0x2a3e14d80250531))))) (q (q (q (q (w 0x2baa568c2c10b81 0x1e4c1a783ed16a2 0x1e3435a80170f0e 0x12fe19c84be802f) (w 0x99a4e9c07713a5 0x6240e34267831a 0xf6619b83d8838f 0x16922d1c4cd0b45)) (q (w 0xccc1b845a5899a 0x9960c6826486e3 0x7f21edc33707b5 0xcd41c641fd8316) (w 0x7360c481cc871b 0x16821b9c33306e5 0x63413145a1899a 0x2446266891084c7))) (q (q (w 0x14322d3c4cd0b4d 0x1324287450d8992 0x144e26485128a1f 0x14422a2c4cb0a89) (w 0x63448d45118992 0x237e24d88de9237 0x2b321d9c49f0765 0x12645994acd899a)) (q (w 0x22f624a88bc95d7 0xd6a2c7c4c50b1d 0xcb41c2435b8656 0x79e0c181e6870b) (w 0x13da27ac4c309e9 0x61412644f78986 0x93619783d0830b 0xd620d8c1810361)))) (q (q (q (w 0xcac1ab43598656 0x61e0c384ba86af 0x29ea1e8c55913b1 0x125453644bb8936) (w 0x29b605e8b0893b3 0xe0253dc4970969 0x17dc0004381800e 0x17e62fc80008bef)) (q (w 0x22f9c5f30001 0x18840c940018bea 0x188631281928beb 0x64a312c6270325) (w 0x19a419d41938c52 0x184e36886128677 0x1842307c6c90c1d 0x1b3434f46118cca))) (q (q (w 0x18a636686708c4f 0x17ca318c6cd0c61 0x1b3c19d45f38d9e 0x199636186748677) (w 0x1882000c6c30001 0x1b0c33546218d86 0x189635986248cd3 0x1a12304c6930c11)) (q (w 0x1a4c2fb466b8d26 0x19b6349866c8bef 0x190a317c6590c5d 0x19642fc46438cb2) (w 0x6260c480148bf3 0x520ccc1990029 0x62c00a418f831e 0x6360c680148317)))))) (q (q (q (q (q (w 0x520cbc1970029 0x1c9400a46598ed2 0x19d63b680148ce3 0x52342c7750029) (w 0x1c0400a46938ee2 0x563bc80148d3f 0x69a003c007034d 0x440d3400d801a)) (q (w 0x69e3ac81a68023 0x61e2608331030d 0x2b32260c8050ed5 0xce40c746b387da) (w 0x19664018658831f 0x19c20d3c805034d 0x202433a46718e62 0x1a1640886848ceb))) (q (q (w 0x1a7a349c80d0d25 0x205400a469f8e1a 0x1b0e02089ea802b 0x61a1c0c4cb0701) (w 0xbc43c046c98d42 0x214041878d0ba2 0x1ad400b834907b2 0xf6200bcaad092a)) (q (w 0x1ad6042818d06de 0xdca366c2911235 0x2142c246cf8046 0x34003818c8da3) (w 0x160c36883d88e03 0x1c361cc85688da3 0x2a52392c09f1591 0x4723acc00500fe)))) (q (q (q (w 0x47417847698082 0x16bc4b484008ed7 0x1dc605081448edb 0x2bea3bac8af0b65) (w 0x14f453b47798206 0x25a61f58aae900b 0x27ae2c283ed0b11 0x17ba556c0ad1591)) (q (w 0x29c2fc4aaf8aaa 0x17ea053c1450156 0x164c5904acd860e 0x324061818e9613) (w 0x2cd603f83d89667 0x196c5a3c8890285 0xc6445885b29697 0x2d4e2b284f11163))) (q (q (w 0x273a5abc5490bdd 0x2d660068011000e 0x2a625adc1031585 0x30c14d4a99848e) (w 0x10ac5864b5d84be 0x2b44e64b0d8c32 0x2d860eb829896bf 0x2af25b1c25d05e1)) (q (w 0x110c5844b658142 0x1db6051876c9613 0x2d9e3cc85cd0f19 0xc625b4c5350ad1) (w 0x258c09f489b9136 0x2db6105854496d7 0x2845864b6f8a56 0x2dc60518400961b))))) (q (q (q (q (w 0x1db25b9c0210311 0x28457c476d855a 0x16ba5bbc42b16eb 0x2de64b386c5147e) (w 0x26025bdc495095d 0x4040a14b7d86a6 0x2e0624b835496ff 0x2523acc0850eb1)) (q (w 0x2e0e09c813500ea 0x148a5c2c0230841 0x1e4c5ac4b878726 0x2d6623285e88f27) (w 0xd3a5c4c5990f25 0x2a8a5c5c4870912 0x13ec2734aa387e2 0xbc25c6c3630a92))) (q (q (w 0xd8c2734b8f84ee 0x2e4e1bc85649723 0x22da5cac3070325 0x12f459848b78a9e) (w 0x2e6625e8522972f 0x9bc2c74b9b8a9e 0xf4c2c1426f8b66 0x9bc2d54b9d8b2e)) (q (w 0x2e7e2cc858484df 0x11ea5d0c3071281 0x248a23dc6690d22 0x17ec35746698a8e) (w 0x248e1b184188d23 0xc545d1c9330949 0x13bc1bc84e8974b 0x2ea646284a4974f)))) (q (q (q (w 0x12925d5c0ad0289 0x244456c4b0f961e 0xbf44c94ad98b4e 0x2e641c98b44975b) (w 0xdbc20f4baf897a 0x2ece1b2834e9763 0x19a25c9cb930831 0x14c45c98bb586f6)) (q (w 0xab41444b938a8e 0x2ee62bd85e4976f 0x7ec5ddc11705e5 0x2ee65dc8b44977b) (w 0xf625dfc1730965 0x15125e0c38d0016 0x2f0e295852303e2 0x12d25e2c1f105e5))) (q (q (w 0x10dc2574bc7976a 0x2d1427d84be9793 0x2f2e29885470cd2 0x1e3c5b38bc7002d) (w 0xa625e3cb070776 0xacc4584bcd84ba 0x1e5c3ca8bcf89e6 0x28c0d48aa897a3)) (q (w 0x221420184d70132 0xa842d986c512ce 0xd4c5e887830646 0x1b6c45b879509e6) (w 0x112c1bb837b0f16 0x1e0425a8423086e 0x5c3c6879b0ba2 0x1e5c1dd878f16ce))))))) (q (q (q (q (q (q (w 0xa8431b4aa9978e 0xc643bf80990c6f 0x2f1e08187790282 0x1e0c4da8b890bc9) (w 0x1ab433188e7178e 0x1e54381835309a6 0x13c428484850972 0x19a425b8b45175e)) (q (w 0x17443c08bb50a62 0xd0c583839f0f0e 0x1e2c2f68b67002e 0x1e3424c8727092a) (w 0x1c0e1dd878f1552 0x3dc07c8073012d 0x1c0e3818aaa8f2b 0x2c1c554c5310bd1))) (q (q (w 0x2ce43cb4aab9556 0x2aac38184a9077a 0x2db2381c3bb0f1e 0x2aae291852b0732) (w 0x107a5b6c0cb1761 0xb041904b8986ca 0x139c01481c6978f 0xa8418c4bd189d2)) (q (w 0x2f56299852297a7 0xd3a5ebc505069d 0x139a5ecc43d0866 0x13fc5c84bdb89fe) (w 0x139c1bb8b1c9723 0x113c223834e97bb 0x2f86169832697bf 0x15925f1ca831595)))) (q (q (q (w 0x14dc1a74be58a66 0x2fa616985c297cf 0x940ec8293038d 0x16fa275c41f09d6) (w 0x17a25f5c59f0576 0x167c2f34bed8a72 0xbcc040826497df 0x12fa5f9c2ef17e3)) (q (w 0x7742b54bf58a9e 0x159429a879317ef 0x2fee12d829e97f3 0x17025fec4f109ad) (w 0x93c1784bff8576 0x300e16285c29803 0x141c2b381dd0b85 0x8ea602c5310a8e))) (q (q (w 0xe4c45e4c07840e 0x302e20684e69813 0x2ffa594cb290b09 0x7c41774bff8b2a) (w 0x303e58b8bd0981b 0x502608c8a50d39 0x30442524c13813e 0x305e04c8420982b)) (q (w 0x30662ca82570b0d 0x2fe260dc3030629 0x14fc2f24bf98a8e 0x307e12e8aec983b) (w 0x16f42e1859517f1 0x11241de87970a0a 0x1c0c5798b67002e 0x1e5e13982ee8e07))))) (q (q (q (q (w 0xd3a579c1df0a1d 0x82c0fe4bf9870e 0xdac45a841e9843 0xd142ce8a88916b) (w 0x141c27c81ca9847 0x309e2ce834e984b 0x2dc2614c5390bc9 0xb1c6074b718852)) (q (w 0x152c4644c2b8b86 0x1e3c38187890bde 0x50c07f80a69193 0x26f401380f4985b) (w 0x30be29b85e8937b 0x225c2954c31869e 0xea244bc5510716 0xe1c5ea4c3386be))) (q (q (w 0x22fc2524bd58aa2 0xcee19d8672917f 0x50a61ac3450919 0xb041914c3781f6) (w 0x30ee23081409873 0xea261ec39314e9 0xe2c1d74c3f86f2 0xf5c063841a875f)) (q (w 0x310e2c985829883 0x741ab4c4587a6 0xf5c20d4c4789aa 0xdd61a183749893) (w 0x14c45da8aa3069d 0xd0c1a484509897 0x29a627d8a68989b 0x2a0a627c26105ed)))) (q (q (q (w 0x13e46154a838726 0x1dfc59e86da9857 0x17b425e8c2a967b 0x314633686be9857) (w 0x11842c38afb15dd 0x2bbe2e88781078e 0x26405680a11679 0x17443c08aef0802)) (q (w 0x259c34e88e70b22 0x16ba59ec4a50d2a 0x162c3bf80990c6e 0x11845778afb0282) (w 0x127c393849b0f16 0x1e243c685d10f02 0x30343c946378e06 0x2a7414d81d90572))) (q (q (w 0x2843bf86db04ba 0x18dc2008099015a 0x2cf43cd85d10f02 0x1a5c4738967115e) (w 0x1e2c252869d0d2a 0x2d9c3c6849f0e4e 0x18de38187890936 0x2adc1668c290f25)) (q (w 0x10a42c886db0b82 0x1e2c31b842313da 0x2d9c38187890936 0x18de3c788c9160e) (w 0x1e323bfc5311675 0x18dc3c7879d08d6 0x1e6e1f483da8f03 0x126c20f807f11ad)))))) (q (q (q (q (q (w 0x14c45ac48c986d2 0x139c1bd88e093db 0x140416a85c295df 0x15541af8bda967b) (w 0x2f6e17e831696cf 0x2bd2629c1d7038d 0x18de31b878113da 0xec23c0cc4709a5)) (q (w 0xf342004af586c2 0x315648482f0988f 0x315e05083cd15f1 0x30c262cc0a30515) (w 0x269c3c44c31928a 0x1e242a886370e06 0x22ac3bc46378e06 0x1e2621588b08e07))) (q (q (w 0x251262dc59f0b81 0x317625a84b30892 0x179a62fc5370bc5 0x16642f24c618b32) (w 0x16fc1f985a498c7 0x6740d0823e98cb 0x31a62be852898cf 0x16b2635c4bd11c1)) (q (w 0x1fc0c44c6d92fa 0x32c0b04c6f804a 0x31ce1dd87a698e3 0x79a63ac5c90f55) (w 0x149a63bc5f50c62 0x11b45d64c7983f2 0x31ee0fa82f2975b 0x86263ec3bd0f69)))) (q (q (q (w 0x10ec20f4c7f83ca 0x320e1de87a69903 0x264a340c4790d01 0x1ed2642c30908f2) (w 0xacc3dc4c878772 0x322e0fb82f69913 0x14aa646c0410315 0x7ec17b4c8f897a)) (q (w 0x10bc1598ba49923 0x324e46c8218974b 0x17e264ac89d0285 0x306a083c1070216) (w 0x4342fb4c1b855e 0x11fc1a74c978212 0x326e2578c998906 0x1ec4008800d0e9d))) (q (q (w 0x841108c52993b 0x32760038c9c98a7 0x327e1f983e90b05 0x327a650c1f705e5) (w 0x8bc1134ca3897a 0x329e1f483d8994b 0x2b8e57181cd0455 0x26fa654c49b0bdd)) (q (w 0x2f9453f4cab8142 0x32be0db84e8995b 0xbba658c3e91669 0xe541c64cb384ae) (w 0x9ba65ac52b0a4a 0x1ec464e426f98a2 0x3276167832698a3 0xbc265bc2c90645))))) (q (q (q (q (w 0x4540994cb984c2 0x13cc458408d811a 0x4d403a81389163 0x32f60ed81cc9977) (w 0x2dbe5cc84bd16dd 0x328c5ee837b069d 0x16125ccc4bd0a9e 0x89265fc2570b2a)) (q (w 0x2041774cc1836e 0x180c10c4cc385e6 0x331e0818142998b 0x1afc0c285cb0b1d) (w 0x215a320c26b0c82 0x172c2e387c904ba 0x33262ac83b08d7f 0x332e3a083c50e71))) (q (q (w 0x1352666c1a90435 0x9dc1324ccf8d4e 0x334e2ac88e499a3 0x335620c8c6f083d) (w 0x13bc27881a91439 0x7c0c64cd789ce 0x1aa426c4cd980fa 0x336e11785688d53)) (q (w 0x1ab266ec1e51989 0x6b426c8cdf8c7e 0x338e301821c99c3 0xc62672c29505ed) (w 0x1e6c20f495992b2 0x33a603e818c99cf 0x16242c1827704c5 0x2566153895899d7)))) (q (q (q (w 0x108420d837706e5 0x33be1de881e99db 0x8045074cf190aa 0x33d62a685ee99e7) (w 0x33de0c581890455 0xece19983350765 0x33e606580c50ec9 0x139c27781db038d)) (q (w 0x33f62a888e499f7 0x107a67fc89910a9 0x34061b584bb07d2 0x33ea4f7c55513dd) (w 0x30842914d0386c6 0x31436c4c218a56 0xda42774d058dd2 0x34261b1834e9a0f))) (q (q (w 0x1794685c3990919 0x15441d74d0d8bce 0x343e4f18866875f 0x2102688c1ad12b1) (w 0x236410b4d13878a 0x345e11b83209a2b 0x34661bd8379083d 0x179268dc5471841)) (q (w 0xbcc17885170d66 0x8401184ee8d67 0xa640648ce89a3b 0x6b44294d1f853a) (w 0x348e2c388569a43 0x13a257ac54b15e9 0x2dc3b24d2589f2 0x15c4f74d278162))))))))) (q (q (q (q (q (q (q (q (w 0x34a62a185e893df 0x1592695c59115cd 0x34be2a58d2d8a0a 0x1b42698c5370bc9) (w 0x160c698833717b2 0x1792698cc9f0b22 0x34c62c88d310996 0x9cc2648c290e01)) (q (w 0x34c42e08ab70b7a 0x16142c18337010a 0xe542954d318b22 0xef43e14d338a4a) (w 0x34de1dc87dc9a6b 0x172440e4d398fc6 0x286269ec82d1a77 0x17244244d3f8612))) (q (q (w 0x17244204d4190f2 0x35161dc8d4390b6 0x352669e8d479a82 0x1eb26a5c3b90fd5) (w 0x353e1dc8d4d9a42 0x27326a8c3bd1a81 0x2b44954d53813e 0x355e05689da9aab)) (q (w 0x10026acc3531955 0xee43d64d5b815a 0x17244164d5d8f6a 0x35866ae87a69abf) (w 0x10e420383551a91 0x327c2c18d310da2 0x35962e5885a9ac7 0x101c3684d678f92)))) (q (q (q (w 0x35ae0ee85be9ad3 0x327c6b18d691671 0x14d42924d638b06 0x2bec3a04d698a8e) (w 0x1f824d7c7b5135e 0x350a6b6c7f10b92 0x25ac1434d6f878a 0x6a46b787b5135e)) (q (w 0x2e041b6849f09de 0x3ec021818d071a 0xa841238d3105e6 0x35a454484cf0a56) (w 0x7c4699834f188a 0x246c55b82730e02 0xcdc2c280850b82 0x160c6b185bd0992))) (q (q (w 0xc1b88cfa92d7 0x25ac2f749af871a 0x35c61dc873892d7 0x35d63a08d738e66) (w 0x1f8a6bbcd390fd5 0x172439b4d79878a 0xe326bec7471af7 0x17bc179849b0086)) (q (w 0x14ac4b583450da2 0x1c0448d81f11a66 0x132455b85c104e6 0xcdc0428d630b7a) (w 0x35824b5c5850b06 0x35f404c82a11592 0x12d409484929aff 0x91c6bf4d81895e))))) (q (q (q (q (w 0x46c065818c9aff 0x246c1798d811afe 0xd141a185511a62 0x35a42a78a891a32) (w 0x9cc380891b03e2 0xcdc0428ab70b82 0x16f426485850b06 0x35fe4b585ed1ac6)) (q (w 0x1b426c0caad0e71 0x153c54483451afe 0x1c040f88d6912d6 0x16f448d82730992) (w 0xcdc6b185c1156e 0x246e2c28583010a 0x1a12546c5531519 0x358e431800d000e))) (q (q (w 0x35fe118822d000d 0x360e118822d1ac5 0x3616118822d0e01 0x1f3400680070ea5) (w 0x88c2ab81cc9b0f 0xef43e84223844e 0x62c0c482249b13 0x362e0d3800d000e)) (q (w 0x1d746c6c3b90d25 0x89401d8b729b1f 0x321c3d34b73844e 0x36461dd87c2990f) (w 0x28aa6c3c0111b0d 0x46c1794a2b893e 0x36566618b729b27 0xbca6c5c0111b15)))) (q (q (q (w 0x365e0f48d959b2a 0x3666398873d1b16 0x19c26cdc3bd0e65 0x4439e8007001a) (w 0xfdc2d14d9d8e7a 0x36862f48d9f8bca 0x1d5a6cdcd9b0e81 0xef43ee4da38022)) (q (w 0x1c0068da29b4b 0x8bc5b94da38fce 0x2f414f4da78a9a 0x153466d4da9837e) (w 0x16144f589109b57 0x36be2a682249b5b 0x36c6058811902c1 0x62a6d9c20b0ad1))) (q (q (w 0x153411481eb00aa 0x1f720f5c22f1b5e 0x36de3f18db58776 0x22fc2d74db9893e) (w 0x9cc14782d8917f 0xdb40154dbb83b2 0x36fe5d383709b7b 0x1f7a6e0c4bd09dd)) (q (w 0x13a26e1c7e906a6 0x7641124dc5897a 0x367c5f64dc783ba 0x221426a4d9f8a72) (w 0x372e1f583d89b93 0x12742f38dcd8b0e 0x296e52d85a29b9f 0x8aa6e8cd910f91)))))) (q (q (q (q (q (w 0xf1442f4dd383da 0x375e1dd882c9bab 0x36aa6ecc3bb1051 0x14e42924ddb8a7e) (w 0x154c6efc1ed1bbb 0x378e1dd87c89bc3 0x1d9a6f2c1e905e5 0x127c6394de78776)) (q (w 0x37ae1cd804c9bd3 0x28da2d0ca5b0b41 0x11b43914a378776 0x4643b34a5b88d6) (w 0x57a6f6c7c90236 0x1a4a6f7c49902d6 0x12742f74df1877a 0x37d61dc88489be7))) (q (q (w 0x10bc3754df7903a 0x34d43e84df9909a 0x37ee2b58a369a6b 0x15aa6fec5570bdd) (w 0x14c42b34dff8a96 0x29cc0148ce69c03 0x38161dd88409c07 0x5b4703c3bb1001)) (q (w 0x28dc5184e098fea 0x154c65a4e0b948e 0x383e2a784ec9c1b 0x2072708c5b70ad9) (w 0x7bc1794e138776 0x10bc1dc86e69c2b 0x38661dd882a9c2f 0x11e44274e179c2e)))) (q (q (q (w 0x385e70b889e88f3 0x11e652d84790e25 0xbca52dc3c510ed 0x386e08d815d007a) (w 0x5760ae8cd905e1 0x57266cc689188d 0x2854077415d9c36 0x387605b8a1581ee)) (q (w 0x1b9a70fc3c50dd9 0x7dc3cb4e21877a 0x46405881589c47 0x38360fb8e0c8163) (w 0x1ac2712c49f146d 0x7dc29546b18aa6 0x38a61dd881a9c4f 0x2072715ce131081))) (q (q (w 0x382a716c849077a 0xd142494e2f893e 0x11e42374e318686 0x38ce71884b288df) (w 0xc9a71ac1f71b8d 0x20c2c34e3785a2 0x388c1914e399972 0x38ee24a83d89c47)) (q (w 0x1e4620d879101a1 0x17b400f80250451 0x38f614e829919d2 0x38fe2e581f10e55) (w 0x154c0cd81a11b31 0x7b46b44e41841a 0x17041bd8b2a9c87 0x1041784b2b8b7e))))) (q (q (q (q (w 0x892722c27715ba 0x391e2f6820b041a 0x1cf439889451af9 0x392e279855c9c93) (w 0x1cda726c57d097d 0x3202727c7430b9a 0x152452b4c81892a 0x15b42a4851094af)) (q (w 0x167c2f2456d8ad2 0x1cca729c5311ca3 0xb441904e558776 0x3966283856a9caf) (w 0x15aa72dc5070cd1 0x14f42f44e5d8466 0x394c72d8d9c9cbf 0x39862e787429cb7))) (q (q (w 0x1792092c6130249 0x304455946138a62 0x2cde24a8b369cc7 0x1cda732cbd9194d) (w 0x22da733c4a508d6 0x3082734c37b06ee 0x6ec0db82630016 0x16242ca869b1b3a)) (q (w 0x12f42a787310b06 0x2e6c29b8d7c9cd7 0x2c5c6ce4e6d870e 0x39c628084e89cdf) (w 0x1a6c739c5d10e55 0x1cdc338838b0a56 0x27ac2a7873107aa 0x2c68d4e75897a)))) (q (q (q (w 0x13a40dd81b704c6 0x82c34d8d9d09fa 0x1cc45cd852b16de 0x1d1a68dc4bd0a9e) (w 0x165c6be4e778b92 0x39b41a78e750b06 0x1cf4398836d06be 0x174439b4e6d897a)) (q (w 0x2cc273cc72b1ceb 0xe341a486b50bd2 0x153c39e8731175e 0x11428e8e6d097a) (w 0xdc400283d89cf7 0xdbc1eb86709cfb 0x39f41a18b449cff 0x39ec2c489eb1cfe))) (q (q (w 0x153c398851d008a 0x86a5a2ce6d097a 0x1c9c1bf83a1126a 0x9dc29c8d9d036e) (w 0x2f042c185891662 0xd141b18ba70352 0x39b439983510e7a 0x153c5a28d330a4a)) (q (w 0x2e7473b437f897a 0x1cdc1c6800306e2 0x2d14699837f069e 0x12f42a7873d0e62) (w 0x166c68d437f9cda 0x27ac1e98b9d0b06 0x35c249ac4bd0692 0x1044204874115fe))))))) (q (q (q (q (q (q (w 0xd3c29985371662 0x1cc40018371126a 0x2e6c73687330e7a 0x2cc257fc4bd06fe) (w 0xdbc73f893517ce 0x2e6c25e873d0e62 0x14dc598493586fe 0x2d1625e834f1cfa)) (q (w 0x158c12b822903f9 0x2e6c1058b6f0702 0xd242a78d1d0a56 0x9ba68dc4bd13d6) (w 0xffc4b386c5076e 0xfbc07a86d70856 0x144c2c181e1078e 0x174c29885970e82))) (q (q (w 0x2d141ee8ca31a36 0xdc427884e1004e 0x2bfc49a8735163a 0x1cec397873d0e62) (w 0xd4425e854f0ade 0x2e6c3a28e6d0e66 0xef43a043dd86fe 0x1cee1de8a6287ff)) (q (w 0x16142cc85cb0e8d 0x75c6ce8bd104a6 0x7e40fd872b0e76 0x14ac5cd820b0e66) (w 0x2e9c736837906fe 0x24d625e854f07ba 0x3d436b842b0ed9 0x16241e38c6f00f2)))) (q (q (q (w 0x6dc3948c2104c2 0x16646ce81d90376 0x14ac5cd820b0e62 0x298e2c584bd0a9e) (w 0x10ac3b6829b0e51 0x31bc03c80f50dae 0x2cc448883c7010a 0x19c4368858b14c6)) (q (w 0xd9c5d38735126a 0xf741a2837706c6 0x1cf4398874506fe 0x39ba1bfc4bd0a9e) (w 0x2f045cd852b0416 0x12f42a7834306ee 0xdfc2ca85931cda 0x164c7368e7f1cfa))) (q (q (w 0xa473543dd86fe 0x82c6ce850109d2 0xdfc25e854f1736 0x6dc34d81fc8edb) (w 0x367428084e90052 0xdfc25e854f0e62 0xa412f8670926b 0x35c2531c4e917a2)) (q (w 0x2bfe3998371117a 0x9c5a2c29d04c5 0x13842db8aff000a 0x66c0f881ed14c6) (w 0xe543638741126a 0xd3c699876d0726 0x39b42a7873d0e62 0x16241bf85950b26))))) (q (q (q (q (w 0x172c3954395897a 0x16241ca83671212 0x1d1c25e873107ba 0x153c129896a872b) (w 0xe321eec4bd0b0a 0x374c6108e7d0692 0x1db625e85830a9e 0x36743b6825d1235)) (q (w 0xa458e850107ba 0x21433883671a3a 0xe542c185851cfe 0x39b425e854f0e62) (w 0x12f4698436786fe 0x104427f8370872b 0x160c7328b150b7a 0x2c001873d0e62))) (q (q (w 0xd9c0f9854f1a66 0x39b425e837f072a 0x2e9c14785c287bb 0x164c1a7837709fe) (w 0x36740f98d3307ba 0x1cf439882531632 0x153c1bf839506ce 0x39046ce43dd897a)) (q (w 0xddc27f8b17181e 0x1a6c2928d33069e 0x1cc42c9859504c6 0xc25e854f0e7a) (w 0xdfc1ca83670016 0x153c1ee896b07ba 0x1cea1eec37f097a 0x1ccc1058d9d03ae)))) (q (q (q (w 0xd3c1b18bc08e77 0x1cf4398852b1a66 0x27ac2c48e6d0a9e 0x1cea3b6c4bd07ba) (w 0x13a40228b9b1cda 0x1db40f98d9d0a02 0x16142ca839506ce 0x153c25e837f07ba)) (q (w 0x14cc27d834e86cf 0x144c1a18b6e86ff 0x27ac2ca859906fe 0x33ec6ce82530b0a) (w 0x1140fc81f31736 0x76c39e87310006 0x22dc25e854f09de 0x70c0fe43dd86ce))) (q (q (w 0x161404282570ce2 0x16646be44fb8b06 0x13bc1ee81a109f6 0xf7625e854f06ce) (w 0xf746ce81f11cf1 0x12f42a784ef03b6 0x39e21eec367116e 0x36742cc858504ae)) (q (w 0x22dc27781db0a72 0x12f41ee852506ce 0xd3a1b3cd7d0a9e 0x10c09043dd89fe) (w 0xeae1d683aa89f7 0x108c21385c30e89 0x1cee1608298875b 0x1db63ea842b0dbd)))))) (q (q (q (q (q (w 0x24d63dc842b0db9 0x524b5c4990969 0x170a531c6d90856 0x10ac3764aff8582) (w 0x10a442c4b1d884e 0x1ba25e0cb1d0df2 0x17ba607c831085e 0x303c41e4c6f8aa6)) (q (w 0x10a440d4bc19782 0x26544984d1b8dce 0x270e2ab89c2932b 0x35c620c83791595) (w 0x8926e9c22d0641 0x1f41334e41807a 0x8a2732c29d0532 0xd46f54e419c82))) (q (q (w 0x39ae09981390bd2 0x3672736cadb0969 0x1d0a737c239046e 0x76c1144e7b86ce) (w 0x4644ca4e7f83be 0x3a06066890d0236 0x464741c25505e1 0x132422985bc9d0b)) (q (w 0x3a1e1a384cd069a 0xece0c483b30eb9 0x2b72744c2d30645 0x26407b4e8b83ee) (w 0x4e401a804c9d1b 0xd2422941338266 0x102c6584e8f8686 0x26762a9899c9963)))) (q (q (q (w 0x2432363c5490d8d 0x126c538490d893a 0x3a460b78cb694e3 0x303a4f7c49f13dd) (w 0xcd461e4c0f963a 0x2a0e19b8a82987b 0x235a749c16f1d11 0x15244d848d78936)) (q (w 0x1c0600887009363 0x34022b9c5730c81 0x155c66046418936 0x34062a38e009983) (w 0x1ad2683c5551a0d 0x126c45a46b5866e 0x367e0d08d9e916b 0x24121bfc4cb06fd))) (q (q (w 0x275c59849058012 0x308e1a68c229663 0x2c52656c5471959 0x15645714c2b9856) (w 0x2cae4f18b2a95c7 0x2f92700c19d1c39 0xcf45e54be58a8e 0x387624f83b09797)) (q (w 0x18e031800300c9 0x19606a800501ad 0x148c29280450719 0x35e0d3870081ab) (w 0x2dba380c2611c71 0x151c5b44b6f8a9e 0x38060028e009c73 0x2eba740c49d1d01))))) (q (q (q (q (w 0xd0c5e54baf8a9e 0x31ae2a78c6a9797 0x27e270ec05b1c39 0xcdc5dc49f98936) (w 0x3a564f883209773 0x16126c3c7cd1b0d 0x2e1274bc9eb0b4e 0x11141b84b85803e)) (q (w 0x32f2222c8b7097a 0xc8274cc02909c2 0xeec3874e9b856e 0x3a7e53f8ad09d3b) (w 0x135a750c2bb0535 0x30c56344d786a6 0x3a9626580d49d47 0x3aa62638ea78696))) (q (q (w 0x1e4e15e82b70f25 0x72a530c8af14c1 0x159a755c267000a 0x21ca756c4c90996) (w 0x107a757c82d06a6 0x7045954eb186e6 0x30c12f829e9d67 0x3ace759829c9d6b)) (q (w 0x3ade2748ba70a25 0x214a75cc07f0b11 0x21fa75dc8250772 0x1b4275ec87309e6) (w 0x1140fe4ebf92d2 0xc8a760c5250a46 0x1a4427a4ec382ca 0x1a461fd809489eb)))) (q (q (q (w 0x19c257ac05715e9 0x1512762c05900a6 0x21ea763c5251a66 0x33da764c86f09e6) (w 0x69c6bf800d0022 0x5267bc22d0462 0x219c003800d0022 0x36fe6df84ee9aff)) (q (w 0x15a2765c16d0645 0x1ec08e4ecd8a7e 0x3b4608a82f09d9f 0x2f1a769c03b05e5) (w 0x1ec1784ed5846e 0x1ec0e582969daf 0x395439c4ed9800a 0x294e11c8a529db7))) (q (q (w 0x15a276ec0c10535 0x9746d64edf8a8e 0x3b8e29f85e89dc3 0x3072772c5090ad5) (w 0xbba773c53f0b42 0x120c53c4ee98416 0x307c0eb8bcc9dd7 0x218c2c6886a983f)) (q (w 0x16346b14eed90ce 0x340088015127e 0x20a22c6ceed000e 0x3bbe43a8eed877a) (w 0x63a778c3bd1059 0x131c003800d0022 0x3bd612780d69de7 0x195277bc0110311)))))))) (q (q (q (q (q (q (q (w 0x8c419046258c4a 0x47277cc2d10cab 0x3bee66182f30086 0x143a77ec9350f51) (w 0x13cc2d64c3f987e 0x7dc2a98d949dff 0xcd419f8bc29e03 0x13941d54bc38672)) (q (w 0x3c0e02c8a1a89cb 0x3c164f288ef0ce1 0x2fd62938bf50a51 0x9745e680250535) (w 0x6e477a829a9e0f 0x9ec2c24f09804a 0x3c3625287389e17 0x10844cd837714e9))) (q (q (w 0x23dc6cf4a758836 0x10ac6234f0f83e2 0x3c4e0bc83229e23 0x3c56010801f0539) (w 0x16921b0c3610755 0x8aa2d2c25d049e 0x1ec17b4f17837e 0x3c6e03d829a9e33)) (q (w 0x149278ec5530a55 0x3bd278fcec7041a 0x6fc78a82991cfe 0x3c8e063829a9e43) (w 0x3bd2792c1c10531 0x3c9e14d829d0376 0x141c794cc6515fd 0x3cb6067829c9e57)))) (q (q (q (w 0x1cca797c2311981 0x7dc7974f3186a6 0x3cce0ba83269e5f 0x28c50e4f35859e) (w 0x269a50ec2ad0856 0xb147794f378aaa 0xb5c2e04f398576 0x3cf60b384b49e77)) (q (w 0x34161fe80cb1a09 0x1bc400680110db1 0xa7279fc6f1000e 0x330a7a0c2c30366) (w 0x1c0c54f4383d2 0x3bcc74b4f458022 0x3d2616082bd1e8f 0x1d727a5c49b1039))) (q (q (w 0x208c008800d000e 0x20940d687a69e9b 0x17942b185be9e9f 0x86c44884d49ea3) (w 0x3d4e12882989123 0x241c7aac1010e25 0x3d441904f578286 0x1c0c58a3a9ea3)) (q (w 0x3bcc0d38011001a 0x288c7a884cd0b3e 0x3d327a8c321046e 0x4400680071bce) (w 0x16fc2e184ad0b3e 0x157c2f48d0f0646 0x8dc7a885610a96 0x157e2d48a230642))))) (q (q (q (q (w 0x158626484cb0ac9 0x3d526f3c5910b7d 0x151c51d4f51821e 0x69c779818b1eab) (w 0x3d662af82cb05a2 0xb2c7ac894d000d 0x3d66298855f05a2 0x14c47ac894d0019)) (q (w 0x3d662af82cb05a2 0x14c47ac894d0021 0x25362af82d10596 0x3d66056809f0dd1) (w 0x8dc2af8e110bc9 0x2a1a4a6c531129a 0x11b43b24a87835a 0x44003869f0ece))) (q (q (w 0x1c3b34e11801a 0x1bf27adc00d0022 0x1c1a082c105021e 0x2843e24f5d8206) (w 0x1ea27afc6df0e56 0x3d667ac86dd0142 0x358a7adc8511eb5 0x6b44ed4d638022)) (q (w 0x331a7b1c09f1ec3 0x6b44384f658c02 0x4c0904f678f72 0x2b41454f69801e) (w 0x3db635c8e4a9ed7 0x243c26a858b1531 0x22bc2fe86a70b5a 0x3dbe12b8b9e9533)))) (q (q (q (w 0x23da6eec1f11bb9 0x222c57d4f7183e2 0x3dce0f282169117 0xa72445c88b062d) (w 0xe6c2a24f759e12 0x2d405f818a9eef 0x216c2cc88569ef3 0x391476b81889ef7)) (q (w 0x9ec14c829b004a 0x17444204f7d84ee 0x3e064ed87389eff 0x3dea7c1ca910c35) (w 0x3dee42085cd0b92 0x215a7c2c63b18fd 0x1b027c3c85b0b8e 0x11344b546438c86))) (q (q (w 0x16f27c4c16b0d83 0x98a7c5c4cd0992 0xa3c1124f8d8016 0xd045984f8f85de) (w 0x3d327c8c339066e 0x161a7c9c2cd05aa 0x255c5124f9584ba 0x1f420d4957854e)) (q (w 0x3e660b5892e9f2f 0x8a2540c1a11501 0x17444174f9b836a 0x15405b81589f3b) (w 0x3e861e288309f3f 0x36527d1c64d121d 0x11c43364fa583ee 0x2b361818acc9f4f)))))) (q (q (q (q (q (w 0xf620adc15d02b5 0x11c4337415d8eb2 0x11d47d3447188ea 0x2c7e0e18b1e9f4f) (w 0xd3a7d4c1151261 0x6b426a4fab974e 0x3ebe48088369f5b 0x16fa10ac1a90429)) (q (w 0x11342e04fb189f2 0x12f40db8e709f67 0xdfc2b44e718aa6 0x3ede1c385269f6b) (w 0x14d466d4fb98a66 0x3cde79b883099b7 0xbfc50b8889120d 0x2b8c0148e1c942f))) (q (q (w 0x16244f583d89c3b 0x206c1dd88309f77 0x3efe139899e9f7b 0x3f0611483a709dd) (w 0x1f12508c58b1421 0x32f42b54f9d9f3a 0x40417e8c949f87 0x32f60108cbc9f8b)) (q (w 0x502188c88d0621 0xd3a446c88905d2 0x5c42594ee59dca 0x49430b4fc7890a) (w 0x185e282856a824b 0x29f2087c10f1695 0x16442f34fc98932 0x3f3616489b69f97)))) (q (q (q (w 0x50a64ec1691939 0x127c40d4fcf91ce 0x3f4e29c8b3a9fa3 0xd3a27bc4f709a9) (w 0x3f562b489e70732 0x2da2142c2850289 0xb2c1914fd7846e 0x120c53f84b49fb3)) (q (w 0x90c4874fdb8966 0x243a121c1ad1c96 0x13741d546478c8e 0x3b7a26ec1fd007a) (w 0x165c7d54fdd8a62 0x1cd27d5c54f097a 0x318c30e4fdf9eb2 0x3f561f88fd49fc3))) (q (q (w 0x1b2a3a4c7491035 0x59c7ed413d827a 0x36b66d6829a9fc7 0xa727f2c4bd1b7d) (w 0x51404c8ccd999a 0xaec162861c9fcf 0x81c10685269fd3 0x15ac2a08bd69fd7)) (q (w 0x22ec6664bd78ad2 0xc5c495865b0132 0x3fb604c892a999b 0x17927f7cbc116a5) (w 0xfac59a4ff184f6 0x94c2cc85870536 0x38f67208e3c966b 0x26246f3837b15e5))))) (q (q (q (q (w 0x3f2c1bd8b8a95e7 0x17027f9c9891bce 0x2fac2cf850f06f6 0x3fd60ef866897d7) (w 0x12f47fbc253173d 0x3fee27e86689ff3 0x170a7d5c5371f55 0x3ff616384ff089e)) (q (w 0xd3a7ffc1e10acd 0x2f2c4a250018a12 0x40160d98e64a007 0xb0427c823515d9) (w 0x402610c8636a00f 0x1f72805c2a90629 0xaa4382500d9a96 0x32844759008a01f))) (q (q (w 0x4046252869d0c06 0x4044809c4271c31 0x212a808c46f093e 0x405e2e490158b8e) (w 0x213c80cc5cd10f9 0x1724426501ba02e 0x406a80fc87f203b 0x52c808502184ba)) (q (w 0x25e45d5501182f6 0x40967b5864b2047 0x16ba4aac5d712a9 0xc5636283150bbe) (w 0x1a54252846b1099 0x1ee43a28bab1112 0x11ac55f45df90fe 0x4da814cbab204f)))) (q (q (q (w 0x2eac7334deb9bd6 0x196c33088890d32 0x1cb481487e09ccf 0x399e63a8e67146a) (w 0x196c4448bab1ca9 0x40ae1548b5ea053 0x40b63f887bb0e8e 0x2e822efc5df1cce)) (q (w 0x24ac1e082a3054a 0x21fc3a280ad139a 0x204c43287770fde 0x2e86213842512ee) (w 0xc62733c8e71755 0x283a814c2a92052 0xac408681090156 0x239c18c8143028a))) (q (q (w 0x1a7418383030cc6 0xc0e23584a51326 0x58c1fe8ba10bbd 0x7a477a4307a022) (w 0x3d040df84c105e6 0x3ec04c829b053a 0x13064f28143028a 0x15ac0df8e471e41)) (q (w 0x212442287650ad2 0x1a5425283c508d6 0x27941e884c11112 0xa740f2821487a3) (w 0x51407d809905e6 0x85630188e70286 0x15ac27885d70b55 0x12941e2846b1092))))))) (q (q (q (q (q (q (w 0x18dc10a869d0d96 0xff42508d7b07a2 0xf4410a86369327 0x213423584a50d3a) (w 0xff44c987450942 0x240df8e3c87a3 0x283e0fa8bba9327 0x2eee4c98ba1927e)) (q (w 0x213c23385cd04dd 0x21e41c7856b09e2 0x1a7436584a5078a 0x1d1c5dd8637042a) (w 0xf4440b886910fe 0x87c17943d193ca 0x3bd46d48299127a 0x2124422822f0466))) (q (q (w 0xb7c25283c508d6 0x283c2608f049777 0x2e845dd869d11ce 0x4052260c9e511de) (w 0xac45ca4ba19e0e 0x196c18c83171836 0x1d9401780a71112 0x21342388fa71742)) (q (w 0x279442187fb0ec6 0x81c17940a788d6 0x12925d0c23b172b 0x18dc10a869d014e) (w 0x29e1e884c11af6 0x311a5ddcf072031 0x2f3414e887d0132 0x24fc08b8ba103ae)))) (q (q (q (w 0x854347884f1776 0x18dc4f280a70e8e 0x29e6b683d10982 0x109c43f84272039) (w 0x58c18380a7814e 0x1292260d01107a3 0x22bc34c85af0bae 0xa8418c865d0cc2)) (q (w 0x306e0f48f8e8baf 0x62414f4e479b16 0x69c0088007001a 0xf1443c4f059dea) (w 0x21ac723822f1e43 0x21e45d0856a9c8f 0x16cc1e280fb09e2 0x197444488af0286))) (q (q (w 0x3c1472383190cb6 0x109c2eb886b0e8e 0x82409b45d78542 0x3e3e07d8e4785e6) (w 0x196c4448fa78286 0x175c3a28d7f0632 0x1f82808c17b0542 0x391c07d8143204e)) (q (w 0x1fc43f78da3084e 0x40460bd90110e5a 0x35b2809d0130949 0x404c34e86630632) (w 0x404424f816308de 0xb0c07480e30542 0xc1e26083070572 0x13060a288fb0439))))) (q (q (q (q (w 0x82c17948fb83ca 0x40664558afaa023 0x407604c81a913b5 0x350a5a5cb4b0631) (w 0xcbc2024307860e 0x2eac63a50278656 0x95c425489d913a 0x40c62ae8848a05f)) (q (w 0x108c2e184f10a0e 0x22244f48695094a 0x1eac5d590338c36 0x40de7c18baaa06b) (w 0x40d481cc1f101ad 0x22742ee85db05e6 0x278c2e485c7205e 0x18da817c30705e2))) (q (q (w 0x12f40fb88471202 0x40ca81dcfbb05de 0x1c6aa85dd0bb6 0x19ba819c5c913c6) (w 0x129481ec4250782 0x7fc2fd83170bba 0xa2481981d10546 0x212c81d8247051a)) (q (w 0x171c49e88430ec6 0x45416f83fd0b92 0x196c30d863b0bfa 0x258481388890d2a) (w 0x2b407d8afb0c32 0x11c623884a4a067 0x40ea81fc2a50631 0x17242e3884b04ae)))) (q (q (q (w 0x2bec30d863b2066 0x31d408a80fb07fa 0x3d2817c307205e 0x40bc6bd50338846) (w 0x2a9c57d502f82c6 0x40643d54aa7815a 0x13281dc0fb0b92 0x82401b80d70696)) (q (w 0x40ec17882f3026e 0xb3416a80e91af6 0x58c183902f0542 0x1896312830c81d3) (w 0x3b1a19dc33b06b1 0x17042e1857d0a0e 0x2af622c8abc9af7 0x35c6bd8423094a))) (q (q (w 0x7fc2e6887d04ae 0x2a9c15183170c4a 0x21a416f824705da 0x1a54056877b10d6) (w 0x2bec444865b207e 0x40226bdc7bb01f6 0x35ec17781e503ee 0x3ec57d861b0c76)) (q (w 0x222432d8bd30f76 0x48c07d8afb109e 0x35ee3dd81630e8e 0x40260fb90370c6d) (w 0x58c3a382f303ca 0xc1c0748d7b0f76 0x172412e901481d3 0x2f42e4893c9af7)))))) (q (q (q (q (q (w 0xb1c16f8d7b0536 0x76c7238ef49af7 0x16fc07280eb053a 0x3ae16389e30b82) (w 0x391e5368e47000d 0xde1798037026d 0xd040488e47031a 0x278c12780eb0b4a)) (q (w 0x35ec17882c713ca 0x213a6bdc0e9060e 0x279408b893f1776 0xdc49f4bbb858e) (w 0x3ac2d280911c8e 0xb1c4f289e3049e 0x3a46bd8bbb05e2 0x14ec2934037860e))) (q (q (w 0x3ae1a98a2881d3 0x2c3a183c083194d 0x30642e083c70846 0x3e0c0a2453b8b2a) (w 0x15fc2c0891a961f 0x35ee1238aac9777 0x384a723c13b02f5 0x17240bd902f893e)) (q (w 0x37a4394503b806e 0x1d1c24f8dd69bd3 0x2eaa723ce472083 0x40ec7235043957e) (w 0x7c40744037806e 0x40ee24f8db49c8f 0x8aa01bc0371ad9 0xdc6a1504580b2)))) (q (q (q (w 0x45c05e8766806f 0x411e4f282f10536 0x412612b8ef901ad 0x26ac7d8857d09d1) (w 0x2332825c87910e6 0x109c821504d9cde 0x2afc3bc5043909a 0x21dc38e904f884e)) (q (w 0x12944618cc6a0a3 0x25dc38287ab1187 0x1ecc27c87b4a0a7 0x396611c8e58a0ab) (w 0x1c8c3dd904f109d 0x30ac424504f90fe 0x6b41e28423108e 0x17f434a828d094a))) (q (q (w 0x18dc5d586191112 0x374c8245057815a 0x171c3d5884b20ae 0xb4c2d48d0f0b92) (w 0x390c06b5049848e 0x6b4283857d0c6e 0x108c8258be90b82 0xa3425288790352)) (q (w 0x95c2fe8695078a 0x1de443e86191112 0x1eec42780ad0b9a 0x343c23790490e46) (w 0x412612382d30b52 0x3eb2825c3bb1049 0x1a842788847030e 0x21243368be91856))))) (q (q (q (q (w 0xf141e08423084a 0x22243538695094a 0x210c31b8bab0c32 0xbba7d6c84b0ff6) (w 0x1eac7d6905783ee 0x21e27d6c5c90b8e 0x14ec1e2877d1cb2 0x213c05685cd10fa)) (q (w 0x26342378fad0f76 0x35f4169816f2092 0x410c3d5453b82d2 0x410e82785c91f5b) (w 0x5bc29d8d7d08de 0x2e54190453b82d2 0x413e722800ca093 0x2fa456881db0ed6))) (q (q (w 0xa6c14c898d01ca 0x278c4f2816902de 0x408429d5059857e 0x171c342505b806e) (w 0x25ec0ed904f127e 0x39405e8be915a2 0x416c14d8299131a 0x14ec15f89e513c6)) (q (w 0x1b4c252504f806e 0x21343b2842715ee 0x264237901b0b92 0x2b02369d0210536) (w 0x213c2138ac18206 0x11bc369872310fe 0x408414d8099017a 0xafc4f2816f209e)))) (q (q (q (w 0x4132369c0370a76 0x2f4646504d849e 0x413414d82f105de 0x5a436987310642) (w 0xdc29d82bf13ca 0xf142138876806f 0xdc6a1453b894a 0x22742ed9034806f)) (q (w 0x176e2e489e301ae 0x7c42ed82572035 0x40243dd45db88ca 0xbcc0f28d6d0bb6) (w 0x176e01b817b0252 0x17c22efc9770bbd 0xaa434346d38782 0x1eec43f80ad084e))) (q (q (w 0x109c42646878fe2 0x177a804c4a5113b 0x402434e88e71756 0x176c34383fd0b92) (w 0x35f401b8465048e 0x109c1548c148bb7 0x58c24745df8e8a 0x40d609482f08d0f)) (q (w 0x1a1c2ed904f82f6 0x7c462845db806e 0x5ec09482f31af6 0xb3415080370d0e) (w 0x123a6bdc5db05aa 0xdc6bd905ba06a 0x1e844bb8c149af7 0xdc23283fd155a)))))))))) (q (q (q (q (q (q (w 0x176c6bd82470542 0x1a743318a34982b 0x367416a85de9af7 0x119409482f31c7e) (w 0x1ca40bd872d0e8e 0x176c82d8273182a 0x16922edc0370d0e 0x85434e45df87ee)) (q (w 0x3bd40f48637094a 0x108c072829d03b6 0xb1c68785c10b7e 0x176c2ef84650b52) (w 0x177e01b812905e6 0x175c12e85c710f5 0x38c01b824f0d0e 0x176c2ef83d10586))) (q (q (w 0x30540f88da2982b 0xdc09482f3049e 0x176c2ef83d10586 0x1fc42eb887e982b) (w 0xf4407182c3182a 0x93c01b86870bbe 0xdc343817b0bb6 0xf4601b8687209e)) (q (w 0xdc34389c50bb5 0xdc343904f07a2 0x175e0b7848e87a3 0x1e3a1e8c03707a2) (w 0xbcc0f281f7206e 0x1a1c1e887390252 0x1a1c0bd45db806e 0x1eb22edc5db006e)))) (q (q (q (w 0xf4442d85db0d7e 0x175c01b8687209e 0x11ac7094037806e 0xdec22943d1894a) (w 0x17042df83f10baf 0x288464486dc8bb7 0x288453386e08bbf 0x271663a87ba8d0f)) (q (w 0xff47ac80a30dad 0x299e0f88d689443 0x8a260ac3bb1a75 0x3d12580c1b31602) (w 0x99263ac1a7001a 0x4540948bef1f96 0x1cdc81b87aa9913 0x3d843db4d3b8c6e))) (q (q (w 0xb5459e898910de 0x18dc2e681f101ae 0x167c16685c09c7f 0x127c644817a9e8b) (w 0x1eda827c5ed006e 0x35c16a89890b9a 0x3d1471f80ad03e2 0x4dc29b804c9c7f)) (q (w 0x994105800b0112 0xeb282dcfcb0bd2 0x23321d6c2d50a16 0xeb406b82071d9a) (w 0x416c71f87311716 0x253c17981e51a76 0xeb62118f450bda 0xeb269dc5cd0fd9))))) (q (q (q (q (w 0x127c0bd849f1912 0x11ea1d6c5ed006e 0xf046ad84a507c2 0x186444489610d2a) (w 0x1eac42187fb1756 0xbcc4a78e3ea0bb 0x417e2c886d09c7f 0x2e2c19c801304ca)) (q (w 0x143a830c49b20b6 0x241998cfb0a62 0x167c5c585bf0672 0x41840ce8bef1ca2) (w 0x38fc227844701da 0x48c4a782f320ba 0x2cea076c5d30bda 0x3eda685cfcb1a16))) (q (q (w 0xce45ef8e3f8a6e 0x126c2f685910da2 0x5ea7dbc9e3088e 0x413c2f6803701da) (w 0x40e2076c49f075a 0xc6415085c30a16 0x2e2c252869d0cc6 0xbcc7a2905b08ca)) (q (w 0x2e2c5f79060a073 0xbcc81c844f088e 0x5ec24f87310e7a 0xdc24f904f01da) (w 0x3f2a076c3ad0bda 0x311c25287ed08ca 0x186444489610d2a 0x2afa81cc0ad1756)))) (q (q (q (w 0x1f8255fc77908da 0x3b439687a12072 0x17b401b849f075a 0xbcc0f2903681db) (w 0x1eb42f680371912 0x18dc076873902f6 0x244b740ed893e 0x170c285834f01ea)) (q (w 0xeb616a849f0936 0x2419988a30755 0x14dc28e83ad17be 0x49c105859d18ea) (w 0x253c5f785e90bce 0x127c81a82f105de 0xeb655b8ef2824f 0x25be008800d0239))) (q (q (w 0x2fe6291833517f1 0x1c7a81cc5cd0e85 0x49c0bd504f8b9a 0x17b401b849f01da) (w 0x14b429f903081db 0x15a442450318bd2 0x4a42f08ba1078a 0x2e862f6819b2062)) (q (w 0x2e8477a850711e1 0x278c31b82150d7a 0x2e862e184f10b82 0x7c4179812917d9) (w 0x416e2e68874a063 0x41762e68bbd0d09 0x2e848188ef514da 0xb1c12e89e513c6)))))) (q (q (q (q (w 0x9742118e4f1743 0x173442b5061893e 0x4184832c84120c7 0x3b412e85ed006e) (w 0x3bd40eb8dfea0c3 0x17a42f3853f0b6a 0x12941e284651092 0x37fe4f182150d3a)) (q (w 0x37fc8188f0920b9 0x18dc5d080e5053a 0x97416389e513c6 0x37fe12e90649743) (w 0x17b401b90611742 0x127c12e8e4f01da 0x76c0d34ba181da 0x17a40c585c30416))) (q (q (w 0xbbc4c880e517de 0xa6c14c8a8f206a 0x27942f680371742 0x149a076c0ed058e) (w 0x17b40f885391df6 0x3b40bd4ba1893e 0x172441f40ed893e 0x41862e6883aa063)) (q (w 0x196c18c82a11fe6 0xbcc0f282191176 0x32263fc88351912 0x40c4644825d20c1) (w 0x111c6854c898c6e 0x173441d90679312 0x1572834c49b105e 0x32240bd45ff8bfe)))) (q (w 0x3b43ef849f105e 0x40c44174c898936 0x41b624d80ed20d7 0x12940d68dc90d29) (w 0x12e421184f1106e 0x26844c48de7072a 0x1ea431b85cd1076 0x41be24d882f08da)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,1116972981198831736),(11,1094498417932353582),(27,623993719151244479538979348567),(49,113261375897743),(50,963870386419859607),(70,8117409665079062012051),(83,188591443184454655795574771870929571377807063530610775),(88,6899802946929194852494),(106,1071986468854546636),(107,1026919683100868776),(116,1071969424813433002),(117,108202661326189092844003375),(118,41376765180740551035142611703417741399),(130,711654509138894875),(131,123615100291544634567647238),(135,176477723648031),(146,1292583674616979482),(147,344407132068848435846063369252892113608857),(153,8117486221324924985492),(158,207260022423574),(173,8191228169869826711706),(174,8486466160789045043374),(194,11289920815357093109778),(195,23757471843),(196,873790146729820294),(197,873792345753075846),(198,873796743799586950),(199,124804368777350),(201,14905419600110310195234),(202,873791246241448070),(203,873793445264703622),(204,873797843311214726),(211,107214464712872),(216,10847144912192706764806),(227,819750800968704134),(228,1035927981531660455),(229,1035923583082487942),(230,1035927981128999046),(243,1342104577746755594),(245,72844938756707060769087634),(254,837765199746654346),(266,15975722642130141044767),(273,55012618834602977764950150),(288,131954281685166),(289,299615645646426766220475121711),(294,12470512453668838203410),(305,837769598330101906),(306,1089971177462849682),(307,1089973376486105234),(311,62476231120297846563905720427876024386),(322,1288060833200660511),(385,170161290062386626823362795004968837595167),(387,119311374639259),(392,2398346976348290105366),(393,1441220604597854264),(394,1020159311048953521966351392824),(413,252569994259112268749135691782),(426,1818831),(427,1468220762757849094),(428,1468229558850871302),(429,1468229559387742214),(432,932356187030143111),(435,133606166216734),(440,963883583378350214),(441,1035941177416278150),(442,8486502190685307379906),(447,8892398124748299206850),(448,5111756551216299013700069774164103),(449,134156727935186),(450,1486237360156401674),(452,569519823323580325634753282182),(454,113263389532298),(458,139104933011687),(469,113813011087502),(470,9187577551825501847724),(471,122059683381387),(473,52896666536813259746492494),(488,1585380326921478232),(492,117661972979858),(493,133055135768722),(494,75264229494205887253414082),(511,131951999180830),(536,4665511348960878666577369881968834),(546,73451025236729929615917256),(567,138553498763357),(568,123323420671525002857349186),(572,138548934877277),(573,307039356319764441765379588124),(583,138553499295900),(584,1860035030454681622),(605,968389382498336903),(607,16242229475),(608,211692274780987414),(619,13208337187767973437478),(622,4726373434563167179472825352552619),(626,8523418192982236782734),(629,4706091024657837519533771406647470),(634,297137347494842329581366870050),(635,891425031574052344718489354278),(637,914332989542064274),(646,1117024664621465768),(647,1080992019110232232),(648,1117020816129196200),(649,1117024664621220008),(663,307042076661049923723839471650),(669,12987624852547017867351),(674,1135039063399170220),(687,1139547611097211064),(688,16175186149),(694,9150670557825929183400),(697,1819518576525467666),(710,76171477310752275358351477),(711,13724936101522781667380),(720,1117027414004564148),(721,1117027414004367540),(722,9298262511619103187123),(723,1135043461982617780),(747,8597191663976556691608),(749,75264635291046463315312792),(751,1116992773347090489),(760,247613398103490317664657686534),(761,14499438098204019736582),(762,14315123789751604543522),(763,14942159955973048975366),(764,15089733908562725388294),(765,15089887040847405711394),(766,3449143),(767,176479200444520),(768,19260629030),(769,3547439),(770,20871389240),(772,3318025),(775,3449113),(776,3547417),(777,16980541681),(778,227061700878367),(779,1121528814339956912),(782,963869287847886934),(783,13023811191989384503318),(784,14647165183078376472610),(785,2434136757675242939008448914014232),(786,2515266397298923014271456770277404),(787,3187043),(788,3187015),(789,1004405532986228875),(791,3350823),(792,3186987),(795,1425454),(797,3481903),(799,29058523174),(800,968391031765778567),(801,3055923),(802,170980568432728),(803,36572404367797585227104294),(806,3547447),(807,8191286716664982528139),(810,106115221545129),(812,80273610948709),(817,3547457),(818,3252551),(819,9150454355355659141272),(820,16980517096),(821,3318099),(822,1824012830304206914),(823,1837523629186318402),(824,711649014735487006),(826,1035908187906162790),(829,3383631),(831,3481935),(832,4612122915974116999197),(834,1089951383434608754),(835,1116998270905163831),(836,188572754477144),(838,3514711),(840,1103480874954039442),(841,1080944184179867760),(844,3514721),(845,8965991420966903046278),(847,702641815480746012),(850,4464621031976145272902),(851,3449191),(852,1400676115538296870),(856,102816082608270),(857,9335169525410422022298),(858,8523350641186648252554),(859,3088753),(860,24763703352),(861,1085473625417785504),(863,1008906933858443360),(864,1121520013012099225),(865,130857722667147),(867,136905372827879),(868,27112915043),(870,837771247530205330),(871,1035941177416278159),(872,1099011914909532372),(873,247617327407551970388828307462),(876,684627416971264024),(896,134156727574675),(897,27506272422466404982448157),(902,1085498366912733360),(914,252231819058208793),(925,1121502422369714342),(932,5132014198391760184254888191639630),(933,4464634531777360658457),(935,819735405792378934),(937,837749804301860922),(939,864771402066083904),(940,1035943925054292115),(942,927821796849270862),(944,1747451636638908482),(946,80273610948698),(947,1008886590141939808),(948,770202408169201810),(949,6899884011172933025930),(950,9150422813659485626426),(952,157236001497113),(954,1896081970556502072),(956,10551947485560401289245),(958,1135006073687965820),(959,139104933011697),(960,108210888601076362436591694),(964,4464580488032076365849),(968,549710667370013839713662861458),(969,7121276478999942758446),(970,65289816507438526505386137),(971,102816753819818),(973,133055471313042),(1026,626472622171621152806246392008),(1088,1117005965339533409),(1089,1117015866715603057),(1090,3383655),(1091,2941249),(1092,3383583),(1093,3210026235790281138202),(1094,1860019085119840278),(1095,252231818856939542),(1096,468430992672415782),(1097,197365491646502),(1098,3800470670434248286250),(1099,124259713802379),(1100,9150621011627119288416),(1101,23018872888),(1102,1116946039942357079),(1103,9150666047626010296409),(1104,1288079525166702614),(1105,783720354011013254),(1106,29058670648),(1107,24092614712),(1108,2941215),(1109,19260776504),(1110,12550815771),(1111,3449209),(1112,4464621029226359300152),(1113,544999333566095416),(1114,1071975473000079495),(1115,133606233923782),(1116,8412692696941886718105),(1117,3383599),(1118,136904298954967),(1119,4464634536726975152184),(1120,13872496542763753201752),(1121,3579082731499055996957),(1122,23689682966),(1123,3088695),(1124,1040450275608486035),(1125,1697914241036337190),(1126,131951999328286),(1127,28186255416),(1128,3481959),(1129,824256599686439062),(1130,100617260703894),(1131,1040450275608510671),(1132,2629935),(1133,15973843139),(1134,1071978770998050887),(1135,127008023109834),(1136,614090803816416130059610947782),(1137,3023207),(1138,1071978770997665931),(1139,3547423),(1140,1360143716006092842),(1141,12550619179),(1142,1360244330178404383),(1143,828762948495417479),(1144,16106922074),(1145,508966138500472874),(1146,12550750235),(1147,133603213631658),(1148,1080949679992873053),(1149,770141377353998358),(1150,11806618818198368641080),(1151,131953878376506),(1152,166033168457775),(1153,828762948696744083),(1154,68916963040788673358667911),(1155,157236270161951),(1156,8965991420966902775942),(1157,932354531118497878),(1158,968374535870169230),(1159,11437526296992653131814),(1160,1135043461982617785),(1161,4464621031976212299832),(1162,20334239770),(1163,166588562423839),(1164,157233854013465),(1165,1121530463943147702),(1166,139104596893867),(1167,1013416029701980302),(1168,725165861937872960),(1169,8523395679932775022793),(1170,1121523864993988761),(1171,1139547611231568050),(1172,1139543212849643722),(1173,35738154688534),(1174,9334921798841869369497),(1175,1013431975439237273),(1176,963850593868234838),(1177,2892097),(1178,9150404799260976144438),(1179,138550948094010),(1180,16912957498),(1181,2064579),(1182,707150362641645626),(1183,1134987379708313724),(1184,247613398103490327562007412770),(1185,76472970819346635487969433),(1186,9335079445721964413122),(1187,1139531664957218976),(1188,5866722219609308217422),(1189,21542330406),(1190,139104932995265),(1191,2072805),(1192,64080595611984007657504902),(1193,3383607),(1194,37783396393906147640705080),(1195,292764215704494102),(1196,292764214899187734),(1197,2810167),(1198,1292563883072208918),(1199,16980418780),(1200,3449175),(1201,2810143),(1202,3579060201952221806617),(1203,3383639),(1204,133605831188693),(1205,123709554950303),(1206,1292563332980850710),(1207,68915413320611903885770907),(1208,106114617548960),(1209,9150548936445525671993),(1210,1040432131183337622),(1211,9150593984536427307062),(1212,3514655),(1213,9187573042176412975271),(1214,9150593972441799458873),(1215,68008792688825782694953014),(1216,3247018808625449877526),(1217,7121285487298574753916),(1218,130307363135666),(1219,8191196629828960985235),(1220,1139547611231617208),(1221,15973753047),(1222,869297544769192109),(1223,16309330098),(1224,12550815883),(1225,71939314343690258917744775),(1226,67102135172563114608607318),(1227,842260551895662682),(1228,1071959527463968934),(1229,122060220686486),(1230,129755929600175),(1231,132504104665263),(1232,1139547611231699122),(1233,133606502359210),(1234,35738154819622),(1235,15973753039),(1236,170976138706966),(1237,9298280537558256320614),(1238,1139547611231748312),(1239,39549218670833273644074863079810580654),(1240,1085494517078286505),(1241,2941271),(1242,132504104575136),(1243,123708011643033),(1244,123708011634841),(1245,71939277553793149131014278),(1246,569517707961641409315949715604),(1247,396364600662286358),(1248,3247018808627060531226),(1249,1040432130981970062),(1250,16912924726),(1251,1134992872366907451),(1252,130857387450534),(1253,13208413754460270542886),(1254,35737886253078),(1255,783706608773414958),(1256,121508115734677),(1257,116560246309013),(1258,1008892084880662555),(1259,16309330130),(1260,1013428127551529110),(1261,25841073643542),(1262,1085498363892539559),(1263,8781519474430888452238),(1264,102816619602090),(1265,16711983288),(1266,842274297670213779),(1267,1085498366644265136),(1268,3481969),(1269,133605831123122),(1270,16980516957),(1271,127007485845639),(1272,1116994424628682904),(1273,35737886384166),(1274,27649384504),(1275,132507124637865),(1276,1071974922706862215),(1277,8191322730068637335705),(1278,1116998273120780461),(1279,864792845160399020),(1280,130856783569091),(1281,1035927975893524519),(1282,12550750259),(1283,12549775403),(1284,131955757424726),(1285,8781650092012610896007),(1286,102816753819802),(1287,102816082534539),(1288,1693488165703065656),(1289,7969714103204348854407),(1290,55617229250801190030196882),(1291,562999985562935327),(1292,35738154819626),(1293,71939277553780504478728327),(1294,4464580488031405129753),(1295,292764765796057110),(1296,6715326495140123959319),(1297,132504104665257),(1298,175926222970905),(1299,13872496542762075086873),(1300,13208332681418425950255),(1301,932333094467453063),(1302,16980476021),(1303,130857051578507),(1304,131956428505167),(1305,130857051480203),(1306,175929981149239),(1307,16107815009),(1308,13872496541113814548536),(1309,1139543212849643690),(1310,1103505068840812700),(1311,16980344949),(1312,139104597450972),(1313,7084261359569871495198),(1314,1116999922856960055),(1315,131956429406286),(1316,2398346976349900914710),(1317,2066283061724846440470),(1318,139102986346675),(1319,16979501149),(1320,1071952929991499918),(1321,132504104657065),(1322,16980344941),(1323,132506990731465),(1324,133057014022241),(1325,136355548954721),(1326,8264825944947636494359),(1327,1441257444075831320),(1328,1896143544348508216),(1329,74959009283906837427200087),(1330,3023191),(1331,132506319282349),(1332,8892402627248079364297),(1333,8191327264457946112150),(1334,100616656593031),(1335,131954280882240),(1336,1040449725315760270),(1337,999917328870465671),(1338,68916963067816319242567830),(1339,74962293218737005958824136),(1340,8412728726839155589314),(1341,123709555335328),(1342,1013431976714297501),(1343,9187505493132019597506),(1344,1116998273120706712),(1345,1026942225236975816),(1346,13872496542762007986201),(1347,31435871654542306642878486),(1348,75264635363109006095352008),(1349,1121515066820534441),(1350,96218408665227),(1351,101167352135815),(1352,28521652266),(1353,69519986937908557633470598),(1354,8486326530506415587462),(1355,1080970025589129376),(1356,8539496118570289373311757392994342),(1357,16106864719),(1358,1094477526070509718),(1359,1094477526070542490),(1360,106115154387104),(1361,139104060383445),(1362,2029367053930761338902),(1363,3209985700644520189978),(1364,16980517084),(1365,9298240007917235052746),(1366,391843957598208031),(1367,15503966415),(1368,1013412731167121555),(1369,1585320401323089945),(1370,1121530462063894697),(1371,136905573990569),(1372,13208413754460270772294),(1373,16107044923),(1374,28110883009826141495312406),(1375,29319808829440772280672285),(1376,29319845736440266727071766),(1377,1288077324264357913),(1378,1094498968359362743),(1379,828762948898046099),(1380,252231819058208790),(1381,569519521424225367597751271618),(1382,123617277192009961460531234),(1383,1693488165703065688),(1384,1121530462130938039),(1385,1121528814340202672),(1386,1121528813870375088),(1387,106115221397657),(1388,623996742240588306150480822446),(1389,8412728726838417309849),(1390,134702725243050),(1391,1288061931101593622),(1392,1040449725517127830),(1393,69520872399639044158505094),(1394,1139541562776740045),(1395,1099011914909311159),(1396,1544765462205054998),(1397,123709555220639),(1398,8486331036855090659496),(1399,614090803816416130059611087046),(1400,23018594326),(1401,76473745663680668939780273),(1402,8892330556458223788167),(1403,1094477526070411403),(1404,396364601467592726),(1405,1288077325875011610),(1406,8892402627248079167657),(1407,1121523865061171383),(1408,8781474434036165427342),(1409,1004398385086341166),(1410,1035925232752582790),(1411,16912859182),(1412,9187573055923462873301),(1413,307044495029306091031446962228),(1414,10588976081698453446681),(1415,25841342078998),(1416,869295345343209638),(1417,950360688727310483),(1418,1892574),(1419,9187550532427432263849),(1420,9187550532427431993513),(1421,1121529913046130869),(1422,1008889887535603799),(1423,8781690634858376061063),(1424,1121530463808970968),(1425,1121502422369616022),(1426,1139547611231781084),(1427,1071986468586119307),(1428,75264598406563314047271062),(1429,9187577558973266985127),(1430,1121529911972389045),(1431,5030592245946530158944270576828599),(1432,9298276039463033012434),(1433,1022417731398590602),(1434,76473524203658295884832949),(1435,616563661100750440629039333570),(1436,1974494),(1437,139104933011692),(1438,1121523315305160857),(1439,1085498367919341741),(1440,11437373169657520209951),(1441,9150670557827942875336),(1442,56221839824645732097507474),(1443,27716214810),(1444,1139544312227045589),(1445,35737886253082),(1446,123709958037664),(1447,102816283877533),(1448,76473561164708137047490754),(1449,72846562344876531941646392),(1450,123709823844559),(1451,16175128798),(1452,16980475997),(1453,10551947485558790660121),(1454,1094475876803010707),(1455,391848905467682847),(1456,828762948696940713),(1457,133603213631642),(1458,3247018815222519644185),(1459,1121523315976560841),(1460,132507124498605),(1461,188568324751382),(1462,8523395679932774604935),(1463,9298253519815964197066),(1464,12618009843415447429145),(1465,71938244396500788295458962),(1466,396364601467592729),(1467,544983389170819097),(1468,12655605966224877092920),(1469,123709823844567),(1470,31133086873890274500886550),(1471,157234122448925),(1472,1843407),(1473,66498742309027761852973196),(1474,999917328870269063),(1475,1071986468854669517),(1476,8191327264457543041159),(1477,9335079443521531822237),(1478,1085494518957662409),(1479,134702725243034),(1480,9187550532427432255689),(1481,9335137990867450216649),(1482,102816216883354),(1483,76171477315283916290687186),(1484,601708682971470254828078858434),(1485,133606502359242),(1486,1139544311555875029),(1487,1139544311555596466),(1488,9335056917825940988060),(1489,176478126571608),(1490,4464548965583463874585),(1491,1071983720075436198),(1492,436899747295649814),(1493,157236001693727),(1494,3579078226248617910301),(1495,8966180596343327277250),(1496,8523395679932774531207),(1497,68916704772860842610278535),(1498,139104395927753),(1499,11437526291494759243798),(1500,76473524280231585990164684),(1501,1121529912039489715),(1502,12550643851),(1503,1013431976714576029),(1504,1117015867252736089),(1505,1135039063466205371),(1506,12550774938),(1507,136902151168176),(1508,1013431976714756297),(1509,1139543762806620361),(1510,1094477526137757862),(1511,4464621029226359300121),(1512,71939646596776408078729384),(1513,21476352065),(1514,132506319446221),(1515,616566986126428274669580058797),(1516,9187505488733838868674),(1517,175926223003677),(1518,589329584920792354225089265858),(1519,9187505488733100589209),(1520,1121502421899804825),(1521,38219929817918142491045490299267252418),(1522,16175136973),(1523,9335119979767274209474),(1524,1121523865061171353),(1525,626472924366146514227314466984),(1526,16980345005),(1527,139104932823221),(1528,8929066404873380454570),(1529,1089973926376145066),(1530,133056746307754),(1531,1085498367650767017),(1532,71939794157218200886567112),(1533,842273746773524627),(1534,1612416766616059942),(1535,1121529912375042229),(1536,102816619602074),(1537,1121523865061089449),(1538,1139547611097399465),(1539,864788446912536744),(1540,1121520016703463627),(1541,71939646596776410830545111),(1542,12550815917),(1543,1008923974476701785),(1544,23689961528),(1545,1288059732078313497),(1546,13825450081),(1547,999917328870719511),(1548,1121529911972421813),(1549,71937986182620551457398957),(1550,139104597450925),(1551,73450729886136926427553966),(1552,8781668103664690380938),(1553,9335174029561080512725),(1554,9187564044322335940742),(1555,76473745672681269380055234),(1556,16980541613),(1557,75264598474125007253782681),(1558,123623216985055448724135965),(1559,16980345037),(1560,9335079445721360433346),(1561,8781690632659353026761),(1562,1008927826257715356),(1563,19194404895),(1564,136902151168160),(1565,1288079526777315350),(1566,1026942225639629000),(1567,594283158540468290710104785064),(1568,8966117537701804040339),(1569,1121529913046376658),(1570,1121529913046393045),(1571,12618090910408166268950),(1572,8966117537701803770003),(1573,9335137994166119268546),(1574,1117015867454570701),(1575,1094477525197996179),(1576,819754099772031030),(1577,100067437764751),(1578,8965991420965225054342),(1579,4243161012903637934105),(1580,11437373169657520111641),(1581,1139547609419415733),(1582,76473745596118427655225504),(1583,139104597278925),(1584,139104530170037),(1585,139104530301109),(1586,76171514204269013099806900),(1587,131953543487662),(1588,9039999100583060857002),(1589,74962367014717751138255046),(1590,7626800096939443895885715120914528),(1591,1818799),(1592,8191322730068435910791),(1593,113261912268854),(1594,1026919682631098536),(1595,247605539200120032794440384522),(1596,1071986467243679883),(1597,102816082509963),(1598,131953609793590),(1599,20268277807),(1600,1013428126947156118),(1601,113261912399926),(1602,563003285641371677),(1603,1080977172481187894),(1604,41376765180740551035142614453069291673),(1605,102816284008602),(1606,873792346357121158),(1607,1094505566838538410),(1608,102816283836555),(1609,21542330410),(1610,35738154688538),(1611,122407096840658888262115334),(1612,8412728729037172129949),(1613,68917073752784910211891357),(1614,869291496448450713),(1615,133605831155925),(1616,12550791322),(1617,133606166700245),(1618,8892402596458196713614),(1619,119311374639250),(1620,15973671119),(1621,396364600662286361),(1622,75264524646614667106132162),(1623,8781695141208057569449),(1624,14564352151),(1625,133603213615274),(1626,1071980969953935498),(1627,106115020095641),(1628,133603213394067),(1629,990879889489027212),(1630,1049465169229701263),(1631,1121529913046163637),(1632,1040428282691272873),(1633,12550750355),(1634,29058523178),(1635,157236269932573),(1636,999912930018713742),(1637,131956429013022),(1638,6789226013595078615071),(1639,1896072624640639014),(1640,1103514961828012178),(1641,999912928475046027),(1642,67103352950434546278785162),(1643,4827785482278861670450123736801302),(1644,34760196396652087829258262),(1645,132507124490413),(1646,29059538991),(1647,24092467238),(1648,463924642386993199),(1649,238047421874214),(1650,6899906535768877908119),(1651,73148203409443723760812178),(1652,873796744135131270),(1653,8966135548799832473746),(1654,69521425950599287017750662),(1655,123159127662688),(1656,131956429406304),(1657,16616688737389691836617105506075492358),(1658,16175055023),(1659,71939498851661743459262606),(1660,968361341193633882),(1661,71939609680754869359984774),(1662,122059683487883),(1663,9150666050929376960608),(1664,139104396050608),(1665,589329282504820461436558229638),(1666,7932816107608877383704),(1667,1040455773166624934),(1668,69823878766432928203858114),(1669,9335174031209945268380),(1670,1139544861177446556),(1671,15369437304),(1672,3800322043399670800406),(1673,15033311322),(1674,176474770718758),(1675,132504104665261),(1676,1049460773398061206),(1677,7896134288640320413774),(1678,1071983720074961031),(1679,7158165463547197513866),(1680,8486511133003174240295),(1681,9003020029747459407968),(1682,9187564047074940698790),(1683,716156463526002778),(1684,139102986543277),(1685,9335174031210079281335),(1686,1121528814340243657),(1687,1121528814205788361),(1688,139104933011682),(1689,130857051988138),(1690,131955221282874),(1691,927847083938684992),(1692,1008919579114479680),(1693,133053792608320),(1694,16913121358),(1695,562985690703675421),(1696,16913399920),(1697,16913268832),(1698,138553498411087),(1699,138554573062223),(1700,138554573062350),(1701,1080969470195392576),(1702,8486511180284925698087),(1703,69521499588903459315114023),(1704,16913399887),(1705,292764765795901465),(1706,391848905736118303),(1707,391843407305424927),(1708,3800425643785433899033),(1709,12617969311018801094687),(1710,1080987068085690422),(1711,138552290271310),(1712,1080987069697146934),(1713,8929251051358054056050),(1714,138553498271803),(1715,138553499009120),(1716,132506319167658),(1717,1121530463204548777),(1718,16913006656),(1719,16913268849),(1720,576949579732942313738684973250),(1721,1008919576832778270),(1722,1080987069696950302),(1723,1080987069697228864),(1724,123158188138560),(1725,194071923007543),(1726,16912728094),(1727,1116991675178483832),(1728,67705675501939922743779378),(1729,73147133340642768407642226),(1730,564559297937638673671957897362),(1731,837768498281513018),(1732,131953878229050),(1733,71939498793112749145948328),(1734,8855094756801476567119),(1735,8855364977177434046561),(1736,113262180704314),(1737,102815747006603),(1738,8781523980229606236330),(1739,8781523980229606236333),(1740,589315982623528591054299447326),(1741,131955221053470),(1742,810742502202261534),(1743,139104865894573),(1744,1139547061408858292),(1745,864790096045736000),(1746,113262583488576),(1747,72844938756707061037490322),(1748,824256600088977543),(1749,132506990272685),(1750,76171477315281164491440278),(1751,1085464278964977830),(1752,8191196629278802469006),(1753,1085498363892572331),(1754,113262583357504),(1755,123159128309824),(1756,1008928924963692608),(1757,1116998273120755879),(1758,8523328098446211137671),(1759,71939609680763667063554182),(1760,1094505566838505638),(1761,8486466149785069477952),(1762,1094505566905884838),(1763,1071958427885191337),(1764,1860043827621675046),(1765,121510397894802),(1766,9003105604190109843602),(1767,76473561196230582505562258),(1768,123159128260666),(1769,106115221545133),(1770,16108003425),(1771,138552290541665),(1772,133054732320865),(1773,139104395583661),(1774,1139541562776576173),(1775,1139541562776477869),(1776,139103388950701),(1777,123157785206842),(1778,102816082665626),(1779,1139547611231748280),(1780,1004402778971750430),(1781,71636972154264668710535306),(1782,8264857502583775559738),(1783,1013397337601654926),(1784,1080944184179867727),(1785,15973671071),(1786,131947905630287),(1787,131955220553818),(1788,1116976276981891161),(1789,1071984268488867937),(1790,15503966383),(1791,1008909133150576736),(1792,55616823422433217888854151),(1793,73148203409419531283742855),(1794,15033122895),(1795,15033983055),(1796,927848738575360159),(1797,16107962574),(1798,1017926778034184330),(1799,127558852591782),(1800,68917036670121387039621213),(1801,13825220698),(1802,102815948292235),(1803,74962256262181965846552665),(1804,136353267253345),(1805,999901932352168075),(1806,4827783000655795403949193957728398),(1807,123155503783960),(1808,113259899133976),(1809,869297544567840928),(1810,131956361912417),(1811,1071980969685639343),(1812,117661569392726),(1813,15034073178),(1814,16107815002),(1815,131956429545631),(1816,138553297805468),(1817,9298172445125053251740),(1818,1071959528067948713),(1819,1121502421899878560),(1820,16174678189),(1821,1013432525933666450),(1822,589326863472449989976341733542),(1823,1139541561501655210),(1824,1071953480082833547),(1825,132506319184045),(1826,134702725243019),(1827,1071969424813547693),(1828,1013431425616298014),(1829,1657391190910009447),(1830,134705611301043),(1831,16241639454),(1832,139104932954293),(1833,139104932995253),(1834,113260301656094),(1835,136902151110825),(1836,1121528814339891369),(1837,9335174030106943537182),(1838,1085498367650685097),(1839,139104395952333),(1840,133051510644766),(1841,3579082729298489442329),(1842,8929061902373466046630),(1843,238050106335263),(1844,133606166700233),(1845,9335043387783793320084),(1846,68917073752778312739192985),(1847,8892199937224012447774),(1848,1121529913381609641),(1849,102265185329182),(1850,10603683870),(1851,138549069045790),(1852,12483543070),(1853,127004197142558),(1854,7896161342680993431751),(1855,1071984816164249742),(1856,64986662710816038026526806),(1857,102816485163155),(1858,102816485204115),(1859,1121522216330772632),(1860,136902150979737),(1861,134702725243055),(1862,972878685320454167),(1863,1008925627905581208),(1864,106115020071065),(1865,136902150955161),(1866,9150454355355390812312),(1867,9298276039463032750258),(1868,128106460790951),(1869,106115154485424),(1870,113260167438364),(1871,616567892451844588970341572791),(1872,1121496924677357718),(1873,828762948898119827),(1874,1071982620563849420),(1875,130857253486798),(1876,15973785806),(1877,599232499111751435999570624679),(1878,132507124932784),(1879,9298194954321929101383),(1880,569519521424225365398324953222),(1881,75264635363083714307678358),(1882,1094475325906346131),(1883,74962256325246109491724454),(1884,1094498966211584147),(1885,1035951073422876774),(1886,9298276032309361516649),(1887,1099011914909589718),(1888,8781713152855103619244),(1889,106115221414045),(1890,7637740263321761865758),(1891,9298240007917234651306),(1892,9150675058121249792105),(1893,123708011643039),(1894,1139543212849234093),(1895,711654513434615946),(1896,102816283861139),(1897,102815746875531),(1898,1121528811319910573),(1899,102816283811987),(1900,569508035411287266775788642451),(1901,123159128031262),(1902,968375087236792473),(1903,16175169712),(1904,76171477315281164759933111),(1905,139104395952301),(1906,596759038434490535833037570217),(1907,9335169527061702672557),(1908,130304678707373),(1909,68917073748281861346967709),(1910,133054732320881),(1911,133057014775922),(1912,138552290541681),(1913,124806650757288),(1914,8412557571359201657000),(1915,564559297457987292910505246854),(1916,136902151102633),(1917,914333540103209116),(1918,9150548930945954291766),(1919,13872496542763753201720),(1920,106665178693807),(1921,8781650092014221738119),(1922,68915671624575129729958038),(1923,1094477526137757831),(1924,68915671629080378624761991),(1925,1094498966681591986),(1926,12987516721075648659486),(1927,1139547057717436589),(1928,103367622207080622914215958),(1929,8265010640915635863704),(1930,101167351849095),(1931,8781474434036232470663),(1932,842270998262898835),(1933,828762948696760467),(1934,124258371362986),(1935,9298240007917234692266),(1936,138554572243041),(1937,968375087236792467),(1938,1040432681274720431),(1939,69823878640316744065187990),(1940,623997044361371742119478616244),(1941,5111783787408689352836095596200105),(1942,968375087236694151),(1943,1040437629345456297),(1944,7600770183740147687454),(1945,1013416031379914905),(1946,1013416030842986649),(1947,1040449175559077974),(1948,1121521114201645228),(1949,616567892008974100318041473176),(1950,1013431976445862045),(1951,810742502202212376),(1952,824254950418882710),(1953,102816082665619),(1954,1139547609419391129),(1955,76171477315255875388407976),(1956,623995229164649726271867469996),(1957,122609975640142),(1958,927840490828922958),(1959,8486430115490425069607),(1960,85765866643483),(1961,828762948898177171),(1962,139104396001450),(1963,157240632238111),(1964,963870386016215063),(1965,1008905284121591904),(1966,6862891406993494630427),(1967,7896044219949998620695),(1968,463901001343295510),(1969,463901001343295513),(1970,409853407164358685),(1971,9150620988537844391975),(1972,107214867251355),(1973,11437373169657520111647),(1974,4464621031976145002552),(1975,1139544311555645621),(1976,133603213631661),(1977,166037731794982),(1978,68915671629080378624622727),(1979,1135039063398908045),(1980,7932973744041330139274),(1981,134705208270944),(1982,1103488573884522677),(1983,15033172027),(1984,8264852966542716223510),(1985,19260629034),(1986,28522668079),(1987,138554707279968),(1988,136904298455193),(1989,16711983320),(1990,837769598330101899),(1991,8117409660680814100507),(1992,138555110088899),(1993,9187406391946964574286),(1994,1099011913835569335),(1995,8191327264458147258515),(1996,1013431975439229081),(1997,8781442908838773768327),(1998,14362820694),(1999,6457081089160232771719),(2000,123159664533590),(2001,15975425339125202829350),(2002,1071963376492871855),(2003,86446313512106666805592095),(2004,64684431138816591129526358),(2005,626471715551038915079331922086),(2006,74960115867849586538897439),(2007,11142869366088380375087),(2008,1121530463808970936),(2009,1121530462734844057),(2010,72846562331426214521618608),(2011,5132066197313908503476082104942745),(2012,1085498365973209258),(2013,1094498968627724434),(2014,123159665295446),(2015,1085473625216540847),(2016,589329282504856493531709431974),(2017,72846562317888475188486278),(2018,35738087579677),(2019,1139534415682314393),(2020,123709823377565),(2021,139104933011676),(2022,123708011618457),(2023,29058392090),(2024,1004420375318806606),(2025,139104933011629),(2026,72846562308902719162171568),(2027,132507124637869),(2028,136902151151776),(2029,75264044999740252650471581),(2030,16980517040),(2031,7896026205551489368087),(2032,76473524271212289489961046),(2033,75264044999740252650463389),(2034,73451025232216983602512006),(2035,11143121551181348200479),(2036,9187442420744721891414),(2037,130855441146029),(2038,83017490464799),(2039,41210956519377665700893663042682232888),(2040,139104060121269),(2041,76473745663674069454094493),(2042,139104395600041),(2043,1139544311555612853),(2044,1139544311891157173),(2045,139104396042409),(2046,1121523314298642585),(2047,8892402629994106716329),(2048,72846377841457033391915177),(2049,626470808782846692116961804482),(2050,73146875104243433854066857),(2051,616566985941803192001534238888),(2052,12987624773931600920663),(2053,1441218405574606903),(2054,1080977173152276544),(2055,6715317470896962609180),(2056,130304678666394),(2057,12987624833855320195159),(2058,16241369178),(2059,1982589),(2060,3210026233591257882650),(2061,2064626),(2062,91819354742815),(2063,16913465464),(2064,138551015956659),(2065,235851083079711),(2066,391843957598109727),(2067,188022327369750),(2068,62265509426269581780459575),(2069,544983388030165023),(2070,76169411005187944396824663),(2071,122606217601114),(2072,138552827142230),(2073,828746454143238233),(2074,995398333932773533),(2075,391843407305457695),(2076,133051510906910),(2077,1004408280690991168),(2078,15052993577442018517058),(2079,175926222970921),(2080,1135029709966155806),(2081,623996739915965223262625652767),(2082,8781582520427289559175),(2083,554653661671143422792721178720),(2084,869297544769151130),(2085,126457662455905),(2086,477901379198538342653357727774),(2087,133051376689180),(2088,41210936033908414219990353093406941215),(2089,5030592243527460782342438608355359),(2090,9187527987483609186358),(2091,12550815919),(2092,75262753556496865591304345),(2093,133057014005851),(2094,8929066391127203037275),(2095,9335174031210079502548),(2096,133055269003350),(2097,133055940132955),(2098,16242180192),(2099,76473745663671869759520921),(2100,5132066191571510815257950988476502),(2101,16913186902),(2102,41875732741880702114516204455923556505),(2103,344407132068848434939369004541915937030173)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577069,get4 s2577069 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577069 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb3416a8c0d0c39 0x20c4093871120de 0x264449841278936 0x49c16389e5151e) (w 0x126c0768c8920da 0x1f841548aac81db 0x49e39b884d0f56 0x2a9c144845d0c89)) (q (w 0x191605684270552 0x189431d82010431 0x2eac15282a30c36 0x21943bb892b155a) (w 0x31d2322c0ad0c8a 0x15a42b281f103be 0x14c42f2857d1476 0x1edc12b83c50f6a))) (q (q (w 0xb7c2f685cd0c8a 0x48c12385d30c6e 0xf0419d4c89929e 0x100c0d581ad0792) (w 0x17f44b0828d0802 0x109c0568bab0c32 0x1f943ec87ef0f42 0x91c31b839f1912)) (q (w 0x16bc52784a48677 0x198445786990793 0xaa451a8a4f8cba 0x41b63a28c89884e) (w 0xdc19d872d0e52 0x3b412381270bda 0xc140c94127893e 0xc6418b82b1055e)))) (q (q (q (w 0x41be2138abe8677 0x49e24f812702f5 0x8563318bd30429 0x41c61e285311091) (w 0x21ea839c53110ed 0x29b400350758b9a 0x41c482e8d9f20ef 0x1f8283ccda1129e)) (q (w 0xe2c2934d3b9a76 0x93c83c817aa0f7 0x127c093825d04b6 0x49e2f6803701da) (w 0x41e647885cd14b1 0x454298851b1f76 0x40d42f482f105de 0x11b4828507d8936))) (q (q (w 0x5ea828c71d0f6a 0x17b401b849f20fa 0xae47824127824e 0x7ec83d507d8586) (w 0x3df42f2507b8bda 0x41f683e829aa0ff 0x1a7a560c46d1581 0x19c2840cac11322)) (q (w 0x2f405990811322 0x132c774907d0132 0x1a7a840c427093e 0x1c6483e80bd0166) (w 0x162c23288bea107 0x1eb44be8b5ea10b 0x418a844c7e3210f 0xae47ad508b84ba))))) (q (q (q (q (w 0x411c2f4820b0586 0x411e845903505de 0x5ea845c979198d 0x1ce44209089208e) (w 0x127c2f68037024e 0x10b4369412781da 0x1a640a184a5021a 0x198405480a51112)) (q (w 0x1b4e51a89cd0cb6 0x17c2846cc7f05dd 0x2944448143021a 0x196c23484670152) (w 0x1fdc51a86d3139a 0x1f7c418875f1066 0x20f43d489730e6a 0x127c0768127105e))) (q (q (w 0x3df483b40ed8936 0x179c08a89311dd2 0x40d417889910bd2 0x5ec2e6883b04ba) (w 0x20bc81887f9106a 0x3b424d849f024e 0x49e48b821c81db 0x2fc27bec9631755)) (q (w 0x358a5f8c1a10416 0x31d42924d6390c6 0x1282818c5ed1de6 0x2f7a83bc3fd01da) (w 0x1b4419c908f8a6e 0x95c06b8ab7088e 0x28da848c4cb0b22 0x15a451b50938a62)))) (q (q (q (w 0x17b41798207212b 0x6a4671869ca12f 0x14042118e0f094a 0xdc429184bf167a) (w 0x79424683430726 0xbcc06b846507ee 0x17b44a785e90bca 0x141fe8e510c6e)) (q (w 0x394484b8b3b04ca 0x17344144e0fa126 0x3b470782f0a127 0x52c0b185ed006e) (w 0x42442f24e0fa0ee 0x21041fe90630b22 0x52c7078bc505e2 0x383e2f6803720ee))) (q (q (w 0x3074103859d17ad 0x3a7284bc5ed05e6 0x20746bd901308da 0x35ee1dd87a71056) (w 0x2e9c4d750139b6a 0x214c25e8c8f1a66 0x215c0f281a9035a 0x22ec2e682190436)) (q (w 0x1eb44be83190cb6 0x58c80987e31082 0x17b41fe80ed0942 0x21da4d7ce0f0c6e) (w 0x62414c4e0f8772 0x4266003800d2027 0xb1c4f180bd1ee9 0x426e849881c9eeb)))))) (q (q (q (q (q (w 0x17b40eb81db1bf5 0xcfc84b8a369bf7 0x24742f4859d091a 0xbcc6fd8ef52022) (w 0x97483282c713c6 0x52c0a6829b053a 0x3b4163907702c6 0x37ee4d785ed006e)) (q (w 0x76c2b581fb1b19 0x426c06b8f0903ae 0x253c1798da12022 0x93c12e89e50bda) (w 0x368283bc29d0536 0xbc406b825d2022 0x12344af5097929e 0x425a84ec34b069a))) (q (q (w 0x37fa84fc2c30572 0x53484f829b20ee 0xff407684a10296 0x37ec4d785ed006e) (w 0x37ee0fd82f2935f 0x25a6ffca6f0fb9 0x212283bc07507f6 0x425284fc87908d6)) (q (w 0x12747de50958bda 0xfec4e950a182f6 0x428e6af8f4a87f7 0x429e25090a58776) (w 0x3b40b190a99a86 0x42864d780ed2142 0x2122855c03b0239 0x86a856c71d0206)))) (q (q (q (w 0x180c4738319050a 0xdcc20e42858cc6 0x1b4e15486d2a15f 0x42c64d780ed1c51) (w 0x28dc2e6877f1051 0x80431250b39e96 0x42c41dd90b2a16b 0x50a858d0a101da)) (q (w 0x28d432d888908ba 0x1fcc3ad88210da6 0x1ccc3d387dd1056 0x42ce25083bb1e96) (w 0x42d285bc84308f5 0xc5c10c82b1055e 0x42d633186030632 0x42c4859849d1c51))) (q (q (w 0x215a858c9af01da 0x210467885cd0efe 0x42ce4ff85c28eff 0x428485880ed0efd) (w 0x185630a865a8eff 0x1dfc42c90a1946a 0x1f8c3d6849d0e72 0x18dc4d790b11062)) (q (w 0x42c68498f4a8eff 0xbda82dd05b1091 0xc6285ccc7512de 0x17b42b446158c2a) (w 0x11dc239866ea177 0x26bc0768fbc88e7 0x3ef68528d42935f 0xa84414825d1db9))))) (q (q (q (q (w 0x3d2c39986150b9a 0x42961dd8637093a 0x3ef485290471081 0x26bc24e817b0efe) (w 0x3ec5b1477f81da 0x3b43bf8db6935f 0x1dfe77a907c81db 0x1eac42782ff1aa9)) (q (w 0xa842e14d558f8e 0x1f3c05684f9139a 0x174449b4fbd8f3e 0x35560768d55126f) (w 0x108c3e98961188d 0x2eac7de83950c32 0x1e7c3e887cf015a 0x186c1718a909f7b))) (q (q (w 0x2b45d5892b1523 0x42963e387ab208f 0x276c0d683c51f79 0x42942e8879f015a) (w 0x1f227decf9d0c6e 0x3ef485ec8410ba2 0x39e40768f9d1aaa 0x213a6aac49f01da)) (q (w 0x42fe49c85d10b96 0x1282823d0470f59 0xbf474e50c18276 0x12e444280ea9d3b) (w 0xe54698865b108e 0x2074389884b17b6 0x31cc31b85d10b9e 0x42fc6e884a102c6)))) (q (q (q (w 0x3dfc0768f9d1aaa 0x2f6e0768d551ba2 0x2732639c49f1af9 0x40ac3ea4d558552) (w 0x40ae3cf872b1ba3 0x1744861cd551099 0x431624f8e75015a 0x11a44a0c4671281)) (q (w 0x129417c82fb0562 0x196c34a83170632 0x1ee44bb89071112 0x1d343d187ab0e52) (w 0x431624f90c50f5e 0x40ac86290890e71 0x3b47ce8bdb093e 0x1d148148738a057))) (q (q (w 0x58c6bd90bca053 0x2eb43d54d7ba052 0x1ca44bb81630e0a 0x43046bd87ad0f3e) (w 0x2f6c0768f9d2056 0x1f54837870697b7 0x1ef42e887e09af7 0x2f6e0768bdb2053)) (q (w 0xce47798b8b17d9 0xa6c36881db04a6 0x3942278447053a 0x1f4c2c889891bce) (w 0xb1c4f189390b9a 0x364424f817b0f8e 0x19ba815c0ed17b6 0x744311506f884a))))))) (q (q (q (q (q (q (w 0xc6410d8301060a 0x188e31e8661062e 0x333417f85d1109d 0x1b42844c2c70c6e) (w 0x16447f984470672 0x212a860c9e31312 0xb1c2e790c10ba2 0x40ac5ed817b2112)) (q (w 0x127c73a50c58276 0x6a474e89a49ceb 0x12840b1814d053a 0x40ac86282c71cea) (w 0x3b485e863717b6 0xc0e213830297b7 0x2fb473ac1df0475 0x1f442328fdd0cd2))) (q (q (w 0x42d434e83c5094a 0x4ec31b817b0246 0x17243eb87cb0ea2 0x3e743ea84270f8e) (w 0x250274ecbdb01da 0xf0418c84a50562 0x241c444865b0d2a 0x1dec43f884f084e)) (q (w 0xbe417d881710d2 0x109c23842f985fe 0x1d8c3fd884f020e 0x241c0a1884d1086) (w 0x196c33088890d32 0xbe449583170156 0xbe60dd8e64820f 0x402434e82e31989)))) (q (q (q (w 0xbac5a342e393da 0xbee18b8a190cb6 0x17441e2884905c6 0x18dc74e810705c7) (w 0x42f45ed80ed1f3a 0x2645d4494181da 0x6a42fd829d08e6 0xc0418282a10562)) (q (w 0x2d1e18b83190436 0x2a4654882e50285 0x3f7441342fb85f6 0x131426185aa9753) (w 0x245648a8218898b 0x3b474ec49f1cf1 0x2eb440e502b9282 0x1f0c21381630e1e))) (q (q (w 0x40ac1dd882b0e66 0x3b47ce8bdb1282 0x13ba4a0c0ed217a 0x2eb625e8c8f0746) (w 0x250607689412051 0x3d2a5edc49b1b21 0x28d2815c3bb0ba2 0x1e9c4158f4b021e)) (q (w 0xa72087c3bb0936 0x86c18c81a90542 0x431e8158bdaa18b 0x3b485e894101da) (w 0x18ec32d90c481db 0x3b6a4a0c61b1112 0x26440c74edb8936 0x9747838fbb2193))))) (q (q (q (q (w 0xf048378470a197 0x210c3fd85fb0c4a 0x196c18b8695105e 0x3fcc43044719112) (w 0x1734312880310d2 0x9b44f184710b92 0x6040e882010542 0x86c10c8319062e)) (q (w 0x186c444863b0cb6 0x2b43d544718246 0x17241864803905e 0x185413682b50322) (w 0x23ac50c419185be 0x325c32886570322 0x2b4055874d0f46 0x20ea0c8c0fb0246))) (q (q (w 0x17242e6883f2182 0x200c0a185a90322 0x36c16f8471028a 0xad615086148323) (w 0x2f120c8c6370322 0x3dd44a0830d986e 0x2ef43b28471817a 0x4172328c2c713ca)) (q (w 0x194416389e508e2 0x64416389e52196 0x200c86141918c6e 0x40b443f44718f56) (w 0x1ed44f684a48ca3 0xa0c322465792ee 0x195a141c0ad13b6 0x1ee485a869d078a)))) (q (q (q (w 0x185414187af0e9a 0x48c16f813b0ca2 0x25cc30a42838b92 0x29a141c4710506) (w 0x29e15a813b0bda 0x1a74804907116b1 0x1dfa322c637042a 0x417405e8a6d1b3e)) (q (w 0xa844f290cb0c8a 0xa0c053894f0c2a 0x279486540a78c6e 0x173441d86150542) (w 0x18dc14180a7105e 0x16743ca40a78322 0x331a0c8cf450b82 0x2b432d87051112))) (q (q (w 0x1292141c9cd0632 0xf04239866d084a 0xc1415285fb0326 0x273434e84258602) (w 0x1eac40182851256 0x210c3b187fb0e26 0xf3c1ac84048c8b 0x79c31986650002)) (q (w 0xbcc661811d005e 0x409c10c81e50402 0x6040d681ab0c76 0x24ac4ed861b0d1e) (w 0x4ec0568bab050a 0x422c311400185be 0x1ebc3a687050357 0x18dc06d86450002)))))) (q (q (q (q (q (w 0x20fa000c5a9014e 0xc5c150830920d2 0x331c444865b0632 0x29c000882f0e22) (w 0x273434a84248003 0x2eac05688891256 0x1d6c410870f0f4e 0x414a142c81b0fe6)) (q (w 0x40f21e7c70508da 0x1c841828abf0bf6 0x24ac40988650eee 0x2b415482a50546) (w 0x11b436942838506 0x20cc3af883d0e22 0x11c41e782830fee 0x605382850002))) (q (q (w 0x17cc30381d30059 0x185407e80ff0156 0x188c4bc8143028a 0x210c3b187fb0e26) (w 0x16a431b828101b6 0x1c7c43081aa8157 0x2ac86585cd0ee6 0x16a431b828101b6)) (q (w 0x20fa055c2c713ca 0x12942e484230322 0x2ac417871108da 0x18dc10a869d058e) (w 0x18ec32d8b468157 0x11cc616861b1112 0x1c4c4269009084e 0x18dc42187630ff6)))) (q (q (q (w 0x2e8483d908281fb 0xc0c12e87232102 0x1c5c37f87210e3e 0x188a07fc5cd0e16) (w 0x25e421388650eee 0x3fc2368cc7094a 0x1a7414080db01fa 0xcea07ec637042a)) (q (w 0x10b41e0865b0cda 0x11b466384a51112 0x1d7c417883d0e22 0x2ac07e87f71066) (w 0x128431b82150d3a 0x4ec07680a70002 0xbbc7748c748003 0x29c5f880d6814f))) (q (q (w 0xccc27340ab929e 0x7c45f940fd8672 0xe54055903101ff 0x6464a78b3d1e8a) (w 0x25520e9c45d1579 0x74c25242158bba 0x6b441241d38c3e 0x3c1c0c78fba8507)) (q (w 0x3bd4576428584ba 0xcee08b8fa88607 0xf0600180050239 0x274a1e7d061105d) (w 0x109607b80ef07ea 0x1d94238c5cd0d09 0xbc2303c2850bbb 0x35c85c461f9dea))))) (q (q (q (q (w 0xbcc104812e8c47 0x61dd8000825f 0x8261788bbd1211 0x2a3a319c27701ad) (w 0x3332212c0bd084a 0x1409046458612 0x3409046518006 0x24dc85246578022)) (q (w 0x172c3e846658c6e 0x285c49f46d390f2 0x3e7237fc7650ea6 0x20b2332c0010cca) (w 0x3ef2385c7c30b96 0x170a332c6650002 0x1c5e5ef834f0a0a 0xce400783351841))) (q (q (w 0xe7c250475b8bda 0x1dce84488fe8ebf 0x2f7c38b809101f1 0x32ec27d409193c6) (w 0xec1c4439d873a 0xa741ce8ce90726 0x15943638c2515da 0x2441a180490a82)) (q (w 0x3da416385ed0336 0xb1c048439d8ca2 0xa642be8e648123 0x8ec0eb819d1632) (w 0x15062f68fb115aa 0xe2238bc0811205 0xe7404883430a82 0x13ec3288f690ee6)))) (q (q (q (w 0xb1c38b81210076 0x199400080ed0276 0x2f5c1038fb8873b 0x278c2f680910692) (w 0x1bfa2a0c773058e 0x1bfe004800f0026 0x17b42b48e750ac9 0xe641cd81349043)) (q (w 0x1dcc2a080911042 0x35c57640918dfe 0xb1c4f18ffd0a16 0x3b41ce80908a83) (w 0x3ba048c6650002 0x244385439d811e 0xa5407b40918002 0x16741a78ffd15da))) (q (q (w 0xb1c4f18bdf0b82 0x1dce2448d288dff 0x1dcc86086ff1cc9 0x1bfe16381a10336) (w 0x170c2e08541184d 0xb1c4f18bdf1e8a 0x26240ed8e648a83 0x6ec1c448218b86)) (q (w 0x195c4108fb71cca 0x10427d865113c6 0xb1c38b81210076 0x23c73543898276) (w 0x340038188811f 0x278c4c488211cca 0x194606b909889f7 0xa7413381db1bcd)))))))) (q (q (q (q (q (q (q (w 0x11c09880e10536 0x13ec3288a6d032a 0x11e24482c713c6 0x11c04480b301dd) (w 0xd0c244808f0712 0xb1c3ad86ff0a82 0x4ec07680910942 0x1a023c6650002)) (q (w 0x22605e8a6d073a 0x11a047c18d2025 0x1c1a023c13b0ebe 0x3332048c7d70c8a) (w 0xb1c31b8091138e 0x1f1c0d587068123 0x1c4a070c7510f96 0xb1c17e9067209e))) (q (q (w 0x18dc06d80e1199a 0x38616382810b52 0x242098c5ed1d99 0x4023866501c2) (w 0xbec6e8879e808f 0xc62048cf9d0c6e 0x18cc2f340e1949e 0x99e2e8884c8357)) (q (w 0x1292083c1071271 0x42d422e82fb8d3a 0x2644a08cc70286 0x174c31b842703a6) (w 0x1f543e387cb0ea2 0x18dc08382e3020e 0x402380911f3a 0x26247e98f928003)))) (q (q (q (w 0x17242e6882d1052 0x424d84411e96 0x24616380f6808f 0x337c27b41078182) (w 0x1abc4238187035a 0x21245668c2b0d46 0x18dc30a83b9054a 0x1d8c42190170b8e)) (q (w 0x240442342e38b92 0x212432d8c2b1176 0x1eac17183b9062e 0xb8e31b85c9202e) (w 0x211c0d68e8d13b5 0x1eac30a82a10322 0x141c49241918882 0x644427438985aa))) (q (q (w 0x25e466386248323 0x86c3be863d03fe 0x406c0d685070b2a 0x26ac3bd886910f2) (w 0x40c40f88a3a873b 0x141c27c8531097e 0x17b47a2898910ea 0xe7222ec5cd1f16)) (q (w 0xee422e87bb054a 0xa8413689250b82 0xa9622082df0c2a 0x18341ad81ad015d) (w 0xcac2fc85f30cee 0x424231801b0742 0x19ec0a1821b021a 0x196c0c188891176))))) (q (q (q (q (w 0xa9418b8a191256 0xff406d82e30322 0x407686370882 0x3b42208107008e) (w 0x13f42b540478002 0x424d8e18820f 0x3dc483e4047808e 0x1734414818384ba)) (q (w 0x30424d88231e96 0xeec24d90a10f4e 0x11e31b8001008e 0x21d2057c60d015d) (w 0x97483e41918772 0xb8e81587c6854b 0x3d1455b8fd31b0d 0x1f4c3eb84410b22))) (q (q (w 0x17442e485cd0faa 0x304220809086b7 0xae41298edc8123 0x41ad82e2873b) (w 0x43c3e342e3808e 0x17446c8410f8b52 0x50a087c49b021e 0xbae4a08a1905d6)) (q (w 0x43c0608bdb1522 0x18dc000804705c6 0x91c31d908c8003 0x2eac023cac90c36) (w 0x96c768410f815a 0x62a171cbbd0ece 0xd6e1778991151e 0x117608b81150ecd)))) (q (q (q (w 0x67412782b915d9 0xb5429c8f5a89ef 0x21447f98b3b059a 0x2f483e44fb9002) (w 0x421c12e82e31ee2 0x172442d885109f6 0x442085cd10ae 0xb3416a80a685c7)) (q (w 0x421c8338b3b2122 0x2e842e6885710a2 0x172442d883105c6 0x47227dc0011082) (w 0x41f417889910166 0x4ec27d825d0a83 0x2e842e6885710a2 0x172442d883105c6))) (q (q (w 0x4ec25080011082 0x13ee7bd85a085c7 0x411c5488fed05d5 0x18dc41882e30f92) (w 0x16942e042e38002 0x110415a898885d7 0xad44be8614856b 0x14e41c68526856b)) (q (w 0x126c2f6877303e2 0x95c4c285e48b4b 0x13a2306cf7b1ede 0x18562f681e103b2) (w 0x216c3e482b50c6d 0x21042e688570b92 0x60a15ac00105c6 0x173442b82b50182)))))) (q (q (q (q (q (w 0xb8c42088510f92 0x2ebc2f442b58002 0x47bf82b485c7 0xad658187268003) (w 0x2074322c49f0e6d 0x2ef469381588caf 0xeec32b46658226 0x822351c0010cef)) (q (w 0x1abe0898159016e 0x17b425e8d1d0d35 0x41042e486a28dff 0x17b465a46a38002) (w 0x146c84882ee8e2f 0x1c9e59d8d310a72 0x1d46728908f1e89 0x31d43afc2d51c01))) (q (q (w 0xbbc17881f1132e 0x1996058866504ca 0x9940fd800500c1 0x19940aa82f105e6) (w 0x1ff44a787270ea2 0x184644884c80c3 0x19143d58737105e 0x40e2030c0ed0002)) (q (w 0x199639a906d0e4e 0x373c8488c1d146d 0x164424f80ed0162 0x404484847739676) (w 0x2cec3b9815505e2 0xe64223848c8ee7 0x44c7288f4517de 0x1d7a3bdc2f317e6)))) (q (q (q (w 0x1d440ac8c750226 0x11c40f88009016e 0x11c60fd894f0162 0x113c5ef8b8b185d) (w 0x2400986848ebf 0x1c7c23684a48d0b 0x3ca3afc4230ebe 0x99416a875f00ee)) (q (w 0x1734342875118ea 0xbc410c863d0d32 0x7c4238815502ae 0x1dec0f2894f03f6) (w 0xad403086650ee6 0x3c2238c00101da 0xe644e8848d07e2 0x1c5c2be85e50bce))) (q (q (w 0x95c0a981130236 0x1a1624f82ef05e6 0x14b429882430d25 0x91c67d85230cea) (w 0x241998335102a 0x44c35782f10672 0x3c2121c0b10bda 0x146c2f4848d189a)) (q (w 0x3eec2cc859720ee 0x1a140a982ed1b9e 0x1d4621380e08d5f 0x1a6c4988015148a) (w 0x1abc1788159016e 0x1a140fd80b10486 0xad4030866508e2 0x191a058c0ed0002))))) (q (q (q (q (w 0x1fd441586ff0506 0x3afa121c24703ca 0xa0e2f285e70a36 0x55417883bb0485) (w 0x199424f86850162 0x407682b500c2 0x1d4441d40b188e2 0x90e83a82a90b9a)) (q (w 0x90a332c1911051 0x37a403084710162 0x3d141d640618002 0x34c429c853717be) (w 0x1f42058c5911676 0x11c629882438772 0x1f3405885cd0fa5 0x11c42f246af8f8e))) (q (q (w 0x1abc64487d48dff 0x1847ce879f0eb6 0x432c80d40618d46 0x10940c787168d47) (w 0xb1c4f286a2884b 0x36b4263907c8d47 0x2e480d8f7104ba 0x393a351c6a31afa)) (q (w 0xb1c4f2835b04ba 0x2cc33846af8e62 0x9740fd907d017a 0x36823a8c8f71ee2) (w 0xee432b475ba0fe 0x14c43a085cd0ebf 0x1abc3a887430eb6 0x1abe351894f0e62)))) (q (q (q (w 0x44c08d82ed0849 0x2e414d89e5093e 0x7ec7ba85dc884b 0x279421282f3178a) (w 0x1abc35182c70ee6 0x17723b9c0ed0002 0x29b412d84251bf6 0x367c3bf907d0586)) (q (w 0x1abc05c87730306 0x3b400086a3129e 0x1f4c8609066884b 0x17763e382c70b9a) (w 0x2245f689d101dd 0x2e43e681110ea6 0x44623885268113 0x22408f80410086))) (q (q (w 0x22624f87c30bda 0x1d4c01e803f0221 0x94c04481591e2a 0x2e42f6829b16ba) (w 0x382044c49f0f86 0x17343e980890542 0x1f1c2ee87d5084e 0x10947ce872b1272)) (q (w 0x186076800100c2 0x40e2044c49d1af9 0x1cdc39e87310162 0x281c48740b1893a) (w 0x27d445d8953042e 0x1d0c1b3873f035a 0x2c43a282a90b9a 0x1cdc39587290112))))))) (q (q (q (q (q (q (w 0x1d4481c4089893a 0x22424e87370e7a 0xad4030849d0e56 0x16542e040618002) (w 0x135a058c2cd0113 0x109c2d940e1835a 0x4c33a41118552 0x3bcc38b4159801e)) (q (w 0x10961dc882c856b 0x127c63a800d0569 0x11c68078720856b 0x20aa26bc2a91099) (w 0x35fa2eec7a70552 0x1a7a351cc510552 0x1a7e00680070022 0x1a4a121c2430f85))) (q (q (w 0x1abe00680070022 0x403085d10ced 0x148c1c985e880c3 0x1847bf473d81aa) (w 0x13ee27d85e48ea3 0x1c9e24e872720c9 0x1c9c3b9c5c910b5 0x1b1c25f47279082)) (q (w 0x1d4439387c88ef7 0x1c9e03080010e72 0x2086177857d0bc9 0x17b406a834314ed) (w 0x85c0f286849067 0x14c441946858c06 0x38425c889910aa 0x216c34286ad01d6)))) (q (q (q (w 0x214c83281ad0b92 0x20c440f884110a2 0x13ea342c49d093e 0x3da171c80105c6) (w 0x76c30a8dbf016e 0x14dc29c8b991eb6 0x200442885ed05c6 0x12f47b7849f093a)) (q (w 0x37b4104879489f7 0x11140de81d9068a 0x13ec2748bd117ba 0x173442b84bd1ede) (w 0x127c24e88010bda 0x1f243d686851082 0x3b439387730f1e 0x1d4400087391082))) (q (q (w 0xb0c07b44fb80c2 0x21440c190628d0b 0x367a393c0b91082 0x1c9c27d48338306) (w 0x18439c87510f92 0x17b439e40018002 0x13ee0008db880c3 0x2fe2393c5ed1bb9)) (q (w 0x74a39ec34f0a6e 0x21a63f78751884e 0x23ae29085191041 0x1cb2481c63d0435) (w 0x1f7c48187a12046 0x1fa40d68db70936 0x43c184fb0f42 0x25060008db69207))))) (q (q (q (q (w 0x16fa4aac2470519 0x255417749858b2a 0x27d634d8d329357 0x21a250bc34318d5) (w 0x17243f687f1072a 0x1f7c05687e10b9a 0x240c4a087a10936 0x43f184fb0e5a)) (q (w 0x2bb42838b2a89f7 0x1fb616382990b7e 0x368a434c57d0b7d 0x1fb2481c2c31ee2) (w 0x2640e947ed8b22 0x1ef412e87df0536 0x240c50cc7e10ba2 0x9743f687ef084e))) (q (q (w 0x17443f887bd09ee 0x1f843968d3b0b92 0x250424d849f0fbe 0x13de00084fb0fc6) (w 0x26242c884470da1 0x2441638d3b097a 0x1fb62e487f08123 0x407687e10122)) (q (w 0x34ea048c4f709f6 0x126c50c40ed8002 0x1ef2481c49f0e5a 0xb0c6d187270ba2) (w 0x109c3f08ff91206 0x1fb425e849b0fbe 0x1fbc4a087e101da 0x1f8c27d84f70122)))) (q (q (q (w 0x81c63a40018002 0x28da076c1df0123 0x3d5c39b44f78472 0x2ac6d044fb8f8e) (w 0x3ec0a18e548157 0x35c0088fba8fdb 0xb244da8ef29207 0x3eea4a0c323059e)) (q (w 0x101c0794a1981ae 0x331c27d4a3b8826 0x293e06b8f4689f7 0x19460d380110ca1) (w 0x2a462cc8b350bcd 0xafc55ec1690645 0x1c545bf8738959b 0x18256ac16f02d2))) (q (q (w 0x1c2a4a0c5311282 0x44a08b038776 0x250600089411ace 0x25064a08cf1146e) (w 0x3bcc2cc83bb2161 0x3f7411c82370bca 0x18629880610942 0x2c0a58cc5ed16d1)) (q (w 0x44a0816900c2 0x3d5c27d870680c3 0x1860308a3689f7 0x14c410d82e31a41) (w 0x1f246b287ad129a 0x2b5430d863b19e2 0x18dc4a080610f92 0x2c6415a40618002)))))) (q (q (q (q (q (w 0x21f2171c5ed1d5a 0x1f4a43ec5cf0b96 0x21f643e87d70b8e 0x250641683bd10f1) (w 0xe4c51e4ad58b96 0x32dc1714b038bca 0xc92171c169193a 0x17b472c4b1982de)) (q (w 0x3f7417190a6966b 0x3a9a171cfdd1a86 0x5a465b82b51de6 0x331417d4b478bda) (w 0x47476b80f50846 0x9f413b81e505e2 0x11947bd8add1c8a 0x17a42f2894f2062))) (q (q (w 0x8e411b8b470a62 0x18dc0308ad705c6 0x3a9c31142fb8002 0x42a25accef30bda) (w 0x8e411b8b4705f6 0x31d217dc00105c6 0x3bcc2f687171d4e 0xb245ac8bbd1733)) (q (w 0x8e411b8b4705f6 0x186030800105c6 0x382a171c5c9108d 0x3e1430d406180c2) (w 0x427431985e485f7 0x17a25a3c2370a62 0x8fc1068feb1606 0x128476e90bf168e)))) (q (q (q (w 0xc8456b8acd0bda 0x2b360008061057e 0x2d640f88efb1fd5 0x17b42508edd049e) (w 0x2b3456b8abd0642 0x2af60008061057e 0xafc19082391c15 0x1860008061157a)) (q (w 0x3ee255ec1d70641 0x123425f838709ba 0x3b048188e910b32 0x13347ee8669046e) (w 0x14c42f485e507ee 0x485f84dd8bda 0x240c4254acd80c2 0x3bcc2e885cf108a))) (q (q (w 0x23fa581c49b1b0e 0x11947d68b478ba2 0x42f474e8b03128e 0x2b5c169849b1f3a) (w 0x40308e9102de 0xe1c51e4b59959a 0x8347f585e90bca 0x28f62f68321047e)) (q (w 0x3eb482985d11af5 0x2c0c29c85e908ca 0x126c7ce849f1cf2 0x2d6451e82c905a6) (w 0x42f40008061159a 0x26d44964acda17e 0x3672581c16f15ae 0x14c45d085e50b32))))) (q (q (q (q (w 0x127c32285cd0e86 0x2b43a84b599606 0x3eb4829859920ea 0x2e8423285e52062) (w 0x253c5ac8aa90a62 0x2c0c030849b129a 0x3f825acc001159a 0x2d641e785311742)) (q (w 0x2b3458180610936 0x18347ad4b598002 0x21042e688571742 0x45668b0316b2) (w 0x23ac393460d80c2 0x2c64055892d1fd6 0x17b47488e9315ae 0x2e844968a3c8157))) (q (q (w 0x4030860d0156 0xdc50440ab959a 0x406c4228a4e8c1b 0x26d4475c77d0b92) (w 0x293e748816f1d26 0x2c0e65b89b50c45 0x278c581803720d5 0x127c24d85ed05a6)) (q (w 0x456680ab00c2 0x11bc8218c729633 0x293c58c906b08df 0x184000849b0156) (w 0x2c6624f88cc949f 0xbbc1238aa71389 0x23ac5e281f101f6 0x3a4452780ab1632)))) (q (q (q (w 0x2b5c15080611d26 0x126c8358001159a 0x18325acc0ab00c2 0x3a24237460d8bda) (w 0x126c0558a4f0c1a 0x40308acd16b2 0x2ac030849b20d6 0x23c2055c0ab1a86)) (q (w 0x40e4322446f8ba2 0x419c83c4a4f893e 0xf148284acd95ae 0x2b344788a091632) (w 0x2b5c24d83210472 0x18400080ab059e 0x17345d68856959b 0x6a40d681e510a6))) (q (q (w 0x21042f689db0432 0x2bec30d863b015a 0x126c418849f0e72 0x2b343d6873913aa) (w 0x18dc030849f15ae 0x2b3600080ab059e 0x3502511c2cf1445 0x2ac5118b59878a)) (q (w 0x2b346a18acd0002 0x426e80608157 0x2f44c8860689bb 0x13744f2877f1dea) (w 0x427419082370936 0x2ac15f806115ae 0x264408e44dd8002 0x137451e460785e2))))))))) (q (q (q (q (q (q (q (q (w 0x2ac15f806115ae 0xafc19044dd8002 0x426e80ab0472 0x2b365a388f0947b) (w 0x2bfc5a3c0e50539 0xc8419181df03ae 0x2643a84bad857e 0x75c478829d20ea)) (q (w 0x2b344f283212196 0xafc24d8b19175a 0x28f400080ab09ba 0x126c51e8a0900c2) (w 0x2f343e444dd80c2 0x6a42e685d110ae 0x331c30d863b0436 0x2b5c38a87391082))) (q (q (w 0x1e3c00080ab057e 0x1376030849f09ba 0xde2f680371605 0x41623a8c2bf15ad) (w 0x42fc5818ed51dea 0x127c3a882bf13c6 0x6940d188ea8f1f 0x1e3c85f906b006e)) (q (w 0x126c055849f0ea2 0xde03084dd0002 0xc8a3a8c4dd217d 0x126c01b87510c1a) (w 0x137400080ab057e 0x408485f403780c2 0xafc19081d70532 0x137400080ab006e)))) (q (q (q (w 0x179a000c4dd1a86 0x17443e940378bb6 0x174436f40618b9a 0x173c42540ab8dd6) (w 0x6aa030c0610f8e 0x3f2a26ec94f1dc6 0x1bda306c5910bb6 0x1e7a3a8c6eb0b9a)) (q (w 0x2c5a3c7c7ab0ba2 0x74a3e9c5ed1816 0x1f7c475c0a10852 0x43f0872d0dc2) (w 0x279624d84a30426 0xf3c504c8eb11e1 0x424d860d0936 0x18343a884a30426))) (q (q (w 0x84c00082c10abe 0x187251ec49b0946 0x179c29f859914a6 0xf1423288390bd2) (w 0x26bc3e24acd894a 0x1a7447389070286 0x3bcc50c4907959a 0xf8485b49af8022)) (q (w 0x222434a84a5071e 0x1fec0508b77028a 0x3400387649433 0x28644264acd8022) (w 0x20ba50cc12311d6 0x28644179061120e 0x84c0008bc10ba6 0x76478249078946))))) (q (q (q (q (w 0xa0c14f829b0b32 0x26412e88f71e1e 0x1bc45e081d30156 0x84c00086e90dd6) (w 0x28f448387510946 0x126c25182130002 0xc845488e6e83a7 0x39bc7668d9c920f)) (q (w 0x233448382b7057a 0x293c0e9849b0bda 0x174442341d383a6 0x2b0439049078f9e) (w 0x11b44614a19909a 0x2124279890688db 0x9bc2788669116e 0x173c25283e108ee))) (q (q (w 0x22bc34a835100c2 0x1864444896516ca 0x1c4c3e38adf0202 0x286447587fb1086) (w 0x2aa23bc5d30156 0x2f047ce84770142 0x3c3c31144778946 0x3c4c15b82bd1187)) (q (w 0x11de251909d08ee 0x11dc4b2c2c11e25 0x74c24d82130002 0xaf44b744778946) (w 0x97478982f1056e 0x11dc73c8a4f1ee2 0x74c84e82130002 0x217c35741d38946)))) (q (q (q (w 0x74e0e989e488ef 0x4c2357c35310d9 0x128c2504131846e 0x27960d48ce292df) (w 0x2866373842f1055 0xadc251909d1185 0x11b47a548c3857a 0xee447c446d8e1e)) (q (w 0x13ec4448695094a 0x3b8c708446d88da 0x222434a84a508ca 0x128c84e846d09f6) (w 0x13ee1dd8a1888db 0x84c00088c308da 0xaf415b896f0946 0x230e0008f1288db))) (q (q (w 0x259423684a30426 0x11b625182130002 0xaf473c8f0f1b39 0x230a47cc2b70582) (w 0x84c23688f90946 0x29c26e8a3688db 0x1a5425284650bd2 0x3ec4a781431112)) (q (w 0x4a44da40a7a12e 0xbba461cee309bb 0x259606b88f998ea 0x28641dc889f1186) (w 0x44a79097014e 0xb0415b84a30426 0x211456640a7857a 0x4c46c385d11187)))))) (q (q (q (q (q (w 0x4c451b496f946e 0xaf4053896e8263 0x3f9a053c46d056e 0x1292236c60311ce) (w 0x25344f684fb89f6 0x128c1098001047e 0x13dc190869d0262 0x3954053832108da)) (q (w 0x316a053c1d31b6a 0x2ef438b41d38576 0x3bcc46185d11b0e 0x180c10c81e50262) (w 0x4c227bc49f0d3a 0x427415a8131893e 0xad227bc4a309ee 0x10a4252846512be))) (q (q (w 0x13dc0988f3f0c3a 0x127425182130002 0xa6c12780608263 0xadc5488323029a) (w 0x23e2098c49d0262 0xa7227bc94f1dea 0x8e4193814d13ba 0x4c415e85ed1c4a)) (q (w 0x432a053c0a72076 0x2e6a098c49d16ba 0x18724b7cc8f0416 0x21fa4f6cf4d0936) (w 0x206a51ec6fb085e 0x2b7a548c3bb1e96 0x1dc436a4acd8142 0x12942358dd69607)))) (q (q (q (w 0x401c13b86509633 0x2b4457f89e3046e 0x2c642118a37175b 0x1bac3b8882e97b7) (w 0x427a5eec49b0c8a 0x12825f8c4a5078a 0x2a462518a9107fa 0x28f627d846b1479)) (q (w 0x84c0008b1917b6 0x2f6e1908a910946 0x3bd4600811506b5 0x2fc411b88c31817) (w 0x1bac4178f130852 0xc8425188450ffa 0x2064605877c984b 0x2eb45e04c0b90d6))) (q (q (w 0x302c23584a50846 0x2eb619084a3046e 0x302e37d8429107d 0x2eb45f88c278b92) (w 0x126c612832302f2 0x84c00090bf17b6 0x28f458c4bad8946 0x84c0008a91147b)) (q (w 0x2a465d682c10946 0x186411b8a610ad5 0x20bc050814517e2 0x17b437588c3109a) (w 0x128c10980011782 0x1bec475883e94c3 0x2f042528a6108d6 0xb04548849b18e6))))) (q (q (q (q (w 0x45d682a1056e 0x2782530c4a30426 0x11b47374a9199ba 0x6a4796818c9633) (w 0x86c12d81170e62 0x8fc4c6904908da 0x5e42508a911632 0xc8c30182130002)) (q (w 0x2a3c069446d8642 0x300412781150536 0x39bc3b88f3e9523 0x413258cc23713da) (w 0x263482480fb0286 0x5e45488b19047e 0x126c25182130002 0xc8c190846d073e))) (q (q (w 0x1cda236c8e70946 0x213a548c0fb0286 0x2a44178825d202a 0x42fc530869d11ce) (w 0x17344318f049523 0x3bcc0a28ee10132 0x81c84a4b199b3a 0x2c643f682f32022)) (q (w 0xb0415b88e71522 0x42fc530869d08da 0x3b842c68a848fdb 0x3cfc7798d7f13da) (w 0xe7c639830d0542 0x11b415b82c10fda 0x1a7434b88e7115e 0x128c109800114c2)))) (q (q (q (w 0x2f3480d430da17e 0xc3415e832103ae 0x171c431430da17e 0x1df477984cd15ce) (w 0x128c70b84a488db 0x1a5e15e86ba8b1b 0x1aee46185c90ef9 0x97415b8f711e91)) (q (w 0xc3480d90bf0262 0x28da053c0a71ada 0x343c06b4131846e 0x1fb62128878861b) (w 0x2d8a4f6c0d71341 0x3c1c14d80d300f6 0x6847734a6184ba 0x151c2988ec09523))) (q (q (w 0x2eb600f8a9c9633 0x28f44278df907a1 0xadc06b8f4887a3 0x2f6e15b8f48947b) (w 0x2fc606380cf031d 0x300618780a71671 0x309643c85c710e9 0x28da17cc19d05f1)) (q (w 0x13242734c019802 0xc3c05383549857 0x6747954c019802 0xda420f4c2d857a) (w 0x31360fd852a986f 0x316e06b80071529 0x340d380071ded 0x1f0c2e8881c834f))))))) (q (q (q (q (q (q (w 0x1f42644c3b918e7 0xddc22b4c979576 0x2caa210c41b0842 0x2af45764c9d8b22) (w 0x3c1c0c54abd8532 0x31d419b8759057a 0x3dc428f8ff7158a 0x9741788041129e)) (q (w 0x75c77a4cb591ee 0x253c190829b053a 0x316e15e8c5a9977 0x11da662c20d047d) (w 0x40c3e34477878a 0x2b1e0598ac6999b 0x399257fc4f915fd 0x2f8266ecaed1d56))) (q (q (w 0x26245798c9d168e 0x11043684b47857e 0x16445a384db088e 0x136e15f8de71312) (w 0x2b7e56f88a10e25 0xafc2af84db0bdd 0x157e730872a89b7 0x2d1e0dd81df09d1)) (q (w 0x2f860f280fb1229 0xc7a34fc7190d3d 0x7ec047431f82de 0xbc476c87688e33) (w 0x253c68b8ef505de 0x327677d852a8ed3 0xc845ab82390ed1 0x47e001811e8ed3)))) (q (q (q (w 0x338e37a84291071 0x1d9247fc5cb11fd 0x23fc7904d218b92 0x35961078f7691ff) (w 0x3b126bdc27d20ed 0x127c57a4d9180b6 0x2ee05d8d0495eb 0x323a57ec54915f9)) (q (w 0xa045104c8f8a9e 0x341608b8e149443 0x25ba6d6c49b2145 0xff4740496f8a9e) (w 0x36fe24c8f989b73 0x41126e7c5511f71 0x17b45804dd18ab2 0x264e2f689929603))) (q (q (w 0xdd23e9c5010fa5 0x153c2224375867e 0x37a603e8ed6888b 0x401a4dbc2cf136d) (w 0x17b471e4ded8a0e 0x169668285a49bf3 0x13d2616c94d1859 0x13347d544f58986)) (q (w 0x2f5e0d18bd69bf7 0x20ca700c2c11e51 0x131413748338346 0x38467568fd484df) (w 0x62a38ccbc30e31 0x2bda061c0c90186 0x3c1c7c8808f0236 0x380c6dc40c996ba))))) (q (q (q (q (w 0x339a701c0cd0292 0x2132673cb850046 0x385642388491c96 0x3a6a70bc20b18e9) (w 0xadc1914e2598ce 0x253c62d8cba9c7b 0x96c701904898b7 0x33414e829b1976)) (q (w 0x39162e787c89c07 0x215272ac35519dd 0x5b472ace551672 0x30047c34e619802) (w 0x3dc45ed8a609cd7 0x172c35f87c91ceb 0x300480d8e6110b6 0xa6c80e82989d03))) (q (q (w 0x216c74082bf0d7e 0x1afe7308c010e72 0x39d2740cf310e7d 0xd4c3e14e7584ba) (w 0x3abc2e58e750f9e 0x51430c89610806 0x3a262f7854f1702 0x1bec2e58e751ebd)) (q (w 0x10ac37d4e8d8142 0x39d43b685cb10fe 0x5d46be8e8d1d12 0x3a26730901b0d7e) (w 0x20fc2e58e750f89 0x5d480d8e611d12 0x2e046cd4e758d7e 0x300439c8b391d13)))) (q (q (q (w 0x315c4204e8d9cc2 0x215c4188bc10dda 0x180c47388ec98af 0x2264296855d0d7a) (w 0x1da463388551b42 0x315c15f89210642 0x3984600830f0426 0x39147468b151cea)) (q (w 0x16aa3b4cc0110ae 0x157443b88750ae2 0x18bc1e1866e8ae3 0x21bc43681b10796) (w 0x742b884c309a2 0x27a44578cab0802 0x18644b090270c36 0x21321e1c0a1028a))) (q (q (w 0xf0c215887b0b9a 0xbbc77a81cf0436 0x51430d863b18fe 0x14b44a782810142) (w 0x1d441098e251b42 0x3a3458a8b39079e 0x1da40ba8e751b3e 0xd5467843c380c2)) (q (w 0x130e6008e548797 0x15c669a85d11c59 0x2c545c0862f996a 0xf0c2f784c31672) (w 0xf2a1e1ce750426 0x30041e18e6b129a 0x1afc26d860c8797 0xf2e1e182c10796)))))) (q (q (q (q (q (w 0x130e1de85510e65 0x3a2226dccad15fd 0xf04179460d82da 0x96c0f280d30cdf) (w 0x18ec39d829d0432 0x5144ed861b0352 0xf3c16087510142 0x18340b689b902e6)) (q (w 0xf0c1e5901b129a 0xb04530460d80c2 0x5b41e189b9217e 0x160a35fc60d0796) (w 0x145453f8769866e 0x164425685e30a6e 0x183435f85ef1312 0xf2c1e182c113c6))) (q (q (w 0x12d45a684548787 0x14942a8838c8797 0x1db43e2460d97ea 0x330c08b818c8d7f) (w 0x22823b6c2f305de 0x77c70048ed8142 0xf0c1914921833a 0x2bfe77a82ee94c3)) (q (w 0x253c6d085391c2e 0x84c6cf823e98af 0xf0c53082bd064a 0x17344614a61a036) (w 0x1a5c4da8c7f9ac6 0x30e41e18a611c7a 0x81c5ed4a618786 0x34d2700c25d11ee)))) (q (q (q (w 0x38041aa8ad595aa 0x29841e183250646 0x409c3fb43c39672 0x17bc1aa862e9c03) (w 0x84c1e18a61162a 0x13341a686d08787 0x17bc2a383c28c5f 0x392c35b88c08787)) (q (w 0x29860818b6a8d6f 0x2662133c2670fa9 0x3ada5b5c1b30aa6 0x1f22722c1c10aae) (w 0x36523e2c7c5084e 0x39562a981f71786 0x18da730c5530a49 0x8d419243c38786))) (q (q (w 0x154c31b4e6b8c6e 0x109c41f4e758bde 0x171c7784e8990b6 0x171e1aa8c251dda) (w 0x2c1c4ed84c30e81 0x32414d81a90132 0x9747b88bdb179a 0x2cba064c5c70bde)) (q (w 0x322261c3330682 0x5cc25a40c998de 0xd542e58d348b8f 0xd5477840c98192) (w 0x4012064c0c910f2 0xaf417c4b07833a 0x248e491834e85f3 0x1c1a064cb390191))))) (q (q (q (q (w 0x5e2597c7c7198e 0x173470a4c259dba 0x51430d89e91dde 0x38946d0852d1b36) (w 0xc747018cbb0132 0xf0c2f785511b3e 0xaf427b43c38192 0x367c1e183211d36)) (q (w 0xaf462b43c38192 0x3241e18e3d0646 0xf0c65a85ee8787 0x3266378b390192) (w 0x15c21e1cb6115d9 0x1612064c0c906aa 0x179477984cb01ae 0x109c42a44f79852))) (q (q (w 0x3c422b8c8771072 0xaf46c54a6194c2 0x315e3e287d496c3 0x32269ac231064d) (w 0x2982064cb151672 0x96c7914a618142 0xa6410f82ee9c07 0x38960f48c749c2b)) (q (w 0x130e19e83370985 0x390270acef51c29 0x62c7634e8d8366 0x161c1f984209d27) (w 0xf5c620825f018e 0x9745498a9c9d3b 0x96c0638a949d4f 0x265606089949d57)))) (q (q (q (w 0x3e440c78ee1011d 0x3b1e02088f69d8b 0x23da549ca9317f5 0x7bc30f4ed183ea) (w 0x44c0ad41ef85e6 0xbc412d818a82b7 0x2bdc82d461f85e6 0x3b66753905a9daf)) (q (w 0x187a76bc3c51dad 0xf1476b86930026 0x227c06085709daf 0x416c75380991582) (w 0x45c3a0871d1092 0x3b62773c4a30236 0x3b5c773869300f6 0x17443b24ed7878a))) (q (q (w 0x3b5c64b47538ea6 0xf4c2c34ed7878a 0x3b4425f8f1c9db3 0x1b62768c0410086) (w 0x36c16e4995932a 0x265404781950332 0x3b5a261c3fd0986 0x46c00a499598de)) (q (w 0xfa47584ed78232 0x3c2758c3db068a 0x96c5494ee782f6 0x3bc675584c29527) (w 0xc62758ceb119d9 0x20141a74ef78562 0x3a361198e8c900b 0x6640c68f551d2d)))))))) (q (q (q (q (q (q (q (w 0x2652787c18f0316 0x172449f49959672 0x3c4e11985689e23 0x153411981b30449) (w 0x36ae29a8daa9e47 0x2c4a63dcc7b0c3d 0x2bdc7624b13810a 0x3ca66e187dc9d8b)) (q (w 0x1622099c17d0265 0x122a795c0810106 0x29547254f2d92d2 0x1d045e786d694ab) (w 0x3d1e4e980f09e63 0x8a411581dd1c49 0x3d26014841e9c4b 0x2d42673c00519cd))) (q (q (w 0x300a5a8c3430a6e 0x165c76c4f698a16 0x3dd61eb85889db3 0x238c7254f7784be) (w 0xcdc199841891c7 0xa7c05c82dc9ef7 0x6540c4818d011e 0x14d48594f7f8332)) (q (w 0x3e1e0fb823a9f0b 0x2382577cc2b15dd 0x341a615c33d0666 0xda44648cd5031e) (w 0x28865108fde9193 0x22d446f838b1191 0x14b47b648c98aa2 0x3e4e21c8f7a91bf)))) (q (q (q (w 0x2aaa7ccc23718e9 0x2aae4b48b311506 0x148a53dca7914f5 0x38c27d4c3930732) (w 0x3eae0b880e31312 0x243a7d6cc830f69 0x3ede3da886d035a 0x3a4a062c0c51891)) (q (w 0x2dc5154c49832e 0x6240ca8eb69d27 0x27bc0c789ef1f73 0x3ef61de886c93df) (w 0x3e1a624c18f1891 0x14942b281df040e 0x5b42584f878ad2 0x3f560fa8ae28963))) (q (q (w 0x3f7e42f880d069d 0x33aa5dbc247176d 0x3f8619c83370026 0x246a7f3c1fb0315) (w 0x9e404b4fed8afe 0x352802c0f101ee 0x1a1c3d050078a62 0x1fa47b087a0a013)) (q (w 0x7c20f500f8e5a 0xa9c4e650118046 0x40441b95013813e 0x2436066890d083e) (w 0x216a80aca371081 0x32c67447ed8fda 0x40861568cd6a03b 0x12f41cc89690925))))) (q (q (q (q (w 0x131c7525023975e 0xd0c1a2848a9d4b 0x40b62ca8b20a057 0x2ebc25e83991e59) (w 0x40e61cc8b429e5b 0x40ee1c98feb0e19 0x8dc18e80891de5 0xe6438685230472)) (q (w 0x1f485740898a8e 0x141c601503d800a 0x248e4eb8922a087 0x38c4486811f06e5) (w 0x216208fc0cd083e 0xaa4189490d9c1e 0x6942638e968627 0x3e2c1ee85bc9c1f))) (q (q (w 0x3f8a1eec47f0906 0x1b327f1cf8b093a 0x3e2c54446cd80fa 0x2db624e8b6c9513) (w 0x38da822c1731fb5 0x2e42545c2d11516 0x13ae2e184eb0aae 0x216271bc3b910b5)) (q (w 0xb3c69a50478772 0x41261b289049a6b 0x2f42826c5df0631 0x413e263819f0992) (w 0x139a828c95d0281 0x131c26489d70822 0x2e7424644c98bda 0x275e5d784bd0732)))) (q (q (q (w 0x125440e8b391535 0x41662e8884120a7 0x30d2402c5471009 0x17447094c358686) (w 0x33c5c45059a0b2 0x30d42988b429713 0x17bc28a8ff0a0b7 0x41760668d3105ae)) (q (w 0x13022ffc5ff0631 0x9467d5061813e 0x12f41b18ba7083e 0x2e4c1a750638a9e) (w 0x14c42a38ea51772 0x2ee604f90509727 0x40e2832c4371289 0x4192833cc3513ae))) (q (q (w 0x12547c95069929e 0xcfc1a08f910916 0x2b9c12e8ad89f27 0x40e453c8be2a0db) (w 0x2f8e2a38ea9092a 0x10c624a83eb0861 0x3d2654e8f491d4d 0x408c5f185c91281)) (q (w 0x2a6a837ce31091e 0x41bc40e902317c6 0x2ee25f1c48f1c62 0x331c3994bb9855a) (w 0xc2418b506f8e1e 0x41de0818914a0eb 0x2ce24d2c1ad1349 0x41ee2479079892a)))))) (q (q (q (q (q (w 0x125408f80cd1e91 0x34fc3f0411f891e 0x289269fc5c90e26 0x1eec37d81ad1296) (w 0x47c69f87f110e6 0x38c4247801702d6 0x24e40fd876a823f 0x47e0f29059023e)) (q (w 0x1d1a3b5c5c91c59 0x1dac427872320ee 0x79400b811f15d6 0x15ec29185290aa6) (w 0xe6483d8a890afe 0xf5c5418493096a 0x3e2c8118b370862 0x123c24a8be30872))) (q (q (w 0x7a406b40179c62 0x40d4179811f84ae 0x3e5c3c844318252 0x41e2a48106891f) (w 0xbc23b5ca0f18a9 0x2a7208fc2f3023e 0x62a49cc1c5019e 0x23dc5b18041022a)) (q (w 0x27ee24e89fa8083 0x27ea541ccb11651 0x10ec25a49fb8226 0x56e0b2815a95d7) (w 0x2ca624a84390b8d 0x236610c88d92099 0x13aa59bc115031d 0x15ec64c84ff06c6)))) (q (q (q (w 0x10e41ee89231f16 0xf7624a847f0906 0x155c1b781c309dd 0x4540c582ee8907) (w 0x283c3b584eb9212 0x1b9c5d18a248ed7 0x248e40f87dd0f4e 0x10259bc117166d)) (q (w 0x45c27549399272 0x2e8e682800c89d7 0x1ed43a089190de9 0x9745418ac497c7) (w 0x31560b782da9507 0x31c2682c49d02b5 0xb3c18f4c718226 0x34fe0b88fda863f))) (q (q (w 0x2672716c5531315 0x3f0a718c3990726 0x35c1198daf036a 0x35020dac5531b56) (w 0x38de6d685c91c6e 0x161c5658257036a 0xfac1fb83f11f2a 0x3cb4718848b1d4a)) (q (w 0x7dc2a98e2d2056 0x3bac8314f97a17e 0x153c25e904f1556 0xaa454c4aab892a) (w 0xaa4467c8cf1533 0x1eec43f8ebd035a 0x17246a087f110e6 0x3e5c83c8aab0c6e))))) (q (q (q (q (w 0x125477585c7002e 0x172443545c7802e 0x2cdc76245c78b8e 0x3bac64c8c411712) (w 0x97458a8e0f20da 0x5c24a847f0b8e 0x2b2a23fcf97217e 0x1d1a2e3c3eb07e2)) (q (w 0x3c3c8088c71024e 0x49e56583d70b02 0x8743238247122d 0x49c22b89fb0e8e) (w 0x21cc3dd887f035a 0x7940fd85c90fe2 0xe641c985270a46 0x42fc00b85c70916))) (q (q (w 0x3e5c31b85472056 0x1c92093c47f1e5a 0x1eec3a386fb0bbe 0x161c12385c90fe2) (w 0x40e424583eb07ee 0x3e5c093849d0002 0x49e23f8f2d2056 0x4a4179851b1685)) (q (w 0x25a42c382570cce 0x424583eb07ee 0x5c0938b392072 0x3cb48158f97217e) (w 0x17243f6412788fe 0x49e23f81270c8f 0x1fb61a5834d0915 0x115c0dc839d1de5)))) (q (q (q (w 0x3bc45f88f49153a 0x245e723852703f6 0x245c4fdc51f11ed 0x122c83683990726) (w 0x245e796902b0b8e 0x2aae1f583f71f29 0x245434e858d0e71 0x6a45b180fb0c7e)) (q (w 0x149c20981e5153a 0x127400086372072 0x40ac23289170bda 0x122c1c983990fda) (w 0x3cb45558ad91f2a 0x2f6c1ad463f84ba 0x3e541eb863f1ee2 0x49c12e8aab15b2))) (q (q (w 0x3e5c23f8f2d0fda 0x3e1430b4127a17e 0x11fe2a385051a5a 0x1e4248bc4391fc5) (w 0x32e4178851f1fda 0x10e4094817105e6 0x12547ed84950bde 0x42fc48b84391f16)) (q (w 0x11fa3c8c017024e 0x32643e18d8919ea 0x49c21c80171f16 0x41140209059092a) (w 0x3e2c64c87911712 0x49c00b84950872 0x151c7b9852688ff 0x62a3c8c3930732))))))) (q (q (q (q (w 0x44c63881611bd2 0x21b40d687b4922f 0x2b2c2bd8a8897b7 0x11fc59c86468af7) (w 0x3bcc6d3812e8c8f 0x161c55b82610862 0xfe41fb89691832 0x38c42458bd907d6)) (q (w 0x3cea097c7ed03ee 0xfac1fb8c19156e 0x2b2e04f89588863 0x1eec3a386fb035a) (w 0x18dc2e487f110e6 0x42fc00b812f0002 0x11fc7968647093a 0xfdc5444c71824e))) (q (q (w 0x1fb4815848b17b2 0x11fc6388e369b4f 0x3f647794c718c8e 0x148c72380890472) (w 0x2261cc83930e1a 0xeb226ec4dd1789 0xfac1fb89691832 0x40c2044c0890916)) (q (w 0x38441cc8c190472 0x13740448bd9080e 0x38dc044c5ed0fda 0x5c3238c71217e) (w 0x40ea1d6c47f024e 0xe3459f46478a8e 0xa4420e83730006 0xfac1fb85c10b0e)))) (w 0x361c29a86470916 0x41648158bff2086 0xb3f8a8e 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,123160269013145),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,1116972981198831736),(11,76171292748755189823455388),(27,76473745668175471400386712),(32,8965991420967171367046),(35,86747326891865029514354710),(48,1982650),(49,113261375897743),(50,963870386419859607),(68,2810232856632500757888953084211146230852968605),(70,8117409665079062012051),(71,7158165463545855164550),(72,1026919682966642856),(83,1004403328727646255),(85,12483493912),(87,118477903405421912725274630),(88,1121529912375025817),(93,968361341193633816),(97,7158160953350030549130),(98,8966117537701803843731),(100,136354341593271),(106,1071986468854546636),(107,1026919683100868776),(112,108202698242195238399959087),(116,1071969424813433002),(117,108202661326189092844003375),(118,1049464069583937707),(126,130857454854339),(127,1089973926376145069),(130,711654509138894875),(131,132506654736553),(135,6899474127524970487839),(136,113643491624268673533354039),(143,8966144543353965183130),(146,1292583674616979482),(147,623996742166760799109807358043),(151,343046003006897065171917529278055491952797),(152,927847637990088801),(153,4543804506497560867061540144218260),(158,207260022423574),(172,126456924520550),(173,8191228173170173534365),(174,8486466160789045043374),(193,8966144543354501931158),(194,11289920815357093109778),(195,23757471843),(196,873790146729820294),(197,873792345753075846),(198,873796743799586950),(199,124804368777350),(200,1090003058870198351),(201,14905419600110310195234),(202,873791246241448070),(203,873793445264703622),(204,873797843311214726),(211,1026919682631073959),(213,9335079442970366541992),(216,10847144912192706764806),(218,596756620582716185390720868522),(227,819750800968704134),(228,1035927981531660455),(229,1035923583082487942),(230,1035927981128999046),(233,1139547609419407541),(243,1342104577746755594),(245,72844938756707060769087634),(247,8412557571358463312011),(254,837765199746654346),(260,8965991420965426512006),(266,4612231005115496538168),(273,55012618834602977764950150),(288,131954281685166),(289,1080977172749623354),(294,12470512453668838203410),(305,837769598330101906),(306,1089971177462849682),(307,16644522104),(311,7626493056676983223126425174900802),(321,1139544862452531371),(322,73450139590326567721648266),(338,73450656099160081095139478),(346,8412719699296049758367),(369,15436062822),(373,623997043402050974995499638963),(380,8929264569304701395113),(381,19261644847),(385,569521333742904006832356163752),(387,119311374639259),(390,6789212565475876470904),(392,2398346976348290105366),(393,11806479223652350386231),(394,1020159311048953521966351392824),(399,869291496448434329),(413,7896048723000072126550),(426,1818831),(427,1468220762757849094),(428,1468229558850871302),(429,7158178974896976445586),(432,932356187030143111),(435,133606166216734),(440,963883583378350214),(441,1035941177416278150),(442,1035949974448890061),(447,8892398124748299206850),(448,5111756551216299013700069774164103),(449,134156727935186),(450,1486237360156401674),(452,1121528812796190873),(454,113263389532298),(458,139104933011687),(462,1094492919233421465),(469,113813011087502),(470,623995230197802515033746751579),(471,122059683381387),(473,52896666536813259746492494),(480,86871888846983),(481,8486331036855090684078),(484,113652014691080266635214904),(485,74961702850856956573515928),(487,16242098262),(488,12987642871350889218145),(492,117661972979858),(493,133055135768722),(494,616567590331070159102563336349),(509,134702188167317),(511,131951999180830),(528,614085967522769794793001386134),(530,1135020364117450849),(536,5050921696969480116896857270435992),(546,8966162581944348033224),(558,8264983604474263158880),(566,76170776086781144694358184),(567,16106922043),(568,9150404801458388541468),(569,15052993577442286780445),(571,1080962878159519841),(572,138548934877277),(573,307039356319764441765379588124),(575,623995230345403494169795117147),(577,1040455773166362759),(583,549710667370013839715072196760),(584,1860035030454681622),(600,8302034753247350628511),(605,968389382498336903),(607,16242229475),(608,211692274780987414),(609,5030592245946530068857430998073478),(610,206716307021912),(612,1094501718413795543),(619,1116942189973676087),(621,5050916748534422449210336013197495),(622,8892326045161075613853),(626,8523418192982236782734),(629,8965991420965426520198),(634,36271648864090106494255138),(635,1139544862452252840),(637,12987624833859011223644),(646,1117024664621465768),(647,1080992019110232232),(648,1117020816129196200),(649,1117024664621220008),(663,307042076661049923723839471650),(669,12987624852547017867351),(672,564557181948510455547890466969),(674,1135039063399170220),(687,133053390503966),(688,16175186149),(694,9150670557825929183400),(696,9150666047630171045977),(697,1819518576525467666),(701,338961617621974502338364329209954603434178),(710,106394622792125097779667036),(711,13724936101522781667380),(720,1117027414004564148),(721,1117027414004367540),(722,9335056922223987499165),(723,1135043461982617780),(739,569519521608692809984114229442),(747,8597191663976556691608),(749,75264635291046463315312792),(750,9150512902143969075257),(751,1116992773347090489),(760,247613398103490317664657686534),(761,14499438098204019736582),(762,14315123789751604543522),(763,14942159955973048975366),(764,15089733908562725388294),(765,15089887040847405711394),(766,3449143),(767,508966138500620344),(768,19260629030),(769,3547439),(770,20871389240),(771,842270997457633426),(772,3318025),(774,8929287105445987958922),(775,3449113),(776,3547417),(777,16980541681),(778,1040455773703315625),(779,1121528814339956912),(782,963869287847886934),(783,7158178974345274146950),(784,14647165183078376472610),(785,68915671611059932532818076),(786,2515266397298923014271456770277404),(787,3187043),(788,3187015),(789,1004405532986228875),(791,133606032556246),(792,3186987),(793,1103507265045233832),(795,1425454),(797,3481903),(799,2810231495502688265741778511467099589388460206),(800,968391031765778567),(801,3055923),(802,122609438769182),(803,132505983885485),(806,3547447),(807,8191286716664982528139),(808,8412544060560386654376),(810,106115221545129),(811,122601586933790),(812,80273610948709),(817,3547457),(818,1090003065044353121),(819,9150454355355659141272),(820,16980517096),(821,3318099),(822,1824012830304206914),(823,842266599411122311),(824,711649014735487006),(826,1035908187906162790),(827,122602056794142),(829,3383631),(831,3481935),(832,4612122915974116999197),(834,7969817691493806317718),(835,1116998270905163831),(836,188572754477144),(838,3514711),(840,1103480874954039442),(841,1080944184179867760),(843,1085473625350676640),(844,3514721),(845,8965991420966903046278),(847,810742502202245148),(849,74960116241692341310070841),(850,4464621031976145272902),(851,3449191),(852,1400676115538296870),(855,8855473044873370263623),(856,102816082608270),(857,9335169525410422022298),(858,8523350641186648252554),(859,4464634545524142039128),(860,24763703352),(861,138550546104488),(863,9150548933144977547322),(864,1121520013012099225),(865,130857722667147),(867,136905372827879),(868,27112915043),(870,102266997989527),(871,1035941177416278159),(872,1099011914909532372),(873,138554572750960),(876,684627416971264024),(895,9335151481867203108922),(896,134156727574675),(897,27506272422466404982448157),(901,138552291049550),(902,1085498366912733360),(907,1017936125158047882),(908,5111761503277064107483610397950086),(914,252231819058208793),(915,1139534965505482925),(925,1121502422369714342),(926,626469599377402717224318861506),(932,5132014198391760184254888191639630),(933,4464634531777360658457),(935,819735405792378934),(936,16241590296),(937,102264380407942),(939,864771402066083904),(940,1035943925054292115),(941,76473708765686720454156471),(942,927821796849270862),(943,1004364845820887070),(944,1747451636638908482),(946,80273610948698),(947,1008886590141939808),(948,134156727894211),(949,8965991420966634496134),(950,873801143456866438),(952,157236001497113),(953,138553498271835),(954,1896081970556502072),(956,10551947485560401289245),(957,1121529364297384163),(958,1135006073687965820),(959,68915671624570731414888598),(960,108210888601076362436591694),(964,4464580488032076365849),(967,12483739702),(968,11142918909540558037030),(969,7121276478999942758446),(970,65289816507438526505386137),(971,102816753819818),(973,133055471313042),(994,8265105217604838694970),(1001,9187519004481060266153),(1014,138553834864861),(1025,963870381855465495),(1026,626472622171585122908642017474),(1040,9335147005764091469994),(1049,76473708517959602481078422),(1076,9187573050975391776947),(1086,16913416378),(1088,1117005965339533409),(1089,1117015866715603057),(1090,3383655),(1091,2941249),(1092,3383583),(1093,3210026235790281138202),(1094,1860019085119840278),(1095,252231818856939542),(1096,468430992672415782),(1097,197365491646502),(1098,3800470670434248286250),(1099,124259713802379),(1100,9150621011627119288416),(1101,23018872888),(1102,1116946039942357079),(1103,9150666047626010296409),(1104,1288079525166702614),(1105,783720354011013254),(1106,29058670648),(1107,24092614712),(1108,2941215),(1109,19260776504),(1110,12550815771),(1111,3449209),(1112,4464621029226359300152),(1113,544999333566095416),(1114,1071975473000079495),(1115,133606233923782),(1116,8412692696941886718105),(1117,3383599),(1118,136904298954967),(1119,4464634536726975152184),(1120,13872496542763753201752),(1121,98967590600794),(1122,23689682966),(1123,3088695),(1124,8523395679932774998210),(1125,1697914241036337190),(1126,131951999328286),(1127,601675432936124829964601581606),(1128,3481959),(1129,824256599686439062),(1130,100617260703894),(1131,1040450275608510671),(1132,9150404799259365204010),(1133,15973843139),(1134,1071978770998050887),(1135,8744301688622559010872),(1136,614090803816416130059610947782),(1137,1616858794263674983),(1138,1071978770997665931),(1139,3547423),(1140,1360143716006092842),(1141,436899197472727065),(1142,10551947485560669724697),(1143,828762948495417479),(1144,16106922074),(1145,508966138500472874),(1146,12550750235),(1147,133603213631658),(1148,8412557569709867106472),(1149,770141377353998358),(1150,11806618818198368641080),(1151,138554572750945),(1152,166033168457775),(1153,73450656274817509529845928),(1154,68916963040788673358667911),(1155,15436562534),(1156,8965991420966902775942),(1157,932354531118497878),(1158,1117024664016584783),(1159,11437526296992653131814),(1160,1135043461982617785),(1161,4464621031976212299832),(1162,25841342079002),(1163,4503227304867365651430536746483850),(1164,157233854013465),(1165,1121530463943147702),(1166,139104596893867),(1167,1013416029701980302),(1168,76171514204247570341306537),(1169,554659404363929979563012718670),(1170,1121523864993988761),(1171,1139547611231568050),(1172,1139543212849643722),(1173,35738154688534),(1174,9334921798841869369497),(1175,1013431975439237273),(1176,963850593868234838),(1177,2892097),(1178,9150404799260976144438),(1179,16912957531),(1180,73450766905731361239654557),(1181,2064579),(1182,707150362641645626),(1183,1134987379708313724),(1184,138554572914812),(1185,76472970819346635487969433),(1186,9335079445721964413122),(1187,1139531664957218976),(1188,5866722219609308217422),(1189,21542330406),(1190,139104932995265),(1191,2072805),(1192,64080595611984007657504902),(1193,3383607),(1194,1396214294466838550),(1195,292764215704494102),(1196,292764214899187734),(1197,2810167),(1198,1292563883072208918),(1199,16980418780),(1200,3449175),(1201,2810143),(1202,1026923531458674856),(1203,3383639),(1204,133605831188693),(1205,123709554950303),(1206,1292563332980850710),(1207,133606166577325),(1208,106114617548960),(1209,9150548936445525671993),(1210,1040432131183337622),(1211,9150593984536427307062),(1212,3514655),(1213,9187573042176412975271),(1214,9150593972441799458873),(1215,68008792688825782694953014),(1216,3247018808625449877526),(1217,7121285487298574753916),(1218,1121529913448792245),(1219,8191196629828960985235),(1220,1139547611231617208),(1221,15973753047),(1222,869297544769192109),(1223,16309330098),(1224,12550815883),(1225,8228076619823022727303),(1226,9150621010532305518689),(1227,842260551895662682),(1228,1071959527463968934),(1229,122060220686486),(1230,129755929600175),(1231,132504104665263),(1232,1139547611231699122),(1233,133606502359210),(1234,463906499774046255),(1235,15973753039),(1236,170976138706966),(1237,11437823592292419944470),(1238,1139547611231748312),(1239,8966144558197707735208),(1240,1085494517078286505),(1241,2941271),(1242,132504104575136),(1243,123708011520153),(1244,123708011634841),(1245,71939277553793149131014278),(1246,569517707961641409315949715604),(1247,396364600662286358),(1248,3247018808627060531226),(1249,1040432130981970062),(1250,16912924726),(1251,1134992872366907451),(1252,130857387450534),(1253,13208413754460270542886),(1254,35737886253078),(1255,783706608773414958),(1256,121508115734677),(1257,116560246309013),(1258,1008892084880662555),(1259,5132051338406696531575841243021468),(1260,1013428127551529110),(1261,25841073643542),(1262,1085498363892539559),(1263,8781519474430888452238),(1264,102816619602090),(1265,16711983288),(1266,238055474978858),(1267,1085498366644265136),(1268,3481969),(1269,133605831123122),(1270,626472924476817994559859818664),(1271,5030631864864080842855145771516042),(1272,1116994424628682904),(1273,35737886384166),(1274,601710798517813549942376390790),(1275,132507124637865),(1276,1071974922706862215),(1277,1094506116325793975),(1278,1116998273120780461),(1279,864792845160399020),(1280,130856783569091),(1281,1035927975893524519),(1282,12550750259),(1283,12549775403),(1284,1080917242721591321),(1285,8781650092012610896007),(1286,102816753819802),(1287,102816082534539),(1288,1693488165703065656),(1289,7969714103204348854407),(1290,55617229250801190030196882),(1291,74962367014717751138296006),(1292,9150512885652569923662),(1293,71939277553780504478728327),(1294,4464580488031405129753),(1295,292764765796057110),(1296,7896026205551489114135),(1297,132504104542361),(1298,175926222970905),(1299,13872496542762075086873),(1300,13208332681418425950255),(1301,932333094467453063),(1302,16980476021),(1303,130857051578507),(1304,131956428505167),(1305,130857051480203),(1306,175929981149239),(1307,16107815009),(1308,13872496541113814548536),(1309,67405547493827958780666004),(1310,623995230455957841328267952296),(1311,16980344949),(1312,139104597450972),(1313,7084261359569871495198),(1314,1116999922856960055),(1315,131956429406286),(1316,2398346976349900914710),(1317,2066283061724846440470),(1318,139102986346675),(1319,133055873933342),(1320,1071952929991499918),(1321,132504104657065),(1322,13577943169910354878567),(1323,132506990731465),(1324,133057014022241),(1325,136355548954721),(1326,8264825944947636494359),(1327,1441257444075831320),(1328,36574249204354882658869273),(1329,74959009283906837427200087),(1330,3023191),(1331,132506319282349),(1332,8892402627248079364297),(1333,8191327264457946112150),(1334,100616656593031),(1335,131954280882240),(1336,1040449725315760270),(1337,999917328870465671),(1338,68916963067816319242567830),(1339,74962293218737005958824136),(1340,8412728726839155589314),(1341,68917073721254765286408352),(1342,1013431976714297501),(1343,9187505493132019597506),(1344,1116998273120706712),(1345,9187573047676185829559),(1346,13872496542762007986201),(1347,31435871654542306642878486),(1348,9187577558973267247304),(1349,1121515067424448672),(1350,96218408665227),(1351,101167352135815),(1352,1139547061408899245),(1353,69520134534379144305860742),(1354,8486326530506415587462),(1355,1080970025589129376),(1356,1042418959786412277015595376678),(1357,16106864719),(1358,1094477526070509718),(1359,1094477526070542490),(1360,106115154387104),(1361,139104060383445),(1362,2029367053930761338902),(1363,3209985700644520189978),(1364,16980517084),(1365,1094496219781619895),(1366,391843957598208031),(1367,15503966415),(1368,1013412731167121555),(1369,1585320401323089945),(1370,1121530462063894697),(1371,136905573990569),(1372,13208413754460270772294),(1373,16107044923),(1374,8486371569801828384942),(1375,29319808829440772280672285),(1376,3579078226246335963158),(1377,1288077324264357913),(1378,1094498968359362743),(1379,828762948898070675),(1380,252231819058208790),(1381,292764214899236889),(1382,10551929455767118389273),(1383,1693488165703065688),(1384,1121530462130938039),(1385,1121528814340202672),(1386,138554572914874),(1387,106115221397657),(1388,623996742240588306150480822446),(1389,8412728726838417309849),(1390,134702725243050),(1391,1288115259294605334),(1392,1040449725517127830),(1393,69520872399639044158505094),(1394,1139541562776740045),(1395,1099011914909311159),(1396,1544765462205054998),(1397,1013431976378761369),(1398,8486331036855090659496),(1399,74962256325246109492125894),(1400,23018594326),(1401,76473745663680668939780273),(1402,1085481323139948679),(1403,1094477526070411403),(1404,396364601467592726),(1405,1288077325875011610),(1406,1085494518957400233),(1407,8412557571358731878568),(1408,8228072111824878878862),(1409,10552240255272455757852),(1410,1035925232752582790),(1411,8929061902373466005673),(1412,9187573055923462873301),(1413,307044495029306091031446962228),(1414,10588976081698453446681),(1415,25841342078998),(1416,869295345343209638),(1417,116010826260627),(1418,1892574),(1419,9187550532427432263849),(1420,9335137993064527020204),(1421,1121529913046130869),(1422,1008889887535603799),(1423,8781690634858376061063),(1424,1121530463808970968),(1425,1121502422369616022),(1426,1139547611231781084),(1427,1071986468586119307),(1428,1121520016703365277),(1429,9187577558973266985127),(1430,1121529911972389045),(1431,1288131758478802975),(1432,9298276039463033012434),(1433,1022417731398590602),(1434,1121528813333258409),(1435,1022419930287661190),(1436,1974494),(1437,139104933011692),(1438,1121523315305160857),(1439,2810232856632500772744535787095128332308005047),(1440,11437373169657520209951),(1441,9150670557827942875336),(1442,56221839824645732097507474),(1443,8781690634856765464745),(1444,1139544312227045589),(1445,35737886253082),(1446,123709958037664),(1447,102816283877533),(1448,9335151504965538259138),(1449,72846562344876531941646392),(1450,123709823844559),(1451,16175128798),(1452,16913399905),(1453,10551947485558790660121),(1454,1094475876803010707),(1455,391848905467682847),(1456,4827778044664508610275629688283308),(1457,133603213631642),(1458,3247018815222519644185),(1459,1121523315976560841),(1460,132507124498605),(1461,842273747444818089),(1462,1040450275608092807),(1463,9298253519815964197066),(1464,12618009843415447429145),(1465,71938244396500788295458962),(1466,396364601467592729),(1467,544983389170819097),(1468,12655605966224877092920),(1469,123709823844567),(1470,31133086873890274500886550),(1471,157234122448925),(1472,1843407),(1473,66498742309027761852973196),(1474,999917328870269063),(1475,1071986468854669517),(1476,8191327264457543311495),(1477,9335079443521531822237),(1478,1085494518957662409),(1479,134702725243034),(1480,9187550532427432255689),(1481,5132051341428937266612872309997762),(1482,102816216883354),(1483,76171477315283916290687186),(1484,8228175697365288943754),(1485,133606502359242),(1486,1139544311555875029),(1487,1139544311555596466),(1488,9335056917825940988060),(1489,8412557569709195894923),(1490,4464548965583463874585),(1491,1071983720075436198),(1492,1139523967234474062),(1493,157236001693727),(1494,8965959893569615552647),(1495,8966180596343327277250),(1496,8523395679932774531207),(1497,68916704772860842610278535),(1498,139104395927753),(1499,11437787536557365993494),(1500,4464359784710018383897),(1501,1121529912039489715),(1502,12550643851),(1503,1013431976714576029),(1504,1117015867252736089),(1505,1135039063466205371),(1506,12550774938),(1507,136902151168176),(1508,1013431976714756297),(1509,1139543762806620361),(1510,1094477526137757862),(1511,4464621029226359300121),(1512,71939646596776408078729384),(1513,21476352065),(1514,132506319446221),(1515,75264524673627466696622253),(1516,9187505488733838868674),(1517,8855473083357954695207),(1518,1288152102867239002),(1519,9187505488733100589209),(1520,94018646433823),(1521,10552618574138595016816),(1522,16175136973),(1523,9335119979767274209474),(1524,1121523865061171353),(1525,626472924366146514227314466984),(1526,16980345005),(1527,139104932823221),(1528,1022435325195247754),(1529,1089973926376145066),(1530,133056746307754),(1531,1085498367650767017),(1532,71939794157218200886567112),(1533,842273746773524627),(1534,1612416766616059942),(1535,1121529912375042229),(1536,106115153797167),(1537,1121523865061089449),(1538,1139547611097399465),(1539,864788446912536744),(1540,1121520016703463627),(1541,9298122867041077305433),(1542,12550815917),(1543,1008923974476701785),(1544,23689961528),(1545,1288059732078313497),(1546,13825450081),(1547,999917328870719511),(1548,1121529911972421813),(1549,71937986182620551457398957),(1550,139104597450925),(1551,73450729886136926427553966),(1552,8781668103664690380938),(1553,9335174029561080512725),(1554,554662124151880725197212598428),(1555,9298122867039265316953),(1556,16980541613),(1557,74962256325246109626417347),(1558,9187568552321285021865),(1559,16980345037),(1560,9335079445721360433346),(1561,8781690632659353026761),(1562,123160135016604),(1563,8523395679932774998166),(1564,136902151168160),(1565,1288079526777315350),(1566,1026942225639629000),(1567,594283158540468290710104785064),(1568,8966117537701804040339),(1569,1121529913046376658),(1570,1121529913046393045),(1571,12618090910408166268950),(1572,76171182144840392332361862),(1573,9335137994166119268546),(1574,1071980969685639307),(1575,1094477525197996179),(1576,819754099772031030),(1577,100067437764751),(1578,614076596982460083579682824349),(1579,9150593984536695742522),(1580,11437373169657520111641),(1581,5132019140479514595132232758034582),(1582,76473745596118427655225504),(1583,139104597278925),(1584,139104530170037),(1585,139104530301109),(1586,76171514204269013099806900),(1587,131953543487662),(1588,9039999100583060857002),(1589,74962367014717751138255046),(1590,7626800096939443895885715120914528),(1591,1818799),(1593,13825949774),(1594,1026919682631098536),(1595,247605539200120032794440384522),(1596,1071986467243679883),(1597,7158178974346683564166),(1598,131953609793590),(1599,133052987965608),(1600,1013428126947156118),(1601,113261912399926),(1602,563003285641371677),(1603,1080977172481187894),(1604,113262180835425),(1605,102816284008602),(1606,873792346357121158),(1607,133606166577322),(1608,102816283836555),(1609,21542330410),(1610,35738154688538),(1611,16107651184),(1612,8412728729037172129949),(1613,68917073752784910211891357),(1614,8781668095417279299740),(1615,133605831155925),(1616,12550791322),(1617,133606166700245),(1618,8892402596458196713614),(1619,119311374639250),(1620,15973671119),(1621,396364600662286361),(1622,75264524646614667106132162),(1623,8781695141208057569449),(1624,14564352151),(1625,133603213615274),(1626,626471110940523609084204081326),(1627,106115020095641),(1628,133603213394067),(1629,76471679376112044857458838),(1630,1049465169229701263),(1631,1121529913046163637),(1632,1040428282691272873),(1633,12550750355),(1634,1080994214576505000),(1635,157236269932573),(1636,999912930018713742),(1637,131956429013022),(1638,837701418608730139),(1639,1896072624640639014),(1640,1103514961828012178),(1641,999912928475046027),(1642,67103352950434546278785162),(1643,4827785482278861670450123736801302),(1644,34760196396652087829258262),(1645,132507124490413),(1646,599232499111769452597506064552),(1647,24092467238),(1648,463924642386993199),(1649,8855401009271242760281),(1650,6899906535768877908119),(1651,8929224049000266719367),(1652,873796744135131270),(1653,8966135548799832473746),(1654,69521425950599287017750662),(1655,123159127662688),(1656,131956429406304),(1657,16616688737389691836617105506075492358),(1658,16175055023),(1659,71939498851661743459262606),(1660,968361341193633882),(1661,71939609680754869359984774),(1662,122059683487883),(1663,9150666050929376960608),(1664,139104396050608),(1665,589329282504820461436558229638),(1666,7932973756138239811741),(1667,1040455773166624934),(1668,69823878766432928203858114),(1669,9335174031209945268380),(1670,1139544861177446556),(1671,15369437304),(1672,3800322043399670800406),(1673,15033311322),(1674,176474770718758),(1675,132504104665261),(1676,1049460773398061206),(1677,7896134288640320413774),(1678,1071983720074961031),(1679,7158165463547197513866),(1680,80273610948733),(1681,9003020029747459407968),(1682,9187564047074940698790),(1683,716156463526002778),(1684,139102986543277),(1685,9335174031210079281335),(1686,1121528814340243657),(1687,1121528814205788361),(1688,139104933011682),(1689,130857051988138),(1690,869290946692645017),(1691,927847083938684992),(1692,1008919579114479680),(1693,16241918016),(1694,16913121358),(1695,75264044999740252650447001),(1696,16913399920),(1697,16913268832),(1698,138553498411087),(1699,138554573062223),(1700,138554573062350),(1701,1080969470195392576),(1702,8486511180284925698087),(1703,69521499588903459315114023),(1704,16913399887),(1705,292764765795901465),(1706,544971292730974230),(1707,391843407305424927),(1708,3800425643785433899033),(1709,12617969311018801094687),(1710,1080987068085690422),(1711,138552290271310),(1712,1080987069697146934),(1713,1089970077414260850),(1714,138554573168781),(1715,138553499009120),(1716,132506319167658),(1717,1121530463204548777),(1718,16913006656),(1719,16913268849),(1720,576949579732942313738684973250),(1721,1008919576832778270),(1722,1080987069696950302),(1723,1080987069697228864),(1724,123158188138560),(1725,134700644655253),(1726,16912728094),(1727,1116991675178483832),(1728,67705675501939922743779378),(1729,73147133340642768407642226),(1730,564559297937638673671957897362),(1731,837768498281513018),(1732,131953878229050),(1733,71939498793112749145948328),(1734,8855094756801476567119),(1735,8855364977177434046561),(1736,932341339932188702),(1737,102815747006603),(1738,8781523980229606236330),(1739,8781523980229606236333),(1740,589315982623528591054299447326),(1741,131955221053470),(1742,810742502202261534),(1743,139104865894573),(1744,1139547061408858292),(1745,864790096045736000),(1746,113262583488576),(1747,5111783786803820754291090959990978),(1748,824256600088977543),(1749,16174669997),(1750,138553432137806),(1751,1085464278964977830),(1752,8191196629278802469006),(1753,1085498363892572331),(1754,113262583357504),(1755,123159128309824),(1756,7932942225441410891910),(1757,1116998273120755879),(1758,8523328098446211137671),(1759,123708548309145),(1760,1094505566838505638),(1761,8486466149785069477952),(1762,1094505566905884838),(1763,1071958427885191337),(1764,1860043827621675046),(1765,121510397894802),(1766,9003105604190109843602),(1767,132505044361386),(1768,932341341542989959),(1769,106115221545133),(1770,16108003425),(1771,138552290541665),(1772,133054732320865),(1773,139104395583661),(1774,1139541562776576173),(1775,1139541562776477869),(1776,139103388950701),(1777,123157785206842),(1778,102816082665626),(1779,1139547611231748280),(1780,12550594707),(1781,71636972154264668710535306),(1782,75264524651099022461124785),(1783,1013397337601654926),(1784,1080944184179867727),(1785,15973671071),(1786,131947905630287),(1787,131955220553818),(1788,67404772608979124358602918),(1789,76473598089726430063116454),(1790,15503966383),(1791,131955221332032),(1792,188030850195478),(1793,968376736571383955),(1794,15033122895),(1795,15033983055),(1796,927848738575360159),(1797,16107962574),(1798,1017926778034184330),(1801,13825220698),(1802,564557181985426464443366473896),(1803,1067478468093370536),(1804,136353267253345),(1805,999901932352168075),(1806,4827783000655795403949193957728398),(1807,123155503783960),(1808,113259899133976),(1809,869297544567840928),(1810,589328374371474593181169139854),(1811,1071980969685639343),(1812,117661569392726),(1813,15034073178),(1814,15101255855),(1815,131956429545631),(1816,121509793718447),(1817,9298172445125053251740),(1818,1071959528067948713),(1820,16174678189),(1821,1013432525933666450),(1822,106115154485408),(1823,1139541561501655210),(1824,1071953480082833547),(1825,132506319184045),(1826,74962256293718160435437736),(1827,1071969424813547693),(1828,1013431425616298014),(1829,1657391190910009447),(1830,134705611301043),(1831,16241639454),(1832,139104932954293),(1833,139104932995253),(1834,1135039060043497647),(1835,136902151110825),(1836,1121528814339891369),(1837,9335174030106943537182),(1838,1085498367650685097),(1839,139104395952333),(1840,129757540114602),(1841,3579082729298489442329),(1842,8929061902373466046630),(1843,238050106335263),(1844,133606166700233),(1845,132504104468526),(1846,68917073752778312739192985),(1847,8892199937224012447774),(1848,1121529913381609641),(1849,102265185329182),(1850,1818670),(1851,138549069045790),(1852,12483543070),(1853,127004197142558),(1854,7896161342680993431751),(1855,1071984816164249742),(1856,8486430102296889712670),(1857,102816485163155),(1858,102816485204115),(1859,1121522216330772632),(1860,9298167937122211668057),(1861,134702725243055),(1862,8892402600856377434251),(1863,1008925627905581208),(1864,106115020071065),(1865,932333094467477639),(1866,9150454355355390812312),(1867,9298276039463032750258),(1868,128106460790951),(1869,106115154485424),(1870,614091709994231467421266542739),(1871,616567892451844588970341572791),(1872,1121496924677357718),(1873,828762948898119827),(1874,130857253322956),(1875,73450729886136376067539078),(1876,15973785806),(1877,69521167570066619963170950),(1878,132507124932784),(1879,9298194954321929101383),(1880,599232500440074650135412490374),(1881,75264635363083714307678358),(1882,1094475325906346131),(1883,74962256325246109491724454),(1884,1094498966211584147),(1885,1035951073422876774),(1886,9298276032309361516649),(1887,1099011914909589718),(1888,8781713152855103619244),(1889,106115221414045),(1891,1094477526070419595),(1892,9150675058121249792105),(1893,123708011643039),(1894,1139543212849234093),(1895,711654513434615946),(1896,8486344547653771288715),(1897,102815746875531),(1898,1121528811319910573),(1899,9150427321111833264248),(1900,1139544310817661106),(1901,1008928926507188254),(1902,968375087236792473),(1903,16175169712),(1904,76171477315281164759933111),(1905,139104395952301),(1906,596759038434490535833037570217),(1907,554662426678370931948009996436),(1908,130304678707373),(1909,68917073748281861346967709),(1910,133054732320881),(1911,133057014775922),(1913,124806650757288),(1914,8412557571359201657000),(1915,175929981149225),(1916,136902151102633),(1917,914333540103209116),(1918,9150548930945954291766),(1919,13872496542763753201720),(1920,106665178693807),(1921,8781650092014221738119),(1922,68915671624575129729958038),(1923,1094477526137757831),(1924,68915671629080378624761991),(1925,1094498966681591986),(1926,12987516721075648659486),(1928,1134987379708313691),(1929,1085498367919120553),(1930,101167351849095),(1931,8781474434036232470663),(1932,842270998262898835),(1933,828762948696760467),(1934,124258371362986),(1935,9298240007917234692266),(1936,138554572243041),(1937,1085468127255675049),(1938,1040432681274720431),(1939,69823878640316744065187990),(1940,8486466157489234174016),(1941,133605830647955),(1942,76171292793796134906216642),(1943,1040437629345456297),(1944,594258977035212500397350985758),(1945,1013416031379914905),(1946,1013416030842986649),(1947,1040449175559077974),(1948,1121521114201645228),(1950,1013431976445862045),(1951,810742502202212376),(1952,824254950418882710),(1953,102816082665619),(1954,1139547609419391129),(1955,65289816484909532983795862),(1956,4929195053208780138374133886337174),(1957,122609975640142),(1958,927840490828922958),(1959,8486430115490425069607),(1960,85765866643483),(1961,828762948898177171),(1962,139104396001450),(1963,157240632238111),(1964,963870386016215063),(1965,1008905284121591904),(1966,6862891406993494630427),(1967,7896044219949998620695),(1968,463901001343295510),(1969,463901001343295513),(1970,409853407164358685),(1971,9150620988537844391975),(1972,1121515067961434281),(1973,11437373169657520111647),(1974,4464621031976145002552),(1975,1139544311555645621),(1976,133603213631661),(1977,166037731794982),(1978,1094498968694833299),(1979,1094498968694874259),(1980,7932973744041330139274),(1981,122060287959235),(1982,188572083085343),(1983,614076899472173896322188918918),(1984,8264852966542716223510),(1985,19260629034),(1987,8892402629996858310843),(1988,136904298455193),(1989,16711983320),(1990,837769598330101899),(1991,8117409660680814100507),(1992,138555110088899),(1993,1135040711592960195),(1994,1099011913835569335),(1996,72846193216372715340259496),(1997,8781442908838773768327),(1998,14362820694),(1999,6457081089160232771719),(2000,123159664533590),(2001,15975425339125202829350),(2002,1071963376492871855),(2003,86446313512106666805592095),(2004,130857052119245),(2005,5050921698178590417467968480026775),(2006,131955221250102),(2007,11142869366088380375087),(2008,1121530463808970936),(2009,1121530462734844057),(2010,72846562331426214521618608),(2011,6288141257870824601636739226157103),(2012,5030631864864080928423537819074694),(2013,1094498968627724434),(2014,131956831207503),(2015,1085473625216540847),(2016,589329282504856493531709431974),(2017,72846562317888475188486278),(2018,35738087579677),(2019,1139534415682314393),(2020,123709823377565),(2021,139104933011676),(2022,123708011618457),(2023,29058392090),(2024,1004420375318806606),(2025,139104933011629),(2026,569514986882342018429739950214),(2027,132507124637869),(2029,75264044999740252650471581),(2030,16980517040),(2031,1080980472493310064),(2032,133603750527158),(2034,73451025232216983602512006),(2035,873801143523885190),(2036,9187442420744721891414),(2037,130855441146029),(2039,41210956519377665700893663042682232888),(2040,139104060121269),(2041,76473745663674069454094493),(2042,139104395600041),(2043,1139544311555612853),(2044,1139544311891157173),(2045,139104396042409),(2046,1121523314298642585),(2047,8892402629994106716329),(2048,72846377841457033391915177),(2049,626470808782846692116961804482),(2050,65289816399338940839149714),(2051,9335137999664281403596),(2052,9150449851754151936057),(2053,1441218405574606903),(2054,1080977173152276544),(2055,69520318997307479908802582),(2056,999917878961627271),(2057,35737819144217),(2058,131956429406298),(2059,1982589),(2060,3210026233591257882650),(2061,2064626),(2062,7932973748439779303562),(2063,16913465464),(2064,4827785482278861670450123669446678),(2066,391843957598109727),(2067,188022327369750),(2068,12886425664),(2069,138553499295945),(2070,9187573055923462799541),(2071,122606217601114),(2072,8707890146113576337576),(2073,828746454143238233),(2074,995398333932773533),(2075,391843407305457695),(2076,74962293182703810289180872),(2078,569517707998579937309007175827),(2079,175926222970921),(2080,1135029709966155806),(2083,1117015860944183375),(2084,68916963040788673559994503),(2085,126457662455905),(2086,1441288232415461441),(2088,2066283055127776673814),(2089,123709488218202),(2090,9187527987483609186358),(2091,12550815919),(2092,14430093371),(2093,626472622171585122909447495836),(2094,344407132474533774583125042845861249482903),(2095,9335174031210079502548),(2096,2029353540382831665177),(2097,601708682750104822893356957870),(2098,76472970819354333613318338),(2099,2821381868102298395609689635586993138894913692),(2100,9335065932723790733506),(2101,16913186902),(2103,10552465438556990169166),(2104,139104126509146),(2105,1139547061072363632),(2106,175930249584669),(2107,409853407432794141),(2108,16175079639),(2110,68915671624574030218207382),(2111,9335115457474271305909),(2114,9039899958162292932664),(2118,166038806609967),(2121,133054732132430),(2125,16242032718),(2126,139103590678684),(2133,711654513434574991),(2134,1080949679992332315),(2135,569517707998579937309006938246),(2141,132506990665904),(2142,15033909344),(2143,2064570),(2146,11807276394876959727663),(2147,122609976426593),(2148,1022419931696873606),(2149,8966081492959786098834)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577069 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2cb429185071de5 0x101c1cc86470aca 0x2ce459f8c3d17b2 0x3cb481581270a8e) (w 0x90c23f83ad0fda 0x90e23f90590f92 0x191c2918f39183d 0xe4c1cc85470e1a)) (q (w 0x3f9c294470d9c62 0x3d242bd8c41019e 0x15ec4fd8a828af7 0xe4c1cc902b0bde) (w 0x2aac245870d1c62 0x49c23f8f2d075a 0x3c1c70187188af7 0x148c2938e471e72))) (q (q (w 0xe4c386857b0bda 0x90c555848b0732 0xeb423f8f2d024e 0x1cdc6a986ea824f) (w 0x3bac25a8f3d02e2 0xaa44228017092a 0x90e09387ab0fc2 0x171c24590391be9)) (q (w 0x3cb4815881d108a 0x6d21d6c1271082 0x1c9437541b583ee 0x91c12b81b50002) (w 0x122c1f583f70b0e 0x40ac3d588452072 0x127439b8df51e5a 0xaa41218841075a)))) (q (q (q (w 0x41643e3881d0fc2 0x6d6093884d0f56 0x1c92121c12720a5 0xc7c19086eb0542) (w 0x91c12b80d70472 0x122c1f583f70b0e 0x1eac422903909ba 0x21046fa8f2d2056)) (q (w 0x6d468287370486 0x41643e3881d002e 0x289437541b5824e 0x22ec32d8fdb02e2) (w 0x211c3c681ad0436 0x5c24a83dd1c5a 0x1f840da87ab108a 0x13c46674243824e))) (q (q (w 0x148c2b286390972 0xe4c1cc85470f22 0x1e340d683b91092 0x218fc7c71c62) (w 0x171c6d38431025e 0x211c18f848b17b2 0x90c8158f2d1082 0x1f1c40e8845002e)) (q (w 0x6d409387ab20b2 0x4bc59481b4825f 0x22459c4243802e 0x90c42083b91092) (w 0x207400b81b5025e 0x22682c81270f8e 0x2e2449e8af70ec9 0x12547758c991882))))) (q (q (q (q (w 0x2122097c7c7108a 0x210431f83b90e1a 0x122c718881d1e5a 0x2245558017025e) (w 0x300409390590f8e 0x21042458e310f1a 0x1f1c0448aab025e 0x5e82c8017024e)) (q (w 0x3622044c4f3119d 0x125482c87c31672 0x49e82c87c31bc6 0x28d2097ce6920c5) (w 0x5120dac1ad1296 0x123c2c4424392ba 0xeb604f8ac0863f 0xd3a1eece411211))) (q (q (w 0x12042658dfd025e 0x275c5d78b9d092a 0x2e4a218c017097a 0x5c23e8481092a) (w 0x1e9c7a788ce88ff 0x1774413882509e6 0x13763ee848b9056 0x1a8c044c1ad0111)) (q (w 0x67c0d1885d10ce 0x12044a28fdf034a 0x2404436457b88fa 0x1a8e2798a988c7f) (w 0x22ec386c3bd0c7d 0x36fc34383190cb6 0x18ec31f47198c6e 0x1c743a08cc70c36)))) (q (q (q (w 0x331c39f463f8c6e 0x6b4351471b8e36 0x196c32e88890e36 0x3d92351c2a90632) (w 0x1c843a2871b9ece 0x18dc38c863f0d46 0x22615480888c7f 0x18fc42688471092)) (q (w 0x31bc31b84dd0af6 0x5c218847f092a 0x18fe04f82428af7 0x18dc26e857b14dd) (w 0x10c423f849518de 0x21b223fc47f1f5a 0x2a6226ec877036a 0x214c44c865d035a))) (q (q (w 0x15ee15483b90632 0x122c26e86a3a08e 0xd2c833848b1aba 0x171c637848d0c6e) (w 0x11fc61a8431002e 0x1774455906e89bb 0x416a38cc49d103a 0x1072390c017213a)) (q (w 0x6a404c86b10d9e 0x196c4a9890f0512 0x91c48682a90632 0x12341f58ed907e2) (w 0x1b3e61a80171c62 0x1d0444f83ad0de9 0x1a8c424871d10aa 0x127436786370002)))))) (q (q (q (q (q (w 0x137438c87211aba 0xeb623f8431024e 0x1f8c3ee87211a95 0xeb623f8431075a) (w 0x1a6c3598b85122d 0xbcc1788bbd0bde 0x1aa47db447f8226 0xbd43508247030e)) (q (w 0xbc0fd81170bee 0x412420f869306a2 0x29d437a83d7087e 0x26404f80a9014a) (w 0x21b43a081ad0486 0xaa42bd876f1016 0x11fc4868d5d0ade 0x31bc31b812f0916))) (q (q (w 0x121424384891726 0xeb4093894f1716 0x22442a412f802e 0x2e4c6a5408990a6) (w 0x1f8c3ee84870912 0xeb40978017090a 0x1a744738be2825f 0x121e0d6863e88ff)) (q (w 0x222434c81431e19 0x10fc826865b0cc2 0x35c0ef837d0846 0xbbc1b280fb04ae) (w 0x7dc3b58d9505e6 0x3dbc2818b98887f 0x122e1b184bd116e 0x3d3c3998acb0dcd)))) (q (q (q (w 0x79446c44dd8f4e 0x140e2f685310a4e 0x2242bd847f0b19 0x13742818d5d121a) (w 0x10fc31b80010916 0x11945de85a5071a 0x12742f684850912 0x49c097894f1716)) (q (w 0x12146db8017075a 0x199a044c017075a 0x5b46df812f952e 0x1b9c0818bb8875b) (w 0x1c3c3d38f4f0e66 0x90a21fc81d1056 0x11fe04f8243855a 0x122e28f85151041))) (q (q (w 0x50c30d863b0e19 0x1acc07d8c7d07fe 0x122c59c843f063e 0xc7e63786370bde) (w 0x33140f88efb0a51 0x5d44db8325047e 0x251483283ad063e 0x2ce46378431129e)) (q (w 0x49c04485ef0916 0x2ce4705431f802e 0x81c3b6431f863e 0x2b5c8248325125a) (w 0x13ec67f43ad82de 0x222445786950b56 0x13040a28f670c32 0x108c2c580991b36))))) (q (q (q (q (w 0x794247858314ea 0x4a417982f10d66 0x122c31b8f6f0cce 0xeb42a78c6f1672) (w 0x12242428d051716 0x253c23285ef063e 0xc7e00b81270112 0x24b21d6c1790ccd)) (q (w 0x10fe4cf82351b2e 0x122e11682310c45 0x122a247c2391f31 0x7dc1778d9504ae) (w 0x42ba245c5ed129e 0x115c1e083d71bd2 0x137676c82f10c0e 0x15f427dc51b0bc9))) (q (q (w 0x2e747d4848c8a07 0x137412b83ac8af7 0x424a8c35093a 0x49c04484310916) (w 0xc7c24e8495002e 0x95c11880d6875b 0x253c0fb82ef1b2a 0x3dbc28d8ff08917)) (q (w 0x40d4191866709bb 0x76c015458d85de 0x160c203841306fa 0x18c28180d50bc2) (w 0x199c1b2812905e6 0x163412b890901ae 0x253c5c58489093a 0xeb42d2848b177a)))) (q (q (q (w 0x49c044831f0bda 0x16942458001002e 0xc7c2f68495075a 0x2260448127002e) (w 0x343218fc1dd15e5 0x3bcc4f643ad8b8e 0x146c1e082f48a07 0x3eac82e8b3b01a2)) (q (w 0x34641eb8bbb18ba 0x26242de8ab71ae2 0x16440938439128a 0x22469884c70862) (w 0x30d41d6458d802e 0x5c2c8858d0862 0x1254685458d8112 0x2a2460e86228b4b))) (q (q (w 0xfac1f88c19156e 0x125424e8c350b4a 0x10c469884c70b1a 0x5c0448591024e) (w 0x2adc16584f68863 0x253c1cc8bd91312 0x2242c884310bca 0x12147054431802e)) (q (w 0x12245ec85bd0a0a 0x10c44a78b8b0b22 0x3232044c0170112 0x41945b188f71712) (w 0x3ddc57384cd128a 0x13de7638b628863 0x5c21889fb1315 0x130a218c089024e))))))) (q (q (q (q (q (q (w 0x115c7a480cf09ee 0x1c75344c39d3a 0x3041ce8edd0586 0x12341a58e310986) (w 0x9742188c3513ae 0x49c00b8f711556 0x245466540c18112 0x3ec08981e50c6e)) (q (w 0x12146378b6311ee 0x2240938b390182 0x6e475340c1802e 0x7ec3118bf1153a) (w 0xe4c718852720fe 0x15ec4eb848d0732 0x2247b88aab213a 0x127424a85ed002e))) (q (q (w 0x6e426e82dc873b 0x33c7838a9d0306 0x1224752804111ee 0x49c06085ed073a) (w 0x378a060c089002e 0x1f0c0648127892a 0x60e82c80890182 0x32d2218c4570839)) (q (w 0xbbc0fb85ef162a 0x33c62d44c384ba 0x40d449c80411c7a 0x3dc40fb84c3073a) (w 0x3040c1825d05de 0x1caa060c089002e 0x346404c80cd139a 0x25144c485bd0542)))) (q (q (q (w 0x1ef43e6859120d2 0x30d44eb83ac819b 0x22482c8591019a 0x361a066c0170182) (w 0x2e2c5ec8ab517fe 0x1f342c884891fa6 0x60c09380cc8307 0x30404490590f86)) (q (w 0x32c414d40cd802e 0x3e547b88f391312 0x49e2c88d2b04ba 0x2b445ec83991675) (w 0x164409387cd019a 0x416400b80890182 0x108c46388c0802f 0x6b47bd880d121e))) (q (q (w 0x5643c385ed0a8e 0x1f6c5cd899d0a46 0x4c562874f066a 0x16241238009001e) (w 0xce419b85830b16 0x12b43334089902a 0x39c56b40c18876 0x266c060848d08ae)) (q (w 0xcfc1a0833d1ef6 0x30424a8e068183 0x160c2f085910112 0x1f047c98f6f158a) (w 0x5c19c83370fea 0x1e5c14d4017a0b2 0x8aa044cf051dea 0x96c14a818d003e))))) (q (q (q (q (w 0x33600f8f168183 0x17ba073c3390ed1 0x288439441278932 0x18c01541599eb2) (w 0xc36129830c8307 0x240a1a0c1ad1549 0x26ba1cec6d10b2a 0x16f42e1859503ba)) (q (w 0x185c6968505041a 0x258c20243ad9f16 0x8e011837c8913 0x151c4a28a7f0759) (w 0x11f424086d1098e 0x25121d6c59101ce 0x10e47c585bd0a0a 0xeb62c880e7075a))) (q (q (w 0x732261c9db0e65 0x12ac2e044dd8042 0x89c0108fc28af7 0x32f4113458d9b5e) (w 0x1c943d545a59b5e 0x5044508f5c8b8f 0x18fe4bc81448c2f 0x1cd43d48f61106d)) (q (w 0x7dc77d8f1c8d43 0x1aa613d82d68d47 0x215a359c49515d5 0x126c20d46cf878a) (w 0x14841d5470da07a 0x1c862a68ca48e33 0x1da6001800b01a5 0x1be1f0806f0be1)))) (q (q (q (w 0xc400d81d119e5 0x50c10d821900d6 0x9b44738603028a 0x1db62a48ad28be3) (w 0x1ac00d80310bf1 0x5140a1821b0432 0x2c8200dc8891176 0x8343b6406b8b3a)) (q (w 0x126c61b459d8d8e 0x7560ea84f48bf3 0x198c18c85f1062d 0x198c30190c489eb) (w 0x1dbe08d8c908be3 0xf1443a85312035 0x22bc51f8a848f0f 0x2fd23c8c2b30c32))) (q (q (w 0x190c0c247ed8a6e 0xfc42f341858b1e 0x14c45a9458f87e6 0x109c464883a8c87) (w 0x1fb2410c8110846 0x23ac37b47ed870e 0x215c24d80011076 0x3fc41918f868def)) (q (w 0x21d42988d2f1b42 0x2e2c24281290d9e 0x21762a8881110c6 0x34bc2f28b8f1b41) (w 0x215c42e8a590a62 0x20444318b8b090a 0x12fc2908c3290bb 0x20444318b8b10ba)))))) (q (q (q (q (q (w 0x212c0fb86f70aa2 0x30414e4521890a 0x154c0fb81b30532 0x219e4318afe90bb) (w 0x267471886c30719 0x17b429c8bed178a 0x371c315885c8d87 0x17b440888670366)) (q (w 0xe944e1486783ee 0x1c9c361899d097e 0x406c43381f70a72 0x3da44a246c380c2) (w 0x3ff425f4867894e 0x23260df86b0913f 0x233e6e880530319 0x62246cc25b1e31))) (q (q (w 0xa7414d81bf04b6 0x124624886c49207 0x32486c55709dd 0x245e0fa8de514a2) (w 0x13ba49cc2c50535 0x29c3f1494b8382 0x25762a883b0814f 0x1a8a4cec2b90535)) (q (w 0x125c24c8e0d141e 0x82627582088d47 0x348a244c4890281 0x15aa275c3c7079a) (w 0x26de2f685071ad6 0x4061258101154d 0x2f64125cbf70b85 0x2f9427e88049387)))) (q (q (q (w 0x19a24ebc3430692 0x3fec25f49eda002 0x288624b8da4941f 0x28fe2cf8ff10b81) (w 0x1d1253acf7d0809 0xe4c1c64a839cb6 0xb541668c74952f 0xd3c3638374954b)) (q (w 0x1e5c5f943759a5e 0x13e42a480fc9557 0x1b8405187a0956b 0x2b4e2ef900895a3) (w 0x5da575c54711b5 0x16747a64af7890a 0x2bfe590859f180a 0x1c29e8b6712a1))) (q (q (w 0x1b1c7798011001a 0x13342cf8aff0b3a 0x13e42a480fd180a 0x3d52035cb2100d6) (w 0x141c2b08ef318ea 0x7ba4a8c54b0cd2 0x12fc7aa41ef8236 0x25442b482071676)) (q (w 0x1ac729854b0a62 0x2b7c30b87c692a3 0x2b7e1178d968c2f 0x34c484d4aff8a9a) (w 0x2c8459d84be9643 0x1ae03589510a62 0x1f7459d852d0bfd 0x26244d684f10542))))) (q (q (q (q (w 0x1ac4138b21097e 0x25463cb85c08bff 0x426a590c5790809 0x21ca2ffc5ff072a) (w 0x6cc6fc42e385c6 0x17747b54b29858a 0x17843684b3f8f4e 0x125424b8baf08fa)) (q (w 0x12144164b53897a 0x2f140218a969713 0x2e4e2f68feb17da 0x2b437382a50f4d) (w 0xa9641180990142 0x162c25e86b71049 0x2a1235bcf95158a 0xab4050858b027a))) (q (q (w 0x4f641586e70f4e 0x10025dcc1151f75 0xa925f1c42b0142 0x173441688291066) (w 0x26440e8c730b92 0x356c20087a7054b 0x125424c87331036 0x2cfc3ee4833892e)) (q (w 0x37ec0ba81a90376 0x3d3456d8825096e 0x162c2cc85371182 0x20b45f685e70bd2) (w 0x1b142e688290b92 0x1fd434789670c9a 0x1ccc40d881d1046 0x125c24a882b0932)))) (q (q (q (w 0x38c86548339066 0x20a412e907d0166 0x207441185cd17da 0x2cfe24b849501c7) (w 0x17763d385dd0e05 0x17746398b3f1abd 0x5c40ba870f0fba 0x20744198423096e)) (q (w 0x125424c87331036 0xa848654703892e 0x41f432d80b30632 0x3dc40a0825d1112) (w 0x40c2e682a51052 0x208c6af84850e1e 0x1264399881b103a 0x2e22152c497092a))) (q (q (w 0xa942ee870f0b92 0x1254639881b103a 0xa9624b84990e66 0xc8c1928b931259) (w 0xa943ee8d5f1067 0x125c63984a9103a 0x125c69e42a58e06 0x125c25488328e07)) (q (w 0x9747b885409067 0x1c3c41987dd0bba 0x1ccc4118703090a 0xa941e688290932) (w 0x207424a881b104e 0x125c3738c73092e 0x150624b8c72854b 0x1fd44118c2f15b5)))))))) (q (q (q (q (q (q (q (w 0x5c425b8d5f092e 0x1772381c497103a 0x12dc0ba87dd01c6 0x20b42f4853715b6) (w 0x1504381870f0b92 0x208c3fa86e7054a 0x1264399881b103a 0x2092071c497092a)) (q (w 0x2b142c584bd1182 0x91c55342a59f2a 0x1e9c09e82ad0b0e 0xf344578829054a) (w 0x2d6c5b28619078e 0x10ac06d881d0206 0x4f2152cc731056 0xf6409b80fb0d6e))) (q (q (w 0x14dc002804d012a 0x8242cc85970a5a 0x2fb42f385e9177a 0x17344168829090a) (w 0x206c40e87f50b92 0x125441584990e66 0x31cc152870f092e 0x209c07180db0856)) (q (w 0x20ac24c87331036 0x1a8a026c497092a 0x26a414640e3897a 0xa965a88a7e827b) (w 0x17244168591135a 0x125c40e88230fea 0x125c40e9093009a 0x177624b909a8a83)))) (q (q (q (w 0x1ade47388ad1585 0x20b42c882a51311 0x207441187f50b92 0x125c84d804d092e) (w 0x129c62f8a7e854b 0xb2c2ff47038b82 0x20746af8c291e9a 0x16dc2dd81e1092e)) (q (w 0x1362a0804d054a 0xa9612e8f1b0509 0x2fca2a0c2bd0ca9 0x7dc19c8add0916) (w 0x179c2f68bed0d46 0x150470a83208917 0x390402f45bb9ba6 0x8c44c989df0366))) (q (q (w 0x1a8e0d285ba8cab 0x2c0a387c1731c79 0x3264259473382ea 0x11ac2524833925e) (w 0x264e1678ad6915b 0x8f21fcc3f9012d 0x365211ec19d0342 0x26124d4c1e9045a)) (q (w 0x422949858596 0x16f435485c293bf 0xf1479b881a8d53 0x5b47d04b03877a) (w 0xf140268830967f 0x5d40004b5b877a 0x2f9664983189713 0xf625f8c1591399))))) (q (q (q (q (w 0x16244f58bf78106 0x30ce12b8c2f85e2 0x1c9e393820d1ca9 0x8925adc55b16b5) (w 0x262226ec22709ba 0x5ac4a14c3797be 0x310624c80009287 0x18f44bc8cc7105d)) (q (w 0x1ea43c581ad0436 0x125c69f4c5b8e6a 0xef41e2881b1062 0x2b5c3ef89f312e6) (w 0x1a840ac8c5b0e22 0x6b426788350ff2 0x1f7a62dc78b0f52 0x250c3748a251d96))) (q (q (w 0x206c83588350ff2 0x316c1e28831077a 0x6b410d88bb0cb6 0x20da40dc78b0f52) (w 0x3eba40dc81b1606 0x196c45d87a91606 0x1e2c40d82a10632 0x4ec58186a08f53)) (q (w 0x1d2441846a18f16 0x20d43fc83c5077a 0x1d240ac86a08e93 0x1a8609d87a90fbe) (w 0x28ac7268a970a51 0x24c417785e5016e 0x386c5818207041a 0x5a41928947130e)))) (q (q (q (w 0x174c40d89831882 0x1cd47ce87a90fbe 0x146c2c240b78d42 0x9cc7f8879704f6) (w 0x1d267ce8b3f0cce 0xf3a3c5cb3f0649 0x1cd405b881b0e92 0x2de3d487df0d42)) (q (w 0x81c1068b3b1555 0xb2c30e878b0e93 0x1a8439a80b705a2 0x206c7ce87a90fbe) (w 0x2d6c63740b7a0d6 0x70c6e840b7816e 0x1e2e29685e48d43 0x3d523d4cadd0bc9))) (q (q (w 0x3fc46d0481b83ee 0x17165ef85c4906b 0x22ca419c1711065 0x3fc2459c56509e2) (w 0x78468049438a62 0x20e430e82390642 0x152c7144987816e 0x27c40ba88310ad2)) (q (w 0x14fc4da82371a2e 0x28ae05b8839129a 0x179c2c387011b95 0x95c59fc5991607) (w 0xf3c515898716b7 0x95c6e649879f3a 0x14c445947018e02 0x162c2c8883d12e6)))))) (q (q (q (q (q (w 0x1f7c1e780b71072 0x184c41c43cf930e 0xa1a1e7c3cf016e 0x151c1e749738c0a) (w 0x2fda05bc0b71072 0x2dc83543cf87d6 0x196c25c8dc8816f 0x23f647e87e0930f)) (q (w 0x28ae3dc8a390f65 0xc9419181dd0121 0x8ac52881cc9473 0x29465698bf0839b) (w 0x30a25fbc4bd0e2d 0x1a4a614c53918d2 0x31ec0e08cc31da2 0x316e0fb81bf101a))) (q (q (w 0x154c115803b18f5 0x316c0fa8003101a 0x37e44d48b6098bb 0x96c6c280c90bda) (w 0x203442f8c5b049e 0x240a591cc5b1646 0x50a481cc5d101a 0xc6432d888911ea)) (q (w 0x1543a082a111eb 0x240c1278c5b1c4a 0x317412d869310be 0x154c0fb8b230fd6) (w 0x30242fcc5b053e 0x30614a822b0076 0x203417782f30aa6 0x170a42fc1f710be)))) (q (q (q (w 0x33c349490398ca 0xaa43de40c7818e 0x17443834b238faa 0x1f1a62dc71316c3) (w 0x3f3431148fd91fa 0x317e455814098bb 0x371a632c24712ad 0x15d42004c698aa6)) (q (w 0x186445789610b5e 0x10ac04f8aa71826 0x304e1198cc08aeb 0x306a351c2b70d45) (w 0x306e2f68dd3045a 0x1e02638cc4b00d5 0x61c410886f1d92 0x189c213883b0936))) (q (q (w 0x203c21687610c52 0xee441483bf10c2 0xf7c126418790f6 0xdd2126c403080a) (w 0x7e478e43758a66 0x204480143df8716 0x2922216ceef10c6 0xa9c82882e905ca)) (q (w 0x8e46b14627813e 0xfbc09b4761846e 0x203e7fa8fdc8f03 0x5947618a0d1471) (w 0x3342410c11305e6 0x21862f2883b9802 0x30c2437c5cd1bb1 0x218c4a284af0b1e))))) (q (q (q (q (w 0x3bb22c7d01b1022 0x406c5da88751702 0x1c7e83b871e9493 0x406a2c7ca490b1d) (w 0x12bc216cb81085a 0x75c358458f8b1e 0x29260fb8553044e 0x163c24b8aa91ddd)) (q (w 0x243a216d01b085a 0x1b3a2c7c2a90c0a 0x2aa443a8605885a 0xee484d46cfa036) (w 0x30c608982f2921f 0x296263dc53114b1 0x10b442b901b1fba 0x1bde37b8a4e991b))) (q (q (w 0x1e1e216878710ad 0x18443785210e3d 0x18dc21688571096 0x1486367901b03ca) (w 0x10b442586f706a9 0x148c50781908def 0x215c37b909b152e 0x1e1c03081fb085a)) (q (w 0x19920c8c6cf2036 0x215c0c885470aa2 0x61c2524191885a 0x196c33088850d32) (w 0x2fcc63d87a8830f 0x18480d842d10ae 0x27846c187988ccb 0x215c66186651802)))) (q (q (q (w 0x18469d8c8d085a 0x32343b08a588ccb 0x1bde69d842d10ae 0x1d44156842f117d) (w 0x32342ad823e885f 0x18433281f703e2 0x10ba38fc6f7033a 0xc8c3a1858b02d2)) (q (w 0x250c29085e510f6 0x1c7c43a8531129a 0x18dc60087b70dee 0x18469d866503ee) (w 0x119421688572036 0x64411d442f8d9e 0x646217830f191a 0x3d543d48a0f1de5))) (q (q (w 0x406c29880610322 0x191c1dd8c708323 0x218c80d81911522 0x1b3c21688571022) (w 0x10bc1878c8d0482 0x1edc3618c6e8323 0x215c0c383190552 0x10bc3678465085a)) (q (w 0x36820c3c19110f6 0x61c43a85310f52 0x1840c881f72036 0x206c298877a830f) (w 0x406c030860510ea 0x31fa0c3c1870322 0x14c4119822f0f52 0x64603081f72036))))))) (q (q (q (q (q (q (w 0x21246c28fcd1a25 0xbbc21f8fa51986 0x7dc2a987fd108a 0x75c060829c8477) (w 0x3e940c888f0885b 0x173403087fd0aa6 0x371c216442f830e 0x2fb42f3824519a2)) (q (w 0xbbc65085531f4a 0x3982216c1f71986 0x2b7466885a3113e 0x7dc66182ef0bc2) (w 0x2fcc06080f4887f 0x14e4122819d18d2 0x2b6c4e9843f0bca 0x1214240847d128a))) (q (q (w 0x21142178841085a 0xbbc650901b0476 0x154c7d2819103ee 0x1840c385cd0ffa) (w 0x6461de909a8183 0x154c0fb8dc710b9 0x2924650803b17e6 0x61c2e687fd033a)) (q (w 0x37f211dc06103ee 0x12fc3d58ef51726 0x1647278e0d2026 0x406c01d876500aa) (w 0x3e940608751108a 0x61c2e687fd0aa6 0x8ec66182ef1942 0x377a216c06103ee)))) (q (q (q (w 0x154c77a81c1097e 0x10fe1538972885f 0x1ac40d4842f0f56 0x8ec1778247085a) (w 0x61c2e688452036 0x3043a8806103ee 0x21240b68d128477 0x5e425485ee885b)) (q (w 0xbcc5268129085a 0x330c6c282351c46 0x154c7d282ef108a 0x8ec69d81f70ffa) (w 0x173480d80610182 0x20485540c1830e 0x3bd415e829c8477 0x2114587809f0f56))) (q (q (w 0x14c46338264885b 0x2104217c8611802 0x260c190832302ea 0x62c00f842d0ea2) (w 0x61c2e687fd202e 0x79480d80c10c6e 0x228a216c06103f6 0xbcc2168521800a)) (q (w 0x184060823b178a 0x260c56b442d9c9e 0x27c60087aa8b47 0x18160b98b0f1082) (w 0x199619182731471 0x7942d187510c0a 0x211480b82f3178a 0x30431b81870b9a))))) (q (q (q (q (w 0x367c04445a380c2 0x211455582c1057a 0x406c03081870b9a 0x210441d85e68c0b) (w 0x181419181730252 0x204176893d003e 0xb7c727842d0b46 0x30431b81870b9a)) (q (w 0x23c2216d01b00c2 0x168e2178255091e 0x5240b682f31082 0x173442283210646) (w 0x1840608637030e 0x340447846c3a036 0x2f144208c7f03c2 0x17340a4831d02da))) (q (q (w 0xc7680d8061030e 0x28e417981510c09 0x10b43618273063a 0x1840c385cd108a) (w 0x1d4415e85c6863b 0x406c030892d18fe 0x10b615081870b9a 0x79406089150c6d)) (q (w 0x18417782f101f6 0x7744a1823e8b8f 0x1cdc0a483251472 0x61c2e688450b8e) (w 0xbbc0f882f10182 0x393a367c0612036 0x1b3c1918149122a 0xbbc17881e501f6)))) (q (q (q (w 0x1b3e03080c10c6e 0x17417981170475 0x18406086c31146 0x1b0e367831d0042) (w 0x1b0c0ec828f038d 0x304367831d0042 0x1845e28c7e838f 0x200c5708846863b)) (q (w 0x1eac4f98ac9035a 0x30431b8e4f00ce 0x61c2e681c71a76 0x2c5424e882e80cf) (w 0x17343d587510146 0x2ac468946c3830e 0x211c14486c30d9f 0x27cc32d81ad12a6))) (q (q (w 0x34ec3d580610632 0x21240338637038e 0xc740ee81e11a02 0x173480d80c10102) (w 0x2c042807d030e 0xa841398265000a 0x2a5c2f44067848e 0x14e40cb8bf500ae)) (q (w 0x406c63f81ef03e2 0x61c2e687fd108a 0x184033825b04e6 0x7be02b81908103) (w 0x17340f783bd1291 0x340442441ef830e 0x2040ee81e103de 0x96c0c385cd2036)))))) (q (q (q (q (q (w 0x392a040c06700c2 0x18d40d881e70406 0x86401885f70c5a 0x26c44488bb0286) (w 0x273432d86bd013a 0x212418c89f30be2 0x7740f0884d1a02 0x1d8c3fd81cf058a)) (q (w 0x2e2a018c2810542 0x16dc2dc81970046 0x17a42f2803b0476 0xb740f8853905e6) (w 0x406c3a8803118fe 0x17343fe884505be 0x34ec0608637030e 0x18412d8273038e))) (q (q (w 0x20472780670522 0x31fc0f888f48047 0x20472780230586 0x184150827300ce) (w 0x1d92011c1c71a76 0xee179803b1e2a 0x1ff40fd8f150315 0x8c12d803b04b6)) (q (w 0xee03081870b9a 0x176002800b00b9 0xbca033c1711a25 0x1d4407780670476) (w 0x1eac01180612026 0x9d472781870b9a 0x34ec00f803b04ca 0xa9c3924067838e)))) (q (q (q (w 0x19c76987648103 0x1734309884900c2 0x406c01d8cd1030e 0x2c5202ec0c100ba) (w 0x330c0304067893a 0x1d4405189568137 0x54467380ef105e 0x9d44cb814902aa)) (q (w 0x17404d826505e6 0x91c0e38d3b00c2 0x173401d87ab0046 0x644424405d830e) (w 0x33440c5861300ae 0x173401d87fd2036 0x18402e81fb030e 0x289436787508137))) (q (q (w 0x18dc10c88bb0cb6 0x79401d87ab1a76 0x71c030805d0136 0x2760c385cd0182) (w 0x4404e880f1091 0x211480d809b04aa 0x1740f881870b9a 0x304290409b80c2)) (q (w 0xc6204ec09b00ba 0x200c32d844109ae 0x3d410c8b0f1176 0x9940c58275003e) (w 0x393c0408751013a 0x1740f281fb0136 0x91c011803b0f56 0x61c2e687fd00c2))))) (q (q (q (q (w 0x71c69d80c10c6e 0xbc45f082ee8047 0x393c01180610077 0xbc202ec0c10c6e) (w 0xa5c3d540818232 0x15c702909a8137 0x8c3b780810eca 0x61c2e6806100ba)) (q (w 0x27624085e68103 0x3bc07b8d7b15b6 0x61c2e687fd108a 0x6c680d80610226) (w 0xc6432d88bb2119 0x52404081b10542 0x8c3b78d2705e2 0x61c2e6805d00c2))) (q (q (w 0x71c69d80c10c6e 0xa84153809a8103 0x86445d865b0632 0x265c0a881e50042) (w 0x2043a882f105de 0x71c69d802300ba 0x18dc0c385cd00c2 0x31040b040238182)) (q (w 0x2c54423405d9a4e 0x7ec6c94081835a 0x35c29c82108137 0x12c59c8a6d0482) (w 0x406c1dd909b0fda 0x210402e8113108a 0x349c0af81691bde 0x8c6d8809b0eca)))) (q (q (q (w 0x61c2e680c11882 0x12e03082ef049e 0x12c668861311e1 0x37bc420901b05de) (w 0x8c6d8809b1a4e 0x17340608c4100c2 0x24c686404b830e 0x179a0a8d0331af6)) (q (w 0x54407a8d7b07f2 0x20d20a8c4232036 0x211480d8aa520e2 0x1840f881870b9a) (w 0x1a6423984a48363 0x2c5442389010c7a 0x40fc15183050bf6 0x210c6498319062e))) (q (q (w 0x5420e3c7630ff6 0x44c38981c70362 0x5a469d8def1082 0x36c431b8d2702be) (w 0x17402581e51882 0x30401180610136 0x230a0a8c1870b9a 0x1eac14d82c30572)) (q (w 0x12c0f882ed02a2 0x61c2e6805d1a4e 0x18404d80230182 0x3c9c06083028097) (w 0x7c43fe809b0186 0x61c2e6884500c2 0xa5c0dc899680bb 0x6e468f415185e2))))))))) (q (q (q (q (q (q (q (q (w 0x544176861f0363 0x17343fe80c300ba 0x176030809b030e 0x330c3b287fd0361) (w 0x26c0c385cd00ba 0xe4c5f640c380c2 0x347c0e284bf0c1a 0x30c461853917ea)) (q (w 0xbbc661824f0eca 0x17343fe901b00ba 0x176030809b030e 0x305a061c23f0641) (w 0x12745b6836f0f36 0x28c0d6882f108e 0x30c69d8957087e 0x265c0ce81a10c26))) (q (q (w 0x330c5f9824719a2 0x18dc80d82ef05e6 0x12c3a880610182 0x61c2e6805d0f56) (w 0x22fc363884c8187 0x17a430984650b16 0xa9c1dc88490a62 0x4ec32b87ab2036)) (q (w 0x1d4424c88410852 0x173424e882f0096 0x10bc1784151830e 0xc84191814b0363) (w 0x126442081511a76 0x18dc0c385cd2036 0x54602e80610182 0x184a0e3c58b117d)))) (q (q (q (w 0x2c520e7caa9210a 0x3454512415182a2 0x2a5c57a8bf883df 0x17a4309852307ee) (w 0x80e04d85470a62 0x7bc69d891f1a25 0x211c0d682031092 0x211480d8151097e)) (q (w 0x1d4401180c10c6e 0x79402e87ab0096 0x61c2e687650186 0x2dc20a8c0610136) (w 0x255c32d857912ce 0x51c0d84275944a 0x9d469d83210646 0x1d4406086372036))) (q (q (w 0x26402e87ab0096 0x26c0a88cf9105e 0x21040c385cd00c2 0x7ba0a3c1870b9a) (w 0x34ea040c5cd0102 0x51c24c80811d96 0x12c3a880c10c6e 0x30c0f2805d0f56)) (q (w 0x23c2040c1870b9a 0x34ea0a3c3210472 0x20bc051814712ae 0x126424e80111082) (w 0xbc40b08e85048e 0x7c404081191bd2 0x211402e87ab0186 0x18401181870b9a))))) (q (q (q (q (w 0x37d2025c04b0ea2 0x7840ee88411a02 0x7c400884990cae 0x37a46618a0d02c2) (w 0x17609d88450232 0x1d7c1dc83552135 0x21240c385cd0276 0x20d2040c1870b9a)) (q (w 0x211429882030ef6 0x1743b28a9b0187 0x1734025809b0046 0x51e030901b030e) (w 0x51c84d8551024d 0x1d9406180811082 0x61c2e6901b00ba 0x12c030809b0046))) (q (q (w 0x2aac14886048097 0xadc461405d85de 0x13cc5434081857a 0x171c123842c8187) (w 0x1840f8804b1c9e 0x51c13985c6828f 0x2c3a0a3c04b1c9e 0x393c0608637013e)) (q (w 0xbc20a8c1e50096 0x210448a80fb0b46 0x21140a8875102ea 0x12c72780c10c6e) (w 0x51c191832103ca 0x17343d5901b00c2 0x26465d4151830e 0x7c40a38151161e)))) (q (q (q (w 0x393c060863703ca 0x51e80d80610096 0xef484d804d19f9 0x4745fa85311092) (w 0x12c0c385cd1df6 0x406c0a38cc305e6 0x2fb4040415180c2 0x2060b984850646)) (q (w 0x5cc0408aab0645 0x18dc217884102a2 0x51c66182ef0182 0x61c2e680612036) (w 0x1840a3805c8103 0x174040832080bb 0x206309823c80bb 0xbbc6618bf319a2))) (q (q (w 0x33440408264828f 0x17406082408103 0x20412a8091101e 0x51c0c385cd108a) (w 0x18480d80c100ba 0x12c2e38e4e8103 0xcc1c240818102 0xe841db8be50cf2)) (q (w 0xb540f1401b8036 0x51e40189da8067 0xb342e68151924a 0x15446ee85cd1186) (w 0x2fd401c8a968363 0x7c429c8bed0422 0x167c29b85c483c7 0x31fa0f7c2cd1ca2)))))) (q (q (q (q (q (w 0x133c25f81b103c6 0x204565875103de 0x18dc0d6804b1c9e 0x1eac02e8d3b0182) (w 0x61c2e688450ffa 0x3aa0d8c0612036 0x20f1c1ad19be 0xb540a841ef892e)) (q (w 0x393c56587510362 0x6b402e8d3b0096 0x17343d580c10c6e 0xa9c1454151830e) (w 0x15dc44841b1813e 0x2101c1ad051a 0x8f6220841f1902 0x1d4410180991006))) (q (q (w 0x393c0a884f10362 0x6b402e8d3b0096 0x17343d580c10c6e 0x8f43a84151830e) (w 0x30404c8803013e 0x17343d5804b1c9e 0x192c4bc8145030e 0x5460258e4f02a2)) (q (w 0x18dc0a881b51099 0x1eac02e8d3b0182 0x9d20a8c1870b9a 0x3d2c3a8882f1006) (w 0xee484d83b10002 0x34ec72780230182 0x544423854f0f56 0x173402e804b0946)))) (q (q (q (w 0x1341d841b1830e 0x153c1de80232136 0x21040a888470ab6 0x5460c385cd0362) (w 0x406c0a88fdd1091 0x54604081870b9a 0x6c60408fdd2035 0x21346d082a911bd)) (q (w 0x80e2a8873c836b 0x6d410184471845 0x12fc42487fd108a 0x2ff211ec19d108e) (w 0x13d40da80330d5a 0x67411e83730052 0x1d8c3fd88432036 0x1d440a883510102))) (q (q (w 0x30431b81ad1596 0x6c4424804b1c9e 0x211c3d5805d1a76 0x230a019c1870b9a) (w 0x229c4e5408181fe 0x6b40a883510552 0x6c442480c10c6e 0x17343d5805d1a76)) (q (w 0x142c49240ff830e 0x3d14040803305aa 0x1d4480d80610882 0x30431b81ad1596) (w 0x17469d804b1c9e 0x211c07f884d0f56 0x6b40a381870b9a 0x61c2e687ab108e))))) (q (q (q (q (w 0x12c72780c10c6e 0x196c33d801a8067 0x2c845a0401b8632 0x426c1b4890b1006) (w 0x196c4a989670036 0x393c3b187fb0632 0x5441a887ab0096 0x61c2e681b11092)) (q (w 0x30431b805d1a76 0x2a6a00dc033099e 0x2060c385cd0362 0x3d1459e8bed18fd) (w 0x211480d844d128a 0x213415387510ffa 0x17469d801b0552 0xd7c0c385cd0f56))) (q (q (w 0x54401980812136 0x17340d888491a26 0x243c424401b830e 0x2104019cb3906aa) (w 0x1134220844f13be 0x3040c385cd088e 0x210400080328103 0xce06081870b9a)) (q (w 0x2ce46028ddd2061 0x3fe0e985470a62 0xcc0a3cb810321 0x13e425f80fe8067) (w 0x2042e180331092 0x211480d8061058e 0xce00d81870b9a 0x18401987fd0eb5)))) (q (q (q (w 0x14c40c385cd0036 0x51c4244033a036 0x344c0c385cd0066 0x61c2e680331092) (w 0x8041368c768067 0x276c49589cd03a2 0x48c08e4081961e 0x9b401782f30c4a)) (q (w 0x2040f281d10402 0x2c3c4ed892b139a 0xc414e408185be 0xe4c5fa40ff8372) (w 0x7c429c8bed0c1a 0x153c25f80ff1dea 0x1d941dc88411316 0x26442282df2036))) (q (q (w 0x96c04080a1105e 0x18dc02e8d3b0076 0x405c42187630182 0x1d440258e4f00c2) (w 0x6c0c385cd0066 0x12542a78eb081ff 0xc1dc88411316 0x264050882f01fe)) (q (w 0xe7c01d825b0102 0x17343b18843202e 0x1d44030801b030e 0x34ec0258e4f0066) (w 0x3fe060863700ba 0x12fc04480311e4d 0xe2c5fa8c4d0a72 0x211416f901b03f6))))))) (q (q (q (q (q (q (w 0x30431b81870b9a 0xcc3a880610036 0x17469d804b1c9e 0x36f43b240318aa2) (w 0x1d92044c1bb17f6 0x24e414e825b0372 0x3a847824147858a 0x51e42281471dea)) (q (w 0x3c9c07d8a0d1e09 0x22ac42381410112 0x51c42682b3179e 0x330c0404089908a) (w 0x284214808903e2 0x2e047a58841105e 0x1d8c421901706aa 0x6c01181870b9a))) (q (q (w 0x393c019875100c2 0x18dc02e8d3b0096 0x3fc84d80310182 0xec12d80808047) (w 0x210c80b80230132 0x18dc0c385cd0ec6 0x393c030801b0182 0x8e02e8d3b0096)) (q (w 0x11945f6880f18fd 0xcc3a8901b1566 0x61c2e680231092 0x3f745c988c28063) (w 0x21045c0805d901e 0x1ff459c907f0062 0x212429880610036 0x406c0c385cd0046)))) (q (q (q (w 0x393c0a288890d2a 0x41fc02e40318096 0x6c3fe8b390936 0x8c424853100c2) (w 0x6e80d81870b9a 0x6c41780a10061 0x61c2e680330ea2 0x29d200dc04b1c9e)) (q (w 0xdec1754023815a 0x974481850f068a 0x8bc06b4031849e 0xce1278f231b5e) (w 0x6a025c5531c4d 0xd84250405d84ba 0x214c47586f280c3 0x206423873f106e))) (q (q (w 0x3492044c4811a51 0x338c42a40c18a92 0x51e587873e81ff 0x7ec0a8ca2f05e5) (w 0xb1c74341878bda 0x7dc730419193c6 0x1a8c0d986508363 0x66455a8bc2836b)) (q (w 0x72c4f081fb1bd2 0x343c0da85ed0ca2 0x273a0e5c2c10b52 0x26446f487671802) (w 0x6d402e8a8f0536 0x74602e8299131a 0x26340cf81a508d9 0x74426684cb0bca))))) (q (q (q (q (w 0x8d475641d180ba 0x30043c98dd50bda 0x8f60e881a310a2 0xaf415b8c1b11f1) (w 0x3d6c6008792849f 0x93c60682bd056e 0x7460e8805d047a 0x3c9410f84bf0a49)) (q (w 0x3fc474d82770532 0x8f62f285ed0b32 0x5a127cdd30ca1 0x71a12ac5ed1952) (w 0x9545e0824f0542 0x8f42d0824f057e 0x15042f285e908ca 0x8d423b41c7929e))) (q (q (w 0x2e2a11ec5ed1b16 0x3c540bc851d00c2 0x17b405e80cf019a 0x38f414e814d0996) (w 0xadc14c8a4d038e 0x2a340298a3680c3 0x267c7a98061011e 0x173c4084061856e)) (q (w 0xa6412980610f82 0x14aa030c1d1056e 0x2f62f68339066a 0x1cc13f85e11bd5) (w 0x2b1c14d817900f6 0x1ce04782511d46 0x128401c81371849 0x12fc78e8a2f07be)))) (q (q (q (w 0x17b42f3859904fa 0x5e2066c29b029a 0x178413f812d01be 0x33614d814d019a) (w 0x94c25f83df146d 0x2f403981c1019a 0x1840df899f043e 0x8f471e82b71d36)) (q (w 0x14e40e384cb0a82 0x14fc52d4061838e 0x23b4426407380c2 0x239c440849f0e8a) (w 0x1f5443b84a50d3a 0x20f423286f903a2 0x168412a8bc100c2 0x1cc2f481a10bca))) (q (q (w 0x1cc85d8dd3057e 0x5043a24073845a 0xadc4cf8a5a817b 0x1cc03085411afe) (w 0x2c1c7c88df880c3 0x1ce11881b3057a 0x24da066c49d1fa1 0x37e0e8863700c2)) (q (w 0x42fa096c5cb0f8d 0x374a0a6c1d100c2 0x74485e814d0582 0x71e0e890bc829b) (w 0x94c759806110f9 0x74414d8fbf04ee 0x23fa11ec2b7038e 0x8d40e381d100c2)))))) (q (q (q (q (q (w 0x9460e890be849f 0x167c20780e5006d 0xadc127825103a6 0xadc1918e9b047a) (w 0xb040c8865081cb 0x194211ec0e5029a 0x93e2d482c11a1e 0xb0468786550ca1)) (q (w 0x126c24e85ed0b52 0x37c03988c284a3 0x744128806180c2 0x3940e3814d0426) (w 0x84c0e8806080e7 0x18607281c7029a 0x1cc03085410479 0x75c18f8e6480c3))) (q (q (w 0x37e24f8cee80e7 0x18431b8c01038d 0x53650087f481cb 0x2c4c48889390739) (w 0x3eec4f584cd00fe 0x71e12e8ae7158a 0x8f60ec8a0d18e9 0x10a4128c0a30805)) (q (w 0x9d624f85ee84cb 0x3bea13fca7f0b85 0xbbc1798a4d0252 0x1cac7af89da852f) (w 0x1b543b88710857f 0x5cc61c42eb8dfa 0x16445a88e9e8607 0x173c2e58829105a)))) (q (q (q (w 0xb044f187c30fea 0xd54600881f0192 0x130a18ecc6f0c6e 0xbaa1b4c81f02da) (w 0x86c31e897916fe 0x39424b870a85d7 0xc742f68ecd063a 0xdcc5298f4c86e7)) (q (w 0xc7407284971d36 0x38f42548aa886e7 0x3d346af838581ca 0x20741b982370472) (w 0xdce18e80e5092e 0x18431b8c012179 0x18618e8373009a 0xc7603081d118dd))) (q (q (w 0x17bc6008551103d 0xc7431b806103a2 0x307c4908030863b 0xc61608bc7157a) (w 0xdce16089e30b75 0xc7402680610192 0xc7402680c8873b 0xede02e873a8763)) (q (w 0xda2216c05d00c1 0x10b414d809906aa 0xe7431b804d0946 0x6a418e8c390582) (w 0xc7603083b1076e 0x12ac0e843698a8e 0xb044bd83690bde 0xc7476a83b71872))))) (q (q (q (q (w 0x72c59c436980c2 0x3c2414d8369185a 0x25341db8ed500ba 0xc7403082c113c6) (w 0xd6a1b4c0c90397 0x3bd415b829b1bd2 0x125c41187f51e9a 0x7421adc06103a2)) (q (w 0x7461b480610bba 0x17b411c89dd1621 0x8dc6d988f686d3 0xc742f6836906b6) (w 0x32403081d104ba 0x9c54e40618396 0x845d641cb8052 0x63c19b8ac48043))) (q (q (w 0x23dc6f481d18316 0x154c2718ea6863b 0x37a414f8b631e56 0x17ba1adc25d000a) (w 0x3dc4003436993f6 0x9ec266829f03b2 0xe7612e829b0b0a 0xd6c1ce84f70311)) (q (w 0x2b1419b829f0bde 0x30ba1b4c25d06d2 0xe7647b825d0a3e 0xec616e851f1e15) (w 0x13dc18e80cf0739 0x39721b4c5ef06d2 0x1aa1cec54d0a0e 0x8cc083406b8776)))) (q (q (q (w 0x10be0d08bf2885b 0x44632e88af0221 0xa6221fc4270949 0x22bc542444780ba) (w 0xb14223446d8c32 0x13dc18e44738372 0x11de2658e16863b 0x3a32261c9f30c6d)) (q (w 0x127406244d78a9a 0x138e2c88582818b 0x3afa287c54f1b89 0x14755452184aa) (w 0x15de2ab8cae8a83 0x18ba2bccf7b19a9 0x1454945a3898e 0x17161a190488b77))) (q (q (w 0x2bfa2e3c7270361 0x158453b45cb956a 0x177615e8a3c8b9f 0x16922f8c3432071) (w 0x67c4f645a58a9a 0x17ee0cf88668bef 0x1c32302c34b13ad 0xcbc037460d810a)) (q (w 0x18b608d891680df 0x89a317c55513dd 0x265231ac1f70aa6 0xd1c2e246518b52) (w 0x171e53385c68b8b 0x401a1a5c34b0be1 0xcfc30245f18a8e 0x183603e860c8c0b)))))))) (q (q (q (q (q (q (w 0x18b232ac2bb17d5 0x167443c462d809e 0xb3c16480068cf3 0x156402c8f9a8d47) (w 0x1b1e28f85ee8d87 0x9ac1f380690309 0xab451380dd0512 0x1934308842b0146)) (q (w 0x1a64b386c50d1e 0x10020c2cc931469 0x13cc50e43e796f2 0x109c45f46cf835a) (w 0x1bf60bd80f88def 0xc62385cf6713b5 0x290c394470d92fa 0x1c9e499843e8e3f))) (q (q (w 0x18239dc5591951 0x394064473d8776 0x15b661a856c8e87 0x39dc1c28e6f1fb9) (w 0x3243a1816d0e6e 0x1d0c0b6806107fe 0x5cc399871087ff 0x18da399ccc7092a)) (q (w 0x6a40da88d911f6 0xa6c14c80d30132 0x3dc412e85dd151e 0xe7c00d90bf1d52) (w 0xffc0b6817500c2 0x1d0c06484950bda 0x2ce425485e8836b 0x178a2eec8390a62)))) (q (q (q (w 0x13342658863002e 0x1a7c5308f3e8997 0x35fa30ec61d1186 0x17a215ec2b7057a) (w 0x12a403083bd20e6 0x1a7e06481b50e86 0x21d23adc3bd00c1 0x1bd438e883914c2)) (q (w 0x14c42d0471d9092 0x5d438e83851482 0x12540da83ff02e6 0x1a7c3a180c90952) (w 0x8dc4d7471d8eb6 0x22da3b0cfdd101e 0xd444368383159e 0x32ac5be83c7115e))) (q (q (w 0x10ac0508b770c32 0x212485686f50e66 0x1d82399c17302ea 0x1c742ee8733070a) (w 0xffc030869f0eb6 0x1d0c254895f092a 0x358a0dac0c9036a 0x6d44da43858c3a)) (q (w 0x3bcc0e3838487ff 0xc8c15b82bd1cde 0xffc0da8697064a 0x42fc3a18499092a) (w 0x32dc35d41c78192 0x6d41ff8697038e 0x3bcc1098b18838f 0xaf64a78964856f))))) (q (q (q (q (w 0x1a5c0e38e3d056e 0x71e0da83ff1cd6 0xade5cc8ea90019 0x1841cf85470192) (w 0xffc3a181c70e1e 0x1aea064c1b50d2e 0x23dc00d41c7857a 0x38f40d18a39070b)) (q (w 0x2a840e343ff836a 0x6d60da8e3d07fe 0x33320e3c5ed056d 0xef464b42b79ea2) (w 0x1840da80c907ff 0x32416080728193 0x379c17c4073833a 0x6d606482c10a02))) (q (q (w 0x1ca127c24f0191 0x38f41278073836a 0x137c2f741b5864e 0x39941278dd319ba) (w 0x170c0e9898903be 0x32416084950872 0xbe65e380c883a7 0x6d606482c10369)) (q (w 0xc9e3ad873d10a9 0x5b43a090ad0285 0xc846628b3a8bbb 0x6840cd8dd31cca) (w 0xede06483b70582 0x32230ec75b0da5 0xef42ee46979872 0x5cc10d863d12f2)))) (q (q (q (w 0x111c0e086370352 0x1a5c06482c10c3a 0xdcc018406180c2 0xc6030861d0192) (w 0x19541278dd319b9 0x3241608af300e6 0xbcc1e08b0480c3 0x167c12780911ba6)) (q (w 0x30e459581d702da 0x343c17c8061088e 0xc418182c10b52 0x137c2e140618192) (w 0x17a425484ad0bde 0x30e40eb81c1198a 0xc406482c1088e 0x2cec2af42f980c2))) (q (q (w 0x5b415f82eb198a 0x1cc06483031372 0xbe431b803103a6 0x32416081a90646) (w 0x74c1db823e83a7 0x74e01882f900e6 0x93c2cf857b1629 0x1cc0e98dd3036a)) (q (w 0xc406482c105f2 0xc9c0648bc700c2 0x1860728b390063 0x16a411b82390619) (w 0x1ce01880c90582 0xf0c6f68ab509b5 0x32416085a91a1e 0x186018823500c2)))))) (q (q (q (w 0x184039805d10f9 0x2f1c01880c9129a 0x125476d40318192 0x28cc5244061893a) (w 0x8340d58f1e80e7 0x28cc4d1822306fe 0x6340e081b703f2 0x161424188b7121a)) (q (w 0x12f41eb841107a6 0x17b475482550706 0x3832064c0e70936 0x13f42bb407380e6) (w 0x3a5a072ce43038e 0x171c6f08bf71f1a 0x3940e38e4503da 0x151406a41b5897a))) (w 0x8fe78f822683a7 0x3b42b2424f9466 0x3b669985330ad2 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,123160269013145),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,1116972981198831736),(11,133605495595214),(13,242),(16,1094477526070321287),(17,391858252256043039),(24,1581239),(25,596756014607177867081553363110),(27,76473745668175471400386712),(29,102816282959903),(32,8965991420967171367046),(35,86747326891865029514354710),(37,124258371461295),(38,131956496654414),(46,12550856883),(48,14967037982),(49,113261375897743),(50,963870386419859607),(51,15503909023),(52,849264348114804446113095409689),(53,1139547611097399393),(55,247616118444883903609112182790),(57,8781668105863780753577),(64,8486511197881273352294),(68,139103322087597),(70,8117409665079062012051),(71,7158165463545855164550),(72,1026919682966642856),(77,12550660235),(78,139104597319885),(83,8265145753304180457519),(85,12483493912),(87,118477903405421912725274630),(88,1121529912375025817),(91,14362787926),(93,968361341193633816),(94,10552654589738923278358),(96,1121528813870399654),(97,299615645461810701747874029590),(98,1094493471136538771),(99,8855405529915917942896),(100,9003105609688272265391),(102,122606217510990),(106,1071986468854546636),(107,1026919683100868776),(111,1008928922748723296),(112,108202698242195238399959087),(113,8966158075046789603503),(114,72846304045479586747023535),(115,16376553667),(116,1071969424813433002),(117,108202661326189092844003375),(118,8892402625598811906228),(126,130857454854339),(127,8855446079355061403737),(128,34759827313132582266462237),(130,711654509138894875),(131,132506654736553),(135,6899474127524970487839),(136,97020761604567522381144119),(143,8966144543353965183130),(146,1292583674616979482),(147,15973752991),(150,12483272794),(151,74962256122557184735445144),(152,927847637990088801),(153,4543804506497560867061540144218260),(158,2029367048982220718102),(163,8486213898725765758998),(166,130856783470670),(168,1071980968678867083),(172,963870386419859479),(173,8191228173170173534365),(174,8486466160789045043374),(193,62266985404524196711809159),(194,544971292731105322),(195,124259780747403),(196,873790146729820294),(197,873792345753075846),(198,873796743799586950),(199,124804368777350),(200,1121522216330772663),(201,14905419600110310195234),(202,873791246241448070),(203,873793445264703622),(204,873797843311214726),(211,1026919682631073959),(213,9335079442970366541992),(216,129757540212911),(218,614091710252490383104824172712),(227,1004415978682286248),(228,1035927981531660455),(229,1094484123408851079),(230,71939572589095693147291782),(231,9335137935334193168440),(232,73449143448125039587704966),(233,76171182144857988545478828),(234,36271648864092855810228258),(241,3800470679781707800623),(243,1342104577746755594),(245,72844938756707060769087634),(247,122609439457433),(254,837765199746654346),(257,76472970823852984767152322),(260,1094481374629568646),(266,4612231005115496538168),(273,55012618834602977764950150),(285,806231205188165775),(286,68915671633577930871070874),(287,76171182144857986464825486),(288,131954281685166),(289,4464359784710018375702),(293,9187564047075007725737),(294,846853145309220564801958363154),(295,76171182144857986464825483),(296,12617969311017995788313),(298,133605629862103),(305,837769598330101906),(306,12618009843414642122777),(307,16644522104),(311,7626493056676983223126425174900802),(314,15973605535),(319,75264192587205291147804856),(321,1139544862452531371),(322,73450139590326567721648266),(331,76472048310991868908544158),(338,73450139590326567721721994),(346,8412719699296049758367),(347,837755294678491163),(350,1139513522142937256),(369,16913317990),(381,19261644847),(387,119311374639259),(392,2398346976348290105366),(393,11806479223652350386231),(394,1020159311048953521966351392824),(398,1094477526070386822),(399,76473745663680668939722921),(413,7896048723000072126550),(416,3800277004654618165270),(421,1117025214175879373),(426,1818831),(427,1468220762757849094),(428,1468229558850871302),(429,1094506113641406611),(432,932356187030143111),(435,133606166216734),(436,133605562474679),(440,963883583378350214),(442,5050916747325164525144839330308290),(448,5111756551216299013700069774164103),(449,134156727935186),(450,12550856874),(452,1121528812796190873),(454,113263389532298),(458,139104933011687),(462,136905372328105),(469,113813011087502),(470,9335174031211086225629),(471,122059683381387),(472,5030639292805109064914716025225368),(473,52896666536813259746492494),(480,86871888846983),(484,113652014691080266635214904),(485,74961702850856956573515928),(487,121510397894811),(488,12987642871350889218145),(492,117661972979858),(493,133055135768722),(494,4929214851785857893864218459160710),(495,124258706907275),(499,626464155262989654142744985622),(508,995394484165582994),(509,134702188167317),(511,16107651151),(528,614085967522769794793001386134),(530,1135020364117450849),(534,132506654728361),(535,1089973926376087722),(536,5030592243830799285141530316308630),(543,1585333595798208599),(546,8966162581944348033224),(547,102816686727334),(558,8264983604474263158880),(566,10588976097641707798553),(567,16106922043),(568,9150404801458388541468),(569,1121499123834757255),(571,130304208887976),(572,138548934877277),(573,307039356319764441765379588124),(575,544965794031984665),(577,1040455773166362759),(579,3800281511003024515097),(580,3210102802479893921814),(581,626465670183994496897938538671),(583,8892357570357997478059),(584,1697905443869343766),(600,8302034753247350628511),(605,968389382498336903),(607,16242229475),(608,211692274780987414),(609,95661874151462),(610,206716307021912),(612,1094501718413795543),(613,1139536614236209266),(619,1085468127255666827),(622,71939572589096243238879400),(625,1139547611231699154),(626,8523418192982236782734),(629,73752739939530917873901651),(634,130869909619371662761017375),(635,133603213631627),(637,139104597336235),(641,76473745663674068514472104),(646,1117024664621465768),(647,133606233923750),(648,1117020816129196200),(649,1117024664621220008),(656,1099011914909606109),(663,307042076661049923723839471650),(669,12987624852547017867351),(672,8486470650642897944723),(674,1135039063399170220),(688,16175186149),(694,614091105974052528373028421788),(696,9150666047630171045977),(697,1819518576525467666),(698,299616249334361647757605945369),(699,1044962122311000233),(700,8191327264457341853834),(710,72846562317888475188551850),(711,544971292731129894),(718,136905372786861),(720,1117027414004564148),(721,16309330134),(722,72846377850447738093035690),(723,1135043461982617780),(733,8486344547653704138899),(738,999917328266371207),(739,1017936123883020461),(741,9187564043223696793773),(743,9150670558927857172680),(747,8597191663976556691608),(749,75264635291046463315312792),(751,1116992773347090489),(760,1139543212044173516),(761,14499438098204019736582),(762,14315123789751604543522),(763,9335137985369153749161),(764,1040450275608486038),(765,626472923812712687160339652777),(766,3449143),(767,9335174016365330169934),(768,19260629030),(769,3547439),(770,1139547061341495465),(771,842270997457633426),(772,3318025),(774,8486475169636828995731),(775,3449113),(776,3547417),(777,16980541681),(778,1040455773703315625),(779,1288131758478581782),(783,7158178974345274146950),(784,14647165183078376472610),(785,68915671611059932532818076),(786,2515266397298923014271456770277404),(787,2398342472199376723993),(788,3187015),(789,1004405532986228875),(790,71939498824640145560690827),(791,614090803558053607940425924746),(792,3186987),(793,1103507265045233832),(794,102816149790862),(795,1425454),(797,3481903),(799,28789956630),(800,968391031765778567),(801,76473450493192060977815608),(802,122609438769182),(803,132505983885485),(806,3547447),(807,8191286716664982528139),(808,8486502173637977514081),(810,76473745650164369345388712),(811,122601586933790),(812,80273610948709),(817,3547457),(818,1026926829926441120),(819,9150454355355659141272),(820,16980517096),(821,3318099),(822,1824012830304206914),(823,842266599411122311),(824,711649014735487006),(826,1035908187906162790),(827,122602056794142),(828,9298280536462033125488),(829,3383631),(831,3481935),(832,4612122915974116999197),(834,7969817691493806317718),(835,1116998270905163831),(836,188572754477144),(838,3514711),(840,1103480874954039442),(841,1080944184179867760),(844,3514721),(845,8965991420966903046278),(848,1040445325121503367),(849,8412584594056007590023),(850,4464621031976145272902),(851,3449191),(852,75264192533143952200892568),(855,8855473044873370263623),(856,102816082608270),(857,123709487841433),(858,8523350641186648252554),(859,15975722638825163579417),(860,24763703352),(863,9150548933144977547322),(864,1121520013012099225),(865,932341891634372743),(867,15235530923),(868,27112915043),(870,102266997989527),(871,36574175471421784959868953),(872,1099011914909532372),(876,684627416971264024),(891,4464634536726975143992),(894,554662426678488026638034608276),(895,9335151481867203108922),(896,9003105604190109917365),(897,626472924513711482160408969400),(901,74961887138102021258993686),(902,96723216163142775775952961),(907,1017936125158047882),(908,1022430928155533454),(909,614087779435331782344005902365),(911,7084369466306188484638),(912,1085463729074946190),(914,252231819058208793),(915,1445722007349723223),(925,14430101679),(932,76473745411448850015985837),(933,4464634531777360658457),(935,819735405792378934),(936,16241590296),(937,102264380407942),(939,864771402066083904),(940,1035943925054292115),(942,927821796849270862),(943,1004364845820887070),(946,80273610948698),(947,1008886590141939808),(948,963857191877664907),(949,8965991420966634496134),(950,136905372786864),(951,102816283877515),(952,157236001497113),(953,138553498271835),(954,1896081970556502072),(956,10551947485560401289245),(958,1135006073687965820),(959,68915671624570731414888598),(960,8117526775161846710412),(964,4464580488032076365849),(965,16980541549),(967,12483739702),(968,86749762600709384632279065),(970,65289816507438526505386137),(971,102816753819818),(980,1139540460647653546),(994,8265105217604838694970),(1001,9187519004481060266153),(1025,963870381855465495),(1026,626472622171585122908642017474),(1031,16980517033),(1040,1026926830463213725),(1049,8412728729586524987545),(1071,1080966727188471920),(1076,9187573050975391776947),(1089,1117015866715603057),(1090,3383655),(1091,2941249),(1092,3383583),(1093,3210026235790281138202),(1094,1860019085119840278),(1095,252231818856939542),(1097,197365491646502),(1098,3800470670434248286250),(1099,124259713802379),(1100,9150621011627119288416),(1101,23018872888),(1102,1116946039942357079),(1104,1288079525166702614),(1106,29058670648),(1107,24092614712),(1108,2941215),(1109,19260776504),(1110,1585335794821455960),(1111,3449209),(1112,4464621029226359300152),(1113,72846562344876533820694584),(1114,1071975473000079495),(1115,133606233923782),(1116,8412692696941886718105),(1117,3383599),(1118,136904298954967),(1120,13872496542763753201752),(1121,98967590600794),(1122,23689682966),(1123,3088695),(1124,842273747377438855),(1125,1697914241036337190),(1126,131951999328286),(1127,512565815771121345115649622159),(1128,3481959),(1129,824256599686439062),(1130,100617260703894),(1131,1040450275608510671),(1133,15973843139),(1134,1071978770998050887),(1136,614090803816416130059610947782),(1137,1616858794263674983),(1138,1071978770997665931),(1139,3547423),(1140,1360143716006092842),(1141,436899197472727065),(1143,828762948495417479),(1145,508966138500472874),(1147,133603213631658),(1148,8412557569709867106472),(1149,770141377353998358),(1150,11806781000567619272760),(1151,138554572750945),(1154,68916963040788673358667911),(1155,15436562534),(1156,8965991420966902775942),(1158,1040455772025512102),(1161,4464621031976212299832),(1162,25841342079002),(1164,157233854013465),(1165,1121530463943147702),(1166,139104596893867),(1169,554659404363929979563012718670),(1171,1139547611231568050),(1172,1139543212849643722),(1173,35738154688534),(1174,9334921798841869369497),(1175,1013431975439237273),(1176,963850593868234838),(1178,9150404799260976144438),(1181,2064579),(1182,707150362641645626),(1183,1134987379708313724),(1184,138554572914812),(1186,9335079445721964413122),(1187,1139531664957218976),(1189,8781690634857772146863),(1190,139104932995265),(1191,2072805),(1192,9187577545776241746090),(1193,3383607),(1194,1396214294466838550),(1196,292764214899187734),(1197,2810167),(1198,122059683840142),(1199,16980418780),(1200,3449175),(1201,2810143),(1203,3383639),(1204,133605831188693),(1205,123709554950303),(1206,1292563332980850710),(1207,133606166577325),(1208,106114617548960),(1210,1040432131183337622),(1211,9150593984536427307062),(1212,3514655),(1214,9150593972441799458873),(1215,68008792688825782694953014),(1216,3247018808625449877526),(1217,7121285487298574753916),(1218,1121529913448865973),(1219,1445780281935847462),(1220,1139547611231617208),(1221,15973753047),(1222,869297544769192109),(1223,16309330098),(1224,12550815883),(1225,106114214764697),(1227,842260551895662682),(1228,1071959527463968934),(1229,122060220686486),(1230,824258249557745814),(1232,1139547611231699122),(1233,133606502359210),(1234,463906499774046255),(1235,15973753039),(1236,8781523983528879317165),(1237,11437823592292419944470),(1238,1139547611231748312),(1239,8966144558197707735208),(1240,1085494517078286505),(1241,2941271),(1242,132504104575136),(1243,1121530463808905385),(1245,71939277553793149131014278),(1246,569517707961641409315949715604),(1247,396364600662286358),(1248,3247018808627060531226),(1249,5050916750347848072114930307317929),(1250,16912924726),(1251,1134992872366907451),(1252,130857387450534),(1254,35737886253078),(1256,121508115734677),(1257,116560246309013),(1258,1008892084880662555),(1260,1013428127551529110),(1261,25841073643542),(1263,67708074123674889355853998),(1266,238055474978858),(1267,1085498366644265136),(1268,3481969),(1269,133605831123122),(1272,1116994424628682904),(1273,35737886384166),(1274,601710798517813549942376390790),(1275,132507124637865),(1276,1071974922706862215),(1278,1116998273120780461),(1279,864792845160399020),(1281,1035927975893524519),(1282,12550750259),(1283,12549775403),(1284,1080917242721591321),(1285,8781650092012610896007),(1286,102816753819802),(1288,1693488165703065656),(1289,7969714103204348854407),(1290,55617229250801190030196882),(1291,74962367014717751138296006),(1292,9150512885652569923662),(1293,71939277553780504478728327),(1294,4464580488031405129753),(1295,292764765796057110),(1296,1013432524590686272),(1297,132504104542361),(1298,175926222970905),(1299,13872496542762075086873),(1300,13208332681418425950255),(1301,931005871429744064899861381174),(1302,16980476021),(1303,130857051578507),(1304,131956428505167),(1305,130857051480203),(1307,16107815009),(1308,1026926829993549984),(1309,67405547493827958780666004),(1311,1139547610761855157),(1314,1116999922856960055),(1315,131956429406286),(1316,102816082632846),(1317,2066283061724846440470),(1320,614082944101267465319081320479),(1322,13577943169910354878567),(1323,132506990731465),(1326,8264825944947636494359),(1327,1441257444075831320),(1329,74959009283906837427200087),(1330,3023191),(1331,132506319282349),(1332,8892402627248079364297),(1333,8191327264457946112150),(1334,100616656593031),(1335,131954280882240),(1336,1040449725315760270),(1337,999917328870465671),(1340,8412728726839155589314),(1341,68917073721254765286408352),(1342,1013431976714297501),(1343,9187505493132019597506),(1344,1116998273120706712),(1345,9335137963375833579550),(1346,13872496542762007986201),(1347,31435871654542306642878486),(1348,9187577558973267247304),(1349,1121515067424448672),(1351,101167352135815),(1352,1139547061408899245),(1354,8486326530506415587462),(1355,121509860958346),(1356,1042418959786412277015595376678),(1357,16106864719),(1358,1094477526070509718),(1359,1094477526070542490),(1361,139104060383445),(1363,3209985700644520189978),(1364,16980517084),(1365,1089973926577488042),(1366,391843957598208031),(1367,15503966415),(1368,1013412731167121555),(1371,136905573990569),(1372,13208413754460270772294),(1373,16107044923),(1375,29319808829440772280672285),(1376,3579078226246335963158),(1377,1288077324264357913),(1378,1094498968359362743),(1380,252231819058208790),(1382,10551929455767118389273),(1384,7084369463005371957271),(1385,1116998272919207993),(1386,138554572914874),(1388,623996742240588306150480822446),(1389,8412728726838417309849),(1390,134702725243050),(1391,8892402606904496742573),(1393,69520872399639044158505094),(1394,1139541562776740045),(1395,1099011914909311159),(1396,1544765462205054998),(1397,16175169731),(1398,8486331036855090659496),(1399,74962256325246109492125894),(1400,23018594326),(1401,76473745663680668939780273),(1403,76472860120859546169360536),(1404,396364601467592726),(1405,1288077325875011610),(1406,1085494518957400233),(1407,1085474175374975149),(1408,8228072111824878878862),(1409,9335151513211137122482),(1412,9187573055923462873301),(1413,307044495029306091031446962228),(1414,10588976081698453446681),(1415,25841342078998),(1417,116010826260627),(1418,1892574),(1419,9187550532427432263849),(1421,1121529913046130869),(1422,1008889887535603799),(1423,8781690634858376061063),(1425,9150449853946866901047),(1426,1139547611231781084),(1427,1071986468586119307),(1428,75263860392666485421891753),(1430,1121529911972389045),(1431,1288131758478802975),(1432,9298276039463033012434),(1433,1022417731398590602),(1434,1121528813333258409),(1435,1022419930287661190),(1436,1974494),(1437,139104933011692),(1439,9335146993666779160754),(1441,9150670557827942875336),(1442,56221839824645732097507474),(1443,8781690634856765464745),(1444,1139544312227045589),(1445,35737886253082),(1446,123709958037664),(1447,102816283877533),(1449,76473524248700342090047682),(1450,123709823844559),(1451,16175128798),(1452,16913399905),(1453,1139544310750339253),(1454,1094475876803010707),(1455,391848905467682847),(1456,102265051111452),(1457,133603213631642),(1458,3247018815222519644185),(1459,1121523315976560841),(1460,132507124498605),(1461,842273747444818089),(1463,9298253519815964197066),(1464,12618009843415447429145),(1465,71938244396500788295458962),(1466,396364601467592729),(1467,544983389170819097),(1469,123709823844567),(1470,31133086873890274500886550),(1472,1843407),(1473,66498742309027761852973196),(1474,999917328870269063),(1475,1071986468854669517),(1476,1004408831453962393),(1477,9335079443521531822237),(1478,1085494518957662409),(1479,134702725243034),(1480,9187550532427432255689),(1481,9335056917276185206957),(1482,102816216883354),(1483,76171477315283916290687186),(1485,133606502359242),(1486,1139544311555875029),(1487,1139544311555596466),(1488,9335056917825940988060),(1489,8412557569709195894923),(1490,4464548965583463874585),(1491,1071983720075436198),(1492,1139523967234474062),(1493,157236001693727),(1495,8966180596343327277250),(1496,8523395679932774531207),(1497,68916704772860842610278535),(1498,139104395927753),(1499,11437787536557365993494),(1500,73450582433783175621877915),(1501,1121529912039489715),(1502,12550643851),(1503,1013431976714576029),(1504,1117015867252736089),(1506,12550774938),(1508,1013431976714756297),(1509,1139543762806620361),(1510,1094477526137757862),(1511,4464621029226359300121),(1512,71939646596776408078729384),(1513,21476352065),(1514,132506319446221),(1515,75264524673627466696622253),(1516,9187505488733838868674),(1517,8855473083357954695207),(1518,1288152102867239002),(1519,9187505488733100589209),(1521,12618117929806504124441),(1522,35737886384170),(1523,9335119979767274209474),(1524,1121523865061171353),(1526,16980345005),(1527,139104932823221),(1528,64684246675877799494352927),(1529,1089973926376145066),(1531,8966158073946136985738),(1535,1121529912375042229),(1537,1121523865061089449),(1539,864788446912536744),(1540,1121520016703463627),(1541,9298122867041077305433),(1542,12550815917),(1543,1008923974476701785),(1544,23689961528),(1545,1085494515534741673),(1546,13825450081),(1548,1121529911972421813),(1550,139104597450925),(1551,73450729886136926427553966),(1552,8781668103664690380938),(1553,9335174029561080512725),(1555,9298122867039265316953),(1556,9335146987069172457642),(1557,74962256325246109626417347),(1560,102815747006621),(1561,1094498968627798197),(1562,123160135016604),(1563,626472924476817982466171535513),(1565,1288079526777315350),(1566,1026942225639629000),(1567,594283158540468290710104785064),(1568,122607224742041),(1569,1121529913046376658),(1570,1121529913046393045),(1571,12618090910408166268950),(1572,76171182144840392332361862),(1573,9335137994166119268546),(1574,1071980969685639307),(1575,1094477525197996179),(1576,819754099772031030),(1577,100067437764751),(1578,614076596982460083579682824349),(1579,9150593984536695742522),(1580,11437373169657520111641),(1581,12483526684),(1582,4624946520987829931184608439926937),(1583,292764764185247766),(1584,139104530170037),(1585,139104530301109),(1586,806180071118413846),(1589,74962367014717751138255046),(1590,7626800096939443895885715120914528),(1591,1818799),(1593,13825949774),(1594,1026919682631098536),(1596,1071986467243679883),(1598,131953609793590),(1601,113261912399926),(1602,563003285641371677),(1603,1080977172481187894),(1604,113262180835425),(1605,102816284008602),(1607,133606166577322),(1610,35738154688538),(1611,16107651184),(1612,8412728729037172129949),(1613,68917073752784910211891357),(1614,8781668095417279299740),(1615,133605831155925),(1616,12550791322),(1617,133606166700245),(1619,119311374639250),(1621,396364600662286361),(1622,75264524646614667106132162),(1625,133603213615274),(1627,106115020095641),(1628,133603213394067),(1631,1121529913046163637),(1632,1040428282691272873),(1633,12550750355),(1634,1080994214576505000),(1635,157236269932573),(1636,999912930018713742),(1637,131956429013022),(1641,999912928475046027),(1643,4827785482278861670450123736801302),(1644,34760196396652087829258262),(1645,132507124490413),(1648,463924642386993199),(1649,8855401009271242760281),(1650,6899906535768877908119),(1652,873796744135131270),(1653,8966135548799832473746),(1654,69521425950599287017750662),(1656,131956429406304),(1658,16175055023),(1659,71939498851661743459262606),(1661,71939609680754869359984774),(1665,589329282504820461436558229638),(1667,1040455773166624934),(1668,69823878766432928203858114),(1670,1139544861177446556),(1672,3800322043399670800406),(1673,15033311322),(1675,132504104665261),(1677,7896134288640320413774),(1678,1071983720074961031),(1680,80273610948733),(1684,139102986543277),(1686,1121528814340243657),(1688,139104933011682),(1689,130857051988138),(1690,869290946692645017),(1691,927847083938684992),(1692,1008919579114479680),(1694,16913121358),(1696,16913399920),(1697,16913268832),(1698,138553498411087),(1699,138554573062223),(1700,138554573062350),(1702,8486511180284925698087),(1703,69521499588903459315114023),(1704,16913399887),(1706,544971292730974230),(1707,391843407305424927),(1708,3800425643785433899033),(1709,12617969311018801094687),(1711,138552290271310),(1712,1080987069697146934),(1713,1089970077414260850),(1714,138554573168781),(1715,138553499009120),(1716,132506319167658),(1718,16913006656),(1719,16913268849),(1721,1008919576832778270),(1722,1080987069696950302),(1723,1080987069697228864),(1724,123158188138560),(1726,16912728094),(1728,67705675501939922743779378),(1732,131953878229050),(1733,71939498793112749145948328),(1734,8855094756801476567119),(1735,8855364977177434046561),(1736,932341339932188702),(1739,8781523980229606236333),(1740,589315982623528591054299447326),(1741,131955221053470),(1742,810742502202261534),(1745,864790096045736000),(1746,113262583488576),(1748,824256600088977543),(1749,16174669997),(1750,138553432137806),(1754,113262583357504),(1756,7932942225441410891910),(1757,1116998273120755879),(1759,123708548309145),(1760,1094505566838505638),(1761,8486466149785069477952),(1763,1071958427885191337),(1765,121510397894802),(1767,132505044361386),(1768,932341341542989959),(1769,106115221545133),(1771,138552290541665),(1773,139104395583661),(1774,1139541562776576173),(1776,139103388950701),(1779,1139547611231748280),(1780,12550594707),(1784,1080944184179867727),(1785,15973671071),(1787,131955220553818),(1788,67404772608979124358602918),(1789,76473598089726430063116454),(1790,15503966383),(1791,131955221332032),(1792,188030850195478),(1796,927848738575360159),(1797,16107962574),(1798,1017926778034184330),(1801,13825220698),(1804,136353267253345),(1805,999901932352168075),(1806,4827783000655795403949193957728398),(1807,123155503783960),(1808,113259899133976),(1809,869297544567840928),(1813,15034073178),(1815,131956429545631),(1816,121509793718447),(1817,9298172445125053251740),(1818,1071959528067948713),(1820,16174678189),(1821,1013432525933666450),(1823,1139541561501655210),(1827,1071969424813547693),(1828,1013431425616298014),(1829,1657391190910009447),(1834,1135039060043497647),(1835,136902151110825),(1836,1121528814339891369),(1839,139104395952333),(1841,3579082729298489442329),(1843,238050106335263),(1844,133606166700233),(1846,68917073752778312739192985),(1848,1121529913381609641),(1849,102265185329182),(1850,1818670),(1852,12483543070),(1853,127004197142558),(1854,7896161342680993431751),(1855,1071984816164249742),(1856,8486430102296889712670),(1857,102816485163155),(1860,9298167937122211668057),(1861,134702725243055),(1863,1008925627905581208),(1864,106115020071065),(1865,932333094467477639),(1866,9150454355355390812312),(1867,9298276039463032750258),(1868,128106460790951),(1875,73450729886136376067539078),(1876,15973785806),(1879,9298194954321929101383),(1882,1094475325906346131),(1883,74962256325246109491724454),(1884,1094498966211584147),(1885,1035951073422876774),(1886,9298276032309361516649),(1888,8781713152855103619244),(1895,711654513434615946),(1899,9150427321111833264248),(1903,16175169712),(1904,76171477315281164759933111),(1905,139104395952301),(1906,596759038434490535833037570217),(1907,554662426678370931948009996436),(1908,130304678707373),(1913,124806650757288),(1914,8412557571359201657000),(1915,175929981149225),(1916,136902151102633),(1917,914333540103209116),(1918,9150548930945954291766),(1919,13872496542763753201720),(1920,106665178693807),(1921,8781650092014221738119),(1923,1094477526137757831),(1924,68915671629080378624761991),(1928,1134987379708313691),(1929,1085498367919120553),(1935,9298240007917234692266),(1936,138554572243041),(1937,1085468127255675049),(1938,1040432681274720431),(1940,8486466157489234174016),(1941,133605830647955),(1943,1040437629345456297),(1944,594258977035212500397350985758),(1945,1013416031379914905),(1946,1013416030842986649),(1948,1121521114201645228),(1952,824254950418882710),(1953,102816082665619),(1954,1139547609419391129),(1955,65289816484909532983795862),(1959,8486430115490425069607),(1960,85765866643483),(1962,139104396001450),(1963,157240632238111),(1965,1008905284121591904),(1969,463901001343295513),(1970,409853407164358685),(1971,9150620988537844391975),(1974,4464621031976145002552),(1975,1139544311555645621),(1976,133603213631661),(1977,166037731794982),(1978,1094498968694833299),(1979,1094498968694874259),(1980,7932973744041330139274),(1981,122060287959235),(1982,188572083085343),(1983,614076899472173896322188918918),(1984,8264852966542716223510),(1985,19260629034),(1988,136904298455193),(1991,8117409660680814100507),(1992,138555110088899),(1994,1099011913835569335),(1998,14362820694),(1999,6457081089160232771719),(2001,15975425339125202829350),(2003,86446313512106666805592095),(2006,131955221250102),(2008,1121530463808970936),(2009,1121530462734844057),(2010,72846562331426214521618608),(2012,5030631864864080928423537819074694),(2013,1094498968627724434),(2014,131956831207503),(2016,589329282504856493531709431974),(2018,35738087579677),(2019,1139534415682314393),(2020,123709823377565),(2021,139104933011676),(2022,123708011618457),(2023,29058392090),(2025,139104933011629),(2026,569514986882342018429739950214),(2027,132507124637869),(2029,75264044999740252650471581),(2030,16980517040),(2032,133603750527158),(2034,73451025232216983602512006),(2036,9187442420744721891414),(2037,130855441146029),(2039,41210956519377665700893663042682232888),(2040,139104060121269),(2041,76473745663674069454094493),(2043,1139544311555612853),(2044,1139544311891157173),(2047,8892402629994106716329),(2050,65289816399338940839149714),(2053,1441218405574606903),(2054,1080977173152276544),(2055,69520318997307479908802582),(2056,999917878961627271),(2058,131956429406298),(2060,3210026233591257882650),(2062,7932973748439779303562),(2063,16913465464),(2064,4827785482278861670450123669446678),(2066,391843957598109727),(2067,188022327369750),(2068,12886425664),(2070,9187573055923462799541),(2071,122606217601114),(2075,391843407305457695),(2079,175926222970921),(2080,1135029709966155806),(2085,126457662455905),(2086,1441288232415461441),(2088,2066283055127776673814),(2090,9187527987483609186358),(2091,12550815919),(2095,9335174031210079502548),(2096,2029353540382831665177),(2101,16913186902),(2106,175930249584669),(2108,16175079639),(2142,15033909344),(2143,2064570),(2147,122609976426593),(2148,1022419931696873606)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577069 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x143c083c1d7020d 0x35429a81c709fa 0xafe2f683490936 0xe34160c187217d) (w 0x126c5ce82bf16de 0xb0438b42bf8692 0x3545ce85450416 0xb062f683490936)) (q (w 0x27ac5ce825d217d 0xbe62e487ba85d7 0x1eaa181cac91389 0x1eea186c6eb013e) (w 0xc342e486fb013e 0x2b4c1238d7d0606 0x17b40a88716864f 0x44fb832682a3))) (q (q (w 0x35429a81c700e6 0xb041758ceb0bda 0x127424d82bf0c1a 0x327c1a48345092a) (w 0xf4c62289eb173a 0xb060b78970857f 0x169c20880c919f5 0x97415f85ed1662)) (q (w 0x77c4e483dc8193 0x27d2175c1b70aee 0x1cc68143278bda 0x377419381c7069e) (w 0x132415f849b0bda 0x2bbc20e437384ba 0x179c1a7857f06c6 0xdfe26482550bda)))) (q (q (q (w 0x10c2064c3730191 0x32419e83370666 0x97406882bf092a 0x1072064c49d04c2) (w 0x3f407383738b6a 0xede2f683370666 0xd3a1b9c3730b05 0x2e441db8327864e)) (q (w 0x12742f680d10192 0x98412e84c9057e 0x2e8c1fd8ee68193 0x139c5f48909082e) (w 0x17b424a849d01fa 0xede26487d30882 0x374c5d183fb0df9 0x16dc6c780d70002))) (q (q (w 0x127424d8583076e 0x35c2e5844104c2 0x32400084c90fa6 0x274c77343b7892a) (w 0x104c48489a91746 0x110406b83b7066e 0xafc24e85ed0fa6 0x125406480010992)) (q (w 0x17a41068d96876f 0x5ec6dd8a3b1662 0x2e8c31589a913a6 0x95424e85ed001e) (w 0x35c24a8001057e 0x3e4477188e082f7 0x5ec484833d0666 0x132412a85ed01ae))))) (q (q (q (q (w 0x417583b70192 0x32624a85ed0192 0xbae2bb81df1981 0x35c0bd85cb1461) (w 0x132400081f505d6 0x3243b3849b103e 0x1f8a0bdc261092a 0x7d640089a9144a)) (q (w 0x7d467d8363064d 0x27540a088890cb6 0xafc2f680d71746 0x9843b388010992) (w 0x1eb40bd86ed013e 0x1274064873904ba 0xab456441f5892a 0x27c0fa87d310b2))) (q (q (w 0x1ce43d6817b0dda 0x91c24a849d0192 0x25e448c40c984ba 0x6a404f89550c96) (w 0x1c120bdc5ed09de 0x180466381431f1e 0x97412a817b0f56 0x5ee2f684ef0352)) (q (w 0x18047d38cc70da9 0x25412a817b0dd6 0x6f406b8261057e 0xdbc27781a90992) (w 0x120c00086370bda 0x18603084950192 0x2fda064cee90bd1 0xbc42f68a2f03e2)))) (q (q (q (w 0x139c27781db034e 0x17b403085890822 0x42fa030c4c90936 0xb720bdc0611342) (w 0xc44ba829b0002 0x5ec5f68e9683eb 0x139c27781db034e 0x9542f685890822)) (q (w 0x14e485f417b8992 0x4e20f9c1f31346 0x7cc047413982fa 0x35c19b81c5051e) (w 0x98c27784c90376 0x1840bd841107ae 0x30ac1bf408f8bda 0x14fc2a18eb7052a))) (q (q (w 0x17a40cd84c90bda 0xa720bec2550b22 0x13a427785b7082e 0x13842e141f38bda) (w 0xdcc2734327881a 0x7cc14a828f064e 0x13ba0f9c5830bda 0x18540dd829d082e)) (q (w 0x7cc2d3817d01ae 0x5ec26482bf0bda 0x39fa0bec08f0b06 0x35c6fd8ec100be) (w 0xd3c69484e91fc2 0x126c2f68fe1174e 0x132415f8255093a 0x5f4675800b000a)))))) (q (q (q (q (q (w 0x23c2c1817b00c2 0x2e3472f834e83e7 0x6dc0fe8bf6853b 0x34a41bf43278336) (w 0x7cc14e832701ae 0xafc12a849b0b22 0x2c7f085830992 0x23c0be8ceb00fa)) (q (w 0x2fda047c17b00c2 0x23c85f417b83da 0xee464b406180c2 0x71c0f684dc811f) (w 0xe5c291417d8bda 0x35220f9c5ed0736 0x2cba14ec49b092a 0x28bc09043279eae))) (q (q (w 0x17b412787168243 0x74423985a6849f 0xdf21b9cf7715ce 0x241a78bd906ca) (w 0x14d40e38507057e 0x17b475480ed01aa 0x41821bfc49b053a 0x19d433886d9035a)) (q (w 0x9842c4439b8e9e 0x279401543b787ae 0x350c1e880630d3a 0xd3c59883650826) (w 0xedc1cd800906fe 0x1c5c0fe81e506e6 0x14d40e38061057e 0x17b475480ed01aa)))) (q (q (q (w 0x18dc24a80010936 0xdf2030c49d053a 0xd3c28484070822 0x14d40e382bf001e) (w 0x126c75480ed01aa 0xdce03085ed053a 0x14241b989c31661 0xafc030800f069e)) (q (w 0x3b406a8535038e 0x126c14e85ed1d52 0x18403990be80c3 0x3b406a8535038e) (w 0x17b414e849b1d52 0x126c24a8e0a80c3 0x17a1b9caff053b 0x3dd21bfc0050016))) (q (q (w 0x1c1203bc09500ee 0x4c4678439b8206 0x226463641318642 0x1d121e1c85510b2) (w 0x2c8c3cf43d18e3e 0x1fac154887687bb 0x3bfc3a243fb8f6a 0x126c51b44318e7e)) (q (w 0x12b624a90bd0907 0x12b4076c0ed0be1 0x126c030856f0996 0x9547e544ad8bda) (w 0x9542f344c980c2 0x1cc00044db80c2 0x17b424d84ad092a 0xedc24e860689bf))))) (q (q (q (q (w 0x2f946bb44e1895a 0x18da277cad309cf 0x4ca284c4ef00e6 0x17a4284819b0a7a) (w 0x60a099c2ef03ca 0x2f9a284c23103ae 0xc840f0837d86fa 0x26440ca81330a12)) (q (w 0x137c03b84e10bd2 0x95424a849d0bda 0x15bc03084cb057e 0x132425683b70936) (w 0x15fc2088413066e 0x234c54e407789b6 0x104c26d857f00ee 0x15ac14e4077895a))) (q (q (w 0x4ce0ee81e10bda 0x3b40a881e509cd 0xc841148ad30c6e 0x18426584950bda) (w 0x4cc264849b0ade 0x137c068801f004a 0x12b41db8077158a 0xdf42f440ed893a)) (q (w 0x18426582bf04aa 0x2420b849b0ade 0xedc56284df01a2 0x1dc07681df095a) (w 0x2ecc34d40ed893a 0x132c15f81510a6e 0xccc256849b0ade 0x162412a80610bd2)))) (q (q (q (w 0x1de03b80ed083a 0x12b424d85ed00e5 0x4ce798874481db 0xa7631b800109dd) (w 0xa7419081d90305 0x279c0a881e50d36 0x1034207849b0bda 0x101c2c484ad158a)) (q (w 0x422b833d093a 0x125426482bf01da 0x60c34d429d80ee 0xcf414e81d702a2) (w 0x1624076800108ae 0x1dc203840f081a 0x126c15f8495093a 0x35a03bc4c9095a))) (q (q (w 0x3240e340ed97da 0x132c256807701da 0x95424d856f00c2 0x1de04a813880c3) (w 0x17b466d848319e1 0x18477984950936 0x2b4c5a58d76812b 0x127424a8d7d0936)) (q (w 0xd0c5a181310193 0x8347f58043071a 0xbcc07d849b0bda 0x2da406440ed892a) (w 0x416d80ed0642 0x131c24a85ed012a 0x15f42f3825d1de6 0xbcc07d825500c2))))))) (q (q (q (q (q (q (w 0xdca04ac061097a 0x3260308ef30672 0x3a41cb80771df5 0xb5c2e08bd90866) (w 0x1de24a849d0bda 0xd429383970719 0x10340154035841e 0xd0c5448063081e)) (q (w 0x126c021838d031e 0x35f2015c2f3093a 0xde420e80990606 0xc842de8a890542) (w 0xac7238feb17b2 0x12f40e480771fae 0x3bcc26383390bda 0x9741308581048e))) (q (q (w 0x125400080950bce 0x954030857d0192 0x18477981f1093a 0xae0308ef3181a) (w 0x1b9a021c3f30b4d 0x431a030c7a71232 0xac24a90bd0056 0x15ac28d85a48057)) (q (w 0x2f3203bc5ed1dbe 0x2560d98b6b03ba 0x2ca414c81df10d1 0x6cc0cd83391e72) (w 0x37e428d8ffe8193 0xce42f681b31e46 0x28645e740ed8466 0x209441386e71056)))) (q (q (q (w 0x60e235882c8273 0x12546a183bb1b59 0x1254705802b101e 0x12546a1402b8936) (w 0x726015825518c2 0x95424d85e71bad 0x16646eb420f8392 0x724015849b041e)) (q (w 0x72424d8c148057 0xc243eb402b8056 0x280a0e4c9c70e0e 0x83e17181ad05f2) (w 0x8aa0c1c1831039 0x77406b4255919e 0xa764a38323064a 0xafe29184770a55))) (q (q (w 0x12dc291839301a9 0x173a181c4b50bda 0xa41d943739792 0x209a1bec6b10232) (w 0x2b439f43978d5e 0x312c4d643b38f66 0xd1c1a1833d0036 0x17443e643f38a0a)) (q (w 0xe0c6114407908a 0x251468683f107d6 0x39c59c84071716 0x3bca206c01b0b22) (w 0x103e271892704e6 0x134c208c9b30809 0x31cc7ce83530146 0x145428c8c3f002e))))) (q (q (q (q (w 0x34c43c780ab0972 0x13c459c82bb059a 0xf1c20684ff120e 0x140c00d8539081e) (w 0x26b44c48413956e 0x39c61a853914fe 0xd1c1a1801b0b22 0x105e00d8b3b081a)) (q (w 0x113c7a282d50a05 0x104c4d6441d868e 0x39c20683471fe6 0x2cec20b85390b22) (w 0x3ac73a44138036 0xd4c201868b11a2 0xea43c78c730146 0x12e428a85191e72))) (q (q (w 0xddc21e8f9d0da2 0x107405584130846 0x3fcc58a8539120e 0x16440738b3b082e) (w 0x10341a383450036 0xd1c59c8ad4868f 0x876173821c86ef 0x23fa173cb8106ed)) (q (w 0xb9c1a38d671672 0x164425e852085cf 0xd1e00d82e7217e 0xd0c61b8fd30839) (w 0x108c55f878e86ef 0xac7ce8ab70192 0xfc468640c98036 0x3244d78f450753)))) (q (q (q (w 0xddc5c587071fa6 0x39e447580ab0002 0x2e0424f87c70f92 0xd1c3e783530f86) (w 0x1f343e0802b1f3a 0xb9c85f85910a42 0x2e2c1d440c98036 0x23ac05583771e8a)) (q (w 0x2e0424f87c91cf2 0x1f04173802b1f3a 0x6c85f85910f9a 0x2e2c68643478f8e) (w 0x164437f87c88753 0xd1c639801b217e 0x399c35684d2868f 0x19544d6878f09e2))) (q (q (w 0x12641d684a71cf2 0xac7ce819d068e 0x148425e87cf0972 0x6c17390bf0b22) (w 0x39e424f8c88868f 0xac7ce80ab11d6 0xea2206c01b05ce 0x1f443e4840d089e)) (q (w 0x2adc4db83f1094e 0x1f1c7e983470a06 0x42fc2c887cd0f82 0x326064801b05ce) (w 0x40a450186270ebd 0x17b46e382d10c6e 0x2ac25e80c90ba2 0x148459d851b0f1e)))))) (q (q (q (q (q (w 0xd1e00d82e70b22 0x103c1e3868916e1 0x176c79c878f068e 0xfcc1bb88490156) (w 0x3e742328b8b1fa6 0x3242e888410056 0xb9c29084c70846 0x343400d859101ce)) (q (w 0xd1e00d859107e2 0x2ac2148b750ebd 0x21242078377078e 0x2cec30985391512) (w 0x21041a38989156e 0x3242e8802b1f3a 0x148425e84c701ce 0xd1e00d82e70b22))) (q (q (w 0x23f456682d30155 0x134c356866311ce 0x1c4c150835309e2 0x1c0c6398e79135a) (w 0x125c24c84a7090a 0x3e7425e8907068e 0x39c06485d10056 0x164429084c70972)) (q (w 0x103a064c01b05ce 0xb9e2c88989156e 0x26fa064c0c9217d 0x2c6c48d4347815a) (w 0x6b444943778b2a 0xfce1bb82be8753 0x6c0648fcb217d 0x2094725882a8193)))) (q (q (q (w 0x324133440d8772 0x6a447184d484cf 0x1c0088752881f 0x2b440614413801a) (w 0x1fa43f58f290f42 0x99a061cad30fde 0x3ce41e78bbb05ea 0x417c4c482e70a36)) (q (w 0xb9e23e85a90a72 0x67c1678adb0f29 0x120423e8485033a 0x107659d801a882f) (w 0x40439b4433841a 0xaa445941018f56 0x2a442198bd6887b 0x3ec3428b630efe))) (q (q (w 0x5140a180991006 0x11f424285ed064e 0x126439b84a70952 0x113e3fe8845092a) (w 0x3e44e9808b0c0d 0x1f1c15084578f2a 0x1c4c3f08fc50632 0x113c444865b0e6e)) (q (w 0x12a423e83bd1092 0x121424b881d094e 0x9e4078444f8932 0x121462d446b81ee) (w 0x1e5447b89fc8907 0x12b60d08433040e 0x132631181dd0f29 0xbca265cde90c0d))))) (q (q (q (q (w 0x4143838a0d0122 0x136e0ee80fb0206 0x8ee179823b05dd 0x2a5a26fc6cd1e8d) (w 0x1584122403f807e 0x9020cfc19f0346 0x3f143e0804b0be2 0x90619c83350fb6)) (q (w 0xa8417e84571b11 0x222432d8319062e 0x129c254847d198e 0x13424c844f090a) (w 0x134a122c04d14de 0x12e427887e91e52 0x17c433486a716a6 0x125c66386191796))) (q (q (w 0xbf64a28481092a 0x3e43ca827d0c25 0x222432d83190542 0x90412282fd198e) (w 0x12a4240847d092e 0x67c242844f094e 0x115c5b042418bda 0x11aa122c3190542)) (q (w 0x51425684c90132 0x11f4444801b0906 0x67c24c84a70952 0x912241c4850bda) (w 0x90438484830cb6 0x113c25384a908fa 0xb62120c4850932 0x9cc1488d9d0e92)))) (q (q (q (w 0x330a122c4cb03ba 0x91423590050122 0x90473c845703ba 0x121424c85ed033e) (w 0x67e25384a908fa 0x11ac4e989d105e1 0x287c394424181e2 0x26426582470522)) (q (w 0x115c150872d0482 0x129c254847d1cf2 0x6a120c4850932 0x22c1ec82458b0e) (w 0x3e43ca827d13a6 0x121425384a908fa 0x7b40d3408b892a 0x17b4114822703b2))) (q (q (w 0x149a148c94f04f2 0x11ae2f6821903ca 0x18ec23585e10489 0xc9e24283270c36) (w 0x2a5c19382910c6d 0x9e404b80790016 0x25e23e8485092e 0x1c243ee82fd14dd)) (q (w 0x273413cc7db0fce 0x137c04b80f10132 0x11f424b808b0542 0x121422784a70952) (w 0x9e2045c241033e 0x1c1204bc497090a 0x2b407d801b16c6 0x331c0a281430e22)))))))) (q (q (q (q (q (q (q (w 0x25c5e9865b1112 0x129c22b8485092a 0x1264242847d0952 0x22e22782410116) (w 0x25e15c82c3038d 0x1e5413e89d30489 0x22c1bf83d901f2 0x11f425484a7092e)) (q (w 0x3e624a8499090a 0xa4c04b8feb0449 0x36402f803d01f2 0xdfc01f9005003e) (w 0x125c2f6808b00c6 0x12a423e8485092a 0x1c1a01fc499094e 0x358a02fc103020a))) (q (q (w 0x6940d185a30b9a 0x2e4c64b4063892a 0x71c0268325077a 0x105c7e684970cd2) (w 0x4012045c03f0952 0xc400886a301b2 0x17944d185a0812f 0x14341928a39041a)) (q (w 0xc8c1698097136a 0x121424a84990116 0x105c7e684a708fa 0x1f1a045c4a9007e) (w 0x211202fcf5100be 0x12a420b808b00c6 0xb3c15f4063807e 0xcd406c83f901e6)))) (q (q (q (w 0x18c19c80090026 0x12a424284990bda 0xfc0188fcd094e 0x10cc333403f892a) (w 0x18e01881a1064a 0x3674045ca8b0ccd 0x2c0c73940978062 0xc8c139827b0036)) (q (w 0x2d9204bc737012e 0xf1c2e880ab0d7e 0x136c00d85871606 0xfc0318097016e) (w 0x69424c8485094e 0xb2c13d8273064a 0xc424a84a90646 0xf1c586861681e7))) (q (q (w 0xc405b85871606 0xbc407d857481f3 0x3e442581010f8e 0x1c4c3d5884d0dd6) (w 0xb2c139827b01e6 0x56405b83230542 0xfc03180970062 0x125424284a9094e)) (q (w 0x22c4d740978932 0x18c04b80310b46 0x125425484a7007e 0x3cc439f40638036) (w 0x120423e85f716a6 0x1cc42fd87450856 0x1cd401f86d70e5a 0x22e24c8063092a))))) (q (q (q (q (w 0x1cd421580690805 0x25e39481590dae 0x25a079c50b1359 0x39e416f8b531d02) (w 0x174c07987450116 0x1cc42b7803f094e 0x392424b84950e6a 0xd4108408b8932)) (q (w 0x14e45e281f11726 0x39e401ac4970bda 0x168c04589af0932 0x26ba045c4950036) (w 0x6c24a85a3006a 0x25e27f8944806b 0x1da40f68a970a4d 0xb742be829b15da))) (q (q (w 0x12f429c8b3b0bca 0x99c23680aa81e7 0x3cc2c581590282 0x17b429c83030bca) (w 0x18c25384a9092e 0x6c2d189af007e 0xd402f84951f3a 0xd624c84850116)) (q (w 0x17b429c80f30605 0x26bc25484970932 0x262456984950b46 0xfc00d84a70542) (w 0x2ada01ac03500c6 0x1fc54e40f38b22 0x3e67ca81bb07b2 0x132c30384bd0b75)))) (q (q (q (w 0x125c24c85e10606 0x25425384a9090a 0x572080c0350036 0x2540808f9501f2) (w 0xd400d847d092a 0x1d646e38b1281f3 0x17945a983d90a36 0x17b407386d10b0e)) (q (w 0xd400d847d092a 0x241c2158d588203 0xc0c25e82670156 0x3e47ce81010bc2) (w 0x125401f84a9092e 0x134253801b0116 0x272207cc035101e 0x6c2f68b530376))) (q (q (w 0x2845be4101806a 0x99c05589070856 0x9747ce805f0202 0xfc24c849501f2) (w 0x13400d808b090a 0x40a207cc035101e 0x185c444865b209a 0x12640ac808b090a)) (q (w 0x125407c8063007e 0x129c00d803501e6 0x260418c8dc28203 0x1ee2082c6610856) (w 0x2dc08287ef144a 0x12f4615415d8cc2 0x12542d185ed16a6 0x203c253801b01e6)))))) (q (q (q (q (q (w 0xc64061419f806a 0x57407d8ca10c6e 0x2b4c05b866114be 0x564080819f0c7e) (w 0x3cc407804d01f2 0x125c00d808b006a 0x126403184a7092a 0x16643804035807e)) (q (w 0x22e01a84950036 0x25e413381050155 0x2b4c73c805f0c2e 0x2d92061cf9d02b2) (w 0x17c13380ab0856 0x94c2c383c71cf2 0x31ca07cc5991f3a 0x28fa061c0f90186))) (q (q (w 0x39c5a980c305ce 0x125424b84990b32 0x18c01f84a7090a 0xd600d808b006a) (w 0x2ae201fc56f0035 0x18e423884d06a6 0x17a429883ff0099 0xc4333408b806a)) (q (w 0x14c45a485f68187 0x1bac15387e081f3 0x41607985028203 0x5764af81ab11f1) (w 0x257c0cfc1050035 0x179a0d2c03517de 0x1c0a0d5c0350b72 0xd44af859101ce)))) (q (q (q (w 0x6960d281ab0036 0x2b4401839b0285 0x8a0d5c0b7028a 0x1012108c3a108be) (w 0x239c4b082419876 0x1faa13cc6830cfa 0xd42f485311442 0x14f411c8ee484fb)) (q (w 0x125c2f6804d0fea 0x5742cb85e912be 0x22c00d85e70b32 0x5cc0614291806a) (w 0x16640ae81a51326 0xd4045801b0bce 0xbbc2be8c9c8187 0xc481b8c7c8527))) (q (q (w 0x18dc14981e51b36 0xa440618aa90916 0x125c2f68031016e 0x22c00d85e7092a) (w 0x2d8a061c499006a 0x3db415083d1054a 0x1d141b387410e7e 0x97426588d48523)) (q (w 0xa4c7c181aa8527 0xa4e24c84950522 0x1ed480c84610045 0xa961a9884907f6) (w 0x2c3c27980ad0f71 0x822152c2a511e6 0x3f445b84e90052 0x23cc58784f10766))))) (q (q (q (q (w 0x2d7c3da42098bda 0x1264152820907f6 0xa4424a80b7009a 0x18dc149851b092a) (w 0x14c40f281fb03ee 0x16640ae80c304fa 0x17a429685e70932 0xd404581a50036)) (q (w 0x9745dc8b628413 0x146c31b82930412 0x12540f281fb03ee 0x16640ae852d034a) (w 0x9f4045801b0bce 0xd42f485310186 0xbbc2be81508187 0x22c24b80c302a3))) (q (q (w 0x22e00d80350bce 0xd6045803517d9 0x22e3a2842b0dad 0x21c1ac86290c15) (w 0x183c06e83e304d2 0x5145bb861900e2 0x27c39280190856 0x9ec2f34019855a)) (q (w 0xbcc12b8a3880e3 0xd241ba408785e2 0x57625e8f2a8187 0xac1e984350835) (w 0x39a42bc8ba6834b 0x153c25e802b06c6 0x1eb455387388413 0x17b426e800084d3)))) (q (q (q (w 0xa4601a84ae84fb 0x29f2149c6690fd5 0x153c6e042a59932 0xb9e23184888597) (w 0xa4a17ec9091915 0x17c2149c4f109e6 0xc0e2a38531170e 0x395a193c02b0035)) (q (w 0x2c0c65980d7063e 0x29fc2ed43598b22 0xd9e2c88c371312 0xdd66518e69069d) (w 0xdfe0188497014d 0x6a1cdc0312051 0x18dc1bf83b386d2 0x164464437f8736))) (q (q (w 0xe6c3ab837f07c7 0x7c505437f8062 0xfe64e686568737 0xdb41ffc2cb0035) (w 0x3dc400d4417838a 0x111c15d80070867 0x3dc40d3443588e6 0x6c2398f070576)) (q (w 0x4ca0c8c191086a 0x146c2b38147161e 0x23dc5e0863703ca 0x17b416e88d50132) (w 0x27fc002825d1f76 0xc400081911502 0x1c643cb41339e0e 0x9740e58fbb0266))))))) (q (q (q (q (q (q (w 0xf8c20b80211e0e 0xdfc1d9849f092e 0xd82099c003000a 0x144428685690a32) (w 0x2a040f089ff1f76 0x84783825d0266 0x420b81910036 0xecc2f6849707c6)) (q (w 0x324099c0050062 0x64624d8354828f 0x23bc0004147828e 0x99c15082b30156) (w 0x36ac0008fee8397 0xdfc24b854b028e 0x2a3a0f0c003000a 0x104a1b0cff104a6))) (q (q (w 0x14c4407836103c2 0x42fc20382670396 0x125c015813306fe 0x14001801b1672) (w 0x78615987888397 0x325c5c083c52179 0xda41ed41cb8396 0x126c06784bb0c82)) (q (w 0x72e00281cb0266 0x2b147dd808316c5 0x415c2dd436184ba 0xd8425e825d00f6) (w 0x23ac3a2407b8056 0x172437d437f909a 0x1d2a1f1c6eb07b7 0x1ec5b14417981e)))) (q (q (q (w 0xac1b090c906d2 0x6c0e5836904ba 0x3fdc2cc84fa80f7 0x7b414f81b30022) (w 0x1ec85f825f131e 0x2e040fa85ee84bb 0x1ec06481cb152a 0x7f40cd81a10aa2)) (q (w 0x6c03d825f04ba 0x7d603d81cb0ea6 0x166412ec8d50021 0x1ec85f8539131e) (w 0x1c4008436984be 0x263c14f829b03b2 0x42fc2a885270a72 0x1ec0fa875304be))) (q (q (w 0x1a6421f44358396 0x6a485e84d50d56 0x241c133829f1702 0x3e7421a846500f6) (w 0x13cc1b4858707ae 0x15442938531192e 0x241c25c90bf04ce 0x7d43a9825f097a)) (q (w 0x1bda1b4c07b0396 0x19440158f9d145a 0xa6c5c082a1217a 0x42fc13381cb08ca) (w 0x97c28c84bd00f6 0x1ec2f490be886b 0x1d4c1b48519086a 0x9721b4c07b0396))))) (q (q (q (q (w 0xda42928ff70a72 0x97c4c78551217e 0x72c03d81f50ea6 0x6ec28741f58036) (w 0x2f3c0f0890709e2 0x47ce80ab1782 0x6c06484970056 0xc403d902904ce)) (q (w 0x14c464b889703c3 0x3fdc1ef8523057e 0x154400d807b217e 0x1a9212ec1f50716) (w 0x14b42988c9711ba 0x99c1d7803d0a4e 0x241c1c58551217e 0x97425e84b903ea))) (q (q (w 0xfe201ec07b0036 0x2ac05082b311d6 0x127c73c839f0002 0xac7ce8497217a) (w 0x244a1b4c2670036 0x94c279829b0542 0x14b4298800d192e 0x7e41138527041a)) (q (w 0x109c1b480531602 0x125c01590bd1f3a 0x97425e8907007a 0x101c85f85510716) (w 0x7d400d82672052 0x103a006c07b0062 0x7e41ef822b0972 0xf6279855100a6)))) (q (q (q (w 0x7d63e382e51585 0x178447584170f22 0x2cc2c380ab0b16 0xf43a9807d00fe) (w 0x99c00681cb0a5a 0xac7ce8e79217e 0x125c85e83690036 0xc403d9029093e)) (q (w 0x105c45581f4807b 0x2ac2c582b311d6 0x33a403f80b30b0e 0x6c01890290ea6) (w 0x1f61338f9d217a 0x1f40fac38b18f1 0x340e5803d11b6 0x39e400d802b0aa2))) (q (q (w 0x40a424f849706d2 0x7d201ec03100f6 0x166400841f58aa2 0x1fc2c4858701da) (w 0x236c0fa875319d2 0xf464b8ddb0a62 0x340e5890706d2 0x6c85f84072052)) (q (w 0x46018807b0aa2 0x3d5457e80911fb9 0x1f201ecff9097a 0x72c46d8b9b0716) (w 0x39e40158551001a 0x6c008849f092e 0x2d1c7e0407d80f6 0x14e44d781e10366)))))) (q (q (q (q (q (w 0x3fe401e8c9700fa 0x101c0158011097a 0x154400d807b217e 0x157453284048023) (w 0x13c47ce8583078e 0x143c68383511bf6 0x104c0dd82cb1392 0x3404c84bd1ff2)) (q (w 0x14b42a8801b080e 0x42fc2988c970a72 0x2e0485e403d80f6 0x72c01e807d8ca2) (w 0xf6008807b04ce 0x99c0e5801100f9 0x1544593401180f6 0x1d4c6748eb880fb))) (q (q (w 0x4425e8b9b0716 0x6c2a8803d11b6 0x36006807b0396 0x4600180531fa9) (w 0x1a3c4b386630629 0x1ee01a84b4807b 0x382a076c02b0bdd 0x3bcc06041b3917a)) (q (w 0x141c12540c1834e 0x7862ab894a8397 0x12fa0fac2531f75 0x8d467b823f1966) (w 0x8fe0fb85530c6a 0x1eb43768a1d10b1 0x97602980148497 0x7dc2a98f1f1ca9)))) (q (q (q (w 0xd4c21384028597 0x2fcc14b8e2285cb 0xa5e01881f70096 0x1ac218ac3910a5d) (w 0xa2a1b4c025003e 0x10ac1284391855a 0x496092814284a3 0x14aa1d7c2c70535)) (q (w 0x89e2f68227074a 0x16921fcc1751cd9 0x1e5c6d144078ac6 0xcc609822f1e4a) (w 0x70411280310fce 0x9546d240338aae 0x70412d87db0aae 0xc40fb80330fd6))) (q (q (w 0xc481481f705de 0x3f92019c0310f06 0x2e0437342258a9e 0x14cc1b9425b877a) (w 0x96c37a85470696 0x1b9453c8439092a 0x125458a43738de2 0xfac2c3437386e6)) (q (w 0x1cec71043eb87ee 0x3882207d0790dea 0x1bd424a841f06d6 0x46436c837320f2) (w 0x31400d44138176 0x404436c40c586e6 0x12542098161018a 0x255205dc0bb06e6))))) (q (q (q (q (w 0x86c31c82f70bfa 0x31636e86f3035a 0x3882028c0511c41 0x41e437a80c514e2) (w 0x3141c58e20818b 0x2640fd90790dea 0x46c02881611b72 0x103c36d80bb0006)) (q (w 0x2ac83c86f5092a 0x3f2c04b89ac80a3 0x2ee1b984ae812f 0x1d4400b817714f5) (w 0x1bc41f18481090a 0x125405d80510dca 0x2ee0e0844680a3 0x31683c825b0de9))) (q (q (w 0x14c45da8aa308a9 0x5de698801a82c3 0x7641768b3f0579 0x16c211ec94f047a) (w 0x414430c84d1115e 0x162c398813f1382 0x243458181491012 0xa8411e82ed0452)) (q (w 0x298c40a8333064a 0xcdc2718009001e 0x1b9405180130672 0x2dc19085d31306) (w 0x3ec0188f010f4a 0x371c65980d684b7 0x364470442f785de 0xbc412387250e62)))) (q (q (q (w 0xbdc11e825b0452 0x253c2e989830dca 0x4c19283210542 0x8f678080310f4a) (w 0x3ec1238aa70e61 0x27c408f82ef02d2 0x1e94150819b03d2 0x1244460425b8062)) (q (w 0x1fd4406858b06a6 0x153405180e71012 0x1b9453185570ab2 0x205412d8983047a) (w 0x3c00987a509c6 0x3c0419c8009066e 0xc405b8321064a 0x32ca11ec94f0ba6))) (q (q (w 0x8c411682bd03ee 0xcd4025422d847a 0xdf44ae423d8672 0x2a5c0a4814b073e) (w 0x154c517804b052e 0x139212dc5e71942 0x7dc2a982550442 0x128214bc4bf047a)) (q (w 0x328408d8c6f006a 0x1ac40a4866e85ef 0xa5c17b818d0386 0x8f412d84bf0a32) (w 0x7dc09482ef1986 0x8b42f285e71942 0x3a2c11882bd1c46 0x2aaa0a4c231057a))))))))) (q (q (q (q (q (q (q (q (w 0x524190803103ee 0x7a42174149845a 0x526018822d0292 0x10ba116c68d04c9) (w 0x3a5212dc03103e2 0xc448e82070b22 0xc943a48666852f 0xbde0d080310646)) (q (w 0x17a47e58cc51d29 0x30a21b9c19b0062 0xbdc1b981291df6 0x52414b82f305de) (w 0x3c1fc437d84b6 0x28e42428cc3023a 0x253c0ba8087128e 0x22401a825b0342))) (q (q (w 0x25344f88d168113 0x226018808906fa 0x12d46df8c3d0a51 0x83417785e50afa) (w 0x251c1928a3905ee 0x253c01a808902da 0x2422044c25b0342 0x1144246833f1426)) (q (w 0xbbc2f28c350b2e 0x28e4169820d13a2 0xc8c1928e1b010e 0x253c0b48821128e) (w 0x524000825b0342 0x2a9c3a240878112 0xc9613486f70f72 0x3b8c4668fcf0d95)))) (q (q (q (w 0xc9421384650b5e 0x91c606432584d2 0x21c04480b7064a 0xc9601882d30542) (w 0x119437b8d810f59 0xbc410582470bd2 0x2dc19280fb05e6 0xc415080870112)) (q (w 0x239c0a188cc864b 0x3ec134843f0d3a 0x2474232824705e6 0x162c2f38c1d1606) (w 0x22412d80b7064a 0x9a615080870062 0x1d12023c0470289 0xb4c13487b9021e))) (q (q (w 0xc431b80b70542 0x2162087c0870292 0x155409842698a76 0x1eb4056828d1a9a) (w 0x17f434a8269087e 0x50c01886191112 0x11942f78ccb0c6e 0xbcc2f48b3b01f6)) (q (w 0x345c1238207041a 0x21c087898d0642 0x52401880b70002 0x14a2043c08904b6) (w 0x165c2be848d0726 0x8341b985e50252 0x2240a483211a2e 0xa5c17782f305ee))))) (q (q (q (q (w 0xb6a044c25b010e 0x2240cd81a11fa6 0x21e018825b010e 0xe54698851b06b1) (w 0x2534043894f1676 0x4ba087c01b0113 0xab437941298062 0x276c0238f67035a)) (q (w 0x1d14367873e808f 0x4be36b87290e82 0x1e2a023c031008e 0x27a42d5855d0b16) (w 0x13cc30c861b115e 0x1ee43da87b3028a 0x5640978047126a 0x4a40b680478c6e))) (q (q (w 0xc40878149016e 0x4be2fe89aa8253 0x514260861903ca 0xd459c4131835a) (w 0x2c0c00d41298252 0xc8c333827b04e6 0x11a103c10f0062 0xc405b810f0292)) (q (w 0x2154279824a808f 0x92e42c8d4d10a6 0xe5a12dc8eb0f55 0x127c1aa42698772) (w 0x1ed2023c047052f 0x382a17bc6f50146 0x9d2023c129008e 0xeec37382758a96)))) (q (q (q (w 0xc40ac8047064b 0xeec13a87a6867f 0xcfc051803106b3 0xc40ac80b7008e) (w 0xcfc52e87ac867f 0xcfe0948031016e 0x207c13a81310e71 0x192c346840306a6)) (q (w 0x1eb437682ad0516 0x18dc42c8d4d10a6 0x4a40878bc1008e 0xcfc0a48031016e) (w 0x2a0c156888e86e7 0x32aa1bec1ad0262 0xdf439f88710032 0x18dc04381790246))) (q (q (w 0x43c5e08207008e 0x52401880b70252 0xab40e74019867e 0xab4541417990e2) (w 0x239c32689190516 0x6b41a984030d1e 0x18dc043801902f2 0x4a40878bc1008e)) (q (w 0xcfc0a48031016e 0x9d4415401986e6 0xf244154179855a 0x254c34c86c504ea) (w 0xeec0bc828b0c96 0x2f040238637035a 0xcfc0a48129021e 0x412a087c01906e6)))))) (q (q (q (q (q (w 0x11c00c810f04ea 0xc941b9401986e6 0x1b5a087c0470032 0x64379810f0262) (w 0x6619f81490c6e 0x1b74087c25b0e51 0x640188373016e 0x11c1b9801906b2)) (q (w 0x2d6c00d40198062 0x4a601a8b14808f 0xc840eb81df0a1d 0xaf458a84bd0c2a) (w 0x64043801b16b6 0xc8c5c485ee8033 0x640a48087125a 0x35340568f8082f3))) (q (q (w 0xf145ed41cf8f5a 0x50c30d863b0436 0x18dc0188ccb039e 0x73c2aa8e0a839f) (w 0x5a40ba8031016e 0x524191817901f6 0x151c0438019125a 0x40dc3da417982f2)) (q (w 0x79431b8031078a 0x40dc3d641cf85e6 0x18dc0188ccb039e 0x184a0e7c2f303ca) (w 0xbc40e7848f04ee 0x5d40b4817905e6 0x6449683210646 0x2dc4a78149010e)))) (q (q (q (w 0x27c06240878062 0x1334319414982b2 0x73e2c4801a82f3 0x66c68b8c551369) (w 0x81e4a680310342 0x96e1e384b9039d 0x202215ec0350bdd 0x8c39740fd81fa)) (q (w 0x6a011c32b065e 0x194c1854323975e 0x8e479a430b8c42 0xc96493801a8473) (w 0x1b02197c39515e5 0x11dc2b4433f82ea 0x1a84669801486b3 0x2394781801486e7))) (q (q (w 0x4bc30c40158ab2 0x3b5c24f8a1a825f 0x33221bec7451b22 0x15646618b730442) (w 0xf161798029102a 0x2f624f812f0179 0x2f41b983c515c5 0x343dc81a90442)) (q (w 0xbcc6618b7301f6 0x8aa05ec8150ab2 0x330c05e8dd104ba 0x313c00d40bd8ab2) (w 0x2b424d883c825f 0x5666180bd002a 0xbcc00a83850f71 0x330c2ac82f306fa))))) (q (q (q (q (w 0x2f6539822a802b 0x3062ce902d0181 0x1f82110c0351ad9 0x346da425d957e) (w 0x4121b9c2210fc6 0x17443f887bd1742 0x2c425087e10b92 0x109c21487ef0dc2)) (q (w 0x8843f187e70846 0x1e8412e802b0fbe 0x1cb411087e306e6 0x41601587df0e12) (w 0x1c4a110c0351af9 0x222c082425d8b92 0xac05b82210f56 0x3284098863686e7))) (q (q (w 0xdcc07d82b7108e 0xc242e487ab1006 0x9740158221020a 0x186c33f821084bb) (w 0x213c3dd8eaf0ef2 0xd424b825d0e46 0x34f401580b70442 0x23da108c497006a)) (q (w 0x3a9a12ec21103ee 0x2d8c1e0825d063a 0x84601a90bf0422 0xd408281c91929) (w 0x84425e836100be 0x88a0e4c2210056 0x28cc47080d50ac6 0x6641a2834903f2)))) (q (q (q (w 0x6d413b82590da2 0x6dc25e85ed1d52 0x6d601582251d32 0x74a112c1ed049d) (w 0x12f42f68ea9142e 0x93e01a90be83a7 0x30cc53384fd135d 0x2fda12ec4bd0056)) (q (w 0xac0c381ab05f6 0x125c0718637097a 0x88410881c9049e 0x16442908fca830f) (w 0xd9c00082d68393 0x179410685431b2e 0xce42f68ef30bce 0xd40158089098e))) (q (q (w 0x125c0f881508057 0x18e031882e8113 0x20fc43f8eaf1571 0x18e17180630b92) (w 0x5465cb859b0705 0x1b9a108c9a30035 0x33662080cd0146 0x6a15bc4bd06ed)) (q (w 0x95c00d425384a6 0x96612c801a84af 0x6a17dc5950035 0x161400d43098b32) (w 0xdf62c1801a86e7 0x6a1e0c4bd0035 0x15f400d43c59212 0xfe62c0801a8793))))))) (q (q (q (q (q (q (w 0x6a207c5910035 0xf4c00d44138b2e 0xf561ea801a87a7 0x6a1ebc3d70035) (w 0x164c00d44178afe 0x986130801a885f 0x6a12fc25f0035 0x2c9400d4435958a)) (q (w 0x115654e801a889f 0x6a22bcb2d0035 0x2c2400d4463972e 0x11b65ce801a88d7) (w 0x6a23ec8b70035 0x25a400d448196ba 0x12264f5801a8907 0x6a245cb9b0035))) (q (q (w 0x2ffc00d448f8da2 0x12a6635801a8923 0x6a256cc9f0035 0x2dbc00d44b59236) (w 0x12f665f801a8977 0x6a25fccb90035 0x3b8400d44c19cd2 0x132e74b801a8993)) (q (w 0x6a222c4450035 0x3c1c00d44db983e 0x1386573801a89bf 0x6a272cb9f0035) (w 0x3e5400d44e79f22 0x13be6f3801a89d3 0x6a27dcc190035 0x3dbc00d44fd99d6)))) (q (q (q (w 0x14267e5801a8a07 0x6a286c9890035 0xe5400d45119f76 0x148e647801a872b) (w 0x6a292ce710035 0xa0c00d4285850a 0x14a64b7801a8507 0x6a1c1c3830035)) (q (w 0x3cac00d452b9d4e 0x5e00b801a8a5f 0x6a29dc76b0035 0x10400d44f789ee) (w 0x47e08f801a8083 0x6a29eca990035 0x2eec00d45439fc2 0xc7e18f801a8abf))) (q (q (w 0x6a2b0ca9f0035 0x417c00d4567935e 0x138e271801a8adf 0x6a073c0e70035) (w 0x30cc00d43ad875a 0x38e071801a8aeb 0x6a287c50f0035 0x2d8c00d4579930a)) (q (w 0x1486290801a8af7 0x6a1d8c3b10035 0xc7400d41d183a2 0xd6e1ad801a863b) (w 0x6a010c0210035 0x5ec00d457d9886 0x3e607c801a82f7 0x6a2bfcc610035))))) (q (q (q (q (w 0x3cc00d437786ee 0xede1db801a81e7 0x6a04ac0950035 0x3b400d43f387e6) (w 0x826104801a81db 0x6a1b3c3670035 0x57400d41f583ea 0xdd61ba801a82bb)) (q (w 0x6a17ec2fd0035 0xd8400d41a5834a 0x160675a801a86c3 0x6a1f5c3eb0035) (w 0x318c00d4097812e 0xcbe197801a8b07 0x6a060c0c10035 0x41400d40b18162))) (q (q (w 0x6d60da801a820b 0x6a0e9c1d30035 0x61c00d425d84ba 0x7260e4801a830f) (w 0x6a015c02b0035 0x54400d40898112 0x6e15b801a82a3 0xade3c782a904cd)) (q (w 0x7322c2c5531be5 0x154c001804f03f2 0x1bd41dc86ec809f 0x7e644e8840839b) (w 0xa920eac1d50ab9 0x12643d287b10896 0x50e0868142854b 0x1482225c0870f75)))) (q (q (q (w 0x121417c45878782 0x172440287ba890b 0x1e8456988b10f6a 0x1ecc3dc87a50f62) (w 0x16262118bbf0692 0x2da242c4850f55 0x3f2421b87291ab2 0x1ca221bc4230f4e)) (q (w 0x108c53e80b71956 0x162453c80b706a6 0x12143d586dd086e 0x2c543d987a50f62) (w 0xbe221bcb810f4e 0x1eac21b8589806a 0x16460b3896a886f 0x3f6c2c882a5086d))) (q (q (w 0x1e943d8849902ce 0x1e8415089cc82cf 0xbec2bc81591f62 0x75c0608c51089a) (w 0x15242ce84ed0ad6 0xd441a987b320aa 0x2dc2ad87290f62 0x10e400b84ae854b)) (q (w 0x14143544495892a 0x15264198c9b0396 0x1eac17c80351f8d 0x1ed45c08c828af3) (w 0x164e1658bd08b23 0x31422c4c5890965 0x16f40e5853505f6 0x112428285ed1a5a)))))) (q (q (q (q (q (w 0x1eac2c48c991fb6 0x11262c887b10f4a 0x112421b8485096d 0x5c52844498af2) (w 0x11240b881730f42 0x12160b387291702 0x12145bd8bf10e51 0x1e840b3843715a6)) (q (w 0x10de224817102e6 0xe84202845f0f55 0x186430d89610cfe 0xa9405b8159028a) (w 0x59c39487a7092a 0x59e21b844902e2 0x152421c80c314fd 0x10dc0b384970a96))) (q (q (w 0x11240b987a50f62 0xf0416540c38b22 0x5ce29f841c82cf 0x151c21e82ef2051) (w 0x17441518624854b 0x198c18b903f0632 0x159427884d50d5a 0x1fbc42688711ece)) (q (w 0xf2415288650eee 0x18dc7aa82110972 0x151c7ee822f0122 0x66c0d082810ba6) (w 0x5cc09181ff0346 0x81c29f85e50b16 0xb6c0ba856c82e7 0x66c0d085e91a2e)))) (q (q (q (w 0x26d411b894d0a7e 0x1f1455f872a840f 0x2dc38387c70f92 0xa0410342378502) (w 0x7a426e420782e6 0x184a151c19b0a9a 0x3b8c323848d0826 0xeb428442a582e6)) (q (w 0xeb62a388b285b7 0xa041339029056e 0x17942c582df040e 0x28b445944378a7e) (w 0x1f541ee87bd0a8e 0xaa41d6443d8a7e 0x12e446585ac875b 0x6b42a38ddd0526))) (q (q (w 0x162c1d682938fd2 0x376c31b843d0bca 0x10dc771894514ae 0xa9416d81a30a7e) (w 0x49221bc2070502 0x1a1c6df83d10206 0xeb43f08709086e 0x17942c5846502e6)) (q (w 0xb6c0d18ee3128a 0x14fc1408207054a 0x1fbc4d28870824b 0x295c6ed8637024a) (w 0xb6c29f81a3128a 0x2bac10382a51dc6 0x14fc57541258a7e 0x1fbc1499028854b))))) (q (q (q (q (w 0x295c6ed86370b16 0x17a42f282a5128a 0x81c29f841d0346 0xc644c38f548527) (w 0x24427888711ece 0x151c71c86691166 0x14fc0d1819b0342 0x376c31b858b0526)) (q (w 0x1794152894514ae 0x14fc20e81a30bd2 0x1c6c42642938502 0xb6e14082a908e2) (w 0x1fbc2e882ab0615 0xb6c3f287550fc2 0x9b43438dbf07a2 0x295c6ed86370526))) (q (q (w 0xa042e982a5128a 0x81c0b981ff0346 0x14fc09285e9083a 0x494323848c824b) (w 0x5cc2f485e507ee 0xd5400b41258a7e 0x342467d4173864e 0xdca0d1c003001e)) (q (w 0x73a0ffc2ed0a36 0x127c394407980f2 0xcf428980fc840f 0x40bc42040fd8bda) (w 0x70c11542938932 0x1db422842a580aa 0xb6e68d881e8557 0x2c7a019c0a70065)))) (q (q (q (w 0x8f478040a78aae 0xc2e393900a85db 0x1724435817312bd 0x1334263848f108a) (w 0x3a2443f433d869a 0x154424b839a869b 0xeb6006807f01b2 0xda428e85e3217d)) (q (w 0xeb41cd80011ba2 0x9403285510756 0x3406c801f004e 0x1fc1ec83ed1b96) (w 0x126c39d89ba803f 0x7c20a80bf0aa2 0x2fe6a689da80cb 0x1fc03288b501a1))) (q (q (w 0x154400f840b001a 0x19624f864e803f 0x21cc3f88d110df5 0xa5c00f407f8f76) (w 0x36619e834e803f 0x22e214bc33d1289 0xcf4482434f867a 0xeb619e8a788737)) (q (w 0x118a1f6c33d14fd 0xcf400343f7867a 0x102e19e8c4a800f 0x32b220ac33d17bd) (w 0xcf42544437867a 0x35e19e80d6887b 0x362a224c33d1879 0xcf477a4451867a)))))))) (q (q (q (q (q (q (w 0x11c619e8f0888c7 0x188a242c33d0efd 0xcf463a44a9867a 0xad619e82b4898f) (w 0x2e8a08fc33d023d 0xcf45a144cd867a 0x152619e8c988a7f 0x18b22a5c33d0acd)) (q (w 0xcf4419454d867a 0x15b619e8c5c8acf 0x80a048c33d0121 0xcf40d34203867a) (w 0x67e19e819e834f 0xa7213fc33d04fd 0xcf41b3429d867a 0xdd619e837486cf))) (q (q (w 0x199211fc33d047d 0xcf404b4579867a 0x97619e825c812f 0x3020a8c33d02a1) (w 0xcf40d140c1867a 0xcf605183908347 0xe466be80871cf1 0x68415d8471088d)) (q (w 0x1fdc0568e008b13 0x2b47be90268b23 0x235c00f85f88b2b 0x126c2ca87f68b2f) (w 0x126c1dd87f28937 0x17243fd449b8ffe 0xd42ccc8170b2b 0x143a24dcb570936)))) (q (q (q (w 0x97415a8107820e 0x126c3978b570aea 0x1cbc03383c114ce 0x17443fd40678936) (w 0x19e033849b8f7e 0x9d63fb82750045 0x134c27886690b31 0xcb41d0867d0d4e)) (q (w 0x9d43f9832b0662 0x33d213ac067100e 0xe843f9459b864e 0x9d62cd82748b3f) (w 0x180c177821d0f7d 0x1ab43268287048e 0x6b4195833109b2 0x19c40382750f0a))) (q (q (w 0x136435686031ee6 0xcac13a8785035a 0x87603388070662 0x201c198832b1129) (w 0xa042c6427580ce 0x16360fb854700ce 0xca42cdc4150b85 0x17022d0c1f71b9e)) (q (w 0x168428280d9085e 0xa9c40986e3082a 0x163411a87d90552 0x1e140fb85059b9e) (w 0x874150832904ea 0x204c2cd86e284eb 0x14cc3ec82a9054e 0xca42b58565046a))))) (q (q (q (q (w 0x14ce10e82a10a8e 0x3ecc2b2c3bb0ffd 0xa9c56e88130dc6 0x6c43ec8ef30552) (w 0x101c11782350466 0x19c15082810b4a 0x6c610e853303ee 0x1fcc0d888950f09)) (q (w 0x201c198832b04ea 0xcc4670427580ce 0x201c203c7850656 0x10bc06c406780ce) (w 0x6c428287f28a67 0xca413a81e500ce 0x19e24d821d0542 0x6c6198832b1451))) (q (q (w 0xe842c885970fe5 0x259c33d832d0656 0x87644281b1100e 0x101c40383950b31) (w 0xcac4538ab884eb 0xaa4033880b0662 0x7ec3178a968663 0x122c04285eb0e5e)) (q (w 0xdcc40b821d0422 0x1754211852d0706 0x16b42d9855d0b16 0x204c033880b0652) (w 0x281c14340858782 0x13c428781a9042e 0x254c45789e9010a 0x196c32e865f1176)))) (q (q (q (w 0xaa419888070632 0x1e143ec82751026 0x8440f884c6810b 0x13c4280855d0a5a) (w 0xffa10ec3c1097a 0x6c44034275837a 0x6c633e86a70a9e 0xcac0d885510b3d)) (q (w 0x3b404341b1865a 0x2143c285990362 0x6c61de87f2810b 0x1cec042c0850935) (w 0x7dc70e86b0850f 0xa043fd85d10f7e 0x8c042805b0ab2 0x202c0d882870fee))) (q (q (w 0xc9c58a402380ce 0xbac0d38eb680b7 0x7dc1ca85031bba 0x6c61e0855702ce) (w 0x8c04280670936 0x19e11982288047 0xeca042c5d10f7d 0xa1e01187a30bda)) (q (w 0x165440b82bd0ac9 0x343f94287850e 0x21401187a3050e 0x2ef430f40238ff6) (w 0x162423984c6810b 0xaf62a78cfa850f 0xcdc199823d086a 0x98a175c3390012)))))) (q (q (q (q (w 0x98e13b81790112 0x10f41c6825d1841 0x98c24783450692 0x2e042f783270a22) (w 0x11f40ed83c10a9e 0x141ff81c3038a 0x98c28841c38006 0x3646048393095e)) (q (w 0x13fc1f9842f0b6a 0xf042a781c3096a 0x24002847d03b6 0x33ea0e1c3ff038a) (w 0x70c2a783c11bfa 0x6d213bc32704c7 0xf0427e85110abe 0x3ed40e941b58a86))) (q (q (w 0x87c12c801b0912 0x2c0bd8717038e 0xd40718543036a 0x33ec13b8263092e) (w 0x11f40ed83c10a9e 0x4da071c1c307fe 0x7cc12f852f00f2 0xcd41c68a970316)) (q (w 0xc9c1b08c210e2e 0x38ec6e5878080f3 0x4dc0b8869082f7 0x13fc2d34135826a) (w 0xdf409a84830a92 0x7d415f803902f6 0x1e4007800b145e 0x126424b8035030e)))) (q (q (q (w 0x76c1e0854f064e 0x70401881c308fa 0xe658a83ff01c6 0x5e413f853907ed) (w 0x2e9c10881bb051e 0xf042a78d3301b2 0xd42f084ae80f3 0x2c5c060859281c7)) (q (w 0x1e427e80e307ee 0x123c005851107b2 0xd7c1bc8363071a 0xdd4291821101b2) (w 0xccc1e0854f1a66 0x4dc0c340798072 0xc409381210bde 0x157c1f784e11aca))) (w 0x15f4217809707aa 0x34cc1ba821108d6 0x122401c83330a9e 0x25e1e080790906))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,123160269013145),(3,98967590600839),(6,1695927),(8,8486434621845811880075),(10,9150517408498885935224),(11,14832820430),(12,1139528366422450328),(13,16711999669),(15,14161666199),(16,102816619290759),(17,67),(21,5132066197616287559342931588841640),(24,1581239),(25,8523404690978776735808),(26,16980386015),(27,76473745668175471400386712),(28,15503990982),(29,102816282959903),(30,103670001262959567227592760),(31,115),(32,873801144329281670),(33,1135043461982658740),(35,139102583742645),(37,124258371461295),(38,131956496654414),(39,1035927981598695563),(40,1013428126544494616),(45,1892567),(46,12550856883),(47,837756402578743323),(48,10552465451750861160479),(49,7261726634848985125696157883580495),(50,932347937941610635),(51,8892402596457928245390),(52,849264348114804446113095409689),(53,1139547611097399393),(55,247616118444883903609112182790),(56,139102986379445),(57,8781668105863780753577),(59,72846267156495037344645295),(60,127008694239402),(61,139103322177696),(62,129757271941259),(63,623991300118828962734559059990),(64,8486511197881273352294),(66,7158178974345475604614),(67,139102583791803),(68,1103505618730705069),(69,9150296712869919252510),(70,8117409665079062012051),(71,131953878376527),(72,98967926169768),(74,102816619552937),(75,136904701649066),(77,12550660235),(78,139104597319885),(83,1040455772629491847),(85,12483493912),(87,118477903405421912725274630),(88,136903694655641),(91,14362787926),(93,1040434330609311919),(94,589326562015875426606711423111),(95,69521499588894111318663190),(97,123707273224246),(98,123709487775768),(99,8855405529915917942896),(100,2039994),(102,67405215285787696396951575),(106,1071986468854546636),(107,98968060395688),(108,116561924391106),(111,1008928922748723296),(112,108202698242195238399959087),(114,72846304045479586747023535),(115,1999043),(116,1071969424813433002),(117,108202661326189092844003375),(118,1949911),(121,139104932790441),(124,9335137992515979329705),(126,9150666047079140622438),(127,8855446079355061403737),(128,864774697379110967),(130,1004408280624365632),(131,132506722295977),(135,6715326464903554187289),(136,97020761604567522381144119),(143,102816082624666),(146,139104395567159),(147,15973752991),(148,16980435169),(150,12483272794),(151,102815746965651),(152,6899546184568715599894),(153,963884132261617799),(156,614090803521155593099473961025),(158,2029367048982220718102),(161,157236269932555),(163,136903090692231),(164,68008792679818029053501463),(166,130856783470670),(168,1135043461043077301),(172,963870386419859479),(173,8191228173170173534365),(174,15503417491),(176,9335169526510336524440),(179,1135039062996377775),(185,1810647),(187,16980582626),(188,134702188298408),(190,569519823286596754498462802088),(193,1135020362305347662),(194,544971292731105322),(195,1013432524591055004),(196,873790146729820294),(197,873792345753075846),(198,873796743799586950),(199,124804368777350),(200,1761487),(201,14905419600110310195234),(202,873791246241448070),(203,873793445264703622),(204,873797843311214726),(207,1139547609419382956),(209,4827785482279489269639976083374219),(210,118211795427478),(211,98967590600871),(213,1288147153387225119),(216,131956899012783),(217,1121528263376298190),(227,1004415978682286248),(228,139104932872415),(229,1121528814340079785),(230,1080987066072424472),(231,15168323762),(232,6899906536317224304774),(234,7464223873909382567510261274869794),(240,1040455772025577647),(241,3800470679781707800623),(243,1342104577746755594),(245,72844938756707060769087634),(247,122609439457433),(252,1117015858930720855),(254,837765199746654346),(255,1099008613757051035),(257,9335070431374944567490),(259,1004416528571351070),(260,127008023060618),(263,1135033562148757543),(264,15839584426),(266,4612231005115496538168),(270,13577925162666053558385),(272,123710024695838),(273,55012618834602977764950150),(274,76171182090813143749353645),(275,8338932737844887019690),(278,15827743312240104103961),(283,554661821994100195746759786551),(284,1085491218207809689),(285,842266599411122319),(286,13087760559),(287,9298194947179332100238),(288,103373709524536355845300246),(289,4464359784710018375702),(290,16376283314),(293,5030631862445970836595770831593519),(294,846853145309220564801958363154),(295,15101321402),(296,12618117929805699014681),(297,12282405043),(298,589322027769149009063056818322),(299,12550840499),(300,12148170899),(301,11946188883),(302,1085495618804900027),(304,12550824083),(306,12618009843414642122777),(307,1523832),(308,72544035606946512267501639),(311,7626493056676983223126425174900802),(314,127006881947783),(316,12359728404784943980566),(318,569520126145240954462455267481),(321,139104597229739),(322,7896048737845358248074),(323,9187320822454533054599),(328,139103322210520),(329,14966579290),(331,1139534415615557826),(334,9335043399330007769248),(337,72846266976328511858794669),(338,8781690606818346393735),(341,596756922666754781139208569008),(346,1004401684494221471),(347,102266795728953),(350,8523413684433464967302),(352,869290946961055897),(357,1135039062660833455),(365,8265105228602035347534),(369,16913317990),(370,103367622153040725921095702),(371,27506272499038045014843414),(373,15503745211),(374,12550799535),(379,8855256894083166822423),(380,138550679658550),(381,16712114357),(382,7158178969947227635846),(385,1139543212044296398),(387,119311374639259),(388,16980549813),(389,36573585126071831024336951),(390,819738701105192983),(392,2398346976348290105366),(393,11806479223652350386231),(394,37480722248650126090633250),(398,102816619356294),(399,9335174029561080193193),(401,1062976520485191874),(402,139104932741298),(403,1827031),(407,1139547611030028465),(413,7896048723000072126550),(414,11437526309087280939033),(415,1121520015226691737),(416,3800277004654618165270),(419,396364600662482975),(421,1117025214175879373),(422,9298276029016866521177),(423,977399330331181209),(426,1818831),(427,1468220762757849094),(428,8892402599207177117864),(429,131404190376083),(432,124259176767671),(435,76473745564587181741719736),(436,102816082485383),(440,963883583378350214),(441,16376414386),(442,127008157302978),(443,16711958709),(446,16376414418),(447,9150296695278270079001),(448,5111756551216299013700069774164103),(449,16376455378),(450,12550856874),(452,1121528812796190873),(454,113263389532298),(456,117660697477150),(458,16980582631),(459,8855473096552094556231),(461,8191322754810400415879),(462,136905372328105),(468,1616848894766211114),(469,113813011087502),(470,1013429227600052418),(471,1121496924475826326),(472,614090499887653578546697535640),(473,14899699895),(475,124259243876499),(480,1892579),(481,7626800101776549316084055187292256),(482,873801144060690566),(484,16443531443),(485,74961702850856956573515928),(487,121510397894811),(488,9150449851754554531870),(489,14430150867),(490,14295916691),(491,14430134419),(492,117661972979858),(493,138548666392600),(494,9150449853955188408377),(495,124258706907275),(497,16912678936),(499,626464155262989654142744985622),(501,14832804018),(502,1121520016837673154),(507,1135043461043093714),(508,15235440819),(509,9150666030035837517881),(511,15503769766),(517,1139543211440177346),(518,111230326025547615587631201),(519,16980582645),(520,1616840100485316630),(521,16980549845),(522,1121515617918664857),(523,16443400371),(526,16980582636),(528,614085967522769794793001386134),(530,1135020364117450849),(534,132506654728361),(535,16712114389),(536,931005871429635980159749652510),(537,12550856877),(539,9187564043776003088578),(542,1117024664487002310),(543,1585333595798208599),(546,1044962121505947848),(547,102816686727334),(548,121510599155912),(549,7896075761092322623542),(551,139104932954332),(552,8781460923787441963176),(554,102816619479190),(555,136903292018869),(558,8264983604474263158880),(561,842273747646120104),(566,139103389278421),(567,16106922043),(568,6899911046515666509959),(569,1121499123834757255),(571,130304208887976),(572,138548934877277),(573,307039356319764441765379588124),(574,15571148998),(575,544965794031984665),(576,101167351980179),(577,15168413909),(578,6899906536868456636566),(579,3800281511003024515097),(580,15168348338),(581,15839584458),(583,134155586945236),(584,136903694672053),(586,136904298913998),(596,6899893026069574566044),(598,15168381141),(600,8302034753247350628511),(602,136905574072502),(605,1135039062996517066),(607,12550619283),(608,15503925449),(609,95661874151462),(610,206716307021912),(611,98967590625448),(612,9298276030114566709431),(613,1135043460707287218),(614,842272097640358027),(619,1085468127255666827),(621,8486344548204064153774),(622,71939572589096243238879400),(623,102816686727303),(625,139104932872402),(626,139103388999858),(627,16913465539),(628,134154512982199),(629,73752739939530917873901651),(631,139104932921528),(634,130869909619371662761017375),(635,12550856843),(637,136903292051637),(638,1017928976990388370),(641,139103389049013),(644,16980582620),(646,139104932790456),(647,15571148966),(648,124259176693906),(649,1117024664621220008),(656,134155587018973),(657,15503802538),(658,136904701239465),(660,15503802541),(661,8486344547653704138886),(665,1121531011081502914),(669,873801143792410758),(670,127243907094936548807204902),(671,1117025214578606280),(672,8486470650642897944723),(673,13087752374),(674,1135039063399170220),(676,1013431425616593053),(677,117659825176744),(678,8781492451183856705675),(688,102816619511962),(691,1013431974969450649),(694,557131355249074524635146715289),(695,1139547610090750164),(696,9150666047630171045977),(697,1819518576525467666),(698,124259176767669),(699,1044962122311000233),(700,106114885968032),(701,12550856858),(703,16980345013),(704,100616455315603),(705,16980476085),(706,14429839519),(707,134155922563293),(708,1121499123834855559),(711,544971292731129894),(713,5111761503278724526143067318042792),(718,136905372786861),(738,999917328266371207),(739,1017936123883020461),(743,9150670558927857172680),(747,8597191663976556691608),(749,75264635291046463315312792),(751,1116992773347090489),(761,14499438098204019736582),(762,14315123789751604543522),(766,3449143),(767,9335174016365330169934),(769,3547439),(770,1139547061341495465),(772,3318025),(776,3547417),(777,16980541681),(792,3186987),(795,1425454),(797,3481903),(801,76473450493192060977815608),(802,122609438769182),(806,3547447),(811,122601586933790),(812,80273610948709),(821,3318099),(822,1824012830304206914),(824,711649014735487006),(826,1035908187906162790),(827,122602056794142),(828,9298280536462033125488),(832,4612122915974116999197),(838,3514711),(841,1080944184179867760),(848,1040445325121503367),(850,4464621031976145272902),(851,3449191),(852,75264192533143952200892568),(856,102816082608270),(857,123709487841433),(858,8523350641186648252554),(859,15975722638825163579417),(860,24763703352),(865,932341891634372743),(867,15235530923),(868,27112915043),(876,684627416971264024),(891,4464634536726975143992),(901,74961887138102021258993686),(902,96723216163142775775952961),(907,1017936125158047882),(912,1085463729074946190),(935,819735405792378934),(937,102264380407942),(939,864771402066083904),(942,927821796849270862),(946,80273610948698),(947,1008886590141939808),(951,102816283877515),(952,157236001497113),(953,138553498271835),(954,1896081970556502072),(956,10551947485560401289245),(958,1135006073687965820),(967,12483739702),(980,1139540460647653546),(1025,963870381855465495),(1071,1080966727188471920),(1089,1117015866715603057),(1090,3383655),(1091,2941249),(1092,3383583),(1094,1860019085119840278),(1099,124259713802379),(1100,9150621011627119288416),(1101,23018872888),(1104,1288079525166702614),(1106,29058670648),(1108,2941215),(1110,1585335794821455960),(1111,3449209),(1112,4464621029226359300152),(1114,1071975473000079495),(1118,136904298954967),(1121,98967590600794),(1122,23689682966),(1123,3088695),(1128,3481959),(1130,100617260703894),(1139,3547423),(1140,1360143716006092842),(1141,436899197472727065),(1149,770141377353998358),(1155,15436562534),(1162,25841342079002),(1164,157233854013465),(1166,139104596893867),(1169,554659404363929979563012718670),(1172,1139543212849643722),(1173,35738154688534),(1175,1013431975439237273),(1176,963850593868234838),(1181,2064579),(1182,707150362641645626),(1183,1134987379708313724),(1184,138554572914812),(1192,9187577545776241746090),(1193,3383607),(1196,292764214899187734),(1197,2810167),(1200,3449175),(1201,2810143),(1203,3383639),(1206,1292563332980850710),(1211,9150593984536427307062),(1212,3514655),(1214,9150593972441799458873),(1215,68008792688825782694953014),(1221,15973753047),(1225,106114214764697),(1227,842260551895662682),(1228,1071959527463968934),(1229,122060220686486),(1230,824258249557745814),(1235,15973753039),(1236,8781523983528879317165),(1240,1085494517078286505),(1242,132504104575136),(1246,569517707961641409315949715604),(1247,396364600662286358),(1250,16912924726),(1252,130857387450534),(1254,35737886253078),(1260,1013428127551529110),(1261,25841073643542),(1263,67708074123674889355853998),(1267,1085498366644265136),(1268,3481969),(1273,35737886384166),(1276,1071974922706862215),(1281,1035927975893524519),(1282,12550750259),(1284,1080917242721591321),(1286,102816753819802),(1288,1693488165703065656),(1290,55617229250801190030196882),(1297,132504104542361),(1299,13872496542762075086873),(1301,931005871429744064899861381174),(1311,1139547610761855157),(1314,1116999922856960055),(1315,131956429406286),(1316,102816082632846),(1317,2066283061724846440470),(1322,13577943169910354878567),(1332,8892402627248079364297),(1333,8191327264457946112150),(1334,100616656593031),(1346,13872496542762007986201),(1347,31435871654542306642878486),(1348,9187577558973267247304),(1354,8486326530506415587462),(1355,121509860958346),(1357,16106864719),(1361,139104060383445),(1363,3209985700644520189978),(1364,16980517084),(1366,391843957598208031),(1367,15503966415),(1368,1013412731167121555),(1372,13208413754460270772294),(1373,16107044923),(1376,3579078226246335963158),(1377,1288077324264357913),(1385,1116998272919207993),(1388,623996742240588306150480822446),(1391,8892402606904496742573),(1394,1139541562776740045),(1396,1544765462205054998),(1400,23018594326),(1403,76472860120859546169360536),(1404,396364601467592726),(1405,1288077325875011610),(1407,1085474175374975149),(1413,307044495029306091031446962228),(1415,25841342078998),(1417,116010826260627),(1418,1892574),(1419,9187550532427432263849),(1422,1008889887535603799),(1433,1022417731398590602),(1434,1121528813333258409),(1435,1022419930287661190),(1436,1974494),(1442,56221839824645732097507474),(1445,35737886253082),(1446,123709958037664),(1447,102816283877533),(1450,123709823844559),(1451,16175128798),(1452,16913399905),(1455,391848905467682847),(1458,3247018815222519644185),(1459,1121523315976560841),(1464,12618009843415447429145),(1469,123709823844567),(1473,66498742309027761852973196),(1474,999917328870269063),(1479,134702725243034),(1482,102816216883354),(1488,9335056917825940988060),(1490,4464548965583463874585),(1491,1071983720075436198),(1492,1139523967234474062),(1493,157236001693727),(1496,8523395679932774531207),(1499,11437787536557365993494),(1504,1117015867252736089),(1506,12550774938),(1511,4464621029226359300121),(1512,71939646596776408078729384),(1514,132506319446221),(1517,8855473083357954695207),(1518,1288152102867239002),(1521,12618117929806504124441),(1537,1121523865061089449),(1539,864788446912536744),(1541,9298122867041077305433),(1544,23689961528),(1552,8781668103664690380938),(1555,9298122867039265316953),(1560,102815747006621),(1562,123160135016604),(1568,122607224742041),(1571,12618090910408166268950),(1572,76171182144840392332361862),(1574,1071980969685639307),(1577,100067437764751),(1579,9150593984536695742522),(1580,11437373169657520111641),(1583,292764764185247766),(1586,806180071118413846),(1591,1818799),(1593,13825949774),(1602,563003285641371677),(1603,1080977172481187894),(1605,102816284008602),(1610,35738154688538),(1611,16107651184),(1619,119311374639250),(1627,106115020095641),(1635,157236269932573),(1637,131956429013022),(1643,4827785482278861670450123736801302),(1644,34760196396652087829258262),(1645,132507124490413),(1649,8855401009271242760281),(1650,6899906535768877908119),(1654,69521425950599287017750662),(1661,71939609680754869359984774),(1670,1139544861177446556),(1672,3800322043399670800406),(1673,15033311322),(1678,1071983720074961031),(1680,80273610948733),(1689,130857051988138),(1690,869290946692645017),(1691,927847083938684992),(1692,1008919579114479680),(1694,16913121358),(1696,16913399920),(1697,16913268832),(1698,138553498411087),(1699,138554573062223),(1702,8486511180284925698087),(1703,69521499588903459315114023),(1704,16913399887),(1706,544971292730974230),(1707,391843407305424927),(1708,3800425643785433899033),(1709,12617969311018801094687),(1711,138552290271310),(1712,1080987069697146934),(1715,138553499009120),(1716,132506319167658),(1718,16913006656),(1719,16913268849),(1721,1008919576832778270),(1722,1080987069696950302),(1723,1080987069697228864),(1724,123158188138560),(1726,16912728094),(1734,8855094756801476567119),(1740,589315982623528591054299447326),(1741,131955221053470),(1748,824256600088977543),(1749,16174669997),(1754,113262583357504),(1767,132505044361386),(1768,932341341542989959),(1769,106115221545133),(1771,138552290541665),(1773,139104395583661),(1774,1139541562776576173),(1776,139103388950701),(1784,1080944184179867727),(1787,131955220553818),(1791,131955221332032),(1797,16107962574),(1798,1017926778034184330),(1801,13825220698),(1804,136353267253345),(1807,123155503783960),(1813,15034073178),(1815,131956429545631),(1816,121509793718447),(1817,9298172445125053251740),(1818,1071959528067948713),(1823,1139541561501655210),(1829,1657391190910009447),(1835,136902151110825),(1836,1121528814339891369),(1841,3579082729298489442329),(1852,12483543070),(1853,127004197142558),(1854,7896161342680993431751),(1856,8486430102296889712670),(1857,102816485163155),(1861,134702725243055),(1863,1008925627905581208),(1864,106115020071065),(1865,932333094467477639),(1879,9298194954321929101383),(1883,74962256325246109491724454),(1885,1035951073422876774),(1886,9298276032309361516649),(1895,711654513434615946),(1913,124806650757288),(1915,175929981149225),(1916,136902151102633),(1918,9150548930945954291766),(1928,1134987379708313691),(1929,1085498367919120553),(1935,9298240007917234692266),(1936,138554572243041),(1937,1085468127255675049),(1940,8486466157489234174016),(1943,1040437629345456297),(1945,1013416031379914905),(1952,824254950418882710),(1953,102816082665619),(1959,8486430115490425069607),(1962,139104396001450),(1965,1008905284121591904),(1969,463901001343295513),(1970,409853407164358685),(1971,9150620988537844391975),(1980,7932973744041330139274),(1981,122060287959235),(1983,614076899472173896322188918918),(1988,136904298455193),(1998,14362820694),(1999,6457081089160232771719),(2001,15975425339125202829350),(2006,131955221250102),(2008,1121530463808970936),(2012,5030631864864080928423537819074694),(2014,131956831207503),(2016,589329282504856493531709431974),(2022,123708011618457),(2023,29058392090),(2036,9187442420744721891414),(2054,1080977173152276544),(2055,69520318997307479908802582),(2058,131956429406298),(2062,7932973748439779303562),(2063,16913465464),(2064,4827785482278861670450123669446678),(2066,391843957598109727),(2068,12886425664),(2080,1135029709966155806),(2088,2066283055127776673814),(2091,12550815919),(2101,16913186902),(2106,175930249584669),(2142,15033909344),(2143,2064570)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577069 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa40c4838b0889 0x15140cd8eb70a26 0x30619983c10a9e 0x2d541c6800306e1) (w 0x34cc1ba852307a6 0xd1401c83330a9e 0x38e1e080790906 0x2d541c08b7b06e1)) (q (w 0x34cc1ba82111ad2 0xd1401c83330a9e 0x5441e080790906 0x13f2090c09701c6) (w 0x3adc28982950b26 0x3040cd83270836 0x148c10881210a8a 0xccc2a78d3306ea))) (q (q (w 0x1e424483450072 0x25e07180970782 0x25c0058b550719 0x153c69983750a46) (w 0x1e424180390666 0x1e424182910782 0xf042a78d3306ea 0x39f203cc0390666)) (q (w 0xe1c06c40978812 0x1112060c33306be 0xdf41fb88bd0b6a 0x4a401c83c1012e) (w 0x9c2db8b44812f 0x2240e780050052 0x123c73e8371088a 0x2c5c45e84af0a96)))) (q (q (q (w 0xe41e0854f06ee 0xf5c0cc4005812e 0x1ad473e84cb06de 0xc8c1a1800507ee) (w 0xf042a780c101aa 0x11409480390666 0x352013c0790916 0xd24256848316aa)) (q (w 0x9e1e0854f004e 0x158c12e82291841 0x11140018d1d0052 0x153c257832706e2) (w 0x12ec5aa83450072 0x9c28e81290692 0xf04256848300f2 0xfdc5bd8e7c8053))) (q (q (w 0x3641cc8097000a 0x9c09480390666 0x2c0fe40058052 0x5e45e8851106c2) (w 0x15ac24781d7043e 0x2e9c1bc83630976 0xe41e0854f0686 0x9c105851d0252)) (q (w 0x12005c02900f2 0x162a7800b134e 0x2e2ab81b700cd 0x248a013c0170a11) (w 0x11cc00340298306 0xb7c788893c8073 0x1282022c117022a 0x1b1c1b04067864e))))) (q (q (q (q (w 0x35f203cc00d00ce 0x9ec0ff85eb122a 0x33c14f81b9098e 0x3407d8079002e) (w 0x74426f81e500ba 0x1e60fb863703e2 0xa7c0dc83b11315 0xa1c26f805d019e)) (q (w 0x1ab204bc03103e2 0x1346a080631f9e 0x2b6412240c1806a 0x30429f834507b2) (w 0x147c2f780351afa 0x25c1b084b90a36 0x3407d8079000a 0x7c40e8828700ba))) (q (q (w 0xae4263407983ee 0x7c426f807914da 0x4541c2807983a2 0x62a04bc113022e) (w 0x3060fd81f108e2 0x14dc28d846d01b1 0x150403c857a81ab 0x106c1eb818a80f3)) (q (w 0xd0c1a78f790b8a 0xc9c36383b681c7 0x48647d8740822f 0x26406780cb17b6) (w 0x62c10481f70c6e 0x32e40681fb022e 0x1bd43a0809f0241 0x1ed4406832701c6)))) (q (q (q (w 0x8240fb863717b6 0x15c4fc40cf83f6 0xeb40678e0b0aa2 0x62c1b280cb083e) (w 0x45c193880d03f6 0x5fc0af40578686 0x17403c8021169e 0x107c1d680570062)) (q (w 0x45c0c583650196 0xc9c1a1820901c6 0x8640681f703f6 0x3546a080170bd1) (w 0x64440680211a82 0x89c0f684508043 0x17b429283c10036 0x1e61ea80d880af))) (q (q (w 0x265c24080c119c9 0xe416284470536 0x1ff40cd819d00ba 0x191424c90148183) (w 0x1cda065c55b0e6e 0x25431b80c10076 0x26fa060c0c900ba 0x33e211882f06a6)) (q (w 0x200c067804d1a25 0x170c2ad83270196 0x211c0ec80c103b6 0x1426089de8197) (w 0x16fc21780cb02ce 0x76c0ec84ef0b86 0x32e064855b064e 0x33a06ac5010a1d)))))) (q (q (q (q (q (w 0x13422687370292 0x30468987ab0932 0x354423855b064e 0x17b471a40cf8196) (w 0x1eac501895881c7 0x1bac05180e30c6e 0xb1416a87e10f56 0x33c2e1411785a2)) (q (w 0x32406580d5022e 0x2662067c327105e 0x22a40a241178bda 0x13439b80e11006) (w 0x45c31b8d130932 0x33c3d584f103be 0x32c06a88470182 0xc9c417855b0192))) (q (q (w 0x17b421b81ca8183 0x28c4ac40cb8a0e 0x1f843d58a03019f 0x136c09641178dd6) (w 0xb14277884f0ad6 0x141c193882f022e 0x17b406088491cb2 0x141c08341178f1a)) (q (w 0x32c0008116820f 0x41c3fe80c11092 0x21241ce80c11092 0x142c2a440c18182) (w 0x61c22685c3096e 0xbf2083c2d50932 0x1724790411782aa 0x417680c88243)))) (q (q (q (w 0x4b60908d668253 0x7dc16583c905dd 0x77c18f85bf025a 0x429281290466) (w 0x2062094c2d50182 0x61c0b881070b92 0x11342e181df1e66 0xb540948499006a)) (q (w 0x32c6a841078182 0x3042e48819105a 0x216a065c497006a 0x4a62e483e311d6) (w 0x5646658121017d 0x75c06a8e0b093e 0x2cd401880c11cae 0x2fe19381070196))) (q (q (w 0xb4405f832f0641 0x3be431b40bf966a 0x12b42b740bf817e 0xfc428440d5864e) (w 0x3ac5d4412181e6 0x1d04324849f11a2 0x1ed417b88eb0516 0x1bd442a886d17b6)) (q (w 0xf1c1238324825b 0x259c4a984010512 0x1bcc07580cc826b 0x4d40ac80a3093e) (w 0x22141098327016e 0x23ac10387a6819b 0x3343d686dd0772 0xc9c05b83190cb6))))) (q (q (q (q (w 0x1cb424f900c819b 0x3343f186e111d6 0xc9c05b84b9025a 0x18dc07180c8819b) (w 0x13bc15082c5019a 0xc7c090845306f6 0x39c06a840b06ea 0x3cc20784231d1e)) (q (w 0x32c08380c1064e 0x31643dd40bf817e 0x3362e483e3041e 0x216c06088eb2081) (w 0x20fc08386fb0196 0xa1205fc0bf064e 0x2fa071c05d0ede 0x38a05fc0c10b92))) (q (q (w 0xc62060c481064e 0x1eec75e82a90222 0x17246a0885b0fe2 0x11a42338b0a81c7) (w 0xf0426540e78046 0x36c58a807e820f 0x20fc051830f0502 0x3344ad826480ff)) (q (w 0xa0442780db1d5e 0x28c6328510819b 0x12fa088c3c1107e 0x127c066811102ba) (w 0x20fc0948747217e 0xa9c42780db0946 0xd54757407f80fe 0x1a544b38265162a)))) (q (q (q (w 0x20640ad8479094a 0x36c25181290e8e 0x132a066d0bf109e 0x362088c87f176e) (w 0x10bc27f81f11a66 0x2fc25a8bd1038e 0x8b2090c3c10bda 0x444810864b06a2)) (q (w 0xf042ba812110fe 0x28c14090bf1032 0x33424f85ed0426 0x1d1c605807f0fe2) (w 0x36c251883f0252 0x1dbc38b412d909e 0x3ac0f282470972 0x193446888e9051a))) (q (q (w 0x994347868b0c06 0x4b44398eaf041e 0x1fc4066849f105a 0x4a43a38c0b00fe) (w 0x42fc42780db0946 0x1fe41f80a30502 0x171c044879d10b6 0x44405f84b50efa)) (q (w 0x28c14090bf0aea 0x15408b4089907e 0x13640d486b100ab 0x3abc132868b11a2) (w 0x1d1c31b849f009e 0x20fc40c88eb00fe 0x21cc14090bf109e 0x5f41178940819b))))))) (q (q (q (q (q (q (w 0x21fc27d80bf0efa 0x2bc42028251078e 0x3abc0518281217e 0x4440f1879c8223) (w 0x126424b8747105a 0x22425c80cd10b6 0x1e7208bc873107e 0x1d1c416811101d6)) (q (w 0x192424c849711a2 0x334439811710b6 0xc9c41f84b90782 0x29241d28072819b) (w 0x17b402585c70a96 0x902025c3270aea 0x125c00287471d5e 0x1e7403f885b0932))) (q (q (w 0x192c4bc868d0096 0x20fc05180cd0112 0x1ce85f884f064e 0x9e41d0845f05cd) (w 0x22613880e680ff 0xf042878a1106e5 0xa2414582470352 0x10f2066c5fd115e)) (q (w 0x16d425a411196ae 0x11f41ff81c50222 0xc5d8836f0412 0x3a2088c3c1064e) (w 0x24741b3837b0892 0x103c28484ef0a1a 0xf3c03840e98bda 0xc24129829b048a)))) (q (q (q (w 0x45e1818aa880e3 0xe0a01cc5890071 0xad2096c1510612 0xf0400d80e5044a) (w 0x39605f849f072a 0x104206fc49901bd 0x28c13984d309d6 0x1bb425c85c109e2)) (q (w 0x2c41bb82fb0d52 0x127405b84990f5a 0x336c42a4135817e 0xd4c09a82b501be) (w 0x12642f680e510a6 0x4d605f849d016e 0x162c71885e30699 0x1b142d690bd0b92))) (q (q (w 0x216444c8ab9110a 0x12c85e413790a6 0x7dc85e41518932 0x173c2b841558932) (w 0x17b41c68343026e 0x4de24f8499093a 0x17b409b81550a4d 0x4de24c885306a6)) (q (w 0xd3429886a50ae1 0xd4c09b852d0b92 0x12e41e0804f10a6 0x4d442c897d02a2) (w 0x2dc24c83bb0846 0x2fc354404f893a 0xd4c54384f1026b 0x28c3f182a710a6))))) (q (q (q (q (w 0x2dc24c87ad0dda 0x8741334137893a 0x1ae20a8c4f910aa 0x2fc3548151054e) (w 0x1eb43f186ed026e 0x2dc58e86370846 0x12640278c411782 0x28fc0154137893a)) (q (w 0xf8c20781770a62 0xee4671850704ce 0x12645e08b1d0846 0x4d424e80b70852) (w 0x13c6208bc1026e 0x13e24e84990846 0x127c2ff849f1abd 0x207c213849f1056))) (q (q (w 0x126424f8423009e 0x13e149849d016e 0x15c0f6820d0421 0x4d62f68cda80af) (w 0xb1460181db088d 0xc9c1eb841a826f 0xbba05ac0b50882 0x13dc64b415188c6)) (q (w 0x10cc0a840c7818e 0x115454a81b90042 0x31c02d805d10be 0x8417740c7992e) (w 0x18dc5ed89f282a3 0x56e2a88e3e82ab 0x68a0aec36f07fd 0x8441e0853708da)))) (q (q (q (w 0x33b20afc54f0362 0x4f42f38099082e 0xc9c3a082f301f6 0x31c5ed82470f6a) (w 0x3b42a986370136 0x3504406818d02be 0x98400b8021018e 0x1ed204dc19102a2)) (q (w 0x2f6c43b80c70b1e 0x3b606385850c6e 0x104c0b4816d0841 0x1fac2f3829d082e) (w 0x203480e850901da 0x91c00b8d41064e 0xc0c8815104ae 0x11fc37a40ed8136))) (q (q (w 0x18dc08e8bdb02de 0x1ed463782f3053a 0x31c0aa413d8e82 0xfe45c280bc82ab) (w 0x2f600185531c1a 0x4f43f583fb02a9 0x3504063850910ee 0xc1308257002e)) (q (w 0x6440a8809b017a 0xe07683270042 0x86088802502b9 0x16ba001c09b0006) (w 0x7042c04025918e 0x2aec00187d08137 0x31e0d6833c817b 0x62076c35b0bdd)))))) (q (q (q (q (q (w 0xe6a08c970006 0x1294456826b01cd 0x222445786950b5e 0x2bec55380198c32) (w 0x50400c8a4a81cf 0x446011847a8033 0x17ca09ec0230cd9 0x8c13741418046)) (q (w 0x8e01184f482a3 0x3e720aac0170365 0xc9c2ba415d8676 0x17e09d805e82bf) (w 0xca0b3c499030d 0x126425840338062 0x5ee2aa8fc082f3 0x3dfa0a4c13b0291))) (q (q (w 0x156412a417d8062 0x60e2148d5882ff 0x18a0c3c3270505 0x2c4c6534063873e) (w 0x62624884570576 0xee3eb805d0075 0x17401d90570c6d 0x6fc261403b8fae)) (q (w 0x15ec0d48119127e 0x1d1c3b78b3308aa 0x1f5c02e84c90076 0xee15080310fe2) (w 0x17426f831d0535 0xb14219877c831b 0x63416f803b0576 0x64624f8424831b)))) (q (q (q (w 0xc42bd809702cd 0x15e41794097849e 0xaf20cdc113169e 0x150c0c541a383ee) (w 0x78429481fc8367 0xcd4199818f0366 0x6d60e881b38316 0x62c199818f0345)) (q (w 0x3420d1c1b50366 0x3464cd8f7b0876 0x1ab20d9c23d0315 0x21c07087571f46) (w 0x17a427981731262 0x2ce428b875d0d26 0x6cc31b81ad06aa 0x348440c84e3102a))) (q (q (w 0x7440e7874f048e 0x19d40c58337031e 0x6ce3a985ed0346 0xd0409f806d0499) (w 0x49c33880ad00fe 0xd4c34689790cd6 0x1fe19380d080db 0x24c4075806d0d91)) (q (w 0x1d3c1d4812700fe 0x63c19a8c2103a2 0x19d40d98637007e 0x1b60f2818b0346) (w 0x794036863d042d 0x19d40e8874f035a 0x6cc61086370346 0x1b60c58335031e))))) (q (q (q (q (w 0x172440c89291b19 0x1d9c3b28335031e 0x1b60c581b300da 0x1b643b288eb0ce1) (w 0xc9c0f7849f1262 0x1b40d9814c80ff 0x1fc3b340d18316 0x1b43fa80d1092e)) (q (w 0x8f43a9406d8316 0x2ba036c18b00da 0x314376407f8282 0x3460a08672815f) (w 0x8a411581dd0121 0x49e00f84188123 0x50619389d906ba 0x5360eb81df09d9))) (q (q (w 0x1f844278c851081 0x1ac5e0418b8e26 0x3fc3768423064e 0x1bb41938c0b1c3e) (w 0xaec23b838480d7 0x28341e784fa81ff 0xc9c2f280ff0056 0x174c1f140ff8a42)) (q (w 0x5745d0406b80d6 0x68e1938f9d178a 0x1424286840f01fd 0x2dc7ce81370367) (w 0x108c5e08c27064e 0x1ac2148327105e 0x1dca09bd0bd00d7 0x210405f81370366)))) (q (q (q (w 0xc9c0358bc10846 0x28345c785c080d7 0x7dc7458950826f 0xd4193906a836b) (w 0x407a0ddc06b0373 0x1ac01a81bb0856 0x1eea0dfc0c90377 0xd42e481c380e6)) (q (w 0x230a0e3c097038b 0x18dc54d8dab036a 0x207400282e30262 0xd405081c70f56) (w 0x25c06581b9092e 0xa34123825a8143 0x35f2065c1ad01d6 0x108c0dd81bf0142))) (q (q (w 0xf8c0358499006a 0x442035c06b006a 0x11941f340eb871e 0x190a088c3cd19b2) (w 0x1c416e41bb8bda 0x6fe006806680e3 0x386401882b31b69 0x190c64b41c7893e)) (q (w 0x127c2f68c730772 0x386401881c71b6a 0x42fc03581bf093e 0x15ec46a8070838f) (w 0x1c63b78b330182 0x1c20e5c2a10181 0xc9c1b0805d0062 0x1c4c089857a80e3)))))))) (q (q (q (q (q (q (q (w 0x35b40c685c90d02 0x6fc0e381cb00e2 0x6ea0c6c03100d6 0xf1c27441c78566) (w 0x1b2c5f18a850b16 0xacc02e86b70d1e 0x2e942ec86f68397 0xea0e7c2b3042a)) (q (w 0x1ce406080710b92 0x20c485e82df0396 0xc43f18859064e 0x282201dc18d1082) (w 0x99c85f8e790376 0xec19380b70bbe 0x6ec04740c180d6 0x30424f8c73217e))) (q (q (w 0xec03585df04ce 0x9941748ae8811f 0x408430c835115f6 0x28c2f683c1019a) (w 0x223414440c1855a 0x63636586c50c9a 0x162c30984f3192d 0x2040c68a270b66)) (q (w 0xe4447587c70182 0x28c85f806b064e 0xf0466b40c1855a 0xb941a88907031b) (w 0xab405185ed04ca 0x15cc1da813c8377 0x131451383e50492 0x1b1406e8289094a)))) (q (q (q (w 0x1a4308864d0d2a 0x31cc0dd868f12ce 0x28c15680c1093e 0x40a485f878f0ba6) (w 0xfc035808f04ce 0x23e193803b016e 0x632060c3c1022d 0x22454241178bda)) (q (w 0x37425288ad098a 0x259c30886950d8a 0x22605182650d1e 0x1cc0e38b5f1995) (w 0x1ac1bf81cf021e 0xec2ef8327016e 0xee432187b480e7 0x73c2f687a70f76))) (q (q (w 0x398a06ec327016e 0x3740348b7108b2 0xc9c05b81cf05be 0x45c42340dd80d6) (w 0x1a413282e506a2 0x37440e87ab0146 0x1cc24f8e19039e 0xc9c05b803f00d6)) (q (w 0xec2ef808f05be 0x1cb40438d7c80e7 0x41c62683c481bb 0x45c0af836d0746) (w 0x289a083c5ed0782 0x22bc1e382450b16 0x16430c8af9078a 0x2dc008823f1756))))) (q (q (q (q (w 0x2f7209ec327010e 0x18dc063864b12f2 0x21c0838081027a 0x37447587fd0fc2) (w 0x5641bf810f055a 0xec05b806b00ce 0x206039808f064e 0x1fbc2e4808710fd)) (q (w 0x112c3d040c7909a 0x3ca40438eae81bb 0xab40448351022e 0x2dc2e480dd0146) (w 0x20424f8e13064e 0x23c03980c7007e 0x1ce193806b0076 0x1dd2040c1650335))) (q (q (w 0x2bec828861909a2 0xd4c40f849f0e72 0xd44230811710a6 0x172403482510802) (w 0x28c15688410ba2 0x1ac03988590f5a 0xc9c01d80b7007e 0x1ce0e287aa8077)) (q (w 0x126412781cb1af9 0x1cc01a80311ada 0xec0dc8035203e 0x2eac4b182508113) (w 0x35f4171881d06a6 0x125c24c8035038a 0x224002901f0502 0xee01d80350372)))) (q (q (q (w 0x3ec36f81330109 0x1a3c473813f1142 0x1b940888c470bbe 0x1b5419386e90df2) (w 0x21601d806b1582 0x92044c1330081 0x91c0c382890b16 0x6407d82f105e6)) (q (w 0x1b7c04486dd15a6 0x1b9437780850ba2 0x1b5437083270df2 0xec03586eb1582) (w 0x1bec46288ac8033 0xec375806b0032 0x9632186f48033 0x128400c800d02b1))) (q (q (w 0xec36b83270dda 0x21601a83e28033 0x2aa00cc03b0032 0xf6c01d801900e2) (w 0x92038c03b0dd6 0x1be403585ed0772 0x1b9c37084990dda 0x2b4c01d8019093e)) (q (w 0x3044456402580e2 0x1c456980250df6 0x6424c86ed0dd6 0x6601d806b0dc2) (w 0xc9c00c80870155 0x6601d83e30076 0x57415086810e21 0x20c402e82f10536)))))) (q (q (q (q (q (w 0x640358497028e 0xc9c41f8f9d016e 0xee0648018804b 0x2b040a380410e21) (w 0x20bc0dc88310942 0x2dc09d801900d6 0x10619387f91f3a 0x12840a381a30049)) (q (w 0xa6c7f481b90276 0x3e7402e80410132 0x1f7c19380b70032 0x167400c4025864e) (w 0x1c606181668083 0x622044c13b037d 0x25c044408f864e 0xfa42eb85be8113))) (q (q (w 0x2d9407d8137141a 0xc9c06484fb078e 0x2ae00c82fb00d6 0x129c255808d194d) (w 0x59c06480a109f6 0x9400c83270156 0xc9c2078036811b 0x281455640c78032)) (q (w 0x4a40f887ab0202 0x152c01280c9018e 0x22404682d7064e 0xfb2012c019017e) (w 0x110c5c180491276 0xec05084a70956 0x152c012803502ce 0x6419380bf011a)))) (q (q (q (w 0xee1a98346804b 0x1265b383870a65 0x13ec64583070369 0x39ea044c32704ae) (w 0x62046c03f004a 0xa8460840a18036 0x142423285db094a 0x640358327081e)) (q (w 0x641e081c881bb 0x41e06e881e8203 0x6406e83b90cf1 0x20b206ec5c90066) (w 0xcc2e480dd020e 0xcc08087728067 0x6405f82b50932 0x17240c888788067))) (q (q (w 0xb5c02080c70ee6 0x28415a84990066 0xce0468019017e 0xcc42080411bed) (w 0x23424c80a1056a 0x1282019c019017e 0x10619380250442 0x176c046c0ff0191)) (q (w 0xc9c20780c78a12 0x17246eb40dd8032 0x9406e867701ff 0x10424c8019017e) (w 0x142404680e88203 0x200400c80bf081e 0x2360808d43064e 0x23c2a580410932))))) (q (q (q (q (w 0x10600c8327017e 0xc9c39b81c50941 0xbec19380c6811f 0x6405f80c78032) (w 0xa9c44d826481d3 0x195c42387ab06a6 0x3a46b681c30b92 0x23c24c8327016e)) (q (w 0xce01280330082 0x21042e480c710b5 0x126400c80bf0066 0xce0128041011e) (w 0x1264019808d0a95 0x9400c80bf011e 0x1d1a019c3270082 0x125c32285c901ba))) (q (q (w 0xcc24f8019017e 0x21c0644025804a 0x172447587468067 0xc9c01880b70083) (w 0x14a402484b4811b 0xcc04687fd0782 0x128405f80a10a96 0xc9c00c80250062)) (q (w 0x210409487388093 0x640198049011b 0x940188327016e 0xc9c01980188093) (w 0x91c501896c8067 0x3ec17786371586 0x3245e281f11352 0x1cdc3fe80ab1186)))) (q (q (q (w 0x2dc2f6810f0082 0x2fc018832702b2 0x9402480330032 0xc9c05b8033011a) (w 0x482019c0250062 0x324175801b01ca 0x1724715401b893e 0x127c06480870386)) (q (w 0x9401880190066 0x1060028033864e 0x714171803b1039 0x125c0208073011e) (w 0x1ac01980350932 0xc9c0128031016e 0x172406e86fa804b 0x9400c86eb017e))) (q (q (w 0x29a200cc025010a 0x3c7c11340258bda 0x45474140339bc2 0x10616380ba8077) (w 0xce2f681ed0065 0x30a024c22f0545 0xc9c05b81ab1756 0x17b41ac827c80d7)) (q (w 0x6400082350062 0xae4129829880e7 0x3ec2042c0190382 0x23600c82cd05f6) (w 0x23e3cf82370fa9 0x135c79180b300d9 0x28600c8f4114da 0x2b411b82e10621))))))) (q (q (q (q (q (q (w 0x3415b878f154e 0x3e74082805f04ce 0x662006c067064e 0x2f54053802500f2) (w 0x961e0812d07be 0x2e00583a71361 0x6dc2bb81df02f5 0xc9c1e080330a96)) (q (w 0xa2c00e806e8067 0x42c4a984031ab6 0xc4432d803d08ea 0xaa417f83130616) (w 0x356c22d843e803b 0x39c452868f0d3a 0x1f2c3ea83dd18ae 0xfc3e4879f0f7a))) (q (q (w 0x6fc2e883271f3a 0x10fc1f080ea807b 0x2294347869d1ab6 0x21340fc82a9003a) (w 0x21043d588030f8e 0xf43f087631086 0x3409183271f3a 0x16742a5400d837e)) (q (w 0x7605f8327011a 0x3673c80c90019 0x42fc2bf83090b0d 0x2c09a8450807b) (w 0x6400085ed046a 0xcc01e800d00ce 0x640008067007a 0x5bc69a854a8067)))) (q (q (q (w 0x314c1d5403d8582 0xfc412c89bd02fe 0x146428d809307d6 0x148419085831a1a) (w 0xc9c2bf8309186a 0xb2474880310002 0x150c03390bf0032 0x17e00680330062)) (q (w 0xcc00c8a2300e5 0x23c237805f001a 0x42f4193800d0062 0x4193805f007a) (w 0x152a006c00d0032 0x641938e910582 0x36064800c8067 0x26c4e481eb0a95))) (q (q (w 0x17b40e080850142 0xc24309403d864e 0x3c4c15a405fa17e 0x17b485f8ddb0a62) (w 0x17c00680190002 0x742006c00d1c5e 0x24417780b300a6 0x174099844708aa)) (q (w 0xc9c2f681c1010a 0xc9c02340538032 0x1a8411d8222808f 0x11c25481e9045e) (w 0x92023c00b00a6 0x34033804709ce 0x12a2012c0190002 0x11c273802515be))))) (q (q (q (q (w 0x6400085ed0016 0x32012c067001a 0x9400c80010362 0x341e0815e804b) (w 0x3ec52280e6808f 0x19643b2874f084e 0x47c57f8f431b32 0x7a411786a1002a)) (q (w 0x2c02384cd0a96 0x19c02980b70bda 0x64000800d007e 0x1b0a005c025064e) (w 0x14ec2f6836d029a 0x400581b0804b 0xaaa005c00d0032 0x3dc07789e707ea))) (q (q (w 0x8bc390814f02ae 0x17b416c854b03d2 0x401e800d064e 0x11c01ec42d0032) (w 0x17e00580190002 0xa940cb8119025d 0xc9c07e854b03d2 0x1be2f6854d099e)) (q (w 0x2c24f805f1c15 0x17e0ce811e8017 0xf600c803d0001 0x6cc207802b01a9) (w 0x329c058402b817e 0x6419384fb0076 0x400e81b08077 0x2e005800d0032)))) (q (q (q (w 0x7c08e84850021 0x3a2c64582450106 0x640ce81a104ae 0x7e0f48384803b) (w 0x13745ca8f430239 0x152c0f4801f0022 0x1ce00e83270bda 0x1cc0fb823b1491)) (q (w 0x3400c800100ce 0x415a042c00b00f3 0x4640c7408d84ae 0xd8402e8da90ac2) (w 0x2852047c019064e 0x2e5408c81530296 0x7a404782d909ba 0x153400c83270a96))) (q (q (w 0x2922048c5ed011a 0x1534025833900aa 0x23404885ed00ab 0x4006800b010a) (w 0x1cc03340858032 0x1ce00680190002 0xac02780ff0315 0x1cc24f854d011e)) (q (w 0x2fc044854b03d2 0x419385ed010a 0x13e005800d0032 0x35b42c780e30f55) (w 0xf240bf85e50352 0x91c0248f430672 0x2dc0f4801505de 0x4006800b003e)))))) (q (q (q (q (q (w 0x83402583270032 0x17b4033801f09ba 0x234193854b03d2 0x64000800d0016) (w 0x1240158b58802b 0x234193854b003e 0x3400c80010016 0x2cdc17e4015802a)) (q (w 0x12c19c8a4900b2 0x54015c0950022 0x34005804f00ce 0x14ea005c0190002) (w 0x3e7c00c40158026 0x540368c3080b3 0x58c089854d00b2 0x17b4027808d0016))) (q (q (w 0x2e00680190002 0x1f8c18c805712f9 0x64000800d00a6 0x2fc38640158016) (w 0x196c02380150952 0x20c438a87791112 0x1ce442087e3064e 0x3403380530f5a)) (q (w 0x5600580190002 0xec07d897d18bd 0x1eb405687e300be 0x4006806700a6) (w 0x1ce419388310032 0x1a8201dc0150016 0x47c7ad845d03d2 0x3400c80010076)))) (q (q (q (w 0x9400a80670016 0x3400c8001002a 0x56033800b1002 0x25b457d402580f2) (w 0x1eb40d48247015a 0x7a400f8dd105de 0x47c7ad80fb08ba 0xc9c418873900ce)) (q (w 0x64000800d011a 0x19c00a80250056 0x2c00680190002 0x11c01e806e802b) (w 0x5400680190002 0x7c020801a803f 0x5400680190002 0x2fc01e81b08037))) (q (q (w 0x64000801b033a 0x215200dc015001a 0x7a4047804901be 0x2342a6800b1eb6) (w 0x64000800d0036 0x152005c5ed002a 0x64000800d011a 0x2e00585ed002a)) (q (w 0x374c4d482d309cd 0xc9c04380190bda 0x11c797854a802b 0x2c00c8001002a) (w 0xca00dc327001a 0x3d200fc0191326 0x20c03a82450086 0x6541e28c8b1d9e))))) (q (q (q (q (w 0xb3c11884e70d86 0x44039801d017e 0x21c01880670036 0x34005801f064e) (w 0x152a008c0190002 0x440b48d35196e 0xc9c006800b002a 0x93c000c0190002)) (q (w 0x3600280008017 0x152a008c0970001 0xc9c02480770466 0x1340318d408037) (w 0x12e430c86a70036 0x2dc01a804b1756 0x2340088071064e 0x6e006800b0002))) (q (q (w 0x114095836901e1 0x113405f84b7023e 0x640b880350036 0x6e005800102ce) (w 0xb8c05681310015 0x4403880b7006a 0x18dc00683270002 0x542b640118036)) (q (w 0x5d424c8d35003e 0x86a00ac0010032 0x1ac30d863b041e 0xc400680150c6e) (w 0x2c00080350022 0x424c80351afa 0x2d5a005cc6f0003 0xa5c5aa400d8002)))) (q (q (q (w 0x360068e0a8023 0x32005c00b0c6d 0x4557400d800a 0x42f7400d801a) (w 0x66066865c802b 0xac472582050629 0x181407c401b855e 0x7e129899c803b)) (q (w 0x961a78a6b01b1 0x69a015c001095d 0x42594033837a 0xee00b8aa8806b) (w 0xd5a01ec0011671 0x2b405480a501a2 0x49c00080248083 0x406c835d069e))) (q (q (w 0x1544572846d004b 0x1161de8c728087 0x382c023c00106a9 0x41cd4049807a) (w 0x1360008e328097 0x2d32027c001125d 0x444b40538002 0x15e00083ca80ab)) (q (w 0xeca02cc0010acd 0x403e405f8002 0x600080ec80c7 0x19e0b681730069) (w 0x5e2035c2970069 0x3ee2036c439002e 0x84c67d406f831e 0x1ce109852a80e3))))))))) (q (q (q (q (q (q (q (w 0x9203ac213180d 0xd2c2494077834a 0x12a01ac03500a6 0x14b40ea404b86d6) (w 0x1e600b802a80a7 0x11203ec3b90271 0x11601e8c97008e 0x95c022408385be)) (q (w 0x2260f88044810b 0x112046c1fb0089 0x46c022408f878a 0x24e08c80448123) (w 0x79a04ac2f50089 0x17402240978106 0x26e558804480bb 0x112050c4fb0089))) (q (q (w 0x1cc02240a58a06 0x206040804480e7 0x112053c4a90089 0x30c402240a98f52) (w 0x2ce2bd80448157 0x11202fc05f0089 0x20c03440bb9bba 0x20e1db804480d3)) (q (w 0x112043c0870089 0x19402240bf8866 0xe601c804480cb 0x942000c0010089) (w 0x41d43dd404580d2 0x31e3d080c30e0a 0x15a064c42f1511 0x2a4779404d809a)))) (q (q (q (w 0x6a02bcf550a62 0xef47a740a98d7a 0x2c15489f301a3 0x32e065840481ab) (w 0xc6a057c3b9015d 0x32a06ec2af0602 0x5a474940cb86a6 0x2734150803681bf)) (q (w 0x5646bb8d75081e 0x34c0394037804e 0x2fc00080270072 0x252000c00b001a) (w 0x214050851b079e 0x3cc28482d70bca 0xe60bb840f0a1a 0xe401b8e8f0815))) (q (q (w 0xfb201bc001004e 0xe401b8073813a 0x62078001004e 0x153c1e0836300e1) (w 0x10341e140378016 0x197c45789e9010b 0xdc6bb83190cba 0x104c296853701b2)) (q (w 0x2b4c2f385e90b16 0x2560008017017a 0x17a42c5852d0109 0x27a432e88af0bce) (w 0x2b4c6bb83190cbe 0x404a8021002e 0xd444df4085817a 0xf0473d8071012b))))) (q (q (q (q (w 0x2dc01f800b0a9e 0x1ed45ed90248143 0x92c09c83b90e82 0xffa069cad31aee) (w 0x2ec00381bd012a 0xf0473d80a1014a 0x5645e080d30a9e 0xfc0058085016e)) (q (w 0x60c3f440858002 0x1cb43f187dd0dc2 0x1d140348264812b 0x1b5c39c87291d02) (w 0x30404a89cd0ba6 0x21401d80b702b2 0xee0008ad3007e 0x1cb43d084870fd1))) (q (q (w 0x162c48c843080d3 0x108c1d68a2b013a 0x22bc32d8889000a 0x5c01583190cba) (w 0xec002805100d2 0x146005800115a6 0x5c0288aa90179 0x1a603486e080a3)) (q (w 0x1d12042c9cd0115 0x27343a0873f1162 0x2165698069010a 0x58403d8af70055) (w 0x14405b8159010a 0x4005803b000a 0x14c108400180be 0x794100826d13d2)))) (q (q (q (w 0x2c3c495861b0302 0x2c267814513b6 0x1b9c15387a68077 0x2eac066861880a3) (w 0xfc73d87a10fde 0x6600c831880a7 0xfc73d89cd00a5 0x1846a789f280a7)) (q (w 0x35d418c865b1112 0x2f4005800d00d2 0x1a669c80bc80c3 0x1ee0058d4f13b5) (w 0xf8c18682a705f1 0x1ee02880bd00f6 0x21636b82a70e51 0x4030806900f6))) (q (q (w 0x27c8074061801a 0x1a639687a10dc2 0x1cfa030c03d00c1 0x273436b87291a22) (w 0x32c379407b8016 0x25842fe800b054e 0x60c3d9408b8d4e 0x22c04ac7ad0dba)) (q (w 0x14404281450c32 0x18405b815900f6 0x186006800b00d2 0x1cb43d08149201d) (w 0x5244e240698016 0x1a400089cd00f7 0x46be800d00c2 0x22c06286e8813b)))))) (q (q (q (q (q (w 0x222432d80c7054e 0x403d81450c32 0x34034809d00a2 0x1a404e808500c2) (w 0x37fa000c061001a 0x17c0004051807a 0x9c6a280bc8003 0x1232013c0271a7a)) (q (w 0x3a3c551844f0156 0x5dc01c85150a3e 0xb6c0144015802a 0x9c00a8d47103e) (w 0x226429e40018002 0x1eb46a6885310b2 0x1974006807d0016 0x2b4c02880bd0632))) (q (q (w 0x11443b40158002 0x1ed437a8027872e 0x92c01f81390772 0x73c43b40298016) (w 0x92c014807d0dea 0x5405b8bc1001a 0xf400580510002 0xe200ac4950003)) (q (w 0xf8a014c40f00e6 0xa401cc20f019e 0x340288015016e 0x271200ac00b0002) (w 0xf400a81550052 0x295441540158002 0x197c4f483bd104a 0x27ca014c0bd0632)))) (q (q (q (w 0x140148045841e 0x14401e80170016 0xa600a8ad30002 0x28c01380d112b1) (w 0x9e2e9800b007e 0x13cc18c888701c1 0x1b9c37c86f50de6 0x9e0058039004e)) (q (w 0x49402b80750ad1 0x151c0058531003a 0x2c1078958803b 0x9c00e83e30146) (w 0x1440028029016e 0x7600a8ad30002 0x2f3c21180791df9 0x1ed2013c7b90dba))) (q (q (w 0x343d98027007a 0x40288015003a 0x1c2000c04700be 0x80c1af8ba70066) (w 0xf0427284890176 0x562a8805f0016 0x23c06b836d04e9 0x5405280550176)) (q (w 0x382a00ac5510782 0xeb4015401d807a 0x21c00b85e90a6e 0x1b9a00bc01d0002) (w 0x734373401d815e 0xa67b1800a804f 0xae01e8d730179 0x3aec01580290039))))) (q (q (q (q (w 0x358401e80bd001a 0x76000803d0062 0x27c1078243203d 0x9a413240298016) (w 0xae3b8861912c2 0x1a9c01580cb10a5 0x1dc430c85fd12c2 0xc405b8a470016)) (q (w 0x1e9a013c0270002 0xf46ba8027012a 0xc400e8159016e 0x125400ec00d0002) (w 0xc40148d7c804f 0xc40628027138a 0x7400680170002 0x7601e8fbc802f))) (q (q (w 0x74013c0cb0015 0x18642fe89610d4e 0x3d3c4ed401d8ee2 0x1a9c01340298062) (w 0x186437985fd12c2 0x2c0148bab003a 0xc400b8159016e 0xf46cd8001001a)) (q (w 0x4018803d1f5a 0x11c0364017808e 0x34f41de8002803b 0x11c01e801d010e) (w 0x19c00040038002 0x74043804c803b 0x40b680810006 0x1072000c0170092)))) (q (q (q (w 0x4058819f0a72 0x5e1a280c88007 0x764e682a90e15 0xc20a85370839) (w 0x2f46b780278002 0x2c10789da8053 0x35f44e280b7015a 0x9e00680270052)) (q (w 0x1fac69b80151ad9 0x23469940298fc6 0x11b401b806f01b2 0x153c1e080210106) (w 0x14c154803a8043 0x2dc01f8e7b015a 0x540148d610042 0x2b40294015804e))) (q (q (w 0x2dc00a87b507f6 0xfc73d80270042 0x407c1548018802b 0x5402d80b7015a) (w 0x9c01f8e7b0052 0x2a00ac015138a 0x866aa80198e16 0x102014c0d51105)) (q (w 0x1a9c4bc84d90286 0x213447486390c7a 0xe7c43887771ece 0x12e40ad81e5030a) (w 0x264014804300ee 0x5401380010042 0x62010c00b1af2 0x2dc0568d55015a))))))) (q (q (q (q (q (w 0x9c00a80210033 0x2a449540219af2 0x2c2e98023139a 0xa63dc87af0e9a) (w 0x42426a81af00fd 0x8c48a86ad021a 0x79400080db0016 0x10c03b84b902b6)) (q (w 0x1ebc3a6800107fa 0x542015c0990f66 0x1a74365843f08ce 0x2dc4bb83bf0046) (w 0x13cc64380290056 0x1eb43d587b30f72 0x35e4010874d0f5e 0x9c00a800b007e))) (q (q (w 0x14f432e40218ba6 0xc640d6802389e6 0x1ca41e8873f0e8a 0x5401380210e5a) (w 0x409405b40218016 0x2f43da83fb17b6 0xb8a014c00b0e82 0xaa418c820f0046)) (q (w 0x27146b6800b203e 0x9c00a80290042 0xe2c3b2401580be 0x14d46e785270096) (w 0x151c00088c30112 0x12c1c5893e8043 0x22429a8dcf0a4e 0x2d401085c90efa)))) (q (q (q (w 0x110405883890a8e 0xaa402240218002 0x9e0058023a03e 0x312200ac03d0029) (w 0x22d4012839900c6 0x2d40aa855116aa 0x34000844d002e 0x966ab80b6802f)) (q (w 0x1134001820f002e 0x5e006800b0002 0x5c01280210929 0xc006800b041e) (w 0xc4e28001089a 0x5e00a8001089a 0x2c02c8f650e11 0x1fa43f081ad0002))) (q (q (w 0x54002800b0f42 0x421d80788043 0x5c00a80050032 0xbc54b40198042) (w 0x14c404b85e90a4e 0x17d43da86310a8e 0xc6477b81e50036 0xc5c06e83050432)) (q (w 0x1eec4f4863b0cb6 0x331c2e4861b1112 0x1ee406187b30e0a 0x643a687af0f56) (w 0x5c00a80050016 0x50400840198042 0x72008c0010876 0x2c00880b7015a))))) (q (q (q (q (w 0x140134011800a 0x5c01080190022 0x6bc0164011802a 0x18ec0c9821b0c12) (w 0x186c18283010562 0x36c6638c951696 0x1ee43d7874d0002 0x1c14081800b0f66)) (q (w 0x8400887ab0186 0x4600a8017000a 0xe000844d0005 0x5400183d113e5) (w 0x39ec39f81ad0e5a 0x2c0088729007e 0xe02f80111afa 0x462a880651891))) (q (q (w 0x1240b5804f00d5 0x200ac0010006 0x5e00180491f12 0x5c6b680231389) (w 0x3600a800b001a 0xb0c0be80bf000d 0xebc00f80910126 0x17405c80b30536)) (q (w 0xe0008003001a 0x200c05685c912fd 0x2dc6a089db077a 0x35f40188005041e) (w 0x1240ba86b3010e 0x1e00580030002 0x16411c89b5014d 0xc0248fcd02ea)))) (q (q (w 0x3542003c0070002 0x1240ba86b3010e 0x42005c0030002 0x26c0058d3d01be) (w 0x5d43598087000e 0xd400180010092 0x14359833f010e 0x204000804902ea)) (q (w 0x24000c003000e 0x1600780008007 0x1fd2003c0130001 0x400180071be2) (w 0x23803d000a 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h6 h7 h8 h16 h24 h59 h61 h94 h95 h109 h117 h123 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2577069 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4086,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1081 18),(R (R Z2193 u47 47) u59 59),Z3337⟩,⟨(R u65 Z449 65),Z1341,Z2369,Z3686⟩,⟨Z621,Z1512,Z2682,Z3942⟩,⟨(R u18 (R u1 Z833 1) 18),Z1854,Z2958,Z4018⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4106,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1161,(R Z2222 u123 123),Z3488⟩,⟨Z519,Z1394,(R Z2430 u109 109),Z3773⟩,⟨(R Z670 u109 109),(R (R (R Z1654 u94 94) u95 95) u128 128),(R u117 Z2745 117),Z3959⟩,⟨(R u82 Z910 82),(R (R (R Z1984 u7 7) u47 47) u55 55),Z3013,Z4035⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4124 u109 109),(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1232 u72 72),Z2259,Z3560⟩,⟨Z548,Z1427,(R u34 (R u18 Z2551 18) 34),Z3849⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u98 Z1732 98),Z2795,Z3977⟩,⟨Z961,(R u40 (R u8 Z2026 8) 40),(R (R Z3120 u123 123) u128 128),Z4052⟩⟩,⟨⟨⟨(R Z349 u72 72),Z4147,(R Z349 u72 72),(R Z349 u72 72)⟩,Z1280,(R u61 Z2295 61),Z3618⟩,⟨Z595,(R u61 Z1454 61),Z2630,Z3925⟩,⟨(R Z776 u95 95),Z1779,Z2892,Z3996⟩,⟨(R u82 Z1011 82),(R u34 Z2122 34),Z3220,(R Z4069 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4092,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1108 82),Z2198,Z3357⟩,⟨Z486,(R (R Z1364 u31 31) u59 59),Z2375,Z3719⟩,⟨Z631,Z1516,Z2692,Z3946⟩,⟨(R u82 (R u65 Z859 65) 82),(R u117 Z1888 117),(R (R Z2964 u123 123) u125 125),Z4022⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4111,(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1180 u95 95),Z2230,Z3495⟩,⟨Z529,Z1401,Z2465,Z3789⟩,⟨Z701,Z1659,(R (R u117 Z2751 117) u125 125),Z3964⟩,⟨Z917,(R Z2005 u104 104),Z3071,Z4039⟩⟩,⟨⟨⟨Z293,(R Z4129 u109 109),Z293,Z293⟩,Z1247,Z2266,Z3577⟩,⟨Z555,Z1432,(R u98 (R u82 Z2583 82) 98),Z3861⟩,⟨Z752,(R u98 Z1739 98),(R u127 Z2837 127),Z3981⟩,⟨Z965,Z2065,(R u63 (R u61 Z3127 61) 63),Z4056⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4151,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u18 Z1296 18),Z2331,Z3633⟩,⟨Z603,(R u61 Z1466 61),(R Z2642 u123 123),Z3929⟩,⟨Z809,Z1789,(R (R Z2909 u104 104) u128 128),Z4003⟩,⟨Z1051,(R u98 Z2145 98),(R (R (R Z3227 u94 94) u125 125) u128 128),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4098,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1126 u94 94),Z2207,Z3439⟩,⟨Z498,Z1370,(R Z2379 u109 109),Z3745⟩,⟨Z646,(R (R (R Z1627 u16 16) u24 24) u31 31),Z2697,Z3950⟩,⟨(R u18 Z890 18),(R u40 (R u34 Z1917 34) 40),Z2992,Z4026⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4115,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1213,Z2250,Z3517⟩,⟨Z539,Z1412,(R Z2484 u128 128),Z3813⟩,⟨Z719,(R u34 (R u1 Z1669 1) 34),(R u117 Z2781 117),Z3968⟩,⟨Z941,(R Z2009 u104 104),(R Z3095 u59 59),Z4043⟩⟩,⟨⟨⟨Z341,Z4134,Z341,Z341⟩,Z1264,Z2270,Z3586⟩,⟨Z559,Z1438,Z2604,Z3875⟩,⟨Z761,Z1746,(R u127 (R u117 Z2846 117) 127),Z3985⟩,⟨(R u18 Z972 18),Z2089,(R u63 (R u61 Z3140 61) 63),Z4061⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4156,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u18 Z1308 18),Z2341,Z3642⟩,⟨(R Z613 u68 68),(R (R (R Z1496 u94 94) u95 95) u125 125),Z2647,Z3933⟩,⟨Z816,Z1794,(R u61 Z2918 61),Z4010⟩,⟨(R u117 Z1058 117),(R u98 Z2154 98),Z3317,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4102,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),(R Z2217 u123 123),Z3463⟩,⟨Z512,(R (R Z1389 u95 95) u123 123),(R u127 Z2418 127),Z3762⟩,⟨Z656,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R u117 Z2732 117),Z3954⟩,⟨(R u82 Z903 82),(R u98 Z1948 98),Z2998,Z4031⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4120,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1226,Z2255,Z3539⟩,⟨Z544,Z1423,Z2488,Z3829⟩,⟨(R Z723 u94 94),(R u98 (R u65 Z1695 65) 98),(R u117 Z2788 117),Z3972⟩,⟨Z951,(R u40 Z2019 40),Z3113,Z4048⟩⟩,⟨⟨⟨Z345,Z4139,Z345,Z345⟩,Z1271,(R u61 Z2282 61),Z3613⟩,⟨Z564,Z1442,(R (R Z2620 u55 55) u59 59),Z3921⟩,⟨(R Z771 u95 95),(R Z1769 u36 36),(R u127 Z2852 127),Z3992⟩,⟨(R u82 Z998 82),(R Z2112 u109 109),(R u61 Z3184 61),Z4065⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4164,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u82 Z1328 82),Z2345,Z3670⟩,⟨(R Z617 u68 68),Z1501,Z2678,Z3938⟩,⟨(R Z825 u72 72),(R u98 Z1828 98),(R u61 Z2931 61),Z4014⟩,⟨(R u117 Z1065 117),(R u98 Z2161 98),Z3327,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4089,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1083 18),(R (R Z2195 u47 47) u59 59),Z3339⟩,⟨(R u65 Z450 65),Z1343,Z2370,Z3688⟩,⟨Z622,Z1513,Z2683,Z3943⟩,⟨(R u18 (R u1 Z836 1) 18),Z1867,(R (R Z2959 u123 123) u125 125),Z4019⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4107,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1176 u95 95),Z2223,Z3489⟩,⟨Z522,Z1395,Z2435,Z3774⟩,⟨Z671,(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R u117 Z2747 117) u125 125),Z3960⟩,⟨(R u82 Z912 82),Z1995,Z3015,Z4036⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4125 u109 109),(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1233 u72 72),Z2261,Z3561⟩,⟨Z550,Z1428,(R u34 (R u18 Z2557 18) 34),Z3854⟩,⟨(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47),(R u98 Z1735 98),Z2799,Z3978⟩,⟨Z962,(R u40 (R u8 Z2027 8) 40),(R (R Z3122 u123 123) u128 128),Z4053⟩⟩,⟨⟨⟨(R Z350 u72 72),Z4148,(R Z350 u72 72),(R Z350 u72 72)⟩,Z1282,(R u61 Z2296 61),Z3619⟩,⟨Z597,(R u61 Z1456 61),Z2633,Z3926⟩,⟨Z804,Z1780,Z2898,(R Z3997 u109 109)⟩,⟨(R Z1021 u68 68),(R u34 Z2126 34),(R (R Z3224 u125 125) u128 128),Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4095,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1109 82),Z2200,Z3412⟩,⟨Z488,(R (R Z1366 u31 31) u59 59),(R Z2376 u109 109),Z3721⟩,⟨Z632,Z1522,Z2693,Z3947⟩,⟨(R u82 (R u65 Z862 65) 82),(R u117 Z1894 117),Z2965,Z4023⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4112,(R Z139 u68 68),(R Z139 u68 68)⟩,(R Z1181 u95 95),Z2233,Z3496⟩,⟨Z530,Z1403,Z2468,Z3791⟩,⟨Z704,(R u34 (R u1 Z1663 1) 34),(R (R u117 Z2752 117) u125 125),Z3965⟩,⟨Z934,(R Z2006 u104 104),(R (R Z3092 u59 59) u64 64),(R Z4040 u109 109)⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),(R Z4130 u109 109),(R (R Z295 u66 66) u72 72),(R (R Z295 u66 66) u72 72)⟩,Z1248,Z2267,Z3578⟩,⟨Z556,Z1433,(R u98 (R u82 Z2586 82) 98),Z3864⟩,⟨Z754,(R u98 Z1740 98),(R u127 Z2840 127),Z3982⟩,⟨Z966,Z2067,(R u63 (R u61 Z3128 61) 63),Z4057⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4152,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1297 18),Z2332,Z3635⟩,⟨Z604,(R u61 Z1467 61),(R Z2644 u123 123),(R Z3930 u109 109)⟩,⟨Z810,Z1790,(R (R Z2910 u104 104) u128 128),Z4004⟩,⟨Z1052,(R u98 Z2148 98),(R (R Z3229 u94 94) u128 128),Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4099,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1129,Z2209,Z3452⟩,⟨Z501,Z1375,(R Z2380 u109 109),Z3756⟩,⟨Z647,(R (R (R Z1628 u24 24) u31 31) u64 64),Z2699,(R Z3951 u109 109)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1936 98),Z2994,Z4027⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4116,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1215,Z2252,Z3521⟩,⟨Z541,Z1413,(R (R Z2485 u104 104) u128 128),Z3823⟩,⟨(R Z720 u94 94),(R u98 (R u65 Z1689 65) 98),(R u117 Z2782 117),Z3969⟩,⟨Z948,Z2010,(R (R Z3096 u59 59) u64 64),Z4044⟩⟩,⟨⟨⟨Z342,Z4135,Z342,Z342⟩,Z1265,Z2271,Z3601⟩,⟨Z560,Z1439,(R (R Z2615 u55 55) u59 59),Z3881⟩,⟨Z763,Z1763,(R u127 (R u117 Z2847 117) 127),Z3986⟩,⟨(R u18 (R u4 Z984 4) 18),Z2093,Z3177,Z4062⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4157,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1316 82),Z2342,Z3644⟩,⟨Z614,(R (R (R Z1497 u94 94) u95 95) u125 125),Z2652,Z3934⟩,⟨Z819,Z1795,(R u61 Z2919 61),Z4011⟩,⟨(R u117 Z1059 117),(R u98 Z2157 98),Z3319,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4103,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),(R Z2219 u123 123),Z3464⟩,⟨Z513,(R (R Z1390 u95 95) u123 123),(R u127 Z2425 127),Z3763⟩,⟨Z658,(R (R (R Z1632 u16 16) u24 24) u64 64),(R u117 Z2733 117),Z3955⟩,⟨(R u82 Z906 82),(R u98 Z1950 98),Z3001,Z4032⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4121,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1229 u72 72),Z2256,Z3540⟩,⟨Z545,Z1424,(R Z2513 u53 53),Z3830⟩,⟨Z724,(R (R u34 (R Z1729 u2 2) 34) u36 36),(R u117 Z2789 117),Z3973⟩,⟨Z952,(R u40 (R u8 Z2020 8) 40),Z3117,Z4049⟩⟩,⟨⟨⟨Z346,Z4140,Z346,Z346⟩,Z1273,Z2283,Z3614⟩,⟨Z565,Z1444,Z2621,Z3922⟩,⟨(R Z773 u95 95),(R Z1770 u36 36),Z2859,Z3993⟩,⟨(R u82 Z1000 82),(R Z2115 u109 109),(R u61 Z3186 61),Z4066⟩⟩,⟨⟨⟨(R u65 Z443 65),Z4165,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1329 82),Z2354,Z3680⟩,⟨Z618,Z1502,Z2679,Z3939⟩,⟨(R Z827 u72 72),(R u98 Z1839 98),Z2946,Z4015⟩,⟨(R u117 Z1069 117),(R u98 Z2163 98),Z3328,(R Z4083 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4090,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1094 18),(R (R Z2196 u47 47) u59 59),Z3341⟩,⟨(R u65 Z452 65),Z1349,Z2371,Z3704⟩,⟨Z628,Z1514,Z2690,Z3944⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1877 u53 53),(R (R Z2960 u123 123) u125 125),Z4020⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4108,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1177 u95 95),Z2224,Z3491⟩,⟨Z524,Z1399,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3784⟩,⟨(R (R Z695 u6 6) u16 16),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R u117 Z2748 117) u125 125),Z3962⟩,⟨(R u82 Z914 82),Z1999,Z3016,Z4037⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4126 u109 109),(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1234 u72 72),Z2262,Z3572⟩,⟨Z551,Z1429,(R u34 (R u18 Z2561 18) 34),Z3858⟩,⟨(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47),(R u98 Z1736 98),Z2805,Z3979⟩,⟨Z963,(R u40 (R u8 Z2031 8) 40),(R Z3123 u128 128),Z4054⟩⟩,⟨⟨⟨(R Z351 u72 72),Z4149,(R Z351 u72 72),(R Z351 u72 72)⟩,Z1285,Z2329,Z3620⟩,⟨Z598,(R u61 Z1457 61),Z2636,Z3927⟩,⟨Z806,Z1781,(R (R Z2906 u104 104) u128 128),(R Z3998 u109 109)⟩,⟨Z1023,(R u34 Z2135 34),(R (R (R Z3225 u94 94) u125 125) u128 128),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4096,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1115 82),Z2201,Z3424⟩,⟨Z491,(R (R Z1367 u31 31) u59 59),(R Z2377 u109 109),Z3722⟩,⟨Z633,Z1525,Z2695,Z3948⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1900 u109 109),Z2966,(R Z4024 u109 109)⟩⟩,⟨⟨⟨(R (R u4 (R Z165 u2 2) 4) u36 36),Z4113,(R (R u4 (R Z165 u2 2) 4) u36 36),(R (R u4 (R Z165 u2 2) 4) u36 36)⟩,Z1210,Z2235,Z3505⟩,⟨Z531,Z1404,Z2474,Z3792⟩,⟨Z710,(R u34 (R u1 Z1666 1) 34),Z2753,Z3966⟩,⟨Z935,(R Z2007 u104 104),(R (R Z3093 u59 59) u64 64),Z4041⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),(R Z4131 u109 109),(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,Z1260,Z2268,Z3579⟩,⟨Z557,Z1436,(R u98 (R u82 Z2587 82) 98),Z3866⟩,⟨Z757,(R u98 Z1742 98),(R u127 Z2841 127),Z3983⟩,⟨Z967,Z2076,(R u63 (R u61 Z3136 61) 63),Z4058⟩⟩,⟨⟨⟨(R u1 Z423 1),Z4154,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1299 18),Z2333,Z3639⟩,⟨Z610,Z1490,(R Z2645 u123 123),Z3931⟩,⟨Z813,Z1791,(R (R Z2911 u104 104) u128 128),Z4006⟩,⟨(R u117 Z1053 117),(R u98 Z2151 98),(R u127 Z3260 127),Z4076⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4100,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R (R (R Z1150 u7 7) u24 24) u31 31),Z2211,Z3460⟩,⟨(R Z509 u66 66),Z1381,(R u127 Z2414 127),Z3758⟩,⟨Z650,(R (R (R Z1629 u16 16) u31 31) u64 64),(R u117 Z2727 117),Z3952⟩,⟨(R u82 Z901 82),(R u98 Z1937 98),Z2995,Z4028⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4117,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1217,Z2253,Z3524⟩,⟨Z542,Z1418,(R (R Z2486 u104 104) u128 128),Z3826⟩,⟨(R Z721 u94 94),(R u98 (R u65 Z1692 65) 98),(R u117 Z2783 117),Z3970⟩,⟨Z949,(R u40 Z2013 40),Z3111,Z4046⟩⟩,⟨⟨⟨Z343,Z4137,Z343,Z343⟩,Z1267,Z2273,Z3602⟩,⟨Z561,Z1440,(R (R Z2616 u55 55) u59 59),Z3918⟩,⟨Z765,Z1766,(R u127 Z2849 127),Z3987⟩,⟨(R u18 Z985 18),Z2100,(R u61 Z3182 61),Z4063⟩⟩,⟨⟨⟨(R u65 Z437 65),Z4162,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1322 82),Z2343,Z3645⟩,⟨(R Z615 u68 68),(R (R Z1498 u94 94) u125 125),(R Z2671 u36 36),Z3936⟩,⟨Z822,Z1796,Z2922,Z4012⟩,⟨Z1063,(R u98 Z2158 98),Z3321,Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4104 u109 109),(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R (R Z1155 u7 7) u31 31) u55 55),(R Z2220 u123 123),Z3465⟩,⟨Z517,(R (R Z1392 u95 95) u123 123),(R u127 Z2427 127),Z3764⟩,⟨(R Z666 u109 109),Z1649,(R u117 Z2736 117),Z3957⟩,⟨(R u82 Z907 82),(R Z1955 u104 104),Z3003,Z4033⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4122,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1230,Z2257,Z3542⟩,⟨Z546,Z1425,(R u117 Z2525 117),Z3832⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),(R u98 Z1730 98),Z2793,Z3974⟩,⟨Z953,(R u40 (R u8 Z2021 8) 40),(R (R Z3118 u123 123) u128 128),Z4050⟩⟩,⟨⟨⟨(R Z347 u72 72),Z4142,(R Z347 u72 72),(R Z347 u72 72)⟩,Z1274,(R u61 Z2286 61),Z3616⟩,⟨(R Z588 u16 16),Z1446,Z2623,Z3923⟩,⟨(R Z774 u95 95),Z1777,(R (R (R Z2881 u24 24) u55 55) u64 64),Z3994⟩,⟨(R u82 Z1007 82),Z2117,(R u61 Z3187 61),Z4067⟩⟩,⟨⟨⟨(R u65 Z446 65),Z4166,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1334 82),Z2367,Z3683⟩,⟨Z619,Z1503,Z2680,Z3940⟩,⟨(R Z828 u72 72),(R (R Z1850 u68 68) u104 104),Z2947,Z4016⟩,⟨Z1070,Z2170,Z3333,(R Z4084 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4091,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1103 82),Z2197,Z3352⟩,⟨(R Z484 u2 2),(R (R Z1363 u31 31) u59 59),Z2374,Z3716⟩,⟨Z630,Z1515,Z2691,Z3945⟩,⟨(R u18 (R u1 Z840 1) 18),(R u117 Z1881 117),(R (R Z2961 u123 123) u125 125),Z4021⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4110,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1179 u95 95),Z2229,Z3493⟩,⟨Z525,Z1400,Z2462,Z3787⟩,⟨Z698,(R (R Z1657 u95 95) u128 128),(R (R u117 Z2750 117) u125 125),Z3963⟩,⟨(R u82 (R Z916 u66 66) 82),Z2002,Z3017,Z4038⟩⟩,⟨⟨⟨Z282,(R Z4127 u109 109),Z282,Z282⟩,Z1235,Z2265,Z3575⟩,⟨Z554,Z1430,(R u98 (R u82 Z2577 82) 98),Z3860⟩,⟨Z751,(R u98 Z1737 98),(R u127 (R u117 Z2834 117) 127),Z3980⟩,⟨Z964,Z2064,(R u63 (R u61 Z3125 61) 63),(R Z4055 u109 109)⟩⟩,⟨⟨⟨Z352,Z4150,Z352,Z352⟩,Z1286,Z2330,Z3632⟩,⟨Z601,(R u61 Z1465 61),(R Z2641 u123 123),Z3928⟩,⟨Z807,Z1782,(R Z2907 u128 128),Z4000⟩,⟨(R Z1048 u53 53),(R u34 Z2137 34),(R (R (R Z3226 u94 94) u125 125) u128 128),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4097,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1121 82),Z2203,Z3434⟩,⟨Z497,Z1369,(R Z2378 u109 109),Z3724⟩,⟨Z634,Z1606,Z2696,Z3949⟩,⟨(R u82 (R u65 Z866 65) 82),(R u40 (R u34 Z1916 34) 40),Z2990,Z4025⟩⟩,⟨⟨⟨Z194,(R Z4114 u109 109),Z194,Z194⟩,Z1212,Z2242,Z3506⟩,⟨Z536,Z1407,(R (R Z2482 u104 104) u128 128),Z3800⟩,⟨(R Z718 u94 94),(R u34 (R u1 Z1668 1) 34),(R Z2778 u53 53),Z3967⟩,⟨Z936,(R Z2008 u104 104),(R (R Z3094 u59 59) u64 64),Z4042⟩⟩,⟨⟨⟨Z340,(R Z4132 u109 109),Z340,Z340⟩,Z1262,Z2269,Z3582⟩,⟨Z558,Z1437,Z2594,Z3868⟩,⟨Z759,(R u98 (R Z1745 u66 66) 98),(R u127 (R u117 Z2843 117) 127),Z3984⟩,⟨Z970,Z2077,(R u63 (R u61 Z3137 61) 63),Z4059⟩⟩,⟨⟨⟨(R u1 Z424 1),Z4155,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1303 18),Z2339,Z3641⟩,⟨(R Z612 u68 68),(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z2646 u123 123),Z3932⟩,⟨Z815,Z1792,Z2912,Z4009⟩,⟨Z1057,(R u98 Z2152 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4077⟩⟩⟩,⟨⟨⟨⟨Z88,Z4101,Z88,Z88⟩,(R (R (R Z1151 u24 24) u31 31) u55 55),Z2214,Z3462⟩,⟨(R Z510 u66 66),(R Z1388 u95 95),(R u127 Z2416 127),Z3760⟩,⟨Z652,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R u117 Z2730 117),Z3953⟩,⟨(R u82 Z902 82),(R u98 Z1938 98),Z2997,Z4030⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4118,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1223,Z2254,Z3536⟩,⟨Z543,Z1421,(R (R Z2487 u104 104) u128 128),Z3828⟩,⟨(R Z722 u94 94),(R u98 (R u65 Z1694 65) 98),(R u117 Z2787 117),(R Z3971 u109 109)⟩,⟨Z950,(R u40 Z2014 40),Z3112,Z4047⟩⟩,⟨⟨⟨Z344,Z4138,Z344,Z344⟩,Z1268,Z2275,Z3603⟩,⟨Z563,Z1441,(R (R Z2619 u55 55) u59 59),Z3919⟩,⟨Z768,(R Z1768 u36 36),(R u127 Z2850 127),Z3988⟩,⟨(R u82 Z997 82),Z2106,(R u61 Z3183 61),Z4064⟩⟩,⟨⟨⟨(R u65 Z440 65),Z4163,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1323 82),Z2344,Z3651⟩,⟨(R Z616 u68 68),(R (R Z1499 u95 95) u125 125),(R Z2673 u36 36),Z3937⟩,⟨(R Z824 u72 72),(R u98 Z1827 98),(R u61 Z2930 61),Z4013⟩,⟨(R u117 Z1064 117),(R u98 Z2160 98),Z3325,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4105,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1156,(R Z2221 u123 123),Z3467⟩,⟨Z518,(R (R Z1393 u95 95) u123 123),(R u127 Z2428 127),Z3765⟩,⟨(R Z669 u109 109),(R (R Z1653 u94 94) u95 95),(R u117 Z2739 117),Z3958⟩,⟨(R u82 Z909 82),Z1958,Z3004,Z4034⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4123,(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1231 u72 72),Z2258,Z3543⟩,⟨Z547,Z1426,Z2538,Z3848⟩,⟨(R (R (R Z746 u7 7) u16 16) u47 47),(R u98 Z1731 98),Z2794,Z3975⟩,⟨Z960,(R u40 Z2025 40),(R (R Z3119 u123 123) u128 128),Z4051⟩⟩,⟨⟨⟨(R Z348 u72 72),Z4146,(R Z348 u72 72),(R Z348 u72 72)⟩,Z1277,(R u61 Z2293 61),Z3617⟩,⟨Z592,Z1447,Z2627,Z3924⟩,⟨(R Z775 u95 95),Z1778,Z2889,Z3995⟩,⟨(R u82 Z1009 82),(R u34 Z2119 34),Z3196,Z4068⟩⟩,⟨⟨⟨(R u65 Z447 65),Z4167,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1337 u94 94),Z2368,Z3684⟩,⟨Z620,Z1504,Z2681,Z3941⟩,⟨(R Z829 u72 72),Z1852,Z2948,Z4017⟩,⟨Z1076,(R (R Z2191 u47 47) u59 59),Z3335,Z4085⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
