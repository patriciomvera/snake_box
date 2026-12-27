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
private def s2577073 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 128657222615126) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1071952929991475342) (lf 1777753) (lf 3309867)) (node (lf 10182981059645553156114) (lf 136901614297269) (lf 14967038159) (lf 3539313)) (node (lf 102815008792731) (lf 811075) (lf 130307900334251) (lf 117658348077086)) (node (lf 1876149) (lf 122609439694991) (lf 139104933028053) (lf 105565599039546))) (node (node (node (lf 13355835527) (lf 126458870415456) (lf 13355835527) (lf 13355835527)) (lf 63225878470707) (lf 136903762043033) (lf 3408193)) (node (lf 84023517438318590189256710) (lf 9150449853405433594008) (lf 133606435250403) (lf 85772107743256)) (node (lf 157232243359766) (lf 1630279) (lf 130307900154029) (lf 12885426211)) (node (lf 127005875298439) (lf 925793) (lf 136905573990584) (lf 13087801408))) (node (node (node (lf 112161730035853) (lf 131956831289446) (lf 112161730035853) (lf 112161730035853)) (lf 7852171285) (lf 6107586587) (lf 3440975)) (node (lf 118209782210711) (lf 12550840477) (lf 1612345298024710182) (lf 128653061865496)) (node (lf 999887088878043278) (lf 127007486173319) (lf 16040714415) (lf 100067235512366)) (node (lf 96218878664843) (lf 6241820693) (lf 1711436585663037532) (lf 14362894422))) (node (node (lf 3422740499) (lf 101717107957927) (lf 105181121517887267174711324) (lf 3490145)) (node (lf 7969822190145161576596) (lf 1581121) (lf 132506789404841) (lf 123155772080156)) (node (lf 319523) (lf 129206375243915) (lf 134706483585203) (lf 138550143057966)) (node (lf 1450157) (lf 1540278906820018198) (lf 3383707) (lf 16912449603)))) (node (node (node (node (lf 1597575) (lf 138552827412566) (lf 1597575) (lf 1597575)) (lf 132503030849705) (lf 53332287348761) (lf 3506479)) (node (lf 954862087519273109) (lf 101717107875993) (lf 1843297) (lf 3375481)) (node (lf 102815008776331) (lf 1859779) (lf 1071986469458690250) (lf 15369224222)) (node (lf 56628540203047) (lf 1071970524325265550) (lf 9298276040562678857908) (lf 117660227125306))) (node (node (node (lf 891803995751956615) (lf 136354475212896) (lf 891803995751956615) (lf 891803995751956615)) (lf 133603213615283) (lf 136904298930377) (lf 3522881)) (node (lf 118207768879251) (lf 3959840811) (lf 827491) (lf 100065759117336)) (node (lf 19193389078) (lf 56630687883271) (lf 8855504637150434525356) (lf 14362632278)) (node (lf 8486322024707295297670) (lf 50033618214931) (lf 1024107) (lf 123158187999296))) (node (node (node (lf 96217938911367) (lf 131957099724906) (lf 96217938911367) (lf 96217938911367)) (lf 16443154611) (lf 53332555817045) (lf 3227987)) (node (lf 7896026205551489900690) (lf 16980074653) (lf 128108608413863) (lf 138548666662936)) (node (lf 106113677910173) (lf 8486430125394151096454) (lf 132507057856689) (lf 13087653934)) (node (lf 129204227498123) (lf 16443416787) (lf 16980484317) (lf 15033983072))) (node (node (lf 10403094675) (lf 828762948696850582) (lf 123709890863261) (lf 3260771)) (node (lf 1269787) (lf 2621505) (lf 136905372803241) (lf 131951865233436)) (node (lf 1368227) (lf 1053954476615417994) (lf 134156727763122) (lf 13087719478)) (node (lf 166029410254886) (lf 122610110881991) (lf 3375385) (lf 123159127523406)))) (node (node (node (node (lf 1335443) (lf 15435874394) (lf 1335443) (lf 1335443)) (lf 864788446912544936) (lf 123709622509781) (lf 3326259)) (node (lf 30238650343447) (lf 136902151184565) (lf 123710025179297) (lf 3539321)) (node (lf 1279072873654468628) (lf 1745091) (lf 1071985919098699946) (lf 133051511095326)) (node (lf 96218610196615) (lf 6510207053) (lf 1693419988130136120) (lf 15369453626))) (node (node (node (lf 10403029131) (lf 16107044965) (lf 10403029131) (lf 10403029131)) (lf 133602945163411) (lf 9150593986187843240136) (lf 3293509)) (node (lf 100615582834823) (lf 12550824091) (lf 1908965) (lf 13087473688)) (node (lf 88521357582479) (lf 118211393167559) (lf 16175194343) (lf 1876131)) (node (lf 15637749927) (lf 133605092909203) (lf 942171) (lf 128655746220096))) (node (node (node (lf 783713206178758790) (lf 133057014022256) (lf 783713206178758790) (lf 783713206178758790)) (lf 1482901) (lf 51133398294557) (lf 3490135)) (node (lf 1253401) (lf 16980123821) (lf 1071984270166999206) (lf 100066027552796)) (node (lf 123708011454623) (lf 15638012103) (lf 132507124957360) (lf 123156980039726)) (node (lf 129205167022219) (lf 14564368533) (lf 3162371) (lf 15704342595))) (node (node (lf 12013723795) (lf 100617260679318) (lf 1135030266232471756) (lf 3457383)) (node (lf 50029859676187) (lf 12953526433) (lf 9150666052579048063144) (lf 10940039198)) (node (lf 1384611) (lf 14832738507) (lf 68727597867061) (lf 123157516910646)) (node (lf 97318524510375) (lf 122609976631447) (lf 3359007) (lf 131955220676686)))) (node (node (node (node (lf 2617434119) (lf 16643981402) (lf 2617434119) (lf 2617434119)) (lf 1080969475564880040) (lf 136904298930391) (lf 3506487)) (node (lf 47830836371475) (lf 136902151184537) (lf 123709958062240) (lf 3342715)) (node (lf 10805813397) (lf 1745101) (lf 132507057873101) (lf 11678277678)) (node (lf 127004935774343) (lf 925775) (lf 136905641107641) (lf 133053390143546))) (node (node (node (lf 11476885643) (lf 16644874360) (lf 11476885643) (lf 11476885643)) (lf 8929061900174174208146) (lf 6241869907) (lf 3293511)) (node (lf 118208171532435) (lf 12953542837) (lf 57731273252903) (lf 123155503644696)) (node (lf 122606218076303) (lf 118210990497927) (lf 16040943823) (lf 16241680498)) (node (lf 1400875) (lf 5973385299) (lf 745531) (lf 138551351017536))) (node (node (node (lf 927837191354310790) (lf 138554706460786) (lf 927837191354310790) (lf 927837191354310790)) (lf 1396146674501828646) (lf 53332555767837) (lf 3244381)) (node (lf 119307817394325) (lf 864793395117523100) (lf 1908841) (lf 13087506460)) (node (lf 123708011454617) (lf 50033081294923) (lf 7718330419) (lf 128654538260526)) (node (lf 7315234859) (lf 1761367) (lf 3449251) (lf 16241279043))) (node (node (lf 14161436819) (lf 66524279136281) (lf 1135028616360984732) (lf 3375473)) (node (lf 32437673615371) (lf 1597507) (lf 1925227) (lf 105563719991326)) (node (lf 1482921) (lf 1695823) (lf 136905641320629) (lf 131953610063926)) (node (lf 792729753094504590) (lf 999917878962176150) (lf 3490079) (lf 14362034262))))) (node (node (node (node (node (lf 1138823) (lf 131955757547606) (lf 1138823) (lf 1138823)) (lf 106114751783085) (lf 53332287348821) (lf 3359023)) (node (lf 99516071190675) (lf 106115288719529) (lf 14967038111) (lf 3309941)) (node (lf 102814874558611) (lf 1630403) (lf 130307900137643) (lf 10603937822)) (node (lf 1026919682631073954) (lf 122609439662223) (lf 139104933028021) (lf 12482797626))) (node (node (node (lf 11208417415) (lf 128657893703776) (lf 11208417415) (lf 11208417415)) (lf 92487031319405306755432466) (lf 136904298930389) (lf 3440961)) (node (lf 84023517546404981246148614) (lf 9150449853405433495704) (lf 8634112179769926238370) (lf 86871619387416)) (node (lf 157232243359766) (lf 56630687948871) (lf 139104396091597) (lf 12886237248)) (node (lf 6715398561535624495238) (lf 1728595) (lf 136904768684216) (lf 113262583201856))) (node (node (node (lf 96217938911371) (lf 133056342933606) (lf 96217938911371) (lf 96217938911371)) (lf 12416622771) (lf 6107521051) (lf 3457359)) (node (lf 118209782145159) (lf 16980074677) (lf 131407277777123) (lf 131951596797976)) (node (lf 999887088878010510) (lf 127008023044231) (lf 8855513644349823500462) (lf 102266258800686)) (node (lf 129204361732267) (lf 7852433429) (lf 139104664527069) (lf 737347))) (node (node (lf 5570256915) (lf 101717107957911) (lf 139103322218709) (lf 3514795)) (node (lf 972878684850667668) (lf 21475369016) (lf 136904835915977) (lf 15369207836)) (node (lf 352291) (lf 129206509461643) (lf 133605898215603) (lf 102266795671606)) (node (lf 15906250925) (lf 122610110882003) (lf 3293461) (lf 16913031292)))) (node (node (node (node (lf 1204363) (lf 15033172058) (lf 1204363) (lf 1204363)) (lf 132504104607919) (lf 66526426882073) (lf 3522863)) (node (lf 1237015) (lf 136901614297257) (lf 193520556802136) (lf 3424633)) (node (lf 711654513434574986) (lf 1459221260487196738) (lf 1071986469458690218) (lf 126454441230366)) (node (lf 56628003266567) (lf 1071978770998050958) (lf 2039929) (lf 12482986042))) (node (node (node (lf 1138699) (lf 138553498501216) (lf 1138699) (lf 1138699)) (lf 133602810945683) (lf 123709622395033) (lf 3547567)) (node (lf 87421443301511) (lf 3959840795) (lf 860261) (lf 102264782405656)) (node (lf 88521357615255) (lf 12027664488512300269574) (lf 9298226494919463764140) (lf 737315)) (node (lf 1384489) (lf 102158438020455122562727954) (lf 1024091) (lf 12885729344))) (node (node (node (lf 113810124955783) (lf 133056611369066) (lf 113810124955783) (lf 113810124955783)) (lf 1515701) (lf 53332555817037) (lf 3359063)) (node (lf 7896026202252887867526) (lf 12953493661) (lf 131407143526599) (lf 86871887822876)) (node (lf 123705863954589) (lf 8486466154191170060422) (lf 132507124990184) (lf 113261375242286)) (node (lf 102816082649227) (lf 14295916693) (lf 139104597410012) (lf 1876163))) (node (node (lf 12013707411) (lf 101167352135846) (lf 139103322218653) (lf 3309923)) (node (lf 17044376608787) (lf 21475369016) (lf 132506789159081) (lf 133051376877596)) (node (lf 1400995) (lf 1679437) (lf 1099011914909499570) (lf 113261912113206)) (node (lf 20267261994) (lf 122610110881943) (lf 3424537) (lf 15369617486)))) (node (node (node (node (lf 1597587) (lf 15704342618) (lf 1597587) (lf 1597587)) (lf 8855301943827497320616) (lf 136903762043093) (lf 3359031)) (node (lf 47830836387863) (lf 136901614280857) (lf 123709958095064) (lf 3187075)) (node (lf 156136825397274) (lf 1679561) (lf 1941613) (lf 136350046027806)) (node (lf 127005338443943) (lf 7583948877) (lf 1693419987324829752) (lf 126456320278586))) (node (node (node (lf 10403045515) (lf 16108003440) (lf 10403045515) (lf 10403045515)) (lf 133603213598867) (lf 8265118743802991411352) (lf 3342661)) (node (lf 118207768879239) (lf 12550758555) (lf 1941733) (lf 113259898847256)) (node (lf 122606352326807) (lf 127007486189767) (lf 16175194319) (lf 15436374118)) (node (lf 12416589993) (lf 963886882651390098) (lf 942139) (lf 131954281152576))) (node (node (node (lf 927828394254614662) (lf 136355548954736) (lf 927828394254614662) (lf 927828394254614662)) (lf 2007221) (lf 51133398229021) (lf 3539287)) (node (lf 10330573028832560988180) (lf 16980123805) (lf 1044962122311188646) (lf 102265050841116)) (node (lf 106113677893785) (lf 15638143177) (lf 132506990739632) (lf 11677769774)) (node (lf 6862972516324592599178) (lf 16443482325) (lf 3195139) (lf 15705071722))) (node (node (lf 14161207443) (lf 1515577) (lf 1008927826794610844) (lf 3506535)) (node (lf 50029725442067) (lf 12953460897) (lf 8855486620552901755048) (lf 95668115193886)) (node (lf 1417379) (lf 15906480331) (lf 112434676543674628493180980) (lf 15369420854)) (node (lf 97318524510351) (lf 118211661586583) (lf 3408159) (lf 133054732320846)))) (node (node (node (node (lf 4765048839) (lf 16912449626) (lf 4765048839) (lf 4765048839)) (lf 1080969475564863656) (lf 123709622509721) (lf 3522871)) (node (lf 30238650327047) (lf 136901614182553) (lf 123709823844512) (lf 3391869)) (node (lf 14832378013) (lf 1876173) (lf 132507057873069) (lf 12214255651)) (node (lf 100617059360903) (lf 7584096333) (lf 136904835801273) (lf 136351925076026))) (node (node (node (lf 13624369291) (lf 16912449637) (lf 13624369291) (lf 13624369291)) (lf 3557187605) (lf 51133398278171) (lf 3342663)) (node (lf 118209782145171) (lf 12953542829) (lf 1612345848116297798) (lf 10201374744)) (node (lf 122606218043535) (lf 127007083520135) (lf 16040943791) (lf 16643981347)) (node (lf 58827831894059) (lf 6241820755) (lf 13946297028757492023354) (lf 13825065027))) (node (node (node (lf 7600842271574514024582) (lf 138555109113976) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 1396146674501828630) (lf 68725987057741) (lf 3318163)) (node (lf 119309428072601) (lf 1135012671697354924) (lf 66528037642343) (lf 113260167282716)) (node (lf 864779649745649816) (lf 50033081278475) (lf 7718199347) (lf 131953073193006)) (node (lf 11879686315) (lf 1540279456911474758) (lf 3482023) (lf 16241942642))) (node (node (lf 7748434236364146507923) (lf 66524816023577) (lf 15101321431) (lf 3441009)) (node (lf 50029859659787) (lf 581699) (lf 7315742763) (lf 10603749406)) (node (lf 1876137) (lf 5302214727) (lf 139104664576213) (lf 133053121708086)) (node (lf 1071953480082866342) (lf 972895731106496662) (lf 3522847) (lf 123159664394326))))) (node (node (node (node (node (lf 1204359) (lf 133055269191766) (lf 1204359) (lf 1204359)) (lf 132503030849709) (lf 66526426882133) (lf 3440943)) (node (lf 117108525703317) (lf 106115288719513) (lf 14966972575) (lf 3342709)) (node (lf 102814874558603) (lf 1663171) (lf 131407411962027) (lf 123155906297886)) (node (lf 1368103) (lf 1071978770998051014) (lf 9150688575524852891828) (lf 13087752250))) (node (node (node (lf 13355901063) (lf 131956428636256) (lf 13355901063) (lf 13355901063)) (lf 102816619602099) (lf 123709622493337) (lf 3473729)) (node (lf 87421443301523) (lf 9150449853405299277976) (lf 8929260084949279064226) (lf 10939990040)) (node (lf 157232243359766) (lf 47834057990151) (lf 139104396091565) (lf 1597603)) (node (lf 8486285992611741450374) (lf 50033618231379) (lf 1121530463204868280) (lf 117660629778496))) (node (node (node (lf 113810124955787) (lf 136354877866086) (lf 113810124955787) (lf 113810124955787)) (lf 1482931) (lf 12765561280206010400794) (lf 3490127)) (node (lf 6715326495144419672198) (lf 12550774941) (lf 128108608643239) (lf 133051108442136)) (node (lf 999886538786652302) (lf 8486466157489772093634) (lf 1974385) (lf 105564793733166)) (node (lf 102815948431499) (lf 14564368595) (lf 16980549869) (lf 1597530))) (node (node (lf 5570453523) (lf 101717107859607) (lf 123709890928797) (lf 3539297)) (node (lf 972878685320454294) (lf 21475369016) (lf 136904835915945) (lf 126454307012636)) (node (lf 417827) (lf 1053955576194228418) (lf 134156727894226) (lf 105565330604086)) (node (lf 1941677) (lf 119311441748167) (lf 3162391) (lf 117661569302606)))) (node (node (node (node (lf 1335435) (lf 827482) (lf 1335435) (lf 1335435)) (lf 132504104607917) (lf 66526963769429) (lf 3277107)) (node (lf 17044108140563) (lf 136901614297241) (lf 123710025212121) (lf 3449251)) (node (lf 837755303000948874) (lf 1646787) (lf 1071986469458493610) (lf 128653464518686)) (node (lf 88859811120682653817520134) (lf 1071978770998018190) (lf 1693419988130267224) (lf 123157785346106))) (node (node (node (lf 2885902347) (lf 15436914790) (lf 2885902347) (lf 2885902347)) (lf 102816619585683) (lf 136904298930329) (lf 3178821)) (node (lf 100615985504407) (lf 3959775259) (lf 958565) (lf 105563317338136)) (node (lf 88521357615247) (lf 12027736546106338197510) (lf 9298240007367613317292) (lf 1335386)) (node (lf 11879653543) (lf 133605092925651) (lf 1024059) (lf 15369502784))) (node (node (node (lf 113811198697607) (lf 136355146301546) (lf 113811198697607) (lf 113811198697607)) (lf 12416622741) (lf 68725987057755) (lf 3424599)) (node (lf 7896026205551489900678) (lf 16980123829) (lf 131407143526567) (lf 10940022812)) (node (lf 106113677910169) (lf 8486466157489704943750) (lf 1085498367919587504) (lf 117659421818926)) (node (lf 129205167055019) (lf 14832836821) (lf 1958111) (lf 15435874371))) (node (node (lf 14161191059) (lf 101167352135830) (lf 139103053717661) (lf 3359079)) (node (lf 17044376608779) (lf 21475369016) (lf 136904835670185) (lf 136349911810076)) (node (lf 1466531) (lf 761933) (lf 133605831098546) (lf 117659958689846)) (node (lf 20267261990) (lf 119311441649815) (lf 3522841) (lf 126457662455886)))) (node (node (node (node (lf 873787397950750854) (lf 16107044954) (lf 873787397950750854) (lf 873787397950750854)) (lf 1080961229026328744) (lf 119311441764505) (lf 3424567)) (node (lf 47832447000599) (lf 106115288604825) (lf 1013431976714764448) (lf 3219847)) (node (lf 121506572230805) (lf 1745097) (lf 68727060930667) (lf 138549069316126)) (node (lf 100616656707719) (lf 7584096335) (lf 136905641238745) (lf 128655343566906))) (node (node (node (lf 11476787339) (lf 16241279077) (lf 11476787339) (lf 11476787339)) (lf 6863008549520194945170) (lf 9150562459341049888920) (lf 3162439)) (node (lf 118209782161559) (lf 102816351084699) (lf 2007269) (lf 117657945423896)) (node (lf 122606352326799) (lf 113812943986823) (lf 16175194287) (lf 15704809578)) (node (lf 15637815465) (lf 1089987672217763986) (lf 876635) (lf 133053792796736))) (node (node (node (lf 927837190347636870) (lf 138554572243056) (lf 927837190347636870) (lf 927837190347636870)) (lf 16443154581) (lf 68725718605853) (lf 3359067)) (node (lf 101715631349911) (lf 16980025501) (lf 1071984270166769830) (lf 105563585773596)) (node (lf 123705863938201) (lf 127557845983430) (lf 1990771) (lf 15369355310)) (node (lf 8633859947400709554314) (lf 14832803989) (lf 3293443) (lf 16107044931))) (node (node (lf 12013756563) (lf 35737953558553) (lf 1135030266232471708) (lf 3539303)) (node (lf 50031738724379) (lf 106115288670369) (lf 9150634525732254580904) (lf 100066161770526)) (node (lf 1482915) (lf 15906611405) (lf 139104933028083) (lf 126456051843126)) (node (lf 131403519221931) (lf 122609976533143) (lf 3440927) (lf 136353267253326)))) (node (node (node (node (lf 10134610055) (lf 15033213024) (lf 10134610055) (lf 10134610055)) (lf 1466419) (lf 136903762043081) (lf 3350935)) (node (lf 47830836371463) (lf 7084382990303170461848) (lf 1859683) (lf 3416479)) (node (lf 14832345237) (lf 1876181) (lf 139104127639757) (lf 12215148598)) (node (lf 127005875364007) (lf 794701) (lf 136905574121688) (lf 138550948364346))) (node (node (node (lf 13624500363) (lf 16913309820) (lf 13624500363) (lf 13624500363)) (lf 7852171315) (lf 6241869851) (lf 3342667)) (node (lf 100615985488007) (lf 12953542813) (lf 1612345848116297766) (lf 15369175064)) (node (lf 720663361889681550) (lf 127008023109831) (lf 16040911055) (lf 16644333688)) (node (lf 90068884532266470469812234) (lf 5704933397) (lf 2072701) (lf 13826023502))) (node (node (lf 3422724115) (lf 1396146674501730326) (lf 53332555702301) (lf 3375457)) (node (lf 828750302635278484) (lf 1135009372759752860) (lf 136905372803303) (lf 117658213859356)) (node (lf 1008894837821505688) (lf 99740291233316286277107722) (lf 134706483716307) (lf 133052584837166)) (node (lf 1417387) (lf 1540279456911474710) (lf 3514795) (lf 16643981379))) (node (node (lf 15944596496403) (lf 106115288719541) (lf 15101321423) (lf 3457393)) (node (lf 50031738740763) (lf 614467) (lf 131407546245347) (lf 13087522846)) (node (lf 1482925) (lf 183623744045126) (lf 139104664576181) (lf 136351656640566)) (node (lf 1071953480082866318) (lf 999917878962077846) (lf 3211559) (lf 15369683030))))) (node (node (node (node (node (lf 1335431) (lf 136353804124246) (lf 1335431) (lf 1335431)) (lf 106114751783081) (lf 66526963769431) (lf 3457327)) (node (lf 954862087519248530) (lf 136902151184567) (lf 1008928926440472734) (lf 3252619)) (node (lf 102815008776339) (lf 1728707) (lf 129207851638955) (lf 10604027934)) (node (lf 30239724199943) (lf 999912930287337614) (lf 9298262528114529304756) (lf 113262180548666))) (node (node (node (lf 13356032135) (lf 133055940280416) (lf 13356032135) (lf 13356032135)) (lf 133602945179827) (lf 136903762026649) (lf 3506497)) (node (lf 100615582834835) (lf 1531963) (lf 8929278099347788546210) (lf 95667712540696)) (node (lf 19193389082) (lf 56630151012359) (lf 139104127393965) (lf 13825761358)) (node (lf 8486322021408760414342) (lf 63228026216531) (lf 1024115) (lf 12885639232))) (node (node (node (lf 113811198697611) (lf 138553901154406) (lf 113811198697611) (lf 113811198697611)) (lf 12148170901) (lf 1810525) (lf 3539279)) (node (lf 7895918115861830975622) (lf 16980074669) (lf 131407277777063) (lf 136349643374616)) (node (lf 88521357631641) (lf 7896134315035445444742) (lf 202317723697256) (lf 11677491246)) (node (lf 129205167038635) (lf 14832804051) (lf 16980549853) (lf 15033172035))) (node (node (lf 10134659219) (lf 100617327796375) (lf 139103322218701) (lf 3162467)) (node (lf 972878685320454292) (lf 21475369016) (lf 136905372803273) (lf 128653330300956)) (node (lf 811043) (lf 927853687049044106) (lf 134156727894194) (lf 12214362166)) (node (lf 1433647) (lf 119311441748119) (lf 3211543) (lf 13825163342)))) (node (node (node (node (lf 1597579) (lf 1876058) (lf 1597579) (lf 1597579)) (lf 132504104607913) (lf 66526963769369) (lf 3309875)) (node (lf 17044108140551) (lf 106115288703129) (lf 123710025212065) (lf 3506553)) (node (lf 1286173) (lf 1679555) (lf 1062978719843958954) (lf 131951999451166)) (node (lf 100617059377319) (lf 8781650092016033906830) (lf 1693419988130267192) (lf 12483076154))) (node (node (node (lf 5033517067) (lf 15705350250) (lf 5033517067) (lf 5033517067)) (lf 133603213631667) (lf 136903761928345) (lf 3227973)) (node (lf 118208171548823) (lf 12550824107) (lf 1876195) (lf 10201096216)) (node (lf 122606352326811) (lf 12027736550504384708614) (lf 16175194347) (lf 15033720928)) (node (lf 12416524455) (lf 133604958691475) (lf 942187) (lf 126456722931776))) (node (node (node (lf 113811198828687) (lf 138554169589866) (lf 113811198828687) (lf 113811198828687)) (lf 16443187381) (lf 53332555816989) (lf 3473751)) (node (lf 7896026205551422750854) (lf 12953428125) (lf 1071984270166999238) (lf 95667980976156)) (node (lf 123705863954585) (lf 14564270279) (lf 132507124990128) (lf 11677679662)) (node (lf 129204361715851) (lf 16443449557) (lf 1949918) (lf 15436636262))) (node (node (lf 10403111059) (lf 101167352037526) (lf 139103053652125) (lf 3424615)) (node (lf 32437673631771) (lf 12953526449) (lf 9150666052579048063176) (lf 138548935098396)) (node (lf 1859747) (lf 893005) (lf 2007157) (lf 12214550582)) (node (lf 166029410254886) (lf 122609976631495) (lf 3391773) (lf 128656685744206)))) (node (node (node (node (lf 1105927) (lf 16241279066) (lf 1105927) (lf 1105927)) (lf 1080969475564880044) (lf 123709622509769) (lf 3473719)) (node (lf 30238650327059) (lf 136902151184553) (lf 123709958095008) (lf 3244411)) (node (lf 14832345243) (lf 1876169) (lf 139104396091627) (lf 11677319203)) (node (lf 127005875314855) (lf 794703) (lf 136905641238713) (lf 131953878499386))) (node (node (node (lf 13624270987) (lf 16242221170) (lf 13624270987) (lf 13624270987)) (lf 8929043885775664726162) (lf 9150593986187708924056) (lf 3211591)) (node (lf 100615985488019) (lf 102816283967642) (lf 1892455) (lf 10201284632)) (node (lf 122606218076311) (lf 127008023060679) (lf 16040943847) (lf 16107462768)) (node (lf 15637881001) (lf 1744981) (lf 876603) (lf 136352327729216))) (node (node (node (lf 927837191354310794) (lf 136355683172466) (lf 927837191354310794) (lf 927837191354310794)) (lf 1499191) (lf 68725987057749) (lf 3391835)) (node (lf 119307817394327) (lf 16979959965) (lf 1071983720075411622) (lf 10469531676)) (node (lf 123708011454621) (lf 1663051) (lf 7852679219) (lf 126455514972206)) (node (lf 8633913990596238000266) (lf 16443416725) (lf 3326211) (lf 16107724912))) (node (node (lf 14161240211) (lf 66524816023607) (lf 1135030266232406172) (lf 3285391)) (node (lf 50029859659795) (lf 106115221553312) (lf 9150666052578913616040) (lf 102265185058846)) (node (lf 1417385) (lf 1062970472097464460) (lf 136905641320661) (lf 128655075131446)) (node (lf 131403384971407) (lf 999917878962176198) (lf 3473695) (lf 138552290541646)))) (node (node (node (node (lf 11208351879) (lf 15369764960) (lf 11208351879) (lf 11208351879)) (lf 32439284424723) (lf 119311441666201) (lf 3375425)) (node (lf 47832447049751) (lf 9150449853405433594024) (lf 106994141370980030466244642) (lf 3383707)) (node (lf 1302559) (lf 1026937276964864194) (lf 139104127639725) (lf 12483584058)) (node (lf 127005338427527) (lf 925773) (lf 136905574121656) (lf 12885450816))) (node (node (node (lf 7453250302387237781643) (lf 128658296356966) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7852204085) (lf 6107586635) (lf 3359055)) (node (lf 118208171532423) (lf 16980123835) (lf 1612345848116068390) (lf 126454038577176)) (node (lf 999887088878043286) (lf 118211393151111) (lf 16040911023) (lf 16912769148)) (node (lf 102816082665643) (lf 7852466261) (lf 8389566557) (lf 14362001475))) (node (node (lf 1812127763) (lf 1396146124410372118) (lf 68725987057693) (lf 3440993)) (node (lf 972865490711134356) (lf 1135012671294636188) (lf 132506789404873) (lf 10469720092)) (node (lf 1008911880453079196) (lf 129206509478091) (lf 134706483716275) (lf 136351119769646)) (node (lf 15906218155) (lf 1540279456911376406) (lf 3547567) (lf 16644595832))) (node (node (lf 46731190542357) (lf 101717107974297) (lf 15101321375) (lf 3482023)) (node (lf 87421711769747) (lf 680003) (lf 130307900334283) (lf 113260301500446)) (node (lf 1876141) (lf 122609439695047) (lf 134706483601589) (lf 138550679928886)) (node (lf 1071953480082833550) (lf 999917328870719638) (lf 3309863) (lf 126458199326806))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20a442ec3950fe9 0x218634f866c90bf 0x1a7c2f848638c3e 0x494432c61f0be3) (w 0x19bc346860490cf 0x62426081e910d3 0x21b601a838a90d7 0x21be41084db1051)) (q (w 0x21c626d840f0d7d 0xba2439c69f0c3d 0x103c361487590ca 0x49243bc853104a) (w 0x177c314487981fa 0x19d443dc2eb0c53 0x19bc34685f490fb 0xbac2ee862690ff))) (q (q (w 0x1a3434548818bf2 0xbac2c786231107 0x1a2c346867a910b 0x221e00e838c8cf7) (w 0xc7a444c4a1099d 0x1a7c301441f883e 0x1a2c346865e9117 0x223e26d858c911b)) (q (w 0x4a4448c5f10cb9 0x225634f86889127 0x1a2244bc69f0cb9 0x223c25d889990c2) (w 0x188c175489b89b6 0x227e34585d9113b 0x176c33848a18b22 0x22960d7826c9147)))) (q (q (q (w 0x21cc30148a784e2 0x225644a86129153 0x22ae18283090a11 0xe12456c3210709) (w 0x6c427b48af867a 0x22ce34f86789163 0x212245ac0370719 0xcc1c548b78742)) (q (w 0x22ee2ef85fa9173 0x7a245ec1cd0401 0x8bc13648bf8312 0x2c40cd826e9183) (w 0x23161d088149187 0x231e40a844f0dd1 0x2326303867f0bed 0x7b2465c3a10f2d))) (q (q (w 0x2cc1fe48cd8312 0x16d42db878a919f 0x234e07e812691a3 0x1bdc46ac1bb03d5) (w 0x8cc00a48d78de6 0xcf440848d982da 0x3040a248db8ff2 0x237e13b825891bb)) (q (w 0x19b2470c24f0b11 0x19ec2a348b39166 0xdc286467b8b26 0x232409348e383fa) (w 0x239e30f82e691cb 0x180e30185e18bc2 0x8d2474c0910251 0x145c2a548eb8486))))) (q (q (q (q (w 0x23be21085a291db 0x1422478c5750ad1 0x219409448f38a2e 0xaf43ce48f585d2) (w 0x10ac24c48f78f72 0xb4c164878091f3 0x139c2ce48f791ee 0x23f6027814091f7)) (q (w 0x23fe3e087290029 0x240620d80af01bd 0x189c330c6630cc1 0x190e33f86429207) (w 0x20e414c842d0b49 0xbda33fc4b1096a 0x198c3224905841e 0x1852484c609120f))) (q (q (w 0x41400a45d98bb2 0x1a7c32a46158206 0x242e2d5879c8cab 0xb24415490d8f16) (w 0x1f143968014921f 0x1e2c08181050e5b 0x1cfc3f180149223 0x1e8439180149227)) (q (w 0x1cbc3e480148e47 0x1e1438f80148e5f 0xc7c23384968e3f 0x11f424c842b084a) (w 0x119c231831e922b 0x107e20a841e922f 0x24663a7804f0fcd 0x246e39680450fcd)))) (q (q (q (w 0x7b4303c5db0c0d 0x53c480491d8c4a 0x5fc0c082d89203 0xc7c3988014923f) (w 0x248634f86128e63 0x249612e89238c3e 0x974493c5dd0c31 0x12d42e549298bf2)) (q (w 0x1a34326492b8966 0xf7c496c5f50c9b 0x24c634f864a925f 0x17642fa49338d12) (w 0x17e4493825e926b 0x24e62ef8652926f 0x1c763b4871d0029 0x7b42efc5df0c15))) (q (q (w 0x1db413b88068c17 0x674138493b8f4a 0x1db4203877c927b 0x1a7434d493f8ee2) (w 0x25062ee85f88d37 0x192a4a1c1b10305 0x9dc414487390e6 0x5024a2c7710f52)) (q (w 0x1dfa4a3c109008a 0x1da43b9876b122a 0x252649781228ed3 0x17e40f685dd0c11) (w 0x1ff439481828bbb 0x1ca6316830a8bf3 0x1cfe41e873f0305 0x252e08380a5027d)))))) (q (q (q (q (q (w 0x173a4a6c5750b41 0x15e44a1494f88f6 0x5a42d085a3096a 0x254625a85669287) (w 0xd415b4953895e 0x255e48182e892ab 0x25660b4816d04e1 0x256e08481070e59)) (q (w 0x5124aec1cd03f5 0xffa4afc1090086 0x14324b0c303060e 0x12140a24963839a) (w 0x15042e74965809e 0x25a62ba856692cf 0xba24b5c4a10a15 0x11f42e7496d923a))) (q (q (w 0x18fe34f863e92df 0x48232bc69d0cad 0x22ec0904971926a 0x25ce2ba859c8243) (w 0x13524bac6430bed 0xf7a4bbc19309c2 0x193a49cc61b1272 0x6d40c149799146)) (q (w 0x7842d085a304a6 0x5a40b6826a92f7 0x162c216867f12f6 0x19fe142815905ee) (w 0x9441ea811d010d 0xe1401b8050823b 0xc0c1a5497b871a 0x25fe122826a92fb)))) (q (q (q (w 0x204a4c0c92f0251 0x260e46887950b72 0x261637989810e99 0x135a08ec0670239) (w 0x12fa4c3c3030612 0x2204094498989b6 0x1c643a480149317 0x25844ac8014931b)) (q (w 0xf5408a808692b3 0x1c9c00a411580d2 0x91c04347278f7a 0x1b84078880a92c3) (w 0x12bc25a8564931f 0x7b446481289323 0x6960b481a49327 0x7fa4cac1b10aa1))) (q (q (w 0x167a4cbc18f040e 0x9b24ccc4b1096a 0x15424cdc0a7045a 0x176c33e499d86a6) (w 0x1d34203875e933f 0x20ac22a880a9343 0x79428644558dc2 0x5e415049a383ba)) (q (w 0x247417542a18546 0x269619f838c8547 0x20424d3c1b30421 0x14aa4d4c76f0312) (w 0x941c6452b8966 0xadc0ee81d49357 0x174634985d0935b 0x16424d7c4d90b1d))))) (q (q (q (q (w 0x6ec0f749b1881e 0x26d61e880869367 0xba24dbc61f05d1 0xe324dcc1eb1152) (w 0x22542c949bb804e 0x76c0eb49bd84ba 0x26ee4dd8200937f 0x1b1a2f0c5e10c25)) (q (w 0xb724e0c27504ee 0x1d124e1c17702f2 0x16424e2c74104ee 0x9e44d849c784f2) (w 0x27260c484c09363 0x12960b784af0949 0x185a4e5c04b0285 0xec28849cd8bb6))) (q (q (w 0xe6441249cf8072 0xd401b851093a3 0x275613b82ea93a7 0x164a4ebc3a10fe1) (w 0x145c28549d989b6 0x19f42ed862493b7 0x172a33ec2eb0bb7 0xe8436149dd8a2e)) (q (w 0x278613b86f893bf 0xe124f1c9d70fd1 0x248c12d49e58662 0x25c412d492385ce) (w 0x279e12985ca92e3 0x27a60ee81e103f9 0x19c24f5c1ad03f9 0xe844284671939a)))) (q (q (q (w 0x26b60b589ac939b 0x154438749ed856e 0x27c6498867893df 0x133a4f9c2790f6d) (w 0xcc41fe49f58666 0x124a4fcc41713ef 0xc7c4fdc3c5078e 0x27fe1cc87b293fb)) (q (w 0xe3a337c68d0cdd 0x22ba500c53d067a 0xf9424948af8a7a 0x8c01383fe9407) (w 0x281e1e6831e940b 0x152c2a781b509e9 0x104420b831e9413 0x28360f082d89417))) (q (q (w 0xffa507c5330b9d 0x10a418f4a11867e 0x28560bb82a49427 0x164250bc3c7063d) (w 0x5dc10b4a198816 0x19c412e42178432 0x90c14e4219897e 0x16840db84f28ce3)) (q (w 0x6d42d14a1b8b3a 0x287e30381ea943b 0x28862a0804f071d 0x9b4511c1af0349) (w 0x52513c271144b 0xbda352c6b10d4a 0x17443164a298496 0x128a2e8c30b0002))))))) (q (q (q (q (q (q (w 0x1622515c53f0a76 0x28be2e38a2d84a6 0x28c615f82bd08f1 0x159a0b8c1710029) (w 0xe6440a4a33893a 0x28de1178270946b 0x28e613984d90b3d 0x172a51dc22f056d)) (q (w 0x62435f4a3d879e 0x2906276859c947f 0xd1a251c4af0945 0x255c2454a43869e) (w 0x11d418c847692af 0x11de2dc874e88eb 0x291e0848a458e86 0x1d2c524c3990eb5))) (q (q (w 0x293629c852f1497 0x107c4674a4f8b9e 0x29461e98564919f 0x252e23f814f1295) (w 0x1672529c4090915 0x168252ac4ed083a 0x205252bc59d036e 0x14dc4b54a598b72)) (q (w 0x49449683dc92d7 0x2976448848a94b7 0x24c0924a5f824a 0x298e117856c94c3) (w 0xd661ac835b0ba1 0x4a21adc4a10ac9 0x60a532c25b126a 0x295c2e5824b03ca)))) (q (q (q (w 0x15bc2c64a678b42 0x13742a84a6989b2 0xea41d285d094d7 0x10ac212831e874b) (w 0x29be13d82ea94db 0x151a509c4231425 0x492538c69f0cf2 0x10244974a7381de)) (q (w 0xffa497ca610126 0x80253ac481067a 0x29de2a089eb93d6 0x1d0a45cc03b1171) (w 0x14742844a79845e 0x8bc2b34a7b86be 0x15442e2852c94fb 0x17340d18177035a))) (q (q (w 0x2a0628f858894ff 0x65c13081830b46 0x15942b6824914fe 0xc541a883b309a2) (w 0x173428583471486 0x146c27b4a7f8942 0x15fc2bb81831507 0x60c2d08a82950b)) (q (w 0x159c1e2822704c2 0x6c418f8a850aca 0x2a1e1ca87509507 0x2a263a483b308f6) (w 0x15b41248a810305 0x138c3ad8a890aca 0x68c541831509be 0x1c6426784d70362))))) (q (q (q (q (w 0x12842e687490eaa 0x2a0e2d587609503 0x159418f8a898af6 0x2a0453f83ef066e) (w 0xd8c1b0874b0e9e 0x1d5438c85110a16 0x2c25085cd0e92 0x7442bf823486c3)) (q (w 0x12841b085650ada 0x15a253fc00b0e32 0x249c3284a81843a 0x2992545c25b124f) (w 0xfec1e78569043a 0x15bc5404a8d8122 0x18642c88a8184b6 0x194434f86630d12))) (q (q (w 0xc8c20583df0c96 0x3140488a8d0e9a 0x29fc3ab800b0de6 0x2a363a086a704f2) (w 0x11ec547c3970ea1 0x11fc5474a918e96 0x2a5610e825a9527 0x1a2430c8a811361)) (q (w 0x192c328869f0cc6 0xc8c205809507be 0x120c23f874d0ea2 0x1d5c3538a8d04f2) (w 0x1d6a540c74114fe 0x2a362e683990aa2 0x25c249ac93504b5 0x1b3c2b480f1043a)))) (q (q (q (w 0x37c139808507ae 0x145c3b0408581ca 0x1d144e2898a92e3 0x27c212808502b2) (w 0x2c3798487019e 0xd243a78a810e82 0x1d2c548874d0e92 0x2163a58a9314fe)) (q (w 0x286c121851b0305 0x96a540c5a114ae 0x12ec26c859f04e6 0x194433186190ce6) (w 0x2a4e10e874107be 0x2a4c21380950d4d 0x1004209874d0646 0x15942b4849d1502))) (q (q (w 0x1d043aa87190aee 0x25c43ad4a938eae 0x2a4c042875e92e3 0x2612042ca7f0e96) (w 0xf724c2c481090a 0x17ec32581250882 0x199432e862b0d3e 0x25c2549c09f0bf7)) (q (w 0x2a4c24583a1089a 0x15dc2b48a810802 0x1d443a787550e32 0x1d3424286f308fa) (w 0x24b40944a978902 0xe9454dc3dd1533 0x1d1c4c28329073a 0x1d5c01587530e2e)))))) (q (q (q (q (q (w 0x27c23e87510e9e 0x12043a684850de6 0x1d442408a971342 0x29fc3a0808508fa) (w 0x12041a58388810b 0x104c54085688653 0xe543ad43a58aee 0x26162d587610a2e)) (q (w 0x12ec2d584db12e1 0xd6c1d249718ce6 0x120454843a58aee 0x2a5e0e88a3a94ff) (w 0x65c54ec4e109a1 0x15ec0c1852d153f 0xd842b281c90afe 0xc643aa87190942))) (q (q (w 0x18cc18543618b9a 0x2a8654b8a448c67 0x1d2a551c5b90e85 0x2a840424aa5872e) (w 0xe262e683889543 0x291c2434aa78066 0x5640634a478912 0x83c14182f704da)) (q (w 0x268c16f852d0306 0x8bc2b4857f0af6 0x11fc2e683190c2a 0x291c3a8874f1546) (w 0x2c3a487550e32 0x29fc1a58aa1154e 0x21604283610e92 0x1d3c1b0ca890ac9)))) (q (q (q (w 0x216042861589fe 0x23642b68501056d 0x1d3a522c749148a 0x29fe3b08a478b56) (w 0x1d42b48aa18af6 0x1d240428015148a 0xb2436740858e32 0x11342278761148b)) (q (w 0x2aa6549848b154f 0x1bcc551822f0e82 0x1d2a555c4850e9e 0x284c3a88aab151e) (w 0x15a43a68a810802 0x1d5438c8577074a 0x22821d2c3190e92 0x1d141358a8184e6))) (q (q (w 0x42c0c182bd032a 0xadc2b7857f1346 0x298c11785010ad2 0x1400187550e32) (w 0x654144826e9557 0x17345558aa2955b 0x2a4c2454aab8e9e 0x11dc55487429527)) (q (w 0x1d444d08aab0e82 0x11f43a6874f0de6 0x11de3af8481090a 0x15a2554c0e90249) (w 0x1d3c551822f1512 0x25c424e83609513 0xea41ac837c86c3 0x198c322865107c2))))) (q (q (q (q (w 0x2a243a0809f06c2 0x1d4423f874f0de6 0x2a443a68323154a 0xe943af84770e96) (w 0xedc3a987170e8e 0x18543ab8085002e 0x14b40cc8a9c86c3 0x9c26843a58306)) (q (w 0x5dc54284cf0753 0x15942bf857b074a 0x2141b083190942 0x2163aa87190b9a) (w 0x173a1b0c4930ea1 0x2142e744778a72 0x225c30946158a72 0x19160ac89148c27))) (q (q (w 0x159444bc4fd0b9d 0x2a261d0875a950b 0x2362548c6630ca1 0x145c5414a9d83a2) (w 0xf3c1e98492954b 0x29c43364aab810a 0x1d445558a8494e3 0x1d3c30a874b130a)) (q (w 0x21ec3324085810a 0x26161ca874a8c2b 0x248a30dc62b0c35 0x941fc4a85813e) (w 0x841c24aab87ee 0x2a1c3a54aaf8716 0x2ace0db82f69563 0x1d3c3a88aa51511)))) (q (q (q (w 0x227e44f8592954b 0x124a55ac8911551 0x186c12f4ab78802 0x2aac1a483f69573) (w 0xe14557834a9557 0xca62e683288697 0x29c626d8a710975 0x692557c4190925)) (q (w 0x9ac1368abb8046 0x2afe1cc874a957b 0x2aea560c22f0e81 0x2aee135826d02f2) (w 0x21418f851d1505 0x2163a787550e92 0x2b0e3ad83a10ea1 0x124a562c09f0249))) (q (q (w 0x2b2618f8ac786ea 0xc7c50983c91435 0x2b3629c8abe9597 0x1d6c55f8a030709) (w 0x199c349862c9407 0xd2c55f462d8616 0xdcc1ba8acd1406 0x1d6c55280850e92)) (q (w 0x2143a489fc9407 0x280e3aa8a03154a 0x2a94501851913f9 0x27f604287490eaa) (w 0x1d6c4fe84811309 0x2a9628e8a7e9407 0x15cc318865b0d05 0xe6c11f8acd8616)))))))) (q (q (q (q (q (q (q (w 0x136c344858d0b26 0x8bc4528182959f 0x16e43a182c3146e 0xf74045809f0e82) (w 0x147c567869f0c96 0x121437985ab0ec2 0x1d7c4d083950e96 0xf141e4874f1436)) (q (w 0x1d34552831f076e 0x1d4c38c87471406 0xe8c2aa87490eaa 0x1d6c4fe8757010a) (w 0x280e26d84ba8c97 0x2a3623e8a8d0e95 0x1d542de852d03c6 0x127c1c9862c959f))) (q (q (w 0x1d1c328866312e2 0x18b627c87530e2e 0x84c328c1b304dd 0x2a340c2849b05e6) (w 0x19e434f866d097e 0x22c04f87410a8e 0x1d8428f862d07c2 0x1d7c27784db159e)) (q (w 0x2b2c1db83c5078e 0x1d243aa8aa5063e 0x2141d185130aaa 0x11fc379874f0eb6) (w 0x1d3423e874b0646 0x27f4325875108f6 0x19341ee42138eae 0x9aa316c65f09df)))) (q (q (q (w 0x145c53f464b8506 0x9b2109c2130cc7 0x14dc2e7497180e6 0x13440d785a293fb) (w 0x65c2684a8d89ca 0x89c2b34aa589ca 0xf1c5334acb8af2 0x14742ba831f078a)) (q (w 0x18be317830a94cf 0x1d240428a671505 0x299e3a787190eaa 0x133c2688027068d) (w 0x2b461a084d6959f 0x22c626788b109ad 0xfbc1d683e51591 0x2b2604287490eaa))) (q (q (w 0x147403c8a2d0acd 0x2143a4831f0766 0x22c454487511592 0x84c3aa84a10a6e) (w 0x1d4404289fb14ce 0xabc11a49fb9512 0xf241b385670a22 0x5e413783b30632)) (q (w 0x6dc0018005004a 0x2b3c1a384f70362 0x1c6456489fb08fa 0x299c45880850e92) (w 0x1d5410984a10a6e 0x1672042ca890ea2 0x198c042421389ba 0x198e2ba85ca810b))))) (q (q (q (q (w 0x2aaa4fdc86d0a19 0x2a243a8841908ee 0x16641364a2d8e92 0x11ec2408ab094cf) (w 0x28b63ad8a2d1563 0x2b2629c835f0695 0xc7a569c9850e92 0x1d245258ad59592)) (q (w 0x13ca516ca2d0eaa 0x2b4c3ad4a4b8362 0x15e4113856895a7 0x2b6623e8ac295af) (w 0x2afa543ca870eb5 0x28b6516875b15b2 0xfdc1ff80b5086d 0x2b66318830a957f))) (q (q (w 0x15942b682490b11 0x2b760a8849895b7 0x1d6c3a884771309 0xafc5378744930b) (w 0x1a3431185b90e86 0x106c2c686a70d16 0x15bc23b8aab0802 0x2144c289170b96)) (q (w 0x1d7c26d87550e92 0x1d843ab875b145a 0x27141734985948e 0x12743468a630c46) (w 0x136c2c6889b0d16 0x1d0c15f8ab70e8a 0x172c191856f0b72 0x1d4456a89170e96)))) (q (q (q (w 0x1d3c4c2874d15a6 0x1d5c0428a470ec2 0x1d7c3aa8749063e 0x1d6a345c75b145a) (w 0xabc3a149859562 0x12742dc856d0a16 0xba43a2489b9136 0x187c2dc8743057e)) (q (w 0x127c25d866d0d3e 0xc2c318865b0cd6 0x172c2b7889b080a 0xc8c2d58761122e) (w 0x2a243a8847d0e96 0x15543a987170e8e 0x1d7c26d836b09f2 0x1d342e687570eb6))) (q (q (w 0xc7c516868b130a 0x1d3c04287550e92 0x18c620c8aaa8617 0x60a336c52f0b9d) (w 0x9144d1854b09d2 0x15d4331856906e2 0xa34460468b8a5e 0x1c643458a828d3f)) (q (w 0x1d543a4831f010a 0x29143a1468b8616 0x282238bc0fd01e2 0x14bc3aa80850d16) (w 0x76c2a7430b8616 0xc2e185874e8d17 0x2a8a345c68b0a19 0x91452b8183058e)))))) (q (q (q (q (q (w 0x16ac3b08663079a 0x15a404287550e32 0x96a44dc30b0aee 0x226c3a74985813e) (w 0x27162978a089137 0x11dc3a583950eb6 0xd8444d80850eaa 0xd8618583d3079e)) (q (w 0x28b61ca8a090eb5 0x1d842e58463150d 0x14e43a5852f0b56 0xd8418580850e9e) (w 0x104455543618b9e 0x291e30a848a948b 0x142c284803d06cd 0x1d5c501875a950f))) (q (q (w 0x27ee1b189fa9547 0x15ec558c4630b95 0x1d3c5588a8295a7 0x2ac451687509563) (w 0x2ac62e687550e96 0x2a4c3a085b914f1 0x16ac3b085cb088e 0x1d3c37987511342)) (q (w 0x15a4558848508fa 0x214185889b06c2 0x28b43a54a798e9a 0x2a8453c4a2d8eaa) (w 0x28b43a8430b8616 0x1734185847b0902 0xc2e042889b06c2 0xd8624b83cd0931)))) (q (q (q (w 0x74a44dc9170b95 0x124a516c2af03ba 0xf45164a7988fa 0x12842b685370a12) (w 0x1c64042830b12d6 0x1c6619e83f68617 0xf6a516c4dd0a95 0x9ec4504a939266)) (q (w 0x2ac613a82ea9543 0x2b56136802304d5 0x2a0a56fc2870b41 0xc7c1e48a839136) (w 0xc2c04287490eaa 0xc242524ae18e9e 0x1ae0358960894b 0x8e2251c16f0945))) (q (q (w 0x5a40d1423982da 0x6a60b481a88347 0x16121d9c3070765 0x12d42c34585896a) (w 0x129e0b784a68b0f 0xd121a6c3030699 0xc0c1a343458606 0x8de0b68236868f)) (q (w 0x74a1dac3070769 0x5ac0eb41d382d6 0x7560b581d483af 0x69a1b3c30506cd) (w 0xc0c1a441a782d2 0x8d60b682348693 0x1622470c4b511c1 0xc141b44589896a))))) (q (q (q (q (w 0x14a6259852886d3 0x13c21b2c30506c9 0x12c427944f18962 0x13de25884f689e7) (w 0x13d2296c4b30a59 0x5b447544f58962 0x22be24088ae91d7 0x28824b0c16b137d)) (q (w 0x5bc51549bf890a 0x28ae1818a429443 0x2b72517c3d3145d 0x11ec5574a4388fe) (w 0x15ce2568572955f 0xd72197c2fb065d 0x58c0de435d85fa 0x88e0b28222837b))) (q (q (w 0x6321d5c2ff0755 0xbec196418d82c2 0xcae17d832a865b 0x28420b3c167093d) (w 0x11ec4fc449f8902 0x28460588aac93f3 0xd62556c47d0931 0x1c1d2435985fa)) (q (w 0x17562ea8000874b 0x22ebc5d70001 0x1a5c2dd40018ba6 0x16ee34c85ba8ba7) (w 0x17aa2f7c69d0bdd 0x18ac2f645eb8d1a 0x18ae34986668bdb 0x179231ac6930c69)))) (q (q (q (w 0x1a5400045e58d26 0x192634386488003 0x19a2317c6870c5d 0x196c2f146678cee) (w 0x18e632d86388bc7 0x2b622eac65b0ba9 0x1874308465b8cb6 0x175e30e85d68c23)) (q (w 0x520b4c1690029 0x5bc00a417582ea 0x5ae0b5801482df 0x520b6c16d0029) (w 0x1bc400a417382e6 0x19a639980148c3b 0x5233bc7390029 0x1b3400a46878e6e))) (q (q (w 0x1a4e39e80148d1b 0x60a00ac7350029 0x340c14007800e 0x460088182801b) (w 0x59a0c1c7250305 0x128a0b3c4a90602 0x12bc25344a98612 0x1a562578a20894f)) (q (w 0x5ba34bc4b5145d 0x1f2c0c1416f8612 0x187637e861c8307 0x19da334c7cf0cd1) (w 0x1f5c34346778fb6 0x1a3636c868c8d0f 0x52349c7df0d25 0x12cc1d240158fa6))))))) (q (q (q (q (q (q (w 0x1d543a48a82874b 0x101432d4699810a 0x1b3631482e88d3b 0xc8c55186d98cea) (w 0x11ec3a6847d0e96 0x2a4c44746f18eae 0x1bc433581668e4b 0x1d4c3ad87250d3a)) (q (w 0x11f43a583230e8e 0x1d7c3ab847b0e9a 0x15d415f87451412 0x16e42d587430ec2) (w 0x15543aa86990ade 0xdac1d1808509f2 0xc2c570874f149a 0xd0c1d94699949e))) (q (q (w 0x1a6234ec07902da 0x77400846f193fa 0x6c40d1826d049e 0x1e41a3856709ae) (w 0xc641d9800500e6 0x11ec23e8acf06ce 0x14dc284803d0de2 0xc2c34c84a112d6)) (q (w 0x2163aa8749010a 0xd2234cc26311d5 0x1e42b346f18042 0x34003816c8e4b) (w 0x159439283b28e67 0x1cd61ba854e8e4b 0x299239bc5231135 0x1cc51347398122)))) (q (q (q (w 0x1dc4f6473d800a 0x175430747538016 0x164449983dc8f97 0x28be04981289443) (w 0x2b12526c8830b25 0x148c5044a4f81e2 0x29461e38a509507 0x2a4e2b383c90ad9)) (q (w 0x49a551c09f14c9 0xda256cc37d12ea 0x2b761c68385006e 0x173a570c53d0b9d) (w 0x78c2954ae38996 0x14a2572c54b0aa2 0x2642eb4ae783ca 0x84a04cc129013a))) (q (q (w 0x2dc0b7409d8aee 0x1cc1d94ae9817a 0x2bb601a81d495d7 0x187c577c5f1024d) (w 0x152c26c889e95e3 0x2bd629885ce95e7 0x3400880071319 0x2bde1d18568931b)) (q (w 0x21457cc5b50eb1 0x9b40cb82a4810b 0x140864afb946e 0x2bfe0788a6095fb) (w 0x9b2519c21d1465 0x13ba580c231016e 0x262a277c5f50816 0x2143a74b03813e))))) (q (q (q (q (w 0x2c160d6826a810b 0x26b611789ad1475 0xffa583c09314b5 0x108c04e4b098762) (w 0x288604a8a20813b 0x1d763ae85b10e9d 0xbaa585c51b0a9d 0x24b4091487390e6)) (q (w 0x2c360ef852c8247 0x24c2774b0f8a22 0x2c4604a83dc89df 0x2882589c01f02d1) (w 0x24c54d4a2184f2 0x11ec2494b158816 0x2c661918948962f 0x85617b81e10429))) (q (q (w 0x172a58dc47d08ed 0x2c762c08ae795ce 0x161239ec0790e79 0x841ff458584a6) (w 0x16162c285ca963f 0x2822590c3710a11 0x1d544c64b238942 0x2c8e2978b22931b)) (q (w 0x11b6236846f063d 0x28f2592c1e10a9d 0x19842454a3d879a 0xfdc03983b4964f) (w 0x137c2674b2987fa 0x133a595c3370a62 0xd442a54b2d866e 0x2cc61758744965f)))) (q (q (q (w 0x2b6a444c5371111 0x12842844b338942 0x15ca59bc537166b 0x159211fc593047e) (w 0x163259cc57b075a 0x2d41fe423f847e 0x2cf62be85669677 0x118259fc19704dd)) (q (w 0x23b2230c62f0cb2 0xcdc1fb462f8a5e 0x23b6481848a8cb3 0x9b25a0c08b0251) (w 0xd442684b438512 0xb1c0ea4b4589ae 0x27c0944b47856e 0x18b6316848a9693))) (q (q (w 0x2aee2c488e11575 0x152a5a5c45f0915 0x2d3e5048b4d89d6 0x128459a8371150d) (w 0x2d4e1a183fc96a3 0xfda5aac245046d 0xd4c3174b2f965e 0x14bc28b8b2f16af)) (q (w 0x2d6613c825a965f 0x2d6e1b3800b0765 0x1d4a5aec32307b5 0x71c296475380f2) (w 0x39a5afc5110a12 0xd5208ec0e5023a 0x12625b0c4df066e 0x105c2494b6396ae)))))) (q (q (q (q (q (w 0x2a1c26f84a496cb 0x2d9e28b852f0c5e 0x2143a78b6315f1 0x29fc1cb87510eba) (w 0x2dae117826a96d3 0x9ec44f4b6d830a 0x1d6c3ab8b6f89b6 0x2dce518874496e3)) (q (w 0xd4c353888916e2 0x1264200842b069e 0x16e42da87430eb2 0x1d3c18a83130ebe) (w 0x1d443ae8085092e 0x23025b4cb69072e 0x1d0404588c184e6 0x3c4527812505d6))) (q (q (w 0x19d431488bb16e6 0x1d5c36783230976 0x2d4426c846b093a 0x145c317849b150e) (w 0x16d43a1875916ae 0x29fc1bc87490b72 0x1d7404283150626 0x1bcc23d874d0b9a)) (q (w 0x1d445b4874f08fe 0x19c0434749872e 0x2922033c0e501ce 0xb1c4c647498e92) (w 0x2774275857d0eaf 0x16d43a187590c5e 0x21453f874f0b72 0x29241cb87510eba)))) (q (q (q (w 0xe64336875a9493 0x16d43ac8749091e 0xe5c3a88a490e9e 0x14441ba8b0c8e93) (w 0x2fc5a94a498a12 0x14dc28b8a2c961b 0x2dc619c83fc96d3 0x172a5b9c0270345)) (q (w 0x2dcc2674b758a46 0x9cc1754b7389a2 0x2de628c850896ef 0x2dee20e8413063d) (w 0x2cb25bec4e3099d 0xd3c5674b2d89c6 0x109c18f4b7f899e 0xa6417b4b81885e))) (q (q (w 0x2e1650b8aaa9707 0xc7a5c3c5190a95 0xa642d14b898a3a 0x6bc13281a29717) (w 0x2e361fe84d30046 0x2e3e2c182810b3d 0x15425c8c5370949 0x146c4c68b938366)) (q (w 0x8b41384b958a96 0x2e6614085a0972f 0x13945cdc28b0b45 0x15340d985a2973b) (w 0x2e7e28b852f09d2 0x2aba5d0c1db0421 0xb5c4c64ba386e2 0xb5c3674ba585aa))))) (q (q (q (q (w 0xfa42674ba7889e 0x299e53385669753 0x2dca5ccc5791731 0x2440924bab951a) (w 0x15e41148568975b 0x2e562978b94975f 0x2ec633182c908e5 0x1c923abc24b0ead)) (q (w 0x2ece19184bb093a 0x1d625dac22f1579 0x168c2bc8b950b52 0xe643ad84e70b3a) (w 0x2a3c3ae80850852 0x1d0a3acc7610e92 0x16843a785b90eae 0x10a43ac857514ae))) (q (q (w 0x1d243ae8a8f010a 0x1d660da84f28e93 0x2a3e29e833d099d 0xd2e1c2834f0695) (w 0x74a5cac35f063d 0x17c44744bb783be 0xcfc44383fc9773 0xc542c08a1a910f)) (q (w 0x13a426e81a49777 0x9cc14c8b30977b 0x2c462048b109663 0x2eae2d1828d1755) (w 0x2a2258ecb1d063d 0x1d243a585cf0a66 0x3b404c4a898ea2 0x14742c24bbf824e)))) (q (q (q (w 0x21b42884585863e 0x2de2436c53906c6 0xbda5bcc53906be 0x22342454bc182ba) (w 0x2f0e18a8472911b 0x4925e2c4d90a8d 0xdc45034bc78882 0x2f261b1838a940f)) (q (w 0x2f2e1d880bb07f1 0x2f3625e801b0655 0x2b225e7c3b107f1 0x28f418f4ac98626) (w 0x10c25e8c51716ae 0x2b725e9c3130632 0x27d25eac3130662 0x8cc15b49f589be))) (q (q (w 0x285e1b88a1697af 0x1a9a5d5c4dd1755 0x2eaa34fc7410d3e 0x1a0a5d5c5cd0942) (w 0x2b145604bd98cb6 0x1d0c1d184410ad2 0x24c34f4ac18b72 0x2b041ee808b013e)) (q (w 0x22ec2ba85b90e86 0x122c32e89310cca 0x22c46085908d3f 0x2b14092856f0e82) (w 0x12043a684411582 0x16e43a184850de6 0x23063a4874b0e9e 0x28dc13681af0ead))))))))) (q (q (q (q (q (q (q (q (w 0x22c04f8741045e 0x16e43a188c107ba 0x24c4441869f0ebe 0x199432e865f1176) (w 0x1214379874d0916 0x1d2c240875d0e9e 0x2eec239469f8e92 0x14344b58ba506be)) (q (w 0x263428f81dd0cc6 0x1a9c2d08a570526 0x10044d084090aea 0x1d342e687550d3e) (w 0x1d743a4874b0902 0x2be43a88a8914fe 0xecc185469f8e9e 0x9b45ab8a3d0462))) (q (q (w 0x1a9c045828d0b42 0x2b1453081250e82 0x1d3c3a685750e2e 0x2e9423947418a2e) (w 0x13ac2c6856f13ba 0xc4c18a862f09b2 0xd5c59185088e87 0xc2c38b83a3088a)) (q (w 0x220c3a0875f0e86 0x197432f88bb0caa 0x17343aa848b0cca 0x145c3a784850de6) (w 0x29fc3a8875d0d3e 0x2a243a4874b0902 0x17c430f8b308cbf 0x15d43a086a70b42)))) (q (q (q (w 0x197c20089a10812 0x121437984810e9a 0x29fc3ae87490e96 0x2be434f87511512) (w 0x11343a7465f8e9e 0x1a7e32f87510ec2 0x12041fe80730e31 0xd8c0e94717867a)) (q (w 0x2e9c55385090a16 0x22c23a0c5330a2e 0x168a3a1c4cf06a6 0x2df23aac4e50536) (w 0x18ba3abc53d0666 0x15745d2830b09d6 0x1b3c223874113ba 0x1d743a78ac3089e))) (q (q (w 0x1d2c3a8865f0d3e 0x197e3a78af90e92 0x2be234fcbcd0975 0xe9c1ee46cf8a72) (w 0xcc41d883f68e83 0x1d7e04a825c8ebb 0x2b722c2c9170b09 0x2306189834f16ae)) (q (w 0x197c3a4896f0e95 0x1d3c3a4874b0d9e 0x1b3e205889e8cbf 0x245a3a4c5830b41) (w 0x1d2e24c84970852 0x9724d0c51d0b95 0x14cc4604a898c36 0x2a9e14b85a29183))))) (q (q (q (q (w 0x148c2e585950a95 0x2b0e1e785869583 0x2b40a14af98b3e 0x2cc625088b09647) (w 0x5a25bec9450b1d 0x128a5d2c02300e6 0x128e0e681ff033e 0x1dba5d3c3970ed5)) (q (w 0xb243684bcd8b56 0x2f6e226844f0efe 0x14325eec5b50eed 0x113c4ab4bdf839e) (w 0x2f8e0dc81ea97c3 0x1daa5f2c41b07f9 0x117c5234be78732 0x2fae22f895697d3))) (q (q (w 0x1df25f6c3950ef1 0x73415b4bef84f6 0x2fce250851097e3 0x291a5fac1d1056d) (w 0x7aa5fbc40f04f6 0x21d40934bf99152 0x11a4232831e97f7 0x2ffe12282b697fb)) (q (w 0x1dcc008800d0e39 0xf142b24c01800e 0x30162508c03879e 0x7f2603c15f01b9) (w 0xf141d94c09840a 0x29dc0d382009817 0x303e24085ce981b 0x25860ff89610401)))) (q (q (q (w 0x2602537c62914dd 0x2e1c5094c118126 0x30560c984d09827 0x2baa60bc04f0719) (w 0xdcc1b34aeb878a 0x8fa60cc5110a16 0x1dcc600423f97b2 0x2f6614a82f68ee7)) (q (w 0x12fa44fc4db113d 0x69a44cc5931132 0x12845874c018362 0xd4c18f4b0f966a) (w 0x128429b8c0516fe 0x8a42bc8566966b 0x30760c981fa9837 0x15ca60fc0f1024d))) (q (q (w 0x183c34182230b5a 0x15041c6460f847a 0x1c3c1d087049843 0x30960c281ec9847) (w 0xff2613c66f0979 0x26f2614c3f7174a 0x133c26b84d9030a 0x30b6102854e9857)) (q (w 0x1304617c60b0ce9 0x177c0f74c318312 0x30d613a89229867 0x30de0f0824505bd) (w 0xbaa61cc267056d 0x1c40b64925924a 0x159412482349877 0x9d44924c3d8ada)))))) (q (q (q (q (q (w 0xfe41a78348924b 0xe643f44c3f87fe 0x173a621c8251883 0x6741374c458a6a) (w 0x5ac0b48200988f 0xc0c18289be9893 0x135c0d881a2937f 0xf141fe4c4b899e)) (q (w 0x312a626c33f093e 0x2edc2844c4f866e 0x2e409f4bb78a22 0x314e1a984d498a3) (w 0x315635a80b90d49 0xc7a62bc33d09ad 0x14e45e44c59866e 0x31764cc883898b7))) (q (q (w 0x30ca62fc1891249 0xe844054c618372 0x12c4547882c98c7 0x22a40f44a8f895e) (w 0xd4c1a883fc9153 0x319e2978bb698cb 0x295c12582f10539 0x7942964c698b42)) (q (w 0x7c01084d698d7 0xc00580ca98db 0x31c60c4882098df 0x1342639c569104d) (w 0x2ac3964c7589ba 0x248412e4c77814a 0x31ee1a7897c98f3 0x1f6079807d0221)))) (q (q (q (w 0x152a079c57514f9 0xabc11a4c7d89ce 0x172c1b882450a1e 0x2dec3924c7f8a3a) (w 0x159403c8c7f060e 0x320660185750ace 0x1c945d8841b0539 0x12cc62e8235057e)) (q (w 0x300c640818102f6 0x159403c8c7f0b16 0x1cca63fc5750ace 0x23ac12184b1058e) (w 0x31fc2d08a570b3a 0x159c2b2830700f2 0xdcc2884c7f8aea 0xe643c34c818a16))) (q (q (w 0x32161ca87a29907 0xe5c4124c878f52 0x322e2d587e69913 0x16ac40a4c8d8fee) (w 0x16ac4054c8f90aa 0xe54649c82b1923 0x323464bcc8f192b 0x326e1ca87b29933)) (q (w 0xe54638cc710ee1 0x327e1cc8c8e993b 0x23d2650c0911315 0x27c4c94ca3813e) (w 0x329e1918c10994b 0x1dc2654c09f07b9 0x323a655c779072a 0x16ac3fb4cad872a))))) (q (q (q (q (w 0x32c6655876a995f 0x10641f184771931 0x300c2b28c7f0e4a 0x1bfc07786da9967) (w 0x16b44154cb58f0e 0x1c9265cc78d196f 0x6cc2cf4cbb87c6 0x32cc65d866c997b)) (q (w 0x142a659c5651806 0x1e9a65dc52f0a36 0x33063dc8cbf8b56 0x312a661c3a11925) (w 0x33161b38003068e 0x1bfc663c3950e09 0x321c3d94cc98e1e 0x33361d087a89997))) (q (q (w 0x33464c58ccf8f66 0x1c54669c5ab0e05 0x142a668ccd119ab 0x23ac66bc1c703ca) (w 0x295c2d082430e66 0x1e4659859d0962 0x33662b38565060e 0xa7455780af19a1)) (q (w 0x31fc16282bb08f2 0x22c18a831304e6 0x32ec29b8a1b18ca 0x90c39988eb038e) (w 0xc1c03c8a570b42 0x167425885670aca 0x334666c85cd1966 0x336e38783950dfd)))) (q (q (q (w 0x337640183950fc9 0x286c18a8cd10e49 0x71c65d8cd90a6e 0x23ac12184b10e66) (w 0x32cc2d08a570b3a 0x159c2b28079060e 0x3204635850a9967 0x34003867698d7)) (q (w 0x80c0034cd1906e 0x80c3994cdf840e 0x1c38f4ce1840e 0x50a671c791001a) (w 0x69a672c0ab0092 0x339e0fe81f90a7e 0x7ea674c3990f2d 0x34003816b02d2))) (q (q (w 0xe543434ceb8306 0xcc5894ced8e4e 0x1daa589c1fd03f6 0xe5c3c34bed97da) (w 0x338e0088ce299df 0x5aa4e5c4851395 0x446754cf18306 0x1c006861c99d7)) (q (w 0x33ce38480110e12 0x1c67ac0110e45 0x33de3d681bf0396 0x33d267cc3990f45) (w 0x33d63d68007001a 0x33ee0cd80b104e1 0x238267ec5351859 0x7ea67fc5671526))))))) (q (q (q (q (q (q (w 0x1240b54d018a6a 0x340429a81ff0382 0xe5c3d141c1840a 0x1214682c7a91a07) (w 0x342606d81429a0f 0x1c8a446c88d0b21 0xada685c1070212 0x98414f4d0d83ba)) (q (w 0xa2687c1af0486 0x2d141a34d118682 0x345625084d69a27 0x345e3d783230f49) (w 0x7ea68cc4a109a1 0xeca68dc1b3035e 0x7942e54d1d878e 0x3486677878c9a3f))) (q (q (w 0x258610081c312c1 0x1fda691c3a11065 0xe644294d25872e 0x34a62928cfc9a4f) (w 0x70c695c51f0a15 0xe5c3c64d2d8a76 0x6cc0d781f89a5f 0x275e1cb89d69a63)) (q (w 0x34ce226844f0ddd 0x34d623f814f0285 0x173a69bc3990d0d 0x1a542b34d398906) (w 0x1b6a69ec5cf1a77 0xe5440a4d3f872a 0x1ada6a1c7e71a83 0x1e5a6a2c819081e)))) (q (q (q (w 0x15444eb4d479906 0x352e29f85ce9a93 0x1b4a6a6c5330aa1 0x15326a7c78d089e) (w 0xec461f4d518a2e 0x120c0838c509aa7 0x3556024814498a3 0x202a6abc3971045)) (q (w 0x66c1384d59872e 0xa4414b80069ab7 0x357e462880a9abb 0x278c6b0c9d713a1) (w 0x359629d8c189ac7 0x12a26b3c3970fcd 0xe543594d698a0a 0xe5c3fa4d6b881e))) (q (q (w 0x206a6b5cd6b1adb 0x35ac43b445f88be 0x34cc22f86de9ad7 0x34ce1d0885288bf) (w 0x35be29785310951 0x26d607289b501b9 0xe8435c4d718156 0x35d61cc86b29ae7)) (q (w 0x275a6b2c1cd1ac9 0x14ec45e4d77890a 0x35e60e68510917b 0x1f926bdc3991091) (w 0x359c4054d7d872e 0x20541cc87e69aff 0x360e2428d629b03 0x3616189831508f1))))) (q (q (q (q (w 0x125a22ac45f08a9 0x73468d4d879b0a 0x362e14b82f69b13 0x363600e802303fd) (w 0x9bc1358c3b0b9a 0x36460e18cba9b1f 0x167c2d083531495 0xc5452585a29b27)) (q (w 0x161e6c98587079e 0x1c2437e891719a9 0x7fc01a81d69497 0x365e26d85469b2b) (w 0x1c0a6ccc55f0949 0x2f926cdc7110b62 0x94c4ee4be588f6 0x1374298854c9b3b))) (q (q (w 0x154c29884f49b3f 0x16d43864da18a9e 0x6cc2a94da38e06 0x369e2d185c31b4b) (w 0x1bf448b84291482 0x295a520c4e90e12 0x1d7a6d3c4e91b4e 0x199438081890c36)) (q (w 0x122c5bd86f30e16 0x154429185350a62 0x6cc35186f50aa6 0x13a4139829b0516) (w 0x10045208705088e 0x1bfa6d4c6fd0e12 0x152c2998dab872e 0x369c6d4859f0b86)))) (q (q (q (w 0x2906520870509d2 0x18bc6d3c5af0e19 0x36b627485509b53 0x1c0a6d4cda90e21) (w 0x189c330848b089e 0xb2437c86cb05ce 0x13a42cf8273052e 0x15d46d44daf8802)) (q (w 0x15426d4c4e91b5e 0xfac1374daf8412 0xb240ad874a9b63 0x10b456082bf0b9a) (w 0x1bf46d487051426 0x1542520ca410e12 0x1c42560c4930b9a 0x2e7c52b85751b4e))) (q (q (w 0x29061618cf31482 0x1bdc2ba85b30e21 0x16826d3ca571482 0x36ce2c18da98496) (w 0x284a6d3cda719e6 0x1cde38486fd0e6e 0x27746dac5b70e19 0x2f8437c4db78b2a)) (q (w 0x11b438186cb059a 0x33cc39b87051b6e 0x1bf427484e70b2a 0x100452086f70e12) (w 0x18bc6da47379b4e 0x1cde39b8a410dee 0x294a520ca6f0cc9 0x11ec3184a6f8c2a)))))) (q (q (q (q (q (w 0x2ca400283488c63 0x2dec6054b29876a 0x36d622687029b4f 0xd3c4444db78916) (w 0x2c5db4db986a6 0x33cc0cb8193046a 0x15942b68579153a 0x36ee25085370dfa)) (q (w 0xd7c59b851d19a9 0x36fe5468cf29b7b 0x1bda6e0c4e509a1 0xd8c2888a9d0b72) (w 0x1bf41d787030c3a 0x370e2508a930a6e 0x64c11a800b18cd 0x33cc27084d1032e))) (q (q (w 0x144458781df153a 0x128429b86fd166e 0x37162d5871498cf 0x370c2b2857b19a9) (w 0xd041998dbd063e 0x36f625087090dfa 0x1bdc6e1c5b90e05 0xeca6e4c2af1b8f)) (q (w 0x18726e5c347000a 0x2a1a6e6c3430762 0x2a4c6e68dcb0626 0x140c01e8dc90ada) (w 0x36f425085370dfa 0xdf448481ec950f 0x33cc0c986f306ae 0x15b456d82490a3e)))) (q (q (q (w 0x2d140c28b5b0aca 0xc843848315066e 0x32042858dbd0dfe 0x1bce2508537150e) (w 0xc1a38b391b89 0x1bcc18f870306ce 0x1c2437e8a871902 0x1bce6de84a10a6e)) (q (w 0x2ce42b2857f18cd 0x128418c8a93075a 0x1c3c5638cc69213 0x147456d83ef07ca) (w 0xd1c484831f0a32 0x1bfc38486fd0006 0x12843798b371b7a 0x24245c48ada950f))) (q (q (w 0x1c2437e83431b9a 0x24263798b370942 0xc7c6e5851d15b5 0x7fc0e94c678942) (w 0x2c3c1d285490452 0x31b42888b3703be 0x128454983190a6e 0x1a241c9823e9b93)) (q (w 0x1a8c20583db1262 0x6dc1d183cb01c6 0x15ec38784f70aca 0x30146e485bd0a2e) (w 0x13240128c67076e 0x1c04567834709b2 0x1c2437e8a871212 0x14dc2aa87070df6))))) (q (q (q (q (w 0x36f437f83210942 0xede3798b370e26 0x27ba1e5c3990e1d 0x16b438a43db8732) (w 0x89c2b3857d0e0f 0xf6c0d68cf316e6 0x1bfc0e781d10dee 0x1bcc2888b3703be)) (q (w 0xedc5a28dbd06a2 0x2882484c4a10a6e 0x1b407186a30816 0x8cc2b683a3174a) (w 0x65c0c986f5176e 0x1bf42be8cf3035e 0x14dc2888b3703be 0x1bd24f7c56f0942))) (q (q (w 0x1a8c2058a2104da 0x1e45d2806d01c6 0x27bc56d88e10746 0x242430e87250ade) (w 0xcdc19d8b450e02 0x1bcc1db8315069e 0x14dc38486fd0e26 0x77c6df43b78942)) (q (w 0xd3c5ad8b370a22 0x36f425085370626 0x372c1db85790aee 0xedc2bb8dbd1b9a) (w 0x13440138dba8de7 0x2cdc0ef8cf309ca 0x23861db84a10a6e 0x9c0c98a9d03a5)))) (q (q (q (w 0x1bf467984e509a2 0x24261db84a10a6e 0x2dcc01382310c39 0x2abc66349ef89a2) (w 0x8d2510c6ff068e 0x140128a8784de 0x27bc26485971442 0x24240bb81c70386)) (q (w 0xdc41b98a2d0e1e 0x1bf418f8c8111c2 0x15dc6de85370e12 0x12842b683b70af2) (w 0x23642d686f686e7 0x1bcc2b683730676 0xdce38a84a10dfa 0x159c29b822719b1))) (q (q (w 0xc641b346f38942 0x14dc4b08bb71b96 0x32ca470c4a10aca 0x1bcc67988e1045e) (w 0x31b40138acf09ca 0x373403c861d0676 0x1bf41b985650ace 0xedc6de84a10a6e)) (q (w 0x147c0ee896a8677 0x159c1138aa519e6 0x128429b857518fe 0xfbc271834686e7) (w 0x15946d389fd0b3a 0x2c00187090dfa 0xcec0e485371902 0x36f425083b706e6)))))))) (q (q (q (q (q (q (q (w 0x2d1413085a28de7 0x15dc18f834f09c6 0x33cc0e48c810de6 0x1c2437e8227154a) (w 0x14dc1db83730676 0x79467946f38942 0x320418f834f151a 0x15e411a8a9d0a16)) (q (w 0x14dc38486fd0aee 0xcec00580030942 0x336437983b706e6 0xedc25085370de6) (w 0x33cc0d683da8de7 0x2d6a1edc6ff03be 0x1444640831f066e 0x36f429b87090dfa))) (q (q (w 0x12843798a930ada 0x2cdc6de83da91c3 0x33cc27284d1007a 0xdcc19d88e10392) (w 0xedc37985670af2 0xc7a19dc5370942 0x2c3a1b9c51909be 0x15f41b984f70626)) (q (w 0x89c2b38a930af2 0x72459b8c4b19e6 0x1bf4001803d039e 0x14dc26b81b10e12) (w 0xede19d88890942 0x8a430e819f03a5 0xf6e2b2856700f2 0x5f41ed857d19a9)))) (q (q (q (w 0x14dc19d84d7076e 0x71c6e343b78942 0x135c0d883b719e6 0xcec44484a10a6e) (w 0x159c1148dc6876f 0x6c428f8cf30afa 0x142c19d888909ae 0x335429b84a1076e)) (q (w 0xede271831e8677 0xe1a1edc7070ded 0xa1c13543878712 0x1df420586a88713) (w 0x1bce23f849889bf 0x168a383c1e50a9d 0x102c35c48e1850e 0x10244144909880e))) (q (q (w 0x1ad24b0c9090d8e 0xbda4f7c7fb081e 0x173a510c2070506 0x27bc4034aa58a76) (w 0x10243f2496192c2 0x256447f4acf8d66 0x319e01a81fa96b7 0x9bc13580710471)) (q (w 0x238e0e788e28473 0x33ca633cc6703fd 0x1c4266cc20f041a 0x6c40ff4dbb8676) (w 0x41c5ad4dbd836a 0x36fe06088dd0212 0x305e2428541182d 0x372618983690715))))) (q (q (q (q (w 0x357400680110029 0x357614b8291105e 0x37361fb83510b45 0xc7425884330b39) (w 0x1c9a6e7c317096a 0x10ca6e8c169137e 0x129a6e9c3130632 0xc2434a44a78612)) (q (w 0x2e961838ba48d2b 0x258a575c3e715d5 0x14c451649638a76 0x237624188dc945b) (w 0x27ba500c4811401 0xc1450349ef9212 0x285e1838a16940f 0x25da38cc4810e31))) (q (q (w 0x12044f249778a62 0x1cce008873293cb 0x31322abc5570c1d 0x14fc60e460f8902) (w 0x31362978d50983b 0x356a62bc53d18ad 0xc1c34e4d518186 0x221e24088868d3b)) (q (w 0xdca6adc3071b4d 0x14ec47143738966 0x369e20e8dcc91c7 0x2b6a467c009119d) (w 0xc745dd4adb9322 0x304e2978c129777 0x30325d5cbab13f9 0x12045ea4c0d8a82)))) (q (q (q (w 0x364e4cc8d9297ab 0x2e1a6b8c1791ae1 0xc345b34b878a5e 0x128e34a84a296cf) (w 0x1626e6c4850719 0x33202bc0570006 0xd9a02cc0c9000a 0x326284850b007a)) (q (w 0x1cca066c53313c9 0x12043ae47338306 0x279629b8b0e8ebb 0x36fa587c0051ae1) (w 0x14dc5a84d718906 0x2d9e1898b6696a3 0x128a598c5371661 0x13c6e644a38012))) (q (q (w 0x269624089a49b7f 0x159a671c79119c5 0x2c7a6e6ca930b12 0xea41a34b1f803a) (w 0x2bf21d4c8890942 0x13246004afd8006 0xe5c36d4dd5804e 0xf40ef81d69baf)) (q (w 0x284c56f4dd98a06 0x3776140826c9bb7 0x9b225fc323097d 0x12cc0644ddf848a) (w 0x12bc6f1c31b1bc3 0xa0c13e898c9bcb 0x12c4259854c9bcf 0x1fdc19188469bd3)))))) (q (q (q (q (q (w 0x37b61a483fc9bd7 0x364a6f7c1e519f9 0x8c41384df1833a 0x37c41374df3816e) (w 0x13445a284f69be3 0x37de039856c9beb 0x37e642384db10b5 0x74a6fdca510e49)) (q (w 0x37f62858509007a 0x159a6ffc4a7099d 0x94c2cf4e01899a 0x134023861c9c07) (w 0x142c640852c9c0b 0x210c26d88569c0f 0x382e0088c489c13 0x81c0c18cdf001a))) (q (q (w 0x4434942038406 0x337e41c8007001a 0x153a689cd1309ad 0x1bc0854e0d8a4a) (w 0xaec15c8cea9c1f 0x384e6d587049c23 0x153a70ac0b504d9 0x8bc67f4e178a5e)) (q (w 0x37340cb84a89c33 0x38761178b6b1c37 0x2daa70fc4691415 0x1fca710cbb5035a) (w 0x38964288e238732 0x5ba713c3990fed 0x12bc003800d0022 0x38ae11287329c53)))) (q (q (q (w 0x34716c01102d1 0x137c3b64e2f8306 0xd2c181838489bf 0xe2e0f9838a8697) (w 0x25ba718c4db0b1d 0xc3c5af4e338a82 0x26ea5afc309060a 0x3ac2eb4e35809a)) (q (w 0xb1471540ed81da 0x143a71cc2b71c6f 0x9b25c8c50d1722 0x38ee1178b6b0046) (w 0x8c0ca8e2b04d9 0x38fe20587409c7b 0x390612582c719e5 0x390e00f801d04dd))) (q (q (w 0x31a19ac335070d 0x27a2722c419085a 0x802723c2b70066 0x7846334e498336) (w 0x393603782b69c97 0x1442727c06f04d9 0x14ec4e94e518a76 0x78c2854e53917a)) (q (w 0x2ec1364e559c0e 0x39660ce826a9caf 0x9b413781971c55 0x39761f38a629cb7) (w 0x13a457ccaf911c1 0x39861038c1c9cbf 0x3352731c3230dfd 0x16a43864e65857e))))) (q (q (q (q (w 0x39a629c870c9ccf 0x3982735c33b0e19 0x56417b4e61839a 0x26f2737c2951cdb) (w 0x26f613c840b012a 0x38a2738c53d12dd 0x38a2739c24b1a36 0x29f273ac2810516)) (q (w 0xa742d04e7784a6 0x52e0a584989cf3 0x31561ec80bf18a9 0x1af400680110d49) (w 0x15a273dc6bd000e 0x1c00a47538ea6 0x39f64178011001a 0x39fe144818f04dd))) (q (q (w 0x3a06008800702d5 0x9b412581af0306 0x38a46e64e8384e2 0x3a1e14382831d0b) (w 0x1c9a744c4810fcd 0x1fac008800d000e 0x1fb40c4876a8e4f 0x21a643484bc9d17)) (q (w 0x181c46a4e8d83da 0x3a4607786de9d1f 0x338a749c12711a6 0x334415f8e958b66) (w 0x44714873312d2 0xb34168858b18ba 0x12c4259854a9d2f 0x167c2e285529d33)))) (q (q (q (w 0x3a5e74b820f09d2 0x3a4274dc5750b3d 0x139c44d4e9181fa 0x60c2a984b10b2e) (w 0xa5c14882d105de 0xbd424d4e9d9d2e 0x284c2ce85c31582 0x14940c184b30a46)) (q (w 0x3a5c14882971d3a 0x245c178849a85eb 0x60c50982f509ce 0x3a7425985250a46) (w 0xbd674b82970522 0x338a560c53116e5 0x149473e85b7057e 0x3a5c14b82910a2e))) (q (q (w 0x185c30389b29d3b 0x26ce0c4822104b2 0x35744edc52f13b5 0xafc6718e9f9366) (w 0x5ac334896919a2 0xa1c3b9827302da 0xa4414b81831c52 0x3a7c6684ea19d2e)) (q (w 0xa9c47581d312d2 0x38a4143877304e6 0x79c74b8291052e 0x3a7c15f87909d3f) (w 0xa447508007105a 0x313274fce97052e 0x33444d98d5d05de 0xafc67188eb12d2))))))) (q (q (q (q (q (q (w 0x3a7c00684b1105a 0x38a4143877304e6 0x23ae74b8291052e 0xc6c16984730b95) (w 0x4425a82f5063a 0xa4414b8e9d11d6 0x137456042f59d2e 0x38a414381e705ea)) (q (w 0xbd674b8291052e 0x14d4475cde919d5 0xa4417a898d0416 0x1ad2148ce97052e) (w 0xa4217ac09f0122 0x62410c429185a2 0x44003872e8433 0x3f4365498d801a))) (q (q (w 0x3c436949b381ea 0x1bdc04987889583 0x24c3b64d5d8d56 0x234a74ec2f50d52) (w 0x263274fc1eb1192 0x44668498d903e 0x3a8e0c489929d43 0x1aac3c986f70122)) (q (w 0x3a9e2ee8c1e9d4b 0x3aa63be81891089 0x365a755c09f04b9 0x6b41004ead8cfa) (w 0x12f42b78a329d5f 0x1764337858f11be 0x8a459e4a339106 0x34ae0e38d2a9d63)))) (q (q (q (w 0x7a2759c8651589 0x7840fd4eb58372 0x3ace75982e89d6f 0x202a553c4e5154d) (w 0x287c2fb4eb98b72 0x2f8e3038be2943f 0x1bca308c6110d09 0x1bce0a78685885a)) (q (w 0x3aee25a84b10b39 0x2b6a75ec00b0469 0x3afe18483070622 0x3b06149829b0e4d) (w 0x752761c22f0ad1 0x23e2762c6950a0a 0x5f450a4ec7829e 0x3b260c881fe942b))) (q (q (w 0x4f2765c5b90ff1 0xeca09ec0490156 0x115c3194ecd8e7a 0x67c568445788b6) (w 0x391e0e58e4695a3 0xc7a767c10311fd 0x62425e4ed1968a 0x3b560dc89b89da7)) (q (w 0x167a76bc04703f9 0x10b42d04ed989ba 0x12840c98dc09db7 0xdcc2a74dc18a76) (w 0x82410285f886e7 0x3b7e1af850c9dbb 0x146c6164ee18a32 0x39c673887fa985b))))) (q (q (q (q (w 0x234e4db85f111a5 0x36fe60680271b7d 0x3b8e2b68a930765 0x3b963f283970ff5) (w 0x3b9e0ff838309ad 0x26ba774c5171305 0x17242a749af8ade 0x3b2e76587889dd7)) (q (w 0x372776cc010aa1 0x2fea777c24b04a2 0x7c6004ef181de 0xb8e43382e29803) (w 0x3bce2f882ab0249 0x148c2748b810b45 0x139c2a84ef58536 0x3be607e8af09def))) (q (q (w 0x2f6277dc1dd05b1 0x2adc2c94bd9829a 0x3bfe24287e49dfb 0x125c2348a130931) (w 0x3c0e291831e9e03 0x2f12782c4a118fd 0x1e411a4bc58a26 0x3c2628b8e169e0f)) (q (w 0x14dc250857b1da1 0x3c2e74e87009da3 0x344a786c1210d21 0x30941374f0f8942) (w 0xa0414585f8984b 0x76c0f1850c9e23 0x22c4458c249e27 0x309617488f50c3e)))) (q (q (q (w 0x30ea78ac08b11e9 0x311c1358c671b1a 0x25845794d8d833a 0x363e6338d8e9e2f) (w 0x253474d83530eb1 0x13cc1a985a08eb3 0x18ba5c7cb8f0b06 0x89c59e4f19836a)) (q (w 0x18ba78ec4a11e37 0x14747684f1f89c2 0x3c8613986149da3 0x3c8e122824b04d5) (w 0xc7a792c1b70a99 0x2d9c48b4f2789d6 0x3cae0c782389e53 0xa1c26e820b1579))) (q (q (w 0x21342d4885a9e5b 0x16ac2d488129e5f 0x3cce64d87a29e63 0x35b279ac9571981) (w 0x121479a8f37880e 0x169c40b4f3988aa 0x216279ec5ab1e77 0x3cf440d8f3f8b62)) (q (w 0x3d0e2d588189e83 0x8bc7a04f4590b6 0x57a7a4c26d1e8f 0x1f2c1114f399e72) (w 0x3d2e4a08b488f97 0x22827a6ceab0c32 0x113440c4f4f8b7e 0x2d242f8865d0916)))))) (q (q (q (q (q (w 0x3d4642d877d0e26 0x3d4e5a4844d14b9 0x17c43308b491b6d 0x1e9a6dbc61f0c4e) (w 0x36dc4ea86f91ea6 0x2d246d54db7979a 0x2c0a7a9c61f0be2 0x1dfc38a8f5584ee)) (q (w 0x3d446db8f578f72 0x1edc65187129b6f 0x2d227a8c407127e 0x3d4c1754f599176) (w 0x11344ab4f5384ee 0xf647a88db69eb7 0x16326dbcf39028e 0x20542a884d90b7e))) (q (q (w 0x1a4424583a1089a 0x3d4665f86cd0cca 0x3d443db8f5b1031 0x11242d8823e9ea3) (w 0xdb42a884d91036 0x1a4424583a110aa 0x1ee442d86cd0cca 0x20ee7a887e11076)) (q (w 0x9ac48881f11c71 0x8141048e2b19f6 0xe842268815101e 0x39fa7a8c2a70916) (w 0xba467a86f91682 0x18a445d82c103c2 0x39fa5a0cf510cca 0x72c0828e391e2a)))) (q (q (q (w 0x244c3dc883d0e2a 0x2d064cd88c31682 0x2627a8ce3b1e75 0x3d44396802b10ea) (w 0x20343e1872b08ae 0x38e204cc44d1336 0x122a22bc21103b6 0x334c36686650132)) (q (w 0x38e671d8f3e8133 0x9bc42c808b0e81 0x41422b81ad16d6 0x194c40d8e391226) (w 0x266c04c883d0d9a 0x266660883b1682 0x101c42d84071e85 0x51c6db883b8132))) (q (q (w 0x16fc2454b419e72 0x189c44186610b22 0x9cc71cc2eb0c46 0x3cfe1628cea9e73) (w 0x1c006816904e1 0x3d0e71581830022 0x8147a8c3a110a9 0x154279fc83d1e7e)) (q (w 0x3a426c885508ae 0x220c09385930742 0xbac30f86230be2 0x20f438a8f431e7e) (w 0x57c13984071e72 0x115c1628cde88af 0xb1467a445782be 0x122a22bc15f08ae))))) (q (q (q (q (w 0xbac6604f379e6e 0x3cfe33286291e73 0x12140a384551e6e 0xa2406a827308ae) (w 0x115e5a08db704fe 0x2d0615b81dd05bd 0x232609488c903dd 0x6140458db78372)) (q (w 0x3d76135826d056e 0x213a7afc3a31d85 0x22045624f618b5e 0x2bc657882ea9ec7) (w 0x255a22bc4571925 0x13a43bc4f658802 0xbfc1f04f678ee6 0x2d245e64f6985f6))) (q (q (w 0x3db64dc865e9ed7 0x51c66988751ed5 0x27c49a8ac49ed7 0x296e21c8a5a926b) (w 0x1dfc0a38ca30e29 0x8bc79d4f6b9ed6 0x16ac4884f3b8b56 0xa9c79d826d0162)) (q (w 0x11c53b4f3b851a 0x9bc0d88e369edf 0x26642d0859f01ae 0x3c541374e37851a) (w 0x168c1628e2b0362 0x8bc1128e371586 0x33c2561c28d1332 0x2c42d181b1001a)))) (q (q (q (w 0x9ac16082c501ae 0x3cec56182b704da 0x115c146899b1332 0x6c42d14cf19ed6) (w 0x51c6788cd29c6f 0x51c561871499a7 0x35c71b873e9587 0x9b413582c1058a)) (q (w 0x3dac1468cd31586 0x1484286445788ae 0x16a42d3884a8a43 0x334e19189c89587) (w 0x18b2678c0771815 0x2ebc2d083a30802 0x287c094462d8af2 0x15842b18cb2943f))) (q (q (w 0x3cee08f815e9c6f 0x57c7b5c4851acd 0x3dce5c085a09ee3 0x3dc622b85ab1ee1) (w 0x367e0f281e11b3d 0x3dd638a84851a49 0x29745a44f3b9e76 0x115c7b88f3a9eef)) (q (w 0x14860e3852088af 0x330279dc4851a05 0x134100445788ae 0x115e22b8c929ee3) (w 0x3dde40c84071eed 0x3de62038a5d149d 0x1dbc2458891183d 0x36b27bdc93f0da2)))))))))) (q (q (q (q (q (q (w 0x3de440d4f7d841e 0x3de642d86ef0efe 0x136440881671da5 0x196c5c58bab0cd6) (w 0xe742008403102a 0x19bc32e848b0742 0x197c5a485f50be2 0x205c3e1880d1026)) (q (w 0xe846a68814873b 0xbcc67581fb0362 0x27c316839d039a 0x169c409876f102e) (w 0x162c62e85a90b56 0x21521cec2990576 0x18b41d0873f1efa 0x206c04f85b110b2))) (q (q (w 0x1154243839d0efe 0x54c0a682bb07b2 0xe760a68cd50532 0x3de42d58f770edd) (w 0xe7466a84550807 0x321cec14d02a6 0x3d1c1ce462d84a6 0x169c33b4f7788ae)) (q (w 0x250c0d8862d1226 0x35c0588b8b15be 0x3ddc136826b0576 0xe74142899b1332) (w 0x3874714462d88ae 0x3afc7718169152e 0x2ad42454f7784d6 0x1cb44098407152e)))) (q (q (q (w 0x3d042d485ab1032 0x3d1c136808b08aa 0x297e0788a5e956b 0x1bbc42d881b080e) (w 0x22c0588455156a 0x54c3168f4704da 0x115c1ce82851336 0xe7622b814d1cca)) (q (w 0x324a22bc5a91045 0x184c12d439d873a 0x18b620388188c27 0x9dc5234ab58916) (w 0x1ddc2d4877e948f 0x199431489d49ef3 0x3d867b088589eff 0x359a7c0c5a710ad))) (q (q (w 0x32fc4ab8f83889a 0x2544914cbf8802 0x3e0c2454f8584ea 0x3e1e1a984329f07) (w 0x3e262d0859f079a 0x3cc442785b51035 0x3e361ca88489f17 0x2fbe4e08bef0d51)) (q (w 0x27064e089f30d59 0x1a8a4f9cbcd0efd 0x2f361ec8e9d012a 0x322a7c7c1c71975) (w 0x169c3624c8b872e 0x63c32881fe9f23 0x60c0068e809f27 0x160c14985a09d03))))) (q (q (q (q (w 0x3e5e164815e9f2b 0x3e662e6839d090a 0x1c927cdc5b10f69 0x147476f4f9d8aea) (w 0x17347cb839c9dbf 0x293c2278a5c9f3f 0x25a452b8e2894bb 0x340854fa18aea)) (q (w 0x16d44254fa38022 0xc145ca4fa58b62 0x16c43884b958a12 0x3ea62d886ea9f4f) (w 0x209a7d5c5b110a1 0x3ebe4058fad8b62 0xb1c0064fb1845e 0xb1c161898c9f67))) (q (q (w 0x3ede2d588089f6b 0x3eda7dcc5b11009 0x176c2a34fbb8592 0x1fe47dd815e8bb7) (w 0x3e662408f99090a 0x2a8a7dbcfb70ff1 0x101c52e4aa384ee 0x3efe2d788129f7b)) (q (w 0x3f0642985171099 0x14327cdcf9b0f4d 0x16c44e64fc386c6 0x9fc7a14fc5918a) (w 0x7447e14fc78512 0x3f1c1364fc38b9a 0x297e2278a5e9f8f 0x101c52f85b50dcd)))) (q (q (q (w 0x23d45f086ca9f93 0x12cc1638fc70116 0x1a327e5c407090a 0x1b8c7e380b1014e) (w 0x1b8e2da8e7c8d1b 0x9b4144827f058e 0x208a7e4cfc90116 0x180c0f74fcd8b6a)) (q (w 0x3f3e4968b488c07 0x3f463f785af0fe5 0x142a750c8371d41 0x3f4e2e68e291d02) (w 0x3f56184851d1701 0x109c27287250952 0x1ccc14d8a571d36 0x3f5e25985750452))) (q (q (w 0x1ccc0098ef513ad 0xb1c25982c3046e 0x3bd61ec82c71fae 0x3f663f385b50fdd) (w 0x3f6e4ab840114ad 0x39f27eec80f0e66 0x2e0452b4fdb9fb6 0xc242578e2906e2)) (q (w 0x15d42e68c7f0a1a 0x16d47ed4fdf8cc6 0x111c7ef8d031fba 0xb0c2ba8663055e) (w 0x3e947df88169fb7 0x10045f08fa89f7f 0x142c2528e290eaa 0x17347df8d67055e)))))) (q (q (w 0x3bd416182c71fb6 0x16c43f94ef59a06 0x6e47b68d029fb7 0xe747cc8ef5056e) (w 0x3e7c09781470b9a 0xabc7ef8fcc9deb 0x3eb440582291fae 0xada7b6c80b07b2)) (w 0xb1c7b68fd79daa 0x3e7c0978ef50f52 0x3bd632f85cd073a 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14499438098204019736582),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,1053922586415644778),(43,113261375897743),(44,963870386419859607),(51,65289816507438526505386137),(53,116560246309013),(62,10478165015062468829203),(66,1094498417932353582),(76,23021416404347057332876054873935098466034220990551),(78,9187573055923462873301),(100,8781713157805590560972),(102,1085485721589465289),(118,123615100178952994481725446),(121,9335174031210079281335),(138,121508115734677),(142,995414277254021273),(144,238046348001302),(145,188568324751382),(158,6457081089160232771719),(165,1013431976445862045),(179,194621209395299),(180,873790146729820294),(181,873792345753075846),(182,873796743799586950),(183,124804368777350),(184,873791246241448070),(185,873793445264703622),(186,873797843311214726),(193,107214464712872),(198,10847144912192706764806),(209,819750800968704134),(210,1035923583082487942),(211,1035927981128999046),(212,1035927981531652230),(222,10994736881380184383498),(224,72844938756707060769087634),(233,837765199746654346),(234,1053937981860438154),(235,1053944578930204810),(257,71939498851661743459262606),(265,1121530463808970968),(266,8855306451275415355552),(267,131954281685166),(268,31435871654542306642878486),(273,11289920815357093109778),(282,837769598330101906),(283,1089971177462849682),(284,8929061902373466046630),(287,62476231120297846563905720427876024386),(328,139104932995265),(336,1116998273120780440),(337,35737886384166),(369,292764764185247766),(378,963853886832238615),(389,8966176081197418266670),(404,569519823323580325634753282182),(405,1468220762757849094),(406,1468229558850871302),(407,1468229559387742214),(410,932356187030143111),(413,1094503917570736158),(418,1035945575865450695),(419,963883583378350214),(420,1035941177416278150),(421,71939572769262770939617482),(422,1035945575865442438),(428,247615514018881117781284241414),(429,1099011915513651410),(430,12175328519691929477130),(432,123709958037664),(434,128656686547147),(435,113263389532298),(436,128656552321162),(441,596759038692839543301761155248),(451,113813011087502),(452,1121502422369714342),(453,71939277553795348355735723),(462,623993719151244479538979348567),(466,5111756551216299013700069774164103),(468,601710798849976560801864597704),(469,12470512453668838203410),(473,117661972979858),(474,133055135768722),(475,75264229494205887253414082),(485,131951999180830),(493,138550948642846),(513,623996739915965223262625652767),(527,8412692696941886718105),(554,138553498763357),(555,128657893859424),(559,138548934877277),(560,307039356319764441765379588124),(566,9335079443521531822237),(570,138553499295900),(571,15772401871),(591,968389382498336903),(593,68613440138143526198296711),(594,16242229475),(595,16242262243),(596,15705358563),(607,13208337187767973437478),(623,9150548930945954291766),(631,10588976081698453446681),(632,1117024664621465768),(633,1080992019110232232),(634,1117020816129196200),(635,1117024664621220008),(656,8781708637711678005421),(660,1080994218401956012),(661,1135037413930401964),(662,1135039063399170220),(683,1819518576525467666),(697,13724936101522781667380),(706,5132063721132041249219137427275970),(707,5111783787408652626005323712725159),(708,1135043461982617780),(733,15053101673180065120314),(744,247613398103490317664657686534),(745,14610379815411035881530),(746,14942159955973048975366),(747,15089733908562725388294),(748,3449143),(749,176479200444520),(750,19260629030),(751,3547439),(752,20871389240),(753,3318037),(754,3186967),(757,3449113),(758,3547417),(759,3416349),(760,3383583),(764,963869287847886934),(765,13023811191989384503318),(769,292764765259120678),(771,3481903),(773,29058523174),(775,968391031765778567),(776,3055923),(777,1589801458478759958),(778,23689961528),(781,3547447),(782,711649014735487006),(788,3547457),(789,3187043),(790,1116946039942357079),(791,139104396075240),(792,616563661100750440629039333570),(793,1837523629186318402),(794,3187015),(796,3318087),(799,3383631),(801,3481935),(802,76472970819346635488239769),(804,3252563),(805,869295345343209638),(806,3449175),(808,824256049930616982),(810,3383643),(811,3416411),(812,8523395679932775022793),(813,1824012830304206914),(815,1425454),(816,3514721),(817,1139547611231781084),(819,3285347),(820,1035908187906162790),(822,16175161566),(823,3449191),(824,7084382990303103352984),(827,1089951383434608754),(829,4464621031976212299832),(830,24763703352),(831,1121520015226888345),(834,1121520013012099225),(835,1080944184179867760),(837,8892402629997462372525),(838,463044889616795187245699121180),(841,1116972981198831736),(842,16040878255),(843,16645005533),(844,837771247530205330),(845,3416445),(846,8523350641186648252554),(847,108210888601076362436591694),(850,684627416971264024),(870,3547201),(871,4464580488032076365849),(876,2940993),(881,1053941280395296859),(888,1035941177416278159),(889,136904298455193),(899,132507124498605),(907,1040450275608486035),(908,1040450275608510671),(910,819735405792378934),(911,837749804301860922),(913,864771402066083904),(914,1099011914909532372),(915,927840490828922958),(916,1747451636638908482),(918,80273610948698),(919,1008886590141939808),(920,64080595611984007657504902),(921,1026919683100868776),(922,1085498366912733360),(923,9335174030106943537182),(924,252231819058208793),(926,1035943925054292115),(927,1135006073687965820),(928,12618090910408166268950),(929,614090803816416130059611087046),(932,1139547609419415733),(933,76473745596118427655225504),(937,73753441168057331587858579),(938,1121523315305160857),(939,1121523315976560841),(940,76473745663680668939780273),(942,8966090515553747280019),(943,11437373169657520111641),(948,68008792688825782694953014),(953,819754099772031030),(997,2312358120432819174024336059219974),(1053,2810231494671271647079596542228405574467067991),(1070,1117005965339533409),(1071,1117015866715603057),(1072,3383655),(1073,2941249),(1074,2629919),(1075,176473696845846),(1076,1364647868610920486),(1077,3800470670434248286250),(1078,1058470172145868939),(1079,9150621011627119288416),(1080,69518842983037269615321177),(1081,23018872888),(1082,2351169),(1083,9150666047626010296409),(1084,1288079525166702614),(1085,29058670648),(1086,24092614712),(1087,2941215),(1088,19260776504),(1089,3449209),(1090,544999333566095416),(1091,1071975473000079495),(1092,1094503917638443206),(1093,3383599),(1094,4464634536726975152184),(1095,13872496542763753201752),(1096,2892063),(1097,23689682966),(1098,3088695),(1099,130307900334302),(1100,36573843430029008950460454),(1101,76473561164708137047490754),(1102,28186255416),(1103,4464621029226359300152),(1104,544999332492353592),(1105,3481959),(1106,824256599686439062),(1107,100617260703894),(1108,176474770718758),(1109,130857723322563),(1110,1071978770998050887),(1111,127008023109834),(1112,614090803816416130059610947782),(1113,3023207),(1114,8781650092016101015691),(1115,131957099675745),(1116,1071978770997665931),(1117,3547423),(1118,1058448728514674830),(1119,1360143716006092842),(1120,9335137990867584409801),(1121,828762948495417479),(1122,16106922074),(1123,1080949679992873053),(1124,211692274780987414),(1125,131953878376506),(1126,166033168457775),(1127,68916963040788673358667911),(1128,1523819),(1129,50032141623327),(1130,166033436925999),(1131,11142671185719375781918),(1132,8965991420966902775942),(1133,932354531118497878),(1134,968374535870169230),(1135,11437526296992653131814),(1136,1121523865061171383),(1137,1062978716488294539),(1138,20334239770),(1139,27649384504),(1140,157233854013465),(1141,72846562092705195218010280),(1142,176478126571608),(1143,1121523864993988761),(1144,1139547611231568050),(1145,9335137999664885547210),(1146,4362330134),(1147,86319984803898),(1148,1013431975439237273),(1149,1121530463808848073),(1150,8191286710067912761498),(1151,963850593868234838),(1152,1013428124329910420),(1153,2892097),(1154,1085473625417785504),(1155,3514703),(1156,1008889887535603799),(1157,138550948094010),(1158,16912957498),(1159,1008909131405295712),(1160,707150362641645626),(1161,1134987379708313724),(1162,76472970819346635487969433),(1163,9335079445721964413122),(1164,716150961873731630),(1165,5866722219609308217422),(1166,21542330406),(1167,125906967806108),(1168,3383607),(1169,292764765796057110),(1170,292764214899187734),(1171,2810167),(1172,1292563883072208918),(1173,16980418780),(1174,2810143),(1175,3579060201952221806617),(1176,3383639),(1177,3088727),(1178,3209985700644520189978),(1179,1292563332980850710),(1180,1400667868462891030),(1181,9150548936445525671993),(1182,1040432131183337622),(1183,9150593984536427307062),(1184,3514655),(1185,9187573042176412975271),(1186,9150593972441799458873),(1187,8191286716664982528139),(1188,3247018808625449877526),(1189,1013412731167121555),(1190,1139547611231617208),(1191,15973753047),(1192,133606032556210),(1193,16309330098),(1194,842270997189091467),(1195,53332488683585),(1196,67103315912804819283296390),(1197,842260551895662682),(1198,8781708627814328426662),(1199,8191196638075298168971),(1200,1117015867252736089),(1201,1062978718233223343),(1202,932341340804694166),(1203,14899863727),(1204,1139547611231699122),(1205,1094504467595583658),(1206,4362461222),(1207,15973753039),(1208,950360688727310483),(1209,1139547611231748312),(1210,2744607),(1211,1085494517078286505),(1212,2941271),(1213,71939277553793149131014278),(1214,1035945575462789254),(1215,101167352160422),(1216,396364600662286358),(1217,1917114),(1218,11437373169657520209951),(1219,130857387450534),(1220,13208413754460270542886),(1221,35737886253078),(1222,1008905284121591904),(1223,1008892084880662555),(1224,16309330130),(1225,25841073643542),(1226,1085498363892539559),(1227,8781519474430888452238),(1228,16711983288),(1229,842274297670213779),(1230,1085498366644265136),(1231,3481969),(1232,1139544861915709645),(1233,130857655943341),(1234,1071974922706862215),(1235,864792845160399020),(1236,1035927975893524519),(1237,8781650092012610896007),(1238,73450877460088965743984778),(1239,1693488165703065656),(1240,13872496542762679066649),(1241,711654509138894875),(1242,55617229250801190030196882),(1243,3375169),(1244,4362461226),(1245,71939277553780504478728327),(1246,4464580488031405129753),(1247,113812541137055),(1248,1116998270905163831),(1249,138550948733084),(1250,74962293209729256948269256),(1251,13872496542762075086873),(1252,13208332681418425950255),(1253,932333094467453063),(1254,133057014022241),(1255,1071985919098314891),(1256,131956428505167),(1257,1071985919098216587),(1258,175929981149239),(1259,16107815009),(1260,13872496541113814548536),(1261,1139543212648317098),(1262,1139544862318485724),(1263,131951596675096),(1264,7084261359569871495198),(1265,131956429406286),(1266,76171292834334579537576138),(1267,139104060407989),(1268,130853629173902),(1269,1071952929991499918),(1270,8633918497494601515146),(1271,1008923974476701785),(1272,3023191),(1273,16912924726),(1274,8892402627248079364297),(1275,8191327264457946112150),(1276,1013428127551529110),(1277,8781713157805322133643),(1278,15772475614),(1279,131954280882240),(1280,1040449725315760270),(1281,13208413754460270772294),(1282,999917328870465671),(1283,1026942225639629000),(1284,74962293218737005958824136),(1285,8412728726839155589314),(1286,864793395117564060),(1287,16175055055),(1288,100616656593031),(1289,9187505493132019597506),(1290,1116998273120706712),(1291,1026942225236975816),(1292,13872496542762007986201),(1293,75264635363109006095352008),(1294,1121515066820534441),(1295,25841342078998),(1296,869295345141883040),(1297,1035929630799093894),(1298,69519986937908557633470598),(1299,8486326530506415587462),(1300,106115020226720),(1301,977398780709625990),(1302,136905372827879),(1303,157236001497113),(1304,995412079573213371),(1305,8539496118570289373311757392994342),(1306,16106864719),(1307,1094477526070509718),(1308,136905573081145),(1309,1094477526070542490),(1310,139104060383445),(1311,8486186851289478258712),(1312,194071923007513),(1313,123709555220639),(1314,4665511348960878666577369881968834),(1315,4464548965585007419447),(1316,76171182144862937690120394),(1317,1013431425616298014),(1318,1896081970556502072),(1319,10551947485560401289245),(1320,133605831188693),(1321,1585320401323089945),(1322,1121530462063894697),(1323,136905573990569),(1324,16107044923),(1325,28110883009826141495312406),(1326,29319808829440772280672285),(1327,3579078226246335963158),(1328,1288077324264357913),(1329,1094498968359362743),(1330,252231819058208790),(1331,75264598406563314047271062),(1332,1693488165703065688),(1333,1121528814340202672),(1334,8412728726838417309849),(1335,3579082729298489442329),(1336,4464621031976145272902),(1337,1288061931101593622),(1338,1040449725517127830),(1339,932341341543014542),(1340,123709823844559),(1341,9335124487216131858637),(1342,1099011914909311159),(1343,16912859182),(1344,833232459302371393),(1345,626472622171621152806246392008),(1346,3210026233591258038303),(1347,56221839824645732097507474),(1348,1950089428668301334),(1349,1544765462205054998),(1350,9187550532427432263849),(1351,125908511481958),(1352,3514711),(1353,133605831123122),(1354,1396214294534086678),(1355,8966176068551893532811),(1356,23018594326),(1357,396364601467592726),(1358,73450914385104509913620614),(1359,8892402627248079167657),(1360,544999332492353561),(1361,4464503914743112024095),(1362,15772401839),(1363,1121523315305357481),(1364,157240564899862),(1365,569519521424225367597751271618),(1366,123709555335328),(1367,136904298954967),(1368,175926222970905),(1369,1049444827861950624),(1370,12987624773931600920663),(1371,123709958094937),(1372,1950088878576943126),(1373,623996742240588306150480822446),(1374,8486331036855090659496),(1375,5030592245946530158944270576828599),(1376,6862891406993494630427),(1377,16242262141),(1378,1288077325875011610),(1379,1067476821644869837),(1380,71032878404550149321367746),(1381,1121529913046130869),(1382,307044495029306091031446962228),(1383,7896134288640320413774),(1384,8781690634858376061063),(1385,1139544312227045589),(1386,101167352135815),(1387,1121529911972389045),(1388,355825057190371354),(1389,9298276039463033012434),(1390,8781704143458235154630),(1391,1121530462130938039),(1392,15503966415),(1393,127008828539079),(1394,9298244511517399384268),(1395,9335151511563212128460),(1396,1022417731398590602),(1397,14564352151),(1398,1053937981860438159),(1399,27716214810),(1400,35737886253082),(1401,72846562344876531941646392),(1402,16175128798),(1403,134156727500883),(1404,623997044361371742119478616244),(1405,41210997066852412905024768521708699798),(1406,102265051635847),(1407,10551947485558790660121),(1408,1094475876803010707),(1409,391848905467682847),(1410,828762948696940713),(1411,3247018815222519644185),(1412,8966117537150907105427),(1413,1085498367852019885),(1414,8523395679932774604935),(1415,55616823422433217888854151),(1416,12618009843415447429145),(1417,71938244396500788295458962),(1418,544983389170819097),(1419,123709823844567),(1420,31133086873890274500886550),(1421,15772426447),(1422,5132066196407620016681475903127746),(1423,999917328870269063),(1424,8781713157805590683853),(1425,8191178615430451503246),(1426,132507124990125),(1427,235851754471512),(1428,4908912643605128467963932409708744),(1429,1085494518957662409),(1430,9187550532427432255689),(1431,76473450479736795956920521),(1432,614091710584585833374241325254),(1433,623996742166823858302160109778),(1434,4929207435329698817189611755372738),(1435,1094504467595583690),(1436,1139544311555875029),(1437,8191327264457341984921),(1438,1139544311555596466),(1439,1040432681274646678),(1440,76169411027718040785748122),(1441,824256599686324374),(1442,1071983720075436198),(1443,76473192009122789901680778),(1444,157236001693727),(1445,1585335794821431325),(1446,1085498367919333545),(1447,74962293218737005958824105),(1448,73450951463264434129584322),(1449,8523395679932774531207),(1450,133053122240658),(1451,1139543212648243401),(1452,11437526291494759243798),(1453,67102135172563114608607318),(1454,12618036865563303231567),(1455,9298240007917838819515),(1456,1085494518286573769),(1457,76473450479738445694050464),(1458,1013431976714756297),(1459,9335142504913780195529),(1460,1139547611097555175),(1461,1094477526137757862),(1462,1094477526137757735),(1463,4464621029226359300121),(1464,8191327264457543041159),(1465,71939646596776408078729384),(1466,1139544862318362829),(1467,21476352065),(1468,1085496717980852429),(1469,9187505488733838868674),(1470,7626800096939443895885715120914528),(1471,589329584920792354225089265858),(1472,9187505488733100589209),(1473,1121502421899804825),(1474,38219929817918142491045490299267252418),(1475,132506923630797),(1476,76473302905787504613982402),(1477,1121523865061171353),(1478,4706091024657837519533771406647470),(1479,626472924366146514227314466984),(1480,1090000867967975594),(1481,1085498367650767017),(1482,589330793994194933590863241416),(1483,842273746773524627),(1484,1121529912375042229),(1485,1121523865061089449),(1486,1121523315305275561),(1487,9335174030111171870889),(1488,864788446912536744),(1489,1121520016703463627),(1490,116009685147786),(1491,113261912268854),(1492,71939646596776410830545111),(1493,616567590700050082070653157529),(1494,1288059732078313497),(1495,1121529911972421813),(1496,626472924476854022259514900667),(1497,7261706826296608980219839304622159),(1498,73450729886136926427529384),(1499,71939757254709658328088714),(1500,227052842377241),(1501,9335174029561080512725),(1502,9187564044322335940742),(1503,123623216985055448724135965),(1504,67706967170390784734363800),(1505,1008927826257715356),(1506,202326046220401),(1507,1288079526777315350),(1508,8781708647057862017163),(1509,8966117537701804040339),(1510,6715326495140123959319),(1511,8966117537701803770003),(1512,76473450479740094625972418),(1513,1117015867454570701),(1514,1071985368604729545),(1515,1094477525197996179),(1516,869291496448450713),(1517,6899901992032109551670),(1518,128655075008566),(1519,8781713157803979694219),(1520,436899197540114461),(1521,28522668079),(1522,1013428126947156118),(1523,113261912399926),(1524,4612122915974116999197),(1525,563003285641371677),(1526,1080977172481187894),(1527,1116992773347090489),(1528,1058448728716075162),(1529,8966189605742276329642),(1530,1058448728715903115),(1531,544988887400325145),(1532,21542330410),(1533,4362330138),(1534,8412728729037172129949),(1535,102816485294234),(1536,1049465169229701263),(1537,133605831155925),(1538,1094503917571219669),(1539,554655172828305338993608933524),(1540,8892402596458196713614),(1541,119311374639250),(1542,69520872399639044158505094),(1543,15973671119),(1544,396364600662286361),(1545,616566986015765833424005963970),(1546,8781695141208057569449),(1547,113812742463647),(1548,8781708649256818393226),(1549,1121529913046163637),(1550,1040428282691272873),(1551,157236269932573),(1552,999912930018713742),(1553,131956429013022),(1554,828762941112573983),(1555,1896072624640639014),(1556,67103352950434546278785162),(1557,4827785482278861670450123736801302),(1558,1085498367852011693),(1559,24092467238),(1560,463924642386993199),(1561,238047421874214),(1562,292764215704494102),(1563,1135012671227568284),(1564,6899906535768877908119),(1565,873796744135131270),(1566,8966135548799832473746),(1567,69521425950599287017750662),(1568,123159127662688),(1569,131956429406304),(1570,16175055023),(1571,1040432681274695830),(1572,71938244391981243870298246),(1573,71939609680754869359984774),(1574,1139543212648366256),(1575,589329282504820461436558229638),(1576,968376734960574611),(1577,8781690629910171271334),(1578,7932816107608877383704),(1579,1040455773166624934),(1580,69823878766432928203858114),(1581,1058467972115447947),(1582,15369437304),(1583,3800322043399670800406),(1584,238055743414310),(1585,15033311322),(1586,1049460773398061206),(1587,1071953480082833547),(1588,9187577545775906037912),(1589,9298240007917839073450),(1590,1071983720074961031),(1591,963870386017198219),(1592,8486511180284925698087),(1593,9003020029747459407968),(1594,9187564047074940698790),(1595,716156463526002778),(1596,1860017436120891414),(1597,1035947225669755014),(1598,1121528814340243657),(1599,9335174031210683580598),(1600,1071985919098724522),(1601,113262180835386),(1602,927847083938684992),(1603,1008919579114479680),(1604,131956428636239),(1605,13825450081),(1606,16913121358),(1607,16913399920),(1608,15033409632),(1609,16913268832),(1610,138553498411087),(1611,138554573062223),(1612,138554573062350),(1613,1080969470195392576),(1614,69521499588903459315114023),(1615,16913399887),(1616,292764765795901465),(1617,47833118335007),(1618,391843407305424927),(1619,3800425643785433899033),(1620,12617969311018801094687),(1621,1080987068085690422),(1622,138554572021839),(1623,138552290271310),(1624,1080987069697146934),(1625,9187577560622870315190),(1626,7600896314770914394139),(1627,138553498271803),(1628,138553499009120),(1629,1085496717980573866),(1630,1121530463204548777),(1631,977394381722984545),(1632,16913006656),(1633,16913268849),(1634,39549218670833273644074863079810580654),(1635,1008893185533534238),(1636,1080987069696950302),(1637,1080987069697228864),(1638,123158188138560),(1639,131956429291584),(1640,8929034874177625145458),(1641,108202661326189092844003375),(1642,16912728094),(1643,1071985919098577069),(1644,8892199937224012447774),(1645,1080977170870575134),(1646,1080981572138311766),(1647,1116991675178483832),(1648,564559297937638673671957897362),(1649,837768498281513018),(1650,8191142586633432539271),(1651,55012618834602977764950150),(1652,131953878229050),(1653,71939498793112749145948328),(1654,8855364977177434046561),(1655,113262180704314),(1656,119311374639259),(1657,810742502202261534),(1658,864790096045736000),(1659,58035339234529919429312576),(1660,113262583488576),(1661,824256600088977543),(1662,132506990272685),(1663,9298276039463032791218),(1664,1085464278964977830),(1665,113262583357504),(1666,123159128309824),(1667,1008928924963692608),(1668,67103389708793261648429198),(1669,7084391984856363483200),(1670,102816283992218),(1671,1116998273120755879),(1672,8523328098446211137671),(1673,71939609680763667063554182),(1674,8966189605742276296870),(1675,8486466149785069477952),(1676,8966189605742343676070),(1677,1071958427885191337),(1678,121510397894802),(1679,139104597278893),(1680,123159128260666),(1681,16108003425),(1682,138552290541665),(1683,136355548954703),(1684,139104395583661),(1685,9335124487216131694765),(1686,1139539913509036205),(1687,123157785206842),(1688,833262149740863630),(1689,136355548954721),(1690,1013397337601654926),(1691,1080944184179867727),(1692,15973671071),(1693,9003105614084372316335),(1694,9003105604738523480239),(1695,927827292729384988),(1696,131947905630287),(1697,131955220553818),(1698,1116976276981891161),(1699,131955221282874),(1700,1071984268488867937),(1701,15503966383),(1702,132506722099376),(1703,8264979100320718872634),(1704,968374537145409671),(1705,601708380518645410685210747014),(1706,8191142586083341156487),(1707,128657893703759),(1708,15033122895),(1709,9187505488733570433170),(1710,7896044219949998620695),(1711,16107962458),(1712,131956429406287),(1713,16107962574),(1714,8670987641421523443850),(1715,13825220698),(1716,131407076417707),(1717,74962256262181965846552665),(1718,136353267253345),(1719,16175194339),(1720,64986662710816038026526806),(1721,123155503783960),(1722,113259899133976),(1723,131956361912417),(1724,8781708649256550097071),(1725,131957099675727),(1726,117661569392726),(1727,15034073178),(1728,16107815002),(1729,131956429545631),(1730,138553297805468),(1731,9298172445125053251740),(1732,8781708627814932406441),(1733,1121502421899878560),(1734,71939609536631984769859759),(1735,589326863472449989976341733542),(1736,1085496717980590253),(1737,9187577558973266985127),(1738,589330187723269991831885406374),(1739,1657391190910009447),(1740,134705611301043),(1741,16241639454),(1742,1139543212648267957),(1743,136905372786861),(1744,9150670557825929183400),(1745,15704768542),(1746,1085497268139139241),(1747,9187478466036227449016),(1748,136905573990581),(1749,113260301656094),(1750,1121528814339752105),(1751,1085498367650685097),(1752,8228225256203448934566),(1753,139104932790453),(1754,711637467111596062),(1755,770141377353998358),(1756,1094503917571219657),(1757,1058472916629209118),(1758,1071984816164249742),(1759,4827783000655795403949193957728398),(1760,9187573052624927580329),(1761,10603683870),(1762,138549069045790),(1763,12483543070),(1764,71939720343209862184943754),(1765,7896161342680993431751),(1766,9298276039463032750258),(1767,1121522216330772632),(1768,52896666536813259746492494),(1769,1008925627905581208),(1770,128106460790951),(1771,113260167438364),(1772,130305752514731),(1773,616567892451844588970341572791),(1774,1121496924677357718),(1775,101167352160406),(1776,8781708650907428307148),(1777,1071985919300223182),(1778,130857656164558),(1779,7121276478999942758446),(1780,132507124932784),(1781,9298194954321929101383),(1782,569519521424225365398324953222),(1783,16174669997),(1784,75264635363083714307678358),(1785,1094475325906346131),(1786,74962256325246109491724454),(1787,1094498966211584147),(1788,9298276032309361516649),(1789,1099011914909589718),(1790,71939794188743396533059756),(1791,8929296117045168758982),(1792,9003105614086855344295),(1793,136904768422069),(1794,7637740263321761865758),(1795,76171182144862937689718954),(1796,9150675058121249792105),(1797,39549157744366023161490262293113553030),(1798,1139543212849234093),(1799,711654513434615946),(1800,71939498851665591682850984),(1801,123159128031262),(1802,968375087236792473),(1803,132506990764208),(1804,76171477315281164759933111),(1805,5111781311830583937523975525310631),(1806,5111781311830583955540573393682601),(1807,68917073748281861346967709),(1808,73450729886136926427553966),(1809,133054732320881),(1810,133057014775922),(1811,138552290541681),(1812,124806650757288),(1813,8412557571359201657000),(1814,564559297457987292910505246854),(1815,8412526040113757872262),(1816,13872496542763753201720),(1817,15101190319),(1818,8781650092014221738119),(1819,9187573052623585460403),(1820,4612231007314519793720),(1821,1094477526137757831),(1822,68915671629080378624761991),(1823,103367622207080622914215958),(1824,9334894776143452553246),(1825,101167351849095),(1826,75263934283211826116313222),(1827,8781492450084345192587),(1828,8781474434036232470663),(1829,1071952930192801931),(1830,842270998262898835),(1831,828762948696760467),(1832,1058470170803429546),(1833,8670987630975357599883),(1834,76171182144862937689759914),(1835,968375087236792467),(1836,1040432681274720431),(1837,69823878640316744065187990),(1838,73450582447309368270971031),(1839,5111783787408689352836095596200105),(1840,8671010152272834715817),(1841,7600770183740147687454),(1842,106115422732318),(1843,128653464674334),(1844,1076474120999092254),(1845,1094501713648107550),(1846,1013416031379914905),(1847,1013416030842986649),(1848,1040449175559077974),(1849,8781672597917730701482),(1850,1121521114201645228),(1851,1094498966815826101),(1852,616567892008974100318041473176),(1853,810742502202212376),(1854,1053941280395296874),(1855,824254950418882710),(1856,1026919682631098536),(1857,68915524028100143802925194),(1858,76171477315255875388407976),(1859,623995229164649726271867469996),(1860,122609975640142),(1861,8486430115490425069607),(1862,468430992672415782),(1863,233653402034223),(1864,85765866643483),(1865,157240632238111),(1866,837768498281513075),(1867,1139547611097211064),(1868,16175186149),(1869,1139547611231748280),(1870,963870386016215063),(1871,409860004838195231),(1872,1089970077414260850),(1873,463901001343295510),(1874,69520097528288905399820335),(1875,409853407164358685),(1876,9150620988537844391975),(1877,11437373169657520111647),(1878,4464621031976145002552),(1879,8781447412438468468878),(1880,1139544311555645621),(1881,391848905400377370),(1882,166037731794982),(1883,1071952930192834726),(1884,15033172027),(1885,16711983320),(1886,837769598330101899),(1887,138555110088899),(1888,9187406391946964574286),(1889,1099011913835569335),(1890,1076485117055426698),(1891,1013431975439229081),(1892,8781442908838773768327),(1893,14362820694),(1894,8486466160789045043374),(1895,64684431138816591129526358),(1896,5132056293794110810345937164583078),(1897,13208337187768711438383),(1898,11476148271),(1899,8781582520977380950155),(1900,1121530463808970936),(1901,1121530462734844057),(1902,8892294512816187367510),(1903,9335124487214856773802),(1904,8892402629445827535018),(1905,1094498968627724434),(1906,123159665295446),(1907,589329282504856493531709431974),(1908,139104396091578),(1909,1139543212849602736),(1910,72846562317888475188486278),(1911,99516540985494),(1912,35738087579677),(1913,1860019085119840278),(1914,41376765180736017378829098108780224599),(1915,1121528814339956912),(1916,176477723648031),(1917,864793395117514908),(1918,113647329078528383396937784),(1919,1004420375318806606),(1920,75264044999740252650471581),(1921,76473450488747293545136322),(1922,9335174031210683621558),(1923,950361788171845811),(1924,139104396075184),(1925,7896026205551489368087),(1926,207260022423574),(1927,601710798849972047855851192454),(1928,9187442420744721891414),(1929,1071985917487882413),(1930,10133970975),(1931,41210956519377665700893663042682232888),(1932,1139543212647915689),(1933,1139544311555612853),(1934,9335147005214604058805),(1935,1139543212648358057),(1936,23690944577),(1937,12282405030),(1938,8892402629994106716329),(1939,72846377841457033391915177),(1940,5132048865549338369752181948137666),(1941,73146875104243433854066857),(1942,616566985941803192001534238888),(1943,138555110015096),(1944,1917053),(1945,1080977173152276544),(1946,1135012665723945048),(1947,12987624833855320195159),(1948,175938773450808),(1949,1004408280690991168),(1950,1982589),(1951,194080715309112),(1952,2064626),(1953,68915671624575129729958038),(1954,16913465464),(1955,138551015956659),(1956,1135009922784092310),(1957,235851083079711),(1958,391843957598109727),(1959,4612231005115496538168),(1960,138554572243041),(1961,62265509426269581780459575),(1962,544983388030165023),(1963,76169411005187944396824663),(1964,238050106335263),(1965,563003285842886721),(1966,56524071293059637711331359),(1967,1099011912292032595),(1968,138554707361916),(1969,3210026233591257882650),(1970,119303521927233),(1971,75264229273503114548084790),(1972,188022327369750),(1973,122606217601114),(1975,932341341543014539),(1976,8781582520427289559175),(1977,75264635309051514633781401),(1978,1135029709966155806),(1979,23021416411156360048283232662664827409369937363078),(1980,138554170064950),(1981,5030592243527460782342438608355359),(1982,1121528814339891369),(1983,194071923007543),(1984,136355683213432),(1985,1585380326921478232),(1986,391848905400533017),(1987,8597191663976556691608),(1988,75264635291046463315312792),(1989,2064618),(1990,1080992560543703119),(1991,1085496717980688557),(1992,133051108532248),(1993,8781474434036165427342),(1994,1139547609419391129),(1995,9335061413179231051934),(1996,67708074078626796776202393),(1997,16241918016),(1998,9335174031210079502548),(1999,554664542298685864687374114903),(2000,76473745663667471444754604),(2001,68915413320611903885770907),(2002,16242262107),(2003,133051510906910),(2004,133051376689180),(2005,133057014005851),(2006,133055940132955),(2007,16242180192),(2008,1008909133150576736),(2009,9335079424828491759755),(2010,1139533863577780320),(2011,16913186902),(2012,133055269003350),(2013,963873135131320406),(2014,36573585121568230725640221),(2015,1982698),(2016,9335169524304802873450),(2017,8707921671312779993227),(2018,16242311265),(2019,68915671624574030218207382),(2020,2821362802983978348989754602745670090948796447),(2021,189338727073113678922299951084985831374721568779984961),(2022,128657893621851),(2023,188572083085343),(2024,133056612122702),(2025,71335294353921087464898728),(2026,626472924255488591975402905753),(2027,842270997188452399),(2028,15705161806),(2029,133054732132430),(2031,344407132474568442949997816195073350910105)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577073,get4 s2577073 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577073 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x375e79b844f1bad 0x1dac3fa87e71efe 0x3db66818f37872e 0x2fcc6408b451989) (w 0x6140c488210942 0x7b441388230372 0x222c2d885b503d6 0x1dc44a282eb0c3e)) (q (w 0x51c7b687a91016 0x17341ec8f99090e 0x214a662cef50cbe 0x16bc4284ef5872a) (w 0x3dfe0b4826a9edb 0x1f9a7eec007001a 0x6c46a44fe19fb6 0x17341638733035a))) (q (q (w 0x3ebc112828d1332 0x4cc136826f045e 0xe747cc828d1f3e 0x375a7cfccc50b9a) (w 0x145c46282e91206 0x12bc72d84a49fc7 0xabc7df8fe30a16 0x1734136822f058e)) (q (w 0xc74239892a9fc7 0x8bc7cd4fe58636 0x3d0a7f1c26d1fc6 0x3f9e144827f058e) (w 0x3f9c1368fe31f61 0x121c0a381331fca 0x17341ce83d91f32 0x52662cf9f198a)))) (q (q (q (w 0x212233bc6770b5e 0x27fc3d14f9f8b5e 0x57c2418ee49f63 0x3f8e1eb806a9dcb) (w 0x1c527f3ccaf1d11 0xe5c7f34db59b6a 0x3fae6498fe9890e 0x3e647728f99028e)) (q (w 0x3c440a4ee5998a 0x3a0415b4fed8dd2 0xd241fd4fef8e66 0x33147cc8d7c9fe3) (w 0x3e5e2418f969afb 0x1fea6becee51afa 0x3b946628d7d1f2e 0x20542da8848998b))) (q (q (w 0x3b967d588149afb 0x3e5e7408fa3056d 0x116622e84590c65 0x1dba319ce2b1f8d) (w 0x9cc2d14f999946 0x1e4c04f84dd1316 0x16e44854fab8ec6 0x33147f9cf991217)) (q (w 0x1e6432687409feb 0x3eac78285f50802 0x1e4c3ca809f1692 0x6241d087630f2e) (w 0x1d8c04f899311a2 0x3b2c32f8f990b72 0x23462dc878c8e83 0x3fd43a08f999016))))) (q (q (q (q (w 0x33146e38cc51d96 0x16b440d4fab890a 0x3b4a7fac90d0b72 0x16743c9849d09b2) (w 0x15d47828c7f0cde 0x1e642fa84011306 0x1b4c2d88a4f14ba 0x1dc2769c7630f16)) (q (w 0x47c2434ff79946 0x12744308cd29ff3 0x3c1463f861f1022 0x260c3f3881705d2) (w 0x2e9c32f85b90b66 0x3b2c7d58ff51a42 0x3eac6908eb9198a 0x121466a4ba7998a))) (q (q (w 0x3fee13b898a9f57 0x1bdc7fecf550f35 0x3fec40c4fff8ec6 0x370c04f85b92003) (w 0x234c37a5003890a 0x3ffc24290030ede 0x33147658ba7090a 0x1c4c7a9870491a7)) (q (w 0x51c79b8f989ea7 0x2f843b74f379ea6 0x1bd449f81470da2 0x234c7fc8f370ee2) (w 0x234e5d38cc51d96 0x2e9e3cd8fbd0da5 0x3cde3c085b90f4d 0x38a2469ccc511a6)))) (q (q (q (w 0x1c940d8822705ae 0x35c213826f04da 0x1e642ba894d1d36 0x1e2c146890d0b62) (w 0x234c677848502be 0x309432f4f53998a 0xa346124fbd851a 0x3ffe7de88d29ff3)) (q (w 0x1b6a6e1c4851b85 0x25b207ac7e701ea 0x4cc1379003830a 0x3ffc1468dc3090e) (w 0x3e6432f88d31ea6 0x101c7ad48d3998a 0x3d4e0da82109b87 0x1e5c784862f05ae))) (q (q (w 0x47c0af83a11306 0x33143c585ab0f3a 0x3ffe0cb82389eb7 0x26e430f82ad15dd) (w 0x197c7ad8aef85d2 0x1fba7adccc51f32 0x1632802c7f11e12 0x7aa256c4ad0956)) (q (w 0x12146e3458d91ca 0x1f9a803cf5b198a 0x101c0a386db17c2 0x401c1cb87f50dfe) (w 0x331476588d31eb6 0x1532469ccc51f32 0xdfc26b4be1835a 0x3cda7adc4a117e6)))))) (q (q (q (q (q (w 0x33ba469ccc511a6 0x16e474450078902 0x2752805c3972013 0x1dac3fa8e891df2) (w 0x9ba77cc3970902 0x7b4175818504e6 0x403e8059006a01b 0x33147cc88d3198a)) (q (w 0x331643a8c1e91a7 0x36aa808c78b0da6 0x40326d5c4830902 0x17dc2f886070c3e) (w 0x384e2408e12a027 0x40563fc809f0edd 0x405e2d582c90efd 0xb244045019813e))) (q (q (w 0x405480c8fbaa037 0x197c7fc88750252 0x1dbc80a90009ff3 0xb247ab885aa003) (w 0x16ac80d85ab023e 0x16fc5404f57a002 0x2ad440d84070132 0x199408f85cd1032)) (q (w 0x173441d40998d9a 0x370c39f45bf823e 0xa2413f82c519be 0x3d5c16480990b7e) (w 0x2647dd87f88133 0x405447a40999ff2 0x20ee66286d08b7f 0x16fe04c85bf1946)))) (q (q (q (w 0x2a063fc8cc50db9 0x3dea2dfc0990b7e 0x2efa7abc6d1089e 0x1b7c55a845910ea) (w 0x1166406872b0f86 0x3f241638fc30d19 0x370c11786ef1f96 0x33142d886ed0dd6)) (q (w 0x2a04366866508b2 0x2642df84871f7a 0xc0c2674099823e 0x10f452d44598612) (w 0x3b8a2dfc5fb0916 0x8bc71d85fb82de 0x296e7158abc8d1b 0x42a540c1051d9d))) (q (q (w 0x1fe255ac003000a 0x173466b4bbf9f72 0x3741e8806a99af 0xb0c0064dc381ca) (w 0x3dee3998f969d9f 0x3e5e16182c71fdd 0x1e5a7dcc2490e65 0x3b2a7ddc8550b5a)) (q (w 0x1fda7e4c0991fe6 0x1d027e5c7870b5a 0x168a3a0cfc90132 0x3ef43a04fc989d2) (w 0x153c7a9854a8e83 0x6c411c4f538b9a 0x3f727dec5a3129a 0x5b47bf4fdd8e66))))) (q (q (q (q (w 0x3fbe2e68e0c9eff 0x197c5778ffd0ec5 0x16e440c4ff39d96 0x10f4332848a9ff3) (w 0x22c80981270d9a 0x1e2c32f84070b7e 0x3b2c32f8aef0f36 0x26604c87411fe6)) (q (w 0x1b6a3a0c5171ea5 0x3b027a9c2c9183e 0x1fdc3f9894d058e 0x3a247f9c5ab0b62) (w 0x3ff604c84810842 0x2d4800c28d01c9 0x222c4668810a033 0xba440a861f1756))) (q (q (w 0x3cf43b78813072a 0x204e32f85ab0b52 0x2eae14d84e911dd 0xb1c1ca8f7b102a) (w 0x47c40d8f950592 0x28a79ec4211d76 0x18ec2f3832f0312 0xdf417d85d70002)) (q (w 0x3ec07b84430032 0x222c31f812703da 0x23d430f81630be2 0x204c79e82e91372) (w 0x197c21083d901a2 0xc4c28f8bb082c7 0x295c50d8bbb1c52 0x3e542ba8f0518fe)))) (q (q (q (w 0x3aec42a88511092 0x3ff40b18098865f 0x26446984212032 0x18ee270855082c7) (w 0x58c04c84811ad9 0x18cc1448e5a82c7 0x187c2f88f529027 0x16ac3fb827705d6)) (q (w 0x8bc1638fc69763 0x16c43fb87f31e7b 0x12043f58e890b56 0x3a245d8876b016a) (w 0x2640b183970902 0x28e2f380a282c7 0x3f1a2f3c39510a1 0x402c3c54bb1845e))) (q (q (w 0x295c16b8ce29ea7 0x1e7421085751f2a 0x16c4808879b0f32 0x40027fec5b90b56) (w 0x3852800c0b50842 0x3d4a805c27f044e 0x3d4e0b180991ffa 0x3be62c58ef90f15)) (q (w 0x120477c85b919dd 0x26e415681269df3 0x2d480382ada026 0x2640b18f531df2) (w 0xa2459f40998cbe 0x89413f8abc82c7 0x16ac4874b3f82f2 0x2d0a487c0991016))))))) (q (q (q (q (q (q (w 0x4943b8808b045e 0xba430f85f1149e 0x243c370898f1f6a 0x16ac2d8882b104e) (w 0x243e04c87fb1016 0x1e347fb8f150559 0x26432f87fb121e 0x15d452b8fb4855b)) (q (w 0x307c370490f8842 0xbac30f82c90be2 0x243e405890f128a 0x17340db81af09a1) (w 0x20ac487878c9687 0x202c2d888270b56 0x3cf2487c099055a 0x20ac413890f016a))) (q (q (w 0x207c3c685ab0b62 0x3ae404c82ad1016 0x121438140998132 0xe5c487c7e7055b) (w 0x30662e68c189df3 0x1e5a7a9c5e70fe5 0x399c38a4ff7872a 0x3ff61ca890e9ccf)) (q (w 0x401e25481a102dd 0x3f22808c48319a9 0x15e42d04fc98536 0x62425f50138526) (w 0x9dc2038592897f 0x2f765ee876ea033 0x406e3fc85b51001 0x306280ec09919a9)))) (q (q (q (w 0x16ac7fe501f9c52 0xe543fb4ffd991e 0x12146478ffd2043 0x17340f087069ffb) (w 0x3a04006901ea047 0x32fc7e4501f890a 0x32fe4078485203e 0x1b7c2d0840117d5)) (q (w 0x32fc160829304a6 0x34942d58f312046 0x206265fcffd090a 0x1fd2798c76f04ee) (w 0x337a812c76b04ee 0x255a3b9c77304ee 0x101c71c5027880e 0x1fe440c8f311c73))) (q (q (w 0x32fc2428d250b56 0x32fe486901d0132 0x1c44389829b1299 0x255c2d88401080e) (w 0x1c047bd86cb089e 0x3cc624282ad1fca 0x3fca80ecd41121d 0xe541974ff39eca)) (q (w 0xcbe2d885b50b7a 0x172a7f9cff31eca 0xcbc2ba8c7f1faa 0x113c36d86e70dd6) (w 0x16d42d88ff3088e 0xb1c798901d1fca 0x1fd2197c2c90586 0x101c77a4fd5a04e))))) (q (q (q (q (w 0x34fa7eacfd512ae 0x33747ea88c7089e 0xb0c798832f203a 0x1c4a197c2c70592) (w 0x1b2c39b844f204e 0x34fe24282ad0e02 0x1c00889690ced 0x407c7148733001a)) (q (w 0xa6c74d8fa88cef 0xb24161867709d2 0x3f2433b4fa9858e 0x3ea422789570802) (w 0x3f9477c82c70586 0x19de16482c70e6e 0x189c3308dd71df1 0x20026ebc2c905d2))) (q (q (w 0x375c3fc85b50e82 0x2641978d3f0cee 0x1e1a197c2c70592 0x121467746779fee) (w 0x26419787418dee 0x13942cf432f997e 0x2646d54cbf8536 0x16ac407432f865e)) (q (w 0xb04319873f19df 0xb7a69fc0ad058a 0x3ff481186330302 0x3d2269fc0ad1a7e) (w 0x33540568d3f0512 0x336a69fc32f0132 0x3be239bc7371e62 0x101c3658957089e)))) (q (q (q (w 0xb0c38087370e26 0x370a365c2c70592 0x3f947a18fc70512 0xb2416386cb015a) (w 0x234c04c8d3f0586 0x1b2e04c8741065e 0x1cde16b82d519c5 0xb1c7e3822f1f4d)) (q (w 0x1bdc38487032022 0x2643658483016a 0x44343432f865e 0x1c32365c00d000e) (w 0x16e477c470991ae 0x3832197c099065e 0x14747b9474183c2 0x37f246bc9990b8a))) (q (q (w 0x34fe2e6850b03ba 0x36ae2b28f070acd 0x3ae26e1c5791db1 0x31847ef4dd7865e) (w 0x62466988d70cea 0xb1c410849d0536 0xb0c7828cb31f6a 0x3ebc2ba85b51046)) (q (w 0x202c24187fb0f92 0x235e3b884850fd2 0x235c630c5ab1055 0x129246bc7511016) (w 0x235c3c64eb9945a 0xcbc04c87051bae 0x3c1e7e6880a91af 0x173406483131411)))))) (q (q (q (q (q (w 0x127443788250a2e 0x21ec33a8cd3097e 0x207c41085ab1056 0x12143fd87e91016) (w 0x2d0c0334f318906 0x3a04164831917a6 0x17344b580c9058e 0x3d262508eb1103e)) (q (w 0x2d0c68980ab01c9 0x147c59a898d0362 0x207c2e68f490a3a 0x3ac424284830f92) (w 0x171439247c98942 0xea418983150192 0x16c441384a10f92 0x202c24284830b9a))) (q (q (w 0x1d443c687711e62 0x235c4a28f0718c2 0x264382880b11a6 0x3923e4c32f1bae) (w 0x3cf47d648d78512 0x2b44058c61103e 0x1c146eb878d0f92 0x341c04cc099065e)) (q (w 0x1f2647b86d4865f 0x2e5247bc5cd1a55 0x16fa59ac31f0a3a 0x7b25cac7b7080e) (w 0xb1c3994d078c12 0x1d947a586f89a27 0x341424087a51a0e 0xcbc3b287af0312)))) (q (q (q (w 0x3412683c0990e8a 0x16d43d34dd78132 0x3cf604c8f318f62 0x167a7a4c21d04bd) (w 0x2a746404f4b8af2 0x3ea61898b309ee7 0x1ed43dc8f051729 0x27c3d385b10b56)) (q (w 0x375c3b284810f4a 0xcbc37c8d071e7a 0x364a197c0990f52 0x9ac2cf8abd09d2) (w 0x157c2cf47b5851a 0xa241638cf4972b 0x1ed62ba87b49a0f 0x1e94136808b0b7d))) (q (q (w 0x1e9c2dc8781045e 0x1edc2038d071f5b 0x1e0459f822f0f6a 0x3e6c2d585b90f72) (w 0x12143d287a70df2 0xcbc3d48dd70902 0x3a3c2fb47b58132 0x341e22786d4967f)) (q (w 0x1c92747c5b50f61 0x12844a68575084e 0x109e800828d1f36 0x109c7d7c5ab0f71) (w 0x26446987a71e7a 0x1ca2213c7b5065e 0x2647cd45e58bca 0x1be42408fac91a7))))) (q (q (q (q (w 0x16e43c04fad890a 0x3eb41448cf511ee 0x1e9420387a71e3a 0x234c7d784a10902) (w 0x1edc79e8dd70f4e 0x1ea419787b5084e 0x76c74040998132 0x1c0a213c1b5065f)) (q (w 0x3b8a3dac78b1d26 0x1fba469c7330022 0xe5c47bc7870b6e 0xb441668e289baf) (w 0xbdc7d6c20f1e7b 0x3ebc14a8f3c9f5f 0x1c342db86f69f5f 0x21342da88189f8f))) (q (q (w 0x20fc2da88109f93 0x26415f8dd69f9b 0x3f7e3998ee29fab 0x159a469c48311a5) (w 0x3ff61228ff384a6 0x40061f883e301c1 0x1ed2808c5ad0f29 0x16a43ce501d983e)) (q (w 0x23543f750238b6e 0x6ec42448d58f0e 0x12c457241bb8f2e 0x38a44694ae58636) (w 0x3a163998e8491a7 0x1e327eacfd51f15 0x3c1a813c8230b6e 0x447ee4fd59faa)))) (q (q (q (w 0x17345724fdd8306 0x337605a8cdc95cb 0x407c71484b31a7d 0x145c7d78d3ea053) (w 0x338c2d6873e9f5f 0x40b61cb8fcaa057 0x32e404c8fd51f5e 0x3ebe04c8fd51f5e)) (q (w 0x3ebe7d78c4313ae 0x2c2a179c2f31e11 0xbcc8164b0b8b9a 0x40b604c8fd51f5e) (w 0x17140088dab19a1 0xb4479e8d3f0966 0x4074369502f859a 0x40b44eb501d9d26))) (q (q (w 0x1e341798cb6a05b 0x3f547d7902d1886 0x2c2c80f4c438132 0x2162585c5cd1bd2) (w 0x1e6242cc5b30b5a 0x216642c879d0b4e 0x32de3fb839910a9 0xae45854faf8b5a)) (q (w 0x17347be4b0b97b2 0x3c245858fe897b3 0x378a585cf091926 0x173415c901f1c52) (w 0x26415f8c429fd3 0x83c1068fe91fd6 0x2647ea8c431616 0x30646f18e809617)))))))) (q (q (q (q (q (q (q (w 0x2042621ce290b9a 0x2c2c6b14de38b56 0x2f8e5f185f69617 0x9ac56a80a702d1) (w 0x3a7c40a4fd584da 0xb3474a902e9d3f 0x3a564c1809905a2 0x3fd27f4c5b91195)) (q (w 0x26415f8e959d2a 0x40b61d08d7c9fd7 0x16ac7a0880f1d09 0xaec7bd4e858e7e) (w 0xe747db502f8572 0xa644cc902ea063 0x26474a8b0b090a 0x11542018faaa067))) (q (q (w 0x3fac15e90331f6e 0x2c2c04c8e950902 0x2312201cfeb1926 0x371c7698e958b72) (w 0xa4424282d30cbe 0x2c2c2408ecb0132 0x3eae78489829da7 0x3fae04c8403041e)) (q (w 0x3b2c2dc8ba71ead 0x3b4c7f58dc7118a 0x121404c82d30902 0x3e9c1564ba79616) (w 0xafc5d34ed3890a 0x3d6c4114ba78132 0x20842d885b5104e 0x7ac0c281890372)))) (q (q (q (w 0x27c40585cd1326 0x1c1456285f70c0e 0x263c24087fb090a 0xb4c5d387710e0a) (w 0x26432f8b0b090a 0x54c81882dc974f 0x5e42e6820f05ee 0x323a7abc29502ee)) (q (w 0x12047ab8f5b8742 0x2e9c04c84031616 0x54c1ce82dc8807 0x324a1cec5cd05ee) (w 0x3f72201cba70806 0x3f945d3c2d1059a 0x264201828505a6 0x83c15f8faa9eaf))) (q (q (w 0x23127abc0991eae 0x26415f8fa79fd2 0x2dac3c64f579eae 0x6142d885b9104e) (w 0x307c2fb860703da 0xb4c37087051016 0x1d4404c8403050a 0x1d4658584851eae)) (q (w 0xb3c39f8cef1fb9 0x3fd2677c2850596 0x33bc1428999205e 0x5fc7424f57890a) (w 0x3d5c7fa902f0302 0x264201848519de 0x3fd2677cb0b0ea2 0x6b41358e859e8e))))) (q (q (q (q (w 0x5dc0bc8285073a 0x100c2408cef1f6e 0x26658587510132 0xe762d885b90f31) (w 0x100e35b85b90d55 0xe743c585b3102d 0x200c2df8814873b 0x1adc2d886c48ea3)) (q (w 0x1dbc2dc87628f33 0x17345d48a8c9617 0x16fe20485be9753 0x1ab43d28cef8126) (w 0x79c04c87a70df2 0x23127a3c4810912 0x38a47ef4f5799de 0x1c3964fab8022))) (q (q (w 0x20427efc011001a 0x362a7f4c7930b72 0x297c3764feb82ba 0x136c7f4502f9032) (w 0x13643178889102a 0x122c1dd845d047e 0xc841ce89830b66 0x24bc58388830cba)) (q (w 0x29cc07785f50be2 0x1f0c40686df0f16 0x16f4201902f19de 0x1174049840288bb) (w 0x117624489611d96 0x24be35b85b50d81 0x172a22ec2bf08b9 0x15d474d8f89178a)))) (q (q (q (w 0x29cc2fb839d133e 0x33bc36f878b102a 0x12240f380990806 0x16e435b4bc58902) (w 0x2645e28d5d0126 0x3b2c240848903ce 0x11741438e97057e 0x79c04c848105a6)) (q (w 0x39946e3445d8912 0x1b2a22ec45d178b 0x11747a346cb9066 0x3a5e2db879688bb) (w 0x3fba7a3c3231081 0x12242434fef841a 0x30ce0c28c32a05f 0x1fd2818c3951af9))) (q (q (w 0xe5c819c6b3081e 0x542da872ca06b 0x4400680071886 0x3f9413e828305a2) (w 0x40243c350378912 0xfc42b25009857e 0x138413782390952 0x154478485c50362)) (q (w 0xe54463820f0a9e 0x40742f8865d0916 0xb3415f85cd2012 0x40bc7f29037174e) (w 0x103c36050098912 0x83c2a78f091f82 0x35142da839510ee 0x40dc5d390092066)))))) (q (q (q (q (q (w 0x3f940f380990b9a 0x3a6c1ce50098912 0x3ef41f5826f0362 0xa1c15f82cd174e) (w 0x12248178fe52012 0x371c15d8cf2974f 0x2f027dec27d0506 0x3ef41668cdb19b2)) (q (w 0x12240f38099174e 0x2f064078fde974f 0x275a7dec40f0f35 0x40d42454fdf9fde) (w 0x340c1698ba69fdf 0xa043a4445d88ba 0x2e9e2428fde8e93 0x4473e85af19a1))) (q (q (w 0x2e9c469d01f11a6 0xb3424482d31fca 0x4cc4ca826e974f 0x17346bb820f05ee) (w 0x117479d8ba70506 0x1b24207885a88bb 0x33467de86aa974f 0x122c33288bb0f69)) (q (w 0x32d453047b588be 0x24c5394cb58d66 0x2646a287b49e77 0x1a823dac48903ce) (w 0x11346924fbd945e 0x28bc3fc4fdf8916 0x402624082ad0d6e 0x2e9a80ec3690669)))) (q (q (q (w 0x20227f7cfef089a 0x16ac817c6c90812 0x3f7e7f78fdea06b 0x1ed27f7c5a90d81) (w 0x169c41b47b59216 0x1cfc71484b514fa 0xae415d8fdd1217 0xb3c81550379fea)) (q (w 0x169c75047b58f6a 0xaec39f8e291c32 0x40dc13e82870f6a 0x40ae15e8ff48f6b) (w 0x6b40da8b6b15f1 0x1bba81bc28302f2 0x40dc7f55039983e 0x40ac16e81e70132))) (q (q (w 0x12243da817702f2 0x35142d58ba69fd7 0x17c432e848b174f 0x205c1178f5ca077) (w 0x206c09385a701d2 0x3d742d590389ebb 0x5e416e8e650506 0x11543da903b02ee)) (q (w 0x79c04c8feb2056 0x35ac24547b58912 0x2b947ee4d6b8912 0xb2c15e82cf2052) (w 0xaec645873e95cb 0x79c572827d1fea 0x2412572c7b5090a 0x52457289058506))))) (q (q (q (q (w 0xe543934ae58f6a 0x2b946bb4f5d8d96 0x12bc0064ae58f6a 0x1a3415d8ee30572) (w 0x3fd42418b01045e 0x1cfa6bbc7b51e82 0x3fd27f5cbc10b56 0x35dc13e8feb0576)) (q (w 0x4cc15d8e5a9aef 0x9f415d8e86a053 0x161a81dc22f2073 0x40a4137826d045e) (w 0x2f6481b8d8b0266 0x4ce141817b02f2 0x38ec34681091eed 0x4cc7a08b01045e))) (q (q (w 0x5e40bb828305ba 0x1ed42418ae51aee 0x1cca099c45d1982 0x408c808445d98ba) (w 0x2b9681088548f6b 0x10ca6bbc73312d1 0x3a6c4a68c0309da 0x298c28289ac9eef)) (q (w 0x2c39e806f17ae 0x9b40cb80c7135b 0x8bc5b58e3b0b9e 0x3a5e74b8848a023) (w 0x260a814c66d1305 0x145c6fe503d88ee 0x7451b503f8a5e 0x2b0e5618f60a083)))) (q (q (q (w 0x213a7b0c4771f7d 0x15b23dad0230f6a 0x408e1c4884f899a 0x275a427c84f04d5) (w 0x131c47050438a5e 0xa1c136838915d6 0x41163718bc0898f 0x3f7c40d8d451f05)) (q (w 0x13347f98dcc9f07 0x1ccc7434fdf84d6 0xc6421b504784fa 0x5e470d864aa093) (w 0x3a1e13e8e869c37 0x141445d8aa91475 0xf9c2458a630cca 0x412e2e7808b0802))) (q (q (w 0x199454b88bb1551 0x238475f8d6b02d2 0x2ec15e84552096 0x27f45da90110362) (w 0x2dac336848908ee 0x3a1c136808b1c76 0x408a554c22f0576 0x8bc1438abd098e)) (q (w 0xaec71444c78b9e 0xae426390239b9a 0x133425444c7845e 0x9b451b82871c32) (w 0x30c0b7504b845e 0x2bac531504d8176 0x387413684a911c2 0xa0c32581970362))))))) (q (q (q (q (q (q (w 0x8bc55482b9098e 0xb8409981e71fea 0x14e44eb44c781a2 0x214270ec66d0b9e) (w 0xe84827c8550b4e 0x217642e8852a0a3 0x296a7ffc1791ffd 0x296e14389990576)) (q (w 0x131c829c66d1585 0x41564eb82e10266 0x2b0a82bc4b1099d 0x4154170813308ee) (w 0x5e472f44c7898e 0x7442884e5f8506 0xb840999028a0ab 0x38b282dc2bf20b3))) (q (q (w 0x38b60068183000e 0x159282dd05b098d 0x41762ba894d15d6 0xb84099903d13ad) (w 0x1f9a82dd05b20bf 0xe54830c7870b72 0x419652c8796a0c7 0xfe41ff834f086d)) (q (w 0x41a62ba8d92a0cf 0x416a6a7cd4f0f15 0x3f1a263c4c7057e 0x11dc66d505b8cda) (w 0xb84099905b1f8e 0x397c52d4cdb898e 0x131c7328cda9f8f 0x941f68a2a898f)))) (q (q (q (w 0x131c57a89de9457 0x1e2a4efc2e10266 0x13744704cdb81e2 0x19dc2d68ae4a0b7) (w 0x22de2db88b6a0d7 0x1b7a82cd05920bd 0x250a539ca7310f2 0x9b480884a91cba)) (q (w 0x2dac5da8aa90576 0x277c7c88287045e 0x4cc0f386c90d8e 0x277e82c84c705c2) (w 0xae4427800d1749 0x9b462e85cf0576 0x213e5b58197045e 0xb8409989fd1585))) (q (q (w 0x41644ef8285109e 0x217272ec2e10266 0x238470d84770a5e 0x9b40d882f701ae) (w 0x2dac5da8e210b9e 0xb8409981e7045e 0x41644ef82851cba 0x79c7e38fc490bb)) (q (w 0x3e0442d49dfa0b2 0x217672e885d13be 0x277e1178fdf0b9d 0xae415d8e1b1cf5) (w 0x79c7c88aa9045e 0x162c82c82e10266 0x131e42e84c70d92 0x131c14289df1585))))) (q (q (q (q (w 0x41644fe885d0b16 0x408a554c2e10266 0x8bc4fe8e1b0572 0x65c0da84d09cbb) (w 0x386c23b90429f03 0x79c1178bb50b9e 0x21742c582e10266 0x416426382851552)) (q (w 0x7447bf42859e82 0x416415f8284898f 0x432142d0591cca 0x1024401410d8006) (w 0x10243c4485d8d86 0x16b44654aa98d56 0x14ac2a94f919ea2 0x13a44a184330626))) (q (q (w 0x296c15d83891c42 0x2a4c06080ad050e 0xae46b7904b1b9a 0x8bc2e78af50cda) (w 0x38160278e0494b7 0x2a7a62ac0af18a9 0x14dc5f94a9f8a62 0x2f3612b8bcc97e7)) (q (w 0x1cda7e2c4811fcd 0xf646b84fc78592 0x3b1e23f8ec69ae3 0x3dc2770c5391dc1) (w 0x17347c94f718a82 0x2ea62728ba89f27 0xea2564c30f1591 0x1a5473943a98a6e)))) (q (q (q (w 0x363629f8d8c9ce7 0x363a796c4e91e59 0xa4472f4d8f8b9a 0x3a0e0ee8e829cbf) (w 0x3b423a9c2330ea5 0xa1c57c4ed1896a 0x161e4cc858695f3 0x3d0211fc4ad047d)) (q (w 0x79c170813314b6 0x296e7fa82850912 0xf47efc3870a85 0xc341a78f7f152e) (w 0x213c6c985770866 0x2dac71d858b1286 0x173c11782bb056e 0x277c6b48dcc9fcf))) (q (q (w 0xadc15c85cf1fce 0x9b458081310256 0x4ae178822f029a 0x5aa178cb5f098d) (w 0x3d02263c0bd016e 0xa147fa8a5b0256 0x79c24482e10266 0x42454b8e1a8257)) (q (w 0x3afc72e8f7f176a 0x277e5808e3b045e 0x162c4278e2105ed 0x4cc0f38f4113be) (w 0x4ac7fa828505c2 0x4ac81d8f408257 0x40e4136412b9fea 0x4ac0608f41045e)))))) (q (q (q (q (q (w 0x2062095c2851fea 0x3a02142c8151b2e 0x22dc465484f83be 0x375a45bc12b057e) (w 0xb8409982bf141e 0x4cc70e88b70256 0x13f425448b785c2 0x232e731870a89fb)) (q (w 0x296e6a385b91b01 0x151c37f85151cd1 0x416a28ac7150732 0xafc7a04b5f9826) (w 0xc1c2b24d69873a 0xaec15c8cde9baf 0x440b483889c3b 0x60c22e8007001a))) (q (q (w 0x26642c582b9206e 0x167a731c1e1050e 0xa1c12282531e5a 0x3a842d88bc09cd3) (w 0xe7e1cf865a9fcf 0x1efa7d7cfaf1a8d 0x102c36050119ed2 0xc7439250239002)) (q (w 0x3c40915037896a 0x3fe67fc879a8247 0x40ee0c7853b12b9 0x410e0ce853f1be9) (w 0x1e263c484070f19 0x67429f89871b19 0x416629d850aa097 0x82c29a8a2911d5)))) (q (q (q (w 0x3732475c9050cbe 0x101c4044a298572 0x386c55e505f9056 0x173c1178e190a6a) (w 0x389a70dc66d0952 0x11dc8278e230b4e 0x136c28a45a79586 0x264c38787130e16)) (q (w 0x22c53f860b0d02 0x2dac4ef826d030a 0x173c11782bb1d0e 0xc4455f45158b4e) (w 0x8bc514460b8606 0x145455284a91586 0x8560d682148a2b 0x1ed24efc1570931))) (q (q (w 0xe2c2864a298a2a 0x16b46a3438b8a76 0x1456514851508ee 0x145442a84771c4d) (w 0x5e479545159452 0x29fe1418ffe9453 0x169c4fe8e5d0f69 0x6ec74f45158a2a)) (q (w 0x196418f41bb8f2e 0xa0c1038d8c8b4f 0x2afe82985148cb3 0x2b0e3c58c1f0da5) (w 0x2afc3368e1b0f69 0xafc28a8af50a2a 0x2af255fc9830a2b 0x11dc52d4b05960a))))) (q (q (q (q (w 0x125a55fc515157e 0x36540fd4d8d88d6 0x200c20388249b2b 0x48c71f4e1b90a6) (w 0x389e3c4879a8247 0x2afa71fc20705ed 0x48a28ac5152052 0x8b472b41238126)) (q (w 0x39760df8e80957f 0x182e18683070c15 0x395a743c18f18cd 0x5ac7034e578462) (w 0x15a41e790669d3f 0xec45e582310176 0x1a1c5b786a49e57 0x37327ffc6690e46))) (q (q (w 0x8bc34a8d3b04a6 0x39dc6e6504f9d7e 0x414e1178a970952 0x419e1178a25146d) (w 0x3ffc063810920a5 0x173c8279067135a 0x3d0424489610a2a 0x2ec51349ad9f22)) (q (w 0x49466a506d845a 0x117c24586651176 0x3ffc82980e9020a 0x289c04580c1174e) (w 0x173c117904f1e56 0x26b428a84891e82 0x288c5cb49ad9fea 0x2d6a4cdc0a71336)))) (q (q (q (w 0x38647bf4a23816a 0x3cd2837cebf02de 0x414c244810508aa 0x11dc66e840720de) (w 0x266c05a8ee30952 0x173c117904f20ce 0x3e444d6851520a2 0x28965128b96935b)) (q (w 0x2a5c66ec4a91dc5 0x3b3e1638ece9e6b 0x2daa624c9bf1891 0xcc7d1818f1a62) (w 0x72c15b82c3058e 0x8bc79a5051845e 0x41c67728f358016 0x41c4060898b0e1d))) (q (q (w 0x3b92838c27b0116 0x1b0c8389073a0ce 0x41c61d085150f66 0x2b470d87510e1d) (w 0x41cc244808b016a 0x2fda3a8c3a120e2 0x22a41745071918e 0x9a483ac1851153)) (q (w 0x41c43618289014e 0xb2416381b91d02 0x1a1c11682b70586 0x1ecc4d6865f0ea2) (w 0x1d461d088330a2a 0x297c43b80b51c35 0x205477290670116 0x424082870f0dd2))))))))) (q (q (q (q (q (q (q (q (w 0x1bc8394ee58912 0xe843a88ee50d0e 0x1c7c2dc872c8ea3 0xe843a890648e3f) (w 0x63c2598ece8ea3 0x72c29d8e530a16 0x41ce1d685689dcb 0x41447df84a51ca1)) (q (w 0xe401d8109020a 0x394453e8fa4a0ef 0x41dc25784b5101e 0x1a9201cc0390076) (w 0x8b415b4a239446 0x3441524fa5839a 0x288c7bf817102ea 0x3a02305c3d90c16))) (q (q (w 0x1cc25a8b97031e 0x1e9a511ca6314fa 0x346c1344d079a0e 0xb1c2598011031e) (w 0x14ec0e6850b0586 0x173a134c4a51f7e 0x1d41348a630d2a 0x3e7a134c07700de)) (q (w 0x8bc25288511dca 0x2122772c1cb056e 0x41de3cb85b7154a 0x288c7b64ee59dca) (w 0xb1c15b84a91092 0x1a1c1168fa50586 0x1d444d68ee520ee 0x9a43434a238742)))) (q (q (q (w 0x26b451190770072 0xe669983a10ea2 0x9a608381090d25 0xed418a83c51bd9) (w 0x26b60af80de8ea3 0x182a511c22d1449 0x14cc1c74a25a0da 0x1d463a88c3e9a67)) (q (w 0x2f54541ca83063d 0x37b61048e8697ab 0x244a743c66d0071 0x8242a74ee58b56) (w 0x8240c781faa0db 0x146c67e50778a6a 0x41e63368fbe99fb 0x1b2283dc66d0f61))) (q (q (w 0x266c40487150b7e 0x244c3f18a25098e 0x16ac244851520a6 0x419c045822f056e) (w 0x1b02263c039188a 0x3cd422780b517ee 0x19b41648b470dce 0x3114833907b098e)) (q (w 0x16d401c8515045e 0x16fe8148038898f 0x131e01c9079098e 0x2a824cdc66d1f15) (w 0x15bc05a86b71a8a 0x35bc5a38a7d1e6a 0x419c4cd85cf0cda 0x40fa6a2c22f188a))))) (q (q (q (q (w 0x16fa79ac9db03ba 0x131c3d390791a8a 0x25c2263c0390a2a 0xd3c07145bf80f2) (w 0x3516829906e92e3 0x276a829cd170f45 0x23fa837c4a50566 0x41bc7df48ff8c16)) (q (w 0xe747a084c70072 0x154c4d38e20a0df 0x3e8c1bb831f09d6 0x373482882c70b8a) (w 0x42408282530d2e 0xecc305803b0062 0x2a4c1838077096a 0x14541178a6314fa))) (q (q (w 0x41bc26380390912 0x15b2018c9830952 0xc21bbc07500ee 0x294423840319d0e) (w 0x182e0ab8d8c898f 0x1a8a6c6ce191c75 0x37a743c70f16de 0x6cc72e4fa380d6)) (q (w 0xff272ec1ff0402 0x147444d506f804e 0x1141c350798626 0x15040278c48a0f7) (w 0x41f60e582b69893 0x41ca83fc4ed1735 0xec42b6457b8af6 0x365a840c23120e7)))) (q (q (q (w 0xc0c1fb48b39166 0x2b41525083860e 0x5a40b68f7f04e2 0x842842c17502e2) (w 0x415c3a15087839a 0xc3418188b08e87 0x2f260228bc8a0af 0x1c5c614816f18ad)) (q (w 0x41345844717867a 0x2552584c4a702de 0x25566b8822f0212 0x1c5a5e6cbcd1e15) (w 0x14e444388af06c6 0x20e43ef831e8e2f 0x420a457c419082e 0xcc448b4f0b8832))) (q (q (w 0x2b6c50b8a48a113 0x282c5564a4994a2 0xdc41ba8508a117 0x3544a68d84a11b) (w 0x2f9c3bc508f82aa 0x21040c488de97cf 0x2e45e750918ef2 0x3a7e0b98e9e979f)) (q (w 0x272a849cc6f0289 0x5c46fa49cb8156 0x5bc74f509582d2 0x1d6e848875a9d3f) (w 0x168452b86710acd 0x5ec14e89988ce3 0x76c84350918302 0x153c285854b036a)))))) (q (q (q (q (q (w 0x41c084868683b7 0x425e0e58c0ca10f 0x426641987d7063d 0x30f25acc21d16b1) (w 0x426e18483070026 0x2eda84ec1d102d5 0x93404349bf937e 0x32284fc0df01ca)) (q (w 0x27043b250a18a2e 0x1ebc7518764a147 0x741fe50a58df2 0x9d44c550a78042) (w 0xd22855c0912153 0x30446e83fd214e 0x42be4eb880aa15b 0x30aa572cae51055))) (q (q (w 0x294423c50b184f2 0x42ce5a884a106ea 0x42d6558809110cd 0x11c26f0c4af1bc1) (w 0x84a85bc313062a 0x83c6c550b98af2 0x12841ba84c6a177 0xdd44e244c796a2)) (q (w 0xdc47898734a17b 0x140388ff0a17f 0x43062748b9a9fe3 0xd222d3c9910b4d) (w 0xff46c290ad021a 0x3e34411410d8182 0x3bd677a88289f1b 0x42b60c084af1b99)))) (q (q (q (w 0xd626b5cd6b0fd1 0xedc2ce4327864e 0xd6623284691d76 0x286a1dbc0710d31) (w 0x120c58646999d76 0xa5c50e8d8a9437 0x2e3429f8b2c943b 0xe544154b0d8b46)) (q (w 0x430e6a0880a971b 0x362a862c3951051 0xa5471f4d8b840e 0x431e15389829c7f) (w 0x2dca864cbef05d5 0x432e257817b0962 0x410c71481dd1d6d 0x402c05a8e7f033a))) (q (q (w 0x3ade23d85cd0132 0x133a866c9290249 0x12bc258899107de 0x2ce423944b18b9a) (w 0x26465a884a106ea 0x11ec3f3866d1469 0x431e86385b91016 0x2f0a867c52f1505)) (q (w 0x16e46b34bc38626 0x30c5b850c7a18e 0x2f0c28b89c496e3 0x159c1318670a1a3) (w 0x3194254874b211e 0x3aec4a6891709c6 0xbaa869c5750b3a 0x24446450d58bb6))))) (q (q (q (q (w 0xff40118c4aa1af 0x14dc2508337168a 0x436e501870aa1b3 0x245a86ec7130e1e) (w 0x264485e4417882e 0x16d441750df9786 0x247e48f8416a1c3 0x3afc238847b1e15)) (q (w 0x1f4a188c30f0622 0xba43d14f0b8b6a 0x29f41178abaa1c7 0x1e562da8794a1cb) (w 0x2e12873c0e91fad 0x379423d90bd1416 0xf1c5224b858a5e 0x41bc8334a4588f6))) (q (q (w 0x16ac65b506f946e 0x11d47c590b3170a 0x2e1451a50e99b0a 0x43a43f38f8b2166) (w 0x154a874c4751b0a 0x2eb22a9cda11566 0x1bb4389877d01e2 0x307c37f4ab38d8e)) (q (w 0x25545ad4bad8db6 0x16325adc3d90182 0x6244b64da181e2 0x43b623d899aa1d7) (w 0x30483750ef88ea 0x43623a847b021a 0x26e62d589b90f4d 0x1b240c4891d1561)))) (q (q (q (w 0x26e43dc88470efe 0x11d4042814f021a 0x42c5a0410d9b0a 0x431c086890d03a2) (w 0x16ac6c0410d8372 0x1bbc6d08714921b 0x434521890d1036 0x143c29d81b9010a)) (q (w 0x15e42b0855d0a12 0x12641ba90ef0d32 0x29141d88a1708f2 0x3aec7c590b30c62) (w 0x11d423d90e90832 0x14c431d40859b0a 0x11d623d8c44821b 0x28da318c8d913d9))) (q (q (w 0x24360d0863b8186 0x12624dccaeb14cd 0x40c0b74a178836 0x65c1f88a36948b) (w 0xcdc5864a679d86 0x3aec2ae8bfd09c6 0x11a420c83590b4e 0x135a1acc47b08ca)) (q (w 0x11a629f8343033e 0x1dac35988ed1561 0x29122d3c7e90f46 0x65c13548ed820a) (w 0x32522c22f1cea 0x23a43614b0d858a 0x298a6c0c7790e1e 0x3c024dcc22f1372))))))) (q (q (q (q (q (q (w 0x14ec4a74d8582aa 0xdc44b14da19f16 0x64477650b386ea 0x33f439982091a02) (w 0x2e3464750e98a76 0x8a48748fc50b56 0xf3476185691556 0x11c46f083c707a6)) (q (w 0x368485b84c72166 0x3fd47c581cd0a76 0x292470f90d8971b 0x11ec29b84a12196) (w 0x28ce13b8a329493 0x62413b889d913a 0x211c3bf885b1bf2 0x197c2d58c8f0f72))) (q (q (w 0x3e2c5c690ed1492 0x11ec70f89df010a 0x16ac41e49df810a 0x23b46a249df93be) (w 0x387c5fe8bcb16e2 0x8bc4fe90ad21ca 0x21423d846513be 0x11965c68ff51f16)) (q (w 0x277e1e383cd1555 0x216c0c482770c05 0x16ac3dc88470efe 0xdd41b8850d0372) (w 0x14bc85b89df08e2 0x11942638b8d0cbe 0x2fbc39c4a499f16 0x1ee43bf87150d92)))) (q (q (q (w 0xf4c2b4821d0b56 0x26485e8471078e 0x42dc5c68a490906 0xaf47c58465098e) (w 0x3732524cff5010a 0x351615b82c10a0a 0x2924572c5ab15c9 0xc742384a4988ca)) (q (w 0x402c7144de18636 0x41bc51b8437032a 0x14340e88a25209a 0x45c6a24a258a42) (w 0x43941ba8371144a 0x42dc04289df08e2 0x28961178f8b098e 0x35161e383d31d85))) (q (q (w 0x14341f881d11d05 0xdd46f08a250b9a 0x2aec761847106e2 0x8bc7c584c71a8a) (w 0x378452482bd144b 0x2147fa8b8d08ca 0x11ec08d8f0088cb 0x21423284191d76)) (q (w 0x14bc75a850c8237 0x1de2524c37106ea 0x1a6255dc8410312 0x2b925c6caab0aba) (w 0x2b9608d8f8b0cda 0x2ebc52b82c51c51 0x2dec1e383d314a2 0x37e66f090b308e2))))) (q (q (q (q (w 0xf4c5d78a571cf1 0x2444924e79878e 0x1c5436481891d07 0x16ac3dc88470efe) (w 0x2146fc80990cbe 0x131c57284831fea 0x40ac7c584650236 0x14bc85f4ae5810a)) (q (w 0xc1b3868aa057 0x15a413183fb0692 0x11c41e383d30b42 0x4304671851b2056) (w 0x14bc86390b71732 0x14242748e28a15b 0xdd4815854b15ae 0x42b45038b7b07c6))) (q (q (w 0x42dc232852f1336 0x2b946f08f8b098e 0x431c3c686770236 0x39d4710499b8236) (w 0x14bc39a902b0a12 0x281e859837106ea 0x2f2c061909d0a1d 0x28ea5c6d06f171a)) (q (w 0x2e344dc8505022e 0xdd485b80850b9e 0x11c450390b306e2 0x46c2638ae51a8a) (w 0xbc208bcf8b08ca 0x148473a8e3b157e 0x45c2e685090a1a 0x11c41ba8371140e)))) (q (q (q (w 0x131c232899b1a8a 0x45e5728f8b0236 0x5543818ca10d6d 0x11ec70f84990296) (w 0x1e9c13b880f010a 0x350208dc1170ede 0x203c4ef8471217a 0x3e2c26390b70fce)) (q (w 0x43a20a5c1171016 0x1ce435b42f1839a 0x87411482f10132 0x11c41e383d30ad2) (w 0x42dc3b7880f217a 0x120c3818d41098e 0x9dc08d880b0296 0x1e2c3f38f8b0f4e))) (q (q (w 0x45c40c876f218e 0x431c3c58085057a 0x2ac435b411b822e 0x222c30f8f0102aa) (w 0x20443a7818903da 0x21423d83591b42 0x1e9c08d876f101e 0x1364613414b822e)) (q (w 0x14242a58605093a 0xdc41ba852f1492 0x1d3c0c48395102a 0x262178c78b2166) (w 0x2dec4ef8e791bf2 0x202c40882f108e2 0x2140a590b7098e 0x1e2c3f3880f1f16)))))) (q (q (q (q (q (w 0x46c08b876f218e 0x45c3c58085057a 0x2a5c396411ba18e 0x2ff45e58b711222) (w 0x1e2c407847b1c3e 0xe5450388148297 0x1f9c263880b144a 0x2140a584712166)) (q (w 0x431c3c5811b1a8a 0x1d3c09581171f16 0x52c40584712166 0x45c3c5811b1a8a) (w 0x21686380851f16 0x33a208bc4db1139 0x431c08dc7870cda 0x1e1c697847b1306))) (q (q (w 0x36e486c414ba18e 0x245c20b8b6085e3 0x203a1acc5312196 0x16d441f43d3a1c2) (w 0x62448e89d488cb 0xa8a263c81108e3 0x11d432f84650312 0x24a4094452184ee)) (q (w 0x197c29084c6923b 0xd647988fc908ea 0xd665ee808508ea 0x11d66bd85b51469) (w 0x11d2263c5eb0c45 0x297a1accfd906b2 0x16d46ab44758122 0x2362290cfd906b2)))) (q (q (q (w 0x14846ac492998ce 0x3e321acc3591fb2 0xc7a290d0c30b6a 0x119c2598d4b05e2) (w 0x26445a88b3908f6 0x38a2178c0850942 0xb0c163862f09d6 0x145c2978b850192)) (q (w 0x22724cdc08508ce 0x1fb426d876b1d16 0x22763fa90250fe2 0x62408b49b98f46) (w 0x20b441c8773022f 0x42640c0817b02fe 0x1dce2318467122e 0x28ca416c8cd1081))) (q (q (w 0xe6441648cd89b6 0x2704175861f1116 0x20b24e0c65f1d8e 0x1c3c60f85f70c0e) (w 0x1c2a416c65f0dd2 0x2332372c6e5183e 0x188c2f886e50312 0x1b9613b82eb0c3e)) (q (w 0x1bb43898ea91d4d 0x197c4e0882d0dca 0x205413b81168dcb 0x1dcc37288191022) (w 0x11ec552865f1372 0xd64178814b1336 0x24448e4117810a 0x26e408b89fe8dcb))))) (q (q (q (q (w 0x266c23d8aa50cbe 0x2f9c1ac82f10296 0xd64178814b1336 0x214c2388840822f) (w 0x188c0c48a328ee7 0xe54175882110de 0x1dcc416d0c504ee 0x437c44e8cab113a)) (q (w 0x2a94239865f0636 0xd64178808513be 0x2eb23b9c1171786 0x120c3f390251102) (w 0x2147f290d0913b 0x22f437883fa919b 0x237c12d81850116 0x9dc175861f1242))) (q (q (w 0x15ec1e6821d1dea 0x2148598473078e 0x11d436146f19786 0x1ba4412870f10ee) (w 0x197c04c882d102a 0x233465584830de2 0xbc40a58773113a 0x326a23ac11706b2)) (q (w 0x11d43d487a3119a 0x45e08b835905e2 0x52a178c1890dc9 0x45e04281170592) (w 0xd667ec83971e0d 0x2140a582bf022d 0x2ce48468472822f 0x1bc620c90d288eb)))) (q (q (q (w 0x3a6a3acc1b30eb1 0x25a439984e91b4a 0x169a3b9ca2d0952 0x295c416c4011ac2) (w 0x3d747da48778aea 0x1dcc43b82c70586 0x42442e482c3058e 0x45c378814b088e)) (q (w 0x38a46bb46f1810a 0x295c14982c7113b 0x1bc42108ebb129a 0x21408b85750296) (w 0x3dec3b988768de3 0x111c2e482c3058e 0x1dce23d8fe50906 0x21de52b82c71ef5))) (q (q (w 0x3f943b984211f2a 0x52c378847b0906 0x1bc604281170aea 0x31943a5908f18d1) (w 0x15d420c89170b3a 0x45c3788c7f095e 0x19b4416474b810a 0x38a452b8421088e)) (q (w 0x52c3a582c3058e 0x2142ba86f118fe 0xf8c478474b822e 0x3dec1578a570ee7) (w 0xb0c16383710a1a 0x17342ba84730b92 0x21da416c48308f6 0x20b41e383cd175e)))))))) (q (q (q (q (q (q (q (w 0x31fc257874b0906 0x45c2ba814b0de2 0x2140a582bf010a 0x45e042814b0592) (w 0x52e86387950f15 0xd5234bc69714f9 0x245c20b83370986 0x21434b84af0952)) (q (w 0x130e0a581170b9e 0x1bc62e78d6f0d2d 0x1fd43598a411ad5 0x2dac1448d610f46) (w 0xb0c1638e01001a 0xf6448688ff0b8e 0x173c1178085088e 0x1bc46a284730636))) (q (q (w 0x1bc608b814b0986 0x1bc43a5c4a90d2d 0x30fa378c1170296 0x29c8408b090996) (w 0x140058f2b0762 0x45c2e784c30de2 0x39641258f7a8987 0x395c0b946f1840a)) (q (w 0xb0c7bd8fb3054a 0x243427086f10132 0x8bc39a8a830a96 0x120c23d85cd1a8a) (w 0x413445846f186ea 0x6748288a3707ea 0x299a39ac4830b9a 0x2bea3cacfb30b8e)))) (q (q (q (w 0x2ec085482d845e 0xb0c3ca8631105a 0x120c4868eb70e6a 0x1d2c23d8bc31fca) (w 0x3f945e184730de2 0x351404284c308f6 0x52c16481170296 0x431c08d814b810a)) (q (w 0x46c23d8d208237 0x21d4092411ba18e 0x18c63d186ff0987 0x1c0c86e837b0889) (w 0x17c432a88610252 0xc9a1bdc2e90c3e 0x1f42228a0300fe 0x17bc32b866f0222))) (q (q (w 0x1ab409485f30bea 0x1b543d987af0df2 0x1eac39087a70f6e 0x3b0c1d1863106f6) (w 0x3a45ad808b016a 0x2f2c5b8906f0b8e 0x141448b84171476 0x27f4552849d095e)) (q (w 0x19b42238697129e 0x45c08d814b010a 0x7c684843680fb 0x28dc833906f04da) (w 0x1c1203fc22f0182 0x30c01c87a911ea 0x1fc21b906f0116 0xa24003906680ff))))) (q (q (q (q (w 0x1fc05a900b1c2a 0x2644239831b2166 0x3514117807d1786 0x52c042866d058e) (w 0x46c16481170236 0x654833407d810a 0x7447bd904d146e 0xdc4859850d0586)) (q (w 0x11d44c8847306ea 0x45c1638d451fca 0x120c23d85cd010a 0x52c08d807d0592) (w 0x11ec697407d810a 0x1f43c3851500ff 0xfea088d0c7022e 0xafc088411b886e))) (q (q (w 0x1bda03ec08500fa 0x319404580c11316 0x245c4a6859d04e6 0x1e043c88575123e) (w 0x14bc76a850c8223 0x3d9434c414b86e2 0x11cc2e4814b064f 0x1e345e1899113be)) (q (w 0x1e042ba84470222 0x260c552865f218e 0x446042807d022e 0x2dec52a8b9919c5) (w 0x15d423782d708da 0x1fc088414b8f22 0x45c86387870296 0x9b203fc08500fa)))) (q (q (q (w 0xb1c73a894d15d6 0x15d4079822f1d86 0x413447184a88223 0x37c432c820720ba) (w 0xb34168865f19c6 0x2dec3c68375116e 0xa1c1488adf082e 0x15d4088879100fe)) (q (w 0x431c042811700fa 0xc442e3856480fb 0x1f603e8309060e 0x1f455589df1651) (w 0x354405d816a80ff 0x92c136408584e2 0x45e7a18e2b0223 0x45c0c78d1b04dd))) (q (q (w 0x74100414b8b9a 0xc46116826702da 0x392a1bdc01d1c91 0xc246eb446f8b9a) (w 0x15d4291831f08eb 0x19d232bc92b0cc6 0x2f3437a46599572 0x89c22e46979d3a)) (q (w 0x1bc6752876288bb 0x195e2ba88fb0cad 0x168c2bc81b31f55 0x31f427381e30b3a) (w 0x1a2a390cebb1dee 0x22ec094468b8a36 0x1d2e2bb8a568e6b 0xd523cac92d07c1)))))) (q (q (q (q (q (w 0x284c390434d869a 0x1c942578d6f122e 0x15d423a846308ce 0x167427389168e43) (w 0x11d439084191d76 0x2a2432947218aea 0x20b64c986fe8f57 0x168243ac01f034d)) (q (w 0x7c77648778922 0x7f2466cd0103fa 0x2b02471cd011802 0x4a243cc12510f2) (w 0x3a8c3ff48fb9282 0x173a47fc7010eda 0x93c14e41f583ea 0x21964328c1e921b))) (q (q (w 0x209a48ec47b142d 0x12041fc491f8742 0x319427949919fe2 0x26e629a8c089337) (w 0x2706001800b018d 0x18e1dd80630ba1 0x131e17584c701a5 0x175a2e8c53114d5)) (q (w 0x7ac02f8019005a 0x222c094812703da 0x160410945d78be2 0x1439e8c3e8b03) (w 0x18a42ef900c8e7b 0x125408a80de93bf 0x12560848bf4822b 0xe8442885171e81)))) (q (q (q (w 0x289613d8880940f 0x2e42520caa50cbd 0x1a0c2b94a498a3a 0x29ae59282d894cf) (w 0x18462b986110445 0x9ec44f89fd1085 0x109423e88570d8a 0x2f4442884010846)) (q (w 0x388c3ed88370632 0x15141d0882715ce 0x10961e783cd0632 0x109442889dd1f7d) (w 0x4fa212c3cd079e 0x145c5794a89829a 0x101c38b88049557 0x292238bc7db0802))) (q (q (w 0x2da44e64a4986be 0x2afc58d8826957f 0x205c6778710957f 0x1b14402834b090a) (w 0x284c5c08b7b104e 0x20dc29c85090a3a 0xd2e55f84a50fb6 0x2644028cef0d89)) (q (w 0x245a362c8270902 0x1baa55fc48d20fe 0x1c4416482e910ca 0x1bae23f8817073a) (w 0xf72388c19b1179 0x2b061d188659262 0x5b2572c05313d1 0x3932575cf71008e))))) (q (q (q (q (w 0x8b40b44afb845a 0x2c26137826d0336 0x135a594c8a31405 0x27ac0064b5b8a7e) (w 0x33725b0c1cb13d2 0x15bc7af4b69845e 0x9b25c2c3dd16e3 0x352c3d74b8d8516)) (q (w 0x4ce09987a8975b 0x4925e5c27f04d9 0xe9c63947958f2a 0x32f42a84bcd8746) (w 0x2fd62e68be789d2 0x884077c0ef1269 0xc8449c825a8443 0x2e4e5c985a29273))) (q (q (w 0x13848674c0196f6 0x2e1e1898319170e 0x1292604cf270c5d 0x3c43e44c279e3e) (w 0x3f3c1f047c981fa 0x152c0da854e98cb 0x31ce3a08cdf18d3 0x382a63ec37106cd)) (q (w 0x3a0264dc00d000e 0x16841258a5703ba 0xa6c1498e809943 0x13a40d98d4c9957) (w 0x2543d583dc997b 0x14c422c47ab8312 0x2543b24ce989ba 0x2fbc8514d098d5a)))) (q (q (q (w 0x34be84187c09a43 0x124a4f3c9e714d5 0x11ac0ad4a6b80fa 0x2a345cf84a69a8b) (w 0x353627489730a62 0x25d6094897506f9 0x160c6a68d9f0e4d 0x1d5c3984d518426)) (q (w 0x4400680070a46 0x35446cf8a2d1c52 0x11646a684b50b06 0x84c2c084dd0a62) (w 0x16062d78ea08427 0x149465e85831cfa 0x18bc2a585a30b3a 0x16022c1c53312e6))) (q (q (w 0x3a044ed801512d2 0x4400680070e66 0x160c2748e991c52 0x36cc29987410a66) (w 0x160e17387a88b03 0x16be53988790f15 0x1dc435c898f2169 0xb9c68347318f52)) (q (w 0x3d408945838b06 0x18842f787870db6 0x172c163844705ce 0x14942d0827305ae) (w 0x3d686087490e4e 0x1e1c7e881c713b5 0x15d425287f30b66 0x43043a4872701ea))))))) (q (q (q (q (q (w 0x3d610985810f46 0x3b0403c82c70469 0x19c42b285671f2a 0x160407a894d0aea) (w 0x19c663f8fe08c43 0x92c71482c720c1 0x12945cf894d0e93 0x84c2c080f50ce2)) (q (w 0x12a43108fd081eb 0x84e109858101ea 0x306c0db82c70e4d 0x3f4447b894d12e6) (w 0x8bc83045818952 0x18862ba856718fe 0x1d222c0c5811fc2 0x12944a68973036e))) (q (q (w 0x128431045818b02 0x19c62ad83e08c43 0x16047ec86211fc1 0x18866f188468b03) (w 0x1d26145818f1b1d 0x2d4423185c30e49 0x1d5e250847b08fa 0x1daa43cc2bf21c5)) (q (w 0x24c04f86b31762 0x2862516c7eb0116 0x9e4049856f1e1a 0x29ce3fa86b30ed6) (w 0x2e7e205809307b9 0x1fdc3f982c71459 0x1f9c83085ab0b62 0x1bfc3f283dd1763)))) (q (q (q (w 0x32f623e847b08fe 0x41842d588790fed 0x11f43f386530c52 0x187c43c4cbd997a) (w 0x2ec443cc1250be2 0x3c423d87e51763 0x1bfc3f381550db6 0x4184657847d08fe)) (q (w 0x1f9c65e84010936 0x3c45d84cbd88fa 0x1f9c657846b0db6 0x11ec23f86ff0fca) (w 0x32f423e906108fa 0x32f623e90609763 0x11f43f382c9195d 0xb1c51688789a9b))) (q (q (w 0x1b6c07885ab0fee 0xe9c3f98cbd1a9a 0x1f943f386b31762 0x11f423d847f0dfe) (w 0x128444787ec90f3 0x223e7618a630ade 0x9e42b4821d1269 0x1fcc447876b14e6)) (q (w 0xe8c1d38fd91106 0x3c457f8b070bea 0x1fd420580d10fce 0x353436d43a7a0c2) (w 0x1fc443c9061074e 0x11ec23f86ff0fca 0x64c00643a788fa 0xdc72989e91ffa))))) (q (q (w 0x17342508bf31832 0x284a36dc1cd08fa 0x15d44b98879a0f2 0x1ef47ec85ab0fee) (w 0xe9c23e87e70fd6 0x223e23e87e71fb6 0x2532516c47d1fc1 0x16ac3fb857510f2)) (w 0x1f9c3f587bd1fb2 0x11f47f083a708fa 0xfd7 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14499438098204019736582),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,1053922586415644778),(24,74961887318280646809296993),(28,74962256289212361784475745),(43,113261375897743),(44,963870386419859607),(49,2028471242300489082484884508852230),(51,65289816507438526505386137),(53,116560246309013),(62,133605495595214),(63,569519521608697314683253227714),(66,532372856547274895651708911754),(76,123160269013145),(78,9187573055923462873301),(81,118477903405421912725274630),(100,8781713157805590560972),(102,1085485721589465289),(118,123615100178952994481725446),(119,26296313544650701335158813),(121,9335174031210079281335),(122,76473745654670719966511182),(134,132506654736553),(136,100617462104214),(138,557140121031213911370588430486),(139,8412557571358731862166),(141,5030592243830799285141530316308630),(142,995414277254021273),(144,238046348001302),(145,36574249204354882658869273),(149,1135013221251162159),(153,8265145753304180457519),(158,6457081089160232771719),(165,564568062428483459448483168406),(177,1040432130579177622),(179,194621209395299),(180,873790146729820294),(181,873792345753075846),(182,873796743799586950),(183,124804368777350),(184,873791246241448070),(185,873793445264703622),(186,873797843311214726),(193,107214464712872),(198,10847144912192706764806),(209,819750800968704134),(210,1035923583082487942),(211,1035927981128999046),(212,1035927981531652230),(221,8855491099955487432735),(222,10994736881380184383498),(224,72844938756707060769087634),(233,837765199746654346),(234,1053937981860438154),(235,1053944578930204810),(237,72846562344939213366493371),(250,122057670385835),(257,71939498851661743459262606),(265,9335174030109896605774),(266,72542670448849852262834336),(267,131954281685166),(268,31435871654542306642878486),(272,34759827313132582266462237),(273,11289920815357093109778),(282,837769598330101906),(283,1089971177462849682),(284,8929061902373466046630),(287,7626493056676983223126425174900802),(308,9150427321111833264248),(322,13577920662906461806682),(328,139104932995265),(336,1116998273120780440),(337,35737886384166),(342,122609438769182),(369,292764764185247766),(376,3800281511003024515097),(377,1139543212648046753),(378,963853886832238615),(389,8966176081197418266670),(392,4827693862928374670001550256169098),(403,616567892894588962531974021185),(404,569519823323580325634753282182),(405,1468220762757849094),(406,1468229558850871302),(407,1026919682966642856),(410,932356187030143111),(413,1094503917570736158),(418,1035945575865450695),(419,963883583378350214),(420,1035941177416278150),(421,626472924439956026663842168946),(422,70126184012817579608973446),(428,15705309390),(429,1099011915513651410),(430,12175328519691929477130),(432,123709958037664),(434,128656686547147),(435,113263389532298),(436,128656552321162),(441,596759038692839543301761155248),(443,133605830647955),(445,8781474434036232544391),(451,113813011087502),(452,1121502422369714342),(453,71335294326890695084089519),(462,1982650),(463,1824019978203594818),(466,5111756551216299013700069774164103),(467,1117024664084537422),(468,73450914556265487358607560),(469,12470512453668838203410),(473,117661972979858),(474,133055135768722),(475,102266997989527),(485,131951999180830),(489,1917157),(493,138550948642846),(513,12483493912),(523,76472970819354333613318338),(527,8412692696941886718105),(530,9335142491718163513409),(531,1049464069583937707),(554,138553498763357),(555,128657893859424),(556,130857454854339),(558,73449032767664997121982584),(559,138548934877277),(560,307039356319764441765379588124),(562,128658296324187),(564,1040455773166362759),(566,9335079443521531822237),(567,1004398935782244491),(568,544992184123187247),(570,16376553667),(571,15772401871),(586,1058448728715944075),(591,968389382498336903),(593,68613440138143526198296711),(594,16242229475),(595,16242262243),(596,15705358563),(598,206716307021912),(600,1094501718413795543),(607,108202698242195238399959087),(609,35736208490518),(611,3246919721736663646228),(623,9150548930945954291766),(631,10588976081698453446681),(632,1117024664621465768),(633,1080992019110232232),(634,1117020816129196200),(635,1117024664621220008),(638,131407546204387),(650,136354341593271),(656,131957100642383),(660,1080994218401956012),(661,1135037413930401964),(662,1135039063399170220),(681,74962293209710013011329184),(683,1819518576525467666),(697,13724936101522781667380),(701,1139544310817661106),(704,1139547609419595854),(705,11806925119054230036536),(706,5132063721132041249219137427275970),(707,623997044361407791257462669479),(708,1135043461982617780),(710,25841342079002),(723,554659404363929979563012718670),(727,1288131758478581782),(733,15053101673180065120314),(735,116010826260627),(744,136905372786864),(745,14610379815411035881530),(746,14942159955973048975366),(747,15238852613418722279455),(748,3449143),(749,176479200444520),(750,19260629030),(751,3547439),(752,20871389240),(753,3318037),(754,1256559277255524418),(755,1090003058870198351),(757,3449113),(758,3547417),(759,3416349),(760,3383583),(764,963869287847886934),(765,8966081488009433268358),(769,292764765259120678),(771,3481903),(773,1139534415682609309),(775,968391031765778567),(776,307044495029234019142147137554),(777,1589801458478759958),(778,23689961528),(781,3547447),(782,711649014735487006),(784,16913317990),(788,3547457),(789,3187043),(790,1116946039942357079),(791,139104396075240),(792,7600923336363443699734),(793,68915671624570731414888598),(794,3187015),(796,3318087),(797,8966085996559346221191),(799,3383631),(801,3481935),(802,76472970819346635488239769),(804,3252563),(805,869295345343209638),(806,3449175),(808,824256049930616982),(810,3383643),(811,76473745663681218024767700),(812,1616822506151526422),(813,1824012830304206914),(815,1425454),(816,3514721),(817,1139547611231781084),(819,3285347),(820,1035908187906162790),(822,16175161566),(823,3449191),(824,12618090908207934758934),(827,1080977172749623354),(829,4464621031976212299832),(830,24763703352),(831,1121520015226888345),(834,1121520013012099225),(835,1080944184179867760),(837,1085498367852232877),(838,73450139590326567721648266),(841,1116972981198831736),(842,16040878255),(843,963870386419859479),(844,9187577558973267247304),(845,3416445),(846,8523350641186648252554),(847,108210888601076362436591694),(850,684627416971264024),(866,599230687088202669947448156191),(869,1080962878159519856),(870,3547201),(871,4464580488032076365849),(876,2940993),(877,601709892008019879543866613935),(881,1053941280395296859),(882,252231818252902425),(885,9335142496116881113153),(888,69520097636378601299853359),(889,136904298455193),(899,132507124498605),(900,11142887365099633491998),(904,8670811988390866698375),(907,4908925025725825740749650250178649),(908,1040450275608510671),(910,819735405792378934),(911,102264380407942),(912,9335174031211086225629),(913,864771402066083904),(914,1099011914909532372),(915,927840490828922958),(916,1747451636638908482),(918,80273610948698),(919,1008886590141939808),(920,67706930267884442541096991),(921,1026919683100868776),(922,29058392086),(923,1139512971581694010),(924,252231819058208793),(926,569519521387291332208130965651),(927,1135006073687965820),(928,139104396099757),(929,74962256325246109492125894),(932,75263860392666485421891753),(933,1121529912375287977),(936,599232500440074650135412490374),(937,9003105611335123452051),(938,1121523315305160857),(939,626471110792954177688757313730),(940,76473745663680668939722921),(941,6288141257870824840332470433357874),(942,8966090515553747280019),(943,11437373169657520111641),(948,68008792688825782694953014),(953,76473745663671322218782898),(964,8265105217604838694970),(970,3210102802479893921814),(972,16241590296),(981,255042247670922653255986438169),(986,16913350842),(996,7084108220690336047131),(997,2312358120432819174024336059219974),(1013,1080987620593827918),(1033,69823878640316193571020950),(1046,7600770169993567715350),(1053,6715317454404288167967),(1063,1067478468093370536),(1068,16913416378),(1070,8855401009271242760281),(1071,1117015866715603057),(1072,3383655),(1073,2941249),(1074,1860035030454779926),(1075,176473696845846),(1076,1364647868610920486),(1077,3800470670434248286250),(1078,1058470172145868939),(1079,9150621011627119288416),(1080,69518842983037269615321177),(1081,23018872888),(1082,1035927981128999055),(1083,9187577550726460014753),(1085,29058670648),(1086,24092614712),(1087,2941215),(1088,19260776504),(1089,3449209),(1090,544999333566095416),(1091,1071975473000079495),(1092,1094503917638443206),(1093,3383599),(1094,4464634536726975152184),(1095,1080991469019062350),(1096,2892063),(1097,23689682966),(1098,3088695),(1099,130307900334302),(1100,36573843430029008950460454),(1101,76473561164708137047490754),(1102,76473745663674068514472104),(1103,4464621029226359300152),(1104,544999332492353592),(1105,3481959),(1106,824256599686439062),(1107,100617260703894),(1108,35737282363430),(1109,130857723322563),(1110,1071978770998050887),(1111,8302012232500166361208),(1112,614090803816416130059610947782),(1113,1616858794263674983),(1114,8781650092016101015691),(1115,106115153797167),(1116,1071978770997665931),(1117,3547423),(1118,1058448728514674830),(1119,1360143716006092842),(1120,9335137990867584409801),(1121,828762948495417479),(1122,16106922074),(1123,1080949679992873053),(1124,211692274780987414),(1125,8486430102296889712670),(1126,72846562317888475188551850),(1127,68916963040788673358667911),(1128,123157785346139),(1129,8412719699296049758367),(1130,11142887376095554420783),(1131,7969817691493806317718),(1132,8965991420966902775942),(1133,932354531118497878),(1134,968374535870169230),(1135,11437526296992653131814),(1136,1121523865061171383),(1137,596759038619039029267589882026),(1138,20334239770),(1139,27649384504),(1140,157233854013465),(1141,8892199938872944361518),(1142,1022419930287661190),(1143,1121523864993988761),(1144,1139547611231568050),(1145,9335137999664885547210),(1146,4362330134),(1147,128656686399566),(1148,1013431975439237273),(1149,28789956630),(1150,8191286710067912761498),(1151,69521130654046724605468694),(1152,1013428124329910420),(1153,2892097),(1154,1085473625350676640),(1155,3514703),(1156,1008889887535603799),(1157,76170776086781144694358184),(1158,9039769388963176186008),(1159,122601586933790),(1160,707150362641645626),(1161,1134987379708313724),(1162,76472970819346635487969433),(1163,9335079445721964413122),(1164,716150961873731630),(1165,5866722219609308217422),(1166,123709487841433),(1167,133055940280433),(1168,3383607),(1169,292764765796057110),(1170,292764214899187734),(1171,2810167),(1172,4929214851785857893864218459160710),(1173,16980418780),(1174,2810143),(1175,15704719384),(1176,3383639),(1177,3088727),(1178,3209985700644520189978),(1179,1292563332980850710),(1180,60147306544628731920924694),(1181,9150548936445525671993),(1182,1040432131183337622),(1183,9150593984536427307062),(1184,3514655),(1185,9187573042176412975271),(1186,9150593972441799458873),(1187,8191286716664982528139),(1188,3247018808625449877526),(1189,1013412731167121555),(1190,1139547611231617208),(1191,15973753047),(1192,133606032556210),(1193,16309330098),(1194,73450176483814163774267526),(1195,53332488683585),(1196,67103315912804819283296390),(1197,842260551895662682),(1198,8781708627814328426662),(1199,8191196638075298168971),(1200,1117015867252736089),(1201,1062978718233223343),(1202,932341340804694166),(1203,14899863727),(1204,1139547611231699122),(1205,1094504467595583658),(1206,4362461222),(1207,15973753039),(1208,7416487435122425118868),(1209,1139547611231748312),(1210,355825057190371350),(1211,1085494517078286505),(1212,2941271),(1213,71939277553793149131014278),(1214,1035945575462789254),(1215,101167352160422),(1216,396364600662286358),(1217,1917114),(1218,11437373169657520209951),(1219,130857387450534),(1220,13208413754460270542886),(1221,35737886253078),(1222,1008905284121591904),(1223,1008892084880662555),(1224,569517707998579934009062768787),(1225,25841073643542),(1226,1085498363892539559),(1227,8781519474430888452238),(1228,16711983288),(1229,72544146395566073649102998),(1230,1085498366644265136),(1231,3481969),(1232,1139544861915709645),(1233,130857655943341),(1234,1071974922706862215),(1235,864792845160399020),(1236,1035927975893524519),(1237,8781650092012610896007),(1238,554662426678370931948009996436),(1239,1693488165703065656),(1240,13872496542762679066649),(1241,711654509138894875),(1242,55617229250801190030196882),(1243,3375169),(1244,1085463729074946190),(1245,71939277553780504478728327),(1246,4464580488031405129753),(1247,4827795385799508359736052115824778),(1248,963857191877664907),(1249,138550948733084),(1250,74962293209729256948269256),(1251,13872496542762075086873),(1252,13208332681418425950255),(1253,932333094467477639),(1254,133057014022241),(1255,1071985919098314891),(1256,131956428505167),(1257,1071985919098216587),(1258,175929981149239),(1259,16107815009),(1260,13872496541113814548536),(1261,1139543212648317098),(1262,1139544862318485724),(1263,1950159254032228399),(1264,7084261359569871495198),(1265,131956429406286),(1266,76171292834334579537576138),(1267,626470506440747350063704391836),(1268,130853629173902),(1269,1071952929991499918),(1270,8633918497494601515146),(1271,1008923974476701785),(1272,3023191),(1273,16912924726),(1274,8892402627248079364297),(1275,8191327264457946112150),(1276,1013428127551529110),(1277,8781713157805322133643),(1278,15772475614),(1279,131954280882240),(1280,1040449725315760270),(1281,13208413754460270772294),(1282,999917328870465671),(1283,1090001417723068513),(1284,74962293218737005958824136),(1285,8412728726839155589314),(1286,864793395117564060),(1287,16175055055),(1288,100616656593031),(1289,9187505493132019597506),(1290,1116998273120706712),(1291,1013431976378761369),(1292,13872496542762007986201),(1293,1040450275608092807),(1294,1121515067424448672),(1295,25841342078998),(1296,869295345141883040),(1297,69520134534379144305860742),(1298,157788039290905),(1299,8486326530506415587462),(1300,8929061902373466005673),(1301,119310837670039),(1302,133056008282190),(1303,157236001497113),(1304,995412079573213371),(1305,1042418959786412277015595376678),(1306,16106864719),(1307,1094477526070509718),(1308,136905573081145),(1309,1094477526070542490),(1310,139104060383445),(1311,8486186851289478258712),(1312,15772401710),(1313,123709555220639),(1314,616567590331079147607972741289),(1315,4464548965585007419447),(1316,9335142501613366255786),(1317,1013431425616298014),(1318,1896081970556502072),(1319,10551947485560401289245),(1320,133605831188693),(1321,1585320401323089945),(1322,1121530462063894697),(1323,136905573990569),(1324,16107044923),(1325,16107815098),(1326,29319808829440772280672285),(1327,3579078226246335963158),(1328,1288077324264357913),(1329,1094498968359362743),(1330,252231819058208790),(1331,14905527722240192970804),(1332,1693488165703065688),(1333,8966131051799288406222),(1334,8412728726838417309849),(1335,3579082729298489442329),(1336,4464621031976145272902),(1338,1040449725517127830),(1339,932341341543014542),(1340,123709823844559),(1341,9335124487216131858637),(1342,1099011914909311159),(1343,8929264569304701395113),(1344,7896048723000072126550),(1345,5132063720829920483788770913091778),(1346,3210026233591258038303),(1347,56221839824645732097507474),(1348,8191223650876633850006),(1349,1544765462205054998),(1350,9187550532427432263849),(1351,125908511481958),(1352,3514711),(1353,133605831123122),(1354,1396214294534086678),(1355,8966176068551893532811),(1356,23018594326),(1357,396364601467592726),(1358,73450914385104509913620614),(1359,1085494518957400233),(1360,544999332492353561),(1361,4464503914743112024095),(1362,15772401839),(1363,1121523315305357481),(1364,7896044216647773003834),(1365,626470506440742792031271133240),(1366,123709555335328),(1367,136904298954967),(1368,175926222970905),(1369,708176662587380121594640662619),(1370,86871888846983),(1371,123709958094937),(1372,1950088878576943126),(1373,8855473083357954695207),(1374,8486331036855090659496),(1375,5132066192780510493926812554813609),(1376,1860102650487037974),(1377,1288131758478802975),(1378,1288077325875011610),(1379,1067476821644869837),(1380,8671005664617938149581),(1381,1121529913046130869),(1382,307044495029306091031446962228),(1383,7896134288640320413774),(1384,8781690634858376061063),(1385,1139544312227045589),(1386,101167352135815),(1387,1121529911972389045),(1388,355825057190371354),(1389,9298276039463033012434),(1390,8781704143458235154630),(1391,1121530462130938039),(1392,15503966415),(1393,127008828539079),(1394,71938687113853857380253830),(1395,9335151511563212128460),(1396,1022417731398590602),(1397,512565815771121345115649622159),(1398,1053937981860438159),(1399,35738087710751),(1400,35737886253082),(1401,72846562344876531941646392),(1402,16175128798),(1403,134156727500883),(1404,76171514204269011489185972),(1405,842273747041968275),(1406,102265051635847),(1408,1094475876803010707),(1409,391848905467682847),(1410,8486331036855090684078),(1411,3247018815222519644185),(1412,58639802162356030840946826),(1413,12483739702),(1414,8412557569709195894923),(1415,55616823422433217888854151),(1416,12618009843415447429145),(1417,71938244396500788295458962),(1418,544983389170819097),(1419,123709823844567),(1420,31133086873890274500886550),(1421,15772426447),(1422,5132066196407620016681475903127746),(1423,999917328870269063),(1424,8781713157805590683853),(1425,8191178615430451503246),(1426,132507124990125),(1427,235851754471512),(1428,15680277460337350688838),(1429,1085494518957662409),(1430,9187550532427432255689),(1431,76473450479736795956920521),(1432,614091710584585833374241325254),(1433,623996742166823858302160109778),(1434,5132038960215377093856660039467202),(1435,1094504467595583690),(1436,1139544311555875029),(1437,8191327264457341984921),(1438,1139544311555596466),(1439,157787099717679),(1440,76169411027718040785748122),(1441,1040455773703315625),(1442,1071983720075436198),(1443,76473192009122789901680778),(1444,157236001693727),(1445,1585335794821431325),(1446,1085498367919333545),(1447,74962293218737005958824105),(1448,73450951463264434129584322),(1449,8523395679932774531207),(1450,133053122240658),(1451,1139543212648243401),(1452,11437787536557365993494),(1453,1040455772025512102),(1454,12618036865563303231567),(1455,41377110011421931281792250210439143607),(1456,71939498824640145560551563),(1457,76473450479738445694050464),(1458,1013431976714756297),(1459,9335142504913780195529),(1460,73450877653760793023799442),(1461,1094477526137757862),(1462,1094477526137757735),(1463,4464621029226359300121),(1464,1094477526070108243),(1465,71939646596776408078729384),(1466,1139544862318362829),(1467,21476352065),(1468,1085496717980852429),(1469,9187505488733838868674),(1470,7626800096939443895885715120914528),(1471,589329584920792354225089265858),(1472,9187505488733100589209),(1473,1121502421899804825),(1474,846824436014648203379881992214),(1475,626472622171607640906309058729),(1476,76473302905787504613982402),(1477,1121523865061171353),(1478,1121496924475957398),(1479,626472924366146514227314466984),(1480,1090000867967975594),(1481,9187564047075007725737),(1482,9187573050975391776947),(1483,842273746773524627),(1484,1121529912375042229),(1485,1121523865061089449),(1486,1121523315305275561),(1487,12618117929806504124441),(1488,864788446912536744),(1489,1121520016703463627),(1490,116009685147786),(1491,1135043455740551257),(1492,9187519004481060266153),(1493,1121528812796190873),(1494,999904682137403456),(1495,1121529911972421813),(1497,7261706826296608980219839304622159),(1498,73450729886136926427529384),(1499,71939757254709658328088714),(1500,227052842377241),(1501,9335174029561080512725),(1502,9187564044322335940742),(1503,16242098262),(1504,98967590600794),(1505,123160135016604),(1506,12953305118),(1507,1288079526777315350),(1508,8781708647057862156427),(1509,824258249557745814),(1510,73752739939530917873901651),(1511,8966117537701803843731),(1512,76473450479740094625972418),(1513,1117015867454570701),(1514,344406966280509102086394510590597547024578),(1515,1094477525197996179),(1516,1121528813333258409),(1517,6899901992032109551670),(1518,15704965174),(1519,8781713157803979694219),(1520,8892402629997260775591),(1521,19261644847),(1522,1013428126947156118),(1523,1121530463809028265),(1524,4612122915974116999197),(1525,563003285641371677),(1526,1080977172481187894),(1527,1116992773347090489),(1528,1058448728716075162),(1529,1094503917571096746),(1530,1121530463808905385),(1531,544988887400325145),(1532,21542330410),(1533,4362330138),(1534,8412728729037172129949),(1535,102816485294234),(1536,5050916750347848072114930307317929),(1537,133605831155925),(1538,1094503917571219669),(1539,554655172828305338993608933524),(1540,626470506330030852427186978985),(1541,119311374639250),(1542,69520872399639044158505094),(1543,15973671119),(1544,396364600662286361),(1545,616566986015765833424005963970),(1546,8781695141208057569449),(1547,113812742463647),(1548,8670987650768647307402),(1549,1121529913046163637),(1550,1040428282691272873),(1551,157236269932573),(1552,999912930018713742),(1553,131956429013022),(1554,828762941112573983),(1555,9335142504913780367529),(1556,67103352950434546278785162),(1557,4827785482278861670450123736801302),(1558,1085498367852011693),(1559,24092467238),(1560,463924642386993199),(1561,238055474978858),(1562,292764215704494102),(1563,1135012671227568284),(1564,6899906535768877908119),(1565,873796744135131270),(1566,8966135548799832473746),(1567,69521425950599287017750662),(1568,123159127662688),(1569,71032620078056829302931594),(1570,16175055023),(1571,1040432681274695830),(1572,7637740263871517638790),(1573,71939609680754869359984774),(1574,1139543212648366256),(1575,589329282504820461436558229638),(1576,968376734960574611),(1577,8781690629910171271334),(1578,968361341193633816),(1579,1040455773166624934),(1580,69823878766432928203858114),(1581,1058467972115447947),(1582,15369437304),(1583,3800322043399670800406),(1584,138553498271835),(1585,15033311322),(1586,3210102802481504575510),(1587,1071953480082833547),(1588,132507124990121),(1589,9298240007917839073450),(1590,1071983720074961031),(1591,963870386017198219),(1592,8486511180284925698087),(1593,76473708761184223156928632),(1594,9187564047074940698790),(1595,716156463526002778),(1596,1860017436120891414),(1597,1035947225669755014),(1598,121509860958346),(1599,9335174031210683580598),(1600,1071985919098724522),(1601,113262180835386),(1602,927847083938684992),(1603,1008919579114479680),(1604,131956428636239),(1605,13825450081),(1606,16913121358),(1607,16913399920),(1608,15033409632),(1609,16913268832),(1610,138553498411087),(1611,138554573062223),(1612,138554573062350),(1613,589328374629706489465985630350),(1614,69521499588903459315114023),(1615,16913399887),(1616,1121530462936432811),(1617,47833118335007),(1618,391843407305424927),(1619,3800425643785433899033),(1620,12617969311018801094687),(1621,9187505471138766872729),(1622,138554572021839),(1623,138552290271310),(1624,1080987069697146934),(1625,9187577560622870315190),(1626,5801279234161443803774831741747231),(1627,138554572914812),(1628,138553499009120),(1629,1085496717980573866),(1631,1121530463137374361),(1632,16913006656),(1633,16913268849),(1634,50032141393949),(1635,1008893185533534238),(1636,1080987069696950302),(1637,1080987069697228864),(1638,123158188138560),(1639,131956429291584),(1640,9150422813660022513722),(1641,108202661326189092844003375),(1642,16912728094),(1643,1058470172212813997),(1644,8892199937224012447774),(1645,837701418608730139),(1646,8966171588593846730898),(1647,1116991675178483832),(1648,564559297937638673671957897362),(1649,837768498281513018),(1650,8191142586633432539271),(1651,55012618834602977764950150),(1652,136905372786883),(1653,71939498793112749145948328),(1654,8855364977177434046561),(1655,436899197472727065),(1656,119311374639259),(1657,810742502202261534),(1658,864790096045736000),(1659,58035339234529919429312576),(1660,113262583488576),(1661,824256600088977543),(1662,132506923163821),(1663,9298276039463032791218),(1664,1085464278964977830),(1665,113262583357504),(1666,123159128309824),(1667,864776896872423488),(1668,7084369463005371957271),(1669,7084391984856363483200),(1670,102816283992218),(1671,1116998273120755879),(1672,8523328098446211137671),(1673,9335079424828491849896),(1674,8966189605742276296870),(1675,8486466149785069477952),(1676,8966189605742343676070),(1677,1071958427885191337),(1678,121510397894802),(1679,139104597278893),(1680,1116998272919207993),(1681,16108003425),(1682,138552290541665),(1683,136355548954703),(1684,139104395583661),(1685,9335124487216131694765),(1686,1139539913509036205),(1687,122060287795286),(1688,833262149740863630),(1689,8892330556458291216526),(1690,1013397337601654926),(1691,1080944184179867727),(1692,15973671071),(1693,9003105614084372316335),(1694,9003105604738523480239),(1695,8707921672963121168558),(1696,131947905630287),(1697,131955220553818),(1698,76472860120859546169360536),(1699,131955221282874),(1700,1071984268488867937),(1701,15503966383),(1703,1008908581582118970),(1705,601708380518645410685210747014),(1706,8191142586083341156487),(1709,9187505488733570433170),(1710,7896044219949998620695),(1711,16107962458),(1713,16107962574),(1714,8670987641421523443850),(1715,13825220698),(1716,1982657),(1718,136353267253345),(1719,16175194339),(1720,7932942225441410891910),(1721,123155503783960),(1722,113259899133976),(1724,8781708649256550097071),(1726,16108044400),(1727,15034073178),(1728,10552618574138595016816),(1729,131956429545631),(1730,75264044999740252650447001),(1731,9298172445125053251740),(1732,8781708627814932406441),(1733,1121502421832769696),(1734,76171477315281164759916679),(1735,67404772608979124358602918),(1736,1085496717980590253),(1737,9187577558973266985127),(1738,71939720181063231424790694),(1739,1657391190910009447),(1740,134705611301043),(1741,16241639454),(1742,1139543212648267957),(1743,136905372786861),(1745,15704768542),(1747,9187478466036227449016),(1748,136905573990581),(1749,9003105606937009897652),(1750,1121528814339752105),(1751,1085498367650685097),(1752,8228225256203448934566),(1753,139104932790453),(1754,1134993974026280990),(1755,770141377353998358),(1756,1094503917571219657),(1757,1058472916629209118),(1758,1071984816164249742),(1759,4827783000655795403949193957728398),(1760,9187573052624927580329),(1761,9187573055923462537397),(1762,138549069045790),(1763,12483543070),(1764,71939720343209862184943754),(1765,7896161342680993431751),(1766,9298276039463032750258),(1767,1121522216330772632),(1768,52896666536813259746492494),(1769,1008925627905581208),(1770,128106460790951),(1772,130305752514731),(1773,616567892451844588970341572791),(1774,1121496924677357718),(1775,101167352160406),(1778,130857656164558),(1779,7121276478999942758446),(1780,132507124932784),(1781,9298194954321929101383),(1782,8892402600856377434251),(1783,16174669997),(1785,1094475325906346131),(1786,74962256325246109491724454),(1787,1094498966211584147),(1789,1099011914909589718),(1790,71939794188743396533059756),(1791,8929296117045168758982),(1792,9003105614086855344295),(1793,136904768422069),(1794,932341339932188702),(1795,76171182144862937689718954),(1796,9150675058121249792105),(1798,1139543212849234093),(1799,711654513434615946),(1800,71939498851665591682850984),(1801,1008928926507188254),(1803,132506990764208),(1804,76171477315281164759933111),(1805,9150666047630171045977),(1806,1116998823010697336),(1808,73450729886136926427553966),(1809,133054732320881),(1810,133057014775922),(1811,9150593984536695742522),(1812,124806650757288),(1813,8412557571359201657000),(1814,1026919682631073959),(1815,8412526040113757872262),(1816,13872496542763753201720),(1817,15101190319),(1818,8781650092014221738119),(1819,9187573052623585460403),(1820,4612231007314452684856),(1821,1094477526137757831),(1822,68915671629080378624761991),(1823,869290946692645017),(1824,9334894776143452553246),(1825,101167351849095),(1826,75263934283211826116313222),(1827,8781492450084345192587),(1831,828762948696760467),(1832,1058470170803429546),(1833,8670987630975357599883),(1834,76171182144862937689759914),(1836,1040432681274720431),(1837,69823878640316744065187990),(1838,589328374371474593181169139854),(1839,9187568552321285021865),(1840,8671010152272834715817),(1841,9298280515572252205233),(1842,106115422732318),(1843,138554169868318),(1844,9187564022332707479729),(1845,1094501713648107550),(1846,1013416031379914905),(1847,1013416030842986649),(1848,1040449175559077974),(1849,1022418831984132266),(1850,1121521114201645228),(1851,1094498966815826101),(1853,810742502202212376),(1854,1053941280395296874),(1855,824254950418882710),(1856,1026919682631098536),(1857,292764214899236889),(1858,16912933043),(1859,594258977035212500397350985758),(1860,122609975640142),(1861,8486430115490425069607),(1862,468430992672415782),(1863,128655746097216),(1864,85765866643483),(1865,157240632238111),(1866,16106922043),(1867,131957100331120),(1868,16175186149),(1869,1139547611231748280),(1871,623994324130717167960246534278),(1872,1089970077414260850),(1873,463901001343295510),(1875,409853407164358685),(1876,9150620988537844391975),(1877,11437373169657520111647),(1878,4464621031976145002552),(1879,8781447412438468468878),(1880,1139544311555645621),(1881,391848905400377370),(1882,166037731794982),(1884,1121529364297384163),(1885,16711983320),(1886,837769598330101899),(1887,138555110088899),(1889,1099011913835569335),(1890,1076485117055426698),(1891,123708548309145),(1892,8781442908838773768327),(1893,14362820694),(1894,8486466160789045043374),(1895,1139536062601035915),(1896,626471715551038917278556504230),(1897,133055873933342),(1898,11476148271),(1899,8781582520977380950155),(1900,1121530463808970936),(1901,1121530462734844057),(1902,8892294512816187367510),(1903,9335124487214856773802),(1904,1085496716705767594),(1905,1094498968627724434),(1906,1134987379708313691),(1907,589329282504856493531709431974),(1908,139104396091578),(1909,1139543212849602736),(1911,99516540985494),(1912,35738087579677),(1913,1860019085119840278),(1915,1121528814339956912),(1916,122602056794142),(1917,864793395117514908),(1918,113647329078528383396937784),(1919,1004420375318806606),(1921,76473450488747293545136322),(1922,9335174031210683621558),(1923,15705309280),(1924,139104396075184),(1925,15705071707),(1927,601710798849972047855851192454),(1928,9187442420744721891414),(1929,1071985917487882413),(1930,10133970975),(1931,41210956519377665700893663042682232888),(1932,1139543212647915689),(1933,1139544311555612853),(1934,9335147005214604058805),(1936,23690944577),(1937,12282405030),(1938,8892402629994106716329),(1940,5132048865549338369752181948137666),(1942,75264524651099022461124785),(1943,138555110015096),(1944,15705047104),(1945,1080977173152276544),(1946,9335137998015013798062),(1947,12886425664),(1948,175938773450808),(1949,10551929455767118389273),(1950,139103456207016),(1951,194080715309112),(1952,2064626),(1953,68915671624575129729958038),(1954,16913465464),(1955,8855473044873370263623),(1956,1396214294466838550),(1957,1121529913448792245),(1958,391843957598109727),(1959,4612231005115496538168),(1960,138554572243041),(1961,1090003065044353121),(1962,544983388030165023),(1963,1080917242721591321),(1964,238050106335263),(1965,16913399905),(1968,16242163919),(1969,3210026233591257882650),(1971,75264229273503114548084790),(1972,188022327369750),(1973,122606217601114),(1974,133057014005867),(1975,932341341543014539),(1976,932341341542989959),(1977,4929214864178786508055403566620806),(1978,1135029709966155806),(1979,5132066197314019215469570044534936),(1980,138554170064950),(1981,68915671611059932532818076),(1982,1121528814339891369),(1983,7158165463545855164550),(1984,8781690634856765464745),(1985,12987642871350889218145),(1986,391848905400533017),(1987,8597191663976556691608),(1988,75264635291046463315312792),(1989,2064618),(1991,1085496717980688557),(1992,138554572750945),(1993,8228072111824878878862),(1994,1139547609419391129),(1995,1139536062601035930),(1996,15033909344),(1997,16241918016),(1998,9335174031210079502548),(1999,131957099749488),(2000,76473745663667471444754604),(2001,65289816484909532983795862),(2002,8670811988390866796691),(2003,16107651169),(2004,614091710584585833374241366214),(2005,8966144558197707735208),(2006,1139543212111175857),(2007,138554572914874),(2008,131955221332032),(2011,16913186902),(2012,1103507265045233832),(2013,138554572750960),(2014,10552240255272455757852),(2015,1982698),(2016,9335169524304802873450),(2017,8707921671312779993227),(2018,138553432137806),(2019,139099496489018),(2020,16644915320),(2021,138552291049550),(2022,15705358438),(2023,188572083085343),(2025,71335294353921087464898728),(2026,7158165463548002771082),(2027,842270997188452399),(2028,15705161806),(2030,8412544060560386654376),(2031,594283460808816671519097077902),(2032,16242032718),(2033,134702188167317),(2034,139103590678684),(2035,133052987965608),(2036,15436562534),(2037,138550546104488),(2038,1080949679992332315),(2039,128653062021144),(2041,133605830860978),(2042,2064570),(2043,1080966171660509242),(2044,16644522104),(2045,544971292730974230),(2046,16309305525),(2047,4868347815328519985975822887362648),(2048,67405547493827958780666004),(2049,11207712815),(2050,9334980339584811745358),(2051,8634098644228005576842),(2052,1288152102867239002),(2055,122609976426593),(2056,188030850195478),(2057,1121529912375025817),(2058,963870381855465495),(2059,842273196413247542),(2060,113643491624268673533354039),(2061,15705227350),(2062,70729798318347156907442311),(2063,71032804622058760063746207),(2064,1135020364117450849),(2065,8634040080387332194393),(2067,128657894359136),(2068,16175055034),(2070,16108044385),(2071,9298122867041077305433),(2072,131957099601999),(2073,9150512885652569923662),(2074,9298122867039265316953),(2075,133606032556246),(2076,76171292622639005684916402),(2077,8670811988390934077609),(2078,14899863738),(2079,76473450479738993033724076),(2080,8965959893569615552647),(2081,74962256293718160435437736),(2082,128654941454504),(2083,623995230455957841328267952296),(2084,9150593986187239162008),(2085,1040432681274704047),(2086,1022435325195247754),(2087,76171477315288311585497263),(2088,5132051337498636936644635561001099),(2089,8486466157489234174016),(2090,8781708649256550097035),(2091,74962256325246109626417347),(2092,1062978719843737770),(2093,9187564043225643098295),(2095,9298167937122211668057),(2096,13825949774),(2097,113262180835425),(2098,16107651184),(2099,73450729886136376067539078),(2100,76473745663680668939780263),(2101,1135039061318647905),(2102,1085498367919120553),(2104,72541305106025881935552537),(2105,1094498968694833299),(2106,91813583380522),(2107,1085468127255675049),(2108,76473561160204537420161218),(2109,932356186828955787),(2110,842270998598467723),(2112,1094498968694874259),(2113,122060287959235),(2114,614076899472173896322188918918),(2115,8855279415932480438384),(2116,626466576952150699860255367362),(2117,68917073721254765286408352),(2121,549710061689389224559683682443),(2122,5030631864864080928423537819074694),(2123,569514986882342018429739950214),(2125,133603750527158),(2127,65289816399338940839149714),(2128,76473450493254742402777292),(2130,69520318997307479908802582),(2131,999917878961627271),(2132,292764214429425686),(2133,35737819144217),(2135,131956429406298),(2136,4827785482278861670450123669446678),(2137,1058467422225785007),(2138,292764214429433881),(2140,9187573055923462799541),(2141,1121528811319795872),(2142,614091105937186065674684440776),(2148,1441288232415461441),(2150,2066283055127776673814),(2154,508966138500620344),(2155,2029353540382831665177),(2157,886434587192676242981432901662),(2163,842270991215616027),(2165,56629211357231)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577073 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x168424689a11425 0x1f9c2c08cae90f3 0xe9c3f5859b08fa 0x393c34643a7911e) (w 0x9142b447eb845e 0x319c029488f84a6 0x3ef24d0c997031e 0x2ff424b4a7382b2)) (q (w 0x11342454aff91f2 0xf561ea80869763 0x424a65ec24b1c05 0x10ca6a6c1d515da) (w 0x24342d14d518132 0x39c43f2459d8b3a 0x1fea486c3990742 0x355e1cc83a1074e))) (q (q (w 0x355a6accbf905d5 0x21d40fd4d578a8a 0x2e044a6487583fa 0x24560a789149ac3) (w 0x1fe26b5c47f0131 0x7b43048941183e 0x1c043b6874d0312 0x1fec23e8d849aef)) (q (w 0x24ec1cc83a10fca 0x1b7415e87a50546 0x3b2c47f86971aee 0x62425b87fd0f82) (w 0x1e9247fc74d0eda 0x245435a8ab1057e 0x1f947db87fd0f82 0x23fc1d087fb0732)))) (q (q (q (w 0x6240f6888b0c3e 0x1d363a6876d1d96 0x1d363a6890d0ffd 0x1d346ab8aa52035) (w 0x1db60e689da8e9b 0x2bfa2d2cb810b49 0x136444248ff82aa 0x129a57fc54b121b)) (q (w 0xafc76544a7984e 0x355e28b901a984f 0x200c6bbc9dd2035 0x3b7429a8eeb0e9a) (w 0x1d344018ecb0586 0x24ec486854c9af7 0x15bc2ba85c5100e 0x14d41618edd1af6))) (q (q (w 0x2efc3a688031d96 0x2bfa486cc270f4a 0x2bfa6bdc56f0b8a 0x15d4403893b1aae) (w 0x2efc3a688030ade 0x201a49dcc270f4a 0x2fdc35a4aff97ce 0x226a5dfc7fb0132)) (q (w 0x2bd45a74b4d969a 0x111c2e48b4d177e 0x35dc2c587fd0f82 0x309c3d2874d1006) (w 0x24ec3a6880315fe 0x3b2c161890d0bf2 0x24362f082588f83 0x200c3e0852f2035))))) (q (q (q (q (w 0x1d3676582c70e9a 0xf142a6899d1e05 0x3a6c4b985690366 0x3eda3e0c57509d2) (w 0x199c306474d8e9a 0x12f4030822302ce 0x15c40c4825904ba 0x220c2ec866f0b1e)) (q (w 0x8a46b78ff28447 0x25045a48dc68ae3 0xb9c3d3460d8c32 0x1df44ec87748ccf) (w 0x8044f581a69277 0x1dec0e68bd693b3 0x1dbc2da85b10eee 0x1dee2508c188eef))) (q (q (w 0x11ec557841900fd 0xb0c16386ca80ff 0x35f257fcc8f031e 0x28dc62384a51ca6) (w 0x14ec7cf4b4d95fe 0x1b2a5dfc851169f 0x92c0fd8d1b03c2 0x28dc613cbbf17cf)) (q (w 0x2d365a681cb15fe 0x2c265a687d71611 0x2c265848aff17cd 0x214458481cd1f3d) (w 0x21445a78aff146e 0x41f257fcaff146e 0x2dc05e8687210e 0x40ec6be4b0995fe)))) (q (q (q (w 0x1b2e12586cb0366 0x1c3c5a6c0e905c5 0x9cc0458b09056e 0x1b2c0df8aff04c6) (w 0x309a5a7c2870f66 0x2d3c5f382c7209e 0x2bfc13286cb037e 0x1eca5a7c26b0d97)) (q (w 0x27a464d82b90986 0x3a438788330fae 0x2f9c29d8d7c97cf 0x63c0cd86870066) (w 0x22c58482b7169e 0x2efa584caff15f6 0x1c3a5a7cb09045e 0x338402187b311ea))) (q (q (w 0x2d3c10081fb0622 0x1f5c584822504ce 0x2bfc57d808b1066 0x2e942548a628623) (w 0x72c0e68b6b033a 0x2bfc3658f6d1067 0xc4618881cd1092 0x1b2e05d80c30d0d)) (q (w 0x21263cd82770f01 0x2bfe36f85b90da5 0x1e5a584c2b91ef5 0x20aa07ec81501fa) (w 0x87461a4b4f8b52 0xa1c73182f6977f 0x309e1048c1c97cf 0x3d2670c5cd1c21)))))) (q (q (q (q (q (w 0x382434f40f597a2 0x212c0b387171086 0x18ac20388050902 0x1f6420687290c6a) (w 0xe543f9839b106a 0xee41d5462b90ae 0x39421d5c3df07c2 0x3ca21dcc363039e)) (q (w 0x18d671288370fb6 0x3efa34fcf191e11 0x1a7c71247179636 0xe7416382c31fce) (w 0x388a394cf411f7e 0x3efc5ab88510e2e 0xd7c1a547d99e82 0x1094394831f0b0a))) (q (q (w 0x20dc7df8f410fb2 0x18d47a0434b8fb6 0xd2c24987171f7e 0xe747a082bf1f36) (w 0x7f40d688bc8697 0x3e6a212c1cd0a76 0xd2c7a08d690dd6 0x9dc2f088de8697)) (q (w 0x18d61a5891e8b0b 0x3efc6ce86eb90a2 0x1a7c75047179e82 0x3efc7a0839d058e) (w 0x2732375c7170dd6 0xd2c4138f411e12 0x1b1476947179f7e 0x209c5038fbe8d8b)))) (q (q (q (w 0x1b1423b47298696 0x1b161a588171f7e 0x31f428484a70bcd 0xd2c41386c51fc2) (w 0x1ca41ce8fbf03a2 0x3d4a2f3c6eb1e82 0x209c2f3852f0a72 0x122a2f3cfbf0696)) (q (w 0x189c43086610c56 0xafc7cd462b8c3e 0x1ca67a0839d0d8b 0xb8438b85e70421) (w 0x129c71442118e52 0xe7410889db0586 0xe741638f411f7e 0xb8438b82171e82))) (q (q (w 0x82442842118e52 0xb0c1748ea10c56 0x13e47a0839d058e 0x111c1a588271f7e) (w 0x84439487170dd6 0x1db428b8eb88697 0x3d041ce863510a2 0x8461a582111f7e)) (q (w 0x82410282c31fcd 0x173a1a5c39d1e82 0x39444e98d650702 0x73429d8c1d094a) (w 0xb0c1638fe7084a 0x129e1ce8fbf1e82 0x144c2e285a50509 0x12944088c8120b2))))) (q (q (q (q (w 0x73429d87c5101e 0x1e420f8718850b 0x3a46238bf1202a 0x366c47a81270116) (w 0x11c7b8804f0e5a 0x10943e2880f1492 0xa1430f85f1035a 0x3e6c1748625133e)) (q (w 0x129c1a581b5057e 0xb0c1638fe71a36 0x8442d8853b039a 0xa161ce8f411f7e) (w 0xa142d2c3991fc1 0x16c4253834b102a 0xb1c7f342858422 0x3d041ce82c30697))) (q (q (w 0x1c0c0278366894f 0x3a0c6408e5113a6 0x30740c2876f094a 0x8442d881fb2076) (w 0xa143cc81cd0a76 0x179e1ce8fbf084a 0x42ac0748fa50edd 0x1346cd872d024e)) (q (w 0x79c7f08919008e 0x16c41ce8fbf084a 0x17c414287990422 0x82440a861f0732) (w 0xba410885b10bce 0x3d041ce86c5094e 0x405453a8810850b 0x1dbc1518a650312)))) (q (q (q (w 0xa1432f8d9b00b6 0x8442d88d691f36 0x27f424187f880b7 0x3efc3cc80950bcf) (w 0x18ae10885b10ede 0x96c315894b18c5 0x187c0c489211022 0x1dbc1ce82eb0546)) (q (w 0x16c32f8d691f36 0x6cc0db8c4d102a 0x3efc7a08285094e 0x1e403882110b62) (w 0x90c11b80050016 0x169202dc21d04e6 0xe6448d42378096 0x18ae10885b1046e))) (q (q (w 0x18ac31acc4d1029 0x3d0425381b3036e 0x8b410885b11f7e 0x365a315c05b073a) (w 0x18040c681bd03b2 0x7ac01685d50bfe 0x2342f8888b024e 0x262c30f8681011e)) (q (w 0x205417582a313be 0x6cc0db8819189a 0x1f0c27c81ab0516 0xb612b82730e56) (w 0x3efc7a08799094e 0x197c10885b1054e 0xe746b48f9b050a 0x18ac6cd805b04c6))))))) (q (q (q (q (q (q (w 0x23414484a6811b 0x390c0b5405b80b6 0x23611687c503a2 0x3e6c02d8c251b35) (w 0x23e142865f1ad2 0xdc5c885171469 0x3efc7a0872d1236 0x23c72182110b62)) (q (w 0x3efc1ce822d011a 0x23602d82110b62 0x146002800b00a1 0x2d52047c2750e71) (w 0x1461428051011a 0x35ac4a5866d1abd 0x1e647c285e6837b 0x9640c48811037a))) (q (q (w 0x9dc173861f1242 0x3e6c32f8fbf1032 0x35a4046876f043a 0x14410885b1050a) (w 0x11dc1a441bd873a 0x120c4fe83ff1b4e 0x35ac23b805483b3 0x7643fc8f850f32)) (q (w 0x2c03c8071037a 0x3e6c1428fbf000a 0x1dbc02d821d1ad2 0x14410885b1011a) (w 0x2052028c08d16aa 0x439c09340558d3e 0x16e174861f0be2 0x3e6c142865f073a)))) (q (q (q (w 0x2366cd80511ad2 0x3d047df869f094d 0x3f5c11b895a837b 0x14404681bd102a) (w 0x16c41ce8d691f36 0x146142865f0422 0x11da02ac39900a9 0x3efc02a8fe1121e)) (q (w 0x8442d884a7023e 0x24c458840559e82 0x30d430f855b011b 0x136c10c41d99562) (w 0x3efc34f8f40846f 0x18f4017835c8ab7 0x175c1be83931ab2 0xa142ad8216805f))) (q (q (w 0x264a1aecd69094e 0x334a1c9c8ef202a 0xe4a2adc189185e 0x3a0c3cc84a70536) (w 0x35a47cd80551b36 0x1dbc142865f0312 0x9721c9c2110b62 0x175604884a784ea)) (q (w 0x62412f85591d19 0xff45f280988ab3 0x22c80a85d78842 0x13642ea87990ab2) (w 0x3e6c02a8d9b0726 0xa1432f81891ad2 0xe4e10885b10ede 0x405404885d70f31))))) (q (q (q (q (w 0x1546cd82850116 0x4a410885b10ede 0x366c1c986191282 0x136c31a439380aa) (w 0x11c440c455989b2 0x3e6c142865f0726 0x8442d8876f1ad2 0x1fe480a81d88727)) (q (w 0xe3404c8e890f32 0x14414283951fc2 0x14dc3b78f9b1b36 0x12247df83931022) (w 0x8442d88d6900aa 0x3f841d3838c83b3 0x3efc29b839900a2 0x202c1c988110a8a))) (q (q (w 0x76610885b103b2 0x3d040ec8f091029 0xd7410885b11f7e 0xa14875865e83b3) (w 0x16c43b78d691f36 0x14e459a435d8422 0x16c41ae8810871b 0xb1c5e0435d8422)) (q (w 0x187c31f802e8727 0x19c44c2402f85d6 0x3f8419e88db202a 0x187c4908931005e) (w 0x1f0c7df84f905d6 0x1dbc02a8d9b0e56 0x6f440a81d90642 0x35a47cd82110b62)))) (q (q (q (w 0xd7425b82850cbe 0x3e543aa834a805f 0x1e647a0839d085a 0xbc13b881904ea) (w 0x16c43b78d691f36 0x2054631835d0422 0xbe10885b1037a 0x6f67df8b1b0b49)) (q (w 0x203c2528f151025 0x35a47cd80551b36 0x16c4017839d058e 0x76a0eccf410422) (w 0xe740ec85170a5e 0x7666b48fbf1e82 0x16c40ec81bd1029 0x76440a8c630422))) (q (q (w 0x9ba0dec2110b62 0x38aa0ecc195005a 0x3d0439681d9058e 0x23d4045880f054e) (w 0x35a47cd805b045a 0xe747df82850cbe 0x6f43cc80551b36 0x76601782110b62)) (q (w 0x253c23d85370ea1 0x76400183951016 0x23d404580930ff2 0x3efc1bc805b045a) (w 0xe7401782110b62 0x1546cd81bd0f32 0xa1432f8d691f36 0x45c0168e5a83b3)))))) (q (q (q (q (q (w 0x2e4482a851f094a 0xa9c7a081d106c6 0x197c10885b1101e 0x1e641ce802f050a) (w 0x3e6c02a8d9b037a 0xb67df85391ad2 0x65c5cb8d110e59 0x8b40ca872c83b7)) (q (w 0xa161458b8d04de 0xa147158ddd1e85 0x92c7a14285901e 0x2dbc40881db1cb6) (w 0xb1c40782851032 0x3a2440587f90812 0x3efc7a084771636 0xbc02882110b62))) (q (q (w 0x3e6c0de8799073a 0x7647f0802d1ad2 0x3e6c02a8d9b1e2a 0x1a7c1c9402d9ad2) (w 0xb440a839d0586 0x3d047df82110b62 0xbe04f8c64805b 0x14620c8edb018d)) (q (w 0x340402ac2050e65 0x35e20dec22520ee 0x8bc01641d98a76 0x8461b4838683b7) (w 0x1ffc4108cef0d7d 0x31d2112c8110e16 0x217441242858a62 0xd2e1ca8f06867b)))) (q (q (q (w 0x1c12028c0510b41 0x287c385435d9b6a 0x26424080c6873b 0x17340e88c6a894b) (w 0x26641468dce8b4b 0x175e0e690588bab 0x179e15c818f1fb9 0xafc32f812b1925)) (q (w 0x9ac15d85e70257 0x60448545ff83b6 0x17fc15f82bb02f6 0x17341058de88bff) (w 0x207c45b8de71a46 0x3382300c5ff02fe 0x379a315c28305de 0xa0c13e898d116e))) (q (q (w 0x18d65a7882284fb 0x180431582bb04f9 0x303c03e427d8bfe 0xa0c6c745ff8b9a) (w 0x75a300c207031e 0x319c0fd8d8f1156 0x1734103818f0506 0x33ac1778fdc8c57)) (q (w 0x18ac7f282ef8b9a 0x9f416882d3059a 0x28a423a8d8e8c57 0xbbc103818f0506) (w 0x12cc16885c5059a 0x3bfa177c62b04fa 0x9145e5462b8906 0x19c62d6878a8c7b))))) (q (q (q (q (w 0xbbe13e82ef1fe9 0x19d2340c27d1f31 0x572090c4c10242 0x3f72362cadf01ae) (w 0x1bae2c5828718ba 0x1c5e0d687590471 0x409a394c4851881 0x22dc3404751916e)) (q (w 0x383a340c2ef0cbe 0x1d5629f893d1c8e 0x22c17388670e25 0x2dac51b82731cea) (w 0x6bc1258e808edb 0x13147a58e288fb3 0x370a262ce75032e 0x2541ef47db8502))) (q (q (w 0x173a402c4090fff 0x1bc0a14813890a 0x50e027848511fa 0x168a40fc2bf17cd) (w 0xbbc2e748239426 0x31ea413c5411c66 0x2a9447b43ed87da 0x33ac0c78d94906b)) (q (w 0x209e41388349087 0x20d637b8d5d1325 0x376a10ac21505ed 0x1fcc3fb857520f2) (w 0x16dc3f785b30b5a 0xa1c4cc87870f7a 0x40f445b87e90a2a 0x20b22dbc8270cbe)))) (q (q (q (w 0x39123f9c7e902a2 0x230448b482782a2 0x14cc74c8aad092e 0x212e1668cae905b) (w 0x215e2db847d0fce 0x16dc340847d1f95 0x219e2db85cd1c1a 0x32d416e8b3f2009)) (q (w 0x2414737865f02ae 0x215c43387270c02 0x1ef423f86ff0a8a 0x11f423d87e50f0e) (w 0x1c9a300c5b70d02 0x1804106820f1096 0x16dc340847d0fce 0x197c45b8f988c03))) (q (q (w 0x16dc30083a705de 0x115a2dbc2bf05df 0x22dc415827d08ee 0x197c45b87e90cbe) (w 0x38ba22bc2ef0b6e 0x63c0cd85b78572 0x180615d81db04d6 0x1454143899908ae)) (q (w 0x180222bc2ef04fa 0x1454300c2871332 0x212e22b83a705de 0x215e22b83a70a29) (w 0x219e22b83a70b9d 0xbba45bc1db0711 0xafc2c348c183b6 0x22c3f9853d0572)))))))) (q (q (q (q (q (q (q (w 0x122443388c104da 0x207c143884b0cbe 0x215c45b818508ae 0x11dc4f6486785de) (w 0x209c3f989c100de 0x9b44a1808b0832 0x219c1178e3b0576 0x19fc0a888b7030a)) (q (w 0x197c42b8287103e 0x115c24483a71096 0x16a43f7445785de 0x14cc29787ef8fee) (w 0x9f23f9c4570522 0x250c3f985cf0922 0xaec45b881f050e 0x397c2db47f385de))) (q (q (w 0x22dc15d8e3d0fe6 0x115c17782871332 0x1c9a3f9c5150b6f 0xbbc13e847d0572) (w 0xbbc516827c9097 0x2654325427d8fe6 0x212a325c5cd041e 0x8bc22b864b0576)) (q (w 0x16dc28a82ef04fa 0x14cc3368fd884fb 0x23d437f42ef8b9e 0x9c0128a3688af) (w 0x192e00f90408b6f 0x22823f9c1dd15f5 0x38a44a8484b8816 0x28ec0ee87d910af)))) (q (q (q (w 0x219e12581af045e 0x187c2f8812719a9 0xc1c53148b79e72 0x1ab2460c16b02de) (w 0x187c17387b71432 0x236e2fa85f11106 0x1cc3f98ec514c5 0x9c2477c00b15f6)) (q (w 0x219e117826d10ce 0xddc34a84cd20cd 0x14477827110ce 0xa8c3d148ef845e) (w 0x133432f84a908ee 0x6142e7827d0d2a 0x8bc138826d04e6 0x242e2878fde91ef))) (q (q (w 0x36342cc83fd1dc5 0x1c2db88ef058e 0x6bc2b3824f096a 0x173c117827104da) (w 0x246e1638c8c9233 0x24648338e2f0a7a 0x12d413881af0b9e 0x9b447b8567049e)) (q (w 0x246c7174919845e 0x93c48c819b0a82 0x6bc47b8567096a 0x173c117827104da) (w 0x246613988b691ef 0x246c2a0853d157a 0xb145a080e902ee 0x9f40be82c7045e))))) (q (q (q (q (w 0x2f406085fa9237 0xb145a0891b0212 0x8bc13e817d058e 0x38040d2491b91de) (w 0x94c79184751a76 0x12545b4491f82f2 0x14f47ec4951845e 0x23024cac5cf13fa)) (q (w 0x17ea4a8ca3b12a2 0x3044ca89510212 0x23dc477822f017a 0x115c3d145fb8b9e) (w 0x3b8c254847708af 0x23dc04588ef04fa 0x254611785cf0bf6 0x18c625484770c61))) (q (q (w 0x12d42e290511215 0x18c4531856707e6 0x41401d803305be 0xbbc48d808b04fa) (w 0x8bc2e7891f0bf6 0x23dc4a882b301d2 0x1c8c261861c8c63 0x23bc13e80e90c62)) (q (w 0x17ec47b808b0b9e 0x31c1f983868987 0x18c405a8ee28c63 0x72c254854314c6) (w 0x230401a803d152e 0x23dc47784c31476 0x8bc2e785fb05de 0xbbc29e845685df)))) (q (q (q (w 0x173c47b808b04fa 0x2dc45cf42ef8bf6 0x102c49888a108af 0xa2c17287f50c3e) (w 0x1c9c37f86b30fca 0x130e139827d0f46 0x130c29c853d19b9 0x92c71d88ef045e)) (q (w 0xbbc71d80b10186 0x23dc2e7891b0bf6 0x14d42748dae85df 0xa441cb82128987) (w 0x17ee104810c8427 0x9aa318c4070915 0x654145872783b6 0x23de10e85848fcb))) (q (q (w 0xf72485c2c31f15 0x1ec2400c8012046 0x246e159865f1fae 0x246c48fc2bf1f15) (w 0x42405e80149237 0x187c2f881250e1a 0x28dc0458afb05ce 0x28ec0748273035e)) (q (w 0x264c38649519f7e 0x22c57d80150212 0x38ec5b5826d030a 0xb1c3d88e7d12a2) (w 0x246c51d8f8b057e 0x1c364858fbf0cbe 0x39f448dc2c71f15 0x242c7df8b6b031e)))))) (q (q (q (q (q (w 0x41447c549518e1a 0x26567df8109020a 0x41c25487551ce5 0x1d567df83770206) (w 0x34c40fc81e11cf9 0x1d5400a864b0336 0x3efc1598951132a 0x1d56386890b105e)) (q (w 0x24c476183a31001 0xb9c450861f0ade 0x2143d8884d2046 0x1f64141828b0512) (w 0x72c4198e7d04e6 0x219c51d808b037e 0x20bc7df870d0eaa 0x752042c90b0fa6))) (q (q (w 0x5bc0ce8afb0fe6 0x3efc5d28a630952 0x12bc7678f8a83ab 0x3a02386c19703aa) (w 0x1c342b38e77096a 0x9b40ee8b6b032e 0x3b8a386cfbf1c76 0x2324381475591ba)) (q (w 0x197c38684a90eaa 0x6e415981cb006a 0x22c0c280850b6a 0x2dac13681d50016) (w 0x1e9a0eacfbf1c76 0x3e2c38182bf11ea 0x22c0ea8a3b12b6 0x16d47df8e3b04da)))) (q (q (q (w 0xb8c3d341d5810a 0x3e2c15f870d8e06 0x1eda3aac0e912b6 0x1e9414588db08ae) (w 0x187c1738cf50d5a 0x4942fa85f10c9a 0x2e142c8445784e6 0x188c20589311106)) (q (w 0xa2c17387130c3e 0x1a8c67987010df2 0x9cc15f82c708ae 0xb9c81c87b88fb3) (w 0x1b2453085f10c3e 0x3efc3ec8e671012 0x75413980850b52 0x1d5406180b1017a))) (q (q (w 0x3efc51d824b01d2 0x75413980850b6a 0x12cc42740b18116 0x1fce47785ce8fb3) (w 0x16d4381898b0f4d 0x7540458273010a 0x215c740482f857e 0x1e9c42588189067)) (q (w 0xafc2b787f9125e 0x102c432861e9097 0x24bc3d3881905ce 0x3b0c1d1884f8ff2) (w 0xafc41780c11096 0x22c13980850b6a 0x77441982890516 0x7547df80b10496))))) (q (q (q (q (w 0x92c1c940b19f16 0x28dc0d780850b6a 0x3e2c7df80b103aa 0x2c6151865e810b) (w 0x260a0eac56f1141 0x10444574085810a 0x104629a8dec8727 0x1592417c483179d)) (q (w 0x121447e48578aea 0x22be29b8d1890cb 0x2f22464c5ff1bf5 0x14fc60a48db8a72) (w 0x23f68418c2891bb 0x41e24a8c4af206d 0x1451149958636 0x255600189549333))) (q (q (w 0x175a345c52f0d15 0x11f425249c183ca 0x20b623e882c894b 0x2dfa4e6ce991411) (w 0xa0c82349df88b2 0x282618990bc940f 0x3022471c53511c5 0x5ec55f4a2382f6)) (q (w 0x28b618d8b869453 0x26420c1c1831935 0xa4407a407980f2 0x18e17f806281eb) (w 0x9bc2698a2b1735 0x65c268853d0516 0x14ec0fe499189ca 0x941f64a35839a)))) (q (q (q (w 0x236e24288da87db 0x2652018c58b0061 0x12142524995861e 0xc6e18d8a08894b) (w 0x42824c8ca451321 0x3aec6504a098a5e 0xc3e1878a2c948b 0x2e3a03cc07100f1)) (q (w 0x2ec39e4a2d8502 0x1cf60218b608177 0x1f024d0c2071341 0x3a8c32f47c182f6) (w 0x29866cf88549493 0xa3e14a828f000d 0x286453ac56f0ad1 0x3efc40086c10746))) (q (q (w 0x3b22360c84d07b2 0x3552400c541009a 0x275c31a484d8156 0x1ecc26d8bac955b) (w 0x33dc3db82090b26 0x24c4314868905ce 0x173a55fc3dd0ca6 0x3b8a59ac9691d8a)) (q (w 0x22847984b3f8d2a 0x2afc1d185690ade 0x3f242058b3f03fe 0xf640658023125e) (w 0x72c59a8d210586 0x2147df82b7058e 0x5140458f8b057e 0x352c254856c957f))))))) (q (q (q (q (q (q (w 0x3efc0a28abf00e6 0xf7404a8776957f 0x2147df85690746 0x15aa3bbcfc90816) (w 0x1ddc0b5816f060e 0x228430f856f1262 0x3f242058f3105ce 0xadc0e58fbf125e)) (q (w 0x3e2c15f80851a42 0x3efc59a8abf0092 0xadc0e58f8b058e 0x10e44bb88108ad7) (w 0x122c19083231afa 0x19845888805072a 0xb9c30f86271262 0x24bc798840904ea))) (q (q (w 0x2f744198f071fb2 0xafc2b5847f090a 0x3efc16182b7058e 0xd622b5cf8b010a) (w 0x18421acc47f090a 0x96c11e83c300ba 0x25413c89c701a6 0x194c30d85ed0816)) (q (w 0x20ca308c9310d12 0x13542be81ff036a 0x20fc2b48049033e 0x1dde7c58fbf002a) (w 0x128c0da857d1f55 0x135c26a80490ad2 0x203c408895b033e 0x3f6419187770b6a)))) (q (q (q (w 0xf7419083a3182e 0x3f24205861107be 0x16f42aa81bf166a 0x2cfc08482a71f16) (w 0x2547df83d9020e 0x523bbc08517ba 0x1243aa80158b6a 0x248412e81850402)) (q (w 0x3cc413a82e70c3e 0x2f7404a8777057e 0x41c4978b3f06b2 0x2147df856b0212) (w 0x295a1acc3d91f16 0x15ae2ba85691816 0x188c49888830d82 0x9d41738e7d0c3e))) (q (q (w 0xafc79882c70586 0x2541ec8f8b1f7e 0x16d4497808517ba 0x2bdc42746c1820e) (w 0x9d47c58fbf1096 0x2145ee892f1e62 0xb1c16180070ad6 0x1b04407895b057e)) (q (w 0xf647c58fbf020e 0x24bc0428bdd012a 0x19411d87ca8ad7 0x34c12e90110036) (w 0x24c42f583df07ba 0x188c0b284091242 0xb9c7c28f070c3e 0x3534798847f04ea))))) (q (q (q (q (w 0xadc01581c5057e 0x2f7404a856b168e 0x3efc2aa8085125e 0xd6415383d91f16) (w 0x406426c8d4880cb 0x9dc17386231106 0x3cc40fb81f31e0e 0x2a240a28965029e)) (q (w 0x3f240428bdd027e 0x3e2c0df81cb166a 0x256a09fc0651f7e 0x4fa0b2c107002a) (w 0x2ac00a413f8566 0x72c09f80a518ee 0x27ac822401580ca 0xb1c1618b3f0092))) (q (q (w 0xadc084810702ca 0xacc052cf8b1f7e 0x7161049030827f 0x3b8c251813f1f2e) (w 0x254c7c580050092 0x3f6423f8f071f7e 0xf640528015090a 0x13642a88d7c827f)) (q (w 0x188c4419019072a 0x12a20f9c27705ce 0x32ac74d81f789ca 0x7140f98fc912d2) (w 0x5947cb82bf1e62 0x254c7838fd9027e 0x542e6847f090a 0x3efc05281bf0396)))) (q (q (q (w 0x2f7403283d91f16 0x2bdc1ee4015810a 0x187c45089310ade 0x3f241748277080e) (w 0x35c06a8f07129a 0x5140a0808b029e 0xacc15f8aed1e62 0x2f747c58fbf058e)) (q (w 0x19400a8d6b010a 0x35e5fc89d4814b 0x10046058a751141 0xd2a09fcfc91f7e) (w 0x35bc6be813f022a 0x9cc14d81b709aa 0x12c0108b0f1fb2 0x3cc46b582c9025a))) (q (q (w 0x66403280ab057e 0xf640838ee30952 0x242c7df8953000e 0x5947c582c7002a) (w 0x45605282b70212 0x66408a8ae30051 0x254c77180070952 0x242c6b583d91f7e)) (q (w 0x3e2c1638107002a 0xadc08481650156 0x564c18065014a 0x624032c4db1379) (w 0x4567e78ca8814b 0x1f12096c4071119 0x247c4c1413f9e16 0xb1c1618e28838b)))))) (q (q (q (q (q (w 0x25a42ba8a5703e7 0x3f244c18f8b1f7e 0x57c073423b8802 0xd2e02d865e8567) (w 0x21438981150ef9 0x45611d83a3002a 0x3cc21acc4e503e5 0xf74329862905ce)) (q (w 0x9cc0f9829b0d2e 0x25a425483591d36 0x3efc1d1823b022a 0x541ec8f8b010a) (w 0x264a08ac983038a 0x23c47e4423b9d52 0x4567c58fbf022a 0x1bd22b5c94505d5))) (q (q (w 0x240c31845eb93c2 0x1be438282e70d83 0xcb625c832c8eab 0x9dc00a8b031b45) (w 0x714798808517ba 0x9dc7b14015822a 0x72c0c88168822b 0x34a40fe81ff1066)) (q (w 0x14cc5ea47778a6a 0x21413b8bdc8f97 0x100426583f69097 0x15a42b785910b9e) (w 0x213e1cc8fd88997 0x2bd46be85cf0a7a 0x3f62446c4830952 0x22343a64903872a)))) (q (q (q (w 0x221248fc085002a 0xdac2f249e189b6 0x103c20680a10602 0x3c1c03084c1063e) (w 0x237c25583210672 0x28cc1fe8a6b04ba 0x188c200892110c2 0x62417388a10c3e)) (q (w 0x35f462287cb0cbe 0x15ec00b80bf13c2 0x162c7df89531f16 0x1d342418bdd1096) (w 0x3f346d18085002a 0x5ac0b282b6802f 0x6240458c7880c3 0xb9c32f81450c3e))) (q (q (w 0x42415b81cb006a 0x212c7e6801700c2 0x543a6848317ba 0x5e4c18da3010a) (w 0x5140c283f309a5 0xadc0dc803503d2 0x100450d80610212 0x188c44588830b22)) (q (w 0x221417584d90c3e 0xec400b8d4b0cbe 0x159c2b6856f060e 0x260c6d18483123e) (w 0x21400a874d15e2 0x1b7a00bc84b1f7e 0x303a030c6e70b6a 0x136c6be40a18a82))))) (q (q (q (q (w 0x15bc7e687770b1e 0x128c2b38b3d08d2 0x21400a874d1f16 0xdae00289831f7e) (w 0x260c206c2bf1e61 0x5e00b84a39f16 0x14f4255c84f1af9 0x7cc0d784d51ade)) (q (w 0x3a6c1f284a91306 0x23c4254835912e6 0x5c4c18fc912d2 0x21400a874d1f16) (w 0x62430140179f7e 0x212c2558af51f9a 0x6e415f8f3117ba 0x3e2c4c180850cbe))) (q (q (w 0x35bc20c85208957 0x3f244b4857514ae 0x347ec85cf0956 0x21400a874d12a6) (w 0x3e2c16382c31f7e 0x62445444ab9306 0xf42558a011f9a 0x543a681b915da)) (q (w 0x3cc4163808517ba 0x197c7c58983057e 0x260c00b80e9056e 0x260c00b80e9168e) (w 0x42ac49744ab9f16 0x120c04c8da30a43 0x543a684ab08f6 0xafc798808517ba)))) (q (q (q (w 0x15a2255cf8b1306 0x13841f7854d0b8a 0x17962e689770412 0x3f242548d7b0acd) (w 0xe546be87c10bca 0xadc41982bf1e62 0xb1c16180e90956 0x11ec78385cd1f7e)) (q (w 0x3c43e284811fb2 0x543a684831b46 0x260c1648061010a 0x3e82030c0171f16) (w 0x9d47e4892f0842 0x543a68fbf04ee 0xb0c163808517ba 0x3e2c4c182bf1e62))) (q (q (w 0x11d469e406180c2 0x212c20088a10ade 0x72c0308b351f92 0x12ac00b80e9056e) (w 0xafc7988fbf058e 0xdaa2f2cf8b1306 0x188c44190a703ea 0x2cd47e4884b05ce)) (q (w 0x5c07482b70396 0xafc79882c70956 0x17948418f8b1306 0x21400a874d1f7e) (w 0x132c25441f580c2 0x7d40b583b10ada 0x188c44185e52106 0x2cd47e4884b05ce))))))))) (q (q (q (q (q (q (q (q (w 0x12ac15b81cb00c2 0x260c16382bf1e62 0x21400a874d1f16 0x5e00b80e91f7e) (w 0x1452030c39704f9 0x336478441f58d02 0x5443818dc5059a 0x7d40a88da303ea)) (q (w 0x7d40a8827d0796 0x55c53986dc86d7 0x197a255cc1f08f6 0x6142f38afb1b6e) (w 0x9b413580c70116 0xaec1178a0715aa 0xb47c58ff51bca 0x5440ac827d06f2))) (q (q (w 0x145423d85cd06d6 0x114432d44cb83ea 0xb447e9445188a6 0x145c33682cd0d3e) (w 0x172a229c7fd1006 0x12d4259883700fa 0x3f041668c728967 0xe6427c85cd10a6)) (q (w 0x179628a84cb04fa 0x21422f3c39904f9 0x1b0c37488030246 0x55c0ac82f3102a) (w 0x145423d84cb06d6 0x48e2f385e503ea 0x3c2434f820d1f55 0xd6c53488888c07)))) (q (q (q (w 0xe8c44183211082 0x2c542fa8c111632 0x1b0c255840b0126 0x55c0ac88151fda) (w 0x12ac16686028957 0x17942f3812308a6 0x24ac23d836b04fa 0x145426581f5091e)) (q (w 0x21411789828247 0x48c7df8123010b 0x1c2c46589888247 0xdae38087130e1e) (w 0x153c2a985cd1b0d 0x8340f282d1059e 0x3faa0fac12303ea 0x7d44828ff50572))) (q (q (w 0x40fc37144538246 0x2f0415f8e2903ce 0x23ac4828453059a 0x320fac12303ea) (w 0x3faa229cc431bca 0x85439344ab857e 0xaec25582831442 0x48e0fa81230572)) (q (w 0x336a10ac5cd08a5 0xe6483242839d22 0x9f409181f508a7 0x48c14387168247) (w 0x3a6c53f41f582f2 0x12ae091828709ca 0x7d2265c6eb0245 0xb4426541f58956))))) (q (q (q (q (w 0x75c0fc85428a2b 0xc72185cf132a 0x11d402888771bb6 0x9bc11c80710aea) (w 0x317413e83790712 0x12ac0a882870b16 0x48c16882cd0996 0x179c030882483f3)) (q (w 0x1c3c7f6812680c3 0x179c7dd423982a2 0x154e091881f0713 0x18244a083990471) (w 0x197c0c2815703da 0xa1c1c48727033a 0x8e613e85530246 0x179615d82b90995))) (q (q (w 0x9b424887f3104d 0x76c2c381b11736 0xaec15c85e51c7a 0x154c1c487270472) (w 0x48c143858b18ba 0x20d42d98e248473 0x61432f81510cfe 0x6c45cd90690832)) (q (w 0xb3416884cb031e 0x8e415f82f703f2 0x9f41bc8123050e 0x7d4516851483f3) (w 0x8e40fc82bf0246 0xb4425584ca83eb 0x8e40fa82cd057e 0x1804091406180c2)))) (q (q (q (w 0x19b4030412b8256 0x7d4095875083eb 0x28ac6ff41f58d02 0x3cb4298905b0fb6) (w 0x9f41bc826d160a 0x83c2658123050e 0x11720fcc061041a 0xa1c2c5820d041e)) (q (w 0x132a106c0610246 0x37bc32f42398e0e 0x9b21c4c06103ea 0x91422ec2530d8a) (w 0x82c17b829105ba 0xa1c09581f50cbe 0x12461c480610246 0x124416589a10995))) (q (q (w 0x14d413e83791c86 0xa1c03081f50cbe 0x1172248c3890246 0x265c74082450596) (w 0x31741c4849103fa 0x82c17b85350b16 0xa1c03081f50cbe 0x14ac2a743898246)) (q (w 0x30421983190cda 0x94c13684e715be 0x27a47408245197a 0x1a042c58c5d03fa) (w 0x5244e1814d0a6a 0x197c10582f70712 0xa1c148812b03ea 0x8e222ec0610246)))))) (q (q (q (q (q (w 0x4c41368239848a 0xe240a489c308ba 0x197c29a820b05ee 0xa44143812b03ea) (w 0x8e2095c12300c2 0x4c6030820b0a6a 0x4c4136807f018d 0x2684029800f0016)) (q (w 0x3bdc17b904b02a2 0x9f41bc85350416 0x390c095867f00c2 0x132a03fc123050e) (w 0x42ec17b81e11cd2 0x4c60308123050e 0x3cb40fc8ce916bd 0xa1c2c58c5d160a))) (q (q (w 0x184105812b0246 0x8340ed88588293 0x18409182910292 0x18403f89b88293) (w 0xc8c4ba41f583ba 0x1841488e8483f3 0x23bc2a8420d8246 0x32f457c882705ba)) (q (w 0x55c030829111c2 0x8c0a4812b0262 0xa1c106826d04d6 0x19b40eb41578246) (w 0x7f443b80510016 0x132c29a807f04a6 0x55c2748bbd0bca 0x4ac098815100c2)))) (q (q (q (w 0x9b413580230292 0x1460918287041a 0x1440bb81f51579 0x1840a4820d0ba2) (w 0x385a028c123050e 0x3b5a030c1e503c2 0x49c384407f8a82 0xd9401f80e90562)) (q (w 0xdf417e8000807f 0x640c688d50bfa 0x49c02f82a302c2 0x17c4445863f0252) (w 0x120c23d8e128033 0x48e4e9842480bf 0x339c0f182450e65 0x64c0e789d312d6))) (q (q (w 0x11a45ad816d033a 0x12841d883ef0ace 0x12042e68de506b6 0x48c6b2412b88ea) (w 0x85427088dc8247 0x3af46e641319b22 0x70c4e08d2d0ef6 0x128409882152086)) (q (w 0x55e29680c88293 0x5864e98e5503f9 0x14642a784270a95 0x6b4086418d9902) (w 0x13840fac8af03af 0x1204064851b042a 0x3fd2106c5cd0632 0x27941b382398b4a))))) (q (q (q (q (w 0xc642408b39041a 0x77c11c8c18841b 0x12040648b390a5a 0x3fd211cc5cd0632) (w 0x9f65498b39045e 0x1dba143c5ab0efd 0x1dfa158c6b70122 0xac42d586c90122)) (q (w 0xd2406283fa86cb 0x2641578c190006 0x85413e8c3d0246 0x83403c82390a36) (w 0x120c24085cd0192 0x300c18c831508f6 0x2ce47c583ad1526 0x312c0958f8a80f3))) (q (q (w 0x173456d858907de 0x24a2095c22f00f2 0x64c46e81b5130e 0x8e62e68f72841b) (w 0x1ccc2708be109a1 0x9f62e682c70a46 0x313a1c4c9031af9 0x8e410a831f0246)) (q (w 0x1e424085cd1a56 0xfea213c22f0962 0xc7c2b083370e86 0x12c42ff85cd15ce) (w 0x1246240838888bb 0x1244595827d063d 0x4ac2588079084e 0xc1c181811a8257)))) (q (q (q (w 0x1e423d812b061a 0x120c119822f018a 0x4ae2ca83fa8237 0xc1c181845908ea) (w 0x4ac2b2427d8b9a 0xf8c2b085a08257 0x133c15d829d0256 0x12c45d487330b9a)) (q (w 0x120c119822f018a 0xfbc42b8f8a884f 0x9f418f8239084e 0x1734062811b165a) (w 0x8bc25880790906 0x3f8c4d6411b8466 0x2e2c46c83f5161a 0x11ec2418459099e))) (q (q (w 0x12c45d484210b9a 0x2c347f182b28473 0x165c67687330576 0x120c24085650472) (w 0x1ccc6cf84210466 0x11ec08d84b11752 0x2c3403589ac8473 0xc1c1f888d90576)) (q (w 0x2ea421087330472 0x46c25880790906 0xb1c56d423988f6 0x1ac0af8d0f2002) (w 0x120c586846f0576 0x1ccc23d809900f2 0x23641638ebe84fb 0x46c258873304fa))))))) (q (q (q (q (q (q (w 0x46c04c820d0472 0x307208dc47b0b9a 0x2742106c8dd036a 0x834399827d1b3e) (w 0x1fa425880990396 0x11ec08d872f0902 0x2ac43d442398466 0x4942f8861f0576)) (q (w 0x12c43998b0d131e 0x1ae404882330e5e 0x1c1411787710472 0x9f623d84830236) (w 0x2ea4414827914c9 0x8e435c809104fa 0x120c08d87050ee2 0x46e117821d08f6))) (q (q (w 0x186411cc94111d1 0x135c0c280911e92 0xb14368427d8b9a 0x9f43b785dd183e) (w 0x173426b8185045e 0xb1460f86a084fb 0x1ccc13e86b70bba 0x135c0c284b10332)) (q (w 0x26432f85cd0686 0x17c23d811b08d2 0x273c0e3877a8237 0x34341638f8b0b9a) (w 0x133c26b81b11c5a 0x173408d856d07de 0x7b208dc4b10902 0x25a47fa427d91ca)))) (q (q (q (w 0x26415242b38236 0x109e028893d04da 0x5c0a4851f1a7d 0x6c471682b31b9a) (w 0x15b41f784cf09ae 0x46c25884810b9a 0x25ac28f8ff48567 0x9847bf80850392)) (q (w 0x65c39983070342 0xec411a84d70962 0x173408d82b307de 0x99c82b845c8393) (w 0x1494293851f1bea 0x11760bb84b10b9a 0x11740ee896b0109 0xfd4137445d8aea))) (q (q (w 0x173426884d70b2e 0xfa426485a288d3 0xfa409584ce87d3 0x1734234826704c2) (w 0xfd426b412b8aca 0x1ccc5a1819704de 0x1734095858908ba 0x159415984b100f2)) (q (w 0x14c6de412b8392 0x1ccc4c18ed11bfa 0x37d21f4c4d12136 0xfa40bb8527164a) (w 0x426c5a2831f0aea 0x1e424184810b9a 0x30f400580050962 0x1594159811b0256))))) (q (q (q (q (w 0x1dec4c143e98392 0x11760bb819303a6 0x11743998ae50345 0x12c424085cd07d2) (w 0x30f400580050906 0xacc08d81c90256 0x68e0e1877a8257 0x46e08d812b1fe9)) (q (w 0x21d2095c39520c9 0x7262e682150386 0xace7f19073010d 0xfa6240847b1931) (w 0x306222ece931585 0x16220b0c5cd02c2 0x420453e88c10fca 0x2dec19c835488d3))) (q (q (w 0x13a403c8009063e 0x634064851b042a 0x12041f485cd1bca 0x1a940c490d688df) (w 0x124638e86690c3a 0x12ae1d882330ad9 0x15c3328c330051 0xce41f88c931f06)) (q (w 0x24237831f15b6 0x6e423484ab0922 0x46c03c8c1903a6 0x634064851b042a) (w 0x26424085cd1bca 0x120c1f4865f08f6 0xf8c1f7835488d3 0x1e4007831f09d6)))) (q (q (q (w 0x634064851b042a 0x17341f484811bca 0x300456d435588d2 0x3c18f84eb06aa) (w 0x146c10a807908d2 0x17346f2818d0192 0x3fd21aac48107d2 0x146c10a83550246)) (q (w 0x12046f2818d0192 0x1f8a1aac5cd07d2 0x19421f4c7850b5a 0x11ec6b143ef835a) (w 0x2c02944698902 0x3c4368446f800a 0x12c64eb898c8923 0x39fa1aac3551f15))) (q (q (w 0x132623d8099016a 0x25a433181e50e65 0x20a44378b7c8997 0x17ac38944cf904a) (w 0x135e424876289a3 0x1de43d9827710a5 0x1c2c718871289d7 0x3e6424089d68a2b)) (q (w 0x634504452588f6 0x12cc4c18525031b 0x173424083550aaa 0x132c1f18a568a4b) (w 0x12cc2ff857510ae 0x149e240855506aa 0x1df43db808f0d8d 0xe5475687ec8a57)))))) (q (q (q (q (q (w 0x1d9439c86ac8aa7 0x187c490875a8b0f 0x14ac2c382e70aa6 0x264690805f0e62) (w 0x12cc2e6818d0246 0x159c10e84810aaa 0x144c08d852714fa 0x17fc15f82c90b96)) (q (w 0x46e23d83550a4a 0x14ae497808f17b9 0x14ac79845538b0e 0x346c071458780be) (w 0x21c08d85870132 0xafc10e82c9055e 0x11ec2e6856714fa 0x1494255835500f2))) (q (q (w 0x3abc589411b87e2 0x161e15b810b0066 0x2642c5c123002d 0x1734240852508f6) (w 0x3cca2d9c11b0ac2 0x1cc400b818d1ab2 0x142c00b45dd9a42 0x197c2e285dd0372)) (q (w 0x173415f805f0b16 0x15541aa84b308f6 0xb2429385250902 0x158429283550b66) (w 0x229451b458b8236 0xfc408d85610b16 0x346c04c411b8a4a 0x173415f82af0542)))) (q (q (q (w 0x17342a884688543 0x19a2c5c1b3036e 0x120c16482bf02be 0x14941aa807908f6) (w 0x142c2a9458b8b16 0x173415785c500be 0xd5415f8d21043a 0x162c293856d0aca)) (q (w 0x46e292811b14c6 0xafc1f58483180d 0xa8403c82c90566 0xf8c2b68a630aca) (w 0xd5429285270236 0x14ac66542a188f6 0x10dc02f83530a96 0xa8423d84810b9a))) (q (q (w 0xafc15785c50a16 0x149c1aa80790b9a 0x8742928a630aca 0x1e608d83e30ada) (w 0x5a08dce870e25 0x1e468982c7042a 0x15541aa84b30a4a 0x153c23440798902)) (q (w 0x7cc0f28c370b9a 0x1e471482bb058a 0x17c4eb87308543 0xfec2cc842104da) (w 0xc642b483490b12 0x383c1d8854f0626 0x2ad401d816f06ce 0xb140f081e51346))))) (q (q (q (q (w 0x12042e684a10576 0x3434163847b0906 0xa8603c8e290542 0x38a2159c3cf0b11) (w 0xa8603c82a11236 0xd263b588e90d65 0x1ae21aac1e50cc5 0xf3e3b887a92156)) (q (w 0x11ec7cc82a1201d 0x16d473542a18542 0x12844c143fb8e06 0x154428088e2886f) (w 0x1d2a259c5cd1c2e 0x29545c444138826 0x17fc2ba86630826 0xa8403c84af0612))) (q (q (w 0x40ec0d98b6a8827 0x6d45ca4525831e 0xc2473a874904d6 0x3c92293c18f02ee) (w 0x63c83b8d8f0a02 0x14ae10483090b9a 0xa8423482090966 0x1b92259c0790942)) (q (w 0x154e3b886b918e2 0x9ac16d855f13b9 0x5dc0d881b716d6 0x23b40ca863a8b17) (w 0xb7c16d85011476 0x17342c58c4d0a9a 0xa840bb80790bfe 0x22c47a83da85b7)))) (q (q (q (w 0xb6c0d983ef1c42 0x11ec099869f0942 0xa8424184b30cbe 0x173463442db80f2) (w 0x1edc11187b887b7 0x262c31085f50eca 0x335469082a70252 0x33547fa83650906)) (q (w 0x13e42aa84d909d2 0x12cc04c865f0942 0x1e434f848308f6 0x154a111c2a105b6) (w 0xd966908cd5072e 0x3f141b28b7b0b45 0xb6c11185510366 0x173434f83db0a32))) (q (q (w 0x128415084af0612 0x12cc04c865f00f2 0x1c12111c48308f6 0x11ec7e28cad079e) (w 0x40cc5b742db8906 0x1fb43f886b30fea 0xe544408d8086cb 0x332c664855306ca)) (q (w 0x120416d84131a42 0x26432f80790942 0x88c241847b0966 0x22c074886685b7) (w 0x1e5c4408129024e 0x1b0c42985b904f6 0x12041b28395102a 0x16a1e7c47b0266)))))))) (q (q (q (q (q (w 0x12841e78f99045e 0x4cc111809900f2 0x12cc32f847b05b6 0x88c2408cc90826) (w 0x36c21e7c48308f6 0x250a209ca571b26 0x157c5c6826b07d6 0x5dc03c8e750826)) (q (w 0xec28644138542 0x14b47fa8a9703a2 0x41342b485890632 0xf3c0bb85cd07e2) (w 0x88c16d84130542 0xa8445380790942 0xe547dd455385b6 0x154c1178f9906ca))) (q (q (w 0xb6c09983cf0826 0x12cc04c865f0446 0x1e423d84810942 0xb6e8358f068447) (w 0xb9c30f801907f5 0xd0c0b8802b096e 0x6dc09984d50642 0x8c4421865f04e6)) (q (w 0xfbc1388a3704de 0x12bc18484810b9a 0x65c12b81ab02ee 0xa8403c82230952) (w 0x1c3a00cc48308f6 0x9ec3fa402b8376 0xac1ca90d50d66 0x4cc16d85cb0a26)))) (q (q (q (w 0x2dac32f855f1e0e 0x6d40db8c6704d6 0x2e7426a84d909c2 0x641f583f5209a) (w 0x12042e684c9032e 0x120c15085ff08f6 0x6603c82230952 0x1fda015c15f1369)) (q (w 0x10401f41ab889a 0x2dd42f8888b055e 0xd0c2af88d90c3e 0x3a6c26a80172192) (w 0x13842e681b3035a 0x11ec04c8f8b0592 0x15c2ff81770032 0x11a42fd84830902))) (q (q (w 0x88c03c84a90612 0x13842e685510542 0xa8411184a908d2 0x260c1118f3100f2) (w 0x43425440198446 0x6403c82a1041e 0x324c1cb8fc48033 0x64150869f08f6)) (q (w 0x66240847b1ac6 0x234201fc47b1925 0x15f4122856703e6 0x202c00c8179007e) (w 0x1dcc6d9403f88f6 0x3492020c019048a 0xfc00c8481059a 0xfc2408c8a80f3))))) (q (q (q (q (w 0xfac073407980f2 0xfc4072410d81ba 0x954123856907c6 0x11ec0af8019021a) (w 0x6412580790906 0x2e9c79f848a821b 0x43403c8d21007e 0x1e6a0ddc47b08aa)) (q (w 0x3cdc5fb90b51d22 0xac2111cb0b0806 0x187c2f881250b72 0x88c6a785831d22) (w 0x6469081bb0586 0x17c23d8079007e 0xf8c6d4403f821a 0x15e40208ff5175e))) (q (q (w 0x26a201fc019007e 0x1063108189050e 0xfc00c82c11fe9 0xfe00c803f05aa) (w 0x44202fc1ab0fcd 0xfc00c822707e2 0x15201fc019111e 0x2dd450540558412)) (q (w 0x3f3203cc92b0926 0x61426c84db09a6 0x248444182590b26 0x3f2417388e70c46) (w 0x10641f2841b1a42 0x172c7988ac70802 0x5c10e82bf15ce 0x4367c58d7d17ba)))) (q (q (w 0x2a3c3d68279113d 0x282c1c9892f057e 0x2f7418384010836 0x6ae7c584671afa) (w 0x6140c48c571f99 0x9cc2d08fc88377 0x874798890d0b0a 0x6ac0dd8a31002e)) (q (w 0x118c03e85610ac6 0x2f744c1801708ce 0x42241fb41ab810a 0x1032111c3d91a5e) (w 0x2f7413c8f8b11ce 0x260c0168017045e 0x48f 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14499438098204019736582),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,15704932439),(11,1917106),(12,133605629812916),(21,4543735175810289002783736327225490),(22,242),(23,391858252256043039),(24,8486502173637977514081),(28,74962256289212361784475745),(31,16309280983),(32,1135033562148757543),(40,1581239),(42,8892357563211104788655),(43,113261375897743),(44,963870386419859607),(45,842270991215616031),(47,1135020362305347662),(48,16175161517),(49,247616118444883903609112182790),(50,36574175471421784959795225),(51,65289816507438526505386137),(53,116560246309013),(60,626471413245742986983332569282),(62,133605495595214),(63,932341891634380939),(66,16309371063),(70,15237447501882203758617),(71,292764215704543257),(76,123160269013145),(78,9187573055923462873301),(80,14430101679),(81,118477903405421912725274630),(82,36574175471421784959868953),(88,95661874151462),(93,69521425950597086451187859),(100,8781713157805590560972),(102,1085485721589465289),(107,544971292731105322),(118,123615100178952994481725446),(119,26296313544650701335158813),(121,9335174031210079281335),(122,626472924403062544563535626318),(126,1080966172666748955),(134,332155471701352951978957300754873190932662),(136,100617462104214),(138,4464503914743111868442),(139,8412557571358731862166),(141,614090800864581225166781554718),(142,995414277254021273),(144,31133455732188015038251030),(145,71939757254711857418461353),(149,131953878376527),(150,4464634536726975143992),(152,596758131850869350144362840239),(153,8265145753304180457519),(158,6457081089160232771719),(159,1917123),(161,932341340871843987),(164,5030639291597622262490015802450088),(165,564568062428483459448483168406),(171,623994324130717185556459651244),(176,623994324019996187068288327850),(177,1040432130579177622),(178,8633918487047965851782),(179,194621209395299),(180,873790146729820294),(181,873792345753075846),(182,873796743799586950),(183,124804368777350),(184,873791246241448070),(185,873793445264703622),(186,873797843311214726),(193,71939498793112199188775054),(198,626470506440742850864405397684),(209,601709892007997351097147957386),(210,1035923583082487942),(211,1035927981128999046),(212,1035927981531652230),(213,5132051341127148578607928725626927),(221,70730499344164846467145767),(222,596756014607177867081553363110),(224,72844938756707060769087634),(226,1917121),(228,4766935776681429146382102515015848),(233,837765199746654346),(234,1103448435065364536),(235,132506654679207),(236,1058470170803527855),(237,12550856883),(249,139103456157864),(250,8966203116541225787561),(251,1121524965713928361),(252,3800421135787424473110),(257,71939498851661743459262606),(262,1040455770481967273),(264,8634008583782410600586),(265,1139547611097399393),(266,8670974130622171545768),(267,131954281685166),(268,31435871654542306642878486),(272,34759827313132582266462237),(273,5132014198392055453769906028953807),(274,8486511197881273352294),(282,837769598330101906),(283,299615645461810701747874029590),(284,235848935399449),(285,74961887138102021258993686),(287,7626493056676983223126425174900802),(291,226515099787289),(308,9150427321111833264248),(318,25841073643546),(321,837755294678491163),(322,1121528813870399654),(323,138550679658550),(327,8412584594056007590023),(328,139104932995265),(337,35737886384166),(342,122609438769182),(344,819738701105192983),(345,1135043461982658740),(369,292764764185247766),(375,1094496767792570446),(376,3800281511003024515097),(377,1139543212648046753),(378,963853886832238615),(389,8966176081197418266670),(391,9335169526511544410281),(392,1080966727188471920),(397,9150670557278187004109),(403,616567892894588962531974021185),(404,569519823323580325634753282182),(405,1468220762757849094),(406,12027750056905220087814),(407,1026919682966642856),(410,932356187030143111),(413,1094503917570736158),(414,8855446079355061403737),(418,1035945575865450695),(419,963883583378350214),(420,10552465451750861160479),(421,842270998530629663),(422,70126184012817579608973446),(426,1139547611231649965),(428,9335174025712857014459),(429,1099011915513651410),(430,1135030262003638302),(432,123709958037664),(434,614090803521155593099473961025),(435,113263389532298),(436,128656552321162),(437,7261716728910819203424703360581662),(441,596759038692839543301761155248),(443,133605830647955),(445,8781474434036232544391),(451,113813011087502),(452,131957100494945),(453,71335294326890695084089519),(454,626468692683038006252437831874),(462,8486213898725765758998),(463,1824019978203594818),(466,5111756551216299013700069774164103),(467,131956496654414),(468,73450914556265487358607560),(469,846853145309220564801958363154),(473,117661972979858),(474,133055135768722),(475,102266997989527),(476,1058470171138973835),(485,131951999180830),(489,1917157),(490,995394484165582994),(493,132506990665897),(500,16913031354),(502,126458401448087),(513,12483493912),(518,139103925919808),(520,1085468127255666827),(523,76472970819354333613318338),(527,8412692696941886718105),(530,1058448728514699406),(531,5030609577711838081359729759944854),(539,133606166782138),(552,14942313110800871997469),(553,16107651151),(554,138553498763357),(555,2709831855232820202548307764292025333013757974),(556,130857454854339),(558,157242646298655),(559,138548934877277),(560,307039356319764441765379588124),(562,128658296324187),(566,9335079443521531822237),(567,113260302065807),(568,544992184123187247),(570,16376553667),(571,15772401871),(584,6715317454403549782043),(586,1058448728715944075),(591,968389382498336903),(593,1916992),(594,8228180197664971964550),(595,11437274089914821189654),(596,15705358563),(597,1094498968694907027),(598,206716307021912),(600,8855446074958894432424),(607,108202698242195238399959087),(609,136905372328105),(610,75264598429086809742213287),(611,3246919721736663646228),(613,626472924476817994562544238760),(615,7626800101776549316084055187292256),(616,9150449851754554531870),(619,9150449853955188408377),(623,9150548930945954291766),(629,9150666030035837517881),(631,10588976081698453446681),(632,1117024664621465768),(633,1080992019110232232),(634,1117020816129196200),(635,1117024664621220008),(638,131407546204387),(650,931005871429635980159749652510),(656,1053925880050933791),(658,8966176068551893704873),(659,75264598411070212209500329),(660,1080994218401956012),(661,72846451623935774507262121),(662,1135039063399170220),(683,1819518576525467666),(684,76473228853040000707387482),(685,3800470679781707800623),(693,96723216163142775775952961),(696,1094507216642728117),(697,13724936101522781667380),(701,1139544310817661106),(704,1139547609419595854),(706,544971292731129894),(707,39548468125107733991781710274969698450),(710,25841342079002),(718,75264192533143952200892568),(722,76171182131347190804078731),(723,554659404363929979563012718670),(727,1288131758478581782),(731,1094484123408851079),(733,15053101673180065120314),(735,116010826260627),(744,136905372786864),(745,14610379815411035881530),(746,1121522216330772663),(747,1062978719843836079),(748,3449143),(749,176479200444520),(751,3547439),(752,20871389240),(753,3318037),(757,7084369466306188484638),(758,3547417),(759,3416349),(760,3383583),(764,963869287847886934),(765,132506654728361),(769,626471111014333122620444647604),(771,3481903),(773,1139534415682609309),(774,1400721749297520695),(775,968391031765778567),(776,849264348114804446113095409689),(777,1589801458478759958),(778,23689961528),(781,3547447),(784,16913317990),(788,3547457),(789,122606217510990),(790,1116946039942357079),(791,139104396075240),(792,1585333595798208599),(793,68915671624570731414888598),(794,138554170409056),(796,3318087),(798,100617461899414),(801,3481935),(802,76472970819346635488239769),(804,3252563),(805,1094477526070321287),(806,3449175),(810,3383643),(811,76473745663681218024767700),(812,1616822506151526422),(813,1824012830304206914),(815,1425454),(816,3514721),(817,1139547611231781084),(819,175934746083384),(822,16175161566),(823,3449191),(824,12483272794),(827,1080977172749623354),(829,4464621031976212299832),(830,24763703352),(834,1121520013012099225),(835,1080944184179867760),(837,132506923385005),(838,73450139590326567721648266),(841,1116972981198831736),(842,16040878255),(843,963870386419859479),(844,9187577558973267247304),(845,3416445),(846,8523350641186648252554),(847,139104396075177),(850,684627416971264024),(864,1445722007349723223),(869,8855405529915917942896),(870,3547201),(871,4464580488032076365849),(876,2940993),(877,601709892008019879543866613935),(888,69520097636378601299853359),(889,136904298455193),(899,132507124498605),(902,7084261342527373918230),(904,8670811988390866698375),(908,1040450275608510671),(911,102264380407942),(912,9335174031211086225629),(913,864771402066083904),(914,1099011914909532372),(915,102816686727334),(916,1008928922748723296),(918,80273610948698),(921,1026919683100868776),(922,29058392086),(923,1139512971581694010),(924,252231819058208793),(926,71939498824640145560690827),(927,1135006073687965820),(928,139104396099757),(934,14362787926),(937,9003105611335123452051),(938,554655171868907978785697497118),(939,626471110792954177688757313730),(940,76473745663680668939722921),(942,8966090515553747280019),(943,11437373169657520111641),(948,68008792688825782694953014),(950,40379904941991737964046613342774108186),(957,73450914551757489147560074),(964,8265105217604838694970),(970,3210102802479893921814),(972,16241590296),(981,255042247670922653255986438169),(986,16913350842),(996,7084108220690336047131),(1004,130304208887976),(1010,1121499123834757255),(1013,73450139590326567721721994),(1015,138554170261582),(1023,12617969311017995788313),(1024,932341891634372743),(1026,12618009843414642122777),(1033,15973605535),(1041,75264192587205291147804856),(1046,9335137992516180656288),(1047,1094493471136538771),(1053,6715317454404288167967),(1062,8191142586083341181063),(1067,1139547611231699154),(1070,8855401009271242760281),(1071,1117015866715603057),(1072,3383655),(1073,2941249),(1074,932341340871843994),(1075,1094477526070411414),(1076,1364647868610920486),(1077,3800470670434248286250),(1078,1058470172145868939),(1079,9150621011627119288416),(1080,69518842983037269615321177),(1081,23018872888),(1082,71939572589096243238879400),(1084,5132066197616582729787002551025848),(1085,29058670648),(1086,24092614712),(1087,2941215),(1088,19260776504),(1089,3449209),(1090,544999333566095416),(1091,1071975473000079495),(1092,1094503917638443206),(1093,3383599),(1094,128658095923359),(1095,16309174453),(1096,2892063),(1097,23689682966),(1098,3088695),(1099,130307900334302),(1100,36573843430029008950460454),(1101,76473561164708137047490754),(1102,76473745663674068514472104),(1103,4464621029226359300152),(1104,544999332492353592),(1105,3481959),(1107,100617260703894),(1108,35737282363430),(1109,130857723322563),(1110,1071978770998050887),(1111,1094503917638443174),(1112,614090803816416130059610947782),(1113,1616858794263674983),(1114,8781650092016101015691),(1115,1135012669817290778),(1116,1071978770997665931),(1117,3547423),(1118,1058448728514674830),(1119,1360143716006092842),(1120,73449143448125039587704966),(1121,828762948495417479),(1122,16106922074),(1123,1080949679992873053),(1124,1099011914909606109),(1125,8486430102296889712670),(1126,72846562317888475188551850),(1127,68916963040788673358667911),(1129,8412719699296049758367),(1131,7969817691493806317718),(1132,8965991420966902775942),(1133,129206509101195),(1134,1044962122311000233),(1135,11437526296992653131814),(1137,72846377850447738093035690),(1139,27649384504),(1140,157233854013465),(1142,1022419930287661190),(1143,1094506113641406611),(1144,1139547611231568050),(1145,9335137999664885547210),(1146,4362330134),(1147,806210858115325990),(1148,1013431975439237273),(1149,28789956630),(1150,8191327264457341853834),(1151,8412728729586524987545),(1152,1013428124329910420),(1153,128656685801569),(1155,3514703),(1156,1008889887535603799),(1157,15705006261),(1158,292764765796057126),(1159,122601586933790),(1160,707150362641645626),(1161,1134987379708313724),(1162,76472970819346635487961241),(1163,9335079445721964413122),(1164,1135012671630065690),(1166,123709487841433),(1168,3383607),(1169,292764765796057110),(1170,292764214899187734),(1171,2810167),(1173,16980418780),(1174,2810143),(1175,15704719384),(1176,3383639),(1177,3088727),(1178,3209985700644520189978),(1179,1292563332980850710),(1180,60147306544628731920924694),(1181,931005871429744064899861381174),(1182,1040432131183337622),(1183,9150593984536427307062),(1184,3514655),(1185,9187573042176412975271),(1186,9150593972441799458873),(1187,8191286716664982528139),(1188,3247018808625449877526),(1189,1013412731167121555),(1190,1139547611231617208),(1191,15973753047),(1192,16309330134),(1193,16309330098),(1194,8966085996559346163851),(1195,53332488683585),(1196,67103315912804819283296390),(1197,842260551895662682),(1198,8781708627814328426662),(1199,8191196638075298168971),(1200,1117015867252736089),(1201,1062978718233223343),(1202,932341340804694166),(1203,14899863727),(1204,1139547611231699122),(1205,1094504467595583658),(1206,4362461222),(1207,15973753039),(1208,7416487435122425118868),(1209,1139547611231748312),(1210,355825057190371350),(1211,1085494517078286505),(1212,2941271),(1213,71939277553793149131014278),(1214,1035945575462789254),(1215,101167352160422),(1216,396364600662286358),(1217,1917114),(1218,11437373169657520209951),(1219,130857387450534),(1221,35737886253078),(1222,1008905284121591904),(1224,75264598429064819509657769),(1225,25841073643542),(1226,1139544861915750605),(1228,8486344547653704138899),(1229,72544146395566073649102998),(1230,1085498366644265136),(1231,3481969),(1233,130857655943341),(1234,1071974922706862215),(1235,864792845160399020),(1236,1035927975893524519),(1237,8781650092012610896007),(1239,1693488165703065656),(1240,13872496542762679066649),(1241,711654509138894875),(1243,3375169),(1244,1085463729074946190),(1245,71939277553780504478728327),(1246,4464580488031405129753),(1247,4827795385799508359736052115824778),(1248,1058470169796796589),(1249,138550948733084),(1250,74962293209729256948269256),(1251,13872496542762075086873),(1252,13208332681418425950255),(1253,932333094467477639),(1254,9150670558927857172680),(1255,1071985919098314891),(1257,1071985919098216587),(1258,175929981149239),(1260,71939572589095693147291782),(1261,1139543212648317098),(1262,1139544862318485724),(1263,71939646596776410427867342),(1265,131956429406286),(1266,76171292834334579537576138),(1267,626470506440747350063704391836),(1268,130853629173902),(1270,8633918497494601515146),(1271,1008923974476701785),(1272,3023191),(1273,16912924726),(1274,8892402627248079364297),(1275,8191327264457946112150),(1276,1013428127551529110),(1277,8781713157805322133643),(1278,15772475614),(1279,131954280882240),(1280,1040449725315760270),(1281,13208413754460270772294),(1282,999917328870465671),(1284,9335137998015013961932),(1285,8412728726839155589314),(1286,864793395117564060),(1287,16175055055),(1288,100616656593031),(1289,9187505493132019597506),(1290,1116998273120706712),(1291,1013431976378761369),(1292,13872496542762007986201),(1294,1121515067424448672),(1295,25841342078998),(1297,76473450479731297660453033),(1298,157788039290905),(1299,8486326530506415587462),(1300,626472923812712687160339652777),(1302,76473745650164369345388712),(1303,157236001497113),(1304,995412079573213371),(1305,1042418959786412277015595376678),(1306,1058448728581857422),(1307,1094477526070509718),(1308,136905573081145),(1309,1094477526070542490),(1310,139104060383445),(1311,8486186851289478258712),(1312,15772401710),(1313,123709555220639),(1314,136905573990571),(1315,4464548965585007419447),(1316,783682963702538262),(1317,1013431425616298014),(1318,1896081970556502072),(1319,10551947485560401289245),(1320,133605831188693),(1321,1585320401323089945),(1323,136905573990569),(1324,16107044923),(1325,16107815098),(1326,29319808829440772280672285),(1327,3579078226246335963158),(1328,9298280536462033125488),(1329,1094498968359362743),(1331,14905527722240192970804),(1334,8412728726838417309849),(1335,3579082729298489442329),(1336,4464621031976145272902),(1339,932341341543014542),(1340,123709823844559),(1341,9335124487216131858637),(1342,1099011914909311159),(1344,7896048723000072126550),(1345,5132063720829920483788770913091778),(1346,3210026233591258038303),(1347,56221839824645732097507474),(1349,1544765462205054998),(1350,9187550532427432263849),(1352,3514711),(1353,133605831123122),(1354,1396214294534086678),(1355,8966176068551893532811),(1356,23018594326),(1357,396364601467592726),(1358,73450914385104509913620614),(1359,1085494518957400233),(1360,544999332492353561),(1361,4464503914743112024095),(1362,15772401839),(1363,1121523315305357481),(1364,7896044216647773003834),(1365,626470506440742792031271133240),(1366,1135039063198007502),(1367,136904298954967),(1369,708176662587380121594640662619),(1370,86871888846983),(1371,123709958094937),(1372,1950088878576943126),(1373,8855473083357954695207),(1374,8486331036855090659496),(1376,1860102650487037974),(1378,1288077325875011610),(1380,8671005664617938149581),(1381,1121529913046130869),(1382,307044495029306091031446962228),(1383,7896134288640320413774),(1384,8781690634858376061063),(1385,1139544312227045589),(1386,101167352135815),(1387,1121529911972389045),(1388,355825057190371354),(1390,8781704143458235154630),(1392,15503966415),(1393,127008828539079),(1395,9335151511563212128460),(1396,1022417731398590602),(1397,512565815771121345115649622159),(1399,35738087710751),(1400,35737886253082),(1401,72846562344876531941646392),(1402,16175128798),(1405,842273747041968275),(1406,102265051635847),(1407,12483526684),(1408,1094475876803010707),(1409,391848905467682847),(1411,3247018815222519644185),(1412,68915893003514014439030940),(1413,12483739702),(1414,8412557569709195894923),(1416,12618009843415447429145),(1417,71938244396500788295458962),(1419,123709823844567),(1421,15772426447),(1422,5132066196407620016681475903127746),(1423,999917328870269063),(1424,8781713157805590683853),(1425,8191178615430451503246),(1427,235851754471512),(1428,15680277460337350688838),(1429,1085494518957662409),(1431,76473450479736795956920521),(1432,614091710584585833374241325254),(1433,623996742166823858302160109778),(1435,1094504467595583690),(1436,1139544311555875029),(1437,8191327264457341984921),(1438,1139544311555596466),(1440,76169411027718040785748122),(1442,1071983720075436198),(1444,157236001693727),(1445,1585335794821431325),(1446,698093680128679958),(1448,73450951463264434129584322),(1449,8523395679932774531207),(1451,1139543212648243401),(1452,11437787536557365993494),(1454,12618036865563303231567),(1457,76473450479738445694050464),(1458,1013431976714756297),(1459,9335142504913780195529),(1461,1094477526137757862),(1462,1094477526137757735),(1463,4464621029226359300121),(1465,71939646596776408078729384),(1466,1139544862318362829),(1467,21476352065),(1468,1085496717980852429),(1469,9187505488733838868674),(1472,9187505488733100589209),(1473,1121502421899804825),(1478,1121496924475957398),(1481,9187564047075007725737),(1484,1121529912375042229),(1485,1121523865061089449),(1487,12618117929806504124441),(1488,864788446912536744),(1489,1121520016703463627),(1493,1121528812796190873),(1495,1121529911972421813),(1496,1585335794821455960),(1497,7261706826296608980219839304622159),(1498,73450729886136926427529384),(1499,71939757254709658328088714),(1500,227052842377241),(1501,9335174029561080512725),(1503,806180071118413846),(1504,98967590600794),(1505,123160135016604),(1506,12953305118),(1507,1288079526777315350),(1510,73752739939530917873901651),(1512,76473450479740094625972418),(1513,1117015867454570701),(1515,1094477525197996179),(1516,1121528813333258409),(1517,6899901992032109551670),(1518,15704965174),(1519,8781713157803979694219),(1521,19261644847),(1524,4612122915974116999197),(1525,563003285641371677),(1526,1080977172481187894),(1527,1116992773347090489),(1528,1058448728716075162),(1529,1094503917571096746),(1530,1121530463808905385),(1531,544988887400325145),(1533,4362330138),(1534,8412728729037172129949),(1535,102816485294234),(1537,133605831155925),(1538,1094503917571219669),(1541,119311374639250),(1542,69520872399639044158505094),(1543,15973671119),(1544,396364600662286361),(1545,616566986015765833424005963970),(1547,113812742463647),(1548,8670987650768647307402),(1549,1121529913046163637),(1551,157236269932573),(1552,999912930018713742),(1553,131956429013022),(1555,1085494515534741673),(1557,4827785482278861670450123736801302),(1558,1085498367852011693),(1560,463924642386993199),(1562,292764215704494102),(1564,6899906535768877908119),(1565,873796744135131270),(1566,8966135548799832473746),(1567,69521425950599287017750662),(1570,16175055023),(1572,7637740263871517638790),(1573,71939609680754869359984774),(1574,1139543212648366256),(1576,968376734960574611),(1577,8781690629910171271334),(1578,968361341193633816),(1579,1040455773166624934),(1580,69823878766432928203858114),(1581,1058467972115447947),(1583,3800322043399670800406),(1584,138553498271835),(1585,15033311322),(1589,9298240007917839073450),(1590,1071983720074961031),(1591,963870386017198219),(1592,8486511180284925698087),(1598,121509860958346),(1599,9335174031210683580598),(1600,1071985919098724522),(1601,113262180835386),(1602,927847083938684992),(1603,1008919579114479680),(1604,131956428636239),(1606,16913121358),(1607,16913399920),(1608,15033409632),(1609,16913268832),(1610,138553498411087),(1611,138554573062223),(1614,69521499588903459315114023),(1615,16913399887),(1617,47833118335007),(1618,391843407305424927),(1619,3800425643785433899033),(1620,12617969311018801094687),(1623,138552290271310),(1624,1080987069697146934),(1625,9187577560622870315190),(1627,138554572914812),(1628,138553499009120),(1629,1085496717980573866),(1630,16712007861),(1631,1121530463137374361),(1632,16913006656),(1633,16913268849),(1634,50032141393949),(1635,1008893185533534238),(1636,1080987069696950302),(1637,1080987069697228864),(1638,123158188138560),(1639,131956429291584),(1640,9150422813660022513722),(1641,108202661326189092844003375),(1642,16912728094),(1643,1058470172212813997),(1647,1116991675178483832),(1649,837768498281513018),(1650,8191142586633432539271),(1651,55012618834602977764950150),(1653,71939498793112749145948328),(1655,436899197472727065),(1656,119311374639259),(1658,864790096045736000),(1660,113262583488576),(1661,824256600088977543),(1662,132506923163821),(1663,9298276039463032791218),(1665,113262583357504),(1666,123159128309824),(1667,864776896872423488),(1668,7084369463005371957271),(1669,7084391984856363483200),(1670,102816283992218),(1674,8966189605742276296870),(1675,8486466149785069477952),(1677,1071958427885191337),(1678,121510397894802),(1679,139104597278893),(1680,1116998272919207993),(1682,138552290541665),(1683,136355548954703),(1684,139104395583661),(1685,9335124487216131694765),(1686,1139539913509036205),(1689,8892330556458291216526),(1690,1013397337601654926),(1691,1080944184179867727),(1692,15973671071),(1695,8707921672963121168558),(1696,131947905630287),(1697,131955220553818),(1698,76472860120859546169360536),(1699,131955221282874),(1701,15503966383),(1704,67708074123674889355853998),(1705,601708380518645410685210747014),(1708,35737886384170),(1709,9187505488733570433170),(1712,626472924476817982466171535513),(1713,16107962574),(1714,8670987641421523443850),(1715,13825220698),(1717,122607224742041),(1718,136353267253345),(1719,16175194339),(1720,7932942225441410891910),(1721,123155503783960),(1722,113259899133976),(1726,16108044400),(1727,15034073178),(1729,131956429545631),(1732,8781708627814932406441),(1733,1121502421832769696),(1737,9187577558973266985127),(1738,71939720181063231424790694),(1739,1657391190910009447),(1740,134705611301043),(1742,1139543212648267957),(1743,136905372786861),(1745,15704768542),(1749,9003105606937009897652),(1750,1121528814339752105),(1753,139104932790453),(1755,770141377353998358),(1756,1094503917571219657),(1757,1058472916629209118),(1758,1071984816164249742),(1759,4827783000655795403949193957728398),(1760,9187573052624927580329),(1763,12483543070),(1764,71939720343209862184943754),(1765,7896161342680993431751),(1766,9298276039463032750258),(1768,52896666536813259746492494),(1769,1008925627905581208),(1770,128106460790951),(1772,130305752514731),(1775,101167352160406),(1778,130857656164558),(1781,9298194954321929101383),(1785,1094475325906346131),(1786,74962256325246109491724454),(1787,1094498966211584147),(1794,932341339932188702),(1795,76171182144862937689718954),(1799,711654513434615946),(1804,76171477315281164759933111),(1805,9150666047630171045977),(1806,1116998823010697336),(1808,73450729886136926427553966),(1811,9150593984536695742522),(1812,124806650757288),(1814,1026919682631073959),(1816,13872496542763753201720),(1818,8781650092014221738119),(1819,9187573052623585460403),(1820,4612231007314452684856),(1821,1094477526137757831),(1822,68915671629080378624761991),(1823,869290946692645017),(1824,9334894776143452553246),(1834,76171182144862937689759914),(1836,1040432681274720431),(1838,589328374371474593181169139854),(1840,8671010152272834715817),(1842,106115422732318),(1845,1094501713648107550),(1846,1013416031379914905),(1847,1013416030842986649),(1849,1022418831984132266),(1850,1121521114201645228),(1853,810742502202212376),(1855,824254950418882710),(1856,1026919682631098536),(1859,594258977035212500397350985758),(1861,8486430115490425069607),(1863,128655746097216),(1864,85765866643483),(1866,16106922043),(1867,131957100331120),(1868,16175186149),(1869,1139547611231748280),(1871,623994324130717167960246534278),(1872,1089970077414260850),(1875,409853407164358685),(1876,9150620988537844391975),(1877,11437373169657520111647),(1878,4464621031976145002552),(1880,1139544311555645621),(1881,391848905400377370),(1882,166037731794982),(1885,16711983320),(1887,138555110088899),(1889,1099011913835569335),(1891,123708548309145),(1893,14362820694),(1894,8486466160789045043374),(1896,626471715551038917278556504230),(1898,11476148271),(1900,1121530463808970936),(1901,1121530462734844057),(1903,9335124487214856773802),(1904,1085496716705767594),(1905,1094498968627724434),(1906,1134987379708313691),(1907,589329282504856493531709431974),(1908,139104396091578),(1911,99516540985494),(1912,35738087579677),(1913,1860019085119840278),(1916,122602056794142),(1917,864793395117514908),(1918,113647329078528383396937784),(1922,9335174031210683621558),(1923,15705309280),(1924,139104396075184),(1925,15705071707),(1927,601710798849972047855851192454),(1928,9187442420744721891414),(1929,1071985917487882413),(1930,10133970975),(1931,41210956519377665700893663042682232888),(1933,1139544311555612853),(1934,9335147005214604058805),(1936,23690944577),(1943,138555110015096),(1944,15705047104),(1945,1080977173152276544),(1946,9335137998015013798062),(1947,12886425664),(1949,10551929455767118389273),(1950,139103456207016),(1954,16913465464),(1955,8855473044873370263623),(1956,1396214294466838550),(1958,391843957598109727),(1959,4612231005115496538168),(1960,138554572243041),(1962,544983388030165023),(1963,1080917242721591321),(1964,238050106335263),(1965,16913399905),(1968,16242163919),(1969,3210026233591257882650),(1971,75264229273503114548084790),(1972,188022327369750),(1973,122606217601114),(1975,932341341543014539),(1976,932341341542989959),(1978,1135029709966155806),(1979,5132066197314019215469570044534936),(1980,138554170064950),(1981,68915671611059932532818076),(1982,1121528814339891369),(1984,8781690634856765464745),(1986,391848905400533017),(1987,8597191663976556691608),(1988,75264635291046463315312792),(1989,2064618),(1991,1085496717980688557),(1992,138554572750945),(1993,8228072111824878878862),(1994,1139547609419391129),(1995,1139536062601035930),(1996,15033909344),(1998,9335174031210079502548),(2001,65289816484909532983795862),(2003,16107651169),(2004,614091710584585833374241366214),(2005,8966144558197707735208),(2006,1139543212111175857),(2007,138554572914874),(2008,131955221332032),(2011,16913186902),(2012,1103507265045233832),(2015,1982698),(2017,8707921671312779993227),(2019,139099496489018),(2020,16644915320),(2022,15705358438),(2023,188572083085343),(2026,7158165463548002771082),(2028,15705161806),(2033,134702188167317),(2036,15436562534),(2038,1080949679992332315),(2039,128653062021144),(2042,2064570),(2043,1080966171660509242),(2044,16644522104),(2045,544971292730974230),(2046,16309305525),(2047,4868347815328519985975822887362648),(2049,11207712815),(2050,9334980339584811745358),(2051,8634098644228005576842),(2052,1288152102867239002),(2057,1121529912375025817),(2058,963870381855465495),(2059,842273196413247542),(2062,70729798318347156907442311),(2063,71032804622058760063746207),(2064,1135020364117450849),(2068,16175055034),(2070,16108044385),(2071,9298122867041077305433),(2072,131957099601999),(2074,9298122867039265316953),(2078,14899863738),(2079,76473450479738993033724076),(2084,9150593986187239162008),(2089,8486466157489234174016),(2090,8781708649256550097035),(2091,74962256325246109626417347),(2095,9298167937122211668057),(2096,13825949774),(2097,113262180835425),(2098,16107651184),(2099,73450729886136376067539078),(2100,76473745663680668939780263),(2102,1085498367919120553),(2104,72541305106025881935552537),(2106,91813583380522),(2107,1085468127255675049),(2109,932356186828955787),(2114,614076899472173896322188918918),(2117,68917073721254765286408352),(2122,5030631864864080928423537819074694),(2123,569514986882342018429739950214),(2125,133603750527158),(2127,65289816399338940839149714),(2130,69520318997307479908802582),(2131,999917878961627271),(2132,292764214429425686),(2135,131956429406298),(2136,4827785482278861670450123669446678),(2137,1058467422225785007),(2140,9187573055923462799541),(2148,1441288232415461441),(2150,2066283055127776673814),(2157,886434587192676242981432901662)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577073 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4fc2b080790219 0x8a47c58019045e 0x1e60168983002e 0x223403c81d50ac9) (w 0x2446d181511e62 0x874123892104b6 0x106c49782790802 0xb400b822f17ba)) (q (w 0x105c20c8fc91306 0x105c24b813f1f16 0x3e2c1148019027e 0x1e64c1802d002e) (w 0x197c56e85330355 0x245c05082230662 0x6409f807d08ce 0xb44c180170452))) (q (q (w 0x4361e980791f16 0x124a0d5c08b1245 0x8a400c8079021a 0xf4c0168983002e) (w 0x62423289a880f3 0x187c4908259021b 0x197c7e4827705ce 0x2cac7988c450cae)) (q (w 0x158c18f82bf15ce 0x87409f83ad0ac2 0x2f741148f8b0032 0x260c0168017045e) (w 0x9dc49141d587a6 0x3e2c15f8f310447 0x5c1178bdd043a 0x3f24123c983005a)))) (q (q (q (w 0xfe4045835112e6 0x3e2c00c81d507ee 0xb44c180170452 0x2ce457184a88543) (w 0x7541fb82a1063e 0x8a47c58019027e 0xf4c0168983002e 0xfe4045824683ab)) (q (w 0x172c33185611f92 0x5c1148f8b0032 0x240a150c02d1306 0xb6e03c8f070a7a) (w 0x2f742a181bb0cbd 0x260c0168017045e 0xe4c05083888727 0x158c49088df05b6))) (q (q (w 0x22c17383f90c3e 0x295c7e4824704ee 0xa8429185c51afa 0xb1c79885cf0e66) (w 0x3e2c00c821d057e 0x5c1178bdd0452 0x3c1c1e98983005a 0x1c620eac1d500f2)) (q (w 0x802123c4a90ac6 0xcfc61042a195d6 0xa840e588d9009a 0x8a400c8233027e) (w 0xb6e0168983002e 0x5c11480190b9d 0x3f221c4c02d1306 0x243413b8273129a))))) (q (q (q (q (w 0x8747c581c51e62 0x260c00b822f17ba 0x150416d43cf805a 0xf3c0c281bb0cbe) (w 0x2f740ea807d048e 0x260c0168017045e 0x1e44818f068377 0x3c1c29a903083ab)) (q (w 0x2f72123cfd900f2 0xb400b822f021a 0x7546be410d9306 0x91c32f810d15ea) (w 0x260c00b82290032 0xe4a00cc389005a 0x14f42a085330952 0x24ba00cc3890032))) (q (q (w 0x9dc13a8fc90842 0x2f7410e8f31121a 0x260c0168017045e 0x197a00cc0190376) (w 0x71400c41bb8a82 0x14243ec85108033 0x14241b880c883ab 0x91e24c85cd0936)) (q (w 0x1ee216dcb651399 0xe26223844d13ba 0x22f408380271ba1 0xf3e7a387f08727) (w 0xf4e40785b90f21 0x136425e8b270ce5 0xa5c2008e9b07c7 0x1a647f4849d0312)))) (q (q (q (w 0x31fc585865f1c52 0x14455282cd1e0a 0x202c4c19029088e 0x15d423a83d3122e) (w 0x3c7478243eb805a 0xfbe0bc8cbd09e6 0xf4c23683eb05b1 0x260c1f7857508ea)) (q (w 0x3cda1f5c02d2052 0x774168896b064e 0x16e440583eb03bb 0x245c4c19029088e) (w 0xb42ba847507a6 0x3c8424543278b92 0xb42ba81dc87d7 0x6241f141dd9306))) (q (q (w 0x3a6c2008fe9093a 0x3c1463f8b0b0cbe 0x144552829714ae 0x1e340ee82d919c6) (w 0x111c2e483ef064e 0x245c23689832052 0xb42ba847507a6 0xc9e4bc83e083bb)) (q (w 0xf743ba80950d7d 0xa6c44e43e396ba 0xfc618b842f1f2a 0x87430f8ac10ad1) (w 0x3cdc04a892305ce 0xa2c14b84031616 0x9cc0168575113a 0xb5c23943f58496)))))) (q (q (q (q (q (w 0x107476583fb87ea 0xc4c200842f0852 0x104e0ee8317062a 0x1f48308bb31d95) (w 0x187c4308477005a 0x260c79b8fe905ce 0x1364271889d05a2 0x92c209897314ae)) (q (w 0xc54016857504e6 0x253218bc1dd062e 0xc5c74d841386a6 0x3eba0eec02d03ba) (w 0x7ba18bc1dd2052 0x2c6c18b41ef8552 0x40a47c842a98f6a 0x77415481dd1972))) (q (q (w 0x15d421b88c883bb 0xaa601681dd1fea 0x2f0c6b082d707e1 0x297458543178626) (w 0x3b2c52b85270802 0x377a1f8c02d007e 0x297452f8b0b0116 0x3eac7ca82930802)) (q (w 0x11b436989a307e2 0x33bc2018099062e 0x12143c5878d1b8e 0x12a419187871636) (w 0x3b2c2e682a90f26 0x23243c88785007e 0xb40ee8ff50aea 0xa444ab87808553)))) (q (q (q (w 0x10b474d878d09e6 0x3e541498401085e 0x23244c184a1088e 0xb40ee8ff50aea) (w 0x92c7c4429182f2 0x7747fa8575007e 0x12ea20bc291005a 0x2c2c26c8f590cea)) (q (w 0x12346e38a2d12e6 0x5e420b847f0e42 0x1e4c24e803f1d96 0x15d446489830942) (w 0x105e01681dd1fea 0x33bc6e3848520c5 0x77401f8ecb0806 0x5345c1441d805a))) (q (q (w 0x1b4c1f882d91b8e 0x1074217809908da 0x12343cb87590f1a 0x105c44e8a5717ea) (w 0x260c3c584a11346 0x23243c887850b9a 0xb40ee8ff50aea 0x183475542a98552)) (q (w 0x197c6b581891b8e 0x3f1c5068b0b10ea 0x295c1398299051a 0x17341488b811ac2) (w 0x1e443c2803f1d96 0x12843c9850706e2 0x7742ba88c91306 0xa460168ff50552))))) (q (q (q (q (w 0x3fd423e87211a8d 0x2eea1f8c1dd005a 0x3f1c030c47300c2 0x92c2508a571f56) (w 0xfea20bc5751f12 0x3e245548417079a 0x260c14883f10f1a 0x15d446482a906e2)) (q (w 0xfc76587911fea 0x3e22148c02d03ba 0x11b416b831707ea 0x12bc200803f1d96) (w 0x15d423a81dd1192 0x255c79b42a9805a 0xc5e2008447059a 0xc5c5e08bf51189))) (q (q (w 0xaa423983711346 0x15d44c185cd079a 0x16e4405802d03ba 0xb5c03042a98522) (w 0x92c2868bc106e2 0x12842e685c9148a 0xa442dc88c91306 0x25342ba81dd14ae)) (q (w 0x100a030c02d0552 0x22ec3338f3b0532 0x136425d86750c52 0x25cc36f82730646) (w 0x11ac43c90611b8e 0x18423e847f091a 0x3b2c4c184a11fd2 0x11d414885b9007e)))) (q (q (q (w 0x15d446484af093a 0x1867fa802d03ba 0x32ca0eec09f1301 0xa2148c5791596) (w 0x752014c0ab0092 0x145c1f742998522 0x91465e801706a6 0x12f2154c6631b66)) (q (w 0x2c2c04a81890cb2 0xc5e10e84031fd2 0x4184252801d070d 0x3fa436c84bb0646) (w 0xfb402881330462 0x7ec32f831704de 0x23c40da85cd0a02 0xf147bb849d09fe))) (q (q (w 0x136450983530866 0x11d4331851d1702 0x6c42cd803f1d96 0xaa444e8a5709ca) (w 0x15d4030892b06aa 0x3cda137c02d1fea 0x8742018b0b1f0a 0x2e0401f8ecb11e2)) (q (w 0x15d423a8a570a3a 0x3a6c331828b052e 0xd54154889d04de 0xb47fa80611256) (w 0x3fa43d58b0a862f 0x197c18b83a30806 0x22bc63f850103f6 0x9cc0d981af0516))))))) (q (q (q (q (q (q (w 0x14745c0826f1d36 0x3b2c2e684750cc6 0x227452b8401007e 0x18449583550552) (w 0x260c0168ff50aea 0x187c56088f084df 0x2547c282e7043a 0xa2c2018b0b1e6e)) (q (w 0x2e042008273052e 0x147452b8b7b1d96 0x15d423a86631306 0x3fd4030892b005a) (w 0xc5c44b8f76862f 0x295c5c08b7b1426 0x9bc2ba84751256 0x3fd433189830a3a))) (q (q (w 0xfba137c061005a 0x22741258cbd0826 0x24ac4c1851704de 0x1847fa83550cc6) (w 0x2ca43274061805a 0x1fb46cb87f484df 0x1847fc4317872a 0x61445984bc87db)) (q (w 0x1c008871e87df 0x342411b43f1801a 0x1ebc3d990530eca 0x1c4a11bcd210f6e) (w 0x3321fac6a304f6 0x3362998331116a 0x19a1fdce3b20cd 0x5e40bd829514da)))) (q (q (q (w 0x104e233846308d6 0x1c0a20bc4df1275 0x3e5a110c76f0442 0x22c80a80e911ae) (w 0x11ac22e8129024e 0x11fc381848d091e 0x1e9a20ec80f08f6 0x10742f8861f05d2)) (q (w 0x39412680de883b 0x11362358afe8853 0x11967bd81b300cd 0x31f21dbc3b71f45) (w 0x3a6410d4037806e 0x85a0bdc17b02fe 0x1e143e981d91412 0xc143d08ef10b6a))) (q (q (w 0x331420e42178612 0x12ea10dc3a713fe 0x127426c87af20a6 0x2824317866f0eae) (w 0x307c74785f516ce 0x245c233847b08fa 0x85c10d8cc508d3 0x5ec20e846708fa)) (q (w 0x22c21442178b9a 0x113409481e108ca 0x123424784630be2 0x11ac2e6817b08fe) (w 0x11ac10b86d5136e 0x39c128806682f7 0x85c0d98e40842f 0x11ac23f817b1b8e))))) (q (q (q (q (w 0x5ee246848f08c6 0x17342e4854f0795 0x5ec23f847d0dfe 0x10a62b4802c8437) (w 0x95403580830766 0x123c23180e700ce 0x20e23d846b091a 0xbac0dc850d1d1d)) (q (w 0x10a20f5c5cd03d6 0x181c30f81eb0b86 0x11ac22e85f70be2 0x197c77d81fc83d7) (w 0x1b40058c7d03d6 0x11f42e6824d010e 0x9cc20e846308d6 0x1e8c23489fe83d7))) (q (q (w 0x9363d087ad0daa 0x7ac06f808b1316 0x11f40418273076e 0x1074246848f08c6) (w 0x20e10d817b08d6 0x37e23e846b0499 0x3a401688670da1 0x49c36e808b013e)) (q (w 0x187c2f88c1f0252 0x11ac23d80df16ee 0x118c247848d042e 0x107410d808308d6) (w 0x85c13182b68107 0xa2410a898281bf 0x1ac214417b84fe 0xecc073806704aa)))) (q (q (q (w 0x123423e808308de 0x11fc2358463091e 0x3c4c4c1406788f6 0x19c132817b03f6) (w 0x14c019803501be 0xdc84f801d019e 0x1734041805708de 0x118c235847b08fa)) (q (w 0x14e23f848d091e 0x15e07889b30da5 0x3a82033c1d51e15 0x6040bf89510b62) (w 0x33c84f408388f6 0xb440288011051e 0x11ac23d847f023a 0x104c166848d08c6))) (q (q (w 0x1e2a06fc48f00a6 0x203a078ce9100ae 0x123c20980df0106 0xa54033408380a6) (w 0x1f1406783d501c2 0xc240048013060a 0x11ac23f85cd0106 0x144166848d091e)) (q (w 0x371a029c47b00a6 0x13bc2d740679462 0x1d342b482bf0746 0x205c10e808380a2) (w 0x9e43c5822101de 0x287440c85c71462 0x1b7c3b78bc10d6e 0x37e02886970e9a)))))) (q (q (q (q (q (w 0x16e43b182791309 0x20c2fa821d0bb2 0x100c028874d0b5e 0x1bb2041c0510d2e) (w 0x17cc2f780830226 0x171c51880570b5e 0x111c4a88fab143a 0xb3406f80510d2e)) (q (w 0x123402982d100ce 0x11ac2318467091e 0x15e016847f08f6 0x288c3ab8e870e15) (w 0x1c4c205846708c6 0x1a8c37c86fd1452 0x15c23d870100a6 0x19e23f8da308fe))) (q (q (w 0x1c04205861107bd 0x20e37a86970d46 0x20a06fc4ed12e5 0xa9c6d187571196) (w 0x37c38980671b8e 0x1554029848d0b7a 0x11f423d87010dfa 0x371a033c47f1496)) (q (w 0x19c7d5847f058e 0x19e23d802d12a2 0xb44a882c71f55 0x138c48b408388f6) (w 0x386041898281bf 0x2b642f888e71a2d 0x1d041ab83a708ba 0x3c402b85cd1346)))) (q (q (q (w 0x11fc23580670106 0x3eac28f82470942 0x123c246847b12a2 0x386070802d08fa) (w 0x31f427880030699 0x128448b89a30e82 0x173428f82471156 0x25447d5848f08fa)) (q (w 0x1234139894d08f6 0x20c4c180e1005a 0x3862ba8a568107 0x65c1d98073146d) (w 0x87400b40ef9d86 0x24bc10e8f848227 0x5ee00b8bdd023b 0x14c3a6817f9e62))) (q (q (w 0x1c9425480ef00ae 0x20c23d84631306 0x3b320c0c5c7005a 0x14942e38ec301de) (w 0x20c016846308f6 0x5dc23582d90302 0x3cda077c0570106 0x16bc2f8861f2192)) (q (w 0x11fc34b806708d6 0x11ec077805700a6 0x1234016808301c2 0x25241758d1683d7) (w 0x415a10bc6270816 0x25442e687570942 0x123401680e108f6 0x86e04181810d3e))))) (q (q (q (q (w 0x7342e480370a19 0xbac11b4037884a 0x1d3431380370cbe 0x7ac10d88fb1a42) (w 0x60434f80ef0d2e 0xb4033808301c2 0x123423d847d0b9a 0xde029847f00ae)) (q (w 0x20e4c180678586 0x25041f682170805 0x34846e380f10b5e 0x2c1a077cecb0d2e) (w 0x3c41f684030816 0x89c2b483a31b8e 0x41820c0c57d1d96 0x1d5c6d9818101de))) (q (q (w 0x11fc2be84750106 0x1234235847b08fa 0x19c01b805700a6 0x15540164037805a) (w 0x15e22983a680a7 0x19e3e285b90f09 0x15c4f38ee900ad 0x371a041c0370b9a)) (q (w 0x367430140ef88fe 0x60601b892b08f6 0x17147d583db00ad 0xb3423d892b05a2) (w 0x36aa0f5c0370106 0x38210bc051086e 0x86e01b892b1426 0x85c254818108a5)))) (q (q (q (w 0xb340f580511b56 0xb423e90610106 0x11ec5178eca8107 0xfb42018a2501de) (w 0x3be04182d31e6e 0xdc331851d0435 0x145c5698a228303 0x1adc13a87a683d7)) (q (w 0xf6c2918a6c842f 0x55401b892b0936 0x19c02b808301de 0x11ec01b892b1f56) (w 0x15e016808305ae 0x15e02b82d50105 0x3dea033c0e11139 0x20e153892b1f8e))) (q (q (w 0xb0c49580670059 0x5fa077c03700ae 0x1d3401684750302 0xafc23d85990516) (w 0x12a20bfc42d00ae 0x11d474d887906b2 0x24ac23d85751f3a 0x108c0168057006e)) (q (w 0xb0c04180ef02fe 0x3be02b803708fe 0x11f40f583091411 0x1d3410e8aa282ff) (w 0x5c5ee8fc90303 0x5fc10dcda3010a 0x15c1618083005a 0x11ec077847f006e)))))))) (q (q (q (q (q (q (q (w 0xb0c041817f1e62 0xdc02b82bf005a 0x148c1ed417f88fe 0x15c161808302fe) (w 0xd1a0bfc47f006e 0x6dc26a42218b6e 0x1c3a11bc19716d6 0x17c444181290a2a)) (q (w 0x9cc173861f0c46 0x4a41b542478116 0x6144db85f110c2 0x8dc123826b049b) (w 0x8bc453808b0442 0x11ec23e847f0b9a 0x124409342478626 0x1d34094809f202a))) (q (q (w 0x17ac718870a84c7 0x220c13187130e1e 0xba430f86230be2 0xb5e2378586851f) (w 0x172c2b78247051d 0xb0c04182bf02fe 0xb4164847f006e 0xb6623d805701de)) (q (w 0x17c4131833b0435 0x91c16c82e90c3e 0x20c0bf85cb0ade 0x15c16480370586) (w 0x11fc23d80ef005a 0xb6609386f8848f 0x345c1be843f0f29 0x88445382370116)))) (q (q (q (w 0x1e9423e85cd045e 0x1e9c23f86f908f6 0xdf421f802e8443 0xc845989052846f) (w 0x190c1108765046e 0x1f2479882d90bee 0x91c3d286f90f4e 0x24ac23d847d0b7a)) (q (w 0xb0c041802d01de 0x11fc02b82bf006e 0x886189817f074e 0x88428e821b1e61) (w 0xafc01680ef08f6 0xeaa110c47f00ae 0x3ac0768653064a 0x1dbc80a81151eb2))) (q (q (w 0x1f0c39587f90e06 0x8bc292834a81d7 0x16ec2e9864901d6 0xa9c38188190dbe) (w 0x2daa075c4f90aaa 0x2ad40638289049a 0x140404580731476 0x29f44538ec30942)) (q (w 0x11ec23e847f045e 0x39ac6cb870a81db 0x267c13187130e1e 0xba430f86250be2) (w 0x91e46590da822b 0x93660f8b490da1 0x93438782470e25 0x452123c5f110c2))))) (q (q (q (q (w 0x14a407684f90a26 0x20c0bf85c50442 0xb2423f80370586 0x11ec02b80ef005a) (w 0x456455813e81db 0xb423d80ef0435 0x3b5432f421b88fe 0x2ad45f882b705b3)) (q (w 0x9cc6ac432588fe 0xcec83a8b6a8677 0x197c0638afb0372 0x11fc23d8525114e) (w 0xb9c123861e8677 0x11fc19d874d1a42 0x91e23e847b064a 0xb5e0e682d70849))) (q (q (w 0xa3c1448b6d12d9 0x3ac12382d70cbe 0x32424e84a10abe 0x172c2b781150436) (w 0x11f42e685bd01da 0xb2401680ef08f6 0xafc01b82c30106 0x5fc1d3847f00ae)) (q (w 0x5fc1d389ff0442 0xf8201bc057057e 0x22ec3268083978e 0x1df2075c6470c82) (w 0xb1c01b40ed813e 0x102c351403780ae 0x14436a40578e26 0x3be13c827b0da2)))) (q (q (q (w 0x17344f4863d0305 0x1401f8d52822b 0x3be07786a082ff 0x38475d824b1139) (w 0x12841bb421b929a 0xeb420a83f88443 0x23f45a24247807e 0x128401f83371b72)) (q (w 0x21d404c428f8a6e 0x9c61042d78b9a 0x12140278201181a 0xcee01b8492864b) (w 0x1e521a5c5371a29 0x23645f8434d8886 0x86e1aa821a86b3 0x14bc28b8b211411))) (q (q (w 0xdde01f802c86d7 0xeae6028db9063d 0xede028847d0265 0xb21eac0511e6d) (w 0x197c1db83db85de 0x1c42209c3d506f2 0x1c8c2098415809a 0x3cc21eac05107aa)) (q (w 0xf6a1eac3d500a2 0x744d5441386f2 0x216042802c883b 0xb2211c98b121d) (w 0x6841a084378696 0xb147074443810a 0x71c0168a371476 0xc3938281000e)))))) (q (q (q (q (q (w 0xb14716444d8fca 0x38ec43382810216 0x8c3f280050006 0x11362ea844d005a) (w 0x115c380835d0ea9 0x9cc02882c90eda 0xe7450f811a86bb 0x197c0dc85010a9a)) (q (w 0xd74085411b92c2 0x22c08d8a3b01d2 0xc1528195114e 0x141178ee30b9a) (w 0x2642268a15134e 0x38ec1258e3b00a2 0x11f404284150886 0x141ea8413090a))) (q (q (w 0x13fc19a411b8006 0x3b8c27a84f10a9e 0x46c50a81b7134e 0xb43258e3b045e) (w 0x105404c8443089a 0x1734242847d010a 0x46e00280510826 0x1820dbcb6f0d71)) (q (w 0xbbc7b043358236 0xde419a848100c2 0x100c4618098866b 0xd761f6827304f6) (w 0xcd467e80991e2d 0x141ea847d0a66 0x89c56a439d8006 0xe741f844138496)))) (q (q (q (w 0xd7428b869f0826 0xf547fa83d307da 0x19b423e803f0236 0x2140028003005a) (w 0xe7613d86ce86bb 0x3e621eacb1b0109 0xd7483283d50742 0x183c17783b486bb)) (q (w 0x46c24080c3093e 0x30e002837906ba 0xd7603b807310cd 0xed61178a631dc6) (w 0x1dc44789e90305 0x2bec15b8999114e 0xd8c1c0816f0a0e 0x12844a985cd0186))) (q (q (w 0xde4177803f076a 0x3dea1eac22f002e 0x40c12788a71346 0x254c2e687eb00de) (w 0x93e005803f045e 0x104e40c8cef0e25 0x105640388290d8e 0x3bc35b8a5f0d71)) (q (w 0x105445083f504f6 0x15bc5a0857512c2 0x1adc2d586c881df 0x110e4f78aa0882b) (w 0x3bc1648a1f19a9 0x223c0dc865f076e 0x28ec5f8808b014e 0x144761824f10ce))))) (q (q (q (q (w 0x8bc00b847d090a 0xde4177803f07aa 0x52c83340ef86ba 0xecc18a83288297) (w 0x12942928e29111e 0x2a5c0f280330296 0x3bc0b78fc303a2 0xed425083d50612)) (q (w 0x8bc01f8953002e 0xb4061837905de 0x52e125801081df 0x70c138826d031e) (w 0x796118801712a6 0x289c58d84270b9d 0x14e407780610186 0x74c0bb817d002e))) (q (q (w 0xb4077823103ca 0x79607780c30e3e 0x52a127c8a70021 0x254c138826d035e) (w 0x3fd429c850d0a3e 0x79438f8231002e 0xa920a5c0c301de 0xc41c0824b022a)) (q (w 0x289c58d81af1f32 0x30c028827104da 0x3bc1f6801700c2 0x5c4a984a10296) (w 0x3bc061871f0462 0x3c6c28f824e822b 0x14e47fa81150a16 0x1c7c1188953002e)))) (q (q (q (w 0xb406180ef03ca 0x13640cb88ae822b 0x25845b7839d1fd2 0xfc04c8ecb0806) (w 0x214016806108fa 0x1440778f3707da 0x145c832886d0297 0x3c6c1dc850903aa)) (q (w 0x14e401680ef1fea 0x79608a808506c6 0x145c83288ad14e1 0x316c01a850d0a26) (w 0xd8c29c8ff507da 0x128424e81151fd2 0x3bc042802d03ca 0x9ec6778422806b))) (q (q (w 0xde404c84030126 0x11f47cc84851b8e 0xfb4016803f1d96 0x9b4139867a8463) (w 0x34832822709b6 0x14340f185130a2e 0x11c7c981cf03fa 0x3e6476584070462)) (q (w 0x3fa401a847d007e 0x14e41b181e50942 0xfb479b83d31fea 0x14408a802d010a) (w 0x12741f7400d81de 0x11c0e783b90402 0x110a01ac4db0a72 0x29c2b484030ade))))))) (q (q (q (q (q (q (w 0x1c7c038811580e6 0x340618513006a 0x8c4016803f07da 0x3bc0428f3708fa) (w 0x30ec08a403580a2 0xb40288f370e3e 0xd8c5ef407187da 0xd44558071022b)) (q (w 0xfc29c800d0186 0x3cdc23e8231005a 0xd602880ef010a 0x4208ac5390229) (w 0x15b42b4852b0afa 0x45438f8c3b00e6 0x419469485171156 0x30c7f48231006a))) (q (q (w 0x3fd41e98f37001a 0x3bc0428539005a 0xcbc784401180a2 0x3c7425089db153e) (w 0x2cdc1b18070806b 0x14e400680c31156 0x214008847d007e 0x3b9a038c0ef005a)) (q (w 0x3eac0a5818f1f02 0xd483280710a3e 0xfc00884a11e3a 0xb40778ff507a6) (w 0xf82008c0850a72 0x15941d1854713e2 0xc8476884d91d96 0xd2c4c388af18ae)))) (q (q (q (w 0x128478e83f1032e 0xb41e9800d0116 0x419428f85130a72 0x3bc7fa80850a2e) (w 0xc458d8f98806b 0xfb406180350063 0xd6008808501de 0x21406180110061)) (q (w 0x27ea008c0ef07da 0x30ec6fb40318a72 0x128459b83630e3e 0x14e401a88ab0022) (w 0x3bc061802d010a 0x11c84b400d801a 0xdc24c40118006 0x1c601f85ce806b))) (q (q (w 0xa12061caaf1ac5 0x74a077ce2d1c52 0x1464345854f0716 0x4562998ee106be) (w 0x25c20a5c4e91725 0x3b8a035c31500d6 0xae410141e5844e 0x20a2101c53b146a)) (q (w 0x8c63b886b9137a 0x93e3fa85351a4d 0xa160e6853b18d5 0xf7a177c4071695) (w 0x22f21a5c323080e 0x9721aec023003a 0x102c3ff438b84f2 0x5dc0d88d94876f))))) (q (q (q (q (w 0xf5601b860a87a7 0x14421f7c28d04d9 0x7f62e681fd0702 0x39ca1f8c1531c7d) (w 0x1524471442383c2 0x39641258cf4884f 0x1eb40de8c27040a 0x14fc0ce81fb00a2)) (q (w 0x7ec2118e58837b 0x33e2211c53f033a 0x8b43d0853f0542 0x7340de87b3033a) (w 0x273c39141bd80a2 0x2fc4211806f06f6 0x1440e681bd127a 0x1d140288f370a7e))) (q (q (w 0x6f60288f3100a2 0x1aca116c5371e1d 0xa861cc80191636 0x14bc18d851905b5) (w 0x106423d82a10d86 0xa8635e86b11416 0x64150847b13f9 0xb6e1e985508543)) (q (w 0x253a1bdcfef0d91 0x1a921e9c37b0a5e 0x14cc443875d019a 0xf4c58b891700fa) (w 0xa8423d86b10d7a 0x14ec00c40cd805a 0x1b0c0508d7487a7 0xcfc6ba4443819a)))) (q (q (q (w 0x334361847b07fa 0x315408386a50542 0xa84417802c889b 0x114c85386a488a7) (w 0xa8423d844d028a 0x17647a4444d98aa 0x6240f68605056e 0x35d2229c6a90d7e)) (q (w 0x28046ba4457808a 0x114e06686c308a6 0x114c6ba83630031 0x62229c0cd0d86) (w 0x35c4045845303a2 0xc0848457028a 0x11ec22186a7089a 0x51620180cd0d86))) (q (q (w 0x37e10d80df12e5 0x422a150c2a10925 0x11ac3cc807d02b6 0x1ac435e841508ce) (w 0x51623d82a1028a 0x35d20adc19d0e4d 0x6406686c31636 0x2d5c51e8434819b)) (q (w 0x31fc01642a18a2e 0xc2418281d8886b 0x113654888048887 0x8c2229ca1f0e05) (w 0x31c4410882509b6 0x33bc3b742319052 0x1176463848a88af 0x118e36180950ef1)))))) (q (q (q (q (q (w 0x358a22bc4570de9 0x24406644658a72 0x3ee2234c69708cf 0x7dc42b446d896a) (w 0x15b4016446f9d36 0x123e1d1849d091b 0x1f3a248c0370b9d 0xbc37d445988b2)) (q (w 0xb217fc2fb05fe 0x83c737449996a2 0x127e478802c841f 0x1a1217ac46705e9) (w 0x1f642a7446782b2 0x1d423b8016894b 0x17141c089628967 0x15a4110885b181a))) (q (q (w 0xb400b85ab001a 0x206403a8077000a 0x38d434940758966 0x26ea259c5411172) (w 0x1c4c7028269090a 0x3a403a812504d3 0x187c2f882b70a82 0x27a466f82e9048a)) (q (w 0x49670e87b70a82 0x49402788f50e25 0xb2092ce1d0f6e 0x1d603a824597ae) (w 0x29dc7b7804d0d26 0x1fc02681728993 0x2ffc66f81e113d2 0x1d426485410fbe)))) (q (q (q (w 0x45c076880680ff 0x494259808b0902 0x2c4c264883903c2 0x1fc3ef854100ea) (w 0x1d42a0807f04d2 0x15602a8d2680eb 0xadc03a87f503f6 0x3f2203fc83917fe)) (q (w 0x22c61f85630246 0x3b601f800300ea 0x201a08bc9370251 0x87408b809f01da) (w 0x2ffc39e8713056e 0x69c0c2877d1072 0x1fe03f8a3b0006 0x1fe03f8075049d))) (q (q (w 0x337c51a82c71e5d 0x3f2200fc191003e 0x2ffc00f81fb0a76 0x1d43fa883900aa) (w 0x1fc46c8bff056e 0x80200fc7df056e 0x7c0164055940a 0x5c46c8fbe803f)) (q (w 0xb203ac00b000a 0x42e4077407f82fe 0xdc66040ed9b3e 0x45e52e87a681df) (w 0x3bc3d4800d1a05 0x1e041638066824b 0x1e9c2d585b90f72 0x10243db86ad2026))))) (q (q (q (q (w 0x1ea43d68401080e 0x45c01f87a501de 0x3bc3d481250eca 0xfc3d286d50df2) (w 0x3be01b8f8a80cf 0x48208bc03719a9 0x9b45b5808b030a 0xed424e8919045e)) (q (w 0xc8c08b80370243 0x11f43f3803f0ff2 0x405413b870c824b 0x4947fa417f8ede) (w 0x19c01f817f024b 0x2ed20bfc117006e 0x7345a081790496 0x3fea0fdca3b045e))) (q (q (w 0xa0c0fd876f202a 0x204440c817f01d2 0x3bc033803f198a 0x1b7a0bfc037022e) (w 0x5fe0bf824f8b56 0xdc2d581251021 0x1dbc7598066824b 0x9a601f874d022e)) (q (w 0x2d046cc8cd705bd 0x85c2168edb2026 0x98a259c03704e6 0x12cc173861f0be2) (w 0x1dbc13480e90506 0x45c07780670b56 0x5fe127803f02fe 0x293c2fb8643046d)))) (q (q (q (w 0x1bbc40d877f1bd6 0x45c01b847d02fe 0xdc646803f0e9a 0x7ec078417f88fa) (w 0x45c077803701d2 0x48408b41fb82fe 0x202423e8deb108e 0xdc0bf81fb024a)) (q (w 0x48601b8ff5007e 0xed40788bfb00cd 0xfc07781210942 0x15246734125822e) (w 0x73c4e988b10192 0x1c940ba83150632 0x37940a482490456 0x37540c984a10b9a))) (q (q (w 0x5820a4c03f045a 0x3ea40ab41618386 0x55e25085cd1bca 0x3eaa0bfc0371fe9) (w 0xfc7fe8f8f09c2 0x2f8c3bd41fb8942 0xdc01f85a504c6 0x379436d865f0942)) (q (w 0x3eaa116c5cd08fa 0x8b47c781fb03ea 0x379401f817f1ffa 0x49425085cd08fa) (w 0x48607781170242 0x3e744648c030435 0x49601f8f8b0aea 0x86c26584e513bd))))))))) (q (q (q (q (q (q (q (q (w 0x17342ba88c91256 0x25449c41f5807e 0x9cc0d7892f09aa 0x11bc272829b0802) (w 0x2f747c581f301c2 0x8742e681250ac6 0x5c030822f0e9a 0x16a441f403f807e)) (q (w 0x8b63f783231bd6 0xfe01f84a90249 0x11fc16282bb0241 0x3b2c1da874c824b) (w 0x8de1608e28845f 0x93e599857f06b5 0x1aca134c96b0059 0xa0e6b5862b012a))) (q (q (w 0xb2173c4a10521 0x8a40164227844e 0x8ae115802c8453 0xb2237c5790059) (w 0x159c01644b38afa 0x134e2b2802c8993 0xb2250c4a10059 0x158c01644d591b2)) (q (w 0x13be2ae802c89c3 0xb2278c5750059 0xebc01643ad875a 0xec61d8802c875f) (w 0xb2279c5770059 0x250c01642338466 0x13fe531802c89eb 0xb2283ca9d0059)))) (q (q (q (w 0x198c0164509952e 0x148e51b802c8a17 0xb2293cad70059 0x2ccc016452995a6) (w 0x27604e802c8a57 0xb2299cb390059 0x2c04016454d9112 0xc2e185802c8aa7)) (q (w 0xb22aaca510059 0x2cdc016455d9526 0x1586392802c8abf 0xb22b1cb990059) (w 0x2cc40164565976a 0x15a6601802c8acf 0xb2079c0f30059 0x2794016456d9966))) (q (q (w 0x15de60d802c8aeb 0xb22bccdb90059 0x25a4016457d99fe 0x160e70c802c8aff) (w 0xb22c3cdcd0059 0x388401643a98752 0x162e71d802c8b13 0xb22cdca7d0059)) (q (w 0x3afc01645a5967a 0x16c6761802c8b5f 0xb22d9ce9b0059 0x30f401645bb975e) (w 0x1726758802c8b8f 0xb22e9c7530059 0x3b8c01645d59e36 0x1796782802c8bbb))))) (q (q (q (q (w 0xb22f3cbf30059 0x1a3401645eb9b82 0x17f67fe802c8bdf 0xb21adc35b0059) (w 0x41a401645ff9eee 0x180e833802c8c03 0xb22bdc57b0059 0x1f4016460b92aa)) (q (w 0x1836519802c80fb 0xb2307d09b0059 0x1d64016461d9c6e 0x18ee4c8802c8c57) (w 0xb231fca3b0059 0x3e7401646439f56 0x192642b802c8c8f 0xb223ac4750059))) (q (q (w 0x1c84016465192e6 0x19666b0802c8caf 0xb2331c6db0059 0x15c40164667915e) (w 0x19a6447802c8ae3 0xb2262c4c50059 0x2304016467b9192 0x1a06433802c8cff)) (q (w 0xb2342c8ef0059 0x16dc016464b8c96 0xd561aa802c8b6f 0xb20d1c1a30059) (w 0x7ac016468d913a 0xa46148802c83d7 0xb2154c2a90059 0x38401644cb8996)))) (q (q (q (w 0x12ae255802c81c3 0xb21fdc3fb0059 0xa6401645258a4a 0x1c6038802c8533) (w 0xb2147c28f0059 0x88401641e583ca 0xeae1d5802c8443 0xb210dc21b0059)) (q (w 0x91c016435986b2 0xed61da802c848f 0xb2349cdf30059 0x3b401640df81be) (w 0x1a96809802c81db 0xb2033c0670059 0x55c01641498292 0x7ee0fd802c82af))) (q (q (w 0xb2090c1210059 0xfc01641f583ea 0x496092802c807f 0xb2117c22f0059) (w 0xb9c016424f849e 0x2c2c13b83ec805b 0x1a9e24183fc85cf 0x2221e9c3d31a71)) (q (w 0x3641e8811904a2 0x8cc1d883f900f6 0x1ee24180b918a2 0xc02181cf13b1) (w 0x18b440540438a76 0x3660ac82f48113 0x49a08cc3132091 0xafc3bf41cf81f6)))))) (q (q (q (q (q (w 0x1dbc80b8b0a84a3 0x106403e84928c5b 0xa145b9447b88f6 0x1af625082848d63) (w 0x1e343c48a5d0ded 0x95c3a686d30f16 0x14d40df88748d8b 0x14bc3a046d182ee)) (q (w 0x40fa369c2c71306 0x1f236ccc4d1f5a 0x312a36dc37708ee 0x1b8e001800f18b2) (w 0x12321a7c34f18a5 0x9547f1808700da 0x176c174406d87ae 0xf5e24286f484ab))) (q (q (w 0x167c68f84e50961 0x13dc22c44b19f12 0x202a186c5cd061a 0x80222cc47f1ed6) (w 0x10c22edc049033e 0x2b3c3f445d18ba2 0x4ce09981bc8dcb 0x27520dec53f15a1)) (q (w 0x1b6c49546c18d82 0x203c2d58019107a 0x1bae4b3865e8dcf 0x12d425786e70ac1) (w 0x24cc2c9431d863a 0x12d682f885a895f 0x84618c85390421 0x74108847d0839)))) (q (q (q (w 0x33c01280030766 0x3fd2373c00d00e6 0x3dc41ae8dd90b96 0xda4373841d0132) (w 0xc02c8211070e 0x33c00e80250046 0xf2418c8d1d001a 0x3e2a00ec0730766)) (q (w 0x16618c853915ce 0x12044bd84811549 0x741f980b30a72 0x33e63889928167) (w 0x1cc05988870189 0x14e400e83e7001a 0x2cc00c801c8167 0x2ce2428946803b))) (q (q (w 0x1214039841d0195 0x1b22062c00d003a 0x1dfc42387b918be 0x84618c83b28197) (w 0x8441b485390189 0x64006807318de 0x31600e848508ee 0x5cc0b881750c85)) (q (w 0x2ac039830706c6 0xc7400e80c5015e 0x19641118fc886bb 0x2f747c58f31043a) (w 0x53406a831d002e 0x1214183808b0282 0xda401d8045001a 0x7406280af0422))))) (q (q (q (q (w 0x1d32022c35d00e6 0x22c19083f307c2 0x9dc79840c58746 0x2c7415f825b1f92) (w 0x3e2c4c1821d15ea 0xc1c045801717ba 0xc6468e801d090a 0x1cc1d9831512fa)) (q (w 0x194c30d802507e6 0x31618e800d018a 0x179c250886d02d5 0xecc18a897d018a) (w 0x1cc18383f3004a 0x316022801d090a 0x11406284850709 0x14e400b40d5803a))) (q (q (w 0x3561838c3b01aa 0x7402280c520f5 0xecc1e480588283 0x2fc1c78d331a3a) (w 0x1cc0a080d50096 0x314022801d090a 0x14d41678cea803b 0xc7418f4045863a)) (q (w 0x1ce18e891680b3 0x233a062c31d083d 0xc7450540d5863a 0x84618e8a128283) (w 0x1a111c31d0a55 0xc7444d4007863a 0xd7618e8b7a863f 0x2f421b4c31d1639)))) (q (q (q (w 0xc745c04385863a 0xe3e18e8c12870f 0x1cca1e4c31d0acd 0xc7432243f3863a) (w 0x107e18e8d5a883b 0x38f2295c31d19d5 0xc743194535863a 0x18ce18e8f7a8acf)) (q (w 0x407a322c31d1d01 0xc744694659863a 0x1bb618e8a828dcf 0x2c3237bc31d1cb9) (w 0xc744e246fd863a 0x1c2618e8bfc8dff 0x190a0c1c31d0305 0xc7439e4643863a))) (q (q (w 0x1c4618e88fe8e1b 0x2c22331c31d0cc5 0xc7448a4717863a 0xcbe18e832e8e33) (w 0xe3207ac31d01e9 0xc74716438d863a 0x1a3618e868c8e3b 0x208a265c31d0995)) (q (w 0xc740c64721863a 0xeae18e83aa831b 0x37a101c31d0405 0xc740fd40df863a) (w 0x93e18e824e83f7 0x1b8a076c31d01d9 0x2541c5431d863a 0xa0429a87268717))))))) (q (q (q (q (q (q (w 0x3f3c7b446e382fa 0x16d43e14723813e 0x120439187be8e4b 0xfc416580448e47) (w 0xe5c3dd40458416 0x1f0a165c7c70e46 0x1c8e3f083f18b56 0xb2e57a82cb006e)) (q (w 0x19640ebc1d70ccd 0x1bec57a85fd03f6 0x1f442508f8f0596 0x16ac3f042cb8e4a) (w 0x1e0c2dc87c28e5f 0x204a165c2cb0e63 0x1cce3df82ff0a5e 0x12ec26c862f0e45))) (q (q (w 0xbf41be86410cde 0x1ccc3dd82fb0602 0x1f72320c2cb0f9a 0xddc622473393aa) (w 0x1d061be87ba8e7b 0x1e0a320c73d0c81 0x3d439941ef83de 0x18a417c83791dc2)) (q (w 0x16ac3f082bf0f3e 0x9642ef81ef0f86 0xc0426086750c36 0x19043a3818905f6) (w 0xbf43a082cb0f9a 0x6242608673120e 0x19043a382fb0602 0x177c75a82cb0f9a)))) (q (q (q (w 0x1d1c0c484c10cea 0x1f3418082fb0c82 0xbec43540f58596 0x7be16587cd0602) (w 0x14bc16582571199 0xe1c2d14641839a 0x73477082f90ce7 0x16427985a08e67)) (q (w 0x1abc1c3873309ce 0x1e7c13b82750fba 0x139e77086410416 0xbe40f78747039a) (w 0x1aba0f7c0f504e6 0x9dc13a87dd0ce6 0x152c10585190f3e 0x9cc29782f90aa2))) (q (q (w 0xe5c3e3454b81ea 0x1f743578edb0c83 0x38a413b827504a6 0x82c10485d70f3e) (w 0x95c4718427040a 0x152c0e682cb04e6 0x21ac3a3442781ea 0xbec0f787bb084e)) (q (w 0x7be16587cd0602 0x152e17d83011861 0xb2c3e685d78e8e 0x109c27387ba8597) (w 0xbe40f781b90596 0x3d639880f504e6 0x3d40f7c7250fa1 0xc0417d89c881eb))))) (q (q (q (q (w 0xbe62a587cc8597 0x175c3e685e50e45 0x109e39287d104ae 0xc0417d887d1405) (w 0x139e13b80f50faa 0x144c26482af04d1 0x1f542c785470ade 0x152e25087dd01ea)) (q (w 0x9a470385c50991 0x7a412c81b9043a 0x199c5b9818502ee 0x220c4cf854b09b2) (w 0x188c312888b1242 0x1f3425082eb0c3e 0x109c3ee827709ce 0x1f4407a879f04ae))) (q (q (w 0x1912213c7470e4a 0x151c2898269038e 0x12842bb84d909ca 0x175e0cc84368a97) (w 0x109c3a3853705f1 0x13c451c825885f3 0x13ec3f0821d0a8e 0x19e445f85a9002e)) (q (w 0x21843ee85df0c36 0x62416584e70cea 0xb2e3e880f50faa 0x1eec07a83990fa9) (w 0xbe416587cd0a7a 0xb2e21387470f3e 0xb2e16582bf0e45 0x1cc217cc3990f75)))) (q (q (q (w 0x28605082cb8596 0x1f440e68dbf1179 0x1f0c2dc87830b6a 0xb2c027854104ae) (w 0xbe405087bf05fe 0x27f2050c0f50faa 0x1c746fa42f986ee 0x17942e48d2b041a)) (q (w 0x128429f86bd039a 0x3d412b8731041b 0x28605081ef0596 0x1bea07ac1db002d) (w 0x19b40f742cb92ea 0x109e10481fe85ff 0x1e0a273c4930f8d 0x19b404244fb8b72))) (q (q (w 0x1f840508767006e 0x229a2a0c7c30b56 0xb0c714849515d2 0xb1c2e783b5090e) (w 0x16e4297878303b6 0x2843b3800d010a 0x15043e185ab0fc2 0x86c5ba835c8a83)) (q (w 0xddc17f454789e2 0x7cc39742ff8a82 0x150605087670516 0x18042dac8ed05bd) (w 0x9ac2c5817902ee 0x141431f8541157a 0x27f40ed87c3076a 0x1440f7853b0b9a)))))) (q (q (q (q (q (w 0x141617f80a10ece 0x3040c289930df5 0x76c136826b0116 0x1d9c0f7853b0e8e) (w 0x1f1a135c5050142 0x1b5c200841917d2 0xb1c16283fd0fc2 0x694013871d04ca)) (q (w 0x14ec2e689fd0f3e 0x9cc282805103de 0x1d9c13582810516 0x30416541a58142) (w 0x694138808b03df 0xbec2e683db0a0a 0x2843b381db05fa 0x1f842488640834b))) (q (q (w 0x1eea0d2c1a507e2 0x1d9c0d2826b801a 0xe9c1ed41a58142 0xbf417d81ee84e3) (w 0x7be04580a10ece 0x101c52f82c90dad 0x12043e386fb0f7e 0x1eec1ed8271090a)) (q (w 0xbfc3e180a10ece 0x22c39181a50fba 0x1f341378f6884e3 0x1efc3ee830105f6) (w 0x9bc250808484df 0x22c13881ef076a 0xbfc3ea80a10ece 0x133403841ef834a)))) (q (q (q (w 0xb1c38e426f8a46 0x6bc391826f0baa 0x7bc29181db04da 0x139a137c0a10ece) (w 0x136c44c8401072a 0xddc03e826f0f9a 0x6140d287dd05f6 0x7bc13682730a46)) (q (w 0xde4050876703b6 0xed20d2c2ff0faa 0x6bc39181a503e6 0x7bc29181db04da) (w 0x1d9c13580a10ece 0x2863e184fb0142 0x110c27f85371895 0x241838303027e))) (q (q (w 0x49411a41a58612 0x2eda0f7c24908da 0xc641e4836703f6 0x17740f78561062a) (w 0x14dc58d85cf06ee 0x6842a681b10942 0xc0028437033e 0x124c0f785dc833f)) (q (w 0x165402c8ba306e2 0x15b4271829909e6 0x6c42508537033e 0x68400480050a9a) (w 0xdc4fe419f886e 0x12846a58c4a83df 0xddc11ac19f0a6e 0x177430e81488493))))) (q (q (q (q (w 0x52630784a10b8e 0xb42ae837302ad 0x306410a81f10456 0x183c0a4800b0346) (w 0x8d423e80370cc6 0x128429b8c4b0492 0x67c21b854d0362 0x30642818d3e8293)) (q (w 0x55e1bb83b5176e 0x1c7401e8cbb18d5 0x55c00581e503aa 0x14dc1bb847d006e) (w 0x6742a681b10942 0x5264fe84370292 0x11b4390851f0445 0x2d14134819704c2))) (q (q (w 0x128429b8c8100b2 0xdc2e1849282af 0x2a3407686b0833f 0x55c2e3819f0446) (w 0x158400585dd0766 0xccc1a8833706ce 0xeac2f3826900b2 0xc0c25085371902)) (q (w 0x37c63540ed8292 0x14dc64083ab013a 0x128407681490606 0x5a41b183a8813b) (w 0x5dc6fa84f7004e 0xc0c25085370a5a 0xd9c001834681bf 0xeac2f383ad14f2)))) (q (q (q (w 0x52418185371902 0x12840768555062a 0xe9458b834682af 0xeac1348cbb14f2) (w 0x52418185371902 0x12840768555062a 0x67e04e8157049e 0x13dc13386b10b8d)) (q (w 0x5dc1bb83f91bea 0x9a40cf852d01be 0x14dc64083ab0bce 0x157418a81490606) (w 0x55c04e84a101da 0x2c53c8366813b 0x32041d585e7013a 0x15540a483030a6e))) (q (q (w 0x155419d84a101da 0x14dc64083ab01da 0x2760a483030942 0x16206fc3e51b95) (w 0x3b6181833306be 0x88c55785950751 0x52425080df09a6 0x165c54340df83de)) (q (w 0x12340028027004a 0x372c1a383a9024a 0x2abc24986430ac2 0x128429b8291151a) (w 0x5d20abc0df0292 0x372c2c383430762 0xc4c0ab82230d3a 0x14dc07680c90932)))))))) (q (q (q (q (q (q (w 0x7bc0a483030942 0xf604e855f007a 0x15a42aa8a790191 0x128429b803d0632) (w 0x7ec0ff8bb6807b 0xc63680270a92 0x124c1bb83470752 0x29e418a81490a6e)) (q (w 0x140c0f783190aea 0x15a42aa809d007a 0x2c5c6e540278942 0xdd406f81570446) (w 0x7bc0a4830300b2 0x74a064c027007a 0x2dcc2ee83b50016 0x15840d681f108da))) (q (q (w 0xd4419b85750aa2 0x128429b8313168a 0x77c28181ef0292 0x9e013809d007a) (w 0x14dc013896f0191 0x14fc0c98426804f 0x27603e8546807b 0x1a02fc05f0b4d)) (q (w 0x3b9448840c98fca 0x37e0828103054e 0x3302076c377090d 0x9cc291808b1316) (w 0x37c003858b032a 0xb2416082c519aa 0x9f206fc0510202 0x14d40b541038312)))) (q (q (q (w 0x20aa082c1d1038e 0x10940d341498916 0x2ffc0c14157917a 0x14ec0e6842513d2) (w 0x12e02589a48307 0xafc3d981cd05b1 0xddc23b419f991e 0x7f40e1852a8347)) (q (w 0x17342f584a1005a 0x74e1d78058834f 0x12a42a981051871 0xa2c393826d12b6) (w 0x76c31d80c9076a 0x1f140bb817906ee 0xab423f90ae820b 0x1c0a0efc5450e06))) (q (q (w 0x1e9c32f810500b6 0x18402881db0a4a 0xc8c4c04105807e 0x318a0f2c4010ff2) (w 0x77c80a81e5074e 0x6c42d1854506ee 0x77e40881af020a 0x1af401385791aa1)) (q (w 0x168c2cf84f303be 0xddc0d881af0b66 0x77e01f80610a8a 0x7920f7c4e50ccd) (w 0xe9c216870308d2 0x414631876f08fe 0x7bc408854506ee 0x36220f2c03f03be))))) (q (q (q (q (w 0x26a449241f18b9a 0x2540f8865f0ede 0xa6c3d3876f0d6e 0x168a0fdc2970516) (w 0x77c0f781fb03ca 0xddc3fc8061007e 0x7ee2e6895c83cb 0x12fc80a887f0251)) (q (w 0x318c23f83a70e06 0x13640da81fb0cbe 0x204408281e50ede 0x18401f81df03de) (w 0x4161bb87f90a8a 0x13a42e6838f0295 0x77e04a89248297 0x1adc3d3876f1352))) (q (q (w 0x15442c4867083cb 0x79414585b31036 0x3df427483770ff2 0x1d3c2e68105102a) (w 0x75e27481d683cb 0x3e2a0f2c09903c9 0x20540f280370296 0xfa0f2c7c5020a)) (q (w 0x41440a81e503ae 0x41608288150986 0x168c24d84ed0e11 0xa6c23f8121085a) (w 0x4e609c835883af 0x26424282091ac5 0x17346d68d6283cb 0x3d420f2c1e5090a)))) (q (q (q (w 0xd7c19442238b56 0x644307842f070e 0x7fc21285a3031e 0x3b414d85cd1b7a) (w 0x26401f85eb03ca 0x8ae2da8358831f 0x5dc0bc844303b2 0x17040a4423580c2)) (q (w 0x1a6c32e84010ade 0x17c427a8d930a26 0x9340fd89630be6 0x1d340a982dd08aa) (w 0x8d40288b831846 0xa6c082817702f2 0x11c026803f0bd6 0x63c261838106ee))) (q (q (w 0x52604c81e501da 0x52430081fb00c1 0xfc2f5829b0986 0x88c65c41498132) (w 0x134023822a831f 0x63c2218425050a 0x52410482070c56 0x794076803f0bd6)) (q (w 0x4140bb81790132 0x75c2d587e28293 0x6d4736812102aa 0x11fc01b842d0b46) (w 0x526082829b0292 0x1f8c3fb814b193d 0x11f401b81050b56 0x16e4378414b807e)))))) (q (q (q (q (w 0x360c028815d057a 0xa5c17b818f820a 0x5dc29688ab0756 0x52c5ec8dd30b9a) (w 0x20aa0ebc3770292 0x7962d5841519de 0xbdc0eb8aa7031d 0x5240a58bd9052e)) (q (w 0x308c11180ce831f 0x7bc6b184850d2e 0x144082818f035a 0xddc0a4814b17b2) (w 0x6b615f8060831f 0x4d40ae418f831e 0x362c0308425057a 0x52c0a4818f0cbe))) (q (q (w 0x7dc2d9415d807e 0x2fd41b4418f8bfe 0x17341a78433079a 0x13c423a80e11ba6) (w 0x5240a5818f035e 0x15a432341d786ee 0x75c25441ef86ee 0x294a0ebc0e103de)) (q (w 0x34243b28d070c26 0x28fa0fbc7a90d5a 0x187c49082591f0a 0x2f6c24541fb85ca) (w 0x189c33081fb0ee2 0x18416481f705ca 0xa2c68d874d0616 0x57408285cd04e6)))) (q (q (w 0x13c423a83ab0802 0xddc0a4814b1ba6 0x75c51e8501062a 0xf1424f821d03de) (w 0x3e147b341f781c2 0x5dc0bc82550d86 0x12142d341fb89b2 0x1ecc0338d07072a)) (q (w 0x76c3a681fb0f52 0x10040ae80610592 0x16cc24f821d0a26 0x52c6e9838503ee) (w 0x13c423a83770292 0x3841e281d7147a 0x3ef 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,14499438098204019736582),(3,98967590600839),(6,1695927),(8,8486434621845811880075),(10,15704932439),(11,1917106),(12,1917143),(14,14161666199),(15,74961887160650264221007992),(19,15772475617),(20,7305698874393908945031),(21,4543735175810289002783736327225490),(22,136904970133685),(23,391858252256043039),(24,1062978719575564427),(26,139103322177696),(27,16980386015),(28,74962256289212361784475745),(30,1085494515534733454),(31,16712024287),(32,1135033562148757543),(33,8671005642625087955083),(34,1085473624813707417),(37,1071974922707001479),(40,1581239),(41,115),(42,589326562015875426606711423111),(43,9150296712869919252510),(44,116561924391106),(45,842270991215616031),(47,5111721879524584876814270672339022),(48,2039994),(49,247616118444883903609112182790),(50,36574175471421784959795225),(51,1004408280624365632),(53,60755865068537200627622038),(54,134705342283925),(56,1949911),(57,1139534415615557826),(58,128655881101459),(60,15705317591),(61,968376734893424787),(62,14832820430),(63,1035946125620854931),(65,103373709524536355845300246),(66,1917111),(68,1117015858930720855),(70,15237447501882203758617),(71,292764215704543257),(76,123160269013145),(78,9335174030109829611714),(80,67),(81,118477903405421912725274630),(82,36574175471421784959868953),(88,95661874151462),(89,932347937941610635),(93,69521425950597086451187859),(97,1121528263376298190),(98,977399330331181209),(100,9187320822455069933703),(101,623991300118828962734559059990),(102,123709487775768),(103,69521499588894111318663190),(106,8191322754810400415879),(107,544971292731105322),(108,8301904116411758010391),(111,102816619405467),(112,139104932790441),(117,12359728404784943980566),(118,123160269275294),(119,15705317599),(120,837756402578743323),(121,1139547610090528951),(122,15705006263),(126,1080966172666748955),(129,463901001343295514),(130,136904164319322),(134,128658295873575),(136,100617462104214),(137,1916979),(138,72846451601408981753872522),(139,123710024695838),(140,1117015867454496920),(141,963884132261617799),(142,8633882454398092189751),(144,1013432524591055004),(145,71939757254711857418461353),(146,123710024933549),(149,131953878376527),(150,4464634536726975143992),(152,596758131850869350144362840239),(153,8523404690978776735808),(156,4766918436755465951040646969114758),(158,6457081089160232771719),(159,1917123),(160,1013429227600052418),(161,932341340871843987),(162,1013428126544494616),(164,136904164319385),(165,136904298979497),(171,71032878246906568029356166),(173,1040434330609311919),(174,136904164516009),(176,623994324019996187068288327853),(177,1040432130579177622),(178,8633918487047965851782),(179,194621209395299),(180,873790146729820294),(181,873792345753075846),(182,873796743799586950),(183,124804368777350),(184,873791246241448070),(185,873793445264703622),(186,873797843311214726),(189,1053942378564083777),(191,15101321402),(192,64684246770436349238894623),(193,1058448728514576526),(198,76473450493254742402777268),(199,626472924144758580237777051800),(207,1080993115735941232),(209,15772344527),(210,15503745211),(211,75264303281179432976777391),(212,1035927981531652230),(213,680079281619394610),(214,16980582593),(219,554643081245616748290342846529),(221,16040714286),(222,1040455772629491847),(224,72844938756707060769087634),(226,1917121),(228,4766935776681429146382102515015848),(231,157236269932555),(233,950371684984570003),(234,8781708649256550039720),(235,1139547610627694761),(236,1058470170803527855),(237,12550856883),(238,396364600662482975),(239,391848905400434713),(242,9298167903035136335903),(245,76473450479738444486033577),(247,1139547610090823897),(248,8670974120177146650793),(249,139103456157864),(250,76473745609629776360358068),(251,1139547609889415337),(252,3800421135787424473110),(254,71032730835097308901007530),(257,1058452027854938254),(262,8855495628299160699055),(263,1085491218207809689),(264,1121520016837673154),(265,1139547611097399393),(266,8670974130622171545768),(267,864774697379110967),(268,31435871654542306642878486),(269,139104932823256),(272,129208119681171),(274,8486511197881273352294),(275,12282405043),(276,12550840499),(278,9298212981920081043527),(279,15168356438),(280,5030631862445970836595770831593519),(281,12550824083),(283,1022419931294400669),(284,235848935399449),(285,74961887138102021258993686),(287,7626493056676983223126425174900802),(290,102815746965651),(291,118211795427478),(295,9298276035065322029237),(296,869297544634531894),(298,62129655578689),(305,1288147153387225119),(308,129758144553130),(321,67405215285787696396951575),(323,138550679658550),(327,1058472920455127178),(328,136904970092725),(336,76473708761182572614697112),(337,35737886384166),(340,139104932823221),(342,122609438769182),(344,819738701105192983),(345,1135043461982658740),(363,569520126145240954462455267481),(365,72846562335905072721289385),(369,292764764185247766),(371,102266795728953),(375,12987070844371909402653),(376,3800281511003024515097),(377,1139543212648046753),(378,1013393482733314071),(380,15772475607),(390,9150666047079140622438),(391,9335169526511544410281),(392,1080966727188471920),(395,111230326025547615587631201),(397,9150670557278187004109),(398,4827785482279489269639976083374219),(399,9335151509363584729282),(402,71939572701689532458025119),(403,1616840100485316630),(405,1468220762757849094),(406,12027750056905220087814),(407,98967926169768),(410,136903090692231),(414,8855446079355061403737),(418,1035945575865450695),(420,10552465451750861160479),(421,103367622153040725921095702),(422,27506272499038045014843414),(426,139104932823213),(428,71031550081329411241623686),(429,134156191064274),(430,1121515618656944322),(432,123709958037664),(434,614090803521155593099473961025),(435,113263389532298),(437,9335137998015014084814),(443,1827031),(445,138554169819160),(450,9335137998014409965762),(451,1121515617918664857),(452,604187585622731814663048880192),(453,11437526309087280939033),(454,76473229078270016700874946),(457,4766859013517517274544288597885006),(462,544992735355478041),(463,1824019978203594818),(467,131956496654414),(469,1058472920589369538),(472,14430134419),(474,124259176767671),(475,12618117929805699014681),(476,1058470171138973835),(484,9150666053678626570438),(485,131951999180830),(487,8855473096552094556231),(489,14429839519),(490,139103321989277),(491,1004416528571351070),(493,122058341539918),(497,846820506821127387566534443087),(500,16913031354),(501,833219263552225345),(502,1523832),(503,1121496924475826326),(505,98968060395688),(506,9150296712868308394014),(509,8486344548204064129174),(513,12483493912),(518,139103925919808),(520,1085468127255666827),(521,9150296695278270079001),(522,16912678936),(523,7626800098753644282063944331755574),(526,9335065925025665654937),(527,1121515618388508818),(529,8523418179786486702250),(530,1058448728514699406),(532,16376283314),(538,1139547610694828214),(539,129208120033446),(545,129205704024239),(550,15827743312240104103961),(552,14942313110800871997469),(553,711618222302248982),(554,138553498763357),(555,6715326464903554187289),(556,14966579290),(558,12987588777571517210712),(559,138548934877277),(560,307039356319764441765379588124),(561,8855256894083166822423),(562,131957436276960),(563,1121520015226691737),(564,68008792679818029053501463),(567,16712114357),(568,544992184123187247),(570,1999043),(571,15772401871),(573,136904298913998),(582,15168323762),(583,11946188883),(586,1058448728715944075),(591,139104932741298),(592,15772475619),(593,1916992),(594,8892402599207177117864),(595,11437274089914821189654),(596,15705358563),(597,124259243876499),(598,206716307021912),(599,1544801199621603384),(600,344407132494860754865074987664220571992216),(601,16980549813),(602,9298276029016866521177),(607,108202698242195238399959087),(610,9187519005028131373223),(611,3246919721736663646228),(612,16376414386),(613,9335174021863827734696),(615,7626800101776549316084055187292256),(616,9150449851754554531870),(617,16376414418),(618,873801144060690566),(619,9150449853955188408377),(623,9150548930945954291766),(624,15235440819),(629,9150666030035837517881),(631,16443531475),(632,16980582645),(633,16712114389),(638,131407546204387),(639,124258908332215),(643,8670843515787550220422),(644,1058448729051447435),(645,139104932954332),(650,931005871429635980159749652510),(656,1053925880050933791),(657,102816619479190),(658,1058448729051619497),(659,136903292018869),(660,139104060448981),(661,8781460923787441963176),(665,139103389278421),(677,111230362941568612470055025),(678,129208187412678),(681,101167351980179),(683,1819518576525467666),(684,76473228853040000707387482),(685,3800470679781707800623),(686,15168348338),(689,136903694672053),(690,8486344548204064129192),(691,6899906536868456636566),(692,15168381141),(693,96723216163142775775952961),(694,1121530463406276790),(696,132507191697589),(697,13724936101522781667380),(699,136904365793461),(701,139102651064498),(702,1135043460707328178),(703,139104932872370),(704,1139547609419595854),(705,9298276030114566709431),(706,544971292731129894),(707,1135043460707287218),(709,102816686727303),(710,25841342079002),(717,134155586724023),(718,75264192533143952200892568),(722,139103388999858),(723,554659404363929979563012718670),(727,16913465539),(728,134154512982199),(729,139104932921528),(731,109413957820551),(733,136903292051637),(735,116010826260627),(740,139103389049013),(744,596756922666754781139208569008),(745,1099006964489633939),(747,1058472919314014343),(748,3449143),(749,8781690606818346393735),(750,124259176693906),(751,3547439),(752,20871389240),(753,3318037),(754,1139547610694869174),(755,129208120066218),(758,3547417),(759,7896048737845358248074),(760,3383583),(764,963869287847886934),(765,132506654728361),(766,1851573),(768,9335174029561080250535),(769,8486344547653704138886),(771,3481903),(773,968376736504078475),(774,127243907094936548807204902),(775,13087752374),(776,849264348114804446113095409689),(778,23689961528),(781,3547447),(782,1121525513992978611),(784,16913317990),(788,3547457),(789,9335174029561080193193),(790,12215099446),(791,139104396075240),(792,1585333595798208599),(793,6899893026069574566044),(794,138554170409056),(796,3318087),(798,100617461899414),(799,102816619511962),(801,117659825176744),(804,139104932872402),(805,102816619290759),(806,3449175),(808,139104932921560),(810,3383643),(811,1139547611097473245),(812,8670974116327983480991),(813,1824012830304206914),(815,1425454),(816,3514721),(819,129208187412646),(820,1720501),(822,16175161566),(823,3449191),(827,1080977172749623354),(829,134155587018973),(830,24763703352),(831,6899906536317224304774),(832,102816619380886),(834,131404190376083),(835,1080944184179867760),(837,132506923385005),(838,1139547607003398312),(841,100616455315603),(842,16040878255),(843,963870386419859479),(844,9187577558973267247304),(847,139104396075177),(850,136903694655641),(851,972895730300870806),(864,4464548965584940310583),(866,554661821994100195746759786551),(869,8855405529915917942896),(870,3547201),(871,4464580488032076365849),(872,72846266976328511858794669),(873,16980517037),(876,626470506330048856379127873708),(877,15772393687),(881,1121499123834855559),(882,8265105228602035347534),(883,1004401684494221471),(885,14899863598),(886,626472622171621152805172609218),(889,136904298455193),(891,71937986182618902122774670),(894,842272097640358027),(895,9150670557828278436040),(899,132507124498605),(902,8781492451183856705675),(904,1013431974969450649),(907,7121285480151480778908),(908,9335065925025665376409),(910,98967590600871),(911,102264380407942),(915,102816686727334),(916,1008928922748723296),(918,80273610948698),(922,29058392086),(923,1139512971581694010),(924,252231819058208793),(927,1135006073687965820),(934,14362787926),(943,11437373169657520111641),(948,68008792688825782694953014),(1024,932341891634372743),(1026,12618009843414642122777),(1046,9335137992516180656288),(1053,6715317454404288167967),(1062,8191142586083341181063),(1070,8855401009271242760281),(1071,1117015866715603057),(1072,3383655),(1073,2941249),(1074,932341340871843994),(1076,1364647868610920486),(1078,1058470172145868939),(1079,9150621011627119288416),(1080,69518842983037269615321177),(1081,23018872888),(1082,71939572589096243238879400),(1085,29058670648),(1088,19260776504),(1089,3449209),(1090,544999333566095416),(1091,1071975473000079495),(1096,2892063),(1097,23689682966),(1098,3088695),(1103,4464621029226359300152),(1104,544999332492353592),(1105,3481959),(1107,100617260703894),(1108,35737282363430),(1115,1135012669817290778),(1118,1058448728514674830),(1119,1360143716006092842),(1125,8486430102296889712670),(1133,129206509101195),(1134,1044962122311000233),(1140,157233854013465),(1142,1022419930287661190),(1145,9335137999664885547210),(1146,4362330134),(1147,806210858115325990),(1148,1013431975439237273),(1150,8191327264457341853834),(1152,1013428124329910420),(1156,1008889887535603799),(1157,15705006261),(1158,292764765796057126),(1159,122601586933790),(1161,1134987379708313724),(1166,123709487841433),(1168,3383607),(1169,292764765796057110),(1170,292764214899187734),(1171,2810167),(1174,2810143),(1175,15704719384),(1176,3383639),(1178,3209985700644520189978),(1181,931005871429744064899861381174),(1183,9150593984536427307062),(1184,3514655),(1186,9150593972441799458873),(1189,1013412731167121555),(1191,15973753047),(1195,53332488683585),(1196,67103315912804819283296390),(1199,8191196638075298168971),(1200,1117015867252736089),(1201,1062978718233223343),(1202,932341340804694166),(1206,4362461222),(1211,1085494517078286505),(1214,1035945575462789254),(1215,101167352160422),(1216,396364600662286358),(1217,1917114),(1219,130857387450534),(1221,35737886253078),(1222,1008905284121591904),(1225,25841073643542),(1226,1139544861915750605),(1229,72544146395566073649102998),(1230,1085498366644265136),(1231,3481969),(1233,130857655943341),(1239,1693488165703065656),(1240,13872496542762679066649),(1244,1085463729074946190),(1247,4827795385799508359736052115824778),(1248,1058470169796796589),(1249,138550948733084),(1251,13872496542762075086873),(1252,13208332681418425950255),(1253,932333094467477639),(1254,9150670558927857172680),(1258,175929981149239),(1261,1139543212648317098),(1262,1139544862318485724),(1265,131956429406286),(1268,130853629173902),(1270,8633918497494601515146),(1273,16912924726),(1274,8892402627248079364297),(1275,8191327264457946112150),(1276,1013428127551529110),(1278,15772475614),(1279,131954280882240),(1281,13208413754460270772294),(1287,16175055055),(1288,100616656593031),(1291,1013431976378761369),(1292,13872496542762007986201),(1299,8486326530506415587462),(1306,1058448728581857422),(1310,139104060383445),(1312,15772401710),(1313,123709555220639),(1315,4464548965585007419447),(1316,783682963702538262),(1318,1896081970556502072),(1319,10551947485560401289245),(1321,1585320401323089945),(1324,16107044923),(1325,16107815098),(1326,29319808829440772280672285),(1327,3579078226246335963158),(1328,9298280536462033125488),(1331,14905527722240192970804),(1335,3579082729298489442329),(1336,4464621031976145272902),(1339,932341341543014542),(1340,123709823844559),(1341,9335124487216131858637),(1344,7896048723000072126550),(1346,3210026233591258038303),(1349,1544765462205054998),(1352,3514711),(1354,1396214294534086678),(1356,23018594326),(1357,396364601467592726),(1362,15772401839),(1365,626470506440742792031271133240),(1366,1135039063198007502),(1367,136904298954967),(1369,708176662587380121594640662619),(1371,123709958094937),(1372,1950088878576943126),(1373,8855473083357954695207),(1378,1288077325875011610),(1380,8671005664617938149581),(1382,307044495029306091031446962228),(1392,15503966415),(1395,9335151511563212128460),(1396,1022417731398590602),(1399,35738087710751),(1400,35737886253082),(1401,72846562344876531941646392),(1402,16175128798),(1406,102265051635847),(1409,391848905467682847),(1413,12483739702),(1416,12618009843415447429145),(1419,123709823844567),(1423,999917328870269063),(1425,8191178615430451503246),(1431,76473450479736795956920521),(1437,8191327264457341984921),(1440,76169411027718040785748122),(1442,1071983720075436198),(1444,157236001693727),(1446,698093680128679958),(1449,8523395679932774531207),(1452,11437787536557365993494),(1454,12618036865563303231567),(1457,76473450479738445694050464),(1463,4464621029226359300121),(1465,71939646596776408078729384),(1466,1139544862318362829),(1467,21476352065),(1468,1085496717980852429),(1478,1121496924475957398),(1485,1121523865061089449),(1487,12618117929806504124441),(1488,864788446912536744),(1493,1121528812796190873),(1496,1585335794821455960),(1500,227052842377241),(1503,806180071118413846),(1504,98967590600794),(1506,12953305118),(1510,73752739939530917873901651),(1513,1117015867454570701),(1518,15704965174),(1524,4612122915974116999197),(1525,563003285641371677),(1526,1080977172481187894),(1527,1116992773347090489),(1528,1058448728716075162),(1531,544988887400325145),(1533,4362330138),(1541,119311374639250),(1543,15973671119),(1544,396364600662286361),(1547,113812742463647),(1548,8670987650768647307402),(1552,999912930018713742),(1553,131956429013022),(1557,4827785482278861670450123736801302),(1558,1085498367852011693),(1562,292764215704494102),(1567,69521425950599287017750662),(1570,16175055023),(1572,7637740263871517638790),(1573,71939609680754869359984774),(1583,3800322043399670800406),(1584,138553498271835),(1592,8486511180284925698087),(1598,121509860958346),(1600,1071985919098724522),(1601,113262180835386),(1602,927847083938684992),(1603,1008919579114479680),(1604,131956428636239),(1606,16913121358),(1607,16913399920),(1608,15033409632),(1609,16913268832),(1610,138553498411087),(1611,138554573062223),(1614,69521499588903459315114023),(1617,47833118335007),(1618,391843407305424927),(1619,3800425643785433899033),(1620,12617969311018801094687),(1623,138552290271310),(1624,1080987069697146934),(1627,138554572914812),(1631,1121530463137374361),(1632,16913006656),(1633,16913268849),(1635,1008893185533534238),(1636,1080987069696950302),(1637,1080987069697228864),(1638,123158188138560),(1639,131956429291584),(1640,9150422813660022513722),(1641,108202661326189092844003375),(1642,16912728094),(1650,8191142586633432539271),(1655,436899197472727065),(1656,119311374639259),(1661,824256600088977543),(1665,113262583357504),(1666,123159128309824),(1668,7084369463005371957271),(1669,7084391984856363483200),(1670,102816283992218),(1678,121510397894802),(1680,1116998272919207993),(1682,138552290541665),(1684,139104395583661),(1685,9335124487216131694765),(1686,1139539913509036205),(1690,1013397337601654926),(1691,1080944184179867727),(1696,131947905630287),(1697,131955220553818),(1698,76472860120859546169360536),(1701,15503966383),(1708,35737886384170),(1713,16107962574),(1714,8670987641421523443850),(1715,13825220698),(1717,122607224742041),(1718,136353267253345),(1719,16175194339),(1721,123155503783960),(1726,16108044400),(1727,15034073178),(1729,131956429545631),(1742,1139543212648267957),(1743,136905372786861),(1745,15704768542),(1755,770141377353998358),(1757,1058472916629209118),(1763,12483543070),(1764,71939720343209862184943754),(1769,1008925627905581208),(1781,9298194954321929101383),(1799,711654513434615946),(1805,9150666047630171045977),(1811,9150593984536695742522),(1812,124806650757288),(1820,4612231007314452684856),(1823,869290946692645017),(1834,76171182144862937689759914),(1840,8671010152272834715817),(1842,106115422732318),(1850,1121521114201645228),(1853,810742502202212376),(1855,824254950418882710),(1861,8486430115490425069607),(1866,16106922043),(1867,131957100331120),(1871,623994324130717167960246534278),(1875,409853407164358685),(1876,9150620988537844391975),(1878,4464621031976145002552),(1891,123708548309145),(1893,14362820694),(1898,11476148271),(1900,1121530463808970936),(1903,9335124487214856773802),(1904,1085496716705767594),(1907,589329282504856493531709431974),(1911,99516540985494),(1913,1860019085119840278),(1916,122602056794142),(1918,113647329078528383396937784),(1923,15705309280),(1924,139104396075184),(1928,9187442420744721891414),(1930,10133970975),(1945,1080977173152276544),(1946,9335137998015013798062),(1947,12886425664),(1950,139103456207016),(1954,16913465464),(1958,391843957598109727),(1959,4612231005115496538168),(1962,544983388030165023),(1963,1080917242721591321),(1965,16913399905),(1969,3210026233591257882650),(1978,1135029709966155806),(1980,138554170064950),(1987,8597191663976556691608),(1988,75264635291046463315312792),(1989,2064618),(1996,15033909344),(2003,16107651169),(2008,131955221332032),(2011,16913186902),(2020,16644915320),(2022,15705358438),(2026,7158165463548002771082),(2028,15705161806),(2036,15436562534),(2038,1080949679992332315),(2042,2064570),(2043,1080966171660509242),(2045,544971292730974230),(2047,4868347815328519985975822887362648),(2049,11207712815),(2050,9334980339584811745358),(2051,8634098644228005576842),(2052,1288152102867239002),(2058,963870381855465495),(2062,70729798318347156907442311),(2064,1135020364117450849),(2070,16108044385),(2071,9298122867041077305433),(2074,9298122867039265316953),(2078,14899863738),(2089,8486466157489234174016),(2090,8781708649256550097035),(2095,9298167937122211668057),(2096,13825949774),(2098,16107651184),(2102,1085498367919120553),(2104,72541305106025881935552537),(2107,1085468127255675049),(2114,614076899472173896322188918918),(2122,5030631864864080928423537819074694),(2130,69520318997307479908802582),(2132,292764214429425686),(2136,4827785482278861670450123669446678),(2137,1058467422225785007),(2150,2066283055127776673814)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577073 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12144518cd32009 0x33bc12e870f0c2e 0x210455d877908c6 0x127a0fdc6c3104a) (w 0xf7412d83a3043a 0xa0a111c9311242 0x25424286bf19a6 0xddc3a682230d2e)) (q (w 0x1daa111c86103ce 0x1aa41ca8cef07ae 0xbac30f82230ee2 0x3cca111c3770e9a) (w 0x1ab467786f9090a 0x12740fd82230f52 0x1820fdc3770e9a 0xa2c0fd865f03e2))) (q (q (w 0x10cc1a985b304e6 0xe141d5862b03ee 0x11d40f781d709f2 0x38427884011ba6) (w 0x52c0a4810506ee 0x1d7c3bf415d82ba 0x75e2d584150082 0x20ac0828cef1ee9)) (q (w 0x20240a486c90296 0x12a20a4c15d06ee 0xed40ed85ef092a 0x4142d5814882bb) (w 0x154c1bb815c820b 0x37ac30883b68293 0x2b320aec85b0d92 0x7c6050844b0892)))) (q (q (q (w 0x5740fbc4a10b0d 0x13546868215020a 0x3fd42dc8f8b0582 0x120c404881b00a6) (w 0x140f387e31ad6 0x2e3bf80ff0016 0x34406589fd1f15 0x202404a82e104ae)) (q (w 0x75c49388048197 0x95c40d80d11bd6 0x2545df85dc81ff 0x5767c584a11012) (w 0x884119800b1681 0x3fc25085fd02ba 0x1c547c58ff5090a 0x344244880903ca))) (q (q (w 0x9d417082571036 0x11dc6f5400b8196 0x24c440289fd1f16 0xaf422f848b0cba) (w 0x161a065cff51f16 0x16207fc85b16b2 0x13cc27181c71902 0x4142b68b73042a)) (q (w 0x11320aec4a10b9a 0x3fc85886190642 0x12842fe815d10b6 0x95c7c58ff50fc6) (w 0x12142e681e7012a 0x40bc00587b90196 0x122440481e50e2a 0x30620ebc81b01a2))))) (q (q (q (q (w 0x6e410e849d092a 0x228c45f825f19a6 0x194c32785df0c36 0x211c6f58041100a) (w 0x32c24287f703ae 0x3e2c817800b0f72 0x34424481e50e2a 0x25412b8ff51036)) (q (w 0x1d84415800b9012 0x41439f89c1024a 0x3e2c7fa85fd01fe 0x4e2065c809012a) (w 0x61445e80ff8092 0x201432788a30982 0x197c24280431bd6 0x1f8c677800b0e2a))) (q (q (w 0x3e2c7fa881b1012 0x32da09cc84704ae 0x41439f81c9040a 0xedc1d1885b0b76) (w 0x3e2c7fa8a9907c2 0x7266f5809504ae 0x1fdc0e4855b0ec1 0x20ac23f847d0e2a)) (q (w 0x2024065849d0272 0x334c3b041d7908e 0x228c38a87f70392 0x20ac30b847f08fa) (w 0x128409c884703ae 0xddc4048f8b093a 0x10941c081228273 0x17340ec89c10c86)))) (q (q (q (w 0x20a091c3770bfa 0x11f401387151bd6 0x1d84005882b08fe 0x18644a08a910246) (w 0x202404a81390196 0x3e2c7fa881b06ee 0xdf421f834c8017 0x9040f8408381d6)) (q (w 0x3ae0138f8a8197 0x128433389af0991 0x97410e8185002e 0x4e62ec888304b6) (w 0x15b20e4caf50791 0x10dc0d081c90b2a 0x2d4c1a1828f0a9a 0x68625083770006))) (q (q (w 0x3672088c2270221 0x1b8c06441c986d6 0x93c259835a8193 0x4c40b086e683af) (w 0x12142f284a1005a 0x11fc3944131820a 0x12ec5e6832682c3 0x168426c80950486)) (q (w 0x11bc2ce86b9093a 0x11fc3b886a50522 0x76608284830e9a 0x1b9c0b08c2d1049) (w 0x4c4410832303b2 0x120c3a6847f0b9a 0x3c1a0ecc03f020a 0x172c25a41fb88fe)))))) (q (q (q (q (q (w 0x3e642d5856f2166 0x280c43086890b1e 0x856410882910de 0x11fc0fd81231f31) (w 0x11fc0e68f988443 0x8544e68e1a8447 0x120c2e683670626 0x143210ac48508fe)) (q (w 0xc8c2e682150446 0x386a10ac47f1042 0x16ac25a851714e2 0x208419182150a26) (w 0x88424e84a10086 0x764414894503f6 0x1d3423f83970802 0x4142ce41d98906))) (q (q (w 0xc8c10c84d903f7 0x2543d482751042 0x1d3423f87710d72 0x152c78342158906) (w 0x86626e882507da 0x167410c82750cf9 0x1ea435c8215020a 0x242432f84010ee2)) (q (w 0x7646b589610e9a 0x10d210ac48308fe 0xfb401f841503e6 0x24241ca885d09d2) (w 0x1d34204847f12c2 0x258410a81fb0906 0x11fc20081d91ad6 0x121465741d98906)))) (q (q (q (w 0x12143fa84850b02 0x10040ec87e9080e 0x120c3a6847f090a 0x78c13441d988b2) (w 0x190a0d3c1a70386 0xddc16081e3858a 0x8562e68c2c83f7 0xa2c5cd81b10e4d)) (q (w 0x6360e4818c8363 0x10841bb83b107f1 0xb0c00340a98152 0x180413d88528393) (w 0x14240748c8f05c6 0x99483280510f66 0x30438786cb0116 0x2d3205ac0b50d86))) (q (q (w 0x4194393850904e6 0x30438786cb0116 0x2d210cc0510f66 0x2d61bb821913fa) (w 0x86600b81db1d2d 0x65464782c70391 0x76c1888523144e 0x419410c80b505f2)) (q (w 0x128455281a8816b 0xddc3eb81690956 0x55c0d44219816a 0xadc019803b0bce) (w 0xce05a821903a2 0x197c30084eb0545 0x42c38e83d3035e 0x1ecc16482c3058e))))) (q (q (q (q (w 0x323c0cf82bf056e 0xc0c280b50342 0xce0198023000a 0x1c3c1648fed17f5) (w 0x323c15f87b3092a 0x55e1d886870077 0xada0d4c5391dbd 0x2fc432f8abb1b6e)) (q (w 0x22c05c806f0e1e 0xec34381a300fe 0x2d40ab848d0942 0x1be0cf82b68077) (w 0x42a03fc343086d 0x1400180b98592 0x20920abcc8f0076 0x107c0a0885320e2))) (q (q (w 0x15bc18f42198fae 0x142c42981190b22 0x220c10c83130a3a 0x1b0c13a82e50c46) (w 0x322208cc4010fae 0xb0c04381191202 0x40405f86a707fe 0x2d43bc837702ae)) (q (w 0x1bc3f8803b000a 0xafc3d9857b00fa 0x11442224087991e 0x143c33583a306ae) (w 0x130424e8167091a 0x275430f865510c2 0x1de441881010dd2 0x2aec074884109f2)))) (q (q (q (w 0x1fc05a88bd0cbe 0x2e405080330076 0x16428e850b10a6 0x21c19083390042) (w 0x1f42bd82bf0f66 0xc3eb8c8f102a 0x67c037803b000a 0x860d18d7c800b)) (q (w 0x128428e85330639 0xce29b820d04d2 0x1c3c1648ea70dd1 0x1be05a803b9576) (w 0x22c0578c350d85 0x214a043c0b50ef2 0x21c61f861d0b0a 0x2aec03782bf0f66))) (q (q (w 0xcc038853b0cbe 0xddc40a87d702da 0x67c05a8779191e 0x840028233043a) (w 0x1eca019c0531afa 0x2aec32f82bf12da 0x323c05a83d30cbe 0x138458f805480df)) (q (w 0xe001853b1aca 0x323c40a806f0075 0xcc001865f016a 0x14c0cf8021000a) (w 0x1fa001c3771afa 0xc002c1a10046 0x5a001cd7d0066 0x22542c840218942))))))) (q (q (q (q (q (q (w 0x209419e848a8047 0xee0ce86928067 0x156412833d08b9 0x1be2bf85a50549) (w 0xe52c80030f2d 0x173a03fc1890715 0xafc83240878d0a 0x8f40f840b5991e)) (q (w 0x19742c8848b1762 0x24d42fa85f11106 0x28423040b9958a 0x466050865a817f) (w 0x8fa000c0a10001 0x2841cf41578142 0x59e06f863e8143 0x3b2a061c07d0185))) (q (q (w 0x47c078416d9502 0x48623f812081e3 0x2d8a099c0510265 0x1f468e419f806e) (w 0x7c629e8ee68343 0x421210cc11f08d1 0xe4c0c1422180a2 0x89e2048ca68447)) (q (w 0x8ae3dc8bfb0e29 0x149c14085bf1815 0xa2c39f42358ac6 0x14640188114847f) (w 0x3d607a879c822b 0x1443dc81db00b5 0x3a445b42418f3a 0x47c120865f17e2)))) (q (q (q (w 0x9cc3ce81db00a2 0x66c058424181ea 0x1a040c281071226 0x1c5424a8ae90a46) (w 0x76c2c180f50482 0x9cc02887b90f3a 0x148c801865e8163 0x244c32580bd146a)) (q (w 0x1ee40ed8495020e 0x1c5207ac63f00a2 0x187c2f880f5024e 0x18fc0f080e905da) (w 0x3d602887b9038e 0xb145a080e90455 0x47c02881db02fa 0x2c4125823e8457))) (q (q (w 0x8fc78a826c847f 0x1443dc81db0456 0x2fdc42d422b854e 0x34343648455098a) (w 0x65c09b80ad03f6 0x76c393826d0292 0xddc1da80510f72 0x148a0cbc47f1056)) (q (w 0x4240838137200e 0x2c473a8d0d01ea 0xddc1da819704e6 0x8ac38a81db054e) (w 0xed42cc83fc832f 0x244c80385b70b36 0x148c3408109020e 0x3d40cb822b0e2a))))) (q (q (q (q (w 0x2c414582810e7e 0x2d0207ac273054e 0x2f448982c50212 0x3d40ed8051016e) (w 0x2c4140828b0e7e 0x2c61158715054e 0x6e40e588a90cbd 0x6144898109056e)) (q (w 0x2c42a987270b16 0x1ee40ed822b0e2a 0x121481040b180a2 0x3d601b80ea816f) (w 0x59c0dc85ab08a5 0x14404580b10242 0x65e0bf847f006e 0x14434080df0241))) (q (q (w 0x22f206fc19702fe 0x197c0cd80ef0c96 0x155a06fc17f01be 0x1741e180810bc6) (w 0x17a2040c23d01a6 0x1a3c4d880811772 0x103c04887390472 0x1944070899a8103)) (q (w 0x65e71481d481df 0x12320cdc443027d 0x5ac183816f055e 0x66c38f416b8e3e) (w 0x20652f80808337 0x161a051c0010145 0x431b41cb9ade 0x75617c80188003)))) (q (q (q (w 0x7fc10081b3065d 0x806210821a83ff 0xfda115c3771675 0x27e41988239803a) (w 0x1474285423f86ee 0x186c54a84288483 0x122c09686650ade 0x206c5f5880a825b)) (q (w 0x2582121c6df0f4e 0x1ae420083770426 0xddc8178d73067a 0x7cc33d42138d72) (w 0x84c2de84148493 0xddc1638eca8427 0x93e2788248849b 0x6c42b185f906aa))) (q (q (w 0x40d41bb874d1d96 0xddc3fc840112c2 0x3e640d8c2130812 0x93e127821a8427) (w 0x202c082821318c2 0xddc0d889610802 0x92c12985a08363 0xdc1bb8fb68427)) (q (w 0x3d12130c1b104b3 0x6c401b82610816 0x1440fd812084c3 0x9961bb874d1d96) (w 0x3432133c06104c1 0xed4090864311da 0x14406f856303b6 0x1dfa06fc14b06ee)))))) (q (q (q (q (q (w 0xdc2d582698016 0x65a137c0df04d7 0xd5c1d18669024a 0xc8c2e681f9005e) (w 0x3ac310802f84ca 0x9bc3b787e7007e 0x99423e80370126 0x123a049c0df0296)) (q (w 0x624669825f043a 0x99c0498cd481bf 0x11fc01b840104c2 0x6c401b84150362) (w 0x2fe1b680be8127 0xa92075c5cd1555 0x3407641118222 0x14413d8d028297))) (q (q (w 0x41920cbc4851ada 0x21483083951556 0x65c68184850b9a 0x52c2428d6d00a2) (w 0x4420cbcff50126 0x12845748149114e 0x1440428111892a 0x5261bb83b503b6)) (q (w 0xed40ed80510221 0x5240cb411186ee 0x9ec07541498296 0x15bc1d185b0832f) (w 0x194c3488b9f1432 0x2fda0d8c27b10f6 0x1c120fcc27b1e9e 0x1fec7cc81b10222)))) (q (q (q (w 0x1443d4882906ee 0x5260a48f070292 0x3fd46e380eb1ead 0xddc3a68bef07da) (w 0x4aa12fc0930292 0x12148308ff501d6 0x24c5f783ed04be 0xaac54540eb8292)) (q (w 0x17d41908ac5100a 0x173425081392162 0x96a095c279012a 0x1a44344861b1de6) (w 0x1b4c10586d884bf 0x98426d906484c3 0x97c2c984d90ab2 0x33bc3c5812b044a))) (q (q (w 0x3fd40498377178a 0x30aa095c279012a 0xc847f482618942 0x2542e688050696) (w 0xe4408c426784f2 0x271c1e0821f0aae 0x34c12d848b095a 0x17b430d865d0d12)) (q (w 0x99c32989310c22 0x9e4095848520c2 0x3fd458585bd012a 0x24c07583ed1e6e) (w 0xddc0a4874d00a6 0x12840c640eb9306 0x19741d1808c8257 0x982046c48b025a))))) (q (q (q (q (w 0x32c50c412d8b9a 0x34c2458bb1095a 0x24c42f6865d0d12 0x32e04a88050ca6) (w 0x2c0cb8b031845 0x24c20981f908ae 0x5245f783770e9a 0x34e55587788017)) (q (w 0x17343b5877f072a 0x10e4537419783f2 0xa9c0cb86111622 0x24c1bb874d03f2) (w 0xc840968810832f 0x25430888050696 0x7e40cb87e70ede 0x24c00584851ada))) (q (q (w 0xa9c1bb874d00a6 0x2e0a48bef01d6 0x5c04a821d1245 0x2fbc1bb874d17ba) (w 0x1be2005c00b0292 0x415426a41979cca 0x17f41a0837f03ee 0x7de2e684a1025a)) (q (w 0xe8c214856f138d 0x17d454d84d51106 0x441018b49009a 0x4022101c3770e9a) (w 0x197c03f86191282 0xafc0fb82250406 0x65c67787c50f4e 0x1a5c209845704f2)))) (q (q (q (w 0x5243a6809301da 0x65e00580eb06ee 0x1edc2d582bf10b5 0x9443b241f79032) (w 0x414c15f8dea8407 0x9e40658321025a 0x1d342d58203012a 0x2a2c40240cb86ee)) (q (w 0x32c6b3421f843a 0x7dc0298197090a 0x24c0a480eb0016 0x330415e84548197) (w 0x25413c808d081a 0x2c0fb85ab0406 0x24c0a4874d01d6 0x1e9a046c0cb06ee))) (q (q (w 0x2c065808d038a 0x17d425c8a4c8017 0x12143828ac5219a 0x4b441083230fd2) (w 0xedc1ee83210882 0x3c1c2dc85ab0c22 0x1dc404a82791016 0x14c049800b1052)) (q (w 0x2e1bb81490e9a 0x8da046c1830cbd 0x9ac3b740cb858a 0x5fc0d88cd481d7) (w 0xdc0288cc108fe 0x96401b8f4501d6 0x24b41db412d8016 0x18843f383231692)))))))) (q (q (q (q (q (q (q (w 0x11fc01b826b19aa 0x9c7a2825708fa 0x2c01b8259025a 0x2e00580371f16) (w 0x1a842dc82c90d55 0x2c04986b714be 0x1b244498bb0825b 0x2c35b8093025a)) (q (w 0x52655586c2825b 0x121c096800d0d2d 0x2c35183770d72 0x4b401b8414825b) (w 0x444201412d8016 0x522088c00b025a 0x1b1c04985cd072a 0x1acc356847f0d72))) (q (q (w 0x3484005812d090a 0x18545d841498222 0x44469081490d92 0x4b423f86b90d6e) (w 0x44600580930d5a 0x2c08882bf0805 0x2c497800b082a 0x44613982a28017)) (q (w 0x5b41398be90db9 0x1fec0ed8d0d04da 0x2c049847d066a 0xddc4048ecb0e9a) (w 0x526030800a825b 0x1fec52f81fb0db9 0x24c3fc810504ca 0x5b61bb8ecb0016)))) (q (q (q (w 0x47c243824d0259 0x9b47888b8d04ca 0x3b2c0ed816d0116 0x1e941bb874d0016) (w 0x367c005412d86ee 0x60e316812082db 0x8d20cbc11f0295 0x7ec0a441b186ee)) (q (w 0x2c08281970242 0xf147c3859e832f 0x1842dd82130496 0x7de005846f06ee) (w 0x7dc09082c100c1 0xb1436f42038016 0x1dbc40d821717d2 0xb1c0f287a71016))) (q (q (w 0x190c096809300c2 0x4140cb820306ee 0x4940a4412d8016 0x4141018643025a) (w 0x772092c00b06ee 0x33c4109412d8646 0x16ec2bb84a917e2 0x368a0a4c3770452)) (q (w 0x65e02981251b76 0x776005802d007d 0xd5422383eb1f11 0x2c049837709e2) (w 0x7d42508f068407 0x80c3f441f58016 0xddc27884b08427 0xe5453042178016))))) (q (q (q (q (w 0x16ac099800b0406 0x80c10987f68407 0x3182099c1330b56 0x1b9c23f813303ea) (w 0x2152099c00b020a 0x85c63085ab016e 0x11fc099829d02da 0x2c08281dd0dce)) (q (w 0x5b46a140b7832e 0x77437380b71016 0x2c082819708fe 0x49408b8486816f) (w 0x924030411786ee 0x2c099c4f106aa 0x65e2d58d2482db 0x190c092816d1df2))) (q (q (w 0x2c08283770362 0x2c082813283bb 0x11fc0ee81339926 0x4140d88643022e) (w 0x121a08bc00b06ee 0x6c61bb870304d6 0x11bc03082490551 0x2c08281dd8016)) (q (w 0x9d4439880483eb 0x243c408876f0646 0x7d466082690b56 0x2dc08b83770e9a) (w 0x77441540b7824a 0x41405b880b0b56 0x45c0d8847f0016 0x16ac77c40b7824a)))) (q (q (q (w 0x49408b816d04d2 0x4141bb80b70c86 0x2dc32181330016 0x2c08281b108fe) (w 0x2de1bb8117024a 0x1c540b681dd0c85 0x2c08282ad0b56 0x49405b848506ee)) (q (w 0x16ac6778714816f 0x202c0f28704822f 0x4ce0d6800a824b 0x7dc5e082bb00c1) (w 0x1441bb874d022e 0x2dc099800b020a 0xddc3a68133024a 0x57208bc0b700a2))) (q (q (w 0x1840d2802d0262 0x35fa016c485007e 0x18415f82690b56 0x1440058117090a) (w 0x49607a8117816e 0x9ac310812d0fcd 0x11f409280eb0362 0x24c08b803708fe)) (q (w 0xddc05b80510e9a 0x5b40fa8e7a8127 0x1adc08285ab0d92 0x27d2005c0930016) (w 0x39540fe40938b9a 0xe044f440b79a5a 0xa340ad40eb9346 0xc140b58510822f)))))) (q (q (q (q (q (w 0x70c05b41258026 0x82416d40b78b9a 0x814368412d8b9a 0x98c5a4862c8263) (w 0xb5a099c3770e9a 0x82c02885cd094a 0x25fa0adc00b0132 0x576005819d04fe)) (q (w 0x2c149846f1db1 0x1d8c362879a82db 0x41dc053816a834b 0x2c73f8a110822) (w 0xb9c7b18b0a82d7 0x3b2c03380f1001a 0x5d2033c0ed06ee 0x2de40de809303a6))) (q (q (w 0x24e25081d70772 0xf601e838312ed 0x64c46e81b503e1 0xddc25080b70c86) (w 0x97400d8062816f 0x3e449083df1952 0xb8c30f887308b6 0x6e13b89d50d82)) (q (w 0x1994654843b0c61 0x389c05c887b0ca6 0x1e043c7879b09ae 0x3b2c029878d0ec6) (w 0x3c24096406386ee 0xddc69486430412 0x52c2dc80628173 0x18c41dd80be80c7)))) (q (q (q (w 0x21ec32986651952 0x206404482770036 0x202c3b790150f16 0x18c3d3872b101a) (w 0x19c08783771d96 0x367c321401b8296 0x18e082837702da 0x6e6e380610035)) (q (w 0x19e00d82cd1fe9 0x1bbc42d905f14b9 0xddc76585ad0efe 0x2b1444882ee8113) (w 0x1dbc36f88191036 0x1441bb8ecb0112 0x8540d28f0701e2 0x82c01e852b05a2))) (q (q (w 0x2641bb85cd008a 0x6c02880ed0016 0x2dc0e2408980ce 0x26407680670112) (w 0x190a044c01b0016 0x2de16781531c7e 0x1140ad80b91385 0x6c044800b0132)) (q (w 0x1440d28e9500ce 0x2dc7cc83770036 0x2c04c837700ce 0x18400d8bc50036) (w 0x261c0e086428037 0x6740ae816b0076 0x4aa01dc3770b9a 0x6c24289830b9a))))) (q (q (q (q (w 0x6c2428d631fea 0x11cc1e38668808b 0x1147fa8d9d0636 0x11416a8ff4808b) (w 0x41b432c40459306 0x3fd44c18d290a2e 0x6c00580990b9a 0x18400d8d83008a)) (q (w 0x29c023867e8037 0x1c9c29181ff0846 0x5741da81db0236 0x2c1bb85cd033a) (w 0xb0c1638632808b 0x24c00b4047807a 0x3b402385af0452 0x11e00580990036))) (q (q (w 0x11c31982050e0d 0x2c04c85cd007a 0x40b2023c0ed0036 0x6c0768045041a) (w 0x11e023800b0132 0x6c2fe82290041 0x3b401e81e30043 0xddc00580990036)) (q (w 0xddc0f14067808e 0x8341648f8a8113 0x11402380670127 0x6c005809901da) (w 0x26741e885d0808f 0x4d409d80e501ba 0x190c0df82051372 0x6c1bb85cd053e)))) (q (q (q (w 0x17ec00580990076 0x2c04c80210077 0x41c1224067808e 0x190c0df85db02e6) (w 0x1c3425b8377061a 0x2b40b140a78b9a 0x19c6b140b78016 0x17f2023c047090a)) (q (w 0x262033c1790196 0x7ba01dc00b0076 0x2e6082824f03e6 0x45c031820d007d) (w 0x11c00d800b0132 0x42c2b38010808f 0x2fc42148077003a 0x17f411484a904a6))) (q (q (w 0x18e005817902fa 0x17341da80eb0951 0x78443a40bf86ee 0x190c0df80bf0197) (w 0x2fe03183770b9a 0xddc1da85250951 0x1dc2e2842881bb 0xd6426a896305be)) (q (w 0x1094026838102e2 0x5dc03183090952 0x39605f80dd0022 0x10c2075c13f02e1) (w 0x39c5e98569203a 0xac00e84d300da 0x200402681b302be 0x48c076837702e2))))))) (q (q (q (q (q (q (w 0x1d400580990036 0x440728123027e 0x3b403180bf01ba 0x11c00d800b0132) (w 0x4dc0978eee8057 0x17f411484a917e2 0x41c0b7406d8016 0xed40ed8cfb0c7e)) (q (w 0x32c073c00b06ee 0x1c341bb8643037e 0x1092065c5cd00da 0x3e618484a901fe) (w 0x1b4386819b02e1 0x6c02380cb0b9a 0x3fe015800b0132 0x3e4091801300e9))) (q (q (w 0x1b406585cd0e1a 0x26400d80470056 0x1ac1a2410b8016 0x1240c886f70052) (w 0x42c2ee80ff0156 0x1b438680cb01f2 0xddc2e6802b090a 0x11c00d800b0132)) (q (w 0x26405f80ec8053 0x90a015c01b0016 0x39c05c81d9032e 0x6fc01584850e1a) (w 0xa408281490c86 0x2c04c83770b9a 0x7ec014c0470036 0x23b41ac40498036)))) (q (q (q (w 0xc242548425009a 0x1341578a7680d7 0x48c1bb85dd01d6 0x12406e801100d6) (w 0x6c023802901da 0x161a026c00b0132 0x134055c2330592 0x41406e801100d6)) (q (w 0xa416080ed0092 0x2c04c801b008e 0x13609e800a8093 0x2ac0b882c90b5d) (w 0x22408280f9009a 0x1240a381010e1a 0x173402380290582 0xa600d800b0132))) (q (q (w 0x251405c81a70c69 0x6c02287a905d6 0x11e014800b0132 0x11c31981050ad5) (w 0x293c2f8861f0042 0x1ea41bb87fb0dc2 0x1143b887051016 0x2c04c801b01da)) (q (w 0x19c00d40478052 0x11c00d8089008e 0x12401e80928093 0x2c04c8045008e) (w 0x3c1a01ec0ed0036 0x26407280458246 0xf4076801b0016 0x7ec00d40478052))))) (q (q (q (q (w 0x4403580448093 0xf4023804901ba 0x6c005809901da 0xec053403d8052) (w 0x6c00580990042 0x45c0164021807a 0x6c00580990042 0x8347834021807a)) (q (w 0x5e408280b70076 0x6c00580990042 0x2092010c029007a 0x6fc073813102c2) (w 0x1b43868029131a 0x2c04c801b0042 0x112016c5cd007a 0x1b4386802901f2))) (q (q (w 0x2c04c801b0042 0x8601685cd007a 0xa601082b90035 0xa43218e610389) (w 0x8400580990576 0x38a014c3770036 0x1dc03484290566 0x161c2548bf11c1e)) (q (w 0x16bc400817109aa 0x18c0828295040e 0x3b401480110056 0x8415e82bf00a2) (w 0xa600580990036 0x53471f82b90c85 0x6c01082bb0052 0x6e005809906ee)))) (q (q (q (w 0x3d400d402182fe 0x7ec1448fd48053 0x59c18484a903a2 0x2c1bb83b503b6) (w 0x1e9c7aa88188057 0x323404f83230106 0x1d3423e80370c42 0x6c090802b0306)) (q (w 0xb601483770042 0x1884017868b074d 0x1bf43218c7d007e 0x10b408282c10936) (w 0x1d340c1809f005a 0x4840aa80290056 0x11f401b800b06ee 0x1c5a015c0210036))) (q (q (w 0x11fc71f82bd0576 0x2e00d800b02b2 0x17dc303804103d9 0xa4005865f0266) (w 0x6c01b802b00a2 0x11fc01b8cd50042 0x14c4095400b8036 0x860058aa48037)) (q (w 0x260a014c00b15e9 0x1cc53c402b804e 0xbe0148d62805b 0xba01bc0210cbd) (w 0x2c570402b8056 0x1ab2015c02b005f 0x2c2e7403b876e 0xfe09c8622807b)))))) (q (q (q (q (q (w 0x1163cd86310f19 0x11e32f800b1a95 0x632024c00b156d 0x2c610404d8a5e) (w 0x188c4418efc80c7 0x19e00584db05da 0x7aa034c3a101f9 0x14bc038406b861e)) (q (w 0x343c3406d9306 0x24c44ea8b5d0ec6 0x18c4332865d0c52 0x12240368ecb1c4e) (w 0x1b60158fe907da 0x1b43c6806b0e6d 0x1b63c28ff51306 0x1e2c21e844100d2))) (q (q (w 0x34641406981e2 0x3426b8066801b 0x11ac0158fe907da 0x3f4034878d1fea) (w 0x1e2c21e844100da 0x2bbc520400d81e2 0x360058983001a 0x1a64ee84ef1e69)) (q (w 0x1bfa006c00d17f5 0xd444e6406d965e 0x164a03bc5170c5e 0x145c036408384be) (w 0x1a7c714406d8016 0x24e2038af28113 0x26606289f700b1 0x3042006c00d1e6d)))) (q (q (q (w 0x1f410040a78816 0x9041ae821a8157 0x2e600589fc816f 0x71205fc00b1889) (w 0x2c24940cb804e 0x71400d8d4081bb 0x202c3f385ad1036 0x6c7fb40e38b72)) (q (w 0x1e343c381c51fea 0x1c72065c0cb01c6 0x14458540e38332 0x2c57080ca81cb) (w 0x39e00584968197 0x3ae2dc8fa71015 0xff2076c86903d1 0x1de005852f00ee))) (q (q (w 0x1b603b801d00d9 0x1de7fa82d301e1 0x714078c00b0cd9 0x419540eb81d6) (w 0x604f809b012e 0x69204bcc0f1d95 0x47c7fa807105a6 0x14ec075806100a2)) (q (w 0x2c04c409b838a 0x6e424e80ec8133 0x3fd404c81a914f6 0x1e5c26d87850a72) (w 0x197c0c480610f36 0x91c06587930136 0x27c76580910d56 0x22c02880eb0ec6))))) (q (q (q (q (w 0x3b6075878d0cee 0xcc406282390131 0x20204cc00b00b2 0x1e6c3558cd104f2) (w 0x29ec29980988103 0x10e402240c58a72 0x3147658e2707ba 0x199433a84bd093a)) (q (w 0x3fd404087350ca6 0x1843c687850f16 0x19dc3c9865f0312 0x1e5c26d878d01da) (w 0x1d8c04d80610f36 0x32c075879300a2 0x40c32f4045838a 0x32c3c98077188a))) (q (q (w 0x3ac02280510ec6 0x285c76540458016 0x11404f82f501b2 0x1de00580510ec6) (w 0x1d8c03b80211491 0x8606580510f26 0x405415880d91239 0x1de02280511616)) (q (w 0x25a040c2790105 0x107420180810816 0x2c2c03b80450a72 0x16e43e28ff500a2) (w 0x3fa41f684db0042 0x4182010d0650196 0x419401080778732 0x20613c85928043)))) (q (q (q (w 0x20e004800f0249 0x1147fa82f31059 0x1ac79e40978042 0x11404b8ff5009a) (w 0xfa2022c0610042 0x114184830511e6 0x864c180210a5e 0x10e0a180431891)) (q (w 0x358c022c00b2079 0x194c30d807e812f 0x260c078809680ff 0x32e00586ea8137) (w 0x100a06cc02f1ac5 0xffa040c3ed0102 0x2c4ac40eb8016 0x35600580d481db))) (q (q (w 0x11da07ac00b1591 0x2c50740f98016 0x3fe00588fc81fb 0x3722081c00b19c9) (w 0x2c47c41058016 0x43e00583608217 0xe208bc00b10d9 0x2c4af40398016)) (q (w 0x2ee00580ba8237 0xf6a08fc00b0e21 0x2c42641218016 0xc600580308247) (w 0x21a092c00b1645 0x2c08a40878016 0x2e00580ee822b 0x39a010c0211b8d))))))))) (q (q (q (q (q (q (q (q (w 0x3be01081510db6 0xc240078305137d 0x2bf4432412b8a72 0x1941f640438086) (w 0x3b2c0c480b50806 0x1074021865f1fd2 0x544028812b07aa 0x39a021c0ef0042)) (q (w 0x290c215806580e6 0x144307802102a2 0x1a2404040738136 0x102c1db84db1262) (w 0x418420183ed0646 0x1cc7f48ecb016a 0x260c04d80ef0086 0x67c4e640439fea))) (q (q (w 0x14bc28b802102a2 0x3fd4021809b1306 0x5bc84a402180c2 0x1ce29d865e8087) (w 0x197a040c1cd0cbd 0x79c2a1404f809e 0x3be34a865e8137 0x197a095c1e70ac9)) (q (w 0x79c625412d982e 0x40e081865e825f 0x174a098c9650cbd 0x79c301413383ce) (w 0x4de0f38f34826b 0x197a05fc0bf0cbd 0x79c4f6411b8236 0x4ee0f38ba08273)))) (q (q (q (w 0x197a05dc1e70175 0x48c32f406380c6 0x4f60f383fa8247 0x197a0a1c2230cbd) (w 0x4432f4147864a 0x7e00f865e8023 0x1a20a4c3d30cbd 0xc24041406983ce)) (q (w 0x260c05c80208107 0x346e3402181ca 0x2fc04b400d8042 0x52e0108f3681cb) (w 0x20c08a838500d9 0x24c7cc406d8a5e 0x145c12b806d0e9a 0x25c0a582770a5e))) (q (q (w 0xc8404580ea80db 0x6244e4806904ba 0x4dc24e8fe900fa 0x1fa2034c0e5012e) (w 0x1d34049882119a6 0x2484430806d00d2 0x95c4ea82770c3e 0x4dc24e85170a5e)) (q (w 0xfb40a5809701ca 0x1b6123809880d3 0xea034c0691fe9 0xc6c23c403ba0a6) (w 0x12ba04bc0e7021e 0x1b3a072c3b70816 0x3fa4832840309b6 0x95c38c894f0e9a))))) (q (q (q (q (w 0x1a400680730106 0x39e52d814b04ee 0x39c7f484710295 0x102c4a7874c81cf) (w 0x1bb45798ec70806 0x20c79b82e70a52 0x84073852f0a2e 0x36006806904ae)) (q (w 0x3fd2010c32301c9 0x2da006c3ed001a 0x53c081406980fa 0x36030800c8107) (w 0x32030c33f01a9 0x464341400d8056 0x2de03e80dc8057 0x2a006c00d1305))) (q (q (w 0x4144be400b803a 0x2c2a00ec1bb00c6 0x25840db400d801a 0x86a031c8251042) (w 0xd9206acc0b1a3a 0x11403b40e5872a 0x3c40424045a0ca 0x1922006c00d008a)) (q (w 0xa9c006404581aa 0x39e15f800c80ef 0x32075c2b90019 0x71c00641038586) (w 0x43e0e8800c820b 0x32040c0810019 0x424006411589aa 0x46615a800c8213)))) (q (q (q (w 0x32080c1010019 0xb240064107820e 0x52e15b800c826f 0x320a8c1db0019) (w 0xabc00641538466 0x56e163800c82ab 0x320aec4ff0019 0x141c006415f9296)) (q (w 0x58e291800c82c3 0x320b5c2bb0019 0x3cc006412b8256 0x5b6685800c81e7) (w 0x320b8c59b0019 0x172400641738e4e 0x4ce099800c82eb 0x3209ac1350019))) (q (q (w 0xaf4006411b8236 0x4e609c800c82fb 0x320bfc63f0019 0x125400641838c66) (w 0x6462b8800c831b 0x32090c1210019 0x34ac006419383e6 0x66e340800c832f)) (q (w 0x184202dc05b0019 0x594006407780ee 0x676342800c82cb 0x320cfc64b0019) (w 0x242c00641a58b6e 0x6b6255800c834f 0x3209ec13d0019 0x4400641438286)))))) (q (q (q (q (q (w 0x6c61da800c8023 0x3203ac0750019 0x7c00641b38c16 0x1ee03d800c803f) (w 0x32059c0b30019 0x59c00640c98192 0x236046800c82cf 0x320dac1c90019)) (q (w 0x2c40064087810e 0x2c60ad81b4801b 0x6413b8a85045d 0x12a45ee84a31b46) (w 0x9dc49a874c836f 0x2f746d18019043a 0x6f67e480170946 0x1d600c80750089))) (q (q (w 0x32e05f80cb1ac5 0xde402781430259 0x46608c80168287 0x46a0dfc077076d) (w 0x87409181150356 0x48e01b80848237 0x23409680250039 0x52402780110262)) (q (w 0x9603a8f8a803b 0x55400b404f8952 0xba43b240758102 0x7c01b81b68103) (w 0x7e03a814b043a 0x6f203ac5a90f71 0x7e00f80e9006e 0x92046c4f30d31)))) (q (q (q (w 0x7c01e807301de 0x50c08c8146803f 0x7c0dd8011003a 0x7620b87788023) (w 0x136c08d8021125d 0x3f646be8bdd04ee 0x3f2400b84a31f9a 0xdc00f81490e9a)) (q (w 0x24ba012c0bf0022 0x9dc26d80210106 0x3f640b28d7d17ba 0x32c7e484a31f9a) (w 0xdc00881490e9a 0x4600f80250212 0x4200fc03b0f6d 0xdc0274011817e))) (q (q (w 0x38a2008c1230022 0x42010c9db0206 0x2acc40c4011808e 0xde1cc8e8a804b) (w 0xee00882770546 0x8a023c0df07c1 0x8e1c5840b04f2 0x20a2039c1850221)) (q (w 0x129c359406380c6 0xc8c02340839d16 0x32e0a689ca817f 0x1a5c66588f51991) (w 0x31c09a40df80d2 0x56c04380690192 0x64a063c0110172 0x3be21a80c981c2))))) (q (q (q (q (w 0x3bc06f8dd30709 0x84206fc0c700d2 0x3bc06f8111932a 0x4ba063c4f1018e) (w 0x4429b84a1066e 0x95418b886e81bf 0x221443888a08233 0x144c2e5856f099e)) (q (w 0x1f409b80250232 0x188c441861f0be2 0x332c1758625133e 0x31c690800305f2) (w 0x4661908980804b 0x14dc2508dbb025e 0x46e3a680530022 0x1c3c3bc8abb1e99))) (q (q (w 0x332c1188365072a 0x46421b41239a42 0x5d40cb80070332 0x14dc2508dbb0236) (w 0x1d3434b89610246 0x31c0298011004a 0x36740ad8088804b 0x1eba044c04d00fa)) (q (w 0x1ea43d186ad044e 0x1dc40241198df2 0x1c1437a88cb0e26 0x4644c585bd0d46) (w 0x2243a686970036 0x31c6908053004a 0x1d9417887ae8037 0x23a428a40258df2)))) (q (q (q (w 0x50449d89950ade 0x187c2f880270802 0x37417586231106 0x9c0a2802500fa) (w 0x440638d210036 0x1ac0c9804c8113 0x6c06380890006 0x9601286ac809b)) (q (w 0x1c4a044c98b00ad 0x262c387870b113e 0x22669080250112 0xa8401a8d4501b9) (w 0x1343a686970112 0x31c008801b004e 0x6e4074817e8037 0x4846638d5915e2))) (q (q (w 0x3c5409e40358022 0xd4026c27307ea 0x89c42040358022 0x1c3c41286c31006) (w 0x48466580350006 0x1260248592806b 0x49c04580e90335 0x27fc09040898252)) (q (w 0x12206ec01b01e2 0x224385871309b6 0x187c31185f11106 0x1b6c06e804d05d6) (w 0x2e401a80110006 0xd6063801b01e2 0x414c3db80a70f49 0x16a024c6f90d5a))))))) (q (q (q (q (q (q (w 0x227a026c01102a2 0x1c0402b871307ea 0x124026870f0e16 0x6c07880b9006a) (w 0x9d43b5401b818e 0xfc17540358d66 0xd2464e82a2807f 0x3324175861f0be2)) (q (w 0xc00880b9004a 0x1266438002804b 0x15e0088c9d1325 0x10541588275050d) (w 0x15e01a800300ae 0x16e35182750de9 0x6c012804900ae 0x24485240258172))) (q (q (w 0x12637c87650d5a 0x9202bc0910829 0x317c385402581e2 0x444c586a30dea) (w 0x9d405f86be8123 0x19bc32685d90022 0x1aa41138774814f 0x4a42fa80a70ee2)) (q (w 0x1a5c048803500b6 0x4402480250e9a 0x86485240258172 0x24600886f90eca) (w 0x262c05fc21913e5 0x2e401280910036 0x1ad2063c01b19aa 0x20413a80a7019a)))) (q (q (q (w 0x4a42fa85f10c3e 0x31c01a801b017e 0x16c01280b90122 0x9405c8091018e) (w 0x1ebc03f801e804b 0x2204044401f8d5a 0x7a40dc816680b7 0x5e40bb818505be)) (q (w 0x1fe008812b02e6 0x181c03f827300b5 0x3ec202dc0890bee 0xe64090407f81e2) (w 0x1fc02d80f10e1e 0x6e012801b0172 0x4402480291995 0x1260898c34804b))) (q (q (w 0x63c7c481930995 0x2065bb805b89e2 0x187c0408d211315 0x1a5c09481a70be2) (w 0x206012801b0032 0x23a048c01b0031 0x3de400a837b043a 0x6c04080910e9a)) (q (w 0x1a5c0244081804a 0x1a8c37a8091011f 0x9600d80250102 0x2f72040c01b0945) (w 0x20600d80810a42 0x1bd43518079011d 0x6c01280810df2 0x4d40ca871c804b))))) (q (q (q (q (w 0xf9c0e5815b02c6 0x5740d08b17155e 0x21c0148d6f0322 0x2060a88011007a) (w 0x6e00d80850049 0x64012c0f11995 0x194c10e8ab8810f 0x414c0c48805002a)) (q (w 0x9479980290f5e 0x1d3468487650022 0x9635687a9010e 0x195c5ba82110435) (w 0x1ec47d8807509e2 0x1d3203ac02500fe 0x3ec40148079003e 0x9403a87b700fe))) (q (q (w 0x4f200fc0110eca 0x3cc05c8e7515d2 0x5440c6801102b6 0x7c03f8084804b) (w 0x4476a814a803f 0x1a464a800280eb 0x11ca034c069191a 0x374c51e850b026e)) (q (w 0xf421a80ef09fa 0x1b9402f40798bca 0x1a403c8c970fd2 0x20a4437860c80bf) (w 0x443b88c711042 0x188c05c806981ca 0x348400f800305d6 0x6fc429407980be)))) (q (q (q (w 0x1de4361807f879e 0x8c40298365072a 0x7e442940878022 0x8c404380e50d86) (w 0x1e43a689610172 0x17e008801f00be 0x1e64f183990005 0x1dc4024c0950091)) (q (w 0xcc1ca80878d72 0x111c31385a70cc2 0x10046e98ae705da 0x16c139829d01c2) (w 0x1d3400f84f10206 0x17c556805f00f2 0x188c0ea80688067 0x348400f800305d6))) (q (q (w 0x1243b540338066 0x35f404383950d66 0x7c02f80330e9a 0x12607880188067) (w 0x384200887307c5 0x1924139829d0746 0x87a02dc74d00b6 0x9d404a8015045a)) (q (w 0x35bc02d8f7906f6 0x3c43a6803d0322 0xcc014801f0092 0x2542f0808280b7) (w 0x16c359876b006a 0x7c024874d0022 0x192201ac0330052 0x2a441f086350746)))))) (q (q (q (q (q (w 0x9d4191825d0c32 0x1dc46388821012a 0x1d3401a86b90fd2 0xf40148d6f0092) (w 0xcc00f801101e2 0x1260248032806b 0x6fa02dc0f10065 0x3f247ec892f0646)) (q (w 0x14c2de80291f9a 0x1d3402d8bdd1f16 0xce01980350092 0x444077403588f6) (w 0x77c20a404989e2 0x1d34024805b8082 0xcc05c801f006a 0x1244f940358022))) (q (q (w 0x1fd201ac033006a 0xc1cc87ed00ce 0x19e02082a280bf 0x3c403e802700bd) (w 0xd46908033003e 0x1fc01b892480bf 0x16f40088053012a 0xbac43184be806f)) (q (w 0x1b1c36186bf09b6 0x4402d80370d66 0x8409d854e806f 0x4428b806b0da6) (w 0x10449240218a5e 0x8420a80950022 0x9c02f874d006e 0xd46908033003e)))) (q (q (q (w 0x100405b84de806f 0x16e3be86a916de 0x1dd402d80f10ef1 0x7c01a80370172) (w 0x47400a40338066 0x640bd874c802b 0x6d2019c033003e 0x3b401ac163032a)) (q (w 0x63400880c10176 0xde05c815b02a2 0x18c57480350071 0x9405c80370362) (w 0x7c00d818d02b6 0x1ba01ac03302a2 0x9b40839007035e 0x6cc060813902c6))) (q (q (w 0xcc0a8801b0022 0xcc01a8084806f 0xe61ca8c90806b 0x16e00681210006) (w 0x189c330803900a9 0x9b4080827305d6 0x3409081510336 0x7c019803500b6)) (q (w 0x3b540bf40398036 0x17e574810900ab 0xd402d81b10072 0x44019801f0036) (w 0xdc25481b0806b 0xe601980f10052 0x5c42be859901fd 0x41c0b49007034a))))) (q (q (q (q (w 0x30409c816304da 0x16e0a880110366 0x18e0d88d6f0079 0xe400d80f100b6) (w 0x2c201ac033006a 0x88405e8163032a 0x6740a8818d004a 0x133402f8162804b)) (q (w 0x9401b809b0362 0xcc00f801b007a 0x1cc13640258022 0x44060803782c6) (w 0x2ba401b403982a2 0x5440c680390362 0x15400840378022 0x2ba480381628073))) (q (q (w 0x6c401c8109020e 0x6c012803700b6 0x18a00dc033003e 0x6c01a80330102) (w 0x4ba00fc0f90037 0xe341998b4501c6 0x12842d2855d032e 0x14e41bc81210022)) (q (w 0xfcc1a085d6804b 0x5d408b8197022a 0x9629c84a1004a 0x1ecc3d780a50f6d) (w 0x1c2a019c6ad0eca 0x7412e81891316 0x187c31189211106 0x3484019869705d6)))) (q (q (q (w 0x7c00c401d8e9a 0xbe017801a806b 0x15fc324815301a9 0xd4017801f0952) (w 0xd4008802f003a 0x7600d83790242 0x7600e80fd0035 0x330201ad0a90829)) (q (w 0x15c01a4037803a 0x741bc812113e6 0x7466a801b006e 0x7c017804e803b) (w 0x1ec46d8ffe806b 0x12c3d4816d081e 0x44019874d129e 0x1ab41bc8121003a))) (q (q (w 0x14e401780350f6e 0xe24529401d8036 0x8c30c856f0cc2 0x843a687a90716) (w 0x14e43d3801d00e2 0x62401a87b70d5a 0x4843b2802f0f5e 0x128c008801b06f2)) (q (w 0x68c00d401d9982 0xce75489248047 0x155c0c386390659 0x2494450805d077a) (w 0x2541ce84c7186a 0x6fc03b83dd0816 0x4404a80330816 0x48401780351a42)))))))) (q (q (q (q (q (q (w 0x74029801b06f2 0x15cc1b7802a806f 0x16142028885047a 0x624756889f09b6) (w 0x1aec36386c30d7e 0x44011874d006e 0x48401a8d21005e 0x74029801b06f2)) (q (w 0x2bcc01940238b7a 0xae3a68517012a 0xac36380930d71 0x8428b874d12c2) (w 0xd4690801100e2 0x741bc8121005e 0x86011801b0a72 0x1c426f889f01a5))) (q (q (w 0x14e401087750efa 0x48401780351a42 0x8600e801b06f2 0x48400c80150e99) (w 0x8400e801b06f2 0xde40908bdc802b 0x3e2c00d8021002a 0x3c46b14015803e)) (q (w 0x76232803c8037 0x323400fc3990169 0x5407c80f101ce 0x23200ac015038a) (w 0x33c3824021862a 0x19d42ec80468047 0x2d2439a85f50ca6 0x443d187af20a6)))) (q (q (q (w 0x9dc11d402b813e 0x255c011402f9316 0x1d34008802b013e 0x90466484471962) (w 0x1004210838701ea 0x2e400a84350192 0xae0018cc30047 0x27c00880411325)) (q (w 0xac66a89f30e9a 0x3302011c0b90046 0x1ea43d98c85004a 0x1640878c808057) (w 0x6b429980df0086 0x1629b84a1000a 0x1d340298ca31b75 0x940158cb1000a))) (q (q (w 0x9dc01f40058046 0xbe43a6809f1e8a 0x14c6dd802b000a 0x1600289f30046) (w 0x3fec012c23b0021 0xce01d885e8057 0x250426081cf0001 0x22fc30286090cde)) (q (w 0x211439d8ea91032 0x6a40dc80d706f2 0xcc062806d093a 0x8c00a802b0116) (w 0x60088ccd000a 0x27c7fd809f0049 0x1400080258e9a 0x28a000cccd0046))))) (q (q (q (q (w 0x3ec07b84bd0316 0x44366858d0cea 0x6a40dc801501a2 0xf64062806d093a) (w 0x22c3ba871b002a 0x18c422481568057 0xe6c36686650d22 0x23d4015874d127e)) (q (w 0x1dd43be84db17da 0x333400087710ede 0x16f4011800500a6 0x136c30686228003) (w 0x1c4c17581890057 0x1be437a84d10e16 0x4400280230002 0x2aec7a6874c8003))) (q (q (w 0x1c3c001877909d6 0xac31040038022 0x3d1413b82eb0082 0x44f98cc10022) (w 0x601180050006 0x4841bc804d1995 0x409083791992 0x1841b1872c8003)) (q (w 0x41428d8ee10a1a 0xe29780151782 0x143403083631225 0x1cfc082851b1dc2) (w 0x14bc05480030b56 0x5421086a51756 0x3d1413b80668007 0x2011c011000b)))) (q (q (q (w 0xc474f400181e2 0x29e4443809906ea 0x8405480c30a72 0x8605c8015085a) (w 0x84015cca50e99 0x5421680ef0082 0x11ea010c0b90022 0x104010802b0006)) (q (w 0x10b407780b90022 0x10b407789f3002a 0x1b52001c001002a 0x54008811f1d4e) (w 0x1d943d787a70312 0x8600080270022 0x9400a841b016d 0x840018001004e))) (q (q (w 0x1dbc316883a804b 0x9601080250057 0x5420d823f0059 0x1d3404f802e805b) (w 0xb60138011005a 0x9401680270045 0xac00080030042 0x134415140038042)) (q (w 0x62437c80010092 0x1bd40298dbb0e16 0xc66a80110006 0x22c47a8fb08003) (w 0x181c0f6818502c6 0x4841bc80890bee 0x48407883cb0022 0x56c34640018002)))))) (q (q (q (q (w 0x5408184f1197e 0x2aa001c0011f16 0x54c02284210016 0x2e00a857f0c92) (w 0xe0008003009d 0x5a005c4a90015 0x667e480190302 0x400c80010945)) (q (w 0x368c0008bdd0006 0x404240038002 0x3d6c64940018006 0x6601480d88007) (w 0x2e00c801d0015 0x5840b7810700e9 0x12c03681a9021e 0x14e400a80af018a))) (q (q (w 0x8f40508a66803b 0x221444f890d077e 0x2514437882118e2 0xe8440e87711052) (w 0x2c66785bd00a6 0x291a010c0190022 0x386c42986e9089e 0x8440a8779104a)) (q (w 0x2c6b18ccf003a 0x2f7200ec001026e 0x5c7e4810d11ee 0x2c00e8ccf002f) (w 0x3a7a005c0190022 0xa00ec5390166 0x2e07880038016 0x27427881330089)))) (q (q (q (w 0x12a40018f8b0022 0x5a010c0190016 0x640108d050016 0xe00180fd0022) (w 0xc0a7810b00c9 0x52005c0150002 0xe00080030de6 0xc660800513e5)) (q (w 0x3e2c00580110172 0x38e43fc40038016 0x34142d5880b1032 0x36c115815b001a) (w 0x67c0d28d35024a 0x9cc1448221000e 0x18f41bc8109020e 0x4840cd826d07de))) (q (q (w 0x40018151015a 0x6c0e24001802a 0x3e425140038002 0xe00082e10006) (w 0x405404f85ab0ed1 0x1d3464789930732 0x1440e280270082 0x56448e80e719aa)) (w 0x4400080150006 0x83c0b58182800b 0x400180eb023e 0x2c005002a)))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,1589440),(1,1835202),(2,1589406),(10,1589400),(14,5111761502371107657558937983664262),(15,16107708495),(19,15772475617),(75,623996742093036881457364336796),(101,932351236409335943),(115,2072769),(120,1974507),(124,1925327),(159,1917123),(175,123705729687699),(190,1581213),(226,1917121),(563,1121520015226691737),(1606,16913121358),(1691,1080944184179867727)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2577073 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (w 0x72003c01f0001 0x57c0038c8d0196 0x56407381c5000a 0x25c00080150006) (w 0x714013846701ce 0x5f400a800302b2 0x24000c001000a 0x1600780008007)) (q (w 0x1ef2003c0130001 0x400180071a6e 0x3c409f4003800a 0x4fc07c80010006) (w 0x2 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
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
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h6 h7 h8 h16 h24 h59 h61 h94 h95 h109 h123 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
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
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2577073 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4119,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z1181 u95 95),Z2223,Z3524⟩,⟨(R Z484 u2 2),Z1424,(R u127 Z2425 127),Z3832⟩,⟨Z647,(R u34 (R u1 Z1669 1) 34),Z2733,Z3970⟩,⟨(R u82 Z914 82),Z1999,Z3003,Z4050⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4135,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1248,Z2259,Z3615⟩,⟨Z534,Z1443,Z2525,Z3918⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),Z1746,Z2789,Z3987⟩,⟨Z963,(R u40 (R u8 Z2031 8) 40),(R (R Z3120 u123 123) u128 128),Z4066⟩⟩,⟨⟨⟨(R (R Z299 u66 66) u72 72),Z4154,(R (R Z299 u66 66) u72 72),(R (R Z299 u66 66) u72 72)⟩,(R u18 Z1308 18),(R u61 Z2295 61),Z3683⟩,⟨Z557,(R u94 Z1532 94),(R (R Z2620 u55 55) u59 59),Z3935⟩,⟨(R Z774 u95 95),Z1791,(R u127 Z2852 127),Z4017⟩,⟨Z1052,(R u34 Z2135 34),(R (R Z3203 u30 30) u64 64),Z4082⟩⟩,⟨⟨(R u1 Z420 1),Z1369,Z2354,Z3762⟩,⟨Z614,Z1606,Z2680,Z3952⟩,⟨(R u18 (R u1 Z833 1) 18),Z1888,Z2948,Z4033⟩,⟨(R u94 (R u82 Z1113 82) 94),(R (R Z2196 u47 47) u59 59),Z3341,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4123,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1215,Z2230,Z3542⟩,⟨(R Z511 u66 66),Z1428,Z2435,Z3858⟩,⟨Z658,(R u98 (R u65 Z1695 65) 98),(R Z2747 u125 125),Z3974⟩,⟨Z935,(R Z2007 u104 104),Z3017,Z4054⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4139,(R Z139 u68 68),(R Z139 u68 68)⟩,Z1268,Z2266,Z3619⟩,⟨Z542,(R u61 Z1465 61),(R u34 (R u18 Z2551 18) 34),Z3923⟩,⟨(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47),Z1766,Z2802,Z3996⟩,⟨Z969,Z2077,(R u63 (R u61 Z3126 61) 63),Z4070⟩⟩,⟨⟨⟨Z343,Z4158,Z343,Z343⟩,(R u82 Z1323 82),Z2330,Z3701⟩,⟨Z561,(R u94 Z1536 94),Z2630,Z3939⟩,⟨Z806,Z1795,Z2898,Z4021⟩,⟨Z1059,(R u98 Z2151 98),(R u94 Z3223 94),Z4086⟩⟩,⟨⟨(R u65 Z437 65),(R Z1388 u95 95),Z2370,Z3771⟩,⟨Z618,(R (R (R (R (R Z1630 u16 16) u24 24) u30 30) u31 31) u64 64),Z2691,Z3957⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1903 u109 109),(R (R Z2961 u123 123) u125 125),Z4037⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),Z2201,Z3432,Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4127 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1229 u72 72),Z2250,Z3561⟩,⟨Z518,Z1433,Z2468,Z3864⟩,⟨(R (R Z694 u16 16) u30 30),(R u98 Z1732 98),(R Z2752 u125 125),Z3978⟩,⟨Z949,(R u40 Z2013 40),(R (R Z3094 u59 59) u64 64),Z4058⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4145,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1277,Z2270,Z3639⟩,⟨Z546,(R u94 Z1479 94),(R u98 (R u82 Z2583 82) 98),Z3927⟩,⟨Z755,Z1777,(R u127 Z2837 127),Z4004⟩,⟨(R u82 Z1000 82),Z2106,(R u63 (R u61 Z3136 61) 63),Z4074⟩⟩,⟨⟨⟨(R Z347 u72 72),Z4162,(R Z347 u72 72),(R Z347 u72 72)⟩,(R u94 (R u82 Z1331 82) 94),Z2336,Z3722⟩,⟨Z565,(R u94 Z1541 94),(R Z2642 u123 123),Z3944⟩,⟨Z813,(R u98 Z1828 98),(R (R Z2910 u104 104) u128 128),Z4025⟩,⟨Z1069,(R u98 Z2158 98),Z3317,Z4093⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z1393 u95 95) u123 123),(R Z2376 u109 109),Z3789⟩,⟨Z622,(R u94 Z1644 94),Z2695,Z3962⟩,⟨(R u82 Z901 82),(R u98 Z1936 98),Z2978,Z4041⟩,⟨Z1156,Z2209,Z3460,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4131 u109 109),(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1233 u72 72),Z2255,Z3578⟩,⟨Z525,Z1439,(R (R Z2486 u104 104) u128 128),Z3872⟩,⟨(R u94 Z709 94),(R u98 Z1739 98),Z2782,Z3982⟩,⟨Z953,(R u40 (R u8 Z2021 8) 40),Z3113,Z4062⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4150,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1286,(R u61 Z2282 61),Z3649⟩,⟨Z551,(R u94 Z1527 94),Z2604,Z3931⟩,⟨Z765,Z1781,(R u127 Z2846 127),Z4012⟩,⟨Z1023,(R u34 Z2119 34),(R u63 (R u61 Z3140 61) 63),Z4078⟩⟩,⟨⟨⟨(R Z351 u72 72),Z4166,(R Z351 u72 72),(R Z351 u72 72)⟩,(R (R Z1363 u31 31) u59 59),Z2342,Z3745⟩,⟨Z604,(R u94 Z1547 94),Z2647,Z3948⟩,⟨Z822,Z1854,(R u61 Z2930 61),Z4029⟩,⟨(R u18 Z1083 18),Z2170,Z3333,Z4097⟩⟩,⟨⟨(R u65 Z452 65),Z1404,(R Z2380 u109 109),Z3826⟩,⟨Z632,Z1659,Z2700,Z3966⟩,⟨(R u82 Z907 82),Z1958,Z2995,Z4046⟩,⟨(R Z1176 u95 95),(R Z2219 u123 123),Z3465,(R Z4114 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4120,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1210,Z2224,Z3536⟩,⟨Z488,Z1425,(R u127 Z2427 127),Z3848⟩,⟨Z650,(R u98 (R u65 Z1689 65) 98),Z2736,(R Z3971 u109 109)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2002,Z3004,Z4051⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4136,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1260,Z2261,Z3616⟩,⟨Z536,Z1445,Z2537,Z3919⟩,⟨(R (R (R Z746 u7 7) u16 16) u47 47),Z1763,Z2793,Z3988⟩,⟨Z964,Z2064,(R (R Z3122 u123 123) u128 128),Z4067⟩⟩,⟨⟨⟨Z340,Z4155,Z340,Z340⟩,(R u82 Z1316 82),(R u61 Z2296 61),Z3684⟩,⟨Z558,(R u94 Z1533 94),Z2621,Z3936⟩,⟨(R Z775 u95 95),Z1792,Z2855,Z4018⟩,⟨Z1053,(R u34 Z2137 34),Z3220,(R Z4083 u109 109)⟩⟩,⟨⟨(R u1 Z424 1),Z1370,Z2367,Z3763⟩,⟨(R Z615 u68 68),(R (R (R (R Z1627 u16 16) u24 24) u30 30) u31 31),Z2681,Z3954⟩,⟨(R u18 (R u1 Z836 1) 18),Z1894,Z2958,Z4034⟩,⟨(R u82 Z1115 82),Z2197,Z3418,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4124 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1217,Z2233,Z3543⟩,⟨Z512,Z1429,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3860⟩,⟨(R Z666 u109 109),(R (R u34 (R Z1729 u2 2) 34) u36 36),(R Z2748 u125 125),Z3975⟩,⟨Z936,(R Z2008 u104 104),Z3071,(R Z4055 u109 109)⟩⟩,⟨⟨⟨Z194,Z4140,Z194,Z194⟩,Z1271,Z2267,Z3620⟩,⟨Z543,(R u61 Z1466 61),(R u34 (R u18 Z2557 18) 34),Z3924⟩,⟨Z751,(R Z1768 u36 36),Z2804,(R Z3997 u109 109)⟩,⟨Z970,Z2089,(R u63 (R u61 Z3127 61) 63),Z4071⟩⟩,⟨⟨⟨Z344,Z4159,Z344,Z344⟩,(R u94 (R u82 Z1325 82) 94),Z2331,Z3716⟩,⟨Z562,(R u94 Z1538 94),Z2632,Z3940⟩,⟨Z807,Z1796,(R (R Z2906 u104 104) u128 128),Z4022⟩,⟨Z1063,(R u98 Z2152 98),(R (R Z3224 u125 125) u128 128),Z4090⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z1389 u95 95) u123 123),Z2371,Z3773⟩,⟨Z619,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z2692,Z3958⟩,⟨(R u82 (R u65 Z862 65) 82),Z1905,(R Z2963 u125 125),Z4038⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),Z2203,Z3434,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4128 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1230,Z2252,Z3572⟩,⟨Z519,Z1436,(R (R Z2482 u104 104) u128 128),Z3866⟩,⟨(R (R (R Z695 u6 6) u16 16) u30 30),(R u98 Z1735 98),Z2753,Z3979⟩,⟨Z950,(R u40 Z2014 40),(R (R Z3096 u59 59) u64 64),Z4059⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4146,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1280,Z2271,Z3641⟩,⟨Z547,(R u94 Z1481 94),(R u98 (R u82 Z2586 82) 98),Z3928⟩,⟨Z757,Z1778,(R u127 Z2840 127),Z4006⟩,⟨(R u82 Z1007 82),(R Z2112 u109 109),(R u63 (R u61 Z3137 61) 63),Z4075⟩⟩,⟨⟨⟨(R Z348 u72 72),Z4163,(R Z348 u72 72),(R Z348 u72 72)⟩,(R u94 (R u82 Z1332 82) 94),Z2338,Z3724⟩,⟨(R Z588 u16 16),(R u94 Z1542 94),(R Z2644 u123 123),Z3945⟩,⟨Z815,(R u98 Z1839 98),(R (R Z2911 u104 104) u128 128),Z4026⟩,⟨Z1070,(R u98 Z2160 98),Z3319,Z4094⟩⟩,⟨⟨(R u65 Z447 65),Z1394,(R Z2377 u109 109),Z3791⟩,⟨Z625,(R u94 Z1646 94),Z2696,Z3963⟩,⟨(R u82 Z902 82),(R u98 Z1937 98),Z2990,Z4043⟩,⟨Z1158,Z2211,Z3462,Z4111⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z4132 u109 109),(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1234 u72 72),Z2256,Z3579⟩,⟨Z529,Z1440,(R (R Z2487 u104 104) u128 128),Z3874⟩,⟨(R u94 Z713 94),(R u98 Z1740 98),Z2783,Z3983⟩,⟨Z960,(R u40 Z2025 40),Z3117,Z4063⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4151,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1296 18),Z2283,Z3651⟩,⟨Z554,(R u94 Z1528 94),(R (R Z2615 u55 55) u59 59),Z3932⟩,⟨Z768,Z1782,(R u127 Z2847 127),Z4013⟩,⟨Z1038,(R u34 Z2122 34),(R u61 Z3149 61),Z4079⟩⟩,⟨⟨⟨Z352,Z4167,Z352,Z352⟩,(R (R Z1364 u31 31) u59 59),Z2343,Z3756⟩,⟨Z610,(R u94 Z1548 94),Z2652,Z3949⟩,⟨(R Z824 u72 72),Z1867,(R u61 Z2931 61),Z4030⟩,⟨(R u82 Z1103 82),(R (R Z2191 u47 47) u59 59),Z3335,Z4098⟩⟩,⟨⟨Z455,Z1413,(R u127 Z2414 127),Z3828⟩,⟨Z633,(R u34 (R u1 Z1663 1) 34),(R u61 Z2709 61),Z3967⟩,⟨(R u82 Z909 82),(R u40 Z1959 40),Z2997,Z4047⟩,⟨(R Z1177 u95 95),(R Z2220 u123 123),Z3467,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4121,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1212,Z2226,Z3539⟩,⟨Z498,Z1426,(R u127 Z2428 127),Z3849⟩,⟨Z652,(R u98 (R u65 Z1692 65) 98),Z2739,Z3972⟩,⟨Z917,(R Z2005 u104 104),Z3015,Z4052⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4137,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1262,Z2262,Z3617⟩,⟨Z539,Z1446,Z2538,Z3921⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1764,Z2794,Z3992⟩,⟨Z966,Z2065,(R Z3123 u128 128),Z4068⟩⟩,⟨⟨⟨Z341,Z4156,Z341,Z341⟩,(R u94 (R u82 Z1319 82) 94),(R Z2298 u47 47),Z3686⟩,⟨Z559,(R u94 Z1534 94),Z2624,Z3937⟩,⟨(R Z776 u95 95),Z1793,Z2859,Z4019⟩,⟨Z1057,(R u98 Z2145 98),(R u94 Z3221 94),(R Z4084 u109 109)⟩⟩,⟨⟨(R u1 Z426 1),Z1375,Z2368,Z3764⟩,⟨(R Z616 u68 68),(R (R (R (R Z1628 u24 24) u30 30) u31 31) u64 64),Z2682,Z3955⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z1899 u109 109),(R (R Z2959 u123 123) u125 125),Z4035⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2198,Z3422,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4125 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1223,Z2235,Z3559⟩,⟨Z513,Z1430,Z2462,Z3861⟩,⟨(R Z669 u109 109),(R u98 Z1730 98),(R Z2750 u125 125),Z3976⟩,⟨Z941,(R Z2009 u104 104),(R (R Z3092 u59 59) u64 64),Z4056⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4142,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1273,Z2268,Z3632⟩,⟨Z544,(R u61 Z1467 61),(R u34 (R u18 Z2561 18) 34),Z3925⟩,⟨Z752,(R Z1769 u36 36),Z2805,(R Z3998 u109 109)⟩,⟨(R u82 Z997 82),Z2093,(R u63 (R u61 Z3128 61) 63),Z4072⟩⟩,⟨⟨⟨Z345,Z4160,Z345,Z345⟩,(R u82 Z1328 82),Z2332,Z3719⟩,⟨Z563,(R u94 Z1539 94),Z2633,Z3942⟩,⟨Z809,Z1798,(R Z2907 u128 128),Z4023⟩,⟨Z1064,(R u98 Z2154 98),(R u127 Z3260 127),Z4091⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z1390 u95 95) u123 123),Z2374,Z3784⟩,⟨Z620,(R (R (R (R Z1632 u16 16) u24 24) u30 30) u64 64),Z2693,Z3959⟩,⟨(R u82 (R u65 Z864 65) 82),(R u40 (R u34 Z1916 34) 40),(R (R Z2964 u123 123) u125 125),Z4039⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),Z2205,Z3439,Z4108⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4129 u109 109),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R Z1231 u72 72),Z2253,Z3575⟩,⟨Z522,Z1437,(R Z2484 u128 128),Z3868⟩,⟨Z704,(R u98 Z1736 98),Z2755,Z3980⟩,⟨Z951,(R u40 Z2019 40),Z3111,Z4060⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4147,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1282,Z2273,Z3642⟩,⟨Z548,Z1490,(R u98 (R u82 Z2587 82) 98),Z3929⟩,⟨Z759,Z1779,(R u127 Z2841 127),Z4008⟩,⟨(R u82 Z1009 82),(R Z2115 u109 109),(R u63 (R u61 Z3138 61) 63),Z4076⟩⟩,⟨⟨⟨(R Z349 u72 72),Z4164,(R Z349 u72 72),(R Z349 u72 72)⟩,(R u82 Z1334 82),Z2339,Z3733⟩,⟨Z597,(R u94 Z1545 94),(R Z2645 u123 123),Z3946⟩,⟨Z816,(R (R Z1850 u68 68) u104 104),Z2912,Z4027⟩,⟨Z1072,(R u98 Z2161 98),Z3325,Z4095⟩⟩,⟨⟨(R u65 Z449 65),Z1400,(R Z2378 u109 109),Z3792⟩,⟨Z628,Z1649,Z2697,Z3964⟩,⟨(R u82 Z903 82),(R u98 Z1948 98),Z2992,Z4044⟩,⟨Z1159,Z2214,Z3463,Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4133,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1235,Z2257,Z3613⟩,⟨Z530,Z1441,Z2488,Z3875⟩,⟨(R u94 Z716 94),(R u98 Z1742 98),Z2787,Z3984⟩,⟨Z961,(R u40 (R u8 Z2026 8) 40),(R (R Z3118 u123 123) u128 128),Z4064⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4152,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1297 18),(R u61 Z2286 61),Z3670⟩,⟨Z555,(R u94 Z1529 94),(R (R Z2616 u55 55) u59 59),Z3933⟩,⟨(R Z771 u95 95),Z1789,(R u127 Z2849 127),Z4014⟩,⟨Z1048,(R u34 Z2126 34),Z3177,Z4080⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z1366 u31 31) u59 59),Z2344,Z3758⟩,⟨(R Z612 u68 68),(R u94 Z1551 94),Z2678,Z3950⟩,⟨(R Z825 u72 72),Z1877,Z2946,Z4031⟩,⟨(R u94 (R u82 Z1107 82) 94),(R (R Z2193 u47 47) u59 59),Z3337,Z4099⟩⟩,⟨⟨Z460,Z1421,(R u127 Z2416 127),Z3829⟩,⟨Z634,(R u34 (R u1 Z1666 1) 34),Z2727,Z3968⟩,⟨(R u82 Z910 82),(R (R (R Z1984 u7 7) u47 47) u55 55),Z2998,Z4048⟩,⟨(R Z1179 u95 95),(R Z2221 u123 123),Z3500,Z4117⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4122,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1213,Z2229,Z3540⟩,⟨(R Z510 u66 66),Z1427,(R Z2430 u109 109),Z3854⟩,⟨Z656,(R u98 (R u65 Z1694 65) 98),Z2745,Z3973⟩,⟨Z934,(R Z2006 u104 104),Z3016,Z4053⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4138,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1265,Z2265,Z3618⟩,⟨Z541,Z1447,Z2539,Z3922⟩,⟨(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47),Z1765,Z2799,Z3994⟩,⟨Z967,Z2076,(R u63 (R u61 Z3125 61) 63),(R Z4069 u109 109)⟩⟩,⟨⟨⟨Z342,Z4157,Z342,Z342⟩,(R u82 Z1322 82),Z2329,Z3688⟩,⟨Z560,(R u94 Z1535 94),Z2627,Z3938⟩,⟨Z804,Z1794,(R (R (R Z2881 u24 24) u55 55) u64 64),Z4020⟩,⟨Z1058,(R u98 Z2148 98),(R u94 Z3222 94),Z4085⟩⟩,⟨⟨(R u65 Z434 65),Z1381,Z2369,Z3765⟩,⟨(R Z617 u68 68),(R (R (R (R Z1629 u16 16) u30 30) u31 31) u64 64),Z2690,Z3956⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1900 u109 109),(R (R Z2960 u123 123) u125 125),Z4036⟩,⟨Z1129,Z2200,Z3424,(R Z4104 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4126 u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1226,Z2242,Z3560⟩,⟨Z517,Z1432,Z2465,Z3863⟩,⟨Z671,(R u98 Z1731 98),(R Z2751 u125 125),Z3977⟩,⟨Z948,Z2010,(R (R Z3093 u59 59) u64 64),Z4057⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4144,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1274,Z2269,Z3635⟩,⟨Z545,(R u94 Z1478 94),(R u98 (R u82 Z2577 82) 98),Z3926⟩,⟨Z754,(R Z1770 u36 36),(R u127 Z2834 127),Z4000⟩,⟨(R u82 Z998 82),Z2100,(R u63 (R u61 Z3135 61) 63),Z4073⟩⟩,⟨⟨⟨Z346,Z4161,Z346,Z346⟩,(R u82 Z1329 82),Z2333,Z3721⟩,⟨Z564,(R u94 Z1540 94),(R Z2641 u123 123),Z3943⟩,⟨Z810,(R u98 Z1827 98),(R (R Z2909 u104 104) u128 128),(R Z4024 u109 109)⟩,⟨Z1065,(R u98 Z2157 98),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4092⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z1392 u95 95) u123 123),Z2375,Z3787⟩,⟨Z621,(R u94 Z1643 94),Z2694,Z3960⟩,⟨(R u82 (R u65 Z866 65) 82),(R u40 (R u34 Z1917 34) 40),Z2965,(R Z4040 u109 109)⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),Z2207,Z3452,Z4109⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4130 u109 109),Z88,Z88⟩,(R Z1232 u72 72),Z2254,Z3577⟩,⟨Z524,Z1438,(R (R Z2485 u104 104) u128 128),Z3869⟩,⟨(R u94 Z707 94),(R u98 Z1737 98),Z2781,Z3981⟩,⟨Z952,(R u40 (R u8 Z2020 8) 40),Z3112,Z4061⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4148,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1285,Z2275,Z3644⟩,⟨Z550,(R (R Z1499 u95 95) u125 125),Z2594,(R Z3930 u109 109)⟩,⟨Z763,Z1780,(R u127 Z2843 127),Z4010⟩,⟨(R u82 Z1011 82),Z2117,(R u63 (R u61 Z3139 61) 63),Z4077⟩⟩,⟨⟨⟨(R Z350 u72 72),Z4165,(R Z350 u72 72),(R Z350 u72 72)⟩,Z1341,Z2341,Z3735⟩,⟨Z598,(R u94 Z1546 94),(R Z2646 u123 123),Z3947⟩,⟨Z819,Z1852,(R u61 Z2919 61),Z4028⟩,⟨Z1074,(R u98 Z2163 98),Z3327,Z4096⟩⟩,⟨⟨(R u65 Z450 65),Z1401,(R Z2379 u109 109),Z3823⟩,⟨Z631,(R (R Z1657 u95 95) u128 128),Z2699,Z3965⟩,⟨(R u82 Z906 82),(R Z1955 u104 104),Z2994,Z4045⟩,⟨Z1171,(R Z2217 u123 123),Z3464,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4134,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1247,Z2258,Z3614⟩,⟨Z531,Z1442,Z2513,Z3881⟩,⟨Z724,(R u98 (R Z1745 u66 66) 98),Z2788,Z3986⟩,⟨Z962,(R u40 (R u8 Z2027 8) 40),(R (R Z3119 u123 123) u128 128),Z4065⟩⟩,⟨⟨⟨Z244,Z4153,Z244,Z244⟩,(R u18 Z1303 18),(R u61 Z2293 61),Z3680⟩,⟨Z556,(R u94 Z1530 94),(R (R Z2619 u55 55) u59 59),Z3934⟩,⟨(R Z773 u95 95),Z1790,(R u127 Z2850 127),Z4016⟩,⟨Z1051,(R u34 Z2131 34),(R u61 Z3183 61),Z4081⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1367 u31 31) u59 59),Z2345,Z3760⟩,⟨(R Z613 u68 68),(R u94 Z1552 94),Z2679,(R Z3951 u109 109)⟩,⟨(R Z827 u72 72),Z1881,Z2947,Z4032⟩,⟨(R u82 Z1109 82),(R (R Z2195 u47 47) u59 59),Z3339,Z4100⟩⟩,⟨⟨Z472,Z1423,(R u127 Z2418 127),Z3830⟩,⟨Z645,(R u34 (R u1 Z1668 1) 34),Z2732,Z3969⟩,⟨(R u82 Z912 82),Z1995,Z3001,Z4049⟩,⟨(R Z1180 u95 95),(R Z2222 u123 123),Z3505,Z4118⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
