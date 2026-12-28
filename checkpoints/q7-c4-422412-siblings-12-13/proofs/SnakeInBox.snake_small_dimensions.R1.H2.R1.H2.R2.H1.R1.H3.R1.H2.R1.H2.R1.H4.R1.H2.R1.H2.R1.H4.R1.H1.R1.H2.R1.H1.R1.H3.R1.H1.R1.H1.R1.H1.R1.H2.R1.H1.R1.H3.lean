import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s1639100 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 22414966854) (lf 1876080) (lf 9518817198302440800262)) (node (lf 119307817394325) (lf 1859683) (lf 119307817394325) (lf 119307817394325)) (node (lf 102816082649227) (lf 139104597410012) (lf 102816082649227) (lf 102816082649227)) (node (lf 31339772813337) (lf 10939924496) (lf 31339772813337) (lf 31339772813337))) (node (node (lf 9740205152083657170950) (lf 16443416725) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 19193348118) (lf 1908937) (lf 19193348118) (lf 19193348118)) (node (lf 15906349229) (lf 3482023) (lf 15906349229) (lf 15906349229)) (node (lf 33539064504349) (lf 15369207836) (lf 33539064504349) (lf 33539064504349))) (node (node (lf 918820095555379338) (lf 14564368537) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1482915) (lf 139104127393965) (lf 1482915) (lf 1482915)) (node (lf 106114751783085) (lf 3408175) (lf 106114751783085) (lf 106114751783085)) (node (lf 12953551024) (lf 12214599734) (lf 12953551024) (lf 12953551024))) (node (node (lf 954862087519248530) (lf 1810525) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 100617059360903) (lf 2007157) (lf 100617059360903) (lf 100617059360903)) (node (lf 133603213631667) (lf 3539291) (lf 133603213631667) (lf 133603213631667)) (node (lf 15638012103) (lf 786499) (lf 15638012103) (lf 15638012103)))) (node (node (node (lf 1204363) (lf 7583965201) (lf 16912449648) (lf 1204363)) (node (lf 3959660571) (lf 1908965) (lf 3959660571) (lf 3959660571)) (node (lf 6862972516324592599178) (lf 1139544861982818492) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1414163272303001642) (lf 9664593936) (lf 1414163272303001642) (lf 1414163272303001642))) (node (node (lf 11476770955) (lf 122610110881991) (lf 11476770955) (lf 11476770955)) (node (lf 106113677893785) (lf 131407546245323) (lf 106113677893785) (lf 106113677893785)) (node (lf 166029477404710) (lf 3457291) (lf 166029477404710) (lf 166029477404710)) (node (lf 106115557187741) (lf 12483584058) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 1187857) (lf 1558296054712647706) (lf 1187857) (lf 1187857)) (node (lf 1482925) (lf 16040943791) (lf 1482925) (lf 1482925)) (node (lf 106114751766673) (lf 3424567) (lf 106114751766673) (lf 106114751766673)) (node (lf 1745097) (lf 12483035194) (lf 1745097) (lf 1745097))) (node (node (lf 3691192343) (lf 68725987057693) (lf 3691192343) (lf 3691192343)) (node (lf 2751782921) (lf 139104664576181) (lf 2751782921) (lf 2751782921)) (node (lf 8929043885775664726162) (lf 3539307) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7181262859) (lf 14630518874) (lf 7181262859) (lf 7181262859)))) (node (node (node (lf 2617319431) (lf 1089988771796639890) (lf 2617319431) (lf 2617319431)) (node (lf 102814874558603) (lf 15638225063) (lf 102814874558603) (lf 102814874558603)) (node (lf 3020251149) (lf 1024097) (lf 3020251149) (lf 3020251149)) (node (lf 103916399648939) (lf 128653061865496) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 11476885643) (lf 122609976631447) (lf 11476885643) (lf 11476885643)) (node (lf 105563922071696) (lf 1071986469458690250) (lf 105563922071696) (lf 105563922071696)) (node (lf 1071953480082866342) (lf 3408159) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 139100906021037) (lf 1335392) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 7674638247921714299016) (lf 121510733439179) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1368103) (lf 1666395641519685682) (lf 1368103) (lf 1368103)) (node (lf 32439284441139) (lf 3506491) (lf 32439284441139) (lf 32439284441139)) (node (lf 1876181) (lf 138550948364346) (lf 1876181) (lf 1876181))) (node (node (lf 100615582834823) (lf 139103053717661) (lf 100615582834823) (lf 100615582834823)) (node (lf 1400875) (lf 16443580633) (lf 1400875) (lf 1400875)) (node (lf 16443154611) (lf 3506547) (lf 16443154611) (lf 16443154611)) (node (lf 128656552321162) (lf 827488) (lf 128656552321162) (lf 128656552321162)))) (node (node (node (lf 13355835527) (lf 14832836821) (lf 13355835527) (lf 13355835527)) (node (lf 121506840682651) (lf 127558517047462) (lf 121506840682651) (lf 121506840682651)) (node (lf 11611234445) (lf 794689) (lf 11611234445) (lf 11611234445)) (node (lf 103366643826842) (lf 102265050841116) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 15944059559947) (lf 53332287348761) (lf 15944059559947) (lf 15944059559947)) (node (lf 1466531) (lf 1071985919098699946) (lf 1466531) (lf 1466531)) (node (lf 1450033) (lf 3522847) (lf 1450033) (lf 1450033)) (node (lf 106115557073053) (lf 16912769148) (lf 106115557073053) (lf 106115557073053))) (node (node (lf 12013756563) (lf 999920078253867210) (lf 12013756563) (lf 12013756563)) (node (lf 11745435815) (lf 134156727894226) (lf 11745435815) (lf 11745435815)) (node (lf 100617462112403) (lf 3424599) (lf 100617462112403) (lf 100617462112403)) (node (lf 14430036103) (lf 15369502784) (lf 14430036103) (lf 14430036103))) (node (node (lf 819738705199775878) (lf 1135028616763703452) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 102816082665643) (lf 1900760) (lf 102816082665643) (lf 102816082665643)) (node (lf 100617327796375) (lf 3219847) (lf 100617327796375) (lf 100617327796375)) (node (lf 15906611405) (lf 16241279072) (lf 15906611405) (lf 15906611405))))) (node (node (node (node (lf 1138823) (lf 1712209) (lf 15704391786) (lf 1138823)) (node (lf 7969714099905612644488) (lf 16309379299) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 129205167055019) (lf 139104597409980) (lf 129205167055019) (lf 129205167055019)) (node (lf 35737953558553) (lf 100065222246416) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 900812294115631238) (lf 1761367) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 2342938) (lf 1908905) (lf 2342938) (lf 2342938)) (node (lf 8707709976289488486540) (lf 3514795) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 68723570860061) (lf 10469900316) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 96216999387275) (lf 14564270233) (lf 96216999387275) (lf 96216999387275)) (node (lf 1417385) (lf 1067481769849749676) (lf 1417385) (lf 1417385)) (node (lf 97318524526737) (lf 3457327) (lf 97318524526737) (lf 97318524526737)) (node (lf 12953551008) (lf 128655075131446) (lf 12953551008) (lf 12953551008))) (node (node (lf 1237015) (lf 68725987057755) (lf 1237015) (lf 1237015)) (node (lf 12282355879) (lf 16980549875) (lf 12282355879) (lf 12282355879)) (node (lf 133603213598867) (lf 3514795) (lf 133603213598867) (lf 133603213598867)) (node (lf 15638143177) (lf 917571) (lf 15638143177) (lf 15638143177)))) (node (node (node (lf 1335435) (lf 1728595) (lf 1335435) (lf 1335435)) (node (lf 6107144219) (lf 1941733) (lf 6107144219) (lf 6107144219)) (node (lf 8633859947400709554314) (lf 1958111) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1414163272303001626) (lf 85772107743256) (lf 1414163272303001626) (lf 1414163272303001626))) (node (node (lf 10403045515) (lf 122610110881943) (lf 10403045515) (lf 10403045515)) (node (lf 106113677893777) (lf 131407546245291) (lf 106113677893777) (lf 106113677893777)) (node (lf 166029410254886) (lf 3244301) (lf 166029410254886) (lf 166029410254886)) (node (lf 139101174472891) (lf 12886237248) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 1225023082331250700) (lf 1558296054712582170) (lf 1225023082331250700) (lf 1225023082331250700)) (node (lf 1876141) (lf 1958063) (lf 1876141) (lf 1876141)) (node (lf 106114751733905) (lf 3506487) (lf 106114751733905) (lf 106114751733905)) (node (lf 1876169) (lf 15369453626) (lf 1876169) (lf 1876169))) (node (node (lf 5838675991) (lf 139103053766869) (lf 5838675991) (lf 5838675991)) (node (lf 11879653543) (lf 16980549845) (lf 11879653543) (lf 11879653543)) (node (lf 8929061900174174208146) (lf 3457393) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 129207314784459) (lf 15369715802) (lf 129207314784459) (lf 129207314784459)))) (node (node (node (lf 11208302727) (lf 14564368595) (lf 11208302727) (lf 11208302727)) (node (lf 120409073868939) (lf 16040648871) (lf 120409073868939) (lf 120409073868939)) (node (lf 4094042157) (lf 1024065) (lf 4094042157) (lf 4094042157)) (node (lf 103916399648923) (lf 10201464856) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 13624369291) (lf 972895731106496662) (lf 13624369291) (lf 13624369291)) (node (lf 352291) (lf 1071986469458690218) (lf 352291) (lf 352291)) (node (lf 1071953480082866318) (lf 3440927) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 139100906021021) (lf 15704809578) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 12013707411) (lf 121510733439131) (lf 12013707411) (lf 12013707411)) (node (lf 30239724216359) (lf 1666395090623021106) (lf 30239724216359) (lf 30239724216359)) (node (lf 32439284424723) (lf 3522875) (lf 32439284424723) (lf 32439284424723)) (node (lf 125358554317000) (lf 119859653066816) (lf 125358554317000) (lf 125358554317000))) (node (node (lf 118209782161559) (lf 139103053652125) (lf 118209782161559) (lf 118209782161559)) (node (lf 32438747504683) (lf 16376463576) (lf 32438747504683) (lf 32438747504683)) (node (lf 16443220149) (lf 3252619) (lf 16443220149) (lf 16443220149)) (node (lf 5167996941) (lf 1876064) (lf 5167996941) (lf 5167996941)))) (node (node (node (lf 11208417415) (lf 16443449557) (lf 11208417415) (lf 11208417415)) (node (lf 121506840682637) (lf 130857454583974) (lf 121506840682637) (lf 121506840682637)) (node (lf 15906218155) (lf 3162371) (lf 15906218155) (lf 15906218155)) (node (lf 103366643761306) (lf 105563585773596) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 24740957921293) (lf 14564384981) (lf 24740957921293) (lf 24740957921293)) (node (lf 1859747) (lf 1941613) (lf 1859747) (lf 1859747)) (node (lf 26941189333009) (lf 3178789) (lf 26941189333009) (lf 26941189333009)) (node (lf 139101174472877) (lf 11677728814) (lf 139101174472877) (lf 139101174472877))) (node (node (lf 14161240211) (lf 999920078253867162) (lf 14161240211) (lf 14161240211)) (node (lf 100616656707719) (lf 134156727894194) (lf 100616656707719) (lf 100616656707719)) (node (lf 133602945179827) (lf 3490135) (lf 133602945179827) (lf 133602945179827)) (node (lf 117661167575174) (lf 128655746220096) (lf 117661167575174) (lf 117661167575174))) (node (node (lf 963853893275631750) (lf 1135028616763637916) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 129204361732267) (lf 139104664527069) (lf 129204361732267) (lf 129204361732267)) (node (lf 12282380454) (lf 3416479) (lf 12282380454) (lf 12282380454)) (node (lf 15906480269) (lf 16912449632) (lf 15906480269) (lf 15906480269))))) (node (node (node (node (lf 1204359) (lf 7584096337) (lf 138554169589866) (lf 1204359)) (node (lf 972865490711117960) (lf 1089999767986790562) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 129204361715851) (lf 139104597278908) (lf 129204361715851) (lf 129204361715851)) (node (lf 31339772715033) (lf 102264245534736) (lf 31339772715033) (lf 31339772715033))) (node (node (lf 5033271307) (lf 1540279456911474710) (lf 5033271307) (lf 5033271307)) (node (lf 2342934) (lf 1630362445917274154) (lf 2342934) (lf 2342934)) (node (lf 1433647) (lf 3547567) (lf 1433647) (lf 1433647)) (node (lf 106115557187765) (lf 138548935098396) (lf 106115557187765) (lf 106115557187765))) (node (node (lf 95667176464522) (lf 977398781112287384) (lf 95667176464522) (lf 95667176464522)) (node (lf 1482921) (lf 1135037413527748780) (lf 1482921) (lf 1482921)) (node (lf 106114751783081) (lf 3506479) (lf 106114751783081) (lf 106114751783081)) (node (lf 106115489988768) (lf 12214730806) (lf 106115489988768) (lf 106115489988768))) (node (node (lf 1677910035) (lf 53332555816989) (lf 1677910035) (lf 1677910035)) (node (lf 11745419399) (lf 16443662549) (lf 11745419399) (lf 11745419399)) (node (lf 6863008549520194945170) (lf 3391851) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1663051) (lf 14362083414) (lf 1663051) (lf 1663051)))) (node (node (node (lf 1335443) (lf 63228026216531) (lf 1335443) (lf 1335443)) (node (lf 50031738724379) (lf 2007269) (lf 50031738724379) (lf 50031738724379)) (node (lf 8633913990596238000266) (lf 1949918) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1414163272302936090) (lf 119856968712216) (lf 1414163272302936090) (lf 1414163272302936090))) (node (node (lf 11476787339) (lf 119311441649815) (lf 11476787339) (lf 11476787339)) (node (lf 106113677861009) (lf 130307900334251) (lf 106113677861009) (lf 106113677861009)) (node (lf 97318524510375) (lf 3457297) (lf 97318524510375) (lf 97318524510375)) (node (lf 139100906021045) (lf 14631067738) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 1225023082331250696) (lf 122610379350219) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 1876149) (lf 7584194641) (lf 1876149) (lf 1876149)) (node (lf 797232803100295312) (lf 3391803) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1745101) (lf 128655343566906) (lf 1745101) (lf 1745101))) (node (node (lf 5838921751) (lf 139103053766861) (lf 5838921751) (lf 5838921751)) (node (lf 15637749927) (lf 16980549813) (lf 15637749927) (lf 15637749927)) (node (lf 12685058227) (lf 3482023) (lf 12685058227) (lf 12685058227)) (node (lf 129207314768011) (lf 14630649946) (lf 129207314768011) (lf 129207314768011)))) (node (node (node (lf 10134610055) (lf 14832804051) (lf 10134610055) (lf 10134610055)) (node (lf 981870491076804746) (lf 130857454813382) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 11879686315) (lf 925793) (lf 11879686315) (lf 11879686315)) (node (lf 102816351084699) (lf 10940022812) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 13624500363) (lf 999917878962077846) (lf 13624500363) (lf 13624500363)) (node (lf 1368227) (lf 1071986469458493610) (lf 1368227) (lf 1368227)) (node (lf 1071953480082833550) (lf 3473695) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 106115557138589) (lf 917539) (lf 106115557138589) (lf 106115557138589))) (node (node (lf 10403111059) (lf 121510733373595) (lf 10403111059) (lf 10403111059)) (node (lf 30239724199943) (lf 134706483716275) (lf 30239724199943) (lf 30239724199943)) (node (lf 63225878470707) (lf 3457359) (lf 63225878470707) (lf 63225878470707)) (node (lf 1630279) (lf 12885688384) (lf 1630279) (lf 1630279))) (node (node (lf 118209782145171) (lf 1135028616763703500) (lf 118209782145171) (lf 118209782145171)) (node (lf 32438747488267) (lf 1999080) (lf 32438747488267) (lf 32438747488267)) (node (lf 11437233557518980268054) (lf 3449251) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 14832738507) (lf 15704342624) (lf 14832738507) (lf 14832738507)))) (node (node (node (lf 13355901063) (lf 14564368533) (lf 13355901063) (lf 13355901063)) (node (lf 8117414157133615939724) (lf 130857051930790) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12685025453) (lf 3227907) (lf 12685025453) (lf 12685025453)) (node (lf 102816283967642) (lf 119857237147676) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 9887797121271134789642) (lf 14564384969) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 10773348927599370633250) (lf 139104127639757) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 62125695688721) (lf 3195173) (lf 62125695688721) (lf 62125695688721)) (node (lf 139101174472861) (lf 11677859886) (lf 139101174472861) (lf 139101174472861))) (node (node (lf 14161436819) (lf 999920078253801626) (lf 14161436819) (lf 14161436819)) (node (lf 12282306727) (lf 134156727763122) (lf 12282306727) (lf 12282306727)) (node (lf 133603213615283) (lf 3391835) (lf 133603213615283) (lf 133603213615283)) (node (lf 4899528713) (lf 12885819456) (lf 4899528713) (lf 4899528713))) (node (node (lf 1253401) (lf 14967070935) (lf 1253401) (lf 1253401)) (node (lf 102815948431499) (lf 139104664527037) (lf 102815948431499) (lf 102815948431499)) (node (lf 12282380438) (lf 83572547584016) (lf 12282380438) (lf 12282380438)) (node (lf 22415016010) (lf 15705350250) (lf 22415016010) (lf 22415016010))))) (node (node (node (node (lf 1335431) (lf 6510223377) (lf 16241279088) (lf 1335431)) (node (lf 1269787) (lf 1876195) (lf 1269787) (lf 1269787)) (node (lf 129205167022219) (lf 139104060407996) (lf 129205167022219) (lf 129205167022219)) (node (lf 1531963) (lf 9664462864) (lf 1531963) (lf 1531963))) (node (node (lf 9814001136677395988491) (lf 122610110882003) (lf 9814001136677395988491) (lf 9814001136677395988491)) (node (lf 19193348118) (lf 1630361895557480490) (lf 19193348118) (lf 19193348118)) (node (lf 166029477404714) (lf 3211529) (lf 166029477404714) (lf 166029477404714)) (node (lf 106115557187757) (lf 11678277678) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 95667176464518) (lf 1794139) (lf 95667176464518) (lf 95667176464518)) (node (lf 1876137) (lf 1958123) (lf 1876137) (lf 1876137)) (node (lf 106114751783057) (lf 3244337) (lf 106114751783057) (lf 106114751783057)) (node (lf 12953452704) (lf 119859250413626) (lf 12953452704) (lf 12953452704))) (node (node (lf 1677910023) (lf 68725718605853) (lf 1677910023) (lf 1677910023)) (node (lf 6715398561535624495238) (lf 139104664576213) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8929061901273753084066) (lf 3457387) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 7181393995) (lf 14362214486) (lf 7181393995) (lf 7181393995)))) (node (node (node (lf 89070240874630) (lf 133605092925651) (lf 89070240874630) (lf 89070240874630)) (node (lf 6107389979) (lf 16040927459) (lf 6107389979) (lf 6107389979)) (node (lf 1417261) (lf 1024113) (lf 1417261) (lf 1417261)) (node (lf 1414162721943142426) (lf 10201333784) (lf 1414162721943142426) (lf 1414162721943142426))) (node (node (lf 13624270987) (lf 122609976631495) (lf 13624270987) (lf 13624270987)) (node (lf 88521156264080) (lf 131407411765419) (lf 88521156264080) (lf 88521156264080)) (node (lf 131403519221927) (lf 3490065) (lf 131403519221927) (lf 131403519221927)) (node (lf 103916399599773) (lf 786467) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 88520417992845) (lf 122610379350171) (lf 88520417992845) (lf 88520417992845)) (node (lf 1026919682631073954) (lf 13577312604388730732592) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 1466419) (lf 3473723) (lf 1466419) (lf 1466419)) (node (lf 1876173) (lf 12483166266) (lf 1876173) (lf 1876173))) (node (node (lf 100615582834835) (lf 139103053766813) (lf 100615582834835) (lf 100615582834835)) (node (lf 15637815465) (lf 9298262528114529304756) (lf 15637815465) (lf 15637815465)) (node (lf 12148170901) (lf 3391859) (lf 12148170901) (lf 12148170901)) (node (lf 119860459298954) (lf 138553095848026) (lf 119860459298954) (lf 119860459298954)))) (node (node (node (lf 11208351879) (lf 16443416787) (lf 11208351879) (lf 11208351879)) (node (lf 1286173) (lf 130857454813350) (lf 1286173) (lf 1286173)) (node (lf 12684992683) (lf 925761) (lf 12684992683) (lf 12684992683)) (node (lf 103366643826858) (lf 100066027552796) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 7453250302387237781643) (lf 1777753) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1400995) (lf 1062978719843958954) (lf 1400995) (lf 1400995)) (node (lf 1071952929991475342) (lf 3490079) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 139101174472885) (lf 1335408) (lf 139101174472885) (lf 139101174472885))) (node (node (lf 12013723795) (lf 122610245001371) (lf 12013723795) (lf 12013723795)) (node (lf 100617059377319) (lf 134706483585203) (lf 100617059377319) (lf 100617059377319)) (node (lf 102816619602099) (lf 3490127) (lf 102816619602099) (lf 102816619602099)) (node (lf 14430052551) (lf 12885729344) (lf 14430052551) (lf 14430052551))) (node (node (lf 118209782145159) (lf 995415378645057692) (lf 118209782145159) (lf 118209782145159)) (node (lf 58827831894059) (lf 1999064) (lf 58827831894059) (lf 58827831894059)) (node (lf 1396146124410372118) (lf 3187075) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 15906480331) (lf 917600) (lf 15906480331) (lf 15906480331)))) (node (node (node (lf 13356032135) (lf 16443482325) (lf 13356032135) (lf 13356032135)) (node (lf 8117414155484147122316) (lf 1908841) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15906250925) (lf 3449251) (lf 15906250925) (lf 15906250925)) (node (lf 1548349) (lf 10469769244) (lf 1548349) (lf 1548349))) (node (node (lf 95118293082253) (lf 14564384921) (lf 95118293082253) (lf 95118293082253)) (node (lf 1384611) (lf 139104127639725) (lf 1384611) (lf 1384611)) (node (lf 91882494649641645356941328) (lf 3227941) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1581121) (lf 119858981978166) (lf 1581121) (lf 1581121))) (node (node (lf 954862087250813074) (lf 999919527894007962) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11342766215) (lf 133605831098546) (lf 11342766215) (lf 11342766215)) (node (lf 102816619585683) (lf 3490139) (lf 102816619585683) (lf 102816619585683)) (node (lf 14564270279) (lf 138551351017536) (lf 14564270279) (lf 14564270279))) (node (node (lf 119307817394327) (lf 14967062742) (lf 119307817394327) (lf 119307817394327)) (node (lf 129205167038635) (lf 139104664395965) (lf 129205167038635) (lf 129205167038635)) (node (lf 12282282134) (lf 85771570872336) (lf 12282282134) (lf 12282282134)) (node (lf 22415016006) (lf 917605) (lf 22415016006) (lf 22415016006))))))
set_option maxRecDepth 65536 in
private def p1639100 : Prog := (q (q (q (q (q (q (q (q (q (w 0x102e1c3813d0775 0xcba19cc3250671 0xdb419a432f86c6 0x23c051440d8686) (w 0x104607b8126881f 0x104e05c8163001d 0xbe099802f0569 0x8d618682930469)) (q (w 0x292149c40d0145 0x8fc17c441580d2 0x106617182dc882f 0xd5a1aac36d06a9) (w 0x106e1a2835786c6 0xd4218fc31f0691 0xdec1a643498646 0xd7a20ec331069b))) (q (q (w 0xc4c1fd43498692 0xfa418c83d28627 0xeb61d6800e883f 0x3a1dcc3b9001d) (w 0xec400743ab8756 0xea61d4800e8763 0xd621a1c3210685 0x7121acc33306ea)) (q (w 0x74a1bac1bb0282 0xc8c19b442184da 0xcde11f82f68647 0xc0a211c141019d) (w 0x4da212c28b051a 0xb8c17b44278056 0x108e0a284228853 0x69c0e08115032d)))) (q (q (q (w 0x66401881968857 0x10be17182da885b 0xd72218c2830565 0xb8c179443386f6) (w 0x10de1aa8334886b 0x2e40bd443983fe 0x10e4052443b816a 0x10fe0b6817a887b)) (q (w 0x108e21d80e30846 0xc2c08084270335 0xe9e1d3800e884f 0xfa2030c16f00c1) (w 0xb6221dc39f0116 0x292220c287051a 0x65a221c129081a 0xbd2222c1a502ae))) (q (q (w 0x5f2223c289051a 0xdaa224c06f02be 0x99c1f443218642 0xad21b5c39f07f6) (w 0x632225c1170242 0xc6a226c1a301ee 0x2f4000833b06ee 0xcee1bd836e8637)) (q (w 0xd4a086c1150219 0x87c13b4325864a 0xb840cf830486a7 0x9ae135842086df) (w 0x62a1b3c36d06cd 0x3dc152437782aa 0xd961bd8364854b 0xc1210bc2170421))))) (q (q (q (q (w 0x8640e944218356 0x11461a18126889f 0x5460a881530635 0x66a05fc0bf001d) (w 0x4740e14453834e 0xc641ef4455838e 0x77c0ed43df8622 0x9e40e6827a88af)) (q (w 0x9ee10f82d884f3 0x96a218c2c70861 0x28222cc25f03ea 0xdec198445b80d6) (w 0x116c20e818c86f7 0x484180445b8112 0x117e04780a088bb 0xd72230c0a90385))) (q (q (w 0x92c22f835d86f6 0x22c125437b811e 0x224050446383ce 0x119e15e82b088cb) (w 0xd6611283590149 0xb62234c14b038d 0x36c0bf42e585ca 0x11ae0d4846081b7)) (q (w 0xd6a236c1bd08c1 0x41c209435b86c6 0x11c6163830c88df 0x76a239c2a305f1) (w 0x11d614a8297003e 0x63a23bc2e30601 0x23c1254479811e 0xd7e1b1835e88f7)))) (q (q (q (w 0xacc158803503dd 0x11f60cf81c086c7 0x11fe0be801b02f5 0x18221cc4390145) (w 0x2e40b5405380a6 0x39e05a80e680c3 0xa120b5c28d05dd 0x2e40b442858176)) (q (w 0x42605b810882d3 0x59a085c0b70215 0x2e40b241678172 0xa3614582c282cb) (w 0x432161c28b0589 0x1c406d410d816e 0x618e800081b7 0x2f2013c329004d))) (q (q (w 0xcfc05e42c5867a 0xbbe1b6832c817b 0xb12013c36d004d 0xdcc00042c586f2) (w 0x2f61b980bc8003 0x3a05ac0b5001d 0x2ec00740c18182 0x2de05b800e8177)) (q (w 0x3a05cc0b9001d 0xe54007431d876e 0xcb61d9800e8653 0x33a007c381001d) (w 0x2c0674007800e 0x3600680ce8017 0x62a067c2870509 0x1c05c4285869a)))))) (q (q (q (q (q (w 0xc4085433d8016 0xdb61ae80a2867f 0x9ea142c2850661 0x10dc051427b842a) (w 0xc14090828c86e7 0x99e133846286f3 0x8241b9c37303f9 0xe560d583068703)) (q (w 0x2d21d9c35d0491 0x4740a643b7802e 0xc0221bc1c70386 0x7f21bcc2eb06f2) (w 0x9cc0e94481840a 0x75c14a427184e2 0x121614182b08907 0x83c16c4487858e))) (q (q (w 0x3740bf42e785ce 0x122e04380a28913 0xa5a246c1e503f9 0x66a0f0c29d03c2) (w 0x7d41b1448f8356 0x5a2242c283090a 0x12460ce819b02da 0x16e12e805b0421)) (q (w 0x124e0cc8115067d 0x69c24ac0ff0335 0x12660f8825c892f 0x28224dc16102f5) (w 0x7c07343b38766 0x74a00fc297052a 0x120a11dc23d0476 0x77c23a44838542)))) (q (q (q (w 0x9040e9449d852a 0xa8417c449f8486 0x16e02d82588943 0xbd212cc27d08e1) (w 0x7ac23344a385da 0xafc0d8830683d7 0xbb40d6830488cf 0x66c02c8168894b)) (q (w 0x23c12444a7832e 0x12a611482948493 0x282179c2a105e5 0x6cc13b44ab80d2) (w 0x12b617184770606 0xc0a257c1a70381 0xde40e944b1857e 0x12ce03680a486f3))) (q (q (w 0xb9225ac0ab0385 0x1b422f420f841e 0x117e0b6816485cb 0xb421adc35b06e1) (w 0xa8c17a44b785c2 0x12ee0e6828c8973 0xd62112c20d0449 0x6321acc06b041a)) (q (w 0x53c0bd43498692 0x12fe17682f6897b 0xef21bdc06906f5 0x99a1dec3bb062a) (w 0x47c181426786da 0xbd410d816a86db 0x1306078812682d7 0xb62261c2830571))))) (q (q (q (q (w 0x66a109c21b0426 0x5b4182421b8206 0x4d40868136898b 0x131e06c8296821b) (w 0x7ba264c15d032d 0x7be15c82b303ee 0x4c2265c1b50385 0x1640cb44cd81b2)) (q (w 0x22c05140598336 0x13460b88168899f 0x5fa269c0570171 0x3b407344d581c6) (w 0xfd2073c295053a 0x9da26bc3c901ee 0xc1418184d983f2 0x13760aa82d089b7))) (q (q (w 0x6600b80190539 0xc6a25ec0d10979 0x59201cc0390076 0x7d40b682b70322) (w 0xee15e83010606 0xc0c1288191056d 0x78c17a41918602 0xb6402e803b03a6)) (q (w 0x94610982e305b6 0xa2c0b281910959 0xec1098251019a 0xb8c16d82d900ba) (w 0xae201dc2e305ee 0xe8a0c8c2b303ee 0xfea109c3cf0112 0xade1fb8251861e)))) (q (q (q (w 0xc6e1e283150781 0xf2c00580070751 0x4c401583b68753 0x341d4402b8266) (w 0x66c02c802a8753 0x2c00683aa8057 0x76a1d5c3d9000e 0x75414e41db83c2)) (q (w 0xf660d884a6876f 0xc0c146c1f90519 0x9941d244ad860a 0x79c0fe426384c6) (w 0x97c22c81f0874b 0x1166163829a83e3 0x98c1ce826907dd 0x9a6171830284c7))) (q (q (w 0xa3226fc1a50385 0xa3618283030206 0x4d2131c26306d5 0xc2c00dc0150036) (w 0xdae0bf817b09a6 0x92a270c1ab0381 0xa8c14b44e383ce 0x139e20d812889cb)) (q (w 0xf52274c2a103a5 0x182189c3df0626 0xf7e0b882d700ba 0x702275c17102f5) (w 0x4c2276c1410376 0x15c030402d805a 0xc32030c17f02f6 0x41401744ef8592))))))) (q (q (q (q (q (q (w 0xb60168134805f 0x834112835b05a5 0x4d6165830c820b 0x1332112c00d0679) (w 0xb2401742d38596 0x1140018046805f 0x11e1638484808b 0x70219ec3cb0751)) (q (w 0xa2c1b1435b836e 0xea61438363839e 0xacc15880350211 0x4261048386806b) (w 0xb0a104c0e302f5 0xa721e5c2b30322 0x79c15341db83b6 0x121602a8198854f))) (q (q (w 0x111419fc33f0331 0x5f2266c1a50192 0x9f418644f180e6 0x13d608d819689e7) (w 0x1c005800d0175 0x55c11240bb850e 0x13e600680b489ef 0x70227dc141095d)) (q (w 0xcc04a44fd828a 0xaa019c0590336 0xad227fc1030592 0x52c27b4501858e) (w 0x95401945038292 0xbac10c82f68a0b 0x5c00a817e8a0f 0x3860708136802f)))) (q (q (q (w 0x5f40bf80dd09ed 0x142606e81da826f 0x5fc03f822b00f5 0x13dc07780eb05f2) (w 0x142e0cc81c10386 0x6620b5c16b05f1 0x1174182450d835a 0x2c003832c88bb)) (q (w 0x2da196c3fd001a 0x5ea1fec00d000e 0x1c4057415982b2 0x2241ce450f82fe) (w 0x1446051840f073b 0xfa2289c2e305e9 0x23c1ce451583ce 0x145e0d58196873b))) (q (q (w 0xec228cc1ab0605 0x146e005800d000e 0x103a1d2c3a50785 0x147e093851d881a) (w 0x70a28dc3f30a35 0x106c0fe4521836e 0x224255441b824e 0x7ee0fd82c28957)) (q (w 0xf92161c3430981 0x1372260c27d00da 0x5240e244dd841a 0x92e1a4824a8a47) (w 0x76a1a4c0f70a3d 0x13920edc29d003a 0x107405344e581b2 0x10761718304814f))))) (q (q (q (q (w 0x144a28fc11f04d1 0xd74231452581de 0xf9c18a83e48a4f 0x14ae15185128a53) (w 0x62c1a88323081d 0x224051452d811e 0xd44298c3230a5f 0x14d61a683768a67)) (q (w 0x54229bc0a7031d 0x3cc07a80d501a6 0x3ce141803a81a7 0x59207ac26b0609) (w 0x33c14c453980ba 0x1034093453b88b2 0x45408f82b48a7b 0x150607b81888a7f))) (q (q (w 0x5ec016801b09a5 0xdaa00dc0e309aa 0x127417c402d805a 0xa960f382a486d7) (w 0x127609480d100c1 0x150e17582a900b5 0xe22000c0010655 0x46404f4205840a)) (q (w 0x294206812a8657 0xcae195819a881b 0x10222a2c09304fd 0x127c17b4547862a) (w 0x12de25b82f68a93 0x151a2a5c07f05ed 0x81c10245478622 0x12bc08a8452840b)))) (q (q (q (w 0x15362a382b688a7 0x91214dc2a30535 0xbdc17a821903c6 0x3e40a181328a9f) (w 0x154603580a48287 0x9a21fec00b07f9 0x25226cc41d09b2 0x146a2a9c00d0016)) (q (w 0x13d22aac1b1035a 0x93c0cd44f58362 0x11760d8811b08ba 0x65a2abc4b90449) (w 0x6c424a433f867e 0x156615e849e892b 0xad414381f50a91 0x11dc171830b0076))) (q (q (w 0x12fc121826a8077 0xc541ee4477894a 0xc5c1fb43dd8632 0xad218bc3dd07aa) (w 0x5ea2adc30b03da 0x1576003800b016a 0x14a2afc2d50571 0x22c1f642218442)) (q (w 0x99429345618746 0x15841f684030146 0x149c26745638746 0x6722b2c2650a4f) (w 0x13622a9c3fd0aa6 0x66a120c4290482 0x159e0d884d981fa 0x15a600180050129)))))) (q (q (q (q (q (w 0x143600584f70a19 0x13622a9c2250aa5 0x3b403044d9835e 0x15722b5c2f90852) (w 0x11fc05b455d844a 0x4aa05bc197085a 0x142225ec189097a 0x7ba284c30b0506)) (q (w 0x3419441ef8616 0xc72194c00b000e 0x15b60058007001a 0x111c17e82bd0a91) (w 0xacc08b803485fb 0x14e416d45498616 0xc2c1b542db85b2 0x646237819086d7))) (q (q (w 0xc1a1dbc0d1076d 0xac42a4824d849a 0x3dc23c42b18616 0x11e6132839a88df) (w 0xff2132c26508c5 0x4e42084463822a 0x70a29cc19f0382 0x11b42b1456f8356)) (q (w 0x10241238317062a 0x14da123c3150622 0x14a4036846d0426 0xf3c13e80f702aa) (w 0x100c1de83c507da 0x101c18b8247062a 0x7f2123c3150a8e 0xd541b382a5059a)))) (q (q (q (w 0x79c046818f069e 0x22429b42a581ee 0xe7c15283e90982 0x55407b846d07ee) (w 0xf041e482b707f2 0xef418b824707ea 0x10f41db8442848f 0x4e413e83e700da)) (q (w 0x13841e28563040a 0x151c2b780ad0616 0x91c23583bd062a 0xe02152c317019e) (w 0x118a166c1e70116 0x11dc1b584a70546 0xfdc16683e904fa 0x11ac1cf83f309c2))) (q (q (w 0x15bc05683870356 0xa9415b83f5019e 0xf1a123c317048e 0x6dc16d42a58a22) (w 0x6dc05d43678386 0x70c151836b8376 0xb8c1b343b78a26 0x6dc2564367876e)) (q (w 0xb8c16d83b78192 0xdac136841c85b7 0x10a4151849f0ac6 0x2a416d82870a26) (w 0x91c18b831506ce 0x90422e84ac85b7 0x9060d582e304d2 0x91c16d856f0152))))) (q (q (q (q (w 0x3dc20142db862e 0xb6c2a34367879e 0xfce20783d085b7 0xe40a881e9004d) (w 0x6840a9813b01aa 0x63c093812b0226 0xcd41a68343031a 0xe1c04480a30662)) (q (w 0xfc405480ad073e 0x9e07b83e1075e 0xf240138525038d 0x6ec28f403987ea) (w 0x71c29080390a36 0x9441fa83c9004e 0x91c1de831707ee 0x942013c2db0782))) (q (q (w 0xb6c1fb83170ade 0x9041234039804e 0xc5c01c80a9004e 0x2241d040278a9a) (w 0x53c0be806f0aba 0xd3a01cc18d0312 0x3dc01c80d588a2 0x1484236832d067a)) (q (w 0x4e40e181bb033e 0x144c0304039838e 0xe407780eb0227 0x157201cc1c70a42) (w 0xc54201413b801a 0x15ac03f848882a3 0x6ec0db84470276 0x9c18b83bd0072)))) (q (q (q (w 0x314064814c8073 0x84c149841082a7 0x70409c8315079e 0xef423681510072) (w 0x3dc25e4039862e 0xcd41a18331069a 0xe601c854683d3 0x134c04985670a15)) (q (w 0x6ac05b842500e2 0x1cc13f80b78892 0x114c191848a8483 0x3ac09484f7068a) (w 0x9040be817f01a2 0x6ac27084250272 0xe418b8027077a 0xd0c29c40398a8e))) (q (q (w 0xe7a120c33503d2 0x7a4123c0a90a5e 0x7a60e381c1033e 0xd34044819f0319) (w 0x91c1a0839f0386 0xfec120841108da 0x3dc0f48139061e 0xfdc1fa83170792)) (q (w 0x7a601c83bd004e 0x94618b84e104a1 0x11a40a484df0a35 0x93c1ca42db815a) (w 0x3ac28d8453023e 0xfa42a680b702fe 0xb6c1c38153059a 0x7a4235839f04a2)))))))) (q (q (q (q (q (q (q (w 0x9c01c83f507ee 0xa2c2a44027862e 0xdac17e85488073 0x2de18b81c308d2) (w 0xd540ff81d508b1 0xcc20f4c52f066a 0x144c05184070a6a 0xc541e783c50426)) (q (w 0x9c05b843701de 0x11b40e1819f038e 0x4240f440b7862e 0xe7c23480ef01d6) (w 0x2dc1e4851b07ee 0x474013846d036e 0x2de18b81c70386 0x15241e5828b07f9))) (q (q (w 0x151a0f4c30b0176 0x2de05b82b7016e 0x3c421485590075 0xd341bb818d080e) (w 0xf1410980a30662 0x67c18a83cf0802 0x2dc05480270382 0x684162403b862e)) (q (w 0x8406983270316 0x44400880e903ba 0x12c0268129024e 0xcd41a682ef0686) (w 0x84c21c80a30662 0xffc1f183a30712 0xc541e783c5076a 0x2a403e803b0272)))) (q (q (q (w 0x2dc0568205077a 0x7941c04011862e 0x442a340218112 0x116414f82ce8023) (w 0x3440ea82b50576 0x4a421c81e501e2 0x102c0848381024e 0xcd4190834307ee)) (q (w 0xe7c1c382470112 0x2a405680110792 0xef4013830b016e 0x840074011862e) (w 0x2c19482b9063a 0xa2c1fe8007001a 0xc2c19e80bb006a 0xc0c0fa8352801f))) (q (q (w 0xc2c1b185528043 0xd8c1fe40358176 0xee05d830b03de 0xf2c1fe83150801) (w 0x6940d380bb0a36 0xca026c30b0356 0x125c07f853f04ae 0x70c0e080ad029a)) (q (w 0x9c185846b009a 0x11a2026c011062e 0x6ac2a3407d815a 0xc5c00881ab056e) (w 0x34e20b827e816f 0x93c12b855f0609 0xc2c24784a7032e 0xf1425983e681d3))))) (q (q (q (q (w 0x49c1a28323062a 0x4e41de80e901e2 0x3142a3827d0382 0x2dc0e080ef01a6) (w 0xc5c0138011009a 0x3a416183348223 0xf041f2854d0966 0x3bc069827d0222)) (q (w 0x31405b81c10272 0xc5c1de8011009a 0xe41124011804e 0xa2c09d40398176) (w 0x1360db836b0562 0x18c09c84430779 0x10fc0b680d102fa 0x4413f804d03d2))) (q (q (w 0x2de08e8317004e 0x2dc278816d0071 0xe60088027023a 0x5f2026c1bb0099) (w 0x2de0b9816d0a96 0x5ec23f806f0169 0x143c269406f82fa 0x2241bf40b582fe)) (q (w 0x34e109813d070a 0xdcc06984e703f9 0x79403780b501a2 0x48408b844b0ab6) (w 0xc2c10280b703d2 0xe40e380ad0152 0x4413f804d077a 0x13415b8317004e)))) (q (q (q (w 0xc5c013801104fe 0xe1c21d8380809b 0x6ec0f2854707ee 0x13c40b6800f0896) (w 0x2a4056804d04fa 0x441858039038e 0xfca007c317004e 0xd1419182a50622)) (q (w 0xa1428840398252 0x10ec1fd839f0346 0xc1a01cc0390792 0x53408f853f0042) (w 0x5fc0a780d10072 0xc2c13f807309e2 0x2b42308027077a 0x3c0e081390386))) (q (q (w 0x7f2010c3170022 0xe61ab80ad040a 0xc8c01c82470791 0x2d40688129068a) (w 0x14fc2ad81e500de 0x840a68115023e 0x11840e080ad0272 0xc2c1de800f0386)) (q (w 0x3e18b8011004e 0x72c14484f308e9 0x69c09d80bb006a 0x14fa010c30b034a) (w 0x55c01a80ff0066 0xce185827f09e2 0x18c0688443074d 0x5f40bd847f085a)))))) (q (q (q (q (q (w 0x13dc212854c806b 0x125c12b853e8073 0x4e401980350072 0x112423580210382) (w 0x44013830b001e 0x1cc244400f862e 0x44007827f0043 0xd628480608067)) (q (w 0xd201cc1ed017d 0x9f406e80db018a 0x3c01380110066 0x156c0fd80368067) (w 0x6ac05f8093020e 0x8413f80390186 0xbe2010c0db0892 0x3bc075817f00fe))) (q (q (w 0xcc01081c30382 0x44007807d008a 0x11ca007c317004e 0xeb2008c30b0952) (w 0x36006800b000e 0x8606e82a30225 0x32013c4010ad9 0xff428b400d87d6)) (q (w 0x130c08d84868067 0xde19c840e806b 0x3ac077849b02d5 0x116223813a8073) (w 0xf6a01cc0c50071 0xd60f281e7006a 0x148a026c4470449 0x6f425a406f8156)))) (q (q (q (w 0x2d6112842e80fb 0x1332037c1b900dd 0x1c27c40b782ae 0xdb425640078016) (w 0x34e0dd84b0817f 0x36e00e822d08ad 0xf1a074c11f0299 0x2da045c3990116)) (q (w 0x8e41f340ff88e2 0x24426c41118726 0x4615180108227 0x6a02bc0570909) (w 0xc2c016401b8596 0x46e282819a805b 0x7f2010c0c50041 0x73424c40c5840e))) (q (q (w 0x5ce0f88211042a 0x912019c2250065 0x54c0e0418d85d6 0x42a0e5c1b70343) (w 0xe409d41dd822a 0xe608e8447034a 0xaca0f4c15f0171 0x5040e041ed8592)) (q (w 0x62a0fdc1b903e3 0x65a0d1c1a30112 0x4b627b817b025a 0x7fe0cd81b10a19) (w 0x3f60ff80fd0a19 0x96a0ffc47907a5 0x2c4041420584de 0x84e0b884c48107))))) (q (q (q (q (w 0x16a116c27b04e9 0xfba02dc1cd03ee 0xdea0fbc40509c6 0xf041fa838f0a2a) (w 0x9460f3824a8473 0x8b212bc35d09c5 0x8b6023828303f2 0x61c201836704a1)) (q (w 0xfb418a83e8830f 0x9d618a83fa84a3 0x7a13dc40f07d1 0x7e14380c70512) (w 0xa24220822f0529 0x9da13fc30b050e 0x11c14181f905ce 0xa16214854c808f))) (q (q (w 0x53c16e82270269 0x3dc19283bd0316 0x234271824b06c2 0xb8c1fa839f0a2a) (w 0x136c0cf83dd0317 0x153414282e30432 0x2340c3424b84c2 0x1062046c3150746)) (q (w 0xef409a82270aae 0x92c1db81bb011a 0x9dc0e782610316 0xb8c10c84db033e) (w 0x107c046c2850a9a 0x6ec295800c830f 0x136c0468187076e 0x153417182850432)))) (q (q (q (w 0x2362238270801b 0xa1411e854d001a 0x34023854c801b 0x1534142823d011a) (w 0x100c2b08266801b 0x57407c8224808f 0x28a046c19b0332 0x36414d415d84ae)) (q (w 0x39414e40d98596 0x1392072c2cb03b2 0x42420d41878596 0x62e1fa83f703ce) (w 0x2a0e7c2d705ed 0xc541e441138226 0x2640e1423d879e 0x4d427e827f011a))) (q (q (w 0x102c0c5408d8352 0x2ac0cd80f107ee 0x6a40e181a90132 0x8f404683bd0a8e) (w 0x9e4006831304a2 0x62e10f82f6811b 0xbca046c22d0119 0x3411e41a98476)) (q (w 0xe6c29383da801b 0xfdc1668386845b 0x92e1f4839f07ea 0x15520c5c2190315) (w 0x6c40d683ab0632 0x340c584db0a56 0x2d20c5c08d05c6 0x89c20c40b58176))))))) (q (q (q (q (q (q (w 0x7e411d84288433 0x62c0d58519084a 0x62e04682e3001a 0x9c417182730351) (w 0x340c581b3084a 0x54070400d811a 0x23618a8406802b 0x5b402681a702c9)) (q (w 0x149c1cc404d8382 0xbda070c3c7079a 0x14f4052416589d6 0xc004807a8317) (w 0x5bc040805e8353 0xa404f809d043a 0x244004819b0332 0x20609e81268053))) (q (q (w 0xafc29f811d0499 0x46c280409d8616 0x10e02181428237 0x1560af80550339) (w 0x126a09ec01500f5 0xb2c14e414381c6 0x4a41de416f819e 0x6761a483f48333)) (q (w 0x702016c0d70059 0x69427d84fd025a 0x504015412d819a 0x912015c0f9034e) (w 0x47c27f41a7801e 0xa4417c41b38242 0x9362a284ee843b 0x95e06482ed0959)))) (q (q (q (w 0x7ba133c455062d 0x38c0ed41ef8506 0x50c067822309aa 0x1dc18e41438596) (w 0x50c1f3407580ea 0xc7203ac4d500ea 0xb240818055002a 0x36200ac07509aa)) (q (w 0x15626a847301b6 0x15427b811d0035 0x4d202ac17b0802 0x38c00a8055084e) (w 0x70c01c81c6802b 0x68c04480a68073 0x1d604683f880ab 0xc1a053c147015d))) (q (q (w 0x10dc07480af0132 0x3660d8845309c2 0x5e40b081e30a75 0x47625081e9003a) (w 0x362023c04707d9 0x9c404a40d98a06 0x256233849504d6 0xfe41f2810507d1)) (q (w 0x2ec04a854c820b 0xa7429d82a3019e 0x5841858447023a 0x740bc815702be) (w 0xaa4180409583d2 0x47612d825d042e 0x8440cd82af04bd 0x474283854f05fe))))) (q (q (q (q (w 0xbec12a8500823b 0x150c18241358a9e 0x64c0ca8135060e 0x16c183411d823a) (w 0x5cc135819306f2 0x47406782990542 0x584223830d0a9a 0x1dc038817902be)) (q (w 0x16e0f48095003a 0xcc411b833b096d 0xfa410680a506b2 0x2561fc83e5071e) (w 0xfb41f3811106b1 0x25404683150726 0x58402d8063029e 0x16e0f4807100ee))) (q (q (w 0x1c611d849f00f5 0x11cc03882730051 0x111c001809101fa 0x1de178853a8053) (w 0x2360e6826d09b6 0x36c04680770609 0x892038c00300e2 0x111c0ab82c108e6)) (q (w 0xbe417b82eb09d2 0x16c223802900e2 0xc1c0b0815f02f2 0x236083811a80ef) (w 0x246201815d07d9 0xc541fa815d07d1 0x66c04380930122 0xbdc17d808d04c2)))) (q (q (q (w 0x1dc0bc844700e2 0x58402d815f0052 0x65423980fc80ef 0x584014807100ee) (w 0x111c02d817902be 0x6ac18b40298a9a 0x5fc014c0290a9a 0xa4223813680b7)) (q (w 0x1c6148816a8053 0x32c06180d9095d 0x1de2a684fb001e 0xa2046c10303d9) (w 0x35c09d402980ee 0x15c0604077825a 0x11140d280b7020e 0x37422380770276))) (q (q (w 0x5ec215817d08fe 0x13cc00640298052 0x514016400d8616 0x15e0a0801a805b) (w 0x70a03bc3030a99 0x592048c1c70846 0x1fe07184d500fe 0x43414e82ad00ed)) (q (w 0x6a409e8017003a 0x334211802900f6 0x1fc104817102b2 0x38c185801b09aa) (w 0x5c1158164802f 0x33404884d501c6 0x111c016813a802f 0x153200bc01700ae)))))) (q (q (q (q (q (w 0x111c014813b0042 0xe1c037839e8037 0x9f41f2808108b6 0xd0c191840f07d2) (w 0x3dc2a0834f06a2 0x123200ec00f071e 0x70419a853f06aa 0x2bc08481b9014a)) (q (w 0xfdc061830b086e 0xe3c13e83e500d6 0xfea016c017001e 0x7041cf81bb00aa) (w 0x1ac016814900de 0x3c1c7827d07ca 0x15601483c9002e 0xfd402a852d07d1))) (q (q (w 0xef41fb83c9003a 0x153200ec029002e 0x10cc23d8261060e 0x103c29f833103ca) (w 0x47c09c830b033a 0xa400b83bd0792 0x15600d819f0382 0xf941fa82410aa1)) (q (w 0x1541f4827d005a 0xef40cf81c10292 0xe3c01483c90036 0x110a016c017001e) (w 0x10c403840558816 0xd3422683f50a92 0x22423283fb0662 0xe7c0dd81170242)))) (q (q (q (w 0x1540a4806f0382 0xfdc01483c9077a 0x18c0bd80d1002e 0xb400e814f02fa) (w 0x14741f6401d8036 0x18413780d10252 0x5241348307015e 0x6ec0e08139023e)) (q (w 0xc54007854d079e 0x5c1de801d04ce 0x9da00dc01b0052 0xaf42a7850704fa) (w 0x72c181830500fa 0x15340db82ed04ae 0x5e00d8017001e 0x6e20480470745))) (q (q (w 0x760e181ab0071 0x2fa016c05507ed 0x5240e0403985c6 0x2ac0d040478376) (w 0x3fa02ac1b50996 0x16c0bd40298052 0x16e06483d880af 0x3d2035c0cf030d)) (q (w 0xc5a037c1c905d6 0xb8c16c4017802e 0x1be0e8806e80e3 0x23203bc2cb098d) (w 0x8e41f4407b8366 0x6c40d680ba80ff 0x21605880848103 0x236217828f0a25))))) (q (q (q (q (w 0xca040c0810609 0x2a019c1ab084a 0x2e185803b0752 0xc34075812f0299) (w 0x9d201dc05709c2 0xec0104091861e 0x8201dc045002e 0x11401d814b09c2)) (q (w 0x11c425d83088077 0x2b400b854f048a 0x3d414081048127 0x36c0a7815b053a) (w 0x38c165820900c6 0x8dc04981cb09aa 0x128c25f81b70542 0xc54223803b05da))) (q (q (w 0x84022403b8446 0x74049c52100c7 0x4a201dc0910076 0x123c06880870526) (w 0x91c057409180ae 0xd1419183150792 0x24403080d10252 0x3a409c811504d2)) (q (w 0x6ec27681c1077a 0x30c0648097008e 0xc541fd803b04ce 0x124057403b861e) (w 0x51c014851a8093 0xe1c27080470296 0x12618a80490a9a 0xf94039823f0469)))) (q (q (q (w 0xc540248057002e 0x6ec010851a8093 0xc542a681c106b6 0xcdc05383ba80e7) (w 0x1141fa82ed0822 0x4e41e4802108e2 0x11c420883f48043 0x4e401084ed077a)) (q (w 0x14bc19a834300e6 0x5c2a683c907ca 0x25c01d8049062a 0xef4134849c8043) (w 0x4e406484ed023e 0x99c04983fa8077 0xc3c18a8021003a 0x12627680628043))) (q (q (w 0x70401d85310689 0x841e780630376 0x100c2b283ec8077 0x6dc0f1847101ea) (w 0xec17684a3097e 0x8422383f7002e 0xcc24584528077 0x4a41a283230052)) (q (w 0x3441de813901d6 0xec02b801509c2 0x5040cc40158042 0x542a640218272) (w 0x99c049854c802b 0x38c0e5401d803a 0x94000803c8053 0xd5c02581fd03e6))))))))) (q (q (q (q (q (q (q (w 0x60338065065e 0x841de802d068a 0x3ac022810f03f6 0x4241c781c10272) (w 0xa405481bd070e 0xf841d7839f00fa 0x34400a83150a9a 0x42214025803a)) (q (w 0x7ec01083bd068a 0x4e40758045021e 0x81c01481bd0382 0xe4c1c483f70a9a) (w 0xf8c1da80a90156 0x34400e80250746 0x3a41344001802a 0x13b402380610382))) (q (q (w 0x15c06480c30376 0xe8a00ec05700c6 0x154010c39f062a 0x42a68015003a) (w 0x56c06d816e802b 0x1240bf817b097e 0x5c2a6801509de 0x6a000c00100ae)) (q (w 0x7fc1164015862a 0x7da00bc3d307aa 0xcc403f84330622 0x98c00b85110002) (w 0x6fc13e80e1073a 0x6e1858190802f 0x7616c82f10465 0xa5400e8227039d)))) (q (q (q (w 0x58c0b080790616 0x8bc0388014803b 0x74c089801b003a 0xc2c00884830826) (w 0x5613f820f04fa 0x21200ec0230105 0x44c02182210046 0x89400784fb0616)) (q (w 0xee4187831c8047 0x58c16c80710046 0x4411f830b0906 0x72011c01504fe) (w 0xac089804300a6 0x89401182310826 0xc2c0088483047e 0x54007827f041e))) (q (q (w 0x1dc07782d2802b 0x1ec021824a803b 0x40400e82250226 0x9fc13e830b001e) (w 0x760b180150762 0xfd2011c02b062d 0x8040e985150036 0x8c07381d503ae)) (q (w 0x10ec050833506aa 0x9f418582250226 0x58c1d8827f041e 0xf0400e838f00d2) (w 0x46008801502c2 0xf5200ac415071d 0x4a40c18139095e 0xcd418f834302ea))))) (q (q (q (q (w 0xe3c03480150666 0x31409f40158782 0x2f401a83470902 0x61402683d307ae) (w 0xd540ba81830302 0xcd409c80b3063e 0x294221840d0666 0x9f4034810f029e)) (q (w 0xa74068816302c2 0xfc028401b8616 0x9941c18397003b 0xe941e18203040e) (w 0x4ac09c80f103de 0x10cc1a183550252 0x8e1df8331066a 0xe5c04381af0655))) (q (q (w 0xefc01184cf0146 0x584006827d0036 0x6e185829d01a2 0x6bc08c848b0335) (w 0x8c245809e8047 0x133c1c54023835e 0x741be40238046 0x7f4062838b0406)) (q (w 0x7bc1c881e704ca 0x4a4095813901e2 0xcd4219834306aa 0x6c1c680230662) (w 0x17c00c8003001a 0x540098163041e 0x34413f80df044a 0xef418581d9053a)))) (q (q (q (w 0x58400880e5001e 0xc1a001c27d029e 0x151c008c1b109ea 0x1c00882b7001a) (w 0x8bc14a829d01da 0x34185800305be 0x10bc2a6400384fe 0xf7c11382f6800f)) (q (w 0xe0388003000e 0x9f40dc8263002d 0xe001854c800f 0x50409881170381) (w 0x1532008c30b001e 0x3400182d50102 0x4c21583168027 0x7c2009c0030176))) (q (q (w 0xc05d8013000e 0x8fc10e8010800f 0xa0c00180bb000e 0xd9415340078006) (w 0xfd413d80f70662 0xa9a008c3e90792 0xdc1b4401581ee 0xc441e84015802a)) (q (w 0x541888404802f 0xfba00ac011002e 0xa0400880150622 0x9f400383bd0506) (w 0x1072003c0130006 0x2ec00680070376 0x153429583170006 0x84c10c84be8007)))))) (q (q (q (q (q (w 0xe2a68003001a 0x22a003c52b0169 0x11f41bb400d873a 0x1372008c331069a) (w 0xcec1a6837706de 0x142b484908027 0x8541298276800b 0x132200ac30505b2)) (q (w 0xc1864017834a 0x3bc07584588033 0x7618a83928037 0xcc00b82e90519) (w 0x6ac27081450282 0x6ac126821a802f 0x1412784708047 0x65c02c80230172))) (q (q (w 0x12b410d81030132 0x5c0d580010842 0xbb40a2803309be 0x1627081450066) (w 0x5c00280f900b5 0x4540e040058002 0x5e00081ab00b6 0x138200ec01d071d)) (q (w 0x5e0d580170a3e 0x417180f30959 0x6a011c0170356 0x87c17c824503be) (w 0x5c01984e101de 0x240b4402585da 0x129c012833f0216 0x140d5800105da)))) (q (q (q (w 0x962a78023002e 0xa615582ad052d 0x129c1ca8005067e 0x3bc0d580230002) (w 0x129401984e101d6 0x42a015c017004a 0xac26880090052 0x129c27080ef01d6)) (q (w 0x10841ca84a50066 0x6ac0008023004a 0x138200bc017000a 0x6ac00084a702a6) (w 0xa613083b2804b 0x5c002800f0619 0x401184a68057 0x6ac0e180ad02a6))) (q (q (w 0x5e00b84e1000a 0x5c01882c703b9 0x5e01584e1000a 0x40c5806d0635) (w 0x123c0788139077a 0x14a400284e1002e 0xd9c18a84d6800b 0x8e0a883f4802f)) (q (w 0x95c0e28039094d 0x400b854d0356 0x10d2015c0f1062e 0x26411d8015051e) (w 0xb8c134841d03f2 0x95c21284a70032 0x15340d58005091e 0xac07883170002))))) (q (q (q (q (w 0x240ee4015802e 0x2fc12b84a709a2 0x2601c83170002 0xe4004825702cd) (w 0x153409283170002 0x5e0e083168013 0x12e405d40098012 0x59c02e82e300e2)) (q (w 0x15340d581bb08be 0x240b683170002 0x6624985168013 0x22412882050041) (w 0xb44043820b08de 0x1d411e8155031e 0x4011831b0072 0xd3405f82e10616))) (q (q (w 0x4e409383410676 0x2400b8019002a 0x5e2a68317024a 0x6240aa808d00e9) (w 0xc6c11e80210a66 0x67c00480150002 0x5c2a681bd0356 0xc5428d4017862e)) (q (w 0x5240a58023804e 0x1a40c54027862e 0x5418b8461003a 0x8f404480210272) (w 0xc5c09280090032 0xac06a818e8057 0x4e400a823d02aa 0x2400c803900ea)))) (q (q (q (w 0xc5c0e08317024a 0x2618b80010636 0x6618b80010635 0xa8c121823f08e9) (w 0xc8c255801d08e6 0x33c0aa818906a2 0x84063800700ea 0x5c00a823d0046)) (q (w 0x6ac0db81bb033e 0x6418b8009037a 0xaf422740098a9a 0xbd4181830503c6) (w 0x5618b81b705da 0x8a00bc1df08b1 0x6625f82f901de 0xa2c15f82bd0476))) (q (q (w 0x1532015c54d0012 0x11c400440198032 0x79423d823c805b 0xcc428080250866) (w 0x9c0c580a501e2 0xc0c18382ed04c2 0x1a4004854d024a 0x7418b80010636)) (q (w 0x8a400d40258272 0x6ec0db80190016 0x153418b802b004a 0x49400782510012) (w 0x8f2005c02d0006 0x6ac00680a50022 0xc6c034854d037a 0x70400e83170002))))))) (q (q (q (q (w 0x3c00180750016 0x96418b8125005a 0x2740e040038012 0xc5c00481bb08e2) (w 0xd7c124400b8a9a 0x94410684dd06e2 0xc1c03a82610016 0x34c15f82e105c6)) (q (w 0x14a4004831b0376 0xc002823d0002 0x4a005c3170a9a 0x23c036820d0052) (w 0x14a418d82e50662 0xc002823d0002 0x3612883170a9a 0x34008c0f300e9))) (q (q (w 0xc5c2a680010012 0x40798008801b 0xc6a009c3170a9a 0x400185290966) (w 0x5dc1a58323062e 0x1d40aa852900da 0xc002823d0026 0xc5c000831b0a9a)) (q (w 0x1bc0db8022800b 0xa5c0f581d30546 0xb1c00f800b03c2 0x34418b8001024a) (w 0x342a68009000a 0x5e15080168027 0x7040378019034e 0x2c0018125062e)))) (q (q (q (w 0x24238800501a2 0xbd2005c00d0a9a 0x11cc1518017031a 0x344009800b06d6) (w 0xc238800f000a 0x2409283170a9a 0x13f412b80228007 0xc5c00183bd0282)) (q (w 0x12fa002c3170382 0x8c0028425002a 0xc1de831709fa 0x13c0fa80408013) (w 0xbc15a83070136 0x3ec15f81330246 0xb2400483750282 0xc5c00183bd000a))) (q (q (w 0x6f42988020800b 0xc5c00281ab047a 0xd441bb80108013 0x8f401080890012) (w 0x6f40cf80010636 0x618b80050356 0x8c063800700d5 0x6dc0dd8003077a)) (w 0x15340008317000a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1639100 : (runProg 5 (evenMask 217) (s1639100,get4 s1639100 0) p1639100).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h7 h15 h16 h31 h39 h55 h64 h79 h92 h95 h97 h103 h112 h115 h120 h124 h125 h128
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u61 := (R u64 (R u63 Z3232 63) 64)
  have u59 := (R u64 (R u63 Z3233 63) 64)
  have u47 := (R u64 (R u63 Z3235 63) 64)
  have u2 := Z3893
  have u66 := Z3894
  have u123 := (R u127 (R u124 (R u115 Z3049 115) 124) 127)
  have good : Claims4 f s1639100 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R (R u39 (R Z1984 u7 7) 39) u47 47) u55 55),(R Z4146 u120 120),(R (R u1 Z18 1) u2 2)⟩,⟨Z604,Z2488,Z604,Z604⟩,⟨Z1063,(R (R Z3224 u125 125) u128 128),Z1063,Z1063⟩,⟨Z1397,Z3899,Z1397,Z1397⟩⟩,⟨⟨(R Z165 u2 2),(R u98 Z2163 98),(R Z165 u2 2),(R Z165 u2 2)⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R u124 (R u115 Z2681 115) 124),(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨(R u82 Z1120 82),Z3335,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1506,Z3954,Z1506,Z1506⟩⟩,⟨⟨(R Z295 u66 66),(R u124 Z2265 124),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u82 Z903 82),Z2799,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨Z1210,Z3538,Z1210,Z1210⟩,⟨(R (R (R Z1654 u92 92) u95 95) u128 128),(R Z4041 u112 112),(R (R (R Z1654 u92 92) u95 95) u128 128),(R (R (R Z1654 u92 92) u95 95) u128 128)⟩⟩,⟨⟨(R Z510 u66 66),Z2329,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z960,Z2965,Z960,Z960⟩,⟨Z1274,Z3741,Z1274,Z1274⟩,⟨(R u98 Z1828 98),(R Z4085 u112 112),(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u39 Z2021 39),(R Z4164 u120 120),(R u65 Z28 65)⟩,⟨(R u15 Z621 15),(R u98 (R u82 Z2583 82) 98),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1070,(R Z3229 u128 128),Z1070,Z1070⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z3914 u120 120),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z226 65),Z2201,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z815,Z2729,Z815,Z815⟩,⟨(R (R (R Z1154 u7 7) u31 31) u55 55),Z3366,(R (R (R Z1154 u7 7) u31 31) u55 55),(R (R (R Z1154 u7 7) u31 31) u55 55)⟩,⟨Z1529,Z3986,Z1529,Z1529⟩⟩,⟨⟨Z353,(R (R Z2299 u47 47) u61 61),Z353,Z353⟩,⟨(R u82 Z910 82),(R u127 Z2847 127),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1222,Z3575,Z1222,Z1222⟩,⟨(R u98 Z1736 98),(R Z4056 u112 112),(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u15 Z518 15),Z2345,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u18 Z973 18),Z2998,(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1285,Z3809,Z1285,Z1285⟩,⟨(R u39 Z1868 39),(R Z4124 u112 112),(R u39 Z1868 39),(R u39 Z1868 39)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z2114 u97 97),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z652,(R u115 Z2624 115),Z652,Z652⟩,⟨(R u18 Z1082 18),(R u64 (R u63 Z3267 63) 64),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z1478,Z3935,Z1478,Z1478⟩⟩,⟨⟨(R u65 Z237 65),Z2209,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z827 u79 79) u112 112),(R Z2747 u125 125),(R (R Z827 u79 79) u112 112),(R (R Z827 u79 79) u112 112)⟩,⟨(R Z1177 u95 95),Z3462,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z1535,(R Z4000 u112 112),Z1535,Z1535⟩⟩,⟨⟨Z402,Z2307,Z402,Z402⟩,⟨Z917,(R (R Z2935 u59 59) u61 61),Z917,Z917⟩,⟨Z1236,Z3595,Z1236,Z1236⟩,⟨(R u98 Z1742 98),Z4064,(R u98 Z1742 98),(R u98 Z1742 98)⟩⟩,⟨⟨Z546,Z2374,Z546,Z546⟩,⟨Z1023,(R u124 Z3111 124),Z1023,Z1023⟩,⟨(R u82 Z1323 82),Z3840,(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R (R Z1901 u97 97) u103 103),(R Z4133 u112 112),(R (R Z1901 u97 97) u103 103),(R (R Z1901 u97 97) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z2154 98),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z701,(R (R u115 Z2644 115) u123 123),Z701,Z701⟩,⟨(R u82 Z1108 82),(R u64 (R u63 Z3274 63) 64),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3945,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z249,Z2230,Z249,Z249⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2752 u125 125),(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1182,Z3467,Z1182,Z1182⟩,⟨Z1540,Z4016,Z1540,Z1540⟩⟩,⟨⟨(R u65 Z449 65),(R Z2323 u125 125),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u115 Z950 115),(R (R Z2959 u123 123) u125 125),(R u115 Z950 115),(R u115 Z950 115)⟩,⟨Z1264,Z3719,Z1264,Z1264⟩,⟨(R u115 Z1792 115),Z4072,(R u115 Z1792 115),(R u115 Z1792 115)⟩⟩,⟨⟨(R Z559 u79 79),(R Z2378 u112 112),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1051,(R (R u124 (R (R Z3122 u92 92) u123 123) 124) u128 128),Z1051,Z1051⟩,⟨Z1381,Z3868,Z1381,Z1381⟩,⟨(R u98 Z1948 98),(R Z4138 u112 112),(R u98 Z1948 98),(R u98 Z1948 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z2011,(R Z4158 u120 120),(R u65 Z24 65)⟩,⟨Z613,(R u115 Z2525 115),Z613,Z613⟩,⟨Z1064,(R (R Z3225 u125 125) u128 128),Z1064,Z1064⟩,⟨Z1400,Z3901,Z1400,Z1400⟩⟩,⟨⟨(R Z190 u66 66),Z2170,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R (R (R (R u15 (R Z748 u7 7) 15) u16 16) u31 31) u47 47),(R u124 (R u115 Z2682 115) 124),(R (R (R (R u15 (R Z748 u7 7) 15) u16 16) u31 31) u47 47),(R (R (R (R u15 (R Z748 u7 7) 15) u16 16) u31 31) u47 47)⟩,⟨Z1126,Z3337,Z1126,Z1126⟩,⟨Z1510,(R Z3957 u120 120),Z1510,Z1510⟩⟩,⟨⟨Z329,(R u124 Z2269 124),Z329,Z329⟩,⟨(R u82 Z906 82),(R Z2802 u120 120),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1211,Z3540,Z1211,Z1211⟩,⟨(R (R (R Z1655 u92 92) u95 95) u128 128),Z4045,(R (R (R Z1655 u92 92) u95 95) u128 128),(R (R (R Z1655 u92 92) u95 95) u128 128)⟩⟩,⟨⟨Z512,Z2332,Z512,Z512⟩,⟨(R u115 Z961 115),(R u124 Z2992 124),(R u115 Z961 115),(R u115 Z961 115)⟩,⟨Z1280,Z3763,Z1280,Z1280⟩,⟨(R u98 Z1839 98),(R Z4095 u120 120),(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2064,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u15 Z622 15),(R u98 (R u82 Z2586 82) 98),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1072,(R u127 Z3260 127),Z1072,Z1072⟩,⟨(R (R Z1470 u31 31) u61 61),Z3918,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z231 65),Z2203,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z817,Z2730,Z817,Z817⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),Z3375,(R (R (R Z1155 u7 7) u31 31) u55 55),(R (R (R Z1155 u7 7) u31 31) u55 55)⟩,⟨Z1530,Z3988,Z1530,Z1530⟩⟩,⟨⟨(R (R Z377 u7 7) u16 16),(R (R Z2300 u47 47) u61 61),(R (R Z377 u7 7) u16 16),(R (R Z377 u7 7) u16 16)⟩,⟨(R u82 Z912 82),(R u127 (R u115 Z2850 115) 127),(R u82 Z912 82),(R u82 Z912 82)⟩,⟨Z1225,Z3578,Z1225,Z1225⟩,⟨(R u98 Z1737 98),Z4058,(R u98 Z1737 98),(R u98 Z1737 98)⟩⟩,⟨⟨(R u15 Z519 15),Z2361,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u82 Z997 82),(R u124 Z3003 124),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1286,Z3829,Z1286,Z1286⟩,⟨Z1886,Z4126,Z1886,Z1886⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u98 Z2145 98),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z664,(R u115 Z2639 115),Z664,Z664⟩,⟨(R u18 Z1087 18),(R u64 (R u63 Z3268 63) 64),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨Z1479,(R Z3936 u120 120),Z1479,Z1479⟩⟩,⟨⟨(R u65 Z238 65),(R Z2220 u123 123),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z2748 u125 125),(R u18 (R u1 Z836 1) 18),(R u18 (R u1 Z836 1) 18)⟩,⟨(R Z1179 u95 95),Z3463,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z1536,Z4008,Z1536,Z1536⟩⟩,⟨⟨(R u65 Z440 65),Z2309,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z922,(R (R Z2938 u59 59) u61 61),Z922,Z922⟩,⟨Z1247,Z3596,Z1247,Z1247⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),Z4069,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩,⟨⟨Z548,Z2375,Z548,Z548⟩,⟨Z1025,(R (R u124 (R Z3118 u123 123) 124) u128 128),Z1025,Z1025⟩,⟨(R u82 Z1332 82),Z3854,(R u82 Z1332 82),(R u82 Z1332 82)⟩,⟨(R u34 Z1912 34),(R Z4134 u112 112),(R u34 Z1912 34),(R u34 Z1912 34)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 Z2157 98),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z712,(R (R u115 Z2645 115) u123 123),Z712,Z712⟩,⟨(R u82 Z1109 82),Z3317,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3946,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z261,(R u124 Z2252 124),Z261,Z261⟩,⟨(R u82 (R u65 Z866 65) 82),Z2753,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1188,Z3488,Z1188,Z1188⟩,⟨Z1541,(R Z4025 u112 112),Z1541,Z1541⟩⟩,⟨⟨(R u65 Z450 65),(R Z2325 u125 125),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z951,(R (R Z2960 u123 123) u125 125),Z951,Z951⟩,⟨Z1265,Z3722,Z1265,Z1265⟩,⟨(R (R Z1794 u97 97) u103 103),Z4074,(R (R Z1794 u97 97) u103 103),(R (R Z1794 u97 97) u103 103)⟩⟩,⟨⟨(R Z560 u79 79),(R Z2379 u112 112),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1053,Z3220,Z1053,Z1053⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),Z3875,(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z1389 u92 92) u95 95) u123 123)⟩,⟨(R u98 Z1950 98),(R Z4140 u112 112),(R u98 Z1950 98),(R u98 Z1950 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u39 Z2019 39),Z4161,(R u65 Z25 65)⟩,⟨(R Z617 u92 92),(R Z2539 u97 97),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1065,(R (R Z3226 u125 125) u128 128),Z1065,Z1065⟩,⟨Z1402,Z3902,Z1402,Z1402⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z2193 u47 47) u59 59),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R (R (R u15 (R Z749 u7 7) 15) u16 16) u31 31) u47 47),(R (R Z2724 u55 55) u61 61),(R (R (R (R u15 (R Z749 u7 7) 15) u16 16) u31 31) u47 47),(R (R (R (R u15 (R Z749 u7 7) 15) u16 16) u31 31) u47 47)⟩,⟨Z1129,Z3339,Z1129,Z1129⟩,⟨Z1527,Z3960,Z1527,Z1527⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z2271 u112 112),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨(R u82 Z907 82),(R Z2805 u120 120),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1213,Z3542,Z1213,Z1213⟩,⟨(R (R Z1656 u95 95) u128 128),(R Z4046 u120 120),(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩⟩,⟨⟨(R u15 Z513 15),Z2333,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u115 Z962 115),(R u124 Z2994 124),(R u115 Z962 115),(R u115 Z962 115)⟩,⟨Z1282,Z3803,Z1282,Z1282⟩,⟨Z1852,(R Z4115 u112 112),Z1852,Z1852⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2076,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z628,(R u98 (R u82 Z2587 82) 98),Z628,Z628⟩,⟨Z1074,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z1074,Z1074⟩,⟨(R (R Z1471 u31 31) u61 61),Z3930,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z232 65),Z2205,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z820,Z2733,Z820,Z820⟩,⟨Z1156,Z3395,Z1156,Z1156⟩,⟨Z1533,Z3998,Z1533,Z1533⟩⟩,⟨⟨(R (R Z378 u7 7) u16 16),Z2304,(R (R Z378 u7 7) u16 16),(R (R Z378 u7 7) u16 16)⟩,⟨(R u82 Z914 82),(R u64 Z2873 64),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R Z1231 u120 120),Z3591,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u98 Z1739 98),Z4060,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u15 Z531 15),Z2363,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u82 Z1000 82),(R u124 Z3004 124),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u82 Z1319 82),Z3830,(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨Z1898,(R Z4129 u120 120),Z1898,Z1898⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z2148 98),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z666 u79 79),(R (R u115 Z2641 115) u123 123),(R Z666 u79 79),(R Z666 u79 79)⟩,⟨(R u82 Z1103 82),(R u64 (R u63 Z3272 63) 64),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1490,Z3942,Z1490,Z1490⟩⟩,⟨⟨(R u65 Z239 65),(R Z2221 u123 123),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z2750 u125 125),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1180 u95 95),Z3464,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z1538,(R Z4009 u120 120),Z1538,Z1538⟩⟩,⟨⟨(R u65 Z443 65),Z2311,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z934,Z2947,Z934,Z934⟩,⟨Z1248,Z3684,Z1248,Z1248⟩,⟨Z1746,(R Z4070 u112 112),Z1746,Z1746⟩⟩,⟨⟨Z554,(R Z2376 u112 112),Z554,Z554⟩,⟨Z1037,(R (R u124 (R (R Z3119 u92 92) u123 123) 124) u128 128),Z1037,Z1037⟩,⟨(R Z1362 u31 31),Z3861,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R u98 Z1936 98),(R Z4136 u112 112),(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u98 Z2158 98),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z721,(R (R u115 Z2646 115) u123 123),Z721,Z721⟩,⟨(R u82 Z1113 82),Z3321,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3951,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R Z272 u2 2),(R u124 Z2257 124),(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2787,(R u18 (R Z900 u2 2) 18),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1192,Z3489,Z1192,Z1192⟩,⟨Z1542,(R Z4030 u120 120),Z1542,Z1542⟩⟩,⟨⟨(R u65 Z452 65),(R Z2326 u125 125),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u115 Z952 115),(R (R Z2961 u123 123) u125 125),(R u115 Z952 115),(R u115 Z952 115)⟩,⟨Z1268,Z3735,Z1268,Z1268⟩,⟨(R u34 Z1803 34),(R Z4075 u120 120),(R u34 Z1803 34),(R u34 Z1803 34)⟩⟩,⟨⟨Z565,(R u127 Z2420 127),Z565,Z565⟩,⟨Z1057,Z3221,Z1057,Z1057⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),Z3895,(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z1390 u92 92) u95 95) u123 123)⟩,⟨(R (R (R u39 (R Z1982 u7 7) 39) u47 47) u55 55),Z4144,(R (R (R u39 (R Z1982 u7 7) 39) u47 47) u55 55),(R (R (R u39 (R Z1982 u7 7) 39) u47 47) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u39 Z2020 39),(R Z4162 u120 120),(R u65 Z26 65)⟩,⟨Z618,(R u98 (R u82 Z2577 82) 98),Z618,Z618⟩,⟨Z1069,(R (R Z3227 u125 125) u128 128),Z1069,Z1069⟩,⟨Z1447,(R Z3909 u112 112),Z1447,Z1447⟩⟩,⟨⟨(R Z218 u7 7),Z2197,(R Z218 u7 7),(R Z218 u7 7)⟩,⟨(R (R (R u15 (R Z750 u7 7) 15) u31 31) u47 47),(R (R Z2726 u55 55) u61 61),(R (R (R u15 (R Z750 u7 7) 15) u31 31) u47 47),(R (R (R u15 (R Z750 u7 7) 15) u31 31) u47 47)⟩,⟨(R (R (R Z1153 u7 7) u31 31) u55 55),Z3352,(R (R (R Z1153 u7 7) u31 31) u55 55),(R (R (R Z1153 u7 7) u31 31) u55 55)⟩,⟨Z1528,Z3982,Z1528,Z1528⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z2276,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨(R u82 Z909 82),(R u127 (R u115 Z2843 115) 127),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1216,Z3547,Z1216,Z1216⟩,⟨(R (R (R Z1657 u92 92) u95 95) u128 128),Z4055,(R (R (R Z1657 u92 92) u95 95) u128 128),(R (R (R Z1657 u92 92) u95 95) u128 128)⟩⟩,⟨⟨(R u15 Z517 15),Z2339,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z964,Z2997,Z964,Z964⟩,⟨Z1283,Z3806,Z1283,Z1283⟩,⟨(R u39 Z1866 39),(R Z4120 u120 120),(R u39 Z1866 39),(R u39 Z1866 39)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z2093,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u15 Z634 15),(R u115 Z2621 115),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1076,(R u64 (R u63 Z3266 63) 64),Z1076,Z1076⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z3931 u112 112),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z233 65),Z2207,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z825 u79 79) u112 112),Z2742,(R (R Z825 u79 79) u112 112),(R (R Z825 u79 79) u112 112)⟩,⟨Z1162,Z3397,Z1162,Z1162⟩,⟨Z1534,(R Z3999 u112 112),Z1534,Z1534⟩⟩,⟨⟨Z381,Z2306,Z381,Z381⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z2882 u55 55),(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1235,Z3594,Z1235,Z1235⟩,⟨(R u98 Z1740 98),(R Z4061 u120 120),(R u98 Z1740 98),(R u98 Z1740 98)⟩⟩,⟨⟨Z541,Z2365,Z541,Z541⟩,⟨(R u82 Z1009 82),Z3016,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u82 Z1322 82),Z3835,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R (R Z1900 u97 97) u103 103),Z4132,(R (R Z1900 u97 97) u103 103),(R (R Z1900 u97 97) u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z2151 98),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z671,(R (R u115 Z2642 115) u123 123),Z671,Z671⟩,⟨(R u82 Z1107 82),(R u64 (R u63 Z3273 63) 64),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3944,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z244,Z2223,Z244,Z244⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2751 u125 125),(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1181 u95 95),Z3465,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z1539,(R Z4010 u120 120),Z1539,Z1539⟩⟩,⟨⟨(R u65 Z446 65),Z2317,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z948,Z2948,Z948,Z948⟩,⟨Z1262,Z3686,Z1262,Z1262⟩,⟨(R u115 Z1780 115),Z4071,(R u115 Z1780 115),(R u115 Z1780 115)⟩⟩,⟨⟨Z558,(R Z2377 u112 112),Z558,Z558⟩,⟨Z1038,(R (R u124 (R (R Z3120 u92 92) u123 123) 124) u128 128),Z1038,Z1038⟩,⟨(R (R Z1367 u31 31) u59 59),Z3866,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,⟨(R u98 Z1937 98),(R (R Z4137 u112 112) u120 120),(R u98 Z1937 98),(R u98 Z1937 98)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u98 Z2160 98),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z722,Z2647,Z722,Z722⟩,⟨(R u82 Z1115 82),Z3333,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1500,(R Z3952 u112 112),Z1500,Z1500⟩⟩,⟨⟨Z287,(R u124 Z2259 124),Z287,Z287⟩,⟨(R u82 Z901 82),Z2788,(R u82 Z901 82),(R u82 Z901 82)⟩,⟨Z1208,Z3491,Z1208,Z1208⟩,⟨Z1606,Z4040,Z1606,Z1606⟩⟩,⟨⟨(R Z509 u66 66),(R Z2328 u125 125),(R Z509 u66 66),(R Z509 u66 66)⟩,⟨(R u115 Z953 115),(R (R Z2964 u123 123) u125 125),(R u115 Z953 115),(R u115 Z953 115)⟩,⟨Z1273,Z3739,Z1273,Z1273⟩,⟨(R u98 Z1827 98),Z4078,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩,⟨⟨Z598,(R (R (R Z2430 u79 79) u103 103) u112 112),Z598,Z598⟩,⟨Z1058,Z3222,Z1058,Z1058⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),Z3896,(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R Z1392 u92 92) u95 95) u123 123)⟩,⟨(R (R (R u39 (R Z1983 u7 7) 39) u47 47) u55 55),(R Z4145 u120 120),(R (R (R u39 (R Z1983 u7 7) 39) u47 47) u55 55),(R (R (R u39 (R Z1983 u7 7) 39) u47 47) u55 55)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1639100 ok1639100)
