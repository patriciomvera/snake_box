import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2569185 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 10200793112) (lf 90119) (lf 90119)) (lf 26941189349415) (lf 120410953392339) (lf 66528306159701)) (node (node (lf 43433863667727) (lf 117659421818926) (lf 43433863667727) (lf 43433863667727)) (lf 31339772698647) (lf 103971162662587912732344344) (lf 8658067521)) (node (node (lf 963870385950048390) (lf 126458467762266) (lf 963870385950048390) (lf 963870385950048390)) (lf 106115557187741) (lf 1135028616763703452) (lf 3473719)) (node (lf 6509813789) (lf 14564270217) (lf 15906660523) (lf 3539297))) (node (node (node (lf 13355786375) (lf 138548666662936) (lf 13355786375) (lf 13355786375)) (lf 35737416622125) (lf 7852433491) (lf 2039929)) (node (node (lf 7674638247921714299016) (lf 131953610063926) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 66524816023607) (lf 51133398278171) (lf 3449251)) (node (node (lf 1269787) (lf 133056342933606) (lf 1269787) (lf 1269787)) (lf 106115557171377) (lf 53332555800657) (lf 3522881)) (node (lf 10625756967207180632080) (lf 7315529805) (lf 16980517101) (lf 3285391))) (node (node (node (lf 5033287691) (lf 136349911810076) (lf 5033287691) (lf 5033287691)) (lf 131953275027600) (lf 12617996333166656897094) (lf 8389615731)) (node (node (lf 14161207443) (lf 12885540928) (lf 14161207443) (lf 14161207443)) (lf 16711622809) (lf 122610245066907) (lf 3522847)) (node (lf 102814874558603) (lf 1745101) (lf 57731273482311) (lf 3359055)) (node (lf 88859811084653856798556166) (lf 12322848423588720623686) (lf 13577380161131920359472) (lf 3375481))) (node (node (node (lf 112710479093899) (lf 16643981342) (lf 112710479093899) (lf 112710479093899)) (lf 133603213598867) (lf 999917878962176150) (lf 114852675792886373586534460)) (node (node (lf 47830836371475) (lf 14630469710) (lf 47830836371475) (lf 47830836371475)) (lf 103366643826858) (lf 68725987057749) (lf 3326251)) (node (lf 121506572181645) (lf 126457260597382) (lf 62129454243881) (lf 3539287)) (node (lf 32438747504683) (lf 101553901350691461164236816) (lf 63228563054643) (lf 3539327)))) (node (node (node (node (lf 1204363) (lf 102264782405656) (lf 1204363) (lf 1204363)) (lf 1360113478899417102) (lf 133604958691475) (lf 13724936101522781798484)) (node (node (lf 96216999387271) (lf 126455514972206) (lf 96216999387271) (lf 96216999387271)) (lf 1396146674501730326) (lf 119311441764505) (lf 8657969249)) (node (node (lf 101715094462613) (lf 138553095848026) (lf 101715094462613) (lf 101715094462613)) (lf 139100906021021) (lf 6510338139) (lf 3277113)) (node (lf 4362330129) (lf 50033081294923) (lf 15235375275) (lf 3342691))) (node (node (node (lf 11208417415) (lf 100066027552796) (lf 11208417415) (lf 11208417415)) (lf 35737416622097) (lf 14564368595) (lf 66527500640313)) (node (node (lf 1204243) (lf 12482797626) (lf 1204243) (lf 1204243)) (lf 66524816023593) (lf 50033349713947) (lf 3383707)) (node (node (lf 32437673615379) (lf 136355548954736) (lf 32437673615379) (lf 32437673615379)) (lf 12953551024) (lf 8657838169) (lf 3227973)) (node (lf 811043) (lf 15906480331) (lf 138554573168844) (lf 3457393))) (node (node (node (lf 9597722763) (lf 12214255646) (lf 9597722763) (lf 9597722763)) (lf 63225878470707) (lf 122610110882003) (lf 8255332411)) (node (node (lf 7748434236364146507923) (lf 12885729344) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 33539064422427) (lf 999920078253867162) (lf 3178789)) (node (lf 120409073868939) (lf 56630151028807) (lf 1612345298024710182) (lf 3539279)) (node (lf 127005875298439) (lf 1712209) (lf 1085498367919587536) (lf 3539321))) (node (node (node (lf 1171471) (lf 12885426211) (lf 1171471) (lf 1171471)) (lf 1466517) (lf 1777753) (lf 139104597410012)) (node (node (lf 47832447049751) (lf 16107044942) (lf 47832447049751) (lf 47832447049751)) (lf 1548349) (lf 68725987057693) (lf 3457327)) (node (lf 990895282651873428) (lf 7047028807) (lf 66528037642281) (lf 3391835)) (node (lf 102816082649227) (lf 1728595) (lf 13651113095330339110962) (lf 95667175669776)))) (node (node (node (node (lf 1543626759) (lf 117657945423896) (lf 1543626759) (lf 1543626759)) (lf 97318524477583) (lf 133605361344659) (lf 16712114419)) (node (node (lf 3288473615) (lf 138550143057966) (lf 3288473615) (lf 3288473615)) (lf 828762948696850582) (lf 136903762026649) (lf 3187075)) (node (node (lf 119307280490633) (lf 16241279072) (lf 119307280490633) (lf 119307280490633)) (lf 16980091037) (lf 6376087639) (lf 3506491)) (node (lf 6509797401) (lf 13758980235) (lf 129757540335786) (lf 3506535))) (node (node (node (lf 84122371432583) (lf 10469621788) (lf 84122371432583) (lf 84122371432583)) (lf 62126769446953) (lf 14832836821) (lf 13872528070709319761976)) (node (node (lf 3422773267) (lf 12483035194) (lf 3422773267) (lf 3422773267)) (lf 12953526455) (lf 104576584825608357357895706) (lf 3277079)) (node (node (lf 50031738740763) (lf 138555109113976) (lf 50031738740763) (lf 50031738740763)) (lf 614467) (lf 13060808269526108487714) (lf 3211591)) (node (lf 30239724216359) (lf 14027432077) (lf 1958119) (lf 3359091))) (node (node (node (lf 10403045515) (lf 639006) (lf 10403045515) (lf 10403045515)) (lf 12282388627) (lf 122610110881943) (lf 68727732019293)) (node (node (lf 117108525703317) (lf 136352327729216) (lf 117108525703317) (lf 117108525703317)) (lf 67623924949019) (lf 1810525) (lf 3309861)) (node (lf 1286173) (lf 56630151012359) (lf 127008828350631) (lf 3277139)) (node (lf 126456052375686) (lf 62127843434569) (lf 1085498367650955440) (lf 3391869))) (node (node (node (lf 43432789811215) (lf 15435874339) (lf 43432789811215) (lf 43432789811215)) (lf 2007225) (lf 66526963769431) (lf 1139544861982818492)) (node (node (lf 118207768879251) (lf 119861129461846) (lf 118207768879251) (lf 118207768879251)) (lf 68723570860077) (lf 121510733455517) (lf 3309873)) (node (lf 2080595991) (lf 99135754527527676485877768) (lf 136904835915977) (lf 3244381)) (node (lf 102266259726474) (lf 63228026200147) (lf 134706483585203) (lf 119856431841296)))) (node (node (node (node (lf 4764917767) (lf 126454038577176) (lf 4764917767) (lf 4764917767)) (lf 1071953480082866318) (lf 1089990970819895442) (lf 139104933028053)) (node (node (lf 114908697043081) (lf 117659958689846) (lf 114908697043081) (lf 114908697043081)) (lf 100617260679318) (lf 1117012018828214424) (lf 3285391)) (node (node (lf 972878684850667668) (lf 16107044965) (lf 972878684850667668) (lf 972878684850667668)) (lf 4362575929) (lf 6376054815) (lf 3309885)) (node (lf 6509764625) (lf 5436448843) (lf 68727060930605) (lf 3178861))) (node (node (node (lf 109961364447366) (lf 10469810204) (lf 109961364447366) (lf 109961364447366)) (lf 132504104607919) (lf 9003002018649834406036) (lf 136905574121656)) (node (node (lf 10403094675) (lf 133053390143546) (lf 10403094675) (lf 10403094675)) (lf 136902151184567) (lf 122610379350171) (lf 3408159)) (node (lf 85232590831888008332066826) (lf 696397) (lf 860261) (lf 3162443)) (node (lf 56628540203047) (lf 8707854109071898132620) (lf 62129722695761) (lf 3277173))) (node (node (node (lf 13624369291) (lf 827422) (lf 13624369291) (lf 13624369291)) (lf 16308920467) (lf 118211661586583) (lf 114852675792889672658419804)) (node (node (lf 30238650343447) (lf 786499) (lf 30238650343447) (lf 30238650343447)) (lf 11585104750433446215706) (lf 53332555816989) (lf 3309863)) (node (lf 121506572230805) (lf 118210990497927) (lf 1071983720075411622) (lf 3408215)) (node (lf 7046766631) (lf 62128917192781) (lf 67627817787443) (lf 3408255))) (node (node (node (lf 43433863536651) (lf 102266258800686) (lf 43433863536651) (lf 43433863536651)) (lf 1098981675520901268) (lf 66526963769429) (lf 1949918)) (node (node (lf 118209782145171) (lf 133055269191766) (lf 118209782145171) (lf 118209782145171)) (lf 11658630518499585654812) (lf 139103053717661) (lf 3309875)) (node (lf 10551960965571011592206) (lf 13490512009) (lf 136355080093896) (lf 3440993)) (node (lf 4094042157) (lf 63228026183699) (lf 1099011914909499570) (lf 133050571571216))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10200834072) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 26941189316623) (lf 133605092925651) (lf 68727329415253)) (node (node (lf 81604190059559036492267526) (lf 119858445107246) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 30239992635415) (lf 103972048106303450790821912) (lf 8658034801)) (node (node (lf 1253401) (lf 131956025983066) (lf 1253401) (lf 1253401)) (lf 139101174472891) (lf 1135028616763637916) (lf 3506487)) (node (lf 2080579601) (lf 15638012041) (lf 15906463915) (lf 3162467))) (node (node (node (lf 10134610055) (lf 10469228572) (lf 10134610055) (lf 10134610055)) (lf 62125695688749) (lf 6241853525) (lf 66528306077785)) (node (node (lf 936845489248256140) (lf 136351656640566) (lf 936845489248256140) (lf 936845489248256140)) (lf 31339772715033) (lf 67626206978123) (lf 3482023)) (node (node (lf 32437673631771) (lf 136354877866086) (lf 32437673631771) (lf 32437673631771)) (lf 106115490054320) (lf 6510321753) (lf 3547567)) (node (lf 319523) (lf 7315628109) (lf 16175177933) (lf 3375473))) (node (node (node (lf 2885902347) (lf 138548935098396) (lf 2885902347) (lf 2885902347)) (lf 131954281685136) (lf 12617996333166656897046) (lf 8389615707)) (node (node (lf 12013756563) (lf 117660629778496) (lf 12013756563) (lf 12013756563)) (lf 136902151184537) (lf 122610245001371) (lf 3178785)) (node (lf 120407060603019) (lf 14228750536) (lf 1612345848116297798) (lf 3440975)) (node (lf 100617059360903) (lf 12322848423588720623630) (lf 132507057856721) (lf 3424633))) (node (node (node (lf 112710479126669) (lf 16912449566) (lf 112710479126669) (lf 112710479126669)) (lf 1089973376620322962) (lf 972895731106496662) (lf 139104664527069)) (node (node (lf 47832446984211) (lf 786510) (lf 47832446984211) (lf 47832446984211)) (lf 103366643826842) (lf 53332555767837) (lf 3359023)) (node (lf 121508719730829) (lf 1646665) (lf 66527500755017) (lf 3211609)) (node (lf 32438747488267) (lf 132505178579089) (lf 13651140117479000129618) (lf 83572547584016)))) (node (node (node (node (lf 9799024774) (lf 105563317338136) (lf 9799024774) (lf 9799024774)) (lf 1360113478899384334) (lf 133605361377491) (lf 13724936103172250566740)) (node (node (lf 79174434898054) (lf 131953073193006) (lf 79174434898054) (lf 79174434898054)) (lf 1396146124410372118) (lf 136903762043081) (lf 8657969217)) (node (node (lf 119307280507029) (lf 827488) (lf 119307280507029) (lf 119307280507029)) (lf 12953559197) (lf 6510338135) (lf 3309881)) (node (lf 6509813777) (lf 50033081278475) (lf 130857723248842) (lf 3359079))) (node (node (node (lf 13355901063) (lf 102265050841116) (lf 13355901063) (lf 13355901063)) (lf 62126769446959) (lf 14832804051) (lf 13872528070710125199448)) (node (node (lf 1812127763) (lf 12482887738) (lf 1812127763) (lf 1812127763)) (lf 66524816023577) (lf 67626072629275) (lf 3211535)) (node (node (lf 50029859659795) (lf 138554572243056) (lf 50029859659795) (lf 50029859659795)) (lf 12953518256) (lf 106390194929471084095537232) (lf 3260741)) (node (lf 827437) (lf 13758980237) (lf 1974511) (lf 3482023))) (node (node (node (lf 10403029131) (lf 12482723870) (lf 10403029131) (lf 10403029131)) (lf 63225610002451) (lf 119311441748167) (lf 8255135803)) (node (node (lf 86321931657363) (lf 126456722931776) (lf 86321931657363) (lf 86321931657363)) (lf 67624059232283) (lf 999920078253801626) (lf 3195173)) (node (lf 981886983818403986) (lf 56630687899719) (lf 128108608643271) (lf 3211601)) (node (lf 100067236438150) (lf 53331750412365) (lf 1085498367919587504) (lf 3187075))) (node (node (node (lf 25839664226311) (lf 639011) (lf 25839664226311) (lf 25839664226311)) (lf 2007219) (lf 53332287348821) (lf 139104597409980)) (node (node (lf 47832446984199) (lf 16241279054) (lf 47832446984199) (lf 47832446984199)) (lf 35738222026797) (lf 105180088500219139439820828) (lf 3506479)) (node (lf 990895282651873420) (lf 5973352521) (lf 108807456308923179341512744) (lf 3440987)) (node (lf 12550791339) (lf 50033618231379) (lf 13651140116928103333938) (lf 102264245534736)))) (node (node (node (node (lf 2617368583) (lf 119856968712216) (lf 2617368583) (lf 2617368583)) (lf 792729753094504590) (lf 1089990970954121427) (lf 139104664576213)) (node (node (lf 97316511015053) (lf 102266795671606) (lf 97316511015053) (lf 97316511015053)) (lf 101167352135846) (lf 136903761928345) (lf 3195139)) (node (node (lf 119309428007049) (lf 16643981408) (lf 119309428007049) (lf 119309428007049)) (lf 1135012671898730652) (lf 6376087631) (lf 3522875)) (node (lf 4362313745) (lf 14698504331) (lf 130857051963562) (lf 3539303))) (node (node (node (lf 110510650499207) (lf 117658213859356) (lf 110510650499207) (lf 110510650499207)) (lf 91880723694654925561987088) (lf 16443449557) (lf 136905641238745)) (node (node (lf 5570256915) (lf 12483076154) (lf 5570256915) (lf 5570256915)) (lf 12416639129) (lf 104576584825607806998102042) (lf 3162395)) (node (lf 50031738707987) (lf 680003) (lf 16309346531) (lf 3293511)) (node (lf 56628003282983) (lf 15906611405) (lf 1958063) (lf 3391859))) (node (node (node (lf 11476787339) (lf 14362001438) (lf 11476787339) (lf 11476787339)) (lf 16308953267) (lf 119311441649815) (lf 68727329366109)) (node (node (lf 1237015) (lf 138551351017536) (lf 1237015) (lf 1237015)) (lf 67623924883483) (lf 53332555817045) (lf 3326245)) (node (lf 4093878299) (lf 98530627489893313900199942) (lf 1071984270166999238) (lf 3293523)) (node (lf 3288670247) (lf 62128917192783) (lf 1085497268139327664) (lf 3416479))) (node (node (node (lf 43433863553039) (lf 16107044899) (lf 43433863553039) (lf 43433863553039)) (lf 1548437) (lf 53332287348761) (lf 1056891)) (node (node (lf 100615582834823) (lf 14362083414) (lf 100615582834823) (lf 100615582834823)) (lf 68723570860061) (lf 139103053766861) (lf 3326257)) (node (lf 2080595983) (lf 14027399367) (lf 136905372803273) (lf 3342685)) (node (lf 3288703019) (lf 63228026216531) (lf 134156727894226) (lf 9664462864)))) (node (node (node (node (lf 9597689991) (lf 131951596797976) (lf 9597689991) (lf 9597689991)) (lf 1071953480082833550) (lf 1744981) (lf 16980582645)) (node (node (lf 114910844559497) (lf 119858981978166) (lf 114910844559497) (lf 114910844559497)) (lf 1515577) (lf 1794139) (lf 3293443)) (node (node (lf 7969822186296669536392) (lf 16241279077) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 4362575921) (lf 6375989279) (lf 3326269)) (node (lf 6510092313) (lf 6241755211) (lf 68726792233005) (lf 3244397))) (node (node (node (lf 1138699) (lf 126454307012636) (lf 1138699) (lf 1138699)) (lf 132503030849681) (lf 1761367) (lf 136905573990584)) (node (node (lf 14161191059) (lf 136351925076026) (lf 14161191059) (lf 14161191059)) (lf 136901614297241) (lf 121510733439179) (lf 3440927)) (node (lf 85232590957988797898440714) (lf 11953940565911115726914) (lf 893029) (lf 3244363)) (node (lf 56628003266567) (lf 44535523139655) (lf 13577380161132188991568) (lf 3309941))) (node (node (node (lf 13624500363) (lf 15435874334) (lf 13624500363) (lf 13624500363)) (lf 102816619585683) (lf 122609976533143) (lf 114852675792889672658419772)) (node (node (lf 47830836387863) (lf 15435874371) (lf 47830836387863) (lf 47830836387863)) (lf 11585104749883086422042) (lf 68725718605909) (lf 3162411)) (node (lf 103914386186381) (lf 127007083520135) (lf 1908841) (lf 3424599)) (node (lf 3825606697) (lf 62128917192777) (lf 64329148555347) (lf 3441023))) (node (node (node (lf 25840603750407) (lf 105564793733166) (lf 25840603750407) (lf 25840603750407)) (lf 1499191) (lf 66526426865689) (lf 8658067577)) (node (node (lf 118209782145159) (lf 136353804124246) (lf 118209782145159) (lf 118209782145159)) (lf 11658900734477227884572) (lf 139103053652125) (lf 3359031)) (node (lf 2080612377) (lf 14564335817) (lf 136355549880520) (lf 3473761)) (node (lf 7315267629) (lf 102157552558725185994768402) (lf 133605831098546) (lf 136349106503696))))) (node (node (node (node (node (lf 1138823) (lf 95667712540696) (lf 1138823) (lf 1138823)) (lf 25841409253391) (lf 118211795902611) (lf 68727597867093)) (node (node (lf 81605370651179753903570950) (lf 11677728814) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 1396146674501828646) (lf 103972048137830297449857048) (lf 8658034785)) (node (node (lf 3825410071) (lf 133055537627226) (lf 3825410071) (lf 3825410071)) (lf 12685107357) (lf 1135028616360984732) (lf 3522871)) (node (lf 4362330137) (lf 8560262142083443769480) (lf 16040878283) (lf 3260771))) (node (node (node (lf 11208351879) (lf 10469269532) (lf 11208351879) (lf 11208351879)) (lf 35737416622121) (lf 7852466261) (lf 66528306077753)) (node (node (lf 936845489248256136) (lf 138550679928886) (lf 936845489248256136) (lf 936845489248256136)) (lf 66524279136297) (lf 51133398212635) (lf 3514795)) (node (node (lf 50029859676187) (lf 138553901154406) (lf 50029859676187) (lf 50029859676187)) (lf 106115490054320) (lf 6510321745) (lf 3178821)) (node (lf 352291) (lf 14027432139) (lf 16980484301) (lf 3408241))) (node (node (node (lf 5033385995) (lf 286750) (lf 5033385995) (lf 5033385995)) (lf 1466419) (lf 12617996333166656798742) (lf 8389615675)) (node (node (lf 14161240211) (lf 119859653066816) (lf 14161240211) (lf 14161240211)) (lf 1531963) (lf 120410684874907) (lf 3277089)) (node (lf 120409073885339) (lf 1630279) (lf 1612345848116297766) (lf 3457359)) (node (lf 127005875364007) (lf 12322848423588720590862) (lf 132507057856689) (lf 3449251))) (node (node (node (lf 112159850864778) (lf 11677319203) (lf 112159850864778) (lf 112159850864778)) (lf 1515699) (lf 999917878962077846) (lf 139104664527037)) (node (node (lf 30238650327047) (lf 827470) (lf 30238650327047) (lf 30238650327047)) (lf 103366643761306) (lf 68725987057741) (lf 3408175)) (node (lf 846763051944411276) (lf 5436416071) (lf 66527500754985) (lf 3342681)) (node (lf 10994466657705893576714) (lf 132505178546321) (lf 13651140117479000129586) (lf 85771570872336)))) (node (node (node (node (lf 1105927) (lf 10201096216) (lf 1105927) (lf 1105927)) (lf 1360112928808026126) (lf 120410953375891) (lf 139104933028083)) (node (node (lf 95667109314694) (lf 133052584837166) (lf 95667109314694) (lf 95667109314694)) (lf 101717107957927) (lf 119311441666201) (lf 8657838145)) (node (node (lf 101715094462601) (lf 15435874400) (lf 101715094462601) (lf 101715094462601)) (lf 16980123837) (lf 6510338127) (lf 3359035)) (node (lf 6510092319) (lf 12175256454401242972170) (lf 130857723248810) (lf 3424615))) (node (node (node (lf 13356032135) (lf 105563585773596) (lf 13356032135) (lf 13356032135)) (lf 62125695688721) (lf 16443416787) (lf 13872528070710125199416)) (node (node (lf 3422740499) (lf 117660227125306) (lf 3422740499) (lf 3422740499)) (lf 11511056563710617518104) (lf 104576584825608357357961290) (lf 3293455)) (node (node (lf 32437673615371) (lf 136355683172466) (lf 32437673615371) (lf 32437673615371)) (lf 106115490054320) (lf 1859683) (lf 3293509)) (node (lf 1315106069726691362) (lf 14832771277) (lf 16175194343) (lf 3506545))) (node (node (node (lf 11476770955) (lf 12885426206) (lf 11476770955) (lf 11476770955)) (lf 11289920815357025861650) (lf 119311441748119) (lf 2072701)) (node (node (lf 117108257235091) (lf 131954281152576) (lf 117108257235091) (lf 117108257235091)) (lf 32439015923739) (lf 990912328639266970) (lf 3227941)) (node (lf 981886983818403978) (lf 56630687948871) (lf 128108608643239) (lf 3244369)) (node (lf 126456052433063) (lf 62127843434573) (lf 8892402629997261095088) (lf 3219847))) (node (node (node (lf 43431850270727) (lf 14630469667) (lf 43431850270727) (lf 43431850270727)) (lf 1548473) (lf 66526426882133) (lf 139104597278908)) (node (node (lf 84023517438318590189256710) (lf 16643981390) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 35738222026781) (lf 105181121517887267174711324) (lf 3522863)) (node (lf 8117414155484147122316) (lf 7047094345) (lf 136905372803303) (lf 3490139)) (node (lf 11745452171) (lf 63227757764691) (lf 134706483716307) (lf 105562780467216)))) (node (node (node (node (lf 4764852231) (lf 10201333784) (lf 4764852231) (lf 4764852231)) (lf 1071953480082866342) (lf 981902380739747986) (lf 16980549875)) (node (node (lf 97316511015049) (lf 105565330604086) (lf 97316511015049) (lf 97316511015049)) (lf 101167352135830) (lf 1117012018962530504) (lf 3227907)) (node (node (lf 828746454143238280) (lf 16912449632) (lf 828746454143238280) (lf 828746454143238280)) (lf 1581121) (lf 6376087583) (lf 3244349)) (node (lf 6509797393) (lf 119860459298954) (lf 1941613) (lf 3211625))) (node (node (node (lf 110511187370119) (lf 119857237147676) (lf 110511187370119) (lf 110511187370119)) (lf 91882494649641645356941328) (lf 16443482325) (lf 136904835801273)) (node (node (lf 5570453523) (lf 126456320278586) (lf 5570453523) (lf 5570453523)) (lf 16711622839) (lf 122610379350227) (lf 3244315)) (node (lf 50031738707979) (lf 811075) (lf 16242229475) (lf 3342663)) (node (lf 56628540153895) (lf 14832738445) (lf 16040911023) (lf 3424627))) (node (node (node (lf 13624270987) (lf 14630469662) (lf 13624270987) (lf 13624270987)) (lf 12550824083) (lf 122609976631495) (lf 68727329366077)) (node (node (lf 30238247673875) (lf 639043) (lf 30238247673875) (lf 30238247673875)) (lf 11585104750433446281258) (lf 53332555817037) (lf 3211559)) (node (lf 6241361947) (lf 98531217821732469624815622) (lf 1071984270166999206) (lf 3342675)) (node (lf 3825541159) (lf 53331750412305) (lf 1990771) (lf 3359103))) (node (node (node (lf 25840603750411) (lf 16912449571) (lf 25840603750411) (lf 25840603750411)) (lf 2007229) (lf 66526426882121) (lf 210015311839326)) (node (node (lf 118207768879239) (lf 14362124374) (lf 118207768879239) (lf 118207768879239)) (lf 68723839311917) (lf 121510733389981) (lf 3195187)) (node (lf 2080563215) (lf 14564270279) (lf 136355549880550) (lf 3318163)) (node (lf 4094009387) (lf 50033618214931) (lf 134156727894194) (lf 126453501706256)))) (node (node (node (node (lf 10134560903) (lf 133051108442136) (lf 10134560903) (lf 10134560903)) (lf 1071952929991475342) (lf 5973385299) (lf 16712114389)) (node (node (lf 792713258540826760) (lf 12214599734) (lf 792713258540826760) (lf 792713258540826760)) (lf 35737953558569) (lf 51133398278219) (lf 3326211)) (node (node (lf 972878684850667656) (lf 16912449637) (lf 972878684850667656) (lf 972878684850667656)) (lf 4362543153) (lf 14967070935) (lf 3350935)) (node (lf 6510092305) (lf 7315497035) (lf 13429734148748914294828) (lf 3309933))) (node (node (node (lf 1812062219) (lf 131951865233436) (lf 1812062219) (lf 1812062219)) (lf 132504104607889) (lf 48934106587159) (lf 136904768684216)) (node (node (lf 10403111059) (lf 138550948364346) (lf 10403111059) (lf 10403111059)) (lf 12953526425) (lf 121510733439131) (lf 3473695)) (node (lf 102814874558611) (lf 1679561) (lf 958565) (lf 3293515)) (node (lf 56628540137479) (lf 44535523139599) (lf 13577380161132188991536) (lf 3342709))) (node (node (node (lf 7453250302387237781643) (lf 16107044894) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 133603213631667) (lf 999917878962176198) (lf 114852675792889672658288700)) (node (node (lf 47832447000599) (lf 16107044931) (lf 47832447000599) (lf 47832447000599)) (lf 103916399583387) (lf 68725718605901) (lf 3244331)) (node (lf 121506572230797) (lf 127008023044231) (lf 66528037642343) (lf 3473751)) (node (lf 7046897705) (lf 62128917192721) (lf 64329148424243) (lf 3473791))) (node (node (node (lf 43432789794823) (lf 11677491246) (lf 43432789794823) (lf 43432789794823)) (lf 31339772796967) (lf 66526963769417) (lf 8658067569)) (node (node (lf 819738705199775878) (lf 14630518874) (lf 819738705199775878) (lf 819738705199775878)) (lf 11658900736126696652828) (lf 1135028616763703500) (lf 3408183)) (node (lf 2080612369) (lf 15638077641) (lf 16040960171) (lf 3490145)) (node (lf 7315365933) (lf 102158438002440724053245970) (lf 2007157) (lf 138548129792016))))) (node (node (node (node (node (lf 1204359) (lf 100065759117336) (lf 1204359) (lf 1204359)) (lf 1360113478899417126) (lf 133605361361107) (lf 13724918087124272316500)) (node (node (lf 96216999387275) (lf 11677769774) (lf 96216999387275) (lf 96216999387275)) (lf 1396146674501828630) (lf 136903762043093) (lf 8658034753)) (node (node (lf 84122774184073) (lf 136354072559706) (lf 84122774184073) (lf 84122774184073)) (lf 16980091067) (lf 1826911) (lf 3211577)) (node (lf 6509813785) (lf 1663051) (lf 16040878251) (lf 3309923))) (node (node (node (lf 13355835527) (lf 95667980976156) (lf 13355835527) (lf 13355835527)) (lf 62125695688745) (lf 7852499029) (lf 66528305946681)) (node (node (lf 936845489248239752) (lf 105565599039546) (lf 936845489248239752) (lf 936845489248239752)) (lf 66524279136281) (lf 67626072694859) (lf 3547567)) (node (node (lf 50031738724379) (lf 133057014022256) (lf 50031738724379) (lf 50031738724379)) (lf 12953551032) (lf 6510288977) (lf 3195205)) (node (lf 417827) (lf 14832738507) (lf 139104396091597) (lf 3441009))) (node (node (node (lf 5033517067) (lf 11677319198) (lf 5033517067) (lf 5033517067)) (lf 32439284424723) (lf 12617996332616565440534) (lf 8255332443)) (node (node (lf 14161436819) (lf 12885688384) (lf 14161436819) (lf 14161436819)) (lf 33539064487963) (lf 999920078253867210) (lf 3293473)) (node (lf 120409073868947) (lf 47834058006599) (lf 1612345848116068390) (lf 3490127)) (node (lf 127005338427527) (lf 12322848423038629232654) (lf 132507057660081) (lf 3506553))) (node (node (node (lf 112160656171146) (lf 12482723875) (lf 112160656171146) (lf 112160656171146)) (lf 1548467) (lf 999917328870719638) (lf 139104127525053)) (node (node (lf 47830836371463) (lf 15435874382) (lf 47830836371463) (lf 47830836371463)) (lf 102816283967642) (lf 53332555702301) (lf 3440943)) (node (lf 990878240020267148) (lf 5973286983) (lf 66528037642313) (lf 3359067)) (node (lf 10994520700901422022666) (lf 131955422757064) (lf 13651140117478999998514) (lf 9663922192)))) (node (node (node (node (lf 1006706695) (lf 10201186328) (lf 1006706695) (lf 1006706695)) (lf 97318524510375) (lf 133605092909203) (lf 136905641320661)) (node (node (lf 1187857) (lf 136351119769646) (lf 1187857) (lf 1187857)) (lf 100617327796375) (lf 136903762043033) (lf 3162371)) (node (node (lf 119307280507017) (lf 16107044960) (lf 119307280507017) (lf 119307280507017)) (lf 139101174472861) (lf 6510338079) (lf 3391803)) (node (lf 4362313753) (lf 14698520779) (lf 130857723052202) (lf 3457383))) (node (node (node (lf 7305658333200028598407) (lf 10469531676) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 62126769446957) (lf 14295916693) (lf 13872528070710125068344)) (node (node (lf 5570224147) (lf 119859250413626) (lf 5570224147) (lf 5570224147)) (lf 11511308769138242289688) (lf 104576584825608357357961242) (lf 3211543)) (node (node (lf 50029859659787) (lf 138554706460786) (lf 50029859659787) (lf 50029859659787)) (lf 581699) (lf 13060754226330580041762) (lf 3342661)) (node (lf 1368103) (lf 15906513101) (lf 16175194287) (lf 3539313))) (node (node (node (lf 13624254603) (lf 548894) (lf 13624254603) (lf 13624254603)) (lf 12550856883) (lf 122610110881991) (lf 68727732084829)) (node (node (lf 10537345173) (lf 133053792796736) (lf 10537345173) (lf 10537345173)) (lf 67623924949035) (lf 999919527894007962) (lf 3260709)) (node (lf 981886983751221386) (lf 47834057990151) (lf 128108608413863) (lf 3162451)) (node (lf 126455515504774) (lf 53331750412361) (lf 1085498367919390896) (lf 3375485))) (node (node (node (lf 25840603766799) (lf 786467) (lf 25840603766799) (lf 25840603766799)) (lf 1515669) (lf 53332287348809) (lf 139104060407996)) (node (node (lf 100615582834835) (lf 16912449614) (lf 100615582834835) (lf 100615582834835)) (lf 68723839311931) (lf 139103053766869) (lf 3244337)) (node (lf 990895282651824268) (lf 7047159881) (lf 132506789404873) (lf 3539291)) (node (lf 12550758539) (lf 47834460741651) (lf 134706483716275) (lf 9664315408)))) (node (node (node (node (lf 2617434119) (lf 10201374744) (lf 2617434119) (lf 2617434119)) (lf 8781442908838841073806) (lf 1089988771796639890) (lf 16443662549)) (node (node (lf 97316510998665) (lf 12214452278) (lf 97316510998665) (lf 97316510998665)) (lf 101167352037526) (lf 977398781112287384) (lf 3260675)) (node (node (lf 972861642219094152) (lf 15435874405) (lf 972861642219094152) (lf 972861642219094152)) (lf 35738222010417) (lf 6376054863) (lf 3277117)) (node (lf 6510092317) (lf 1679437) (lf 68727060930637) (lf 3342697))) (node (node (node (lf 110511187435657) (lf 10469769244) (lf 110511187435657) (lf 110511187435657)) (lf 106114751783057) (lf 16443416725) (lf 136905574121688)) (node (node (lf 10134659219) (lf 131953878499386) (lf 10134659219) (lf 10134659219)) (lf 106115288719513) (lf 122610379350219) (lf 3359007)) (node (lf 85231410240267290920763402) (lf 630857) (lf 827491) (lf 3424585)) (node (lf 30239724199943) (lf 15906480269) (lf 1974385) (lf 3178869))) (node (node (node (lf 11476885643) (lf 786462) (lf 11476885643) (lf 11476885643)) (lf 16308986035) (lf 122609976631447) (lf 68727329235005)) (node (node (lf 47830433718291) (lf 14630469699) (lf 47830433718291) (lf 47830433718291)) (lf 11585104750433446281242) (lf 68725987057755) (lf 3260711)) (node (lf 86322065875085) (lf 127008023060679) (lf 1071984270166769830) (lf 3359063)) (node (lf 2751782921) (lf 62127843434513) (lf 67627817787491) (lf 3383707))) (node (node (node (lf 43432789794827) (lf 100067235512366) (lf 43432789794827) (lf 43432789794827)) (lf 2007189) (lf 66526426882073) (lf 1958111)) (node (node (lf 118209782161559) (lf 131955757547606) (lf 118209782161559) (lf 118209782161559)) (lf 68723839311901) (lf 139103053766813) (lf 3277107)) (node (lf 17044242358287) (lf 15638012103) (lf 131957033582792) (lf 3375457)) (node (lf 7315234859) (lf 63227757748243) (lf 134156727763122) (lf 131951059927056)))) (node (node (node (node (lf 11208302727) (lf 136349643374616) (lf 11208302727) (lf 11208302727)) (lf 1450033) (lf 6241820755) (lf 1135043461982863572)) (node (node (lf 936828446616682632) (lf 126456051843126) (lf 936828446616682632) (lf 936828446616682632)) (lf 35737953558553) (lf 67626206978131) (lf 3350935)) (node (node (lf 972878684850651272) (lf 131956831289446) (lf 972878684850651272) (lf 972878684850651272)) (lf 11806492703664571351088) (lf 14967062742) (lf 3375425)) (node (lf 10625612833327407104016) (lf 6241787981) (lf 13429788191944442740780) (lf 3342701))) (node (node (node (lf 2885804043) (lf 133051376877596) (lf 2885804043) (lf 2885804043)) (lf 131954281685166) (lf 48934106488855) (lf 1121530463204868280)) (node (node (lf 12013723795) (lf 12885450816) (lf 12013723795) (lf 12013723795)) (lf 16711688377) (lf 122610245066955) (lf 3490079)) (node (lf 120407060603027) (lf 1745097) (lf 1892455) (lf 3342667)) (node (lf 88858040197222780681601030) (lf 43435743043599) (lf 13577380161132188794928) (lf 3252619))) (node (node (node (lf 86321394720907) (lf 16241279006) (lf 86321394720907) (lf 86321394720907)) (lf 133602945163411) (lf 8191327264458147414166) (lf 114852675792889672121417788)) (node (node (lf 30238650327059) (lf 14362001486) (lf 30238650327059) (lf 30238650327059)) (lf 102816351084699) (lf 68725718605853) (lf 3309867)) (node (lf 121508719730843) (lf 117661167575174) (lf 62129454243913) (lf 3490135)) (node (lf 1400875) (lf 101553310987325458780586000) (lf 67627683307571) (lf 3506559))) (node (node (node (lf 43433863536647) (lf 11677581358) (lf 43433863536647) (lf 43433863536647)) (lf 31339772796951) (lf 66526963769369) (lf 8658067553)) (node (node (lf 963853893275631750) (lf 14630559834) (lf 963853893275631750) (lf 963853893275631750)) (lf 12953559227) (lf 995415378645057692) (lf 3424567)) (node (lf 4362330141) (lf 15638143177) (lf 15906660555) (lf 3514795)) (node (lf 1433647) (lf 102158438020455122562727954) (lf 68727597867123) (lf 85772107743256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf02499c53b0b3d 0x150a49ac3d30a1a 0x151249bc32f066a 0xd0a49cc1a30352) (w 0x1f5c3c5493b86f6 0x1ade3eb86b6927b 0x1e3449fc7c50dcd 0x24342ae89129283)) (q (w 0x243c23f881a9287 0x1a9c39049459252 0x251e09082e28e43 0x1e9a4a4c7c50f85) (w 0x22c24a5c7c30f8a 0x14cc2a9494d8262 0x25462468342929f 0x1de2371c7d70dc5))) (q (q (w 0x18aa4a9c7c30f8a 0x1f5433a49558aba 0x1f5c3e049578d52 0x256e3eb87d492b3) (w 0x1f024aec6750eee 0x25542a1895f927a 0x1f5c38649618aba 0x258e351878e8e1b)) (q (w 0x19d44adc95b0f81 0x259e4ac86fa92cb 0x24ea4b4c1eb05c1 0x1f5c3d1496b874a) (w 0x1b0635386c092db 0x1b344b7c7bf0f35 0x25bc39449718b3e 0x81a4b7c33b0b3e)))) (q (q (q (w 0x70c14b49738372 0x17b42c5497581e6 0x25e637187a292ef 0x1af24bdc7df0ce9) (w 0x11024bec6e90f56 0x7ac425497f868a 0x34c14a4981908e 0x261607a84649307)) (q (w 0x23c6284850b11e1 0x23c4479851111f9 0x6340c487f291e3 0x986130800a930f) (w 0xc7a4c4c2a10509 0x15a42de498b85de 0xdec232498d844e 0x25b43c5498f86e6))) (q (q (w 0x251e17489469323 0x5aa4c9c5a10b91 0x1efc3944995861e 0x13ac19d8771132f) (w 0x2666247863c89d7 0x162a4cdc60d0bed 0xc0445e499d8b42 0xc24453499f91a6)) (q (w 0x1f3a4cfc99f061e 0xc3c43146a98d52 0x1dfc3be49a1909a 0x26963d587449347) (w 0x1d1a4d3c2cd0515 0x26a637587478efe 0x2a350c6a10dfd 0x26b609f89ab8286))))) (q (q (q (q (w 0x22f23b3c7d70ecd 0x1c424d7c8af0c86 0x1f4c38749b18d4a 0x1db235cc6b90e1f) (w 0xc2448a49b19362 0x1a0448a49b39162 0x26de4d688ae936b 0x26e609e81410015)) (q (w 0x1d9c3e749b7936e 0xcec34f872e8ecf 0x1f6c33a49bb8da6 0x25462448950937b) (w 0x1ba24dfc40b08b9 0x145c47949c18d46 0x142c44249c38a1a 0x240a549c59102))) (q (q (w 0x146446f414b829a 0x1bea0a6c9c310a2 0x259c14446fb8fae 0x270e12282d691bf) (w 0x1d6a4e3c6a50e05 0x272e35d89c98f8a 0x1f044e6c7d70ead 0x170435387ae939f)) (q (w 0x1afc4e3828a93a3 0x274e373820a938f 0x1ba44eac7ab0fb9 0x275e10586e98cea) (w 0xa624ecc6a70dd9 0x13cc1a149db838a 0x277e4e6877693bb 0x47a4f0c7d30fa1)))) (q (q (q (w 0x1a9435f49e38586 0x1afe247863a8d4b 0x227446382a11225 0x1c1c3e686ca93cb) (w 0x190432e49e7835a 0x93434c86f693d3 0x1c9419d46998d9e 0x6b434f86d28def)) (q (w 0x1b4e306863a8d3f 0x27ae171805705c1 0x163a4f6c1eb0429 0x8e419249ef83d6) (w 0x25c64b881ac93e3 0x163237ec70f0df9 0x1f5c3a049f38a66 0x1da63e9876893eb))) (q (q (w 0x183431b47598eb2 0x1a0c34588d093ef 0x19fc33d891293f3 0x1a0c344891293f7) (w 0x27fe2d385ce93fb 0x2806463868511a1 0x280434686871225 0x280e4b1875c9403)) (q (w 0x18ea37fc93f0dfd 0x99c149493f84ea 0x281e3e28742940b 0x211a502c1c51409) (w 0x155a504c87f0a36 0x872505c1c50b6a 0xbb44214a0d838a 0x15744664a0f85de)))))) (q (q (q (q (q (w 0x15742a34a1191a2 0x285627a81669427 0x285e41b812511f9 0x2866244840508c1) (w 0x173c2e5837d0af1 0x216c091883a9437 0x1dfc3ef4a1d916a 0x243c34289288fbf)) (q (w 0x96c14a49fd93fa 0xdfc2e84a1f81de 0x1a8c3d44a2186f6 0x2204238888e9447) (w 0x245426f88fc944b 0x1f143da4a27906e 0x28a63eb87b08f6b 0x28ae44d81b91201))) (q (q (w 0xb82516c4010685 0x1ec2517c1df048a 0x1f0431846a98d52 0x99413682e28f63) (w 0x28ce37f820c9463 0x1b2451ac7cb0d1d 0x18ba51bc1ad0006 0x11fc31746018c02)) (q (w 0x28ee2ff88609473 0x218a3d9c7d30f65 0x9141484a3b9476 0x1a443478002947b) (w 0x1a462fe865a8d1f 0x259e14489670c61 0x28fe14f82a1103d 0x290643b82a110f5)))) (q (q (q (w 0x832521c34508bd 0x1a9c3894a458372 0x143c28688508d4f 0x28e61538a388a1f) (w 0x1f3a523c1b90a91 0x292616b870d8e1a 0x164a351c6a30e01 0x27a2525c05700b2)) (q (w 0x16542c64a499492 0x146c4714a4d83be 0x164a287c50f10ae 0x163228dc05300aa) (w 0x17f42f24a4f8b42 0x25b64b6874094a3 0x19a2529c5fd0cd1 0xa844264a558b42))) (q (q (w 0x277627789dc94af 0x10342674a59898e 0x3c422f4a5b828e 0x156c1c24a5d92a2) (w 0x297e2fe866c870b 0x19a2530c1470991 0x1e3a531c66f04ea 0xc3433646a38d46)) (q (w 0x299e12482d694cb 0x29a62ca85fd0cd5 0xb52535c5950cdd 0x15bc2e44a6d8d4e) (w 0x29c64bc820894df 0x1722539c1b90509 0x1f2c3a74a758b2a 0x150a53bc7250e9f))))) (q (q (q (q (w 0x1f2c39c4a798ab6 0x29f6181866c94f7 0x1e8a53fc21f0b7d 0xa9c4684a81939a) (w 0x2a1620584ce9507 0x119a543c7c50f19 0xd0a544c029005a 0x25643a04a8b8862)) (q (w 0x2a362bc85c892b3 0xd0a547c5950b1d 0x9c431e4a918856 0x1a8c1444a938c6e) (w 0x15dc31b46a38a8e 0x29c653885be952b 0xa62376c9d10dd9 0x9b419449d1839e))) (q (q (w 0x1e9c2e04a978656 0xc51a87249533 0x99c1934a358676 0x28da54ec2651537) (w 0x2a860db8a9f848e 0xa62551c52d0be9 0x9741734aa584ba 0x26ee4dd81ac954f)) (q (w 0x220a554c4330cd1 0x234a555c8810a22 0xd7a556c67f0d1a 0xd042814aaf86ea) (w 0x1dfc3d645018a02 0x13cc1c784ca8a07 0x26164a889849563 0x2242559c4350be5)))) (q (q (q (w 0x1a640d64ab58cda 0x27ce2d889f28d33 0x18ba55bc2510529 0x17fc4adc67512b6) (w 0x2aee3b487d89573 0x135c55ec675095a 0x28d255fc5090cfe 0x17ca560c3890716)) (q (w 0x9b431d4ac38a66 0x2b1e2fe862a958b 0x2b262a985f30ab6 0x1d32565c56d0ba1) (w 0xf7e1ef833b132e 0x1d361fa83eb1469 0x15242a18561037d 0x2b362ad85d0932f))) (q (q (w 0xb82567c3190c5d 0xe52568c26b04ea 0xe2569c3430802 0x6e05380a30036) (w 0xe632184d70961 0x11c42ff8acf0cb9 0x2b562d2858a959f 0x17d2281c5030ef9)) (q (w 0xc6c32f4ad784ba 0x157c1ed85ba95b3 0x17cc13585fa95b7 0x2b7e12985f495bb) (w 0x16a2570c2450bed 0xc9c195823d061a 0x9c413285f695c7 0x2b862fe8ae095cb))))))) (q (q (q (q (q (q (w 0x1fa2573c18d10f5 0x16844484ae98316 0x2bb6132863a95d7 0x1a0c33d8aeb1115) (w 0x2bc60c0882695df 0x121c579caed0bed 0xf4c2dd4af58c1e 0x201415e8ae295ef)) (q (w 0x6340c387e910f6 0xd0442388850316 0x2be6074884695c7 0x17257dc187108d) (w 0x7bc5534afd80be 0x2bfe24d851e954f 0x2c063c385310a85 0x2012581c30f064d))) (q (q (w 0x1f6433a4afb95f6 0x2c163e887d30fb3 0x209a583c1871009 0x185c2f94b0982da) (w 0x19d43ef875e9617 0x211a586c4450fbf 0x209a587c8270302 0x13644488b118612)) (q (w 0x135c55a8b1389ae 0xc041934ab589a2 0x2c5e5828658962b 0x22443218b1989ae) (w 0xcea58dc5fd0c26 0x4644024b1d8e5e 0x2c860188114963f 0x2c0a591c14515e1)))) (q (q (q (w 0x14b42c94b25857a 0x19d44ea878e964f 0x2756445855d0a86 0x2a52594c0f71009) (w 0x26442a14b2b88d2 0x15741e989918b76 0x1d7e3bf875e965b 0x1f82586c0e91619)) (q (w 0x19d416d8b2f8d4e 0x2cce15e832a9663 0x16ea59ac36108b9 0x222c2ae89551296) (w 0x1c8c3824b379112 0x19d414387e10e0b 0x117401584609673 0x2cf614d862c9677))) (q (q (w 0x2cde44583d3166d 0x140e2dd85030a55 0xa2a16fc2df03e1 0x1a244424b3f8e0a) (w 0x22125a1c88b1683 0x2d1e4488b458cfe 0x1fa259acb3b1669 0x1a4048821f0146)) (q (w 0x1ddc595852a8123 0x19f433a87d50fae 0x17f458b4b2b9116 0x2d2e1e985be9693) (w 0x224433e8b490be5 0x2d3613286389693 0x2a5423485030ab6 0x1f7433a4b4f9116))))) (q (q (q (q (w 0x1ea63d487ab16a3 0x223c2ae8b538b76 0x17bc43f83d3169e 0x2224445867d1692) (w 0x224426b85090c86 0xd0c2d285a30b2a 0x18444474b4995c6 0x21fc1e985bb0aba)) (q (w 0x19643e887d30f4a 0x135c5a485f70bfa 0x2224445867d0b2a 0x169444886430b46) (w 0x25523e8cae30686 0xa40e747d392ca 0x22124b2c293052a 0x15c16f47d18fa2))) (q (q (w 0x209a16fc5fb0b26 0x60443c8b49828a 0x150a5a7cb0d0c8a 0x19d42ad87db150e) (w 0xaec43c86390c8a 0x125c5a7887704ba 0x19f42f78a9508d2 0x220442388851116)) (q (w 0x17da5a7c52d1112 0x223c5a78b558c22 0xd3416f852d165a 0x1474440888510fe) (w 0x131c26685070cee 0xea42ca87d11106 0x2244445867d0766 0xd0c2d188890b4a)))) (q (q (q (w 0xf4c28142df95c6 0x2b8e2998adc8fa3 0x184459542df85be 0x2cae445887f07a6) (w 0x211a5abc4690a55 0x135c5954b59831a 0x14242d288910c86 0x10a42168a949657)) (q (w 0x2cae16f8b2b0686 0x142443f83d316a5 0x169444886430d12 0x2cac447855d0b2a) (w 0x2d4e444888b110a 0xd342dd8a810881 0x2c7a540c68907a6 0x2a0443f4b5b820a))) (q (q (w 0x100c4408a2516bb 0x223c2ae8b530686 0xfa42ca888b1656 0x2214284888905be) (w 0x20140cd887a9657 0x18ec5a9c2c1057e 0x54c0b4882696bf 0x197c25782e90242)) (q (w 0x1f5c3e287cf0ed6 0xd3422087570eb6 0x22045af8a2510fe 0x10bc214842d0856) (w 0x19fc32184d70806 0x16842d188910686 0xb7c1f485951656 0x2cae44285091112)))))) (q (q (q (q (q (w 0x2d7255fc643157d 0x2d764478a250aba 0x1d0c2df80910789 0x1d6c3eb87c50f46) (w 0xf4c28584410eae 0x2d7e3088a948123 0xd340488b6188d2 0xb7c1f4859510fe)) (q (w 0x224433f888b1112 0xebc1db85a30b4a 0x102c44084070686 0x221416f8b2b1106) (w 0x142c2d1888b16ba 0x102c20388810686 0x16544428b2b1106 0x2cae44482df07d2))) (q (q (w 0xcec3c187cb0e49 0x634194887a96bb 0x2d962ae854296c7 0x20145b3c23d1665) (w 0x62c0c3887b0fd2 0x184431d4b69831a 0x2db60f8859296d7 0x154c43f855b0fa1)) (q (w 0x184456f47d188aa 0x2b16562866c95bf 0x18341a184290856 0x1ca419d4b6f8b4a) (w 0x2dc62d886788e53 0x141c3e84b739656 0x10541a085a88fa3 0x18442fa80c70fa2)))) (q (q (q (w 0x2cac2d885330b2a 0x135c24d8b731116 0x1f4616f8b6f1122 0x2dac5bac2650be9) (w 0x14cc3e884690c22 0x2c223e8c8851656 0x13a42fa826904ce 0x154c2ad85030c22)) (q (w 0xfa42ca8091068a 0x224459585b10a66 0x2c261e982df16de 0x11cc5b582c11009) (w 0xebc1db8b0908d2 0x22041a1888510fe 0x13042058407096a 0x2dcc28387d11106))) (q (q (w 0x14aa3e8c88b05be 0x2c261e9895d92ba 0x154c2aa802d06bd 0x2de62bd855296ef) (w 0x2ddc1e9855b0b75 0x1d5c3eb87a310fe 0x11544408a250882 0xfa42ca850916e6)) (q (w 0x2de41a2888b05be 0x2cac29985b10fa2 0xedc048887e88ab 0x22045128343075e) (w 0x1154441840b080e 0x222c16f83e90b2a 0x16c43e88b79068a 0x2464428b2b0a66))))) (q (q (q (q (w 0x2db222ac56d0c6d 0x72c2ac47d1872a 0x2dee002835f16e7 0x14cc12982570fa2) (w 0x100c21685f50b62 0x2442d18343080e 0x246595853305be 0x2bbc4478b6f168d)) (q (w 0x2572048c2df0122 0xf4c28484d70c86 0x13ec0c8882685bf 0x22443e8c60d0cd2) (w 0x21fc1a1809105be 0x123c40284691116 0x183433442df966a 0x2c0788afa95df))) (q (q (w 0x2d1e1c3858e9657 0x6444024b6f83be 0x209c59a848f16fb 0x220c1c784c709ea) (w 0xb7e442834305be 0xa5a5bfc2b910f5 0x24fc1934b818576 0x634402887b0586)) (q (w 0x1ddc2958469030e 0x190c33a87d50fae 0x13ec578493f89ae 0xf4c49f889115de) (w 0x2214423887f1106 0x24416f85070a3a 0x111a16fc88b0686 0x6f43a68ac101c6)))) (q (q (q (w 0x1dd43c385310a92 0x11ac1c5833b0e5a 0x1d14295893508de 0x1eac3bb875b0f1a) (w 0x1f6c3ee87d70f8a 0xf4c1a6850b0faa 0x21f443f86750eb7 0xd0c1cb888710ca)) (q (w 0x142c43b88891116 0x2e0e32184d71102 0x2c3a5c2cb23108d 0x220c1c784c709ea) (w 0x22141a18b83170f 0x222c5a082df0baa 0x24d425384409707 0x1ddc3eb87410eae))) (q (q (w 0xd341e986750a56 0x2aac442887f0eb6 0x13444ee84691106 0x22443068aef152a) (w 0x219443e88771706 0xd0c1cb85d5110e 0x222c5a082df1102 0x1522253c8890122)) (q (w 0x1b6429889970026 0xcec39687750f0e 0x14ac1e2846f08d6 0x1eac3bb878d0e8a) (w 0x1f6c3ee87d70f8a 0x221c432887d0faa 0x1b661e9834d0a16 0x1a6c2af87751601)))))))) (q (q (q (q (q (q (q (w 0xfd400880030e9a 0xf1422084450716 0x1e443a08757126a 0x1df43bb877f0fae) (w 0xf4c1a6850b0a56 0x21fc36c86748eb7 0x222c5a083970baa 0x2204285827b1112)) (q (w 0xd0c5c3864309ae 0x129c4458b4105be 0x184412985f6894f 0x129e2538884932f) (w 0x220c442875b10fd 0x2a5426889dd08d2 0x2c06448860d15de 0x221c432887d094e))) (q (q (w 0xd0c1cb88890baa 0x222c5a082df1102 0x14b42a144a78122 0x2e1e09884b09707) (w 0x222c5a082df15fd 0x1041c64b89894e 0x1f2c49a83c50e72 0xcec3d587250e8a)) (q (w 0x19d4237846b0fba 0x14aa392c3d3161a 0x2d8439cc44513be 0x13a45a484cc93bf) (w 0x191443c89df09a2 0x221c43e80e90e4a 0x222c1e988831682 0x2d52392c889069a)))) (q (q (q (w 0xbbc5bf49df84ba 0x2d3c0d782d90526 0x1e3426685490242 0x1c8c3e284d10e26) (w 0x19d43f087db0db2 0x21dc4ef88790c8a 0x14b40ef834d0e4a 0x162c2c7887f108e)) (q (w 0x2e24441838f110a 0x22041a183970baa 0x2444458b4105be 0x129c33b85071112) (w 0x2d0416f88811602 0x1754443886510fa 0xd0c1cb88890122 0x3dc24c42df9116))) (q (q (w 0xcea253c45d08ce 0x1dd41a486d98e5a 0x6b429686d10a86 0x17f430281db0be6) (w 0x1eb44aa86310b82 0x1df43bf87c70f22 0x1a0c281852b0b32 0x131a389c3d30aba)) (q (w 0x135c4418723871e 0x2cd4234871309a2 0x21f4442887f1412 0xe5c444888710ca) (w 0xb7c447888b0686 0x190c28a86748e4b 0x17f429685f293bf 0x1e344aa85431603))))) (q (q (q (q (w 0x1f6c3eb87c50f82 0x2d062ae86830faa 0x2d2626b871310fd 0x221c432887d144a) (w 0x1444444888f072e 0x222c1a188851102 0x1c4a5a7c72505be 0x221443f89c5144a)) (q (w 0x220c1c784c709a2 0x219443e8725169e 0xd0c1cb8889110e 0x1c9616f888f1116) (w 0x1d0c29584a31269 0x1e343eb87c50eee 0x2d3e1e985090f16 0x1f1454cc1fb1531))) (q (q (w 0x2cdc3cc87c30b3e 0x1e0c2fe87cb0c56 0x21f429685310be6 0x1a0c2ea888710ca) (w 0x222c1e988890aba 0x150c5a786748b3f 0x22242ae86831682 0x294a3ccc88b0a12)) (q (w 0x1f04295895509a2 0x14aa529c6830eee 0x1f0c58987c50ef2 0x17f42f7862b05c2) (w 0xc0c57347c38a12 0x16443e1866b15cf 0x19d4325887903de 0xe4452987d70faa)))) (q (q (q (w 0x3d4078800b108e 0x167c3cc834508ce 0x2cd41e984690932 0x244442850910fe) (w 0x15743418343072e 0x222444582df111e 0x29623e1c7251122 0x167c3cc4b41871e)) (q (w 0x28942cfc87f069a 0x220c44783971112 0x22144488b411102 0x22445a088830f86) (w 0x1c9616f83430e4a 0x62c2cc81d30465 0x16ec2e08545031a 0x1f5c3e287a30f1a))) (q (q (w 0x19d4119c7d50fb6 0xcec39687750de2 0x1c4c296847d08f2 0x21f426b864315ba) (w 0x1574341888710ca 0x1bc61e98847111e 0x11e43e1c1fb12dd 0x294c2dd85c108fa)) (q (w 0x1a0c443887d0f46 0x18aa3edc8910aba 0x13442fe852b12a6 0x2b9c529c66f0cd6) (w 0x192c43c88910aba 0x1f6c3eb87d50cea 0x222c341888907a6 0xe440f7858e9683)))))) (q (q (q (q (q (w 0x118c07a80f10016 0x1e1c2988543068a 0x201419d872d0eea 0x11a423f847d08f2) (w 0x19d432588791682 0x1754443886510fa 0x1f543c5855d0d06 0x222c1e987db0fae)) (q (w 0x220c3788889072e 0x1474442884710fe 0x2224445888f072e 0x2d22378c6770a0e) (w 0x2224443886510fa 0x167c283888f072e 0x222c1cb8889144a 0x22143788881111e))) (q (q (w 0x2441a182df0e4a 0x1f6c329852a8b3f 0x25843c587d70eee 0xd341e98543165a) (w 0x162c43f8a250a5a 0x167c441838f110a 0x141c33b86f11102 0x223c341855d0e4a)) (q (w 0x2224048888b05be 0x173a16fc343072e 0x16ac33c459f87c6 0x118407888048de3) (w 0x19aa392c46908fe 0x2da416f472d84ce 0x21e216fc885108e 0x2c4609881251622)))) (q (q (q (w 0x5c1fa83eb1581 0x15241e084410ac6 0x1e443a087570a86 0x1df43bb877f0fae) (w 0xd34342852b0e72 0x1df61f18ae88eaf 0x211a53bca770675 0x121c59a477d8efa)) (q (w 0x1f5c3a0893495d3 0x14ac3ad87770712 0x10c4577889109ae 0x2a541a683d308d2) (w 0x16ac43f888b1686 0x1754443886510fa 0x2d0630788890122 0x62c43d823d0fd1))) (q (q (w 0x1dfc3b64b43831a 0x2aac5a086788edb 0x2ba444288810936 0x10c4263477f85be) (w 0x2aae2d58585152a 0x2bba574c149099d 0x2cbc33a4b4189de 0x220c5558678965f)) (q (w 0xb7c30785f30efe 0x2aae57a82de8eff 0x2aac24d851f0efd 0x2d1439688909557) (w 0x2c1a57ac60f0bee 0x3a41434b458922 0x21e412e88771693 0x1c0412286750c8a))))) (q (q (q (q (w 0x150c3c787ab0fba 0x18dc31d855b0536 0x21fc423834d168a 0x14744488881110a) (w 0x2bd455588831682 0x17dc296877f0a0e 0x2224048860f0be6 0x1f4c445477f85be)) (q (w 0x135c2cb875a8f1f 0x2aae378888a8fbb 0x289443f8b1b0fba 0x219443e8b351102) (w 0x22243bf85d5110e 0xb7c30988910866 0x27564ea88888fbb 0x2a323c7c78f1111))) (q (q (w 0x25644aa4af58b56 0x34c5ad4959926a 0x1d7431784450536 0x1d143eb87ab0f82) (w 0x2a341e483c10e82 0xd344ac888b0b56 0x21fc59a8881144a 0x1f7444184c7070e)) (q (w 0x22243bf888f0122 0x10d421b84330bfa 0x27123a0c88505be 0xb7c2198741166a) (w 0x1d162cb85028e83 0x157444184d70e26 0x161444584c707a6 0x221c432887d0b56)))) (q (q (q (w 0x223c442887f0cf2 0x11a42f988890efe 0xb7c21886691122 0x1e623d5c0910e82) (w 0x14b44478885144a 0x22041a685ab0be6 0x14aa3eec88910fe 0x13444428a2507a6)) (q (w 0x1ddc3ee8883098e 0xd342a1878b0fae 0x2cd444588810aba 0x22242d5858510fe) (w 0x17cc296877f111e 0x10e22c2c7ab0e82 0x161433c474181a2 0x16c1ca45859412))) (q (q (w 0xb5a3c5c58d0b16 0x2d9444547ab965e 0xf4c3a247dd9112 0x2ca2389c55d0e26) (w 0x1d1643d8a410556 0x1c4c596865312c1 0x281c3c64959869a 0x222c3ee89350f1b)) (q (w 0x2716342888492c3 0x19a43cc84ef1105 0x21f444589591122 0x14b44e2888710ca) (w 0x1e66444834d0be6 0x135c4acc6691121 0x21f43ab8a0789a2 0x286a520c88710ca))))))) (q (q (q (q (q (q (w 0x1e644238b1b9686 0x223c43f8885144a 0x161444086770a0e 0xb7c3bf888f138a) (w 0x1e6616f86170122 0x16ec39785970675 0x1f5c37987a30e3a 0x1c4c3ea823306ce)) (q (w 0x190c26b89df13aa 0x1574443886510fa 0x8ce44583d31112 0x224433484f915e1) (w 0x2c6c4e2841b0466 0x211a379c847111e 0x184c4488b1b0466 0x220c3c5852d0de6))) (q (q (w 0x1474442884710fe 0x161428386770f32 0x106c3bf888f138a 0x8ce04882df0682) (w 0xb7e33a8abb095d 0x24d22c2c30105c5 0x156c31546f3869a 0x1c4e4478b77144a)) (q (w 0x1722119cae30465 0x273c220472f8ada 0xa5401482928eff 0x1f5616c88788f33) (w 0x2a123ebc2b90c75 0x6940f249c58a3a 0x2556341895483cb 0x18222b5c5390ad5)))) (q (q (q (w 0xcbc1aa46098a7a 0xe36198838c86ab 0x182a0f3c1a503cd 0x14f4303460b8a7a) (w 0x9360d3824c8c0f 0x16720dfc1a3037d 0xccc1ff459d8a76 0xfee19983fa87ff)) (q (w 0x7021fec33307f9 0xcbc1a941c18346 0x14be0d4852e86a7 0x2862298c1a90a61) (w 0x1a1451c49df81e2 0xe628480389433 0x28124c6c6831319 0x1a245a743218642))) (q (q (w 0x28e61988ac0940b 0x1ce23a6c3330e99 0x1a2459647398a16 0x140e3448502950b) (w 0x1d5a529c68514a5 0x1a6c001475788e2 0x1a7634e80028d37 0xa349c6930005)) (q (w 0x1a5c00146958d2a 0x1a5e36481ac8007 0x6b2364c6cb0359 0x1b3c0d646cb8d9a) (w 0x6b636881ac8d9b 0xcea367c7270675 0x1cdc1b8433b8e56 0x19d63f0867486e3))))) (q (q (q (q (w 0x1e0a1b8c7c506e1 0x1f2c35946d18f96 0x1b6e3e586da8d67 0x1a4a37ac7cd0de9) (w 0x1f3436446938f9a 0x1b3e3e686ce8d93 0x1b2a34ac7bf0d29 0x1efc39446cb8f7e)) (q (w 0x1ca63d087848e4f 0xa36bc7a10dad 0x1e8436640038f42 0xcee3d0833a8d9b) (w 0x1b1a356c7750d59 0x1dd439946c78eea 0x1cce3ba873c8e57 0x1a6a39bc7750ea5))) (q (q (w 0x1dd436c469b8eea 0x1b8638e86e08db3 0x1a7238dc71d0e35 0xcd4297469d8e3a) (w 0x14c619a85308a5f 0x14c2297c5370a5d 0x1a044c545318a6e 0x1cf628c8b0c8e3b)) (q (w 0x1d5a3a9c5171501 0x280c2a147578a2e 0x11d423686d88eeb 0x1dfe3bf89548f07) (w 0x31c005835d0829 0x196c18b862c8f0b 0x288c4f087c10b7a 0x1e865a887d912ae)))) (q (q (q (w 0x173a3dfc01f039d 0xdac4dd47c58766 0x158c2b289ba86d7 0x1f364ab871e8f97) (w 0x1f8632e8947095d 0x110a4a3c69b0df1 0x2aca4c5c62f139e 0x10b42fd4a818856)) (q (w 0x16b433c4ab38bea 0x2b0617a869e9577 0x49c32f87670961 0x2de23b3c2f309be) (w 0x1da43ec4b0d868a 0x2cb606384149653 0xc9a4bfc3e912fd 0xfa42fb4b2f857a))) (q (q (w 0x2a8e1228aa29683 0x2d1631c854d0525 0x11825a7c35d0015 0xd742334b5581ee) (w 0x2dfe4f0865c96b7 0x19725c4c3f91471 0x3744c54b8b8f9e 0x2e3614d83269317)) (q (w 0x2e3e2dd896d0781 0x162a53fc59514fd 0x10b43364b918b2a 0x1d141558b1e9727) (w 0x222258fc87b0536 0x3742214b9596f2 0x2e66012800a972f 0x12ca4c1c2451305)))))) (q (q (q (q (q (w 0x262a5cdc3c3007a 0x16843c5498b854e 0x167436c879c973b 0x15aa5d0c1fd173f) (w 0x2a5d1c6c90f2a 0x118459d8ba5817a 0xd141a68b94974f 0x2f402c800a972b)) (q (w 0x118459d84c70992 0x2a5d5c4011753 0x26ea5d6ca5d01ea 0x17025d7c5990b2e) (w 0xa6c312832b043e 0x18ac3d187c10c62 0xba41934bb18f82 0xfa41c384c69767))) (q (q (w 0x27243a384470782 0x7c25dac9bd12f6 0x17f431d42dd85ba 0x17f42ff8958976f) (w 0x2ee612282e292b3 0xca25ddc2b7064d 0x9c2334bbd843e 0x2f062ad85c8977f)) (q (w 0xd0c3098091140d 0xf4c446895d1787 0x16c4389495d9116 0x22344de89490a66) (w 0x1b3c3988354978b 0x24d41e18567002a 0x25ec4a487470c56 0x2eea5e3c3d3137a)))) (q (q (q (w 0x61c43d8805061e 0xe445a74bbb831a 0x16c4207858b16f2 0x2f1404882330a66) (w 0x2574446888f0f1e 0x281a5e2c87f1106 0x25ec4d1852b0b4a 0x162a5e4c88b07a6)) (q (w 0x17f45e44bcb874e 0x220c43f895d178a 0x2c4c0f8858c92bb 0x1344503866f0bda) (w 0x2af61c38abc978b 0x222454683c91481 0x223c29685330bda 0x29062d582330122))) (q (q (w 0x162c1c88bc51579 0x16ac1f48a410f16 0x220c43f80910466 0x2af64488881111a) (w 0x2f162d38615140d 0x29525e4ca7707f9 0x14cc2f68a8d075a 0x185452a4bcd8b56)) (q (w 0x2f462c583a7179f 0x16ac2018343179a 0x2af444680910466 0x19ba4aec89112ba) (w 0x2e5255ec4d11626 0xd3444485330b62 0x2f4e11983e90882 0x16c40f78b4f16f1))))) (q (q (q (q (w 0x103c04889f30a66 0x9cc58f4b4f8466 0x157452986310606 0x2f4c4408b4f1112) (w 0x1ddc3bc89cd1292 0x223c44583d30a56 0x2f443c54a538122 0x2f462d58091163f)) (q (w 0x17b45e68a9114a9 0x8cc55e8a5317a2 0x257432588790122 0x2234448888310fe) (w 0x28e45cd869c92bb 0x1e1c29785eb015a 0x135426986d9163a 0x14ac1a68347069e))) (q (q (w 0x1d1c4d184410886 0x25ec4e487b50ed2 0x222c1e989bd0fb2 0x21fc432887d110e) (w 0x2204529c3f30c8e 0x16842688a629737 0x12b41dd852a97ab 0x27243b489a30882)) (q (w 0x2f5e4de87d912f6 0x22041f98b9b17aa 0x2e6e323887f110a 0x24d45ecc01506a9) (w 0xb625edc3d30786 0x6b443c82e903e6 0x221c2fe8ab50cda 0x2ad6268864710ca)))) (q (q (q (w 0x14bc55a849d0bc5 0x1cc43c38bdb094a 0x15a42b386cf0db2 0x221c2dd85bf0aba) (w 0xf4c26984d510fa 0x26f43da86750d4e 0x255c3d1897b0e8e 0x16545314ab58c8e)) (q (w 0x10ec4478ab517bb 0x2f544454bdf89a2 0x2e6c43f888517be 0x18ac0ee856a9737) (w 0x211a5f0c95b17bf 0x16ac2e78be39686 0x268c29583c90b42 0x2c24445889112f6))) (q (q (w 0x21fc4428b9b0c8e 0x220c442895d1122 0x5434e873492bb 0xf0c5ed83f9007a) (w 0x191c25684b1126a 0x640bc4b9b87a6 0x28e4423807d078a 0x14bc2f183f90952)) (q (w 0x2e6c1c486d90f0e 0x221c2dd86230aba 0x11c423e886510fa 0x1ed433a86c108f2) (w 0x1d1c3ec8769137a 0x191c4ab87a312f6 0x13ec1a1401987a6 0x2f6e3378b9b89f2))))))))) (q (q (q (q (q (q (q (q (w 0x634413887b061e 0x2f9e4238be58302 0x2f9a5f4c0190b2a 0x21fc5f4888b0b42) (w 0x21ec186832897d3 0x15742e08b59043e 0x148c5f44beb87a6 0x12b25f4c88f1106)) (q (w 0x16c41f4858b070e 0x2f9a5f6c2330a66 0x2fa45f3c88d0122 0x100c3a04be99122) (w 0x2fa44ae4bef8c26 0x191c4bd495d910a 0x22142348b0897d3 0x76c4b84bf19116))) (q (q (w 0x140c31885c103f6 0x2d3c44489718aba 0x10a41a18495072e 0x2fc432588790466) (w 0x288c4a48be9111a 0x14ac3bd87791346 0x11a44478865110e 0x2fc6442888b07a6)) (q (w 0x22142348a531569 0x2f7443f888b111e 0x2444464a5389a2 0xb640ef89f2956b) (w 0x19d45e386a7094a 0x134c26a887d110e 0x192c3c7853f0c96 0x19bc43c85fd05d2)))) (q (q (q (w 0x10ec55a8abd140e 0x22345e18341092a 0x222c5f884d114a6 0x224443f888f110a) (w 0xc44335449588d2 0x18ac0cb85fd104e 0x172411e855b10f6 0xf543f485ab0b9e)) (q (w 0x268c4a4852b0792 0x191c4488be9137a 0x1e3e2188aa8894b 0x2214252caeb0949) (w 0x2a32529c469111e 0x2f9a554c5ab17da 0x224443f888514a6 0x294e441895d092a))) (q (q (w 0x294a55ac5a114c5 0x220c4ae849517aa 0x1cc45ec44959122 0x148436783c30782) (w 0x17fc58b495d88fa 0x294e2ca8091111a 0x15a42e081db0c59 0x165c36c81ad1787)) (q (w 0x11f423c86590b32 0x2c244a489e11446 0x17fc4de87d916a2 0x74c0d64bc787a6) (w 0x17042a2859917bb 0x1e1c2ae85310b76 0xe245f686d91112 0x1da4511847d08f2))))) (q (q (q (q (w 0x2d445848abf150e 0x294c1e989bd0fb2 0x2f1c446823307d2 0x219426b86431116) (w 0x294e447888710fa 0x26ea5f3c4d7178d 0x16fc2b48567045e 0x2d4451183d30b76)) (q (w 0x12525f6c4d309aa 0x21944478be70936 0x21ea5f8c88710fa 0x13fc423818d164a) (w 0x224424d8bf394c6 0x11fc402833f067a 0x21945f38595111e 0x645f8888710fa))) (q (q (w 0xca200cc88f1612 0x2fb410f887b061e 0x288c53185950b7e 0x209c26883d316a2) (w 0x2f9c448801909b2 0x221c43e8865111e 0x2d665ac887a8033 0x119422e80c10831)) (q (w 0xcf419f8bf297cf 0x201444884950b42 0x2cf25f6c88f08fe 0x21ec2e5832d0ab6) (w 0xba4423818d1686 0x17fc32c89e90b2a 0x27844de894917da 0x2cf62d5888f0fb2)))) (q (q (q (w 0x19644f481fd0b39 0x2cf659e888a97db 0x154a3cdc79b0b39 0x2fc61ab85ad0ade) (w 0x2cf600c849b1679 0x18ac32c855b14e9 0x26f44a484a50bfe 0x14ac1e487d913c2)) (q (w 0x2cf42d58be91346 0x129600c888b111e 0x211a53ac26b05c5 0xfa42574b3d96d2) (w 0x2fd607b81ca97e7 0xc3c5fbc23d0651 0x21ec3f4882717f3 0x2fee0cd81990322))) (q (q (w 0x2242575c4d715d5 0x129426b8bd597aa 0x154a00cc0191116 0x14cc2d884a586ae) (w 0x156c2ae888917fb 0xf4c5a88a230b76 0x6045dd882697ff 0x16545ff80909777)) (q (w 0xe2458884b09803 0x87c42387db16c6 0x14cc444855d0b82 0x1f643b489571122) (w 0x222c1e98b511446 0x2c465f588888fb7 0xcf43ed878b0b62 0x126c5a88a23092a)))))) (q (q (q (q (q (w 0x289444588911802 0x1f6e4478019111a 0x15742a28bdd0b81 0x2a1c43288871112) (w 0x222c5a88a23137a 0x14cc2d8878a96c7 0x1b643c3853116c6 0x2ffc2ca85990b2e)) (q (w 0x21f44438a53067a 0x289423c847d0936 0xf4c4478019111a 0x2fc23edc7db1116) (w 0xaf41964a538a66 0x2d0c0c6887b16c7 0x2cc1fe4bdd908e 0x197c1748bdc87fb))) (q (q (w 0x22442ca87d913c2 0x2f7623f88050b42 0x2fae1bb83730b91 0x2aa4201877d0685) (w 0xdf42e5477d8466 0x2ffe5f18bf18b9e 0x1f643b485ab0efa 0x28943ed8bdd111a)) (q (w 0x2423bec88f0032 0x1cdc3c347db94a6 0xe41fe84ac8e6f 0xf0c5ec83c087fb) (w 0x253e2d8894e97b3 0x1df45844bdd8ab6 0x21ec11e85d09803 0x156c2b281ad05ea)))) (q (q (q (w 0xff429883bb0a86 0x1b643f487510f0e 0xf241e583d50676 0x196432f852b0c0a) (w 0x2a1c3b489e11346 0xd8c4de87d912f6 0x1f6c04888911112 0x21f444385ab0b42)) (q (w 0x165421d888d10ca 0x14ac1e48aa887fb 0x1f644bd87691346 0x2234447877d07fa) (w 0x1f6e600888b0032 0xff43ed85ab17fd 0x643be8c011116 0xf41e343fd911e))) (q (q (w 0x5c51c868f0962 0x1e1c29884450a92 0x14ac1e586d90dee 0x2a1c3b487471346) (w 0x26f43ec897b1392 0xd345eb83eb07ea 0x2b8c554c8890fb7 0x21f4443809106c6)) (q (w 0xfa400c888d10ca 0x1df41fe888117ae 0x111400883c697ff 0x14cc4444c03869e) (w 0xcf41b1878b0fb6 0x21f444385ab0466 0xfa4446849b10ca 0xff44408bff17ae))))) (q (q (q (q (w 0x3004445877d0032 0x1df6299858a87fb 0x148c1fe47db8b62 0x156c5fe809097ff) (w 0x2ff644485950b76 0xe1c19e8b0d1269 0x16c4299858b0f16 0x126c4448bfd161b)) (q (w 0x25525fec88b07a6 0xcec3dc8bfd0c12 0x1d1c511849506c6 0x26f44bd8b511292) (w 0x223c43e88871116 0x135c26984d50936 0x2ffc00c888d07fa 0x184c20185f297fb))) (q (q (w 0x3016304862a9803 0x201424680370239 0xa6c43d87450556 0x301e187832c8e8b) (w 0x67424a87450fd1 0x17f44ad887b111e 0x2bac3378a07061e 0x134424d888f17fa)) (q (w 0x135c44884d9104e 0x24d23a2cbff07fa 0x2222503c441093a 0xd344468aeb929e) (w 0xcec3dc8c050ab6 0x1d1c5038345068e 0x26f44bd89c91292 0x135c26a887d110e)))) (q (q (q (w 0x14cc5ce4bfd89a6 0x126c4448bc50b5a 0x22045fe888b111a 0x223c00c8bff0e8a) (w 0x2f161fe84d71122 0x19bc55e82e90fa9 0xf3c3a6803f0b42 0x128460183c1078e)) (q (w 0x27243a38441093a 0x19d44de897b0d4e 0x2ff44458bc5069a 0x219444387451102) (w 0x224426a84d1111e 0x2ffc00c83fd09ae 0xff607b84648033 0x94c3a2c6150be9))) (q (q (w 0x3c14081be8fab 0xf142a3863103ae 0xcec1e7856306e2 0x2a1c43e88870dae) (w 0xc9c43d400f9292 0xba436c81ad05ea 0x196c14d81dd0ac6 0xffc2ff8ab90c56)) (q (w 0x2244272800f0ea2 0x21f444385950b42 0x1f644f0894910ca 0x2bc20f897b0e8e) (w 0x26f44e48441088a 0xe6c1e041bf869a 0x1b434e41d7873e 0xf141e087e90082))))))) (q (q (q (q (q (q (w 0x16ac2e483c907ca 0x2bd2036c86510fa 0x1a721b8c53f0792 0xf141e080410022) (w 0x2f140368370978b 0x28942228441015e 0x21f44328881069a 0x18ac2ad8563163a)) (q (w 0xffc53188910bfe 0x6fc0eb800f0ea2 0x1104222841f015e 0x25ec4e489490e8e) (w 0x21f4443834d137a 0x22042688019111e 0x25fc4a7400f944a 0xffa036c56f15c6))) (q (q (w 0x6fe2208445015e 0x2224446806d0121 0x17fc5ef8ab880db 0x1384367879500da) (w 0xf3c1e585a11122 0x2204447887d110e 0x272400785b7144a 0x2cba036c9bd1292)) (q (w 0x65c43d8371861a 0x2f124bfcbfb100a 0xd1c220844507ee 0x13b43b887730e4e) (w 0x2f7e0ba88468ee7 0x2bc1ff8bc50ea9 0x2b22057c441088a 0x26f44a483e90a66)))) (q (q (q (w 0x253a5fdc345111a 0xd145fec0910ade 0x219443e888d015e 0x1d1c4de89c91112) (w 0x2f8c1964bff92f6 0xa6c174831910f6 0x2ffc2ff8ab90cb6 0x1b42d0889109c2)) (q (w 0x28944408019111e 0x16543ec89e1001e 0xf3c1a380ae80db 0x26f44a48be097ff) (w 0xf0c1c3877c97c3 0x14945fd844317be 0x221c37b874f037e 0x2ffc44688890b5a))) (q (q (w 0x26f44e4897b0e8e 0x110a5ffc87d10ca 0x75c1e18bdf17f6 0x16b45ff839f0736) (w 0x1d1c4de89c91112 0x1e545f04bfb92f6 0x2f7c1e247958d9e 0x1e541e78347088a)) (q (w 0x298c44884e50bfe 0x223c43e888717f6 0x289444084d10032 0x26f44e4800f0b6e) (w 0x3e036897b0e8e 0x22445efc3110cdd 0x3c27184e1104e 0x6fa007c4d100da))))) (q (q (q (q (w 0xd8c19d406d94ee 0x6fc1f487510466 0x223443e88870882 0xd0c2038232837f) (w 0x2f861ad800a94ef 0x172a5fdcab51121 0x196a5f1c5ad17c6 0x16645ffc5bf03f2)) (q (w 0x18ac2b386d9035a 0x26f44a485ff1786 0x2d4451187d913c2 0x16ec329862a9807) (w 0x6fc1a2894e9813 0x21f44438c03111a 0x22244de89c910ca 0x30242ad855d1116))) (q (q (w 0x26f44a484e509c2 0x222c1e98b511446 0x303618683269817 0x21ea607c19710f6) (w 0x16fc10f831d180e 0x1dcc608c3a3180f 0x221c14d8c0f104e 0x22441e9886510fa)) (q (w 0x21ec15e88049827 0x30560cb8191181e 0x219443e88870ee6 0xc4433647739122) (w 0x134427388270bfa 0x2724609895b0ee6 0x2d445118747137a 0x1dce44883d312f6)))) (q (q (q (w 0x41414d811d1009 0xdfc221863101a6 0x154c1f4855b0706 0x14cc1a28bd31592) (w 0x16c43b9888d015e 0x25244e4886510fa 0xf4c4bd8747137a 0x28940078c0b1116)) (q (w 0x1dce00c888f1102 0x13b6393877109d9 0x2ba3b8c7731111 0x25544ea84410bb6) (w 0x21f43b8853f069a 0x220400c888f10ca 0x25244e483d3144a 0x222c4bd8747137a))) (q (q (w 0x2c0c5ac4771801e 0x209c4ad829b0ee7 0x22443b884e3084e 0x2204512800f1816) (w 0xfea007c019111e 0xfee2f285e3016a 0x1dc62058a530465 0xe4c1c78951174d)) (q (w 0x275628e84c70992 0x294e2d1838f0b15 0x2c1ae8a890aad 0x131c2648393027e) (w 0x168c5164a898a3a 0x28b62d68be31512 0x131c265840d1355 0x156c51649ab8a3a)))))) (q (q (q (q (q (w 0x17fc3ca862b06c6 0x26f44a4887d110e 0x119a516c53f0b6e 0x1dc44464a8981ea) (w 0x3c268888f145a 0x138427280191106 0xcaa3b8c4e9104e 0x1041c64a2d847a)) (q (w 0x1504564c3c50782 0x1cec3a7852507f6 0x18ac2b187270dee 0x1ed443e88870bfe) (w 0x25ec3a389bd1292 0x20122a0c4e109ca 0xf040c383451512 0x4fc423800b0a4a))) (q (q (w 0x131c264838700b2 0x209c28e84d10816 0x15043ca4b5989d2 0x21f444383cf07a6) (w 0x1e562ff84e109ca 0x223c3b885411111 0x1d1c5ac888d0876 0x64441800f12f6)) (q (w 0x1504601888a8a83 0x13845ac888d0f2a 0x219443e888709ca 0x10ec00c8883111e) (w 0x15064bd8747001e 0x3044276477197aa 0xa6c2b38c0f104e 0x21f4443895b0c56)))) (q (q (q (w 0x2d4451189bd1292 0x1cac5ec47959122 0x21ec11781ad0aba 0x209c276830f0736) (w 0x16fc2b48567182a 0x256433685950b76 0x21f444387950bfa 0x288c3a384d110ca)) (q (w 0x25ec1e9889116a2 0xa6c2ca8c06845f 0x138c3008a63104e 0x1dc444583d3045e) (w 0x3c21d84d1111e 0x2d4451189bd1292 0x8be00c85411122 0x156c271c5ab1325))) (q (q (w 0x1b643dd8c050c03 0x1dc6448887d110e 0x1dc421386010c55 0xf3c1e983cb1116) (w 0x1806448888f0792 0x1dc659580f515f5 0x25661a2879588ce 0xe1c02c86010782)) (q (w 0x223420584c70992 0x25243a38541045e 0x147426889bd12f6 0x8be00c8883001e) (w 0xd0c00583571309 0x150628e838f0726 0x27544c2840d0015 0x18061c9838f0a3a))))) (q (q (q (q (w 0x119430080f51355 0x148428e8ac9068a 0x21f444387270e76 0x11fc402847d08f2) (w 0x139444184d108d2 0x25ec3a384e9104e 0x2b2400083549327 0x2574398873b071a)) (q (w 0x11e423e86cf0e4e 0x26144d540018a42 0x139c0eb8827068a 0x10342a08001072e) (w 0x10ec43e888713aa 0x22245d5847f100a 0x1344441851d08d2 0x223c117897b0e8e))) (q (q (w 0x1f0a000c019001e 0x15742dd85c10746 0x139c55a888a89cf 0x1344447887d110e) (w 0x2d4451180011122 0x11f400c800f1326 0x223c117852108f2 0x14742058ba88003)) (q (w 0x8be11e832c801f 0xa6c196c2e910f6 0x2ae42ff89e9159e 0xf543f48bfb12bb) (w 0x25244f089a30a56 0x223c4de87d912f6 0x4584888b1102 0x2b3e27b8b0e9327)))) (q (q (q (w 0x1fa44ae8b2b9122 0x27844d1852b07aa 0x26f43ec897b1292 0x64441888f1326) (w 0x4584888b1102 0x7741b18ba292bb 0x18ac317871303fa 0x219444386590cba)) (q (w 0x29da389c889111e 0x15bc3be8993871e 0x1fa25acc94f17fa 0xf540268053013e) (w 0xdcc1ad852b0016 0x2724048877906f2 0x12ec220877d0b26 0xd1429983e90822))) (q (q (w 0xd1430281be9747 0x223c2998b590e26 0x16b444688811106 0x2c2400c888b1112) (w 0x26f44a489c912ba 0x14ac1e587d913c2 0x1c4e000897b1346 0x197414d83190659)) (q (w 0xcb63ec89e112b6 0xd34196860500d9 0x223c43e88870e26 0x2c2444588810032) (w 0xf3c4de89c912ba 0x14ac1ea87e90796 0x1b6000897b1346 0xcb66078773104d)))))))) (q (q (q (q (q (q (w 0xa6c4ad85fd14a9 0x2c244458891065a 0x13dc4bf8826865b 0x222c0368891065a) (w 0x64441888f1612 0x50c282406d8002 0x1474378432d938a 0x4584888b0e27)) (q (w 0x1b600c888300da 0xd5c4a7837f08b9 0x92452447738466 0x524413887905e6) (w 0x21dc26781210286 0x2cec00580f70726 0x1474234872508c2 0x25762ff847f100a))) (q (q (w 0x14bc5f686a907f5 0x1bdc3c3879d0e9e 0x2fd42ab46a98db2 0xd5c2b7898508ca) (w 0x1aa41cb834312ff 0x21f4443895d0802 0x11e4238847d08d2 0x11fc40288830a3a)) (q (w 0x16b429f85ff0b6e 0xd6430046a9911a 0x103425d8ad30016 0xe3c23f880512ba) (w 0x16542d5858b0726 0x1f644f085ff0cb2 0x220c44686a90a6a 0xcf419f832c8c03)))) (q (q (q (w 0xcb620582330726 0x3c3928b3b0016 0x432686010816 0x220c512851d08d2) (w 0x1806447806d0032 0x2ad44ee84f312fd 0x19ba354c5ab0a3a 0x117a16ec4c905ba)) (q (w 0xb744ee8beb175a 0x12ec53142dd8a3a 0x16341c7839305ba 0x168435485350b16) (w 0x201451284690b56 0x220c447806d08fe 0xb7630088910032 0x27741b9837709c5))) (q (q (w 0xb74205800f08ba 0x147423486011122 0x1b400c8883144a 0x27541ab89dc85bb) (w 0x1292300c51d08ba 0x16942dd83430ab6 0x12962d8858b0b2a 0x16ec2ca8acf14c5)) (q (w 0x129429685e30c46 0xfa420684010a82 0x11fc40284690c02 0x2c44512888d111e) (w 0x21f44438bc71122 0x1b400c888310ca 0x288c4de87b5111e 0x222c1e9800116a2))))) (q (q (q (q (w 0x5aa000c88d05ba 0x305441344a580be 0x209c0a189c48a83 0x211c49a8181070e) (w 0x118422e8771068a 0x25ec3a380010816 0x147423482dd1116 0x1b400c8883144a)) (q (w 0x665c284c88003 0x524036c3930995 0x21ec1818b2e85bb 0xc1c3364601831a) (w 0x25765e2873e8d53 0x21e432086011121 0xc1c335497f8c92 0x44bf888c93ab))) (q (q (w 0x211c0c38805108e 0x29262d08b1a92ff 0x211c0c386011009 0x110c1f480188c03) (w 0x2b3e3bb89cd15f2 0x164c04881ef17c1 0x2b4e2d885330efa 0xe3c1c98be114ed)) (q (w 0x1914208887915a6 0x2d6455a889115c6 0xcf42d44ad38b62 0x2be62d8877d0122) (w 0x193c22189cf0c55 0x2b3c423852b01d2 0x15642ad81c910ee 0x29dc005835b129e)))) (q (q (q (w 0x2be425f838f0726 0x19141f4841110f2 0x2204447889115c6 0xf4c2d88533144a) (w 0x44bf8ad31116 0x16ec1a28bdc8c9f 0x1dec4e68a230882 0x265441349cf8eee)) (q (w 0x1340c6818110f6 0x12fc260859303e2 0x14cc5b8884715c6 0x25fc32786010b62) (w 0x1df45fe8af88c03 0x220457184bb1746 0x193e26885b1144a 0x26562ac83770aa9))) (q (q (w 0x198c3be84b70cf1 0x2b3e29985b10be6 0x156c44583d30a05 0x1df44a78b590b2a) (w 0x193c56784bb1746 0x22042d8860109a2 0x222a25dc97f144a 0x2ec2300c3d3179e)) (q (w 0x2cf44e6888b0aba 0x21dc43d80e9088a 0x211c3008bbb031a 0xd3443c86451122) (w 0x12ec00c864f9112 0x44408a2512fe 0x9c44b24acf911e 0x193c12e85f715a7)))))) (q (q (q (q (q (w 0x2204512897f0976 0x150a588c88f0002 0x2b74296857f1782 0x2d662d0866e9637) (w 0xf0444583c91635 0x2c8c26683870de6 0x11143ae89a512c6 0x211c588887701d2)) (q (w 0x223c3278acf0cee 0xd344bf8a250002 0x193e44084bb1112 0x2bc220842112a9) (w 0x1de44fa89cd1292 0xd341e9852b0eee 0x2c460a282e2959f 0xcfc2fb850504ea))) (q (q (w 0x21e4119825d067a 0x2aaa58dc8910c8a 0x22242688b23959e 0x289424d85d50976) (w 0x21f4432888f1102 0x17425c2c64f12fe 0x150c2ad8b439686 0xf2456e89630a5a)) (q (w 0x3a422287390eba 0x28944408b1b10ee 0x13dc5784b1b89a2 0x19dc4238b1b15e3) (w 0x1344567888b170a 0x223c432887d0c9e 0x175424d8a250002 0x12ec444834d12fe)))) (q (q (q (w 0x9d42fa464f9102 0x15746048ace9637 0x224459e888b07a6 0x126c447886510fa) (w 0x1d74511897f0baa 0xfa422089cd0f82 0x22241a68a250c9e 0xf025c2c8810976)) (q (w 0xd3426583870c02 0x16844bb8a549747 0x1ccc56449778b56 0x2b3c29881d70f0e) (w 0x25dc44587dd07a6 0x219443e8ba3098a 0x258c4d285d50936 0xd341f484410eba))) (q (q (w 0x2e442dd4acf9112 0x1f741e9855d0a5a 0x12fc44489771116 0x223c5c28acf0cee) (w 0x1d74511896312fe 0x289432783e90882 0x220425d8889069a 0x134425a8b2292ef)) (q (w 0x12ec444864f12ee 0x21f424d897f0baa 0x2894440888f10ca 0x193e3ab88888977) (w 0x18043c58b710a5a 0x221c2d585a1157a 0xcf4441886510fa 0x14ac4a98c048eaf))))) (q (q (q (q (w 0x190c323849f07d6 0x19c4589852a92a7 0x27242fe85950ef2 0x254c220877f0ea6) (w 0x150c29886d10f6e 0x22241a6855d140a 0x1d5c44583d316e2 0x223432588790466)) (q (w 0x220c32188910c8e 0x1d5c5208bd08ea7 0x21e45128881111e 0x2244323888d0c96) (w 0x425d88830c86 0x128e251852a8eaf 0x27244d287790782 0x22223bfc4410eba))) (q (q (w 0xf4c3bf8b71069a 0x1d4c1f487571116 0x28944408001111e 0x193a3a9c4bb1106) (w 0x1e2c55e852d0a66 0x220c432887d110e 0x95c2fd464f8cee 0x2c044c847578a66)) (q (w 0x222459b834d0aba 0x16542d0888b0eae 0x8cc19e86010c9e 0x29542f68b1e8c03) (w 0x31c3a2464f8b42 0x14cc5ca833f082a 0xf4c3bf834d1112 0x18041f4864f1116)))) (q (q (q (w 0x220444787530cee 0x22343258879144a 0x220c32188910c8e 0x17ca300c0010976) (w 0x193e2998b0d0cc6 0x22243ad83890de5 0x14ac3bb89f50c9e 0x221c378888b07a6)) (q (w 0x2894440886510fa 0x190c4488647111a 0x134400084bb1106 0xe9c3c5464f8c02) (w 0x273a3a9c5330efa 0x22242d887530b2a 0xf4c295877f069a 0x193c1f486f11116))) (w 0x191c4468a251102 0x134400084bb1106 0x6018c02 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,614070852481617828075872575534),(1,14794586003383372562438),(7,1094495670428696791),(12,549711876443407409682366341166),(13,7674746351355872551052),(28,12765709902292852490266),(54,999920078253408395),(72,1094505015002120238),(87,31243321877580584061201579937868077580969868541986),(165,119859250954395),(166,1753183),(214,1819509227992186914),(223,465535190969179594685886160737369175146542),(224,10847144907794660253702),(235,12322848430735546228806),(242,1342097980676988938),(243,1342104577746755594),(279,1085473625686343825),(281,1094490171595145262),(294,1378164162030886930),(304,1094477525801844870),(366,999920078253678731),(367,38690127656611067336474650),(400,8523265060698026549423),(406,623995230197820534378716028974),(413,14794739153262386675778),(425,12027664488512367419398),(426,12027736550504451858438),(437,2028461339082590766840669305896994),(440,16980123801),(450,7969930299079226622057),(454,1486237360156401674),(495,2028478670243140771177216585777168),(509,7505328437694192634765444486185044),(510,8191327264457341984921),(511,12470512453668838203410),(554,1121530463808970968),(586,614084153322198939836036661294),(593,7139725130313493091468352061833291),(594,8117414155484147097739),(595,614085362801592058547415859383),(605,5030579864126772654533720832335918),(625,139104396050640),(627,4103511361706986564569685700215325154739814466),(629,2028478672963555933725056765018140),(630,2515266406971510306941989988876316),(640,138553297944732),(641,279807093712985205293582057552),(647,95),(653,130857051480203),(663,23757373539),(664,23757471843),(672,1139506373706129454),(693,13282160193960348811304),(706,869297544366366874),(718,1639371844329504812),(719,8892402629995448893585),(768,5030587291767008366815370227081262),(771,1675405039932162132),(772,1675407238955417684),(773,1675407239156768852),(826,237503102533726),(839,14351864145614343323654),(840,114856992344515369245704252),(841,14499438098204019736582),(842,14647012050793696149510),(843,1747451633954258978),(844,282280554242609088729612304402),(845,14942159955973048975366),(846,15089733908562725388294),(847,1842027226129039394),(848,3449143),(849,31435871654542306642804758),(850,3514655),(851,3547451),(852,139104597278907),(854,3318031),(857,3186971),(859,3383583),(860,2580767),(863,1121530462063755417),(864,3547423),(867,3318049),(868,1769969632091111458),(869,1787984030600593442),(870,1805998429110075426),(871,14499591248083033849922),(872,3187043),(873,1139547611231617208),(875,3285287),(876,14942313105852063088706),(877,3186987),(880,3350827),(881,3383599),(884,166584602542174),(886,11179303431549678649392),(888,1974494),(889,100949475365906288218857546),(890,3219763),(891,14315123807345938333762),(893,3383607),(894,2580791),(895,2548015),(898,3547447),(902,3121467),(903,3416379),(905,16175030487),(909,3350845),(910,11806479192865622130736),(912,3547457),(913,999920078253867213),(914,4503227309702589206435851192180782),(915,14647165200672710262850),(916,3285347),(917,3318087),(918,139104597409971),(919,9187564047075276284112),(921,3318091),(923,2908499),(924,316941969902780279295553617942),(926,38690127629586719383674911),(928,73752592536779443454320793),(930,139104530219186),(931,3514703),(934,2028466291749516060052333485178886),(935,3187027),(937,8966189606292032299226),(940,2842967),(943,3514711),(947,2596457951153457577688481755783197),(948,3416411),(950,3514715),(952,7932883661052659376174),(953,73450766937268105046769710),(954,1544791853705740358),(958,1094505567174320330),(959,174245010711582178162700792701221077639238),(961,122408203798455938494070850),(962,69823509818040105039192202),(965,1071986468854644940),(966,2941263),(967,139104060383445),(970,549710364954037447724356083758),(972,101167352135815),(973,1783487032405360684),(976,21270183535853054297093627217934270529),(980,202868486258782),(981,38690127656593473002684442),(984,15200693644016407478328),(985,3416435),(986,3449203),(991,126455515504777),(993,307042076661085965716877230129),(994,8892402621749313249456),(997,2454431560583631633390943951224866),(998,176480207192158),(1000,5132066197314388064760655243493401),(1001,316949526759190142087810760792),(1002,139104530219191),(1003,1121530462130938039),(1004,228707009511518),(1005,133606502359242),(1006,886437612163795121346842247214),(1007,188574835097694),(1008,4237612569590951963057511799170157659135107154),(1135,1697887849535553558),(1144,14631485535),(1177,1639378441399271468),(1178,12322934001327489499206),(1179,196819561537603),(1180,196819561537571),(1181,119311240405196),(1182,3383655),(1183,41375750825026974502796807806608850975),(1184,2941231),(1185,1117019159009239136),(1186,1117024659184681049),(1187,11326598117525976858630),(1188,3449209),(1189,3088753),(1190,837722313356206107),(1191,133606233923782),(1192,119311441690777),(1194,13872496542763753201752),(1195,227057742069854),(1196,549710364953929341539338215470),(1197,38690127778221451616387128),(1198,55501982534355955213588907477600231442),(1199,3088743),(1200,39881505258596023364666128920239194158),(1201,3481959),(1202,1035929081647349934),(1203,316949223900419807795522879510),(1204,103366643826863),(1205,119311240405195),(1206,3023183),(1207,307042076661085965716877230124),(1208,2305148675448192091940165463090244716483917401024449052706),(1209,11142297321521979711530),(1210,828762948495417479),(1212,3023151),(1213,235304079278174),(1214,2482463),(1216,94012136865822),(1217,101167351095319),(1218,8191322754810400415879),(1219,9664208927),(1220,11437526296992653131814),(1221,2596448045819238029366478682644505),(1222,13577348635934796931113),(1223,999917328803635350),(1224,316946806196426614562297086022),(1225,8966104019755089641518),(1226,1071983720075436198),(1227,136905506832567),(1228,1121523864993988761),(1229,1139547611231568050),(1230,1139543212849643722),(1231,851266649557827642),(1232,851266649557827614),(1233,3514721),(1234,3481935),(1235,93693927983656080322551830),(1236,2744623),(1237,8117553798961654112390),(1238,120407060603014),(1239,1135026965348048954),(1240,2842939),(1241,851266649558089786),(1242,138547122929729),(1243,707150362641645626),(1244,102814874558598),(1245,247613398103517356856353030178),(1246,230906032767070),(1247,8966117539351138853062),(1248,3481903),(1249,11585361489697134043162),(1250,1094495120404332698),(1251,1292563332980850710),(1252,3449175),(1253,2810143),(1254,3383639),(1256,8486326530506415587462),(1257,1891538234929102862),(1258,139104597409979),(1259,38690127656586875127513102),(1260,3547439),(1261,1040432131183337622),(1262,139103053766856),(1263,999917329071677587),(1264,3416445),(1265,9187451432340009681032),(1266,1116998272918749241),(1267,1409681661901471778),(1268,114852675792886374056296508),(1269,103366643826827),(1270,1071959527463968934),(1271,1071986467243778223),(1272,1085473625686343855),(1273,133606502359210),(1274,3383631),(1275,1139547611231748312),(1276,136352327802993),(1277,16644055165),(1278,16644964481),(1279,9335137999663073435824),(1280,16644571265),(1281,2941271),(1283,465561775508820312249038583808241466728518),(1284,11677720622),(1285,1044962120432017583),(1286,8781690611216728539278),(1287,1134992872366907451),(1288,9150666030030670061632),(1289,13208413754460270542886),(1290,8080597228530393317516),(1291,981870487116439579),(1292,13872496542762679066649),(1293,9150670558927857172656),(1294,1035930179346415643),(1295,842274297670213779),(1296,1085498366644265136),(1297,3481969),(1299,1135026963334561885),(1300,3383667),(1301,8486484158686758821927),(1302,132504104665233),(1303,103366642786347),(1304,12550873242),(1305,1400645325454360590),(1306,2028448957264014187361744988487686),(1307,247607956756593337525648572422),(1308,2028466290842674116885172300431366),(1309,1135043453391888414),(1310,828762947891413043),(1311,1116976274834137143),(1313,8191327264458147020871),(1314,11142297321521912561678),(1315,13208332681418425950255),(1316,5132063720829920483759076380360735),(1317,130857051578507),(1318,130857051201579),(1319,1139543212849643690),(1320,13651694063531701583922),(1321,1085498367248392397),(1322,139104597450972),(1323,864757652734271518),(1324,9335052420824927125704),(1325,8191340775256492564627),(1326,67103316034431699526033555),(1327,139102986403957),(1328,8191345281055680061587),(1329,16980476124),(1330,139104597278913),(1331,94905178363249321801343002),(1332,139100838338669),(1333,139102986403949),(1334,15975429839976319565866),(1335,8892402629997193986249),(1336,316946806196318497931247566862),(1337,11437445227251558137903),(1338,134702792401050),(1339,8966104020304845455406),(1340,1612416766616289350),(1341,3187019),(1342,1139544860908855483),(1343,13577871088677286715472),(1344,133605831188693),(1345,9150449786876590481433),(1346,299615645646426784365235789894),(1347,3449191),(1348,8191322758108935299207),(1349,121510599164104),(1350,74962293218737005958660296),(1351,130855441088621),(1352,121510196510920),(1353,16712007896),(1354,9187577558973267247304),(1355,1581232),(1356,126941933934985621245919277),(1357,12953518259),(1358,1581235),(1359,16616688732438838669006218255830958086),(1360,136123914096138966376609638433908456701962),(1361,134156726853683),(1362,1094477526070509718),(1363,1094477526070411403),(1364,94625250556314024259457655703069595818450645662899132218609090594),(1365,122057468543022),(1366,138551351058529),(1367,119311374540934),(1368,1139532766213939354),(1369,133605831123122),(1370,16980517084),(1371,101167351906451),(1372,316950433490470860304155344952),(1373,16175128798),(1375,563003285842837578),(1376,123617277192009961460531234),(1377,134156727935186),(1378,1139547611298758872),(1379,13873054995715153789016),(1380,827043686091145484349154623558),(1381,9187564047074940551344),(1382,1085498366040080489),(1384,16443203754),(1385,1103508364825346222),(1386,1139541562776723658),(1387,1099011914909311159),(1388,940873120095352194018654560305),(1389,111225898279994892151955529),(1390,16309305554),(1391,136905506963639),(1392,133604756594739),(1393,16309346514),(1394,16309174457),(1395,76471531802153951850512415),(1396,8191340772507713495179),(1397,8966162563799720968238),(1398,136905573990579),(1399,1139547611231781084),(1400,76472712537889857337671711),(1401,1121530463943065810),(1402,9150670557827942711496),(1403,111225898279994892219064399),(1404,76171292834332378567917614),(1405,95667712958510),(1406,61057026490673648194666635),(1407,14967029851),(1409,139101174431901),(1410,209465556025438),(1411,783709904556113951),(1412,316949526463956658069439184975),(1413,133605831123154),(1415,95667981393966),(1416,986391685037965469),(1418,106115422945437),(1419,38690238463189494440640604),(1420,316950433490448338457929171035),(1421,133605830926514),(1422,15052993570294320398402),(1424,6789090952341408063623),(1426,139101174210713),(1427,130855441088611),(1428,190773858353246),(1429,8154447264563849863214),(1430,981902380739748019),(1431,12953551001),(1432,38690127656592922642825242),(1433,12953452697),(1434,8486502191785355919560),(1435,326709291078435961515919493114401569497134),(1436,38690127656591273710993430),(1437,999917878962176135),(1438,132502828884014),(1439,1950088878576943126),(1440,134156727500883),(1441,596759038582046457525019459615),(1442,75264635322574957228515506),(1443,130857722789963),(1444,11437373169657520209951),(1445,111225898279994891749154864),(1446,136905574121651),(1447,5030639293108779500976207186739246),(1448,233105056022622),(1449,1121498023718559790),(1450,8191327264458147291289),(1451,106393478589529442245902416),(1452,139104395952316),(1453,8523395679382683172999),(1454,13097638698481107927106),(1455,9187573055373639876808),(1456,9187573055373639745625),(1457,106115489988761),(1458,13208413754460270772294),(1459,132504104411281),(1460,1085463174217842719),(1461,136905506881720),(1462,8781668103664690380938),(1463,130857722011691),(1464,1892574),(1465,71939609680754869359984774),(1466,134156727894201),(1467,8781695141208057888968),(1468,74962256325246109491986630),(1469,589329282504815957287175045259),(1470,783709904556113949),(1471,126035239624324992524320828),(1472,1121496923670519958),(1473,1612413468148555846),(1475,856691382891383663475881893919),(1476,19109680905699008494701080303833989126),(1477,124524082349806706055938108),(1478,12953550905),(1479,2596428236361126785952045410631750),(1480,130857051963501),(1481,1139531666299707580),(1483,103366625961301253300871193),(1484,91819019985034),(1485,139103053611165),(1486,9335137999664281501900),(1487,277331515718236839119298248748),(1488,277331515718236839119298248765),(1490,85222285721734),(1495,2535581007852255610590876081127458),(1497,12953518141),(1498,302207300037842093467460264277590661447702),(1499,136903694680181),(1500,103366643630131),(1502,12953550897),(1503,8191322758105713991815),(1505,931042135440921994812029796393),(1506,67963555842068352477073370509482319890),(1508,2312442308819152052944432278290450),(1509,1071986468854669517),(1510,5132063721434494101081575699095752),(1512,626471111014292584725300494382),(1515,21270122626719080242988137158177079375),(1516,6775131975356348764950071230414920),(1517,1139540461520126109),(1519,139104060407965),(1522,76473265854643675704180767),(1523,73148203422957272563351750),(1524,1927611016977039451),(1525,1085498367919333575),(1527,626471110239484295984830455961),(1528,1085498367919333552),(1529,104579868472155366803333146),(1531,132504104698001),(1532,1139543209829179537),(1535,63145794043468081268095189159235944493),(1536,1139544311555875029),(1538,7627107077052457967525339046019156),(1542,16980123832),(1546,1139506369746288669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2569185,get4 s2569185 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2569185 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x193e17185ef0cd5 0x12ee25d851f0c01 0x150200cc51d0031 0x2cdc2fe866d0612) (w 0x2dc44478a630b2a 0x14743248879156a 0x12ec44686411122 0xd7423245418002)) (q (w 0xb9c13382e48c03 0xd0c1ac84648eaf 0x11a432088910b4a 0x192443c82dd0016) (w 0x3d4531888d0a3a 0x6420684010016 0xb742a0847f100a 0x1904324889110f2))) (q (q (w 0x1474000888f111a 0xdd43ca40198976 0x132426380590466 0x147400c840b001e) (w 0x2fac22e40198976 0x24cc19c8c0485bb 0x76c34f879f0f7a 0x25242e0863103f6)) (q (w 0x140c3bd87791446 0x2caa2a0c55d0a56 0xdfc271475b8c8a 0x1904595479586f6) (w 0x1ede0008019111a 0x254e1ac826105cd 0x11741bd837f0b91 0x27142c4857f12a6)))) (q (q (q (w 0xcfc56e8505028a 0x8cc2d5832d067a 0xb722c4c40b0a3a 0xb762d585a10f2a) (w 0x102c28e858913ba 0xe1c4ac89608b13 0x14142968145138a 0xcb419e833f15ba)) (q (w 0x147444782330ee6 0x12345be45058816 0x221c2a0477388ba 0x222c44483d310ca) (w 0x25661c989c492a7 0x254c392800b0292 0x209c3b9835906ae 0x141432689dd09ee))) (q (q (w 0x1edc2ea840b0b12 0x64268875b10f2 0x12ec000888f0a3a 0x1eec4a48c048033) (w 0x134c27386d90f4e 0x14162ae854109aa 0x2e3c298838916b9 0x16261e9855d150a)) (q (w 0x16242ca8ae70cdd 0x24cc5438a988eb7 0x95c2fa47738fba 0x1f7629987b78c2a) (w 0x50402f830902d5 0x30540c588270fd2 0x190c448864b10f2 0x3c407a800b108e))))) (q (q (q (q (w 0x21ea4b0c47f100a 0xd40c6811d057a 0x267c0a084a492ef 0x62c0c688270fd2) (w 0x21e44bb800b182a 0x103c32188910c96 0x191c446884708c6 0xd143ad44a59106)) (q (w 0x11fc4028961094a 0x2224282846908f2 0xf4c24a83630fba 0x221c4238b3d1116) (w 0x21e4447886510fa 0x223432188910c96 0x400c88830c8e 0x2f341a144958976))) (q (q (w 0x16841198bd10806 0x14162f6866a894b 0xb7427f878b0612 0x1684252833d067e) (w 0x13ec58744a58b56 0x224411984030686 0x504172475b911a 0x2c4bfc1ef12c3)) (q (w 0x20142078985139f 0x1504234847f08ba 0x1f7427f88890612 0x221c3ad833d067e) (w 0x222c268888f10ca 0x1d6e4468891094a 0x1e1c3ce85310ee5 0x11e41cb85890db2)))) (q (q (q (w 0x254c1a1855d08fa 0x8cc5a784031112 0x190c447887d110e 0x191c446864b10f2) (w 0x25fa2c4c88b07a6 0x103c39247738612 0x13fc4a987730016 0xcf419f87dd06b2)) (q (w 0xf4c3ad83450b12 0x21e444784a51116 0x223432188910c96 0x400c88830c8e) (w 0x129624a84d10976 0x191c446809117c9 0x6444186431122 0x29222c4c8470002))) (q (q (w 0x3c400547258fba 0x32c064475b81ea 0xd640058261027a 0x11fc402875b08c6) (w 0x222c1e9854108d2 0x223c43288870e4a 0x2224423867709a2 0x12ec323888d0fba)) (q (w 0x190c448830912fe 0x162419f833d09fe 0x192c43c84a5092a 0x1c9600080191106) (w 0x2012282c5050f15 0xf4c2a0847f12ee 0x2c28285a11116 0x1c9420784570892)))))) (q (q (q (q (q (w 0x13fc444830912fe 0x162419e833f0fba 0x13442528677108e 0x21e44468891092a) (w 0x220c32586470c86 0x221c00084bb0032 0x105a000c88f10ca 0x1c7200cc4cb018a)) (q (w 0x105224ac2310552 0x28e2252c3950012 0xd3422044bb81ce 0xaa4118831e8a83) (w 0x197c32e8605175e 0x16262d4858a8463 0x1c961938273023d 0xf343b9c5970b75))) (q (q (w 0xcfc1ab8be68f3b 0x9141f485e68fbb 0x25de2fe895a92a7 0x14d2502c64912ad) (w 0x16ac271878b0ade 0x9741494a258b42 0x600088849483 0xd0a524c1df05a9)) (q (w 0x16a2542c4f509e2 0x18e254cc58b0766 0x79255ec29b0bfa 0x1bda36ec6cb0dba) (w 0x2b9e5648acf94f6 0x1bcc237834d0736 0x138a580c42307a6 0xf241e9888b0ae6)))) (q (q (q (w 0x154c01681ca961b 0x99414b4b0f8aaa 0xb0c4024b138532 0xfdc0708446963f) (w 0x122c24383429647 0x2ed40ba83c4890f 0xf4c5a889a5069a 0x2cde2478b069657)) (q (w 0x14aa5a7c56d1525 0xcaa5bec4e108d6 0x170410f8187163e 0x2c1a58fcb511446) (w 0x2c7c2ad863d0586 0x222c1e9818d10f6 0x211c4428b4f160f 0xdd45bb4b1f8002))) (q (q (w 0x12441a14b858aa6 0x2da444244918926 0x2e561858326971f 0x209c0c388050586) (w 0x634584887b09d2 0x2c7c2348b8f1116 0x224442388850002 0x220c5958aaa963f)) (q (w 0x2cae161832a9557 0x2cdc00086f1160d 0x22140008aab1102 0x2aae58f8889108e) (w 0x1cec2d483971591 0x1dc03e858b0d2a 0xf4c37983c5070e 0xd345918b3d1116))))) (q (q (q (q (w 0x2aac33b851d1102 0x26f45a889c9134a 0x21f458f88890a6a 0x211c442888d10ca) (w 0xeb449d4aab9106 0x2d3c5a1893b8862 0x2c1e2d580010ada 0x209c54285711525)) (q (w 0xb0c3924b1f8302 0x201443d8a85006e 0x61c0c688270fd2 0x2c2423481810316) (w 0x221400086f11116 0x11a458f472589a2 0x4583888b1612 0x2cf454c47e989a2))) (q (q (w 0x19dc25b87e90a6a 0x211c4428aab0e4a 0x6426344b79106 0xc3c16183268033) (w 0x634413880510f6 0x4392c181030e 0x19bc2d283428fd3 0x2aae161863c904f)) (q (w 0x12dc42387e91109 0x1fa609f84c8896f 0x19ba51ec29b1479 0xad431c4b07861e) (w 0xe3c56a4b1f8c36 0x1aa630d86a895ab 0x2cde000889110f2 0x2cda5a1c51d0cf1)))) (q (q (q (w 0x2bc444686410c92 0x224442388851106 0x12de44684b70c82 0x1cfa578c5b10a69) (w 0x1ed42f14b378d3a 0xe1c5c84b8f937a 0x2e8e12d82989723 0xc145d3c24f05c5)) (q (w 0xf4c5b4888a9753 0x22440008847127e 0x12de44284b7127f 0x221425b8725108d) (w 0x14b42c644b78002 0x21de06e88768e4b 0x2e225b4c3870b21 0x138c4454b8987e2))) (q (q (w 0x15025d5c3c907a6 0x150632387df07e6 0xdd45c2844b0465 0x1f7e4a785330b62) (w 0x1474119837708b9 0x264c57c4bad8816 0x1d4c57749938ae2 0x2be62d885710122)) (q (w 0x2445d8c9dd15dd 0x2eee268865e976b 0x1bc25e0c25d05c5 0x424582330892) (w 0x135c584888b096e 0x2f1e23488850c86 0xfa425b837f0465 0x135c5e3888117ae))))))) (q (q (q (q (q (q (w 0x2f362348643110a 0x8cc3ef83631551 0x1754432887d110e 0x22145eb83e9096e) (w 0x22045e68aa988d2 0x221432184d7178e 0x102c2458232978f 0x12dc5e388830002)) (q (w 0x222c1e98ac8979b 0x162c3c385ab0e66 0x258c2a1852d0a62 0xd34220875d134a) (w 0xe5c1c787db1112 0x8cc0488a7707d2 0xdfc048c8830baa 0x2f1c23488850ab6))) (q (q (w 0x2f3e5e68881096e 0x1d1c3af84e1015d 0xf4c1a6897b1612 0x8cc2498afa97a3) (w 0x2b2456d8ace95f7 0x14ac5be839b0ca2 0x269451187790de6 0xfa4220875d1392)) (q (w 0x221c1e98bd115f6 0x22142ea886510fa 0x22241a68bc708d2 0x12dc0008bcf0fbe) (w 0x17da567cbcd1102 0x2bee3088adb84ae 0x22145678b3d1115 0x2cf65be80ae959f)))) (q (q (q (w 0x2012567cacf1121 0x121c24785a50fa2 0x12dc5678001110a 0x14b44b185428fa3) (w 0x31c22085f50eba 0xfa42148415069a 0xdfc57c82331112 0x220430684690ab6)) (q (w 0x1d1c3af8a0695f3 0x11a4442897b1552 0x2be43ef8889069a 0x12dc0008acf0936) (w 0x21da503c7d11102 0x17dc249880504ba 0x127c39c83e90466 0x11a4325877f10f2))) (q (q (w 0x134452a888a8eff 0xd343bf8aa9140e 0x2be43ef8bab1112 0x2b3c000860d110a) (w 0x126c3e88881096e 0x1cfc19c8ac88eff 0x27d44e68bc5015e 0x14ac39c877701ae)) (q (w 0x21de136866c81af 0x22241a680d709a2 0x2c3440286390fbe 0x220c5da849306fe) (w 0x21f43e888810efe 0x11a444285d510ca 0x12dc56780010c1a 0x1dfe49f888481af))))) (q (q (q (q (w 0x1184007832d0ee1 0x1dfc441840b0a3a 0xcb625b888501ae 0x29dc1a68b8314a5) (w 0x15b42b985ab1112 0x264c44447718ab6 0x1c9c39d8ac9069a 0x2c243ce8b7d08de)) (q (w 0x221c3b8888b07a6 0x2244442800110fa 0x1ddc25b877f1106 0x25ec3a389570f46) (w 0xcb444089bd150e 0xd34575432d8ab6 0x2d4c31e47d1868a 0xcb406b88850002))) (q (q (w 0x22245808bd0865b 0x21f444385b71326 0x224444285d510ca 0x3c440897b0e8e) (w 0x220c000832d09a2 0x1f7e06b84b70efe 0x22044de8a870ee1 0x220c19684d1001e)) (q (w 0x222c25b80d70efe 0x1c9a3b8c0010fbe 0x2b240df873b08de 0x175443e88870fa2) (w 0x1f7c29081be8fbf 0x22043b885d50fa2 0x138427284d1001e 0x25ec3a3875f1122)))) (q (q (q (w 0x1dfc06b8883065a 0x2572007c4b7110a 0x6fc564844107de 0x1ddc2cb89f5139a) (w 0x21f429587390a06 0x20a0dfc3d310ca 0x1ab4009819d031a 0x14c449e87870a8e)) (q (w 0x165c3ce89910f46 0x1bcc1e2804115ce 0x11bc1e9887d110e 0x4e1a681bf08d6) (w 0x150c3ce8b5d0a61 0x1d0c4fa8a870f46 0x17f45d986608107 0x1e9416189e10c76))) (q (q (w 0x4c2cb879d10f6 0x11cc402808315ce 0xd340df846f08d6 0x16dc1e989931112) (w 0x22442ea887d110e 0x220c5d688810ab6 0x20e160863a8027 0x294c23985ed100a)) (q (w 0x16ac53b80910466 0x2eb4440855b0ae6 0x2c0459e40919106 0x1eb44fa89cd1346) (w 0x19441a685bb0f46 0x264c1e980131112 0x2eb444080911116 0x219443e88870ab6)))))) (q (q (q (q (q (w 0x4e44888830baa 0xce41f78b370719 0x2bc22080410022 0x27d44e68935078a) (w 0xf4c29587390eee 0x4c30886368123 0x221406b877f001e 0x13fa007c001096e)) (q (w 0x1834577866b0612 0x18ec5a988848027 0x3c25b80d70c1a 0x2cb42fa40018002) (w 0x9744b2400f8be6 0x6fe2d1834281af 0x2a52119c61d0c75 0x73a196c33f0c32))) (q (q (w 0x18641a143398ada 0x12de2398b9687df 0x198631e82bb161d 0x1ab6135827505c5) (w 0x5e23b8ca850995 0x334064477f8262 0x1f462ff89e88f4b 0x13fa398c6cf0e61)) (q (w 0x6d42a247df867e 0x177414348658aca 0x1b643dd860690f3 0x21f61d38a8a8c0f) (w 0x181a440c3c90a55 0xa740d64883884a 0x103c07c8460910f 0x220e44186589113)))) (q (q (q (w 0xd0a49fc4070be5 0x1e3e2d087950f1e 0x19824aec3a71521 0x1eea4c8c6770ada) (w 0x10443f447bb8db2 0x264e21484188fd3 0x27a62a9837f16f1 0x298a503c7c10c55)) (q (w 0xfcc2214a778b4e 0x98613082e29523 0xa4a4d8c9b105b1 0x443f4aa9848a) (w 0x21fe30d863a8003 0x1684319830d0cd5 0x223c346887b09c6 0x2244344888b0d0a))) (q (q (w 0x169c1f74acf8cfe 0x15cc186866f0cda 0xafc30d863e87df 0x2be630d866a95d7) (w 0xafc1924b01861a 0x2bac1868b010b8a 0x223c346887b159e 0x2244344888b0d0a)) (q (w 0xc343374acf8cfe 0x1a3443d893b0b42 0x19fc44886891116 0x10d41a14aeb959e) (w 0xfbc18683ad0cd6 0xc921f7c37d0b86 0x171c15f863f0cca 0x2b3c57583ef1602))))) (q (q (q (q (w 0x1a14447868d10f6 0x19fc44886891116 0x24ec31b43ef910a 0x185433645c38cd2) (w 0x18fe30a866a8b8f 0x2445c6a705b1 0xecc2e4400187de 0x87c19243ef8686)) (q (w 0x224613a8638911f 0x2eba567c37f0af5 0x49c2574aeb8c0a 0x2c362ad85c09603) (w 0x2a596c53316f1 0x163a59bc0290182 0x6344244b3d83da 0x2d760ef820896a7))) (q (q (w 0x164a451c2ab1145 0x1f3438e4b978a66 0x159c2b48bae8f9b 0x2eb632288929757) (w 0x2ece04381ed0431 0x2ed6094812d0d39 0x2f1e11082250d2d 0x1a6a5c3c64b170d)) (q (w 0x27fa5e6c12b025e 0x8940d649ff87c6 0x5141724bcf8442 0x9410881ca97a3) (w 0x10cc21485f28423 0x2f560f6805c97a7 0x2f4a5ebc1eb05c9 0x99c3364bdd8a66)))) (q (q (q (w 0x132c06284c697c3 0x2f9612b82e097c7 0x164c2c683a90729 0x1eee3dd8c0497d7) (w 0x2fb642481871139 0x257e318895f0a8d 0x2e60b580b902dd 0x6e05383830035)) (q (w 0x1df25fac94912a9 0xdfc1a14bfb8b52 0x95c30885f497fb 0x301e31186589807) (w 0x302617280c305c1 0xf341e0839d0b75 0x24f43d187910e8e 0x279424788149817))) (q (q (w 0x6544114c0f853e 0x30464ee84c8832b 0x16fa609c5771525 0x2cdc2324c158b2a) (w 0x6bc10e4c1788ba 0x1bb6376820a9833 0xd8260dc0bf0015 0x3076233846106ea)) (q (w 0x1d5a60fc40b15b9 0x71414b4c2183d2 0x30960cd88129847 0x2272613c0cb0231) (w 0xdfc2ab4c0f981e 0x30ae0e78b129853 0x19b433583b309fd 0x30be12485e6985b)))))))) (q (q (q (q (q (q (q (w 0x1a5a547c387151d 0x1cc41a946db8db6 0x1ecc2f34353865e 0x30c64ec82068e63) (w 0x19aa619c2490509 0x14dc51b4c3584d6 0x16ac5b64335866a 0x132c1d98590986f)) (q (w 0x9c2ac4c39871e 0x10ac2654c3b804a 0x28da574cae9082e 0x2aa261ec1e103c6) (w 0x81c16a8aa9835e 0x105a61fc9d90d4e 0x6e44864c418856 0x2b361e48acc9887))) (q (q (w 0x17220dfca21037d 0x2ff431c45c98ae6 0x16943964bfd84ca 0x2f4c30685f517fa) (w 0x1cb630685f515da 0xea62c683a90b25 0x311641e818110b9 0x311e03980810fcd)) (q (w 0x311c428806f0fdd 0x2826504800080df 0x231c40581911059 0x21440c688c0988f) (w 0x18c0b24c4991c6 0x31361a683c49897 0x2272627c37f0aed 0x3a42214c439886)))) (q (q (q (w 0x21340c587ec98a3 0x29cc0004c53918e 0x17d46278b4c98ab 0x204c0c38854969b) (w 0x31660c3886298af 0x2abc5b94c5b9042 0x452557c1f1000a 0x71c2ac802b0042)) (q (w 0x9a455781ed0016 0xcf431a849704ae 0x12fc5fd8593170a 0x2dc42d88449001e) (w 0x17d42f980c70e5a 0x206231acb4d17a6 0x294c5fe4aaf8336 0x1bc42d58449001e))) (q (q (w 0x17d42f98bd30c6a 0x2d365bd83948c6b 0x18d62fa863515d9 0x2302576c3d30785) (w 0x16ec2de83d30456 0x2f4e0cb882296f7 0x163257bc68915ed 0x19d25fec3a90b52)) (q (w 0x29b632282ef14da 0x317646080811099 0x317e3fc8237119d 0x86410985b503a1) (w 0x8540288b9898c3 0xb946048b998432 0x319613885f498c7 0xd7a633c0c7099d))))) (q (q (q (q (w 0x14cc2ac4c69932a 0x232c1a688c298d7 0x31be299855498db 0x1562638c26d05c1) (w 0x10ac20a4c73868a 0x31c61328c7098eb 0x31de26b84d91085 0x307263cc5a10b95)) (q (w 0x28e41e14c7b881e 0x31fe0e1829898fb 0x2422640c5b10aad 0x320e63b883509d2) (w 0xc9a642c34d112d 0x95c4b44c8785fe 0xe2c1c4874c92d3 0x322e0f58c709913))) (q (q (w 0x2d02646c1eb0b25 0x11cc39c4b418bfa 0x289e6418a268e73 0x320e17f8c8b064d) (w 0x322e2308b3b01f9 0x323e61d81c70435 0x224648c0870015 0x6760ce88569927)) (q (w 0x325601180290435 0x2e6c1d689dd09fd 0x135c42b4c97886a 0x18e4627863a9933) (w 0x76c1cf836a989f 0x196c32c85bb03f2 0x132a1b5c67d0b7a 0xb8a1cfc3930286)))) (q (q (q (w 0x9ac13a8ad100ae 0x32762ae85bc9937 0x17bc29a4c9f8456 0x328601b81168bdf) (w 0x21525e8c30917a1 0xd0a651c85f0c8e 0x294c652c2571566 0x190c42f884b10aa)) (q (w 0x218a653c6410c8a 0x29ba653cca7156a 0x325c3374a6f8b5a 0x16b42e54c978cd6) (w 0x16ac2e74ca98ada 0x32b62d58bf09957 0x15e2580c64b1601 0x15e62e785d30b5a))) (q (q (w 0x138a4eac61b13a9 0x66c4004caf9276 0x32ce2d0866a9963 0x2134400819b10ad) (w 0x186c31d82bf0582 0x32de3198a54996b 0x19ac18681971099 0x10c441183430b4e)) (q (w 0x18cc42b8cb71736 0x32d265bccb50ae6 0x2952657ccb7195e 0xd0a657ccaf0c36) (w 0xc1c6594cb587ca 0x2f9c0038360996f 0x6743f34cb98832 0x32ee26b8854833b)))))) (q (q (q (q (q (w 0x32f61bf8375129d 0x32fe41182e902d9 0xe541a0878515b9 0x2c2a3c2c53300b6) (w 0x330e1a18cc1880e 0x2c1ad8785071e 0x1e1602d853304b2 0x1052662ccb11099)) (q (w 0x2a663c35f000e 0x331a664c35d081e 0x2a665c343071e 0xcf41ad878b0822) (w 0x17ec5598cc91996 0x16c42c1805b0f0a 0xe4c00547858a66 0x12962528ccb8822))) (q (q (w 0x2b724d4c9a90415 0xcfc1ab835b094a 0x14cc2d887850752 0x1e141d48cc3094b) (w 0x32fa661c5330b62 0x1f3c32c865b09be 0x10dc33d864312ae 0x30042f988630bfa)) (q (w 0x13c02c835f0806 0x21541ca8513000a 0x12941a18a811986 0x1e142c683a90b2a) (w 0x218442885330b62 0x14cc2018b0a886f 0x94c6328294894b 0x2b7422c857b161e)))) (q (q (q (w 0xd7c25283430b46 0x164c3ed800503da 0x116629985b1086e 0x12962998cc915b9) (w 0x1e162998cc715b9 0x171412b821b03e1 0x30ec2c987db17f6 0x14cc55983410b62)) (q (w 0x2c2c2d0857a9617 0x2ddc1af854f0f0a 0x14cc2d88459094a 0x15ea22cc4370fb6) (w 0x2ddc660834314a6 0x1e1622c85330b62 0x1e144e280570949 0x16c421b859308b2))) (q (q (w 0x87c05044598a66 0x1296106820700de 0x19ec3c2c64516a1 0x94c2fa861510c6) (w 0x212c25289c1161e 0x7b40f7804d108e 0x164c0ef88610a36 0xde41bb8373086e)) (q (w 0x26540d78357029a 0x10de29985b108b2 0x2122585c41115b9 0x200423b898b052a) (w 0x31c59b80bb0236 0x2b74138867b07d2 0x3c2fe861510c6 0x53421b800b1616))))) (q (q (q (q (w 0xd6c1bc899510a6 0x116419f837506ae 0x2ee29985b110c2 0x94c31a414d8c22) (w 0x534299835b8bea 0x14cc39640bb8176 0x168c2b78342829b 0x15ec19e8bfa886f)) (q (w 0x184422cc615086e 0x2dcc12985f51566 0x1402d81ed0fb6 0x2ec4a785330b62) (w 0x31c0e3800a9317 0x300c2f985f503e2 0x71c0f84b0b8c22 0x17d406382570016))) (q (q (w 0x185c22c40c78be6 0x15642c18b0b018e 0x2ec4a785330b62 0x35434c44599316) (w 0xa241428223044e 0x1f244ec8705040e 0x7c415382c50c5a 0x7240e38849108e)) (q (w 0x77c0d78859108a 0x144c37440d590c2 0xe941d58851094a 0x20021d5c56f0686) (w 0x21744f480d50236 0x131442a86430756 0x7c461d801f05c6 0x156c2ea884716e6)))) (q (q (q (w 0x1df40ef81af129e 0x9dc13a85fd08b2 0xa5443088630cf6 0x185430b8add166e) (w 0x2c2c063826b04e2 0x16c405d85591316 0x326425640d58a66 0x11c442b43ab8c8a)) (q (w 0xeac3b589490c56 0x103c42a885311e2 0x71c4c0800b1996 0xfa433d80d503fe) (w 0x17f430a8add10c6 0x156458580c710c2 0x2ec4a7855b0a66 0x11643be83871316))) (q (q (w 0x134433740c78b62 0x11ec3de860881ab 0x18c431682230d3e 0x288c3e085bd131a) (w 0xa9c14287010df6 0x2dcc014811b1002 0x6bc42c884503fe 0xeae42486830ab2)) (q (w 0x87c1eb80a10fcd 0x255c3d185bd0b76 0x2154428864b0a26 0x2c665851b009e) (w 0x212c1d58847038e 0x94c12b826504d2 0x18542f985f5048a 0x27a4341837d0706))))))) (q (q (q (q (q (q (w 0x1684430885d0af6 0x156c2ea864d029a 0x164c05d894f0ab2 0x14cc063858d0b2a) (w 0xea42d440a18b62 0x14cc063858d0142 0x1640b643ab8b62 0x2d340e3800b009e)) (q (w 0x215447887671046 0x17cc4258403080e 0x94c12b826704d2 0x2acc30b867b194e) (w 0x15bc21b88611502 0x28443183ab0ada 0xea405d894f0ab2 0x16342ca8593070e))) (q (q (w 0x2862d88533018e 0x253c21b82591565 0x14cc063858d0176 0x28205dc0a10b62) (w 0x18542d440a184b2 0xea405d80a10bea 0x16c429980c70b1a 0x212c32288628143)) (q (w 0x31e17f830d0177 0x11a4238863d10c1 0x245434289308753 0x26d446343ab93f6) (w 0x11dc40a43d7955a 0x11cc489440788e2 0x2042203c407103e 0x200222cc8f308fe)))) (q (q (q (w 0x116447d447b88fe 0x1e8c2dd4407880e 0x1296062846088b3 0x131622e83771669) (w 0x19e228dc9630a89 0x14c10a45838b66 0xedc03246098436 0x5a40b7866f0096)) (q (w 0x8245b783c2876f 0x1f9c428806f07aa 0x217a037c50f108e 0x10cc0df47678142) (w 0x16fa0dfc63d0c72 0x1e8c5a8852b0ca2 0x1a244fa89a50eee 0x270402382088efb))) (q (q (w 0x194453d8b51071a 0x2df429586f709ae 0x1b8439f46518662 0x1914023838d03ce) (w 0x27644ab82090c86 0x166432887810eee 0x17042df85390b2e 0x6ac0f346518d12)) (q (w 0x1cec39f87270dc2 0x14ac02384e5071a 0x824321864516fa 0x1eb44ec89571346) (w 0xd1c32887af0f46 0x1df41e183c50662 0x6ae1e986890a1a 0x672198c2c31629))))) (q (q (q (q (w 0xc645bf419d930e 0x190c26b87d912b6 0x134453585be8ca3 0xf4c4ab8b090f46) (w 0x1cfe30e83428e4f 0xb043bec0cf023d 0x14744df47af8922 0x23ee2d58a5291e3)) (q (w 0x1cba4c3c5b313dd 0x674629472f8b5a 0x145628a8b869317 0x31423e8c67b0fa1) (w 0x1444548498d8a32 0x26fe2d58c78936b 0x2fba4f7c0fb18fd 0x142c5be49fb8912))) (q (q (w 0x146628c8b2294a7 0xcd2535c315181d 0x1a0c64f43358352 0x2ab61998bc89523) (w 0x1502303c53d0c0d 0x1a0c3e945418a26 0x2ace33d8ab88fa7 0x2f0a55cc6891611)) (q (w 0x14ec5d74b098d06 0x2c8e29c8baa9617 0x2dea575c53b15d5 0x14e43e54b4d8d12) (w 0x1e8633d87a08f97 0x27ea393c50d0e4d 0x19fc52949fb89f2 0x1e7633e879c94a7)))) (q (q (q (w 0x2bb225bc50b096d 0x19045594aed8a1a 0x2ae62868ab89567 0x28923a9c5b10ea5) (w 0x16c45964a25867a 0x29b63408a6c965b 0x1c9a273c68309cd 0x1cc1e247278d12)) (q (w 0x142e285834d07aa 0x2dbe48a81811085 0x2c4a5bdc023177d 0x16d45064b7d8386) (w 0x2dfe1a68546941b 0x24925c3c7890a61 0x11925d5c8ef069a 0x71450d4baf86c2))) (q (q (w 0xd344284bbf8b5e 0x2e6602b8b989787 0x15ea3c6c78d0789 0xab25e4c555132a) (w 0x24c2156c6c90e0e 0x7c2364c9250aba 0x16342c5805b80b6 0x27cc02d87da8e0f)) (q (w 0x2fbe1a5874c80b7 0x2fee31c826b0529 0x156c2ae863910c1 0x24842ae892c9807) (w 0x303e63485589243 0x22aa628c271196d 0x2f41714c53869a 0x2f40e7829098d3)))))) (q (q (q (q (q (w 0x3dc14a4291800e 0x31fe2c085ca98f3 0x178a632c25d18c9 0x17fc4934c9987e6) (w 0x1c5417c4c9f9256 0x1b3438b47158d96 0x329e2ae862c8e2f 0x319e0a38c6705c5)) (q (w 0x318e0f585b318c5 0x132a65bc1c70a69 0xfa45aa4cbf828a 0x3306044821c96ab) (w 0x2bc62c78af10b21 0xa52661c25d05c1 0x290612e8a410052 0xa4663c24f0529))) (q (q (w 0x119c1ba8a8a9993 0xdd424c4ccb88c2 0xdf41bd863c999b 0x333e2d9859286f7) (w 0xa4a668c0f90529 0x2c143e84cd3838a 0x1972582c67b0c82 0x1f3c5a0c4af1682)) (q (w 0x190c4bd89570eda 0x335e2878b0499ab 0x2e2a057c34d015d 0x33663218b8b92ae) (w 0x18aa66dc6410ecd 0x19ec5858b2308ea 0x11dc06e896699bb 0x9241434967854e)))) (q (q (q (w 0x338618382e299bf 0x338e5f48747078d 0x225a647c677191d 0x173a672c8e70372) (w 0x25041054ce7992e 0x33a612882929283 0x2c3a675c1231069 0x186c6594ced8ada)) (q (w 0x183431c4cef861a 0x33ae0988cea99e3 0xb82587c5ad161d 0xc0c3354cf38606) (w 0x6bc0ef821499eb 0x3a406c881099ef 0x1a8e0dc86a299f3 0x208a67dc0d308c1))) (q (q (w 0x226267ec1270262 0x226667c880701b6 0x33e60dc80d91031 0x60e0c181870fe5) (w 0x33fe23f86850a55 0x6e4618cc310ce9 0x340e05985ea9a03 0x34161bb837f11e1)) (q (w 0xf1a3c2c67d0f09 0xa22683c34d0102 0x5fc42b4d0981d2 0x175e2eb85449a17) (w 0x26242a285fd1545 0x25243508a870c5a 0x34360c288569547 0x514685cd0b106d))))) (q (q (q (q (w 0x215c04088e29a1f 0x15241c38b269a23 0x81a689c34d1a0e 0x91c1454d1583be) (w 0x6b268cc0ab1a2f 0x3f268dc53d03aa 0x2400282c1056a 0xf5c30d8a009a3b)) (q (w 0x245430a89109a3f 0x348e32286491a43 0x347c28788b112f6 0x349e634800a9a4b) (w 0xa5401482751936 0x34a613582710526 0x3492695c6111221 0x9c413a83271a52))) (q (q (w 0x196c2ca89f29a4b 0x8340bc81df0592 0x27643e788570102 0xeac322867512ae) (w 0x17f42878615122a 0xa540698293035e 0x187a696c27104d6 0x20dc0b484f709e2)) (q (w 0x2040bc81210246 0x238c28788570a3e 0x34c13b82751a5a 0x238c138826b052a) (w 0x23f4040877e9a5b 0x1dfe287851d10ae 0x347c26882ef1715 0x20dc1938169118e)))) (q (q (q (w 0x2040bc81210246 0x9dc13a85fd0a1e 0x190442b8b8b84e2 0x186c30889151222) (w 0x1a94471877f1a5a 0x34c69488b11a4a 0x9c4135829512ca 0x279459c477f910a)) (q (w 0x349644e850f1a3e 0x24443248249064e 0x9c413a86150c36 0xf5a696c77f113a) (w 0x2e2c352897b064e 0x215c69689150c8a 0x34c13882750a1e 0x325c48a4b8b910a))) (q (q (w 0x243c320856f0b9e 0x1604115897b1222 0x155c4638d1f0a66 0x87c48683250ab2) (w 0x270410682090372 0x2040bc86bd0d4a 0x484015802910ae 0xb8c63481df0016)) (q (w 0x2e2c4588c9b15a2 0x9d413586770a1e 0x1dfc44e888504e2 0x190c690432581a6) (w 0x10cc30f4b8b8c8e 0x59403184fc98d3 0x1c146844d2d82d2 0xc9619288e29a5f))))))))) (q (q (q (q (q (q (q (q (w 0x9d4698c271064d 0x34d61248d2a9a67 0x18bc316836f0ad5 0x6fa2b5c91313ca) (w 0x1e5c2b58ca90ada 0x6e434f890f121a 0x87c0e982210456 0x21bc4858209041a)) (q (w 0x221413885fd0cee 0x252433a89d9118e 0x22746998d1f137a 0x27920dfc50f0efe) (w 0x2274144828b1a6a 0x34942f28d2a8ad7 0x1a6c3c482470a5e 0x78c0f081ad0d3e))) (q (q (w 0x17f4437890b11b2 0x6dc0d889bd0f6a 0x19d4382856b0372 0x227468f850f1a46) (w 0x24441248a6c8f2f 0x143c30d8611122a 0x337c38e8d209953 0x6fc1018ca913ca)) (q (w 0x1c84382856b0f2e 0x22142878d230cea 0x347c463877f113a 0x343c47e456b9a66) (w 0xb8c69988c71716 0x20523cbc26b04ea 0x11a408c8ca99a1a 0x244c4f2879712b6)))) (q (q (q (w 0x9c413b85fd0a1e 0x347c46383250efe 0x1e5e2b588b11a66 0x6b434d807510ad) (w 0x6dc101831f05ea 0x2ce4144824b0362 0x1c84437890b11b2 0x143c32086750e0a)) (q (w 0x1a7c2cc85bc9a1b 0x15543c4890f0ab6 0x1794296852f19da 0x6bc0dc827d121a) (w 0x19dc437890b040e 0x19d44ec889d110a 0x26f43da8b511446 0x1672676c50f0c82))) (q (q (w 0x197432d879f0746 0x88411583170d3e 0x1f3c686829d19da 0x24443208957037e) (w 0x1e5c30d8611122a 0x15ac4588ad103be 0x17f4437890b0a1e 0x231c3bf889d110a)) (q (w 0xb8a18bcd331a3e 0x191447e88b11a1e 0x231c13a826b1716 0x15ae30a89151a66) (w 0x147442b80e911e5 0x36408c88148b3b 0x15ac4ad846910ae 0x143c308891313ca))))) (q (q (q (q (w 0xc9413882770bfa 0x227418b8d331a3e 0x6c410543258efe 0x1eac2f2831b066a) (w 0x92409881e303c2 0x1ed40ef82e11162 0x19d44de81bf13b2 0x37c07288e30102)) (q (w 0x9d413585fd0a1e 0x34cc68f88c7110a 0xc5c2ce88fd1716 0xc94488877f113a) (w 0xfcc61741bf90ae 0xc9627b866c862f 0x24a219ac6810f99 0x28a2b5c68b0d0e))) (q (q (w 0x8dc194423f847e 0x1e5e12e85f68eff 0x12c205fc0bf08c1 0x214a3e6c64b1362) (w 0x221646188f3031a 0x2f42568c4e10db1 0x143c4ab4b8b83d6 0x1dce1ec877297a3)) (q (w 0x30be27284e11639 0x2b42676c3930b25 0x3cc14b4ad189ca 0x9541714d0d8392) (w 0x702690c13d1a1f 0x301c2954d23802e 0x3496152869e980f 0xe1c28a4d2b8446)))) (q (q (q (w 0x34de02f81649a6b 0x25ba69cc1b90a89 0x30ec1af4d3b8746 0x2f5269ec9950ab2) (w 0x50c1c9808700be 0x2bdc5c88aec97ab 0x35066928b1c9a7f 0x18e26a1c12d0d1d)) (q (w 0x1b2c3cd4d458ada 0x222e44586748f37 0x2d026a3c0370685 0x19e25a0c9e10ed2) (w 0xc2c5974d498b5e 0x35360d782149a97 0x61c4198d4b1021 0x221442988f30302))) (q (q (w 0x354615f863a9a9f 0x2ed458e4d538c22 0x355e1b985d09aab 0x27c26acc0e50d1d) (w 0x32ca4f8c26704ca 0x2fcc2fb4d5b8c2a 0x35762d2849097e7 0x7426afcbf113b9)) (q (w 0x12d42fb4d61804a 0xb1c1658b389ac7 0xb2e18885c6858f 0x182a6b2c4d91601) (w 0x1e24297460b8842 0x85e2d982169acf 0x19b2533c64914cd 0x1a0c6534d698c1a)))))) (q (q (q (q (q (w 0x339e5f88ce69ad7 0x1a426b6c64911f1 0x1a464f986350b2a 0x1c141238d190f55) (w 0x9f41034d198cea 0x191433a89d9066a 0xd0a6b7ca6d0d02 0x28862e78a210766)) (q (w 0x28da348c5330d21 0x35c606f80e5054a 0x35ce15281b10509 0x35d610681770515) (w 0xa0e106828302f1 0x1a5c6a1c1291a85 0xbc40db81b11aef 0x276459882d51aea))) (q (q (w 0x191433a86a70e0a 0x356606f8d589aeb 0x78c0db81b1153d 0x35640bc4d7983c2) (w 0x35f623e852a9af7 0x28da6bfc2bf064d 0x89c5754d818362 0x12442d28bb09b07)) (q (w 0x182c2f54bb18926 0x1b443de852f0bca 0x6c4305c6970d3e 0x361610f820a8f7b) (w 0x1a6a6c3cd590d2d 0x81a6c4c07b00ea 0x7843054d8b83c2 0x32ae2d08caa9b1b)))) (q (q (q (w 0x28826c7c89910a5 0x14b45284a218862 0x36460f08d8694a3 0x191426b81311681) (w 0x270e32281311386 0x120e36787630905 0x306a65ac3e31969 0x308c1498609192a)) (q (w 0x9ac6274c95838a 0x9c4136866a9b27 0x365e077800a9b2b 0x33c46b4837f1735) (w 0xdfc31d4d998da6 0x1f5629987d49b37 0x1742537c3e514dd 0x2f6a6cec56f07ca))) (q (q (w 0x124c31e4a6f94de 0xa4a5edc2bb0ae2 0x150a6cfc26704da 0x19044824da18692) (w 0x251e4a3824c9b47 0x4ea0f4c1e912c1 0x83209dc6950d6a 0x190c5a0496192fa)) (q (w 0x80c10d80009683 0x80e10f8069035e 0x368a17dc71705f5 0xd3452347178c86) (w 0x369629989249b47 0x208a660c1eb1981 0xe3c2484da789d2 0x34e62988d389b53))))) (q (q (q (q (w 0x1c5c4848647125d 0xe1c0ef8b268e2f 0xd34683820d0a92 0x19f44874b278372) (w 0x10c41bf84969b57 0x33626d6c63b0c72 0x228c4034cd989ae 0x2a0c40548a3947e)) (q (w 0x3744004a3f947e 0x20a541c43b1132 0x1ea42e04daf8c36 0x275e0dc89d68f53) (w 0x36c61838d290cd5 0x243a6d9c2b30529 0x191c33a4db58b42 0xea62ad83a89b6f))) (q (q (w 0xc240a28a750cd9 0x8ac5a54db989ee 0x19dc1c9858e9697 0x36f61158c5c9b77) (w 0x29d265dccbb10c5 0xf2c51a4a75860a 0x19dc6af866e9b7f 0x93c6d94dc18b42)) (q (w 0x6e44d48c4c9b87 0x8ac657885c9353 0x371e0f18a9e9b8b 0x24226e4c2450f55) (w 0x14e43154dcb8c8a 0x2ec43694dcd8a7a 0x373e16482089763 0x24340a6860b1221)))) (q (q (q (w 0x22740dc81b11af2 0x78446c886f1216 0x2e02305c621122a 0x23f4325860b01ee) (w 0x2e82305c1af0a3a 0x196632c865d0742 0x1242586cb0d0c79 0x5a40b2863b076a)) (q (w 0x33c160830514ea 0x2e062d08a6e94eb 0x22da5d0c3c9013d 0x18ea6e8c92b0c8a) (w 0x1ebc24880370e7e 0x1cfc27d866c8e7f 0x374e160861b0622 0x23aa6eac06302cd))) (q (q (w 0x15cc31e4dd78c92 0x59a6ecc4910686 0x3441a14ddb819e 0x377e15d873e9bbb) (w 0x378627880d102cd 0x4726f1c0cf0229 0x2f6c1c18965051e 0x18f431d86190686)) (q (w 0x36ba1c1c2bb0922 0xc441db4de58922 0xc440b44de7819e 0x379a6f5c0cf1bd3) (w 0x372a6f3c4f71ba6 0xd941aa4dcb8c96 0xa14517820c9bdb 0x339e2d08ce69bdf))))))) (q (q (q (q (q (q (w 0x1cd40f38a4506a9 0x4bc5e6869d0dbe 0x832097c32f0256 0x68c106432f8dd2) (w 0x9ac31d46e9834a 0x291624782bb18f2 0x37c6159825318f1 0x27fa6f9c0cf0231)) (q (w 0x51453a49ff8cee 0x20dc489851f1beb 0x2a6fbc18d02fe 0xb8a6fcc9eb0f32) (w 0x2ce41228dfb860a 0x2794074851f028a 0x37dc3438621113a 0x6340bf883711e6))) (q (q (w 0x37de09e800a8d0f 0x93c6fec2b312c9 0xc6c5ae82e49bff 0x5145d44b5d85d2) (w 0x5fc41b86870a3e 0x28cc1454687831a 0x190412b89109467 0x5141718db9122a)) (q (w 0x5fc41b851f060a 0xa22343c18d0d0e 0x35e40bc8d89110e 0x1a9438281e1048e) (w 0x25ec33a888b0f56 0x35da443c2ef0d02 0x82c14e81e1036e 0x2ce25d4c3351ade)))) (q (q (q (w 0x8841128d091542 0x1c140968ba9063a 0x245433a888713b2 0x2364437890b07ae) (w 0x88454f4aa181d2 0xb1c0db81b1063e 0x1c140bc8d09025a 0x19d459c86a50e42)) (q (w 0x242c50089e512f6 0x227407488d910de 0x67441b8aa11ba6 0xb1e040889d02fe) (w 0x36ec0b585951775 0x3cc60d89ad00be 0x77c0d78293052e 0x2a864ec8c3f0416))) (q (q (w 0x1a943d5898302f1 0x19dc689498392f6 0x2a840d78d9e9753 0xbbc19a820b0536) (w 0x19d44ec88b1122a 0x2a861eb89570f9e 0x2aa616a8aa90419 0x5ac0b480631bb9)) (q (w 0x2ea44868d9d150a 0x48455481df0402 0x1d1c04086771306 0x19d435389d912f6) (w 0xacc10f8b5112c6 0x17c6cb82949777 0x36745428ddb04ce 0x8045d4890d1a1a))))) (q (q (q (q (w 0x260c554812103be 0x25ec3a380810cee 0x258c33a86a713b2 0xf5c5dd821f16a2) (w 0x8ac48782b31162 0x20448a82ef1542 0x22c428f88e3058e 0x67400088f30d0e)) (q (w 0x2a860c6817f106e 0xba4554c1bf0cd9 0x17c188816a9a27 0xa5c09080f31836) (w 0xa6c0d789830526 0x13dc458831f0416 0x35de33a89d90e42 0x8ac48783111775))) (q (q (w 0x13dc5008d131aee 0xb1c0408aa11bce 0x1a1c458851f11c6 0x20dc0ce800111e6) (w 0x377a163c18d02fe 0x13dc55448f380c6 0x2aa62968b649543 0x5fc41b83111541)) (q (w 0x192c32288fd122a 0x63434388b1058e 0xf0c6f683c6858f 0x1a1e0bc8d590716) (w 0x2b0434b81210e6a 0x2a8604082f516ba 0x2f3432d85990359 0x15b40bc85fd121e)))) (q (q (q (w 0x29ac14089990c76 0x2a8418f829b13ca 0x1f3c10581b70362 0x1a943a3872113b2) (w 0x242c4bd867512ae 0x23f421d88d910de 0x275c48689150a3a 0x238c44e83d70102)) (q (w 0x29ae0c68001058e 0x238c04083051bdd 0x1a1a550c17f106e 0x2f3c5e3872b179a) (w 0x2a840db81b90102 0x1d1c4ec8705063a 0x29ac4bd86750d4a 0x2364437890b07ae))) (q (q (w 0x238c28e88fd0876 0x63444e8001058e 0xc7c0fa82fa8d0f 0xb9409081790502) (w 0x82410581df0362 0x19d4352872113b2 0x204437890b12f6 0x26cc44e88b111c6)) (q (w 0x374c5004281906e 0x5fc0ce88370502 0x2e0448642818c9a 0x2a8441b81b91366) (w 0x19d44ec870502fe 0x25446d78a0113ca 0x8a448787f313fe 0x1934140821f0456)))))) (q (q (q (q (q (w 0x4163889d0d0e 0xce2140c18d1162 0xbee08e8297003e 0x123c15d8999121e) (w 0xce607b8a010d16 0xb1c343c0f71b85 0xa060c688b10502 0x95c335858105c1)) (q (w 0x20dc4d981bf0f6e 0x190c48a88b102fe 0x23f414086471222 0xa060c682c70a3a) (w 0x1cae29981bf0c69 0x1eaa4d9c9e50669 0x1cac4884a6b8492 0x275c48689b314d6))) (q (q (w 0xbbc1eb864b113a 0x4c44718081122a 0xb1c28e88fd0502 0x260a395c18d0002) (w 0x192c17783350536 0x4c44718081122a 0x1cac000851d11fa 0xa040c683d7058e)) (q (w 0x1eac0728dc68e57 0x242c44389b39116 0x88417788d910de 0x1e6c32d4887844a) (w 0x2c144ab84dd0f9e 0x2442550c64b0bfe 0x29144898aa11be2 0x8841128887113a)))) (q (q (q (w 0x2454177872b0456 0x4437890b07ae 0x23f414081310c96 0x1cae0c682c70a3a) (w 0x39417581e31b01 0xc7c104820b01be 0x1a9439089d902f2 0x242c4f2897b0cea)) (q (w 0x221e44e88d910de 0x27643da860b0415 0x92433a89bd1662 0x2434443814d1222) (w 0x192c471808113ae 0x193428e88fd0262 0x123c6d7460b913a 0x182e3058a01110f))) (q (q (w 0x276410581af1625 0x2046f889111b6e 0x3dc28e88fd11c6 0xa04000860b0672) (w 0xce6395818d058e 0x1a940bc831b1365 0x4c4325808112f6 0x21bc48582250442)) (q (w 0xacc4c1460b91b2 0x2804305889d0636 0x192c47180811b5e 0x254428e88fd0262) (w 0x87c115890f13fe 0x1cac19c82290fe6 0x40c682c70502 0xb1e5c289908503))))) (q (q (q (q (w 0x147c4258df517a5 0x182e12b82e28673 0x65c42f8823028a 0x218415084711566) (w 0x214c425884910c6 0xce614083390a3e 0x4de34a86b5026d 0x34f235ac64310c5)) (q (w 0x36e45e9472b8cee 0xf4c2e0498390aa 0x2a8633b8bea9367 0x36ba4c1c2811305) (w 0x260a5c0c9d51aba 0xa0419c884b15fe 0x147c0a28ba68673 0x365a4c1c1971046))) (q (q (w 0x7bc6d98aff81e6 0x260a5d3ccc304ba 0xa0419c884b0502 0x148c4bb866c8673) (w 0x77c392497789a2 0x19dc0dc8c310a8a 0x2172392cb5112c6 0x1c9442d856d1366)) (q (w 0x156c2fe8b170b2a 0x1e8c65d89990c76 0x2154431864312ae 0xb0424788510a3a) (w 0x28bc61847259092 0x260e33a87051312 0x11f42938b8917b1 0x14bc2ff8ab30bc6)))) (q (q (q (w 0x2843c4873510be 0x6e40d8885b1582 0xa8418f8983036e 0x1c843da872510c2) (w 0x25ec33a89bd0e8e 0x2164422843b0d1a 0x218c321884910a2 0x3402392c51d10aa)) (q (w 0xf3c6be4a2f83be 0x12c45c484ae9777 0x2ce40558136979b 0xb8c5ae824500f2) (w 0x217c5dd8bcd0242 0x6e418f885b0142 0x27640cb8977036e 0x260c3b689a30e42))) (q (q (w 0x212c346897b0cea 0xa8442c884f108a 0x93437a86ae826f 0x262414480ad01da) (w 0x2c373800d0d42 0xb8c0ef813d040e 0x208c12b897f05c2 0x28442d81b9032e)) (q (w 0xa8409b864710be 0x21243928b8110c2 0x2154425843b0206 0xa6209bc8510a3a) (w 0x4845e64299849e 0x82c0ef807f05ca 0x11f414c81af1862 0x36dc328876d13b2)))))))) (q (q (q (q (q (q (q (w 0x291451d886117d2 0x21143468cbb10c6 0x191c07b885110b2 0x147442a8ba710be) (w 0x21743d18b4a8533 0x36c42ca85a112ae 0x2e9c42f86470532 0x212c4288855026e)) (q (w 0x211c34683390a3a 0x2b3429541378502 0x268c3e089770c62 0xa6633b897b12ae) (w 0x167a172c2c116d5 0x217a2cfc6770b46 0x30bc440465185ca 0x216c2ad85630ba2))) (q (q (w 0x1f0405086310d3e 0x25ec4ab885f1346 0x87c34686771566 0x213c42282250442) (w 0x218c115885d10b2 0x2ba112c86108e2 0x2b622e8c9f5139a 0x87c33b85cb0b2a)) (q (w 0x172e34689570f9e 0x18c2357c1b916fd 0x1bd634682a108e2 0x172a392c34d0a91) (w 0xdf464b45cb89ae 0x22064df8cab0b42 0x20a4bbc31d0449 0x165458b80838bfa)))) (q (q (q (w 0x6e42a2852d0f16 0x156c33b856d10b6 0x21543218b5112c6 0x1b4469c885a9307) (w 0x28ec42f8bc70142 0x260c43082a10c5a 0x2d442ad87c112c6 0x167c4a885cb12ae)) (q (w 0x1a344318cbb0c86 0x217442c8845043e 0x215411487e70456 0x87c44088490a3a) (w 0x212c343822b10ba 0xa0442381370672 0x65c1828822826f 0x4dc140884b0502))) (q (q (w 0x1e8c2348b0c826f 0xce61e989571572 0x542a383a90889 0xa7434b868f01d6) (w 0x275c618833503c6 0x1d7c42c884f108a 0x34645a8896312f6 0x191434682ef0372)) (q (w 0x2cc1f981388753 0x14bc1248a6b0bd6 0x1a4436886b310be 0x78c14e885b0d2e) (w 0x35bc19a83a903be 0xbbc4248859108a 0x26f43da89570f9e 0x35bc0f086450d1a))))) (q (q (q (q (w 0x167c39f41399092 0x8ac114885d0fce 0x54409c83a9843e 0x221409cc2c110c6) (w 0xa8411283348d0f 0x2214343822590c2 0x2f4c43186451092 0x1e8c4d988508d0f)) (q (w 0x19246ec895710ba 0x18f442f86190ab6 0x18662488d990c76 0x16543d18b4b10a1) (w 0x13ec324866f12ae 0x1a346cc861910be 0x32bc42e82c11b8a 0x252c5a5461997a6))) (q (q (w 0x19bc2fe85950c5e 0x214428f84f70cda 0x1a4623882a10d1a 0x1a344ad85fd1965) (w 0x1ace23888490542 0x168439fc4f70cdd 0x2174359864b10aa 0x218444288490d22)) (q (w 0x211c343861917a6 0x20c230cc1370502 0xfcc2f54687832e 0x23744dd46918492) (w 0x2fea359c8731232 0x36a431e49b38ada 0x17042ca855b0b1e 0x1a3433b83d31696)))) (q (q (q (w 0x36a42c749bb8576 0x197c2fe85950c76 0x2eda56cc6770cba 0x16542d1865b0922) (w 0x130c479816a961b 0x2b642688b0d0b1e 0x6740ef89bb10ba 0x2f4c15d8677187e)) (q (w 0x1f3c3d1867505de 0x4dc431864512ae 0xea43468281108e 0xaec428851f17a6) (w 0x2b6614088470c32 0x33722f7c5ef189d 0x2ae45a58a530ca6 0x2d76238868d07a6))) (q (q (w 0x14ac32f83cb0f35 0x14941a38ac88f37 0x2d743cd84e515a2 0x29ec428851f0936) (w 0x30fc0f08697035a 0x211419a829b0552 0x19d42388859109e 0x1e8c4bd89a30e8e)) (q (w 0xbbc4ab87cf0f82 0x25dc34688630c8a 0x25de43188610c8a 0x2214140884715b2) (w 0x147a30cc619026e 0x217253dcbd31bce 0x147c39384f716b2 0x29ec430847110a2)))))) (q (q (q (q (q (w 0xa6256cc1971046 0x87c115885d063a 0x2184238868d15b2 0x107c220429994f6) (w 0x17043d189cd0ba2 0x11c41e9855d0122 0x13dc5e94091869a 0x24442e85a10cde)) (q (w 0x214442788450d1a 0x217c050885b10aa 0x8ac6e0885c8123 0x192442a8091043e) (w 0x29ec43082990c96 0x4dc4428281108e 0x4e418940918c32 0x212411282c5110a))) (q (q (w 0x4e64318645110a 0xe3c4798de11bb1 0x2174586858f0986 0x30fc0ce81df1376) (w 0x1f3c3d186750cee 0x218c322884712ae 0xaec34681370502 0xaec428851f0752)) (q (w 0xa04423813912ee 0xb1418982e9110a 0x208a09cc091026e 0xa04112c1970622) (w 0x13fa048c1390122 0x19bc5f884351736 0x27fc2d086770cd6 0x8ac114885d0fce)))) (q (q (q (w 0x18545124139843e 0x19bc0378b9b07ca 0x1be33b85a10cd6 0x2e6c01b82710ef9) (w 0x11a40ce866b0cde 0x21745a587270b2a 0x4e40cb882300de 0x27644bd8747044a)) (q (w 0x192c4ab87a30cea 0x2144346851d10aa 0x29144c1884880df 0x286a09cc9510a3a) (w 0x4e451d885f0142 0x1f9c2e585cf07c6 0x87c115822910ba 0x1f3c32f85950cee))) (q (q (w 0xbbc66c864b12ae 0x147442a8cbb10c6 0x78461f40a18d1a 0xaa4118879b1092) (w 0x21845dd86270542 0x28419a829b0d7e 0x32ec1778cd90bfa 0x1c843e7806f10c6)) (q (w 0x25ec33a89571346 0x216442888550c96 0x24428e8845109e 0x4dc14088470d1a) (w 0x24609a869a80df 0xb1a050c55b137d 0x292209bc56d0cee 0xe94546413985d2))))) (q (q (q (q (w 0x19dc3c5858b067a 0x1bc42b42258b42 0x4cc048406f8502 0x16842e184e28123) (w 0x267c41642818ada 0x193426884d90cda 0x234c0a688ce8533 0x1702163c6430c8e)) (q (w 0x2c9a189c6311a56 0x213433b88c118ba 0x27644bd8747066b 0x22545a889630cea) (w 0x2bb446643a99196 0x19dc2c98a4f070e 0xf9624789f687c7 0x156c1f289bf1421))) (q (q (w 0xf8c29685350a8a 0x4ba1f2c8c11196 0xf1c28a83cf06a2 0x130e26b80390786) (w 0xeec2958c071105 0x15142a485d506d2 0x163c29685350b2a 0x130c1c383890b26)) (q (w 0x7cc1f288d309ae 0x275c106821f03be 0x14744608c5d118a 0x1f3c4b183a91186) (w 0x1d1c3b689a313b2 0x25ec33a895716a2 0x22fc43488c90cee 0x232c0dc884d118e)))) (q (q (q (w 0x258c19a43a9912a 0x1d843ae89d9134a 0xf9656a8de4866b 0xa6c69744c38cee) (w 0x14d46d186d30f26 0x11c446884c30a5a 0x31b419a844508d2 0x6e4463851f1182)) (q (w 0x2134074843b1196 0x128c57644c3912a 0x13661e987471346 0x1eb42a28313170d) (w 0x6e426c87c70f22 0xc4e2ae83d30c8e 0xe2c2558d7b0ded 0x1a943a38aed0712))) (q (q (w 0x83452685ba8957 0x11f425586eb0f5a 0xf4c2ae831308f2 0x1cb44688225119a) (w 0x22fc43488c90cee 0x230444a88cb0372 0x8964628647119e 0x48441683090c9d)) (q (w 0xf0a26cc1790302 0x128e4d187470946 0x156c10f89410a89 0x2822e1c4e31956) (w 0x1e441058545043e 0x170c1e484a30dd6 0x21a44648313119a 0x39463e40a18372))))))) (q (q (w 0x170c26c83c901be 0x1d1c25588cd0b42 0x22fc43488c90d4a 0x233c32588a70372) (w 0x2332189c52d0c8e 0x87c2ad855d137e 0x1bac3c8820b0a8a 0x28423c847d0626)) (q (w 0x8942968b8111a2 0x3174462864b114e 0x130c461851d1182 0x232c0dc884d118e) (w 0x50c3a9112a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11677712430),(1,14794586003383372562438),(7,9003105606939157643476),(9,626472924476854018960980017339),(12,73148203431966121018425546),(13,8597119583838369095820),(28,12765709902292852490266),(45,1094504467326779566),(54,999920078253408395),(55,8228112643670695198785),(65,136903694426229),(72,122407096840672632358789126),(80,42041500873086097040705474902874390575),(87,31243321877582079523831428445331070963849705832482),(92,990895282651816076),(93,138550948356126),(95,8191327264458147258515),(99,106115556663326),(106,139104060145757),(107,8966153550553824026798),(151,225991542420245908991238850930672949246569750926049286),(155,616566985868164856487047708825),(156,11585406552635603378226),(157,1825580289944514897476308764278790),(165,119859250954395),(166,139104933011687),(193,9663930393),(202,85768416772113),(206,1179713),(213,2535581004225035443403865492676622),(214,1819509227992186914),(223,134705141104736),(224,10847144907794660253702),(235,12322848430735546228806),(242,1342097980676988938),(243,1342104577746755594),(244,846779546028187787),(257,1071908391649337359),(264,100067437764751),(267,792729753094504590),(279,1085473625686343825),(280,284378990019264943986674732126636339133730541925793826),(281,136903694917816),(287,72543223887199209354543244),(294,1378164162030886930),(304,8965964399367460831366),(320,1139547611298930919),(321,50184157842776570577310746064323821582),(328,69520023853916902682484883),(332,626471411437385536080334815290),(342,247607352773361932021327478808),(355,9187518985782650691648),(357,139104530170013),(366,9335137990867450216649),(367,38690127656611067336474650),(370,136905506881689),(381,5050916748836100303610307329335446),(395,916112505588842238706562064439),(400,8523265060698026549423),(402,1139544860841705629),(406,9335174029561080512725),(407,38690127656586325036154894),(408,1121502422637977753),(410,6957418673342284029184094778089519),(412,41375953649122104915445659114901463088),(413,14794739153262386675778),(425,247614002861602096447494873094),(426,12027736550504451858438),(429,136905574211810),(437,284383374490721734512147088713562060227569061898690594),(440,16980123801),(445,136903225057464),(449,76473745488008943632703641),(450,7969930299079226622057),(454,1486237360156401674),(463,999920078253432971),(468,38219828331581932524147698792753791023),(469,16913465473),(475,9335043396579684941968),(491,16913006721),(495,2028478670243140771177216585777168),(497,55500400833266264022101992824910643214),(498,9335174028461300474009),(503,72846562326917117336223944),(509,7505328437694192634765444486185044),(510,8191327264457341984921),(511,12470512453668838203410),(515,136353804386393),(539,1085497817962438868),(554,1121530463808970968),(556,15200693639618629533776),(573,684613670324084766),(577,2434136767347830231678982132613144),(579,136903762043084),(584,136903761952921),(586,96718677800186443045756969),(594,8191327264454456033427),(595,614085362801592058547415859383),(603,12618009843415447429145),(605,136128068501605072126751667825461470355474),(610,8597218688323234226386),(625,139104396050640),(627,500916249596007452038377671161135122415682),(629,2028478672963555933725056765018140),(630,2515266406971510306941989988876316),(640,138553297944732),(641,279807093712985205293582057552),(642,626471110903657156280055333052),(645,100949106403997718168330257),(647,95),(650,12765561280205473407007),(652,12618090908207934595091),(653,1914087023150120998),(663,23757373539),(664,23757471843),(672,38689869442725882091987023),(693,136355549028417),(700,9150670557826466250928),(705,1818799),(706,869297544366366874),(708,9298240007917234913482),(718,1004423119869763607),(719,1085490119501545617),(739,139104530170044),(740,9187564047075276095689),(744,4605259069371606841755806892291028983633952802),(747,108203399281535828987011110),(759,9187559539076998037683),(768,8523395679932774531207),(771,36272091640008665385730114),(772,1071953480082833547),(773,133603280773274),(794,1121530463943147702),(799,139104530301116),(808,1121515064739643422),(812,4237315833064344092731978464436526119039598658),(816,616566079210716153310124294297),(826,237503102533726),(835,85768417165377),(839,14351864145614343323654),(840,916112505551872189365477662775),(841,14499438098204019736582),(842,14647012050793696149510),(843,1747451633954258978),(844,282280554242609088729612304402),(845,14942159955973048975366),(846,15089733908562725388294),(847,1842027226129039394),(848,3449143),(849,31435871654542306642878486),(850,3514655),(851,3547451),(852,139104932823227),(854,16443203738),(855,108202698242195238399959087),(857,72539681625894416395108392),(858,138546720235550),(859,3383583),(860,2580767),(863,1121530462063755417),(864,3547423),(867,3318049),(868,9298276032309361516649),(869,1787984030600593442),(870,1805998429110075426),(871,14499591248083033849922),(872,3187043),(873,1139547611231617208),(875,3285287),(876,14942313105852063088706),(877,1346631267118284834),(878,30224842789002536435335178),(880,3350827),(881,3383599),(884,166029410197518),(886,316946806048744545341571121166),(888,1974494),(889,100949475365906288218857546),(890,113643491624268673533354039),(891,14315123807345938333762),(893,3383607),(894,2580791),(895,2548015),(898,3547447),(899,1071986468854382766),(902,3121467),(903,3416379),(905,16175030487),(906,247607352920953899009513373724),(907,138554707230843),(909,3350845),(910,11806479192865622130736),(912,3547457),(913,999920078253867213),(914,13208332681419566997542),(915,626454483893438820745411682352),(916,3285347),(917,8523413698179507732623),(918,139104933011682),(919,1121528814205984976),(920,15385134060407697850418),(921,3318091),(923,2908499),(924,316941969902775771846964092950),(926,38690127629586719383674911),(927,1139540462795194525),(928,73752592536779443454320793),(930,139104530219186),(931,3514703),(934,2028466291749516060052333485178886),(935,3187027),(937,1094504467327066330),(939,12550750362),(940,2842967),(941,118207768879242),(943,3514711),(947,15503081502),(948,3416411),(950,3514715),(952,8191340768109532520602),(953,111225898334040836526579789),(954,1544791853705740358),(958,972878685119127688),(959,106115489980561),(961,122408203798455938494070850),(962,1909594969065898043),(965,1071986468854644940),(966,13245185627274198171662),(967,139104395927756),(970,139104395927753),(971,1099011913835569335),(972,101167352135815),(974,13577366650333038239821),(976,2535603294400330632714253448757313),(978,64383048328715367900954771),(980,38690127742186057527590960),(981,38690127656593473002684442),(983,1121508467938631816),(984,15200693644016407478328),(985,3416435),(986,3449203),(987,139104530219195),(989,4192714342501109059612010883309064809450373186),(990,33798608175557174692179405292448488310237485654050),(991,126455515504777),(993,307042076661085965716877230129),(994,8892402621749313249456),(997,299613227610234533880162254882),(998,232760536037143348928926007322),(1000,14020088512500852293692),(1001,36876702132791713634959448),(1002,139104530260151),(1003,1121530462130938039),(1004,228707009511518),(1005,133606502359242),(1006,73148535482366097423524041),(1007,995415378108162204),(1008,4237612569590951963057511799170157659135107154),(1012,8966117539901095518355),(1043,1139531666232508604),(1074,13208413748962376736809),(1083,139104597278905),(1084,93696068076206599713513494),(1086,121510599155912),(1087,139104932790456),(1088,139104395690160),(1090,14362869846),(1091,139104932782233),(1092,8966117537701804040339),(1093,38690127656593473002618906),(1095,106115490054193),(1096,136904768463032),(1100,963870386016215063),(1105,1116992773347090489),(1135,1697887849535553558),(1144,1094495120471548102),(1149,132506319544525),(1168,9150675058121249792105),(1177,1639378441399271468),(1178,12322934001327489499206),(1179,196819561537603),(1180,196819561537571),(1181,14832836817),(1182,3383655),(1183,1099011914909573333),(1185,1117019159009239136),(1186,1117024659184681049),(1187,282270278373142358882592571398),(1188,3449209),(1189,3088753),(1190,837722313356206107),(1191,133606233923782),(1192,119311441690777),(1193,13651540972480922288243),(1194,13872496542763753201752),(1195,227057742069854),(1196,1094495120403939467),(1197,38690127778221451616387128),(1198,121510196502728),(1199,316949223900487379383126261798),(1200,1292558934397468686),(1201,3481959),(1202,1035929081647349934),(1203,38690090808156164995727385),(1204,133603280773295),(1205,119311240405195),(1206,3023183),(1207,307042076661085965716877230124),(1208,2305148675448192091940165463090244716483917401024449052706),(1209,11142297321521979711530),(1210,828762948495417479),(1212,3023151),(1213,235304079278174),(1214,2482463),(1215,103366643654795),(1216,94012136865822),(1218,8191322754810400415879),(1219,129755929600175),(1220,11437526296992653131814),(1221,1573008),(1222,12617969311018801094687),(1223,999917328803635350),(1224,616566985868164856487181926553),(1225,1089990971155439762),(1226,1071983720075436198),(1227,136905506832567),(1228,1121523864993988761),(1229,1139547611231568050),(1230,1139543212849643722),(1231,851266649557827642),(1232,851266649557827614),(1233,3514721),(1234,3481935),(1235,93693927983656080322551830),(1236,2089320948200596116642836349575182),(1237,8117553798961654112390),(1238,120407060603014),(1239,1135026965348048954),(1240,12802589859298276622362),(1241,9187564043223495532694),(1242,12618090910408166268950),(1243,707150362641645626),(1244,102814874558598),(1246,230906032767070),(1247,139104396050608),(1248,3481903),(1249,567643165151902399124844244688719760023583),(1250,1094495120404332698),(1251,1292563332980850710),(1252,3449175),(1253,2810143),(1254,3383639),(1255,846779544820138118),(1256,8486326530506415587462),(1257,1891538234929102862),(1258,139104932954299),(1259,316949526095008244352936173582),(1260,3547439),(1261,1040432131183337622),(1262,139103053766856),(1263,999917329071677587),(1264,3416445),(1265,9187451432340009681032),(1266,1116998272918749241),(1267,1409681661901471778),(1268,74962256325246109492125894),(1269,103366643826827),(1270,1071959527463968934),(1271,968374537145409671),(1272,132504104624303),(1273,133606502359210),(1274,3383631),(1275,1139547611231748312),(1276,136352327802993),(1277,9335146994218279608473),(1278,16644964481),(1280,16644571265),(1281,2941271),(1282,1860057022566481979),(1283,15200693644017212915800),(1284,1425454),(1285,1044962120432017583),(1286,1040432130981970062),(1287,1134992872366907451),(1289,13208413754460270542886),(1290,8080597228530393317516),(1291,981870487116439579),(1292,13872496542762679066649),(1293,9150670558927857172656),(1294,1035930179346415643),(1295,842274297670213779),(1296,8892402621749917253808),(1297,3481969),(1298,9335142504912639361225),(1299,138553096110173),(1300,3383667),(1301,8486484158686758821927),(1302,132504104665233),(1303,423414183563297198576578723887),(1304,12550873242),(1305,16624574905800796888285198),(1306,2028448957264014187361744988487686),(1307,247607956756593337525648572422),(1308,2028466290842674116885172300431366),(1309,1135043453391888414),(1310,824250001340702771),(1311,1116998270905163831),(1312,1094477526137757831),(1313,8191327264458147020871),(1314,136903627563161),(1315,13208332681418425950255),(1317,130857051578507),(1320,13651694121256531943474),(1321,12987070831177098764368),(1322,139104597450972),(1323,864757652734271518),(1324,9335052420824927125704),(1325,8191340775256492564627),(1326,67103316034431699526033555),(1327,139102986403957),(1328,8191345281055680061587),(1329,16980476124),(1330,139104597278913),(1331,11585073225236054728730),(1332,139100838338669),(1333,316949526537730104871482744858),(1334,4612109392530448465962),(1335,76473450484245341574242449),(1336,316946806196318497931247566862),(1337,11437445227251558137903),(1338,1121499122089803929),(1339,139104395952333),(1340,1612416766616289350),(1342,1139544860908855483),(1343,13577871088677286715472),(1344,133605831188693),(1345,819738700904062999),(1346,121510733349021),(1347,3449191),(1348,8191322758108935299207),(1349,121510599164104),(1351,130853293105227),(1352,111225640025577860217970735),(1353,16712007896),(1354,9187577558973267247304),(1355,1581232),(1356,9298240007917235052746),(1357,12953518259),(1358,1581235),(1359,16616688732438838669006218255830958086),(1360,1017936125963354250),(1361,69955552220664109067963232467118645286),(1362,1094477526070509718),(1363,1094477526070411403),(1364,13208891140419489685574),(1365,1121523865061171353),(1366,282280555275775397087943393298),(1367,1035911484024823873),(1368,1139532766213939354),(1369,4612231017210527285304),(1370,16980517084),(1371,101167351906451),(1372,4501514514075512143951),(1373,16175128798),(1374,136904767873081),(1375,563003285842837578),(1376,123617277192009961460531234),(1377,134156727935186),(1378,1139547611298758872),(1379,13873054995715153789016),(1380,827043686091145484349154623558),(1381,9187564047074940551344),(1382,1085498363892015185),(1383,136355549880537),(1384,122408351372412926619615298),(1385,1103508364825346222),(1386,1139541562776838349),(1387,1099011914909311159),(1389,134156727763131),(1390,16309305554),(1391,136905506963639),(1392,133604756594739),(1393,16309346514),(1394,16309174457),(1395,454633859463090455976202208202782331682882),(1396,4908892835657731691631724427624587),(1397,2535600817311215543840439949131810),(1398,12322934001327489499150),(1399,1139547611231781084),(1400,133056746307754),(1401,1121530463943065810),(1402,9150670557827942711496),(1403,13577312604388730871887),(1404,139104932954300),(1405,136905506832571),(1406,61057026490673648194666635),(1407,100615582834826),(1408,104575551798932480008347677),(1409,139101174431901),(1410,4612231017210527318076),(1411,1139540462862344349),(1412,113652604392412726822567977),(1413,309519165997517732023195992098),(1415,8892375605650314936494),(1416,986391685037965469),(1417,12282282134),(1418,106115422945437),(1419,38690238463189494440640604),(1420,316950433490448338457929171035),(1421,133605830926514),(1422,15052993570294320398402),(1423,139104932921527),(1424,6789090952341408063623),(1425,309521583996843522005056110626),(1426,139101174210713),(1428,190773858353246),(1429,136902151110809),(1430,9150679567226287751366),(1431,12953551001),(1432,38690127656592922642825242),(1433,12953452697),(1434,8486502191785355919560),(1435,116009685147786),(1436,38690127656591273710993430),(1437,999917878962176135),(1438,1071986467243679883),(1439,1950088878576943126),(1440,69290938346567771454956415572857290778),(1441,15973703895),(1442,75264635322574957228515506),(1443,130857722789963),(1444,11437373169657520209951),(1445,911162558709718153209076785199),(1446,111228259463236327041671215),(1447,136905372786904),(1448,233105056022622),(1449,100062068219958),(1450,8191327264456335106131),(1451,106393478589529442245902416),(1453,8523395679382683172999),(1455,9187573055373639876808),(1456,9187573055373639745625),(1457,106115489988761),(1458,13208413754460270772294),(1459,132504104411281),(1460,129757540073547),(1462,8781668103664690380938),(1463,138548935098399),(1464,1892574),(1465,71939609680754869359984774),(1466,134156727894201),(1467,8781695141208057888968),(1468,74962256325246109491986630),(1469,999917328870269063),(1470,100617059221639),(1472,139104932552857),(1473,1612413468148555846),(1474,8781695141208057913558),(1475,27381350499),(1476,2332724719933924086383570313297926),(1477,1139531114798768285),(1478,12953550905),(1479,38690127755702903992205394),(1480,130857051201611),(1481,1139531666299707580),(1482,12953518237),(1483,1094505566838538410),(1484,8781442908837834277003),(1485,139103053611165),(1486,9335137999664281501900),(1487,277331515718236839119298248748),(1488,653100020690649169),(1489,842273746773524627),(1490,85222285721734),(1492,487339849223006172278233940439921611554847),(1493,1135033558256771143),(1494,837769594638655542),(1495,69521425955105635021537414),(1496,9335174031209609494681),(1497,1071953480082661515),(1498,123615100291544634567647238),(1500,103366643630131),(1501,871548477747684348347361648713),(1502,12953550897),(1503,74962293209700666021634215),(1504,1094478076094898330),(1505,56630687883294),(1506,67963555842068352477073370509482319890),(1507,14315123796898765725730),(1508,9150666055327894225062),(1509,1071986468854669517),(1510,3858194996250536134584916265177087982535131142),(1512,27717009530),(1514,986384536198848651),(1515,103366643802266),(1517,1121523314298642585),(1518,133606166700245),(1519,139104060407965),(1520,139104597278899),(1521,999920078253801619),(1522,133603280773290),(1523,73148203422957272563351750),(1524,1927611016977039451),(1526,12214255641),(1527,17115838912022541379696567684838801414),(1528,1085498367919333552),(1529,7018317911051460364229700441825306),(1530,15532703509397612847192),(1531,132504104698001),(1532,1139543209829179537),(1534,1135039063466459306),(1535,63145794043468081268095189159235944493),(1536,1139544311555875029),(1537,9002839832431151603742),(1538,7627107077052457967525339046019156),(1539,4237620726563626614101396905160139809355432016),(1540,103366643761299),(1541,888879638002563292213115723846),(1542,16980123832),(1543,8781690634858845749382),(1544,9335052420824927109274),(1545,1121528264047395016),(1546,13577871061738244931632),(1547,8191327264457341853834),(1548,1071952929991278631),(1549,98416425255046),(1550,8486502191235264069766),(1551,133605831172311),(1552,102816082509963),(1553,1040432681274695830),(1554,981868288160776257),(1555,7969822188495894134931),(1556,8781690629910171271334),(1557,1035928531287326854),(1558,9335151499467107565724),(1559,123315045737123898500644930),(1560,38690127656586875127545894),(1561,11437499272096421175334),(1562,139104060145843),(1563,8892348568106947690634),(1564,8338928240844275531930),(1565,1071983720074961031),(1566,2028404386283742739526497329102854),(1568,1089992620221554834),(1569,1035927976296177703),(1570,131951865233505),(1571,105563586494528),(1572,1572942),(1573,7564011833272860573841),(1574,100949106390486919353589774),(1575,1121530463741853880),(1576,139104395681977),(1577,837726161378795578),(1578,93698170950993854387904562),(1579,119856968769626),(1580,138546787393561),(1581,138548666663009),(1582,105557411618831),(1583,8929021365024385925136),(1584,6715407572583371096198),(1585,103366643810479),(1586,1094498966815842487),(1587,8191340768108727459987),(1588,1135043461982863577),(1589,1094505566838505638),(1590,8486466149785069477952),(1591,1094505566905884838),(1592,12550873258),(1593,1071983720075149383),(1594,995415378779332754),(1595,1134992874514653275),(1596,968375087236792473),(1597,73450730043779953600913542),(1599,8892402627797902033067),(1600,127558852591782),(1601,12953542831),(1602,819711762869313590),(1603,12953542840),(1604,2028466291749516073564784185065478),(1605,67103352950441142543122578),(1606,1071980969685639343),(1607,8523413698176957669511),(1608,788210208870621318),(1609,96217066512527),(1610,8781690611767021273263),(1612,111830139842387969061904471),(1613,16443203723),(1614,111225898316026438285582384),(1615,9298249016208954138736),(1616,7969898747490334834833),(1617,133055537700894),(1618,1094498967956816059),(1619,113643749955257346237980728),(1620,10201333825),(1622,132506990485680),(1623,139104932995102),(1624,83569393803294),(1625,139104597450940),(1626,132505379938449),(1627,1089995916138832007),(1628,4908912643605202259445476209877192),(1629,1135026959375114270),(1630,133606166700233),(1631,8191345281055143190685),(1632,8781492448434473541767),(1633,1094478076094898346),(1634,105563317608478),(1635,102816686727318),(1636,842274297670328455),(1637,8191349782456284315798),(1638,1117012018828206232),(1639,124258371362986),(1640,968375087236792467),(1641,1040432681274720431),(1642,4929066279031579845472555744329754),(1643,563016481593065532),(1644,38690238436157450376405052),(1645,127001982623774),(1646,511805451490984386646572047264784639655970),(1647,11437499272096421175318),(1648,139100771729562),(1649,316947410142769027822110949390),(1650,1035927975088218151),(1651,1139543212849332400),(1652,101167352037523),(1653,981870484633411611),(1654,1071980970826350731),(1655,139104932995265),(1656,1139547611231748280),(1657,1139516821147631786),(1658,1139544861982597307),(1659,1071953480081825831),(1660,69518842685763405895426071),(1661,999917878962176023),(1662,85768014356507),(1663,106389936675054052161749017),(1665,111830139837875020363948051),(1666,1094502817254269129),(1667,826975079550868842794516340767),(1668,11437373169657520111647),(1669,10469769281),(1670,1040432681274515591),(1671,103366643630227),(1672,6442835983),(1674,1360181098931675174),(1675,11437247068317056942099),(1677,14905496164052754554914),(1678,136901614035083),(1679,16443244673),(1680,103366643654803),(1681,10847144907794660253719),(1682,123617129618052973334986786),(1683,6936818042711779131526),(1684,16443203767),(1686,623987674079266906143974391953),(1688,16443252924),(1689,2007233),(1690,12766061180315008196639),(1691,6936682921528617214091),(1693,307042076661126502511570075692),(1695,7464753750029482054391912708300814),(1696,20106601885204116591857456178595725346),(1697,117570471193471488694116358),(1698,1121530463808970936),(1699,954875281457422473),(1700,16175055023),(1701,12953297049),(1702,1071953480082866215),(1703,1753174),(1704,136905573990593),(1705,136905506881729),(1706,16617053857906804222980013733877866502),(1707,8892402627796157391024),(1708,117570471175457090184601610),(1709,139104530342076),(1711,76473450493255291823153328),(1712,126456052375695),(1713,9003105605290091569330),(1714,104575662488404121520398365),(1715,27381252195),(1716,1139547611231649980),(1717,13872496542763753201720),(1718,1089988765822926907),(1720,20106601840632532152652206449725988874),(1721,11437526291494759424041),(1722,1427417850506677007530128195947216313386287135),(1727,16711688380),(1729,20771641895413477735140884063891873826),(1730,1360184397399375886),(1731,2028404385074706225933328278806538),(1732,122406174417886809864421391),(1733,11142099159290017587238),(1734,33798608175557174692179405292596062262827094966306),(1735,963870386016665623),(1736,136123914096138965167536226848992024256522),(1737,1121528264047132851),(1738,16980476089),(1739,824242854582894726),(1740,9335174031207529119901),(1741,1121530463271854264),(1743,12685074598),(1744,13208337187768711635017),(1745,108202661326189092844003375),(1746,1135040711994867814),(1747,702630267856855070),(1749,131950053400672),(1750,9187577548526832779416),(1751,139104932790425),(1752,139104060137655),(1753,100617260572822),(1754,139104126632032),(1755,1945625415486521435),(1756,139102919286941),(1758,864753254150823951),(1759,136129065361747254362354914641224637956102),(1761,102816619372694),(1764,54104153343728360826036250),(1765,138553095839803),(1766,1693423836756484184),(1767,91276150149420264703877134),(1768,1135039059975954544),(1770,8117490716677812420753),(1771,133049161990203),(1772,9187564032779477254297),(1774,918844285683703957),(1777,828748653367836808),(1778,139104932692121),(1780,1139531662541144212),(1781,1139531662541144217),(1784,133605092679833),(1785,972878685119127702),(1786,1121516716289138841),(1787,842259452384067718),(1788,6936818046012461826194),(1789,102816283861146),(1790,1035928531555958937),(1791,1035930730914758809)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2569185 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x77c4d289631751 0x6e41458a330e02 0x1d1c626422581d2 0x368c19d87910796) (w 0x17ec1ff852d0ea2 0xfa41128245016a 0x1114223846f08d6 0x317419a80e918da)) (q (w 0x233c28e88c31182 0x234c3218641118a 0x22fc46483a90142 0x232c43d884d118e) (w 0xaba050c06f112a 0x221c28f422593ce 0x14a422243138936 0x230c63680e9066a))) (q (q (w 0x230418988c50a3a 0xf5c44a88cb109a 0x21ec05088c71402 0x361405240a180de) (w 0x156461d801f035e 0xf543f6867716e6 0xf1c1e183450792 0x1344266401f90f6)) (q (w 0xc4e1e1852b070e 0x2d3219ac6110c71 0x27643d1801f1722 0x25ec33a89570e8e) (w 0xea6460887b0cee 0x26442ad88cd058e 0x126c28f848f0cc2 0x317405088c70cee)))) (q (q (q (w 0x1982163c06f10f6 0x234a251c677170a 0x192432088a71702 0x233c30886348957) (w 0x128c2ad83a90956 0x231428e8137119a 0x317405088c7058e 0x2662163c06f10f6)) (q (w 0x4c409744c38582 0x77c10681b7179a 0xd9c2ca85990b1e 0x2ae45a683c5070e) (w 0x15b446683d315da 0x234c26b84c30ab6 0x147c21d848f1b5e 0x21a446486770936))) (q (q (w 0x3174460884d118e 0x25ec3b6874710f6 0x255c3d1867513b2 0x2841638533119e) (w 0x1332097c06f112a 0x1244221838f07d2 0x3a427b8daf08d2 0x2254426851d1186)) (q (w 0x2af42f244c380de 0x229a26cc24919be 0x13662b684d914ea 0xa6c61782010671) (w 0x337c5da828b1aea 0x14a633a87050492 0x14a409d80b11a05 0xf14022834f068e))))) (q (q (q (q (w 0x136446683d315da 0x48441684c311a6 0x230c07481790302 0x1ed409788c50a3a) (w 0x1a943a3875f0e0a 0x23244bd8675137a 0x213446388bf10d2 0x14b443d8c5d1182)) (q (w 0x2841638533119e 0x20b2058c06f112a 0x12ac058412f8302 0x2841638533119e) (w 0x24fc46240b180de 0x17f42ff84d7119e 0x6b40fc865b0cbe 0x10dc469841b0db2))) (q (q (w 0x23341e583cf0b42 0x156c1a283a9078a 0x6bc0d885550ab2 0x77c2ca8209041a) (w 0x7c1c385930b16 0x22fc43488c90cee 0x1d1c460889510f6 0x1f3c33a89d912f6)) (q (w 0xba4335413b92ae 0x4c42f28a6b0bfa 0xa0c2f242c78492 0xb842fe812103be) (w 0xc1c61a866b19c2 0x1a9442682c7114e 0x1ed433a89d912f6 0xa0e2d088cf137a)))) (q (q (q (w 0x29bc1e58d55133d 0xfa41f6882d0626 0x262c090834f068e 0x5e439e84430302) (w 0x147446180e908e2 0x23242d08283118a 0x213446388bf10d2 0x1d7c3a386a511a2)) (q (w 0x1934467897b1346 0xb6c6c881788507 0xb1e12481311ae6 0x20b42f5899f1771) (w 0x5e40c081210952 0x1a9443d8c5d109a 0x229c4de87b512f6 0xda4563829885b7))) (q (q (w 0x1cd41aa847d1776 0xb6c06f80e50d3a 0xe2c28f843b058e 0x22fc43488c90936) (w 0x3174460884d118e 0x25ec4d186a510f6 0x1f0433a86a70e0a 0xc4a06fc64d12ae)) (q (w 0x5e4221812107d2 0x147446180e908e2 0x2bb41e280df118a 0x231c14188cd07a6) (w 0x3174460853f109a 0x1d1c35288d110f6 0x233c4bd89a30ebe 0x5e40728bcc81bf)))))) (q (q (q (q (q (w 0x2eec17482e30242 0x1db435284d719b2 0x3962ff897b1346 0xc4c1e985250cb1) (w 0x5e439e8121068e 0x230c074847107da 0x229c07288c50a3a 0x178c122824907d2)) (q (w 0x37c46985ff0bca 0x4ec2968533119e 0x1d1c4d187cf0f6a 0x25ec4ab89bd0d4a) (w 0x231c45f88691192 0x3174460884d112a 0x4ba06fc8d110f6 0x4ee45380e59b72))) (q (q (w 0xa0e3238649118a 0x14cc32587b7114d 0x16e2d0805a8533 0x28cc163c1af1791) (w 0x19dc0bc82d305a2 0x230c074887b18ba 0x13b216dc84d0a3a 0xd1c0c0841f0736)) (q (w 0x110c222801f0a56 0x27244e089a50eee 0xb6c35d86bd0d6e 0xb1402d88cd07a6) (w 0x14cc32688bf1192 0x1474461847101d2 0xa0c4678299118a 0x2134460887b18ba)))) (q (q (q (w 0x231c46880df112a 0x233c14c88c50276 0x37c42688c70506 0x32942b78b0e803f) (w 0x16e29988fb0a66 0xd142c4833d1659 0x14cc57683c5070e 0x6bc639413b87a6)) (q (w 0x27644e4820d088a 0x77c09d87490e86 0x11c402d88cd17fa 0x14cc28e88c301d2) (w 0x191446788c5114e 0x7c46986410c86 0x317405888d101be 0x21ec46386771182))) (q (q (w 0x284037884d112a 0x4dc2478990803f 0x233468f828080b7 0x7c1eb8a010d12) (w 0x7e03788c70142 0x21ea050c3ed1469 0x8cc6ec40b198ba 0x23342d1849101bf)) (q (w 0xf141c383d30b16 0x4de1a686771a0e 0x4dc4d284ab16a1 0x230442682bb118e) (w 0x4de037801f10f6 0x2c409b8a451185 0x1bc46788cb003e 0xec61b40b18a6a))))) (q (q (q (q (w 0x233458e869d1b86 0xf3c06980e707da 0x11041c383d30796 0x341c1e28519088a) (w 0x2d444de89a51392 0x21ec45f88691192 0x229a09bc84d069a 0x317409b86491bfe)) (q (w 0x2304465887b08e2 0x4de4688535119e 0x234c2ca85ff1631 0x191c33b83e30b1a) (w 0xa5a09dcbe90e8e 0x77c10681af0566 0x23146db89d90276 0x230c28e80f718ba))) (q (q (w 0x14d405888d1026e 0x21ec00f88c7119e 0x37f2058c06f1182 0x77c1f1413784a6) (w 0x8ce4e089a5041a 0x2c600f81370161 0x4de2218bef0889 0x19dc5d8853507c9)) (q (w 0xbec4cc42818576 0xa0e15d848f01ee 0xa0c1eb82810a3d 0x1bc4638689119a) (w 0x2c600f80b11402 0x147a140c2bb1365 0x303a141c01f148a 0x343433b8ad50706)))) (q (q (q (w 0x99c33742998576 0xaec1498de50b4a 0x2c7a16dcbdb13ba 0x291414c82db0a9a) (w 0x23342ad8d3e8533 0x230433b805b0946 0x5e4166820c80b7 0x34c0d785e5114e)) (q (w 0xa042ab85fd1a52 0x21ec33b856d1a8a 0xaec6868bdb06be 0x2d12140c8d30c82) (w 0x178c2f585fd048a 0x2a144d684cd07d2 0x2bb41c38181105a 0x16c2968281119a))) (q (q (w 0x1ed44ec86c1134a 0x26f433a8b510f46 0x2f6c467864112ae 0x213446082bb1a1a) (w 0x16e469887b18ba 0xa6402d853315bd 0x1bc52288c70506 0x147a02dc01f0162)) (q (w 0x291402d83d70532 0x155202dc01f0162 0x18c42fa855b051a 0x255c4ad87c10bfa) (w 0x12ba140c29b0cee 0xa0e1f989b502e2 0xe4c41684f70999 0x2c0c083e90242))))))) (q (q (q (q (q (q (w 0x34c077844302f2 0x272443d8c5d109a 0xa3633a86c1137a 0x233455c84d117c1) (w 0x87c2f289bf0bfa 0x8cc105852d0a9a 0xa5414b8245035e 0x11c446788c1051a)) (q (w 0x317446388d11186 0x2c4686887b0a3e 0x26f43da8b51003e 0x1bc500867513b2) (w 0x36fc189423380b6 0xd3c1a381210086 0x8341f483f707da 0x6bc221844502f2))) (q (q (w 0x1ddc14a829301a6 0x27644de89c912ae 0x2d444d286750d82 0xa3c1bc811c851b) (w 0x303c2a98b77170a 0xa3412285e50a5a 0x234c2ff862b0ab6 0x26f43e087b50466)) (q (w 0x21a4464867712ae 0x233c4608a01117e 0x16c46888c308e2 0x147c62e884d118e) (w 0x2c4686806f10f6 0x3944694233803e 0x8cc3248641114e 0x147c42688c7119e)))) (q (q (q (w 0x192445340e580de 0x7c15980e48467 0x298c43e858e81cb 0x234c4a8848d0b4a) (w 0x17941f485ff08c6 0x4ec29685510bd6 0x9140d7820d03be 0x3dc33b8c79052e)) (q (w 0x1ed44688db713b2 0x14744628647137a 0x39462e82b3119e 0x2c400f887b118e) (w 0x1bc460805b1402 0x17ec12f800a81cb 0x77c5cb84bf0726 0x276428f8c5d041a))) (q (q (w 0x16c500887b0cea 0x343460781af00de 0x3942998677003e 0x326c005413b8162) (w 0x19144538a1f15ae 0x343409d87d511a6 0x394299801f00de 0x1914453413b8162)) (q (w 0xa043ea88d318ca 0x231c46184710276 0x16c4688a01003e 0x2c4072853300de) (w 0x7e00f80e51be2 0x20d202dc1811055 0x1f92037c8550302 0x2c6a058c1810316))))) (q (q (q (q (w 0x112408c40e584ce 0x19fc495413b88ae 0x2dbc43142818d12 0xa3e17f8b2e851b) (w 0x2c605881950fcd 0x65645580811095 0x28b414ccd4b0161 0x20da17dc01f05b7)) (q (w 0x1fcc42b8d4b02fa 0x7c51682fb0627 0xd563248a6a85f7 0x7a1afc64910bd) (w 0x11c44204369981a 0xe0e41e83391572 0x21821d4cdcb135d 0x197c2e083391646))) (q (q (w 0x213c42e8da714a6 0x25ec4d1884510c6 0x255c3e78b511446 0x148c0d543398502) (w 0xa340c0883d0706 0xe0e14083390102 0x24bc4d48da501c9 0x19143248081114a)) (q (w 0x31e1748383018e 0x31e06383d31889 0x20ac1c1c1811095 0x353c6a580c707c7) (w 0x4195821f064e 0x31e1b482fb003e 0x197c4528355125d 0x77c1c3858f0b2a)))) (q (q (q (w 0x19dc67e888b0962 0x255c3e7897b0eda 0x17dc1d4806f07c6 0x99c1398a270276) (w 0xc9c1748d4b04ea 0x7c063851d0502 0x1fba063c36905f6 0x352c41842738316)) (q (w 0x7c06388510302 0x14cc2f28910818f 0x2ce45fe8d1b0a5a 0x77c0f081b70d36) (w 0x82c0968129059a 0x27643da81790412 0x25ec33a89bd0d4a 0x21bc33b851f0b3a))) (q (q (w 0x2044eb890d11b2 0x243c33e88e310ae 0x24544588645113a 0x244429980e4859b) (w 0x147447e813106aa 0x2044eb890d059a 0x243c322867d10ae 0x238c44e88b1122a)) (q (w 0x87c17d8369018e 0x4193832b05d2 0x192c42a40c7803e 0x191449742cd9096) (w 0x190445c42fb8c92 0x1fca17dc2fb117a 0x2c442b883702fa 0x9ce139885086d3)))))) (q (q (q (q (q (w 0x31a1f2c18b0fe1 0xca2063c01f057a 0x321c06344378602 0x31e00f82bd003e) (w 0x128e0ef859514e1 0x28b418982b705b5 0xb6e00f80c7056e 0x214c66d83d30671)) (q (w 0x1e12189c85110ba 0x20f4040820b1382 0xc4c0c088311056 0xadc10f8001051a) (w 0x5e2189c01f018e 0x204091820b12fa 0x238c4588857106e 0xa544b280d30626))) (q (q (w 0x352c6cf8267035e 0x7c06382b7061a 0x87c00082db05d2 0xb6c1338c7885b7) (w 0xb6e00f80c7056e 0xc4e14a87991b2d 0x31c15b82db0655 0x31c15b8327003e)) (q (w 0x31c15b8c87003e 0x66c466401f803e 0x192c45c40c79036 0x61c40542db8c8e) (w 0x19244824339831a 0x32c2255c2db115e 0x192c40444c3831a 0x191c40e44cd9026)))) (q (q (q (w 0x192c44944d99026 0x6043ff44ed9136 0x6444114519830e 0x247a294c5191002) (w 0x11fc45d454d869a 0x167619c884c8aab 0x20222e1c3451901 0xac419345558aaa)) (q (w 0x7c18585288b97 0x20022e5c5cb03fe 0x1f8a0ccc18b0332 0x6660cc87e7030e) (w 0x178e47080730fe1 0x1fc42f1822d0415 0x172c2ce45e39206 0x16fa2e5c1ff003e))) (q (q (w 0x214230cc5c11646 0x172c5b8464f9572 0x16843834661862a 0x3ec00546b78b56) (w 0x255c3d840f981f2 0x22ac32588e081f7 0x118466684668d77 0x1cd62ae80fa8d7b)) (q (w 0x11623a8c30b17ed 0x1f4c55c89570ca6 0x6b222cc3d30aba 0xc2c19147998446) (w 0x20ac09288ae8f37 0x1ec60ee82ac824b 0x17023eac0ef156d 0x8b62ae83dd045a))))) (q (q (q (q (w 0x25921eec55d0f51 0x198633081ff1536 0x19823d4cd4b1001 0xa469346618562) (w 0x93c663829313d6 0xe3c54c80189107 0x17fc3e948878682 0x7e283801e9173)) (q (w 0x3482283c1a31a35 0x16c45cb48f3860a 0x250613d8a82927f 0x35924bbc5171899) (w 0x145c683497d8a12 0x1dce33e87729307 0x32724c8c5b51929 0x1a145dd49a98d06))) (q (q (w 0x8b6341822c935f 0x2e7a148c0c30521 0x191c18b49b38a76 0x26ee29d8d3a862f) (w 0x2a7a348c6470d21 0x19fc66c49bf834e 0x27fe2898ce293cf 0x301a141c5110505)) (q (w 0x191c5e64a118d0a 0x4de2888136943f 0x1eea288c67b0c31 0x14244e146199b9a) (w 0x174628b85d08f77 0x3302118c68b0461 0x14344d749c38b66 0x26be3458b4a8a1b)))) (q (q (q (w 0xa0a284c50913cd 0x23ec44342838c8e 0x144e2898a1e910f 0x2ba3ddc67f0f75) (w 0xac460640af8a2e 0x241c11689028a2f 0x16124f3c9010fe2 0x2f0c42d4585828a)) (q (w 0x291662988b4943f 0x29263fc86490fd5 0x2074526c6491011 0x29ae5b8890c949f) (w 0x29be431817b1085 0x252e4d4894b12a9 0x22b645684711161 0x2fd2538c5831411))) (q (q (w 0x8e454b4a7588e2 0x24aa541c00114f7 0x19044984a8d8c82 0x2a7e0bd88369537) (w 0xc9c133858312c9 0x17046c185ba92cb 0x157449b89390c5a 0x25961588964956f)) (q (w 0x2e521b5cb0b06d5 0x2dc44b24abd8562 0x2b1e20584c692cb 0x2b66179812305ad) (w 0x2c3645a864b1201 0x24421afc35f1095 0x22da587c8b10c92 0x243a58cc9270c92)))))))) (q (q (q (q (q (q (q (w 0x2c6e49488f708e2 0x24b649686491175 0x24b42388d6d1159 0x22b445d4b27961e) (w 0x33f46758854968b 0x25660a189589697 0x25da12fc25f19a1 0xce46624b5987a6)) (q (w 0x234c45c88ce8673 0x81c6de820c96bb 0x232c5ae88cc96d7 0x229c0cd880896bb) (w 0x2dfe0e78aa496ef 0x16a25c0c9650671 0xe4c0f78af11872 0x14222d4c5350292))) (q (q (w 0x31b44604b858bfe 0x233c3208b5c9723 0x190445c4b5d91a6 0x3bc0e78ba29173) (w 0x217c45c8862839f 0x25945ae818d10b6 0x2e5e0c6885c9173 0x22e64b28b5d1172)) (q (w 0x3dc230895313a1 0x233c46185ff12a7 0x16a400549d191a6 0x2c722d4c717039e) (w 0x2c1443888db1582 0x157436485690b2e 0x17042df85391242 0x11a44e845398456)))) (q (q (q (w 0x149c29c46c988e2 0x11f423c85398a46 0x1b244ab87a30002 0x1b264b287d90f66) (w 0x327c49389531635 0x16a43ec87b30d92 0x160c45c84691702 0x2a9c0a0882c8b53)) (q (w 0x1b26426800b0302 0x2c4118141154d 0x73c3648197031a 0x25942d486790b66) (w 0x6bc51e41cf9702 0x284c2ff85e70c5a 0x232c46988cf0aba 0x255c3e087a30a72))) (q (q (w 0x26f454387d90f66 0x14e623e847905f6 0x14e42d4cb971199 0x1194230834507d2) (w 0x11a4238888501ee 0x2e044b280011172 0x230229cc583039e 0x234c453864508b2)) (q (w 0xf6c57545e79196 0x24e43e989a90b82 0x255c3d1855d126e 0x23bc364c9bd150e) (w 0x1cd42e082a907a6 0x216c2ae89570f46 0x25942f3822b031a 0x63405d48b98002))))) (q (q (q (q (w 0x73c2f388b911b7 0x25942d4858312ca 0x6ec099868e8bcf 0x1dcc50984af0dee) (w 0x25ec51189630eda 0x15743c2803b09ae 0x234c453800b118a 0x22fc46488691196)) (q (w 0xf7442d41bb8752 0x8ac293818d1173 0x11f423c80010376 0x11941a283e91112) (w 0x3dc230840b0752 0x179c2348471110a 0x25945c081cf0a72 0x6cc35941bb8b06))) (q (q (w 0x151c38e81fb073a 0x2a1c31186270cbe 0x26f4284871f0f9e 0x11e40008abf12ae) (w 0x22dc177891f08fa 0x24ac481858309ae 0xd141d481bb119a 0x118423283e90816)) (q (w 0x11a4238888501ee 0x2e040e785390bce 0xf4c46041bb92ca 0xb8c12d89ce839f) (w 0x604416839d8612 0x26e44164539909a 0x259429c884d0302 0xe7441145398376)))) (q (q (q (w 0x14e40c681970376 0x179e0a08822873b 0xe742f38df71045 0xe7629c8197031a) (w 0x139a29ccdd71155 0x2d5c23244d389a6 0x31b41a484d301a6 0x5e41e983c5068a)) (q (w 0x21340988c5d1182 0x1ddc3d186a50e8e 0x2314325895712f6 0x22fc46488cb114e) (w 0x22e2269c0010c9a 0xb34273c85107a6 0x4269822b031a 0x1b627b806c89a7))) (q (q (w 0x134c4268181105a 0x63403688228bcf 0x259426985e7032e 0x37a2036c39d0376) (w 0x452269c0371736 0x20b406584d30566 0x262c42680ef0302 0x6ec4b2800b0672)) (q (w 0x32c08a45e780da 0x134e06584d28d67 0x262c41180ef0d66 0x3ec14d800b0672) (w 0x22261ee85270aba 0xb341af84f70fd1 0x1fa4444885a8fd3 0x65c0c6800b1046)))))) (q (q (q (q (q (w 0x259403685e70456 0x1b61ce80010376 0x11a423884611109 0xf741e4823e8377) (w 0x89c11182ac8bcf 0x232413d80fb0bce 0x1fb4081855d10d2 0x44ab87a3045a)) (q (w 0x2d54257422d9196 0x11a42388523110a 0x192c4bd876d045a 0x6044168143118a) (w 0x12c0288339109a 0x2132116c8a70242 0xab609f812f825e 0x192c07d829b0521))) (q (q (w 0x3140dd82ad118a 0x1574116800b017a 0x139a0ddc8cb114e 0x6ec0c680010456) (w 0x8b60368965073a 0xa4616681431045 0xb34005813f1045 0x65c0c6822d0522)) (q (w 0xe744b2806d0376 0x6ee04088e880db 0x16a2116c57f0cdd 0x33b2036c96500da) (w 0xab62d9829183da 0xb9a036c58300d9 0x231212dc1eb04b6 0x208a1cec8a70c96)))) (q (q (q (w 0x4bc273c197031a 0x15fe27b84c8825f 0x179e465818d10b5 0xe723f4cdf7025d) (w 0x192c4814885831a 0x16cc5d94889916e 0x24860c688609173 0x2594036893791a2)) (q (w 0xcfc2148bae80db 0x1bc403649538832 0x96e12d800a93a3 0xe524a9c9531839) (w 0xd942a34a3d874e 0x2a9e3338d5e86cb 0x2912582c26b17c1 0x17ea58dcbab0c8a))) (q (q (w 0x23ba5aac0c3018a 0x6540408b578c8a 0x10c459a4b5d8176 0x4bc0a087e89703) (w 0x221644282cc8fd3 0x1f2a5cfca8109f9 0x181429580390732 0x256c07d87770ed2)) (q (w 0x1f2e26b89570fb2 0x1eea050c3f70141 0x11925d1c70f05de 0x524574402d805a) (w 0xddc1b04ae98012 0x29862068a60974f 0x16f24a0c9411b1d 0x257454c488f911e))))) (q (q (q (q (w 0x9bc08e495d95ba 0x1bf45334ba9822e 0x28fc44a46fd99be 0x9c0118464947f) (w 0x19ec33e89289757 0x6240bf87e4975f 0x143c09884ae8fcb 0x20540c188569763)) (q (w 0x2044eb4bb78332 0x21540c688c49773 0x2f0e1858d7e9777 0x1f323ffc1850ffd) (w 0x1f36287812705e6 0x33525e6cc251189 0x13f25e7c50f1b92 0xcba5e9c33d067e))) (q (q (w 0x23f2197c50f0372 0xecc5cf4bd99776 0x2f3a5cfc7530a66 0x74c51b4bdb8262) (w 0xc7c2a2835103f6 0x188c313852d0a86 0xf241d6852b0f16 0x4cc32f859515ea)) (q (w 0x27844d18a87026a 0x26f45e785090e42 0x218433a87d912f6 0x216417785ab09a2) (w 0x143c42d8845109e 0x215c04185088c47 0xea442b83390c46 0x2e7c1eb8bd3058a)))) (q (q (q (w 0xbbc5ed8c4905de 0xf5c16283a909a2 0x1b840f28b308107 0x106c5568b1d016a) (w 0x7fc11d859f09fa 0xe241f48b35003e 0x14545d8850d0716 0x2f3c3b489a305e2)) (q (w 0x134421d87d912f6 0x2f4c16283a90baa 0x7962878131173e 0x13f4311c43515e5) (w 0x2cd400f823b0b3e 0x1f643b48bb107d2 0x2f4c16283a909a2 0x794468850f173e))) (q (q (w 0x231c426898b0672 0x20c46488c1117e 0xeb43e2408387ae 0x20e0418bd883cb) (w 0x1b8609889b11761 0x7ec2a186250e39 0x143451c89b306a2 0x2a1c09986050cbe)) (q (w 0x2afc39089e11346 0x25ec4de8bcf0a12 0x218442d86750fb2 0x2164427884510a2) (w 0x143c17786e110ae 0x1f165948bb08dc3 0x2bd24d8c6611505 0x2eda4d9c3ad0766))))))) (q (q (q (q (q (q (w 0xc2c5fb8327057a 0x20e0418501146f 0x2a5a4d8c50f1361 0x2cac00d4af3847a) (w 0xecc1d6823d0ba6 0x2a742fb401b876a 0x2a760c688d28ba7 0x2fae4318be1922a)) (q (w 0x9945164bef8106 0x10d40c585f70ffa 0x2e7c4d984fd0856 0x20c431891517a6) (w 0x10ac3114bf597de 0x6c0c587fc8c47 0x2fbc5fa862309fa 0x20e041891510c6))) (q (q (w 0x2fbe1798127179d 0x284a5fac50d15d5 0x21145fa4bfb837a 0x4c44288857109e) (w 0x2fd424a884c97eb 0x197c32e813110ba 0x278433a8721179e 0x143c4bd89a30fb2)) (q (w 0x2c2c32a8b0897eb 0x2ae42868af708f2 0x232c463855d07a6 0x21a446088bf119a) (w 0x1e8c3e08bf505de 0x143c4bd89571346 0x19565d782c50752 0x195449bc9371225)))) (q (q (q (w 0x195604184d1173e 0x11e451c835117f5 0x211442484590a1a 0x217442c885b10a2) (w 0x12bc256813310ae 0x259459a83e91762 0x1da45e9865509a2 0x2a1c4bd89a30fb2)) (q (w 0x20c5d78b9f137a 0x2fd628782c50752 0x2fee1948237003d 0x61c17487f71036) (w 0x243c42e87bb0316 0x143c33a86a70fb2 0xfa45728326980f 0x13445e784af05d2))) (q (q (w 0xea45d787d90ed2 0x1a72572c50f058a 0x14b458e8b6506a2 0x15744ae84790ee6) (w 0x213c42284590a1a 0x215c42c885b10a2 0x134409a81310266 0x255c3d1897b1346)) (q (w 0x143c5d789bd150e 0x303e0c3880e92bb 0x30d64718c2590a2 0x19dc603895d15c9) (w 0x2e7c5e9865517ea 0xb141d48083175e 0xd461a88a3892bb 0x2cd41f48bb110c1))))) (q (q (q (q (w 0x1fec5fd881e95cb 0x1eec0c5818705d2 0x25744898ae510c2 0x19d43ec86a70ed2) (w 0x2ebc16283a909a2 0x20c5cf8bd30caa 0xd2456446558a1e 0x1d4c0d689010e66)) (q (w 0xcdc1e885950b32 0x1d1c24a82310cbe 0x1f644bd872113c2 0x23fc46b84d10cea) (w 0x143c17788e110da 0x240c5d782c50752 0x74c5854337920e 0x1bdc36885310a8a))) (q (q (w 0x2bdc28685c108f2 0x1e7447e83d308b2 0x26f44d187a3150e 0x1754268897b12ae) (w 0x23fc46b82c50752 0x24042ae88e110da 0x20c4818baf173e 0x74e2878655120e)) (q (w 0x21421a4c70f0f75 0x2d7a24ac50f0f8a 0x74c0418b9f17a6 0x74e0c388128107) (w 0x195648a818d10c5 0x2082368c08317d5 0x245443181871a96 0x20e04186d10a02)))) (q (q (q (w 0x244a368c17f0ffd 0x2f6c42b47339242 0x213455686e08ff7 0x4cc29e86050a1a) (w 0x2f3c28489a30262 0xf5c2ea87fb12f6 0x9f42a446e18a1e 0x14ac63c83bb112a)) (q (w 0x268c54382450a2a 0x26f4598829b0ed2 0x4c43e587d912f6 0x22fc463884d1196) (w 0x1b8417782f110d2 0x77c28783d70876 0x16ac2c5858f0a5a 0x1fea370c9370b6e))) (q (q (w 0x21723ffc8c705de 0x11643ec88cd1746 0x24dc37087ff0bce 0x3124370c50f07ae) (w 0xecc1cb846909a2 0x2f642188499074e 0x13f45e982c50752 0x1ffe5cf80830862)) (q (w 0x123c46bcca9118d 0x20c3ff848f0672 0x5e403881a08fff 0x1b3434b86c51ab2) (w 0xfa456e852d10ca 0x14545d882f10716 0x2a1c42b87fb0262 0x25ec4de87690d4a)))))) (q (q (q (q (q (w 0x2434489889d0fb2 0x242c46c886f11c6 0xc5416283a911fa 0x143c1d589650206) (w 0x8f436488e880e3 0xa6c1528323043e 0xba417887ef0f96 0x21ac46a8bcf0316)) (q (w 0x239c44b850f0262 0x5e20d0c8ed10a2 0xe2c1de87cb1ae2 0x4c43dd851505e2) (w 0x21cc46e891f1142 0x2ae442e89291232 0x1f643b4870f0342 0x25ec4d1852b0d4a))) (q (q (w 0x2ae448141a18a1e 0x1c457a81a111c2 0xea424c83ab12ca 0x1c60a88469058a) (w 0x20405182370001 0x1a940c1817900d2 0x4c444e80d912f6 0xeb455e81a18a1e)) (q (w 0x1b1642b8815076a 0x243c364c01b176d 0x23f447186c50cfa 0x1c424782c50752) (w 0x13f41d683b3173e 0x20c218850117a6 0x2172362c7ff09a2 0x1b3655c881b030e)))) (q (q (q (w 0x123c61287bb8d92 0x1b141d484d108d2 0xeb41d98b9f00e2 0x10c42808bd309fa) (w 0xb143ff84d10106 0x1b8419b88c480e3 0x352c6248b9f1366 0xb141d484d10932)) (q (w 0x2f4c43e850108d2 0x10c427e83b3072e 0x4c442643378106 0x1b8636688d68d8b) (w 0x17be15c85ef0529 0x215c487867d0341 0x68647e88e3102a 0x68433ec6cd1849))) (q (q (w 0x162c3ff86c90bde 0xed419b848f173e 0x13f449d887d0766 0x1c433b845117a6) (w 0x11a416283a909a2 0x2fac038c0830862 0x2ae457a892a8343 0xb141d484d1173e)) (q (w 0x2f4c49d88ef08d2 0x13f41d98071122a 0x1eea19bc0830862 0x23bc48a846909a2) (w 0x13f40d08337091e 0xea4041843100e2 0x15ac4664071858a 0xd644c2408393f2))))) (q (q (q (q (w 0x1c443b6897c8343 0x66c407433787d2 0x23844be88308ad7 0x342c46346c991c6) (w 0x8ec5f84711825e 0x3c408b47bb8cee 0x168465647cb8196 0xecc60084fe8fdf)) (q (w 0x1f123fdc7530a66 0x1d4c3318ac307d2 0x143c325807109a2 0x1f7e19e87de8fff) (w 0x219642883d310b9 0x13fa44bc64b1761 0x235659a89b30856 0x192c41b8b291601))) (q (q (w 0x2cd41f488dd8a1e 0x1c43fd87df09a2 0x24a63ff88569243 0xb741f4889710ad) (w 0xd145c18adc92bb 0x215c44b83e908ba 0x2a1c4ae890f1286 0x24344bd89bd0eda)) (q (w 0x13444908b9b1252 0x23f4287864b00e2 0x1f0c2e049219402 0x2ae42ae847915ee) (w 0x20f441d850d07a6 0x1b244208839105e 0x1ddc3d1876d1602 0x143c325895712f6)))) (q (q (q (w 0x1f0e0cb88348d93 0x1412494c12f1241 0x16ac1a182dd0622 0x257627c84fb0b42) (w 0xce413280370ef9 0x14cc33185f51316 0x8ac18f45f58ea6 0x2745d58c9092fb)) (q (w 0x42fe866b02c6 0x87c18e822b0c5a 0x1f0457b85c10b2a 0x21944ab855d0f46) (w 0x31240c6886110ba 0xce43e585e71316 0xe244b749858a1e 0x2bdc2e0851503f6))) (q (q (w 0x15743d1876d08f2 0x255c4bd83d31572 0x22fc42688d1119a 0x25be287864b1192) (w 0xce42f38037130a 0x13443258c491316 0x17d41b18a010c9a 0x2484494895d1736)) (q (w 0x17d64908bbb00e2 0xba3ddc5a10f75 0x1d6c1ac8089035e 0x14b40f6800b0a8a) (w 0x248601b878b0b1e 0x16ec2f983bb1551 0x250c49085950cc6 0xfa41c387bb121e))))))))) (q (q (q (q (q (q (q (q (w 0x1db454388970a2a 0x7c01b87cb0f46 0x20544ab897b137a 0x192c3ff8185121a) (w 0x23f448988c710ae 0x262c6248a0109a2 0x13ec27c86770686 0x143c03885f50e22)) (q (w 0x198c5ba877c8fff 0xe52494c7530a66 0x165410f89211766 0x1e8c5438af70b82) (w 0x21944ab89bd0aba 0x25bc0c6886110ba 0x1f2c3dd89290bce 0xce4442801f006e))) (q (q (w 0xd0c1b187ff1776 0x262c38884fb09f2 0x17d433b8a011892 0x1c432682c509a2) (w 0x9b461643958a1e 0x17d621586d30c1a 0x1eee344868d1199 0x215c325868b0f89)) (q (w 0x143c47e88c7121e 0x1f1416083388f8b 0xfa42fa8b9b0ae6 0x1b4c2688b71098a) (w 0x1c41ca860d0c6e 0x1ffe132899a8beb 0x16846ca492188ae 0x1b4c3ef87fb152a)))) (q (q (q (w 0xce43e249298c1a 0xddc23183e91b5e 0x24844948b9b0ae6 0x183436986370bea) (w 0xe5603884d1072a 0x16843a987df11a9 0x11940148b728beb 0x16c42998357132a)) (q (w 0x27f436488dc8ea7 0x279c4bc85e28d93 0x1b2403788fc8bc7 0xfa421584ff072e) (w 0x17d43ef87fb166a 0x1be038864d09a2 0x16ac28282dd0685 0x2d9442d42dd8b42))) (q (q (w 0x239a282c86110ba 0x20447688e916ca 0x2a1c282813102f2 0x192c4bd89bd0d4a) (w 0x1e345b245058a1e 0x2154480808107a6 0x238448388fd1206 0x34c1a2852d0a0a)) (q (w 0x4230845d15ba 0xd0c3a982dd13fa 0x1bc27d84f9061e 0x143c03883950b06) (w 0x11e41a885468a0b 0x4cc55c855d0372 0x217442d884910ae 0x12bc4308859108a))))) (q (q (q (q (w 0x1db45438bb1095a 0x192c24a897b137a 0x2bda1a8c50f13fa 0x19ac49e85950f46) (w 0x125629685ed0a8a 0x12543a282650ef9 0x157440985e3006e 0x226c48081870372)) (q (w 0x241c47e890310aa 0x14141f4835111c2 0xb741a183630ea6 0x1bc27d84f9061e) (w 0xe542c1800109a2 0xe544b2850f00e2 0xd460bd881480df 0x1256294883710ae))) (q (q (w 0xe5424a837100e1 0x178e3bf8bb68a0b 0x1c42f6c30f1a96 0x20406c81788beb) (w 0x227442b88150262 0x30546ca46c98a1e 0x25141948327043e 0x30d436486cd0a4e)) (q (w 0x255c4bd87a30d4a 0x7c287864b13fa 0x356c26885f50002 0x17d62878071061e) (w 0x21542f6801f03a5 0x1c428285f511fa 0x1252037c06f072a 0x1bc55e806f1be2)))) (q (q (q (w 0x18346a8406f872a 0x1c41ca806f03a7 0xe5634388c080df 0x14163ef87fb1365) (w 0x1c4037843109fe 0x15ae2b588c08bdb 0x1c42f684fb0f1d 0x65c41e45ed80de)) (q (w 0x17d61ca8ab9119a 0xfa43e98ae10f55 0x2374486812705da 0x244c4638837121e) (w 0x17d4287864b0106 0x11a4268864b0ff6 0xbb603780710bda 0xbb446287c311f9))) (q (q (w 0x32f439a890c85db 0x2e6c4a888150556 0x11a448988c7121e 0x13ec2f6808300de) (w 0x143c325807105da 0x31c55c856a8107 0x192c041895108d2 0x13ec2f6806f09a2)) (q (w 0x2f32041c07105da 0x13ec04188fd12a2 0x20e037807105da 0xaae3c784fb0a09) (w 0x17cc30c852d1b41 0x17f421087c1150e 0xfa43e98957137a 0x23744868943072e)))))) (q (q (q (q (q (w 0x175426887fb09fe 0x192c21884690c9a 0x243c4fe88d91226 0x1c403788e30556) (w 0x165444742ed8a1e 0x17f414d87a30cd6 0x250c3e9873512ae 0xc3c5cd8cbd121a)) (q (w 0xaac4fe890f05da 0x20c03784691226 0xbb6287864b00e2 0x6044188ab91079) (w 0x25ec4d1852b10ca 0x13fc282850f13fa 0x10c4234807109a2 0x1416176864b00de))) (q (q (w 0x13ec3c789510cf9 0x134432582ed0a0a 0xbb6037846900e2 0x13fc480839712e1) (w 0x21b447f864d0ff6 0x1de44a4877b1446 0x134447083d30a56 0x141628788fd0d0a)) (q (w 0x15744aa8a690a05 0xc3c5cd8cbd1202 0x14ac3bc89490a0a 0x1a14155890307a6) (w 0xbb4470890711fa 0x11a403884d10106 0x20e287806f0862 0x231a063c3d3018d)))) (q (q (q (w 0xaae40a8837031e 0x1bc041848f0929 0x1bc041848b1736 0x974569406f80e2) (w 0x63c411407195ae 0x20e62386d11002 0xb6552802d16fd 0x22520c7c073065d)) (q (w 0xbb662e88cb065e 0x98205fc0bf1915 0x15ac471426183d2 0x2f0402b8df68a07) (w 0x63442545059986 0x17b645388b10ad7 0x243444e8bb910ad 0x19fc47745f58a1e))) (q (q (w 0x71c2ac467d91c6 0x9822acc5b506ba 0x1262130c1e91bee 0x2cec233843101ea) (w 0x2cd42f88a948d0f 0x1b2603785ec8be3 0x10ac21a89f10bed 0x1b2411c81e509fa)) (q (w 0x155422c46d18b66 0x2e7c45888b51a96 0x140436888b70d92 0x22ec33d83a91156) (w 0x1556287806f117a 0x20222b5c56b114d 0x1d1600f86d1830e 0x10ac2188b351096))))) (q (q (q (q (w 0x88c6a047799162 0x2ae41ee8ab708f2 0xecc57a88b707a6 0x1de427e8397075a) (w 0x1e8c3e08a870a1a 0x25ec4ab89bd1346 0x22c445a86611126 0x43648bd3173e)) (q (w 0xea445d867b0aaa 0x22ac45988a9117a 0x143c03784d110ce 0xecc1d389868aab) (w 0x1dee5cb890e8ef3 0x190c5f5478d919a 0x10ac21a8ada8f1f 0x15543bc87c389fa))) (q (q (w 0x1fee1508aa28f8b 0x2272433c42b1701 0x33e442d486d96a6 0x1a8459c82850372) (w 0x201a447c50f137a 0x228c447889d0336 0x225451f8a72911f 0x26f4350888f1196)) (q (w 0x130c48a488f8a1e 0x1f0a44dc64311a6 0x2e7c5e985551366 0xfa42c38adc8f87) (w 0x4840af84af05c2 0x22a628784d11bf6 0x22a2459c5e71219 0x1f643b4867904ae)))) (q (q (q (w 0x14043c7850f0756 0xe2c4a348a98aaa 0x12c40068333016a 0xb8c09089b9095e) (w 0x9140d385d505d2 0xce448748d58a1e 0x228c46a831f0456 0x228c2ce88c69147)) (q (w 0x140c44787690e3e 0x143c1d587d912ae 0x190c62d89148b3b 0x22a400f859d111f) (w 0x140403784d10002 0x1f0c5cf87c50aaa 0x114c08a459d8a1e 0x1a1c24c82710042))) (q (q (w 0x12bc1f48b350bee 0xb8c09081591372 0x143c433830109a2 0xeac3ec876904ae) (w 0xaf458a40218a1e 0x245443181871042 0x2e7c5e980210c86 0x8628085550b3a)) (q (w 0xc9c090827117e5 0x143c18084d105c6 0x143c3ec876904ae 0x1674010801f111e) (w 0xeac3e285550a02 0xb46f884988043 0xb62c781ef01f2 0x37ec2c3815f1985))))))) (q (q (q (q (q (q (w 0x1c41d983a7005a 0x2f4c280886709fa 0x1e5a016c25d173e 0x262a038c42b086a) (w 0x2dfc5528025047e 0x2f4c01689b308ae 0x1e5c27e83b5075a 0x9745cf807115a6)) (q (w 0xc041588df8804b 0x2b4c3cb840f004a 0x1f145cf802104ba 0x3452010c5010aaa) (w 0x16ac0f2858f043e 0x1f82012c3a70766 0x1f64287876913c2 0x17c41f485fd17d6))) (q (q (w 0x143c1eb8b35152a 0x247c0dc88a0805b 0xed655c88c682b3 0x11a424786e10a05) (w 0x1bc43c784d1005a 0x2f4c5cf86c90042 0xbb426188d6805b 0x410f8a2e88a7)) (q (w 0x16ac6a481e50b1e 0x126628783a70766 0x126445b8b611571 0x22d444988b10cfe) (w 0x134445588bd0752 0x2e7c43384fd00de 0x2d7a24cc02117a6 0x2ef42fa45558de2)))) (q (q (q (w 0x161e1808c350d9a 0x16761408dab1229 0x11a42ce888f0b0d 0xcc437880010aaa) (w 0x134401685830932 0x2e7c5e980210a02 0x10ac57d402d8a1e 0x12663bc84fd0663)) (q (w 0x9601281b9155d 0x82401280811091 0x79410f867513b2 0xecc1d3858f03be) (w 0x163c0ef82ed0a1e 0xcc427e83b3074e 0x226c1eb850311ae 0x17b424c801f0002))) (q (q (w 0x845cf802d0cee 0x2a52012c50f00de 0x2f4c27e8487086a 0x223c1eb845285db) (w 0x163c00f800103be 0xbb41d983a70ef2 0x8403785ed004a 0x143c0168677173e)) (q (w 0x13f42438622804b 0x63c00043318042 0x79400d82390fd6 0x15dc555401b8a1e) (w 0x2ae423481871012 0x163c0ef801b116e 0x19fc19883b3074e 0x22d444988b11096))))) (q (q (q (q (w 0x134445588bd0752 0x2e7c5e9802100de 0x6e012802d0cee 0x9400d83011afd) (w 0x2ae200dc0210a02 0xad406b402588d2 0x6c03884fd0ef2 0xb63648021173e)) (q (w 0x163c2f781ed01f1 0xbb41d983a70b16 0x198400085b31362 0x37e206bc50f1162) (w 0x97c06b825d0602 0x2e7c00d802d0572 0x6e280806f0042 0x352c409402197b2))) (q (q (w 0x8442a88fd030e 0x23f200dc01b0a02 0x65c4154021830e 0x35e453802d9162) (w 0x8ac2e087fb0f4d 0xe0c45840f98aba 0x976037818f9056 0x59212fccbd0ea5)) (q (w 0x2744c780510212 0x1bb410f8323014e 0xdc3e5800b00be 0x12340d0818b0fd6) (w 0x212c0ca81871012 0x97c45a81b90aba 0xb7400088b707a6 0x1a1444988ab0b06)))) (q (q (q (w 0x13e427d88b11176 0x974187806f1736 0x426287801b0d92 0x62c3f5877f0e89) (w 0x97418781091096 0x1bc458801b0d92 0x1b4c1608b768213 0x22c406b84fb090e)) (q (w 0x123c0c8880881af 0x18343ef882b152a 0x366212ec8b119de 0x35c12e830f057e) (w 0x6c0378109029a 0x35e2ae87fa80df 0x42641181930fcd 0x274a12ec39511c5))) (q (q (w 0x6e4115808101ae 0x35e486890f10ae 0x219442e81b901f1 0x97c06b818d0bce) (w 0x21b416e85830002 0x13ec5cd8c490e66 0x2804037830909f2 0x6287801b0e22)) (q (w 0x68401b87cb139d 0x2e6c4c58339091a 0xc2427d8001118e 0x600d871100de) (w 0x25a206bc4c31951 0x7c06b40f98612 0x1c44037800101f2 0x7c19c40d78036)))))) (q (q (q (q (q (w 0x406b88c712d2 0x6c03787110612 0x35e28782de8003 0x3e63db85811b29) (w 0x95c1818cf3064e 0x600d806f0002 0x74a0d0c4491335 0x1c4467a83b3090e)) (q (w 0x6c000860d00de 0x1cb42c08c7083a7 0x13e400983091b32 0x1bc00081d309f6) (w 0x2744c540018036 0x13fc1d98db08027 0x1be00d800100e2 0x141466180f91481))) (q (q (w 0x6c364806f0612 0x400d85170002 0x6e3f281088003 0x459a88671971) (w 0xb5c38687d080df 0x3e6287844080e3 0x12c2084c50f02f1 0x143c25741798a1e)) (q (w 0x97e28784ac83a7 0x111215cc50f0a55 0x143c22342dd8a1e 0xbb6287844285bf) (w 0xf0a198c50f0965 0x143c1e243838a1e 0xf0628783c0872b 0x2aca1e1c50f078d)))) (q (q (q (w 0x143c59c43c58a1e 0x1106287895a878f 0x19d2221c50f0f41 0x143c4de44458a1e) (w 0x114e28787d8888f 0x2d4224cc50f12f5 0x143c5e244ad8a1e 0x12c62878b30895f)) (q (w 0x75a259c50f17d1 0x143c57341d78a1e 0x14062878a0489ff 0x29b2281c50f18a9) (w 0x143c60545058a1e 0x15562878b008a57 0x1f4a2c3c50f171d 0x143c58b45ef8a1e))) (q (q (w 0x17d628787aa8be3 0x1e12311c50f19fd 0x143c5a046758a1e 0x1b262878d748d0f) (w 0x30c2366c50f1421 0x143c6db46e18a1e 0x1d1628789d68e1b 0x222a101c50f0405)) (q (w 0x143c2e547538a1e 0xd5628783548b97 0x1cd2330c50f0cc1 0x143c22c47358a1e) (w 0x1de62878a8288b3 0x274207dc50f01f5 0x143c03647858a1e 0xf7628783dc80db))))) (q (q (q (q (w 0xb72287cb3f0f25 0x1e5e3c8878f8ebe 0x1e8644c89411091 0x1f323bac77501f1) (w 0x6e451947ab89be 0x1f164e582de8f87 0x170a3e6c05f02cd 0x23aa2e1c395035e)) (q (w 0x2041ca47d38102 0x1f865cd816e8fb3 0x3fa3f2c18d10bd 0x28d207fc0050012) (w 0x81a059c41f0166 0x16b456547fb83aa 0x6c40db8c3c90cf 0x222e4ec820b0412))) (q (q (w 0x11c424c89a30571 0x1f4c084488f8d0a 0x217c06984990d4a 0xcaa3e9c6890242) (w 0x233c62f809d021a 0x1f4c49348938ff2 0x1e6a3e9c8cf047a 0x22343e9809d021a)) (q (w 0x5040a184ab1126 0x2074467805f00a2 0xaf408f47d38ff2 0x27c0b7893b1127) (w 0x321c0a74899819e 0x2c0c30f489b8936 0x51413182790866 0x1ebc08f889b120a)))) (q (q (q (w 0x55c031830b057a 0x741858899107e 0x1f4c005802301e6 0x1fe440e88cf017a) (w 0xaf43cd401d907e 0x12ac39388ea8c3f 0x1c9e41f8d2d190e 0x24bc47580810355)) (q (w 0x254447c872709ee 0x1df40b484690862 0x223449380cf0616 0x87c11b823d012e) (w 0x217c03182bd0c3e 0xc2c0b241ab907e 0x6ac3e9c0cf0e4f 0x1a9424c41ab907e))) (q (q (w 0x740d5488d8212 0x62c0c0881d0ff2 0x1f94467885f030e 0x45404b879a803b) (w 0x20fc15e87d3019e 0x217c0c581810ff2 0x6ae00e87e5119e 0x55c19180970229)) (q (w 0x2ae4475415b82b6 0x5bc2688a850e2e 0x46401b84690616 0x28b44938b03022a) (w 0xaf40ad80cf057a 0x62c0c087f9107e 0x6ac00e87e5119e 0x61c42f401d90be)))))))) (q (q (q (q (q (q (w 0x42200ec01d103a 0xebc57841ab8242 0x1c843e782308f37 0x1a04177844517a2) (w 0x1f964f084528fa7 0x24423fcc0091731 0x7e434f401d803a 0xe0e4b68382907f)) (q (w 0x35a2e5c5cb118d 0x42242fc64707e6 0x2be450047c58f8a 0xcdc16c489987ae) (w 0x163c29a81df0bee 0x21f446281270b16 0x298c31d882d13ba 0x9d4136831104ce))) (q (q (w 0x19dc339872f0b92 0x231c3dd83d71402 0x18ea093c89905d2 0x9d41368a631276) (w 0x226e6b08214866f 0x22641eb83371401 0x2286228851e866f 0xcdc1838127114d)) (q (w 0x1fca093c3d71132 0x36b400f823b0326 0x1a3441b868b121e 0x14d42c5419384da) (w 0x18ec43e81930002 0x19a44ee8b9b04da 0x1cbc1eb85cf0cd6 0x1a2c48786770b92)))) (q (q (q (w 0x186c50081270d1a 0x49e19b83d71402 0xf5c463868b1b69 0x16843dd4193824e) (w 0x49e1eb81270326 0x21820c9c61b1589 0x1a2c4634337995e 0x19e21ebc7bb121e)) (q (w 0x49e1eb85ab024e 0x104a1ebc2490515 0x61446344139972 0x19b22e7c3390b93) (w 0xfcc16f468b93ba 0x19244ea88aa8d1b 0x18ea397c72d11d6 0x22ac354866318e2))) (q (q (w 0x1cbc39688eb0c92 0x7c0c2880e8cc7 0x15f40f5867910a2 0x1924455872f0cc6) (w 0x198e460872d11d6 0x2142354c2451691 0x1b4c160880f030a 0x61646086630a6a)) (q (w 0xc1c31b85710d15 0x192447088ab0c36 0x6140a688eb0c8e 0xc1e51184ac830b) (w 0x1a1a331c4df17dd 0x1d7c16f44df89be 0x1cbe39884528d17 0x1cc613a82670bed))))) (q (q (q (q (w 0xb7a3ddc0810211 0x22661988109077e 0x32da451c3010efd 0x292454c9c304ae) (w 0x45a46ac0890062 0x29c05281570046 0x1a45d040238062 0x2376065816682af)) (q (w 0x2242470c0291385 0xafc19a489184da 0x125e00f8496866b 0x110244dc89b0431) (w 0x31420a48eb854e 0x32fa20ac42b097a 0x189c18b44bd871e 0x1c14074898d19be))) (q (q (w 0x1dac3da89c90ede 0x1f9432f431787e6 0x1dae5b288ca8c4f 0xd343b7c78f0931) (w 0xdc04b87e08f1f 0xbbc32286268fc3 0x19042ff85f08c4f 0x1f962998aa08be3)) (q (w 0x206c46688a3003d 0x61c0c687f7107a 0x1fde487818b0302 0x90a47cc387199d) (w 0x1826304821d010e 0x1112482c12708a5 0x77c2824911967e 0x12c612484b09243)))) (q (q (q (w 0x422493c22b040d 0x1ae656c81230d72 0xb7416f841d07fd 0xe0e1c185be9253) (w 0xf4c1c1808114e1 0x19cc52c83871156 0x22dc2ca821f0956 0x13dc1af8b930b42)) (q (w 0x19bc00e86490956 0xe0e58784ab09ee 0x12aa413c4f7104d 0x8c527473f8e7e) (w 0xd7c0c58a49030e 0x13241f389b7161e 0x13dc16d842d0866 0x19b42d083410956))) (q (q (w 0x13dc41383830e7e 0x8e00e86490956 0xd7c1c1c18d161d 0x8c219c64d133e) (w 0x10ca011c01d0c92 0x267a219c01d0c92 0x10cc33743838706 0x46a219c4ab09ee)) (q (w 0x46e2348b2701ea 0x22d2264c18d06bd 0xa44a5837f1902 0x56c08d877d0056) (w 0x5bc10f87e1136e 0x229c1918169076e 0x13dc16d8b0f0992 0x168445b85950956)))))) (q (q (q (q (w 0x19942fe801d0c92 0x9dc138892d0866 0x61c1af40238046 0x8e5878023149e) (w 0xd7c5878187149d 0x56e0c688a68237 0x12aa011c61b0045 0x19341c18023064a)) (q (w 0x8e1af801d0c92 0x2a2a16dc037023d 0xc9608a81190702 0x191c15e802109b1) (w 0xc0c1938ca3003a 0x191c5ec87170956 0x24ec5104021803a 0xe0e2d98c8c8703))) (q (q (w 0x216c48681871031 0x10ce19c88d6876f 0x12ae41086411039 0x1e6a264c34d0d19) (w 0x49c24c44d9874a 0x18ec21684188c8f 0xe4457846659326 0x1c5e65d88568d1b)) (q (w 0x1cfe15882ff1105 0x1e6e33b8b430001 0x2a042f984b5001d 0xcac11b80b0903b) (w 0x36ca15bc529056e 0x1b44425482784a6 0x94c6b1866c8da3 0x191448a8b0f0c2a)))) (q (q (q (w 0x1cfc458864b11fa 0x22c43228915061a 0x2cf459b42538e7e 0x12fe33b8731097e) (w 0x14d4148831306a1 0x20dc33b8857097e 0xa546698d9f0616 0x1eaa148c2b104ce)) (q (w 0x16342c581df070e 0x22843eb43138cee 0x245429a831286a3 0xeac33188fd106e) (w 0xa5414888fd06a2 0x9d448a883719a6 0x22c4186830b04ce 0xc9c39f82b104a6))) (w 0x2538562 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,133605495619799),(1,14794586003383372562438),(7,9003105606939157643476),(9,864787895008985224),(12,73148203431966121018425546),(13,10470162497),(14,1982578),(15,14966702233),(16,16242131067),(17,9335142494465130995835),(18,8006436429273401884751),(22,102265050898490),(28,12765709902292852490266),(45,837755299107913759),(54,614090803521227667738425557089),(55,69521425977625283500105928),(56,2535603294400293644624122555547674),(65,12886179992),(72,122407096840672632358789126),(80,19109680895795185690677187267669344262),(87,3813882065134531181969828853543102339344777250),(88,10470162529),(89,16617236416925606785221221818539524102),(92,990895282651816076),(93,138550948356126),(95,67103352950441142543343768),(99,8855301930078433845327),(106,139104060145757),(107,4722915972607826870298),(111,9187564034978500509849),(114,16309305533),(124,1540279456911474758),(125,4722915988551617937464),(127,117657945956491),(132,1288046537603203086),(141,133053390454907),(146,8043618171433854951451),(147,1572993),(151,12886179937),(155,465523393786755840861655188370248951742470),(156,11585406552635603378226),(157,8228216246805170692244),(165,119859250954395),(166,139104933011687),(171,653098920910135311),(172,8855473083357954695207),(173,864793389546553375),(188,12765696388745191309338),(193,9663930393),(194,9335174016364390080590),(199,12483526714),(201,139104932823256),(202,102258474082319),(204,10201727073),(206,1179713),(208,76473745663671322218782898),(213,1288114707659669518),(214,1819509227992186914),(221,1080925486374445071),(223,134705141104736),(224,10847144907794660253702),(231,864753257372328000),(233,12765696388745191374874),(235,1504253408134668358),(242,1085498366912733360),(243,1342104577746755594),(244,846779546028187787),(257,130845172359183),(264,100067437764751),(267,792729753094504590),(274,297135834935421602510680637464),(278,1139535515060101308),(279,1085473625686343825),(280,34714232176002165848896478907955065038720685539362),(281,864793391291850816),(287,72543223887199209354543244),(294,1378164162030886930),(297,8707867611622966419552),(301,6899906538516784431238),(302,12886179918),(303,12765696388745191374922),(304,8965964399368870273158),(313,9664471118),(320,138554572284001),(321,856757874586225719177231654943),(326,16912711804),(327,12953542809),(332,106113140916321),(341,105563586494560),(342,124259512213643),(347,869295345141776481),(348,12987084341976316444752),(355,9150666055327894224935),(357,139104530170013),(358,119859250683934),(365,7969898764532966391953),(366,1540279456911376406),(367,1540278906820018198),(370,136905506881689),(374,1540279456911474710),(381,138554706968699),(387,24764219514),(395,859166961513258265664530341919),(400,8523265060698026549423),(402,8154379716068944035988),(406,9335174029561080512725),(407,38690127697123120064577550),(408,12765696388194831515674),(410,136905507012801),(411,139104395132958),(412,12886147169),(413,14794739153262386675778),(420,1032515439619671655611281924127),(425,247614002861602096447494873094),(426,4722884429816101527578),(429,136905574211810),(431,133053390217246),(434,13208337187767570735142),(436,1278096),(437,2329668603827992449123508869601955137732755592923020853282),(440,16980123801),(445,136903225057464),(448,1085498366912831664),(449,124258371461295),(450,7969930299079226622057),(454,1486237360156401674),(458,1504246261309030414),(462,981890284366291008),(463,999920078253432971),(468,138553096355963),(469,16913465473),(474,58032940856013526850461760),(475,15436284006),(480,1504246261309063238),(481,1504245711217672206),(482,563016481593032760),(483,4722915952814201389078),(491,11437499272096353927190),(494,38690127778219802952859696),(495,2028478670243140771177216585777168),(497,102265051160634),(498,981863890114265119),(503,72846562326917117336223944),(509,7505328437694192634765444486185044),(510,8191327264457341984921),(511,12470512453668838203410),(515,136353804386393),(521,599232500440088166436014022856),(522,121510397894811),(537,1573016),(539,106115422879901),(544,4722915988552423243832),(545,309521886523477860438751641665),(546,28992077946),(547,28186771578),(553,27918336122),(554,1121530463808970968),(556,2596457951153937278609389737672783),(573,684613670324084766),(577,2434136767347830231678982132613144),(579,136903762043084),(584,136903761952921),(586,1278104),(587,8228225255655572308142),(588,28723642490),(593,586835264922934209310628372494),(594,8191327264454456033427),(595,614085362801592058547415859383),(597,1135040157205880856),(598,28455207034),(599,8296332496021207130562548075782162),(600,38690127751168515153149978),(601,235304079220827),(603,12618009843415447429145),(605,136128068501605072126751667825461470355474),(606,8191345281055344517277),(609,10201342017),(610,8597218688323234226386),(612,103367400792108542871592982),(614,981886983549706264),(617,76470351061902905220145289),(620,133054934393002),(623,8458366497383761163933457907425306),(625,139104396050640),(627,10469777473),(629,2028478672963555933725056765018140),(630,981886985562972214),(639,55497297287835200326191574136708972610),(640,227057742012475),(641,11437765008663691845682),(642,562985691509047338),(643,1819518574713471015),(644,563013731606028348),(645,100949106403997718168330257),(646,12987052816778924777545),(647,1616822506151526422),(648,7464236255727811446930857741647906),(649,57491443542417847953778846112267059206),(650,12765561280205473407007),(651,16980123831),(652,85772108308511),(653,1914087023150120998),(660,10470228065),(661,108505815185859775874834502),(663,23757373539),(664,23757471843),(668,133053390217294),(672,38689869442725882091987023),(678,8855473044873370263623),(682,12765561280206010277917),(684,1040455773166362759),(693,105565599309882),(700,9150670557826466250928),(703,9335052420824926757018),(705,1818799),(706,986394433817034909),(707,4722915985803577147474),(708,9298240007917234913482),(718,16913399937),(719,1085490119501545617),(724,131954281152609),(737,100953866267447237009530894),(739,139104530170044),(740,105559558971417),(741,1004408282301333551),(743,105563317067801),(744,562165413741641321675455296180960576946210),(745,134156727763137),(747,108203399281535828987011110),(753,106115489980568),(755,126456722931809),(758,12886425658),(759,4501550553319300980824),(760,4722929499351238410332),(762,4722915955013493080090),(768,8523395679932774531207),(771,36272091640008665385730114),(772,72544330691844183361372299),(773,133603280773274),(780,511805950012342414503419243233543486767170),(783,106114684526745),(785,12987052816778924785689),(787,4722929492202868973627),(794,1121530463943147702),(799,139104530301116),(803,28724166778),(807,4501514514075512143902),(808,1121515064739643422),(810,16912449601),(812,4237315833064344092731978464436526119039598658),(816,106115153797167),(817,73446966471088621746610205),(818,9187568539678109270162),(826,233104854622267),(830,16912490574),(835,8458366497383761163934009743867930),(837,1932092074401251350),(838,1090000865954447499),(839,14351864145614343323654),(840,111829881506892948957519927),(841,14499438098204019736582),(842,14647012050793696149510),(843,1747451633954258978),(844,282280554242609088729612304402),(845,14942159955973048975366),(846,15089733908562725388294),(847,1842027226129039394),(848,3449143),(849,31435871654542306642878486),(850,3514655),(851,3547451),(852,11437787517865735675935),(854,16443203738),(855,108202698242195238399959087),(857,6789108968389319221384),(858,138546720235550),(859,1139543212044009646),(860,309521884235784312638081777678),(861,119859250683982),(862,74961592138866218084008086),(863,1121530462063755417),(864,3547423),(866,864741160529649691),(867,3318049),(868,174245343079359018887799839951105105870879),(869,1787984030600593442),(870,63145469517485875874361892038716915792),(871,14499591248083033849922),(872,102264782725178),(873,1139547611231617208),(875,3285287),(876,14942313105852063088706),(877,1346631267118284834),(878,30224842789002536435335178),(880,4722915948415617941542),(881,3383599),(884,166029410197518),(886,316946806048744545341571121166),(888,1974494),(889,100949475365906288218857546),(890,113643491624268673533354039),(891,14315123807345938333762),(893,3383607),(894,34758831188952601950634006),(895,2548015),(898,3547447),(899,1071986468854382766),(902,237503102476379),(903,3416379),(904,1573020),(905,16175030487),(906,247607352920953899009513373724),(907,138553095594014),(909,3350845),(910,11806479192865622130736),(912,3547457),(913,999920078253867213),(914,13208332681419566997542),(915,869281050081263756),(916,3285347),(917,8523413698179507732623),(918,139104933011682),(919,4722915985803577016370),(920,16309174461),(921,16643981377),(922,38690127778219802952925240),(923,2908499),(924,316941969902775771846964092950),(926,38690127629586719383674911),(927,12953542839),(928,73752592536779443454320793),(930,38690127697123120131727374),(931,3514703),(934,2028466291749516060052333485178886),(935,3187027),(936,132504104444049),(937,4722915955013493014554),(939,12550750362),(940,2842967),(941,118207768879242),(943,3514711),(947,15503081502),(948,3416411),(949,886434588447054839993682411584),(950,3514715),(951,4722915970408535080982),(952,8191340768109532520602),(953,13577366650333038387277),(954,31435871780660690543067206),(956,16174817326),(957,16107044929),(958,972878685119127688),(959,106115489980561),(961,122408203798455938494070850),(962,74961887318280646809354337),(965,1071986468854644940),(966,16107700336),(967,38690127697141264691093526),(970,139104395927753),(971,1616840650576674838),(972,122105677195625108930363426),(973,133605629862103),(974,13577366650333038239821),(976,117659959230487),(978,64383048328715367900954771),(980,106113408417816),(983,1121508467938631816),(984,259997633756860199761533485080),(985,3416435),(986,3449203),(987,139104530219195),(989,10551893420373029634070),(990,33798608175557174692179405292448488310237485654050),(991,126455515504777),(993,31131869222130632009891854),(994,26297162157915291007500302),(997,7969961800084342595720),(998,8117274542246028517515),(1000,14020088512500852293692),(1001,170161456641856318416019719584051330768930),(1002,101167351931027),(1004,12322785372643577421855),(1005,133606502359242),(1006,73148535482366097423524041),(1007,121510666248348),(1008,626454485922778858027419312265),(1010,8966158073946942292106),(1012,864793943195304033),(1015,139104395796656),(1019,1080986518665691167),(1020,1071953480082743435),(1021,11142090152090762821673),(1023,1139547611231568057),(1038,9003105606939493245142),(1043,133602944950422),(1055,15089887045795543580706),(1071,4722884447410435317786),(1074,131947905556510),(1075,1121528813870252208),(1078,12214345782),(1083,139104597278905),(1084,93696068076206599713513494),(1086,121510599155912),(1087,139104932790456),(1088,139104395690160),(1090,981890284366291041),(1091,623994928593586458276249911501),(1092,1080983769819603056),(1093,71946493676244855658828510660783128590),(1094,4722915939068359655438),(1095,4501550542872531099728),(1096,16712007869),(1097,972883632652976264),(1099,12765561280206010277919),(1100,471007626116469870107112967513624864309270),(1101,8781686107067412504746),(1105,869297544165040273),(1108,8375664081012490641543),(1110,963872582959571002),(1113,15436611686),(1116,96768768483467),(1130,7674638264415126954119),(1133,1135009368933933121),(1134,8117274542246364078220),(1135,1697887849535553558),(1136,842269347720339591),(1141,38690127778221451213463577),(1144,1094495120471548102),(1145,12550643859),(1148,124256559382603),(1149,132506319544525),(1154,27918860410),(1160,4722915952264109932566),(1168,770184260119650354),(1171,11142342363015744405542),(1172,846853145309220564801958363154),(1177,1639378441399271468),(1178,12322934001327489499206),(1179,16644571256),(1180,196819561537571),(1181,14832836817),(1183,133606166577322),(1185,1117019159009239136),(1188,3449209),(1190,837722313356206107),(1191,133606233923782),(1192,119311441690777),(1193,599232500440088165882096926854),(1194,13872496542763753201752),(1196,1094495120403964043),(1199,316949223900487379383126261798),(1200,1292558934397468686),(1201,3481959),(1202,14899749047),(1203,38690090808156164995727385),(1204,133603280773295),(1205,119311240405195),(1209,11142297321521979711530),(1210,828762948495417479),(1211,12322888959833724805134),(1214,96718788444595699669467183),(1215,103366643654795),(1216,94012136865822),(1217,100949106358957323512569887),(1220,11437526296992653131814),(1221,1573008),(1222,12617969311018801094687),(1224,1040432681274704047),(1225,1089990971155439762),(1226,1071983720075436198),(1227,136905506832567),(1228,1121523864993988761),(1230,1139543212849643722),(1232,851266649557827614),(1233,3514721),(1234,3481935),(1235,93693927983656080322551830),(1236,13577348635934797389872),(1237,8117553798961654112390),(1238,120407060603014),(1239,111225344855148633803726895),(1242,12618090910408166268950),(1244,102814874558598),(1245,37480722217142522764345388),(1247,2028404386284037923462673126735878),(1248,3481903),(1249,842269348726972551),(1250,1094495120404332698),(1251,1292563332980850710),(1252,3449175),(1254,3383639),(1260,3547439),(1261,1040432131183337622),(1262,139103053766856),(1263,999917329071677587),(1264,3416445),(1265,9187451432340009681032),(1266,1116998272918749241),(1268,74962256325246109492125894),(1269,103366643826827),(1270,1071959527463968934),(1271,968374537145409671),(1273,133606502359210),(1274,3383631),(1275,1139547611231748312),(1277,9335146994218279608473),(1278,16644964481),(1279,38689869388676088554110990),(1281,2941271),(1283,15200693644017212915800),(1284,1425454),(1285,1044962120432017583),(1286,1040432130981970062),(1287,1134992872366907451),(1289,13208413754460270542886),(1290,8080597228530393317516),(1291,981870487116439579),(1292,13872496542762679066649),(1293,9150670558927857172656),(1294,1035930179346415643),(1295,126449676247070),(1297,3481969),(1298,9335142504912639361225),(1299,138553096110173),(1300,3383667),(1301,8486484158686758821927),(1302,132504104665233),(1304,12550873242),(1305,16624574905800796888285198),(1306,2028448957264014187361744988487686),(1307,16174817437),(1308,2028466290842674116885172300431366),(1309,1135043453391888414),(1310,121510666264714),(1313,8191327264458147020871),(1314,1035930174715650106),(1315,13208332681418425950255),(1317,130857051578507),(1318,837753101829955608),(1320,13651694121256531943474),(1321,12987070831177098764368),(1322,139104597450972),(1323,864757652734271518),(1325,8191340775256492564627),(1326,67103316034431699526033555),(1327,139102986403957),(1328,8191345281056015605907),(1329,16980476124),(1330,139104597278913),(1331,11585073225236054728730),(1333,14899003488),(1335,138548935098393),(1336,1818670),(1338,127243907148985244444270679),(1339,139104395952333),(1340,1612416766616289350),(1341,16174817455),(1342,1139544860908855483),(1343,13577871088677286715472),(1346,121510733349021),(1347,3449191),(1348,8191322758108935299207),(1349,121510599164104),(1350,1135039055748030576),(1351,130853293105227),(1352,111225640025577860217970735),(1353,16712007896),(1354,9187577558973267247304),(1355,1581232),(1356,9298240007917235052746),(1357,1135043453794582643),(1358,1135012667535925279),(1359,85768349671449),(1363,76473450493247045351481520),(1368,1139532766213939354),(1370,16980517084),(1372,4501514514075512143951),(1373,16175128798),(1374,12953510045),(1375,563003285842837578),(1376,123617277192009961460531234),(1377,134156727935186),(1379,8966117539901095993546),(1382,1085498363892015185),(1383,136355549880537),(1384,122408351372412926619615298),(1386,1139541562776838349),(1391,136905506963639),(1393,16309346514),(1396,73148203427459771806474379),(1397,2535600817311215543840439949131810),(1398,12322934001327489499150),(1399,1139547611231781084),(1400,133056746307754),(1401,16174817425),(1403,13577312604388730871887),(1406,61057026490673648194666635),(1407,100615582834826),(1409,139101174431901),(1410,16980345011),(1411,1139540462862344349),(1412,113652604392412726822567977),(1413,309519165997517732023195992098),(1414,1035947773545898086),(1415,133053390217312),(1416,986391685037965469),(1417,12282282134),(1420,1090003063702249584),(1421,9298194943326745714759),(1422,15052993570294320398402),(1423,139104932921527),(1424,6789090952341408063623),(1425,309521583996843522005056110626),(1426,139101174210713),(1429,136902151110809),(1430,9150679567226287751366),(1431,12953551001),(1433,12953452697),(1434,8486502191785355919560),(1437,999917878962176135),(1439,1950088878576943126),(1442,1117010367815032890),(1443,130857722789963),(1445,119857236893723),(1446,111228259463236327041671215),(1447,136905372786904),(1450,133605830647955),(1451,138546720129083),(1452,100949475365906288218857486),(1453,8523395679382683172999),(1454,1135009368933523471),(1457,106115489988761),(1458,13208413754460270772294),(1459,132504104411281),(1460,129757540073547),(1461,11142698173774585741350),(1462,8781668103664690380938),(1463,138548935098399),(1464,1892574),(1467,864793393237860410),(1468,74962256325246109491986630),(1469,999917328870269063),(1470,100617059221639),(1474,4612231017210728636476),(1475,27381350499),(1476,2332724719933924086383570313297926),(1477,1139531114798768285),(1478,12953550905),(1480,1035945574924869696),(1482,12953518237),(1485,139103053611165),(1486,9335137999664281501900),(1490,85222285721734),(1491,128108541304966),(1492,118757524684936),(1494,837769594638655542),(1498,123615100291544634567647238),(1499,1245328),(1501,119859653124186),(1503,74962293209700666021634215),(1505,16711688349),(1507,14315123796898765725730),(1508,9150666055327894225062),(1509,1071986468854669517),(1510,981890282084376666),(1512,27717009530),(1514,986384536198848651),(1515,103366643802266),(1516,14631305306),(1518,133606166700245),(1519,139104060407965),(1520,138551351017503),(1521,999920078253801619),(1522,133603280773290),(1523,73148203422957272563351750),(1525,16913006716),(1526,12214255641),(1531,132504104698001),(1532,1139543209829179537),(1534,1135039063466459306),(1535,63145794043468081268095189159235944493),(1537,9002839832431151603742),(1538,7627107077052457967525339046019156),(1540,103366643761299),(1542,16980123832),(1543,83569393909791),(1544,9335052420824927109274),(1545,1121528264047395016),(1547,8191327264457341853834),(1548,1071952929991278631),(1549,98416425255046),(1550,8486502191235264069766),(1551,133605831172311),(1552,102816082509963),(1553,1040432681274695830),(1555,7969822188495894134931),(1556,8781690629910171271334),(1557,1035928531287326854),(1558,9335151499467107565724),(1559,123315045737123898500644930),(1561,11437499272096421175334),(1568,1089992620221554834),(1569,1035927976296177703),(1572,1572942),(1573,7564011833272860573841),(1575,1121530463741853880),(1576,139104395681977),(1579,119856968769626),(1580,138546787393561),(1582,105557411618831),(1584,6715407572583371096198),(1585,103366643810479),(1587,8191340768108727459987),(1588,1135043461982863577),(1589,1094505566838505638),(1591,1094505566905884838),(1592,12550873258),(1594,995415378779332754),(1595,1134992874514653275),(1597,73450730043779953600913542),(1599,8892402627797902033067),(1600,127558852591782),(1601,12953542831),(1602,819711762869313590),(1603,12953542840),(1604,2028466291749516073564784185065478),(1607,8523413698176957669511),(1609,96217066512527),(1612,111830139842387969061904471),(1616,7969898747490334834833),(1619,113643749955257346237980728),(1625,139104597450940),(1626,132505379938449),(1629,1135026959375114270),(1630,133606166700233),(1631,8191345281055143190685),(1633,1094478076094898346),(1636,842274297670328455),(1637,8191349782456284315798),(1639,124258371362986),(1641,1040432681274720431),(1643,563016481593065532),(1646,511805451490984386646572047264784639655970),(1647,11437499272096421175318),(1650,1035927975088218151),(1651,1139543212849332400),(1652,101167352037523),(1653,981870484633411611),(1655,139104932995265),(1656,1139547611231748280),(1659,1071953480081825831),(1661,999917878962176023),(1666,1094502817254269129),(1668,11437373169657520111647),(1670,1040432681274515591),(1671,103366643630227),(1672,6442835983),(1675,11437247068317056942099),(1678,136901614035083),(1681,10847144907794660253719),(1682,123617129618052973334986786),(1688,16443252924),(1689,2007233),(1690,12766061180315008196639),(1691,6936682921528617214091),(1697,117570471193471488694116358),(1698,1121530463808970936),(1699,954875281457422473),(1700,16175055023),(1701,12953297049),(1702,1071953480082866215),(1703,1753174),(1705,136905506881729),(1707,8892402627796157391024),(1708,117570471175457090184601610),(1715,27381252195),(1716,1139547611231649980),(1717,13872496542763753201720),(1721,11437526291494759424041),(1727,16711688380),(1731,2028404385074706225933328278806538),(1732,122406174417886809864421391),(1733,11142099159290017587238),(1734,33798608175557174692179405292596062262827094966306),(1737,1121528264047132851),(1738,16980476089),(1740,9335174031207529119901),(1741,1121530463271854264),(1743,12685074598),(1745,108202661326189092844003375),(1750,9187577548526832779416),(1751,139104932790425),(1753,100617260572822),(1756,139102919286941),(1761,102816619372694),(1767,91276150149420264703877134),(1768,1135039059975954544),(1770,8117490716677812420753),(1774,918844285683703957),(1777,828748653367836808),(1781,1139531662541144217),(1784,133605092679833),(1785,972878685119127702),(1786,1121516716289138841)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2569185 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x244c4d48a230ce9 0x9d41908c4f121a 0xc9c48a890f043e 0x7fc28b87790656) (w 0x94c2ca873f1162 0x191449242538562 0x2af415b4291916a 0x191435c425384a6)) (q (w 0xac63308856852b 0x23f215bca9f1029 0x61c40f43138c96 0xd4613a83268643) (w 0x218a25fcaf3176d 0x14cc5aa45178cfe 0x1cfe06e82dc8d73 0x4840b3477988e6))) (q (q (w 0x1f5e2a785768f57 0xa4a441c47112a9 0x15742eb48a1849e 0x15fc38845d792aa) (w 0x24b61848b1091af 0x20b4426817d0fd9 0x63448a401b8036 0x24be28e8ac68fdb)) (q (w 0x298249ec5b118dd 0x40c2e749418a3a 0x20763cd881c8b9f 0x29da4a2c2b30fa9) (w 0x1a143c2494789e6 0x221e56a88869297 0x1e12038c64900e1 0x69436e4785824e)))) (q (q (q (w 0xf7634183dc8dbb 0x282059c3330165 0x1a2422c40a18666 0x116632186628667) (w 0x252a331c6450fa5 0x1a0c39a47d38c42 0x252e2d58b9c8e6b 0x189a2f8c67b0be1)) (q (w 0x10542fb46278d02 0x105618182e314fa 0x45a33dca571091 0xac2340c06312a2) (w 0x2af400f8661056e 0x8d2129c2531412 0x259211ac6cb0dde 0xc342e3425384a6))) (q (q (w 0x216c50f8a128563 0x171e429886110ba 0x1e3a1bbc3770fad 0x24ac47b891f0c8a) (w 0x19144584661916e 0x20443146cb922a 0xade29482b68ddf 0x22923ebc52910ad)) (q (w 0x245449888211432 0xa9c06c83c691ef 0x24ae42b88151226 0x53c0a5804b02dd) (w 0x52e495889c8097 0x215a495c051029d 0x1fdc42e45178a2e 0x255e0b587108fef))))) (q (q (q (q (w 0x1aca33dc67b10c1 0x6ec42e495b81e2 0x25761a488088377 0x25962fe82e90a11) (w 0x9bc68881ab02d1 0xc2c3bf83271412 0x60c41b843310ae 0x215c40a80d902f6)) (q (w 0x245432184990d4a 0x1c740f588b08307 0x24540348203043a 0xc1445841ab835e) (w 0x424090813102d2 0x1c4406788fd0356 0x6ae46388570512 0x9840b780310d01))) (q (q (w 0x33c00f879b060a 0x86404387e48407 0xb6410f81df1136 0x22c438e82ef0262) (w 0x111435388570406 0x7c0d580d3118e 0x1a9422386a10306 0x19dc3cd889d0932)) (q (w 0x190c5e8871f0e22 0x262c48a851d11fa 0x25a20d5c3ab13ca 0x11641f488b10e62) (w 0x289c41b8a1703a6 0x60c00f81ab1a96 0x1e6c44e84990eda 0x245432183ab10ae)))) (q (q (q (w 0x10ca0c1c51d11fa 0x60c6f881ab84a6 0xc4418687108307 0x60c30a866d04c3) (w 0x6840c941838f36 0x10ca0c9c79b160a 0x11246a9863b0582 0x6860c186110bee)) (q (w 0x1afc40a83270b91 0x18440d0826504ce 0x24c20c1c8570306 0x12fc14041a194ca) (w 0x19fc3cd81a10326 0x24c20c9c1830d0a 0x64a140c6110c2a 0xa040d08d53091e))) (q (q (w 0x60c3cd867f0d0a 0x112439883268327 0x2a5a0d0cd53057e 0x62c3fe8281846e) (w 0x218c62c8821003e 0x34cc0c1879b14ca 0xc86190886085b3 0x2a5c23c821f0a21)) (q (w 0x2fdc40d83d31572 0x190c26b880d1006 0xba417f895c8a23 0x2f4422987a30a22) (w 0xc840c388130c86 0x2172288cc0f176e 0x190c25f847f1572 0x214442a87171002)))))) (q (q (q (q (q (w 0x68432683210a22 0xb640c981830a3a 0x64e14083688307 0x60e0c1801f1a96) (w 0x68608a8451023d 0x17dc22484570239 0x6860d0827704d2 0x2a064c0f10191)) (q (w 0x60c38842779172 0x20ac17b88bc85b3 0x1ad442a42f7941e 0x12e02581688893) (w 0x95c134826704b2 0x11463cd82d90a3a 0x9c40318d470341 0x1cc42fb816f0c2e))) (q (q (w 0x10cc067898b08a2 0x6863cd82d90306 0x80c228c26d0095 0x68422b840f0276) (w 0xb644c58433019e 0x4ee3cd851d0306 0x133a0c1c34d01f1 0xda20d0c4cb1882)) (q (w 0x2c2a101cbb71a96 0x2a16cc47908fa 0x115e159894512ea 0x216a23fc54d11d1) (w 0x46a288c89f01d2 0x13cc531411b8922 0xbec010811b0b4a 0x8e01182fa8237)))) (q (q (q (w 0xe3c2d281f115e1 0x2bc455880570b06 0x841c782fb0b4a 0x742808b7683e3) (w 0x14e458c8af70f46 0x156c6598595161e 0x18dc1368d95057e 0x46c3398daf10fe)) (q (w 0x1c4208dc2fb0c36 0x37439c453984a6 0x1924467454d8ce6 0x2eb445245c9914e) (w 0x10c449d83ee8c2f 0xa4458d877487df 0x22440a685768c6f 0x1a062d98a08829b))) (q (q (w 0x53235ac1970739 0xcb2398c11b0de2 0x30b4218842b1586 0x1bc44ee8b9b0e62) (w 0xb7a196c11b0c1a 0xd3406e85431406 0x14b400086bb1a9e 0xb0439684ed099a)) (q (w 0x15c4586855b056a 0x46c3ff83e9065a 0x1ce63ef832c8e63 0x1e443af87a105bd) (w 0x20ea3bac34d0a86 0x1e46465890d032e 0x614396852d0eea 0xfa46a982b50582))))) (q (q (q (q (w 0x34142b887ff1a9e 0x46c4fb86d30ab6 0x31e06382b8830b 0x19cc4e687770556) (w 0x227c06e88188557 0x974155818305da 0xcd458f87ff07d2 0x36b437884d10236)) (q (w 0x124c245837f1a9e 0x18340c28469197a 0x61639c832d0236 0x27da12ec4931b5d) (w 0x61427b8d990e62 0x368c53842ab8236 0xd3416e875d12c6 0xad427686bb01ba))) (q (q (w 0x122c6a7800f0a5a 0x97426682ab08d2 0x13dc6cc8b71161a 0xcfc08d860d030a) (w 0x199c6ca400f865a 0xdfc369400f801e 0xcb40078cf1030b 0x1914404400f8236)) (q (w 0x36c05d42ab9042 0x36e3bb89cd05ba 0xcb608d86111b35 0x14b429985430521) (w 0x73e0e788cc8ae3 0x2c6c6a7848b11e1 0xea408d8345129e 0x1cc65ab88aa8ccf)))) (q (q (q (w 0x198239cc32d0c79 0x353c06e854d07a6 0x122c65e82ab0d96 0x19cc39c84690926) (w 0x199c37884d10236 0x19860078731065a 0x31c15580db1a9d 0x19cc23484930916)) (q (w 0x1344365863d04a6 0x1cc419686670de2 0x31e00786610c2e 0x82a06dc19711a5) (w 0xcb63c089d90dde 0xcb415c84691aa5 0x185c0dc832b043e 0x282414880db04a6))) (q (q (w 0x46c33985b30b62 0x19144218dd107a6 0xea42688a850cf2 0x1cc436586f1018e) (w 0x60405d40db801e 0x36c542882b065b 0x31c00783a90d96 0x198616182aa81b7)) (q (w 0x36c0cb819111a6 0xea454288430d96 0x2ea0cbc00f0c8a 0xb0c333c2ab030e) (w 0x19cc46d88d28ce7 0x65c06386450d96 0x198445340c7801e 0x36c05d818d030e))))))) (q (q (q (q (q (q (w 0x3e00780c70d96 0x1b2c0ad8d530235 0x61c15540c78176 0x2ec063849301b7) (w 0x2a1402d40c78d96 0xea405d86cb018e 0x1834299881c80b7 0x291408d800f00b6)) (q (w 0x46c007813b1a9e 0x33bc11d801a818f 0x33c45cd85770702 0xb042188493092e) (w 0x14cc09d86771b5e 0x3c02d860d103a 0xf4c45b401b8236 0x9b42768cb30a9a))) (q (q (w 0x13444588dad056a 0x16c306813b1a9e 0x133435d811b001e 0x202200dc0c70036) (w 0x22c4425818704ba 0x6e02d801b13ba 0x2f3202dc89b003d 0x2e6c12e837f066a)) (q (w 0x46c00d864b11fa 0x20d418686b4818f 0x183421880c7185a 0x6c32588fd0236) (w 0x56e13686d2818f 0x2f320cbc11b018e 0x32cc54a825d057e 0x23f406386d3032e)))) (q (q (q (w 0x2074299801b0c96 0x31e08d800f0c1a 0x36b20cbc7ff0da5 0x4ec0cb84910ffe) (w 0x31c25a84f30c1a 0x1b2a007c11b001e 0x65e00780c78cce 0x65c24884f50519)) (q (w 0x3c1d4801b0c8a 0x18ec16080da8037 0x3c36580bb0036 0x15c2007c11b0c22) (w 0x3a42998b1b0f2e 0x6e08d86170c6a 0xfa429685330c6d 0x156c00d899715be))) (q (q (w 0x46c30886390176 0x11a42478d4f0582 0x36e308835a8037 0x210a00dc01b018d) (w 0x36a0cbc82b0c8a 0xb9408d40db8a66 0x151200dc0c70036 0x6140a640c78a1e)) (q (w 0x35a42d0826d1122 0x46c007801b15de 0x26346428510801f 0x3e450f82ed01f2) (w 0x22ec32589068037 0x7b4304411b801e 0x6162d585cc829b 0x215c21983010a51))))) (q (q (q (q (w 0xd6e1d184ea84bb 0xa7c14287050889 0x270c4248021035e 0x2134122824f04ae) (w 0x4f4170800b024e 0x2f5c4bf8237028a 0xb140ff898118c6 0x9763eb825d1002)) (q (w 0x1c4411b82ff0651 0x2c4548bfc853f 0x25fc604823b05c2 0x7fc4c085b318c6) (w 0x149442b42e1858a 0xa7c18282e08863 0x2c470811485c3 0x7fc4c08c0918e2))) (q (q (w 0xc140f487e1058a 0xb841828c63019e 0x241212ec25d053e 0xfbc5a7429f93c2) (w 0xa5a170c56d0b5a 0x3dc15d84650a9e 0xd3407486a287df 0x4966758124899b)) (q (w 0x3432276c22b0b7d 0x9c443b44f38576 0x26d43ac85548a1f 0x2714000451187e6) (w 0x1c09d8c7a8a9b 0x2f1c6c586968a9f 0x1e41974555853a 0x38c68b456d83c6)))) (q (q (q (w 0x7740ea85448ae3 0x56e0ad8d688c13 0x4ec201848908c1 0x32f460b89948c2f) (w 0x16c4299813b06ae 0x16e33b805a8c6f 0x31aa330c7470785 0x2f2c4a546678b62)) (q (w 0x82339c5ab0b42 0x361a35ac51d0276 0x12c46b9828b03ea 0x1c14124813106aa) (w 0xbfc5f247318e1a 0x162c25185928e73 0xfcc18b88968947 0x190c26b888e862f))) (q (q (w 0x16bc5df821a8eb3 0xc1e18385c08437 0x23d2214c429022d 0x14dc47f891b1932) (w 0x250a3bac0210a7a 0x8ac18383dd0bce 0x1cce3bd8733024e 0x378a3bdc75f05d9)) (q (w 0x10bc21447818566 0xc4e18988b08853 0x1e5e40986431041 0x1e6e27084791571) (w 0xdaa3efc1c71791 0x2df2154c2a90c52 0x2ffc692436b81e6 0x2ae43cd8c2f1646)))))) (q (q (q (q (q (w 0x159c3e787a307a6 0x18a65e887c10c56 0x1ddc15c85b90be1 0x20aa3cdc64117a2) (w 0x20b434f8c8705e2 0x20e42dc865b1582 0x16e60ee829b104a 0x1a7e32d883f0b7d)) (q (w 0x159c61785b91646 0x209441c862b03ba 0x1e8c27085ff105e 0x1a0c5e887cf0f82) (w 0x349441441dd8c82 0x20b42cc85b984a6 0x30bc1548b090d3e 0x1f3c0ee847d0a42))) (q (q (w 0x20e45e887a30f82 0x1904341882f104a 0x20b20eec4e10bfe 0x20ac17b82f10b72) (w 0xbde32688251072 0xfea290c3c51081 0x329c22387b50a5e 0x1e1c3a78bd10f82)) (q (w 0x11c423e8ad10dee 0x138427281dd0a42 0x1a0c417883918ee 0x21042ff86410c9a) (w 0x2c8c31641dd906e 0xbe21fdc5ff0d06 0xfec15482f7058a 0x16642cb8b1d0e36)))) (q (q (q (w 0x335c2f887a30f9e 0x20bc412883917a2 0x1f0432085ff0d06 0x1a0c23c847d17a2) (w 0x77441b86411082 0x2f443cd8a068553 0x1a0c41b81dd0552 0x77642085ff0c82)) (q (w 0x244a154c13b0cf1 0xbde44e881512ce 0xbe60f585b317f9 0x8321fdc30117ed) (w 0x2e32035c1b700d6 0x11dc39f44e185d2 0x1486160827889cb 0x19e22dccaa714a9))) (q (q (w 0x38444c46838d6a 0x9944ed469f87ea 0x1c6e3aa89288def 0x7ac1278c7119a5) (w 0x1460288ba4849f 0x282c6a4845b01fd 0x163c12185c50566 0x71410a89db04a6)) (q (w 0x15404385b519a6 0x20a07fc00b141a 0x367c045809302ca 0x3fc00480ef016e) (w 0x714506821500a2 0x20e4ed82530b6a 0x7b400580ef0865 0x20e12989db0106))))) (q (q (q (q (w 0xad4468847701f5 0x202c46185c90ab6 0x3cc4f786671902 0x334c14d80830056) (w 0x714129812713b6 0x94c2e7402b849e 0xaa041c253109a 0x22e129887b04a2)) (q (w 0x234c14a81651059 0x32cc03480510092 0x7b40a6884d141a 0x2c133826901a6) (w 0x714045826b1626 0xac12288a70b6a 0x93c041880b06d6 0x422015c25310f6))) (q (q (w 0x54c3e840498262 0xbcc66b405182aa 0x18b418e85c08107 0xd54250872e8117) (w 0x19142ff824919ae 0x3fe333801c816f 0x11bc2938c890781 0x1d1c1a6878f05be)) (q (w 0x74a0a9c4990ebe 0x5e20aac523087a 0xe520e9c3c10a4a 0x97c51c807f069e) (w 0x11bc293846b0a46 0xb7c0558154849f 0x2ae1a68183049e 0x55626a83cb0571)))) (q (q (q (w 0x2052127c72d0039 0x165431342518986 0x207c677881a852b 0x19b215ac6850d12) (w 0x13dc1878b0304e2 0x944698880a86d7 0xf2e128880b0616 0x148c23c8b230d99)) (q (w 0x17fc1e2862d0a4e 0x2f443e787c10eee 0x200c5c6845b8cfe 0x2fdc40d8821101a) (w 0x202c1b584ab003a 0x174a23bc81504a2 0xf2c40f84770816 0x202c6bf82511016))) (q (q (w 0x944405830b04a2 0xf2e40a8529176e 0xad633f82b51041 0x1f6223bc5291029) (w 0x1d1c23480d31486 0x126455c888d07d2 0xad404083d301ae 0x202c40a880f1002)) (q (w 0xf2c409813104a2 0x2bcc40d44799002 0x1286128880b08f2 0x20841a4c3490039) (w 0x178c174830f06aa 0x192c22988010262 0x201c23b83cb1026 0x202c1298815056a)))))))) (q (q (q (q (q (q (q (w 0x19c226ac80504a2 0x34c4194881b14fe 0x1494410830f17ee 0x135425084d109ae) (w 0xad43258bd10f46 0x11dc1e58813102a 0x55a23bc2511016 0x82400585bf0066)) (q (w 0x4f42ca8b9b02ba 0x365453e897f03be 0x206c638821f1462 0xc9c1948d31100a) (w 0x14645db85e317ee 0x2052019c815056a 0xc0c6bf4157856a 0x240c39a890682bb))) (q (q (w 0x19e425c80211202 0x484268801d10be 0x27f453e857d082a 0x365463882651462) (w 0xc9c14d8c5104e2 0x57420383031a9e 0x185412b8414856b 0x243c2ae82f684af)) (q (w 0x27f44898c43121a 0x10566dc849485ef 0xca410f86e11411 0x27f420a8021058e) (w 0x314412b81df056a 0x31c42be8c830b02 0xc0c193815d1b2a 0x4da0aec303165e)))) (q (q (q (w 0x249212bc6e71392 0x1fca15ac90d0cfe 0x49a163c7fd0cfe 0x19fc452415782ae) (w 0xc0e0938253113a 0x105628b80810cf9 0x49a250c5fb0039 0x178425044b9861a)) (q (w 0x2b3226ac3e90a5a 0x82c4bb86af043e 0x1d744ec89a512c6 0x1dea28cc1b90ec2) (w 0x146416e45c587d2 0x169454545c9869a 0x18e4335866d06fe 0x49c15f830d0c36))) (q (q (w 0x8be1178bb686ff 0x173e484867f11f9 0xd4609382bf06a1 0x17222e9c2bf024d) (w 0x10562d5867d082a 0x17261a885d30c71 0x351415a84150605 0x49c67783510ba6)) (q (w 0x12fc093441588d2 0x12604080488bc3 0xd442e986bf0bc1 0x125a20ac4151a9e) (w 0x146224bc6f10276 0x19f40c182c700e6 0x16ac6a783f3145a 0x7423482b50606))))) (q (q (q (q (w 0x125c29a88fb0b9e 0x7fc2e485730682 0x33bc1a885d31a8a 0x36428b4073824e) (w 0xc0c03986bf02ae 0x49c67783510ba6 0x3740ab4073882a 0x1cc24384911a9e)) (q (w 0x49c6778303082a 0x1ce1a885d30c76 0x30320abc709055d 0x49c039859d0ba6) (w 0x12e46988cb280e7 0xad64fe83ab024e 0x16bc673407380e6 0x1cc50489fd0472))) (q (q (w 0xc0e2e982c7824e 0xc0c163837f10fd 0xcaa163c127061a 0x49c11c82b50ba6) (w 0xb1c2ce80731412 0x49e15f832a80e7 0x3ea15ac54f0039 0x159c1e885c1063a)) (q (w 0xb1e0398bd10f46 0x202a181c23b0b3d 0x2f0c294435184a2 0x6bc4d3810886ff) (w 0x77c10c821500d2 0x1c7442542198cee 0x25f21d5c84d10c6 0x1cc183441580e6)))) (q (q (q (w 0x69c0d18a32860f 0xbbc16b4487834a 0x4ac34f44978262 0x145e3b588cc8973) (w 0x244228cc08715f9 0x1cc2588249040a 0x153e4f9801c840b 0x21822b3c2bf190d)) (q (w 0x102c00e447b88f6 0x96612c801c8817 0x722b9c6110039 0x17cc00e459d8c2a) (w 0x17262fb801c8b3f 0x722e7c5f90039 0x1cc18f45338a66 0x10662ea8418863f))) (q (q (w 0x722e9c60d0039 0x1cc31745e18c26 0x17de03986308be7 0x18b22fcc0730c55) (w 0x100c00e45fb80e6 0x1026204801c8807 0x7220bc5d5082d 0x103c00e44118822)) (q (w 0x16fe03985be881f 0x197a2ddc0730b75 0x1cc2de460d80e6 0x1846039865a8b7b) (w 0x197215cc0730571 0x1754131461380e6 0x183e307801c84c7 0x14d22e0c0730b81)))))) (q (q (q (q (q (w 0x1cc1e345358baa 0x1856577801c878f 0x72315c0730e79 0x17545f3462d95c6) (w 0x18c64a7801c8c5f 0x110232dc07317a1 0x27ec00e444180e6 0x111603984448cbb)) (q (w 0x114a223c073088d 0x1cc24c445380e6 0x12b603984ac8933 0x12ca32fc0731809) (w 0x1f6c00e44b380e6 0x19ae2ea87dc8ccf 0x289200cc5d50031 0x1cc2a046718baa))) (q (q (w 0x140603985008a83 0x7233ecb2d0039 0x307c00e467f97ba 0x18d631a801c8d0b) (w 0x14aa30cc0730c31 0x1cc2c3452b80e6 0x1a26661801c8b0f 0x722fac0730be9)) (q (w 0x1cc4ff469f8f6e 0x1c762ea8af08d9b 0x72369c6d30039 0x1b22343c0730d0e) (w 0x24fc00e46c980e6 0x1b8603986e08e5b 0x1d12386c0730e19 0x1cc32c473d80e6)))) (q (q (q (w 0x1cfe03987528cb3 0x723a2c07312bd 0x1cc1aa40e581ca 0xbee2ea82fa86ab) (w 0x221a07dc07301f5 0x1754587474f8baa 0x1b6039806c8ea7 0xd7a3aec5d512a5)) (q (w 0x1754574435f8baa 0x6000801c8ec3 0x72197c073065d 0x182c00e476b925e) (w 0x35e03980d68c17 0x116600e807308b1 0x217a376c0730dd9 0x1754209479b80e6))) (q (q (w 0x1ede6a9801c8827 0x72258c0730961 0x1cc3c747db927a 0xcd619a801c8f1f) (w 0x1dba3eec0731119 0x1754634476f80e6 0x19962ea86648fc3 0x137e00e807309bd)) (q (w 0x1a3226cc5d509b1 0x17544c9468d8baa 0x862ea80208fcb 0x1cba255c5d50955) (w 0x17540d0472f80e6 0x7c62ea81f08343 0x722a6c54d0039 0xb2c00e42b18562))))) (q (q (q (q (w 0x1fce03988ea8597 0x720a5c0730295 0x1754011413b8276 0x1ffe4ac801c8047) (w 0x722b6c0730ad9 0x18dc00e42a98552 0x1ce639c801c8c6f 0x1dd235cc6b90039)) (q (w 0x1cc39845d58baa 0x56e0ad801c8e63 0x128a30bc6170039 0x1cc27644a380e6) (w 0x18a6039862889db 0x2da045c0730115 0x1cc0a940b780e6 0x1ce039815482a7))) (q (q (w 0x720aac63f0039 0x209c00e42e585ca 0x7606d801c8c7f 0x355a06dc3ef1331) (w 0x1dd62318361174e 0x53e05c814f02d5 0xf1a0b5c9c70211 0x1f408448058492)) (q (w 0x268c28685129017 0x2272286c4b30eda 0x20a4289c8490302 0x20e2748082903b) (w 0x19043e8835b0c21 0xa6c1e2435b8bfe 0x209e088809e904b 0x2252416cbed100d)))) (q (q (q (w 0x144c414886d164a 0x21b444a4513905a 0x20e615e83249053 0x20764148d4b1039) (w 0x167a414c2450b91 0x2074416483f87d2 0x15840d986ec903b 0xc0430541b3844e)) (q (w 0x217e66f88ac905b 0x21b66848c331095 0xae22cdc59b0c19 0x348c142487787b2) (w 0x80c4c54287850e 0xc4433881548407 0x13e465a84f70b42 0x20e20aac98b1736))) (q (q (w 0x1940658165017a 0x5541878bf9176e 0x29a05ec00909f6 0x8f465a8343006e) (w 0xc5e18b85c88ce3 0x304419815d1056 0x240038c1b01e2 0x20e2415ccef1082)) (q (w 0x13bc41a882b019a 0x13440338671086a 0xeb42bc482b8012 0x8f4677833d0b4e) (w 0x57418b818e8af3 0x20e460d80f11a9e 0x10d427788fd1226 0x19c40c080cd0856))))))) (q (q (q (q (q (q (w 0x1c26882b71056 0x241b4857900ce 0x1c44129851319de 0x14442e44317817a) (w 0x353c0ae818f08e2 0x21540698c1b01e2 0x10ac21a84ef1072 0x208c2948671019a)) (q (w 0x19c18b833710ae 0x2f438883690af2 0x19e26880070012 0x14a415e830d0645) (w 0x1c441b4823d10ae 0x2f459982b6817b 0x2f63888369047a 0x592066c23d1101))) (q (q (w 0xc5e032818f819e 0x2f418780cd176d 0x5560aa80bc819b 0xde4080862f0001) (w 0xaf43be8325006a 0xd0c11c801f019e 0x3345b1879504a6 0x19c1a18155061e)) (q (w 0x2f427d84f709f2 0x2f62388734806b 0xb3405e82bf10c1 0xa6c0008d4f02ba) (w 0x216c18784f7064e 0x80a066c85d0ece 0x55618788470efe 0x1c140dc8b8d1865)))) (q (q (q (w 0x193a192c021088a 0xd5c010862f08d2 0x20043118860866f 0x7c19382bf10ca) (w 0x1344192885b066e 0x196c3bb81ff0686 0x67a192c02110ba 0x1b1c04881df00d6)) (q (w 0x14bc2d887870b26 0x14b4422884f10b6 0x1ac055885080d7 0x1a4425b825f070e) (w 0xc946a7879b07e6 0x54418a84d11096 0x276442a884510b2 0x1db43af8747088a))) (q (q (w 0x8422387b50932 0x16042be8bc880d7 0x36540d7885b0123 0x77c6bf820712e6) (w 0xca4193821f18e2 0x55422289d900d6 0x144c01a80cd0042 0x13ec27b84f904a6)) (q (w 0x1604251406b861e 0x28f46ca808107a6 0x31c400f87f7101e 0xca41938b71043e) (w 0xc3c27b803512fe 0x16c40ff806b030e 0x16c451e8b6c8157 0x5561378326819b))))) (q (q (q (q (w 0x9020e5c2530395 0xca452581551a6e 0x203a066c5b1019a 0x14540db81559712) (w 0x200c40b8731112e 0x315c40f8809101a 0x7fc5b8801f06fe 0x144c01d84990eda)) (q (w 0x81e0c3802104a6 0x2022120c3751851 0x81a192c8130d22 0x2ac1a1836309a2) (w 0x13e427d84f700d6 0x1fc414d82da8157 0x2d12103c69119be 0x1fac141803713c6))) (q (q (w 0xc940658207115e 0xc1a103cd4f01d2 0xca440d83d3043e 0x155c00f880f0ab6) (w 0x90410383570cd6 0x62c0c3800b0396 0x5520e5c52d0042 0x1ed40e58515001a)) (q (w 0x35c382875f0eda 0x111424c84470156 0x178c1b181311412 0x20541878b9b1026) (w 0xd421982b70796 0x200c40b8a4d1012 0x1f72006c5b109a2 0x178c50480ab840a)))) (q (q (q (w 0x1d4c458830f0262 0x55627b843311fa 0x36540d780911885 0x31c438282891afe) (w 0x55419384450536 0x8401a80d9030e 0x178c504851309ee 0xadc2198253061e)) (q (w 0xcc00680cc8123 0x11144ec865b0f46 0xd427b80210a26 0x10cc18782530bc6) (w 0x11e2006c091056e 0x3429a85930cee 0x1454258838703be 0x1db401988090262))) (q (q (w 0x196c24c89d90f46 0x244409881b088a 0x13dc010803509a2 0xc3c2f18a090a26) (w 0x3615b843304a6 0x20241f9813101ad 0x1e840aa81871026 0x144c0068d4f02ba)) (q (w 0x13dc219802104a6 0x215a006c4d1056e 0x1f5c219800d00d6 0x60447e400d801a) (w 0xc343bf4091906a 0x6c4113820a819b 0x5560ba8d590d2e 0xb2417e81f90411)))))) (q (q (q (q (q (w 0x14bc28385e48397 0x72c16a81e1040b 0x6dc34d87870e32 0x4b40b981290372) (w 0x92405583c70516 0x1114353870513b2 0x72e32484470f6a 0x12c40f081e302a9)) (q (w 0x11144ec81cb02e2 0xdc438841cb8c92 0x10840c14207801a 0x9064e683d30ba2) (w 0x60a141c5fd1051 0x109c2c342b7883e 0xd2c2a142c987da 0x17c00542db86da))) (q (q (w 0xa1217ec8d50146 0x12c418c81df1832 0x1c3c22386a114ce 0x5a2192c24908a6) (w 0xb5219bc2e304d2 0xdb61248c3319ee 0x2a1b8cd450485 0x1da4229437583da)) (q (w 0x107e2e5802a87db 0x18ea213c67713d9 0x6fe2348473037e 0xc7e2228721063d) (w 0xd543cd86570e5d 0x11ce12483f30c82 0xd5223cc1f703cd 0x1c1422244a38262)))) (q (q (q (w 0x13c02c8166896f 0x1663458498809f 0x1722277c04f0e21 0x4025826704ea) (w 0x141e185804a89f3 0x141c02b83b30d19 0x25440a0814309f2 0x42c4a880610e4e)) (q (w 0x1407e8101089a 0x84c504406184a6 0x113620c80008427 0x1407e810d1729) (w 0x1407e889304a6 0x3f4067806104a6 0x2012030c253000a 0x13d422640fd8046))) (q (q (w 0x23ec010410d8682 0xc6435482e289f3 0x3ac16e450785d2 0x35c0bc8c890776) (w 0x1db43af8525079e 0x57416643bb8932 0x9740ce45118892 0x22fc6a5880c833b)) (q (w 0x5a212ec18d030e 0x2362289ca85027e 0x604417425d84ba 0x97642788d904ba) (w 0x81a297ca87088d 0xf4c2e0420789ee 0x96c0a3800a8af3 0x16220e1c1c3055a))))) (q (q (q (q (w 0x14cc2d88667075e 0x15c026816484b7 0x15f61828d0e809b 0x147a2c4c3050c15) (w 0xc1434445cb8276 0x182e0c389148ba3 0x195e255864f90c6 0x3d432b467181e2)) (q (w 0x8420686898016 0x1904344468b8c82 0x19c632086710d13 0x1a3623486b508c1) (w 0xd0c1c787710519 0x11a435a846506b2 0x84320868d0802 0x19c4346840d0016))) (q (q (w 0xc45d446718042 0x5f441087fd0d1b 0x1904234884302f6 0x8417d8863028a) (w 0x29bc255417b8c82 0x51c005817b01ea 0xbec0108671028a 0x5243ab41478c82)) (q (w 0xbec010814703de 0x7bc664800a828f 0x19041298be08293 0x1dd20bdc64110c6) (w 0x1d5c17d417d8702 0x1a4632087ec8ce3 0x19c40a286410519 0x1192338c02105f6)))) (q (q (q (w 0x10041a183590d12 0x2c35a80211676 0xd6633882fb03de 0x296c1ac89510cad) (w 0x190417d80210d6a 0x1a2c3008c1286b3 0x296c0058b3b067a 0x19c417d81ef0042)) (q (w 0x14d2200c3590d6a 0x8420088fb169e 0x1bbc106440186b2 0x12f442146578372) (w 0x268c15c819109a2 0x16c449286570dd6 0x2a3447783d30d06 0x123c48a84ab0de2))) (q (q (w 0x5ec45281470802 0x1ad40f58a0903be 0x19c417d86410042 0x175c546440186b2) (w 0x252429f853509f2 0x34943cf44f9950e 0x17040fd85d79266 0x195e47783d315ee)) (q (w 0x21d42ec82850c4a 0xe5c0bd88a5123a 0x1b9c37187a30d42 0x24541ac84011536) (w 0x16145b745d98c82 0xfa42f48863048a 0x176447b80f508ce 0x1bc45468b790a5a))))))))) (q (q (q (q (q (q (q (q (w 0x13e449285b106ba 0x296c005817b028e 0x7bc32080210d6a 0x2a6c1ac833d0ce2) (w 0x1b943d982fb0802 0x17da27cc6e71292 0x156c54689150cae 0x16c41ae85570de2)) (q (w 0x13e40d781b9124a 0x1b9c37189490f46 0x22940a3891d10ea 0x2c0f58a0902f6) (w 0x190401086b514b6 0xd641cb867103de 0x51e17d84011536 0xd742ab86f10af5))) (q (q (w 0x6bc0dc89250b62 0x7ac504817b114a 0x8435a8a5b0016 0xcf433881ef0c82) (w 0x5ee17d840106b2 0x5ec10686ef11dd 0x7ac50481df028e 0x51e33882fb0c82)) (q (w 0x51c469869110c5 0x62c48a41478c82 0x1a320bdc6410ffa 0x20844a8835981ea) (w 0x51c1c78641030e 0x190448a817b0042 0x20843ad8cca82f7 0x2c4a0840d0c16)))) (q (q (q (w 0xbec0f786b502f6 0x840a38671071e 0x51e32088630c82 0x21220bdc4050f49) (w 0x341298a3b1432 0x66c32d884d0f82 0x332a17dc8611002 0x19f21c7c4fd0856)) (q (w 0x18cc31a44019576 0x18c407f81c90802 0x14300835d0c6e 0xaa2002c5330276) (w 0x103c316413b8b62 0x1fc03c868e8393 0x19cc55a42a984ba 0xf40eb8a348803))) (q (q (w 0x28e4366825f0662 0x9741f9847508da 0x6a43928870807b 0x183c2e4425f8346) (w 0x13e62978544881f 0x1282297c50b0fcd 0x2c208859f04d6 0x19dc29987df055a)) (q (w 0xa41ae80fe8943 0x1d1c3234005800a 0x8dc46640298fb2 0xf2410f80a681ff) (w 0x17a617482d48bb3 0x4e610a81390645 0x6ee42e81bb0fb9 0x1a52300c25d0f05))))) (q (q (q (q (w 0x974001460b84ba 0x18c612e869a8007 0xcea319c25d0d39 0x97436c433b84ba) (w 0x18de12e86ce8c6b 0x1a4a32bc25d0d1d 0x974257467184ba 0x181e12e8606895f)) (q (w 0x13fa118c25d0461 0x97427544ff84ba 0x19ce12e8aea89d7 0x1862341c25d1769) (w 0x97466e461984ba 0x2be12e80ae8d13 0x1b22345c25d185d 0x9746c4468d84ba))) (q (q (w 0x1a4612e8d588d1f 0x350a349c25d137d 0x9744dd469584ba 0x196612e86588d37) (w 0x222a331c25d0cc5 0x9741ef469d84ba 0x120e12e848287bf 0x18a216cc25d05b1)) (q (w 0x97422d462984ba 0xd6e12e835a88b7 0x72a0aac25d02a9 0x97412041cb84ba) (w 0x110414183c68483 0xa0e129841e84bb 0x31d2030c00900c1 0x16d43ef441f889a)))) (q (q (q (w 0x5362d9814c889b 0x1aa645383551129 0x13cc61180ef06e9 0xdd600f82bb141a) (w 0xa344108d4b11a5 0x24544318187031a 0xd962b1836489e7 0x1dea2b1c0210cb5)) (q (w 0x1fcc1e384990bba 0x17ca2eec2a701ba 0x20fa363c2a110f2 0x1b264aa81830bfa) (w 0x10e16a804305ad 0x90e0f685190485 0xae41ea8af30fc5 0x2ae440d84991346))) (q (q (w 0x204c26b879706a2 0x8dc0cc42d79042 0x3fa0ccc351102a 0x19c55a40ff8476) (w 0x1b3e54e886280cf 0x123c57f82bb0231 0x1e6c49b881d1a9e 0x1a1a36cccd706aa)) (q (w 0x1b642fa8453048a 0x190c097833901a2 0x15ac00486cf09ae 0x1b66204840e8d0f) (w 0x1d646a780f10c2d 0xce412c86d9126e 0x5d41ca46d987a6 0x20744d286a119be)))))) (q (q (q (q (q (w 0x277c1418675088e 0x4641a283610536 0x3c4244840508c6 0x213436c879b1a9e) (w 0xcfc2b5868705de 0xf4c097833901a2 0x1c36784d70c86 0x24dc3ac8d4e8ceb)) (q (w 0x10ac12a85210192 0x2eec09e8169086a 0xce4068833f0a26 0xbbc3624435825e) (w 0x1b3c21a856b0cea 0xcfc17485131776 0xf4c097833901a2 0x12425d8038886b))) (q (q (w 0x1a943b687850056 0xf3c1dd8499103a 0x1c49b875908e2 0x232443486430152) (w 0x964207884d0262 0x353c28f879b0812 0x19c36784d70836 0x144c5dd884d0262)) (q (w 0x4bc19c80d1067e 0x12c467b82848153 0x8ec40e86a10492 0x277c00f8283088e) (w 0x4641b0829b0b5a 0x122420284630c2e 0x1c4c580a901e2 0x4c403386cf0c86)))) (q (q (q (w 0xcfc2898bbb109a 0x19e097833901a2 0x2a666785510429 0x324c09782fd0671) (w 0x187422a42159316 0x10e426885f084b3 0x72408c840504e2 0x16540f6875b0016)) (q (w 0x162c2c985590d9e 0x96449b80d1133a 0x16bc09783390912 0x152c63f80a88393) (w 0x16bc078840508c6 0x13463040a98912 0xc413682b30016 0x122406881170232))) (q (q (w 0x45c07a8276822f 0x8ec0e480a91926 0x2a64c58339025e 0x211433d83c5015d) (w 0x126431587470ebe 0xd3423886450eb2 0x262c65a8214822f 0x337c18c82d4825f)) (q (w 0x111c22286a10d4e 0x34c14541c98492 0x18dc3a583e084b3 0xbf6291879a84ef) (w 0xce61a686610931 0xeee40d847f09c9 0xf86268866f0e2d 0x308a1b7c36f0905))))) (q (q (q (q (w 0x168410d44098dee 0x103e09080d68437 0x10e62c784d11a69 0x11564628131114d) (w 0x22c2231c4d70be1 0xc9c09081311462 0x2824688830b0fba 0x1bf2272c857046e)) (q (w 0xba4458829b0262 0x139419484370656 0x2edc129881d01b2 0x215c2198495102a) (w 0x13961748354886f 0x1c140ef8d4d1865 0xd5418c84450962 0x7c42b86770262))) (q (q (w 0x23f421b8a97118e 0x148628e85cb0d6a 0x23f421b8c63003d 0x148445883050b96) (w 0x147435a8a970e22 0x7c45c84568a43 0x94c4c585cb086e 0x1ad429088fd113a)) (q (w 0xbbc32a45218a3a 0x12c01b85f51736 0x1e04098824504ce 0x22c44a28db3019e) (w 0x3dc463898b1b86 0x10dc42b82530a72 0x14742e586b511fa 0x53c2468b9a8a73)))) (q (q (q (w 0x24c04389151752 0x1c4419282ef012a 0x19dc1018237118e 0x148435a8437003e) (w 0x20741aa82e9058a 0x215c47e81310a72 0x337a2a8c51d0b96 0x1c142a880d30632)) (q (w 0x14e440e844506aa 0x7c1018237118e 0x14842e586b5086e 0x215c28e88fd0262) (w 0x113c107802e8a73 0xc408a8ba918e2 0x7a43ad80cf0112 0x1c4429c88b1060a))) (q (q (w 0x148400f8203046e 0x172c35a88fd086e 0x15f400540898a3a 0x7a404489b90aa3) (w 0x1c4429c88b1060a 0x7c2908203046e 0x14742e588fd086e 0x1fa417140898d6a)) (q (w 0x224003828f04aa 0x18c107801285c7 0x31c42278951005e 0x3d401881151752) (w 0x324c388800b019e 0xb8c00f8203051e 0x7a41478710805f 0xa62017c01f005e))))))) (q (q (q (q (q (q (w 0x7a61948115846e 0x46414d8d950755 0x11a41ac800b01e2 0x16fc2ca83e11572) (w 0x147432d871f0f46 0x33c10f802f0d6a 0x8ec2d483d30e22 0x7c0f48c491316)) (q (w 0x9408c420f8112 0xc9442480f70566 0x12c0b284d10242 0x83c004805f010e) (w 0x14742e58677109a 0x33c017856b0d6a 0x262c11d85a90e22 0x22400f81e91892))) (q (q (w 0x13421c804a804b 0x354279404d8012 0x77c5a380390a2a 0x13422b881d0962) (w 0x1e8c3b685bf0b2a 0x94098865b0932 0x8ec2d480cf07a6 0x1ad42e58677043e)) (q (w 0x1c44624851d1776 0x7c0f4856b1316 0x462012c02f0112 0x13cc031850f12a2) (w 0xbc26884d7029e 0x33c4c5851d1776 0x7c0f4875b0e22 0x1d041a140398112)))) (q (q (q (w 0x254408c8ca104e2 0x5a4031804d818a 0xbc28e814f0096 0x1d6c38880cf1316) (w 0x356044801f03d2 0x15ac21a80670b51 0x79422d85a880cf 0x13cc03880670686)) (q (w 0xa6c1608b9b126e 0xd6408c8ca10016 0x262c62486b50cee 0x4c438880cf004a) (w 0x9243ad88691776 0x14742e58457103a 0xbc00f81e90ad6 0x2240c680d50072))) (q (q (w 0xe0455c85a880cf 0xe406a806708d2 0x7a462486b50cee 0xe60128089003e) (w 0x101407880a902f9 0x7941ac84fd0016 0x262c33b80350702 0x22400f81e9004a)) (q (w 0xeaa033c51d147a 0xa6c5cd836d0636 0x2c07881191942 0x1c7c38286a706b2) (w 0x2ae432d844508d2 0x19dc26880670b52 0x15ac4c58c490d6a 0x1c440678025005e))))) (q (q (q (q (w 0x207404481e9109a 0x172c01c801f08ae 0x3c402640398a3a 0x53c025816900c6) (w 0xbc28e80cf0072 0x7c0f4898b0e22 0xdc6ee402f8112 0x4c0b28957075a)) (q (w 0x17c04387f9042a 0x262c012802f0012 0x22433b81e90e22 0x335c49b4025803e) (w 0xe611d812e805f 0x13626b83110d9d 0x19e00f8115152d 0x1afc2798b85126d))) (q (q (w 0xba413a831104da 0x9403387111776 0x9628e85cb0112 0xc3c40480b709e5) (w 0x172c2f188a305d2 0x2edc28e8c57092a 0xdfc1908253103a 0x19e04480250866)) (q (w 0xba418084a31011 0x77c54785be8153 0x206c10483d315da 0x2a41948bf7043e) (w 0x1e8c0338a090102 0x12cc32d89d90e8e 0x125435a86770e1a 0x94c40e8bb718ae)))) (q (q (q (w 0x203c219851d0b96 0x19e0128089030e 0x17f451d89a10cd9 0xa9c3f983c505f6) (w 0xc84033880108f6 0xdfc2618253103a 0x2240128433092a 0x9628e85cb0d6a)) (q (w 0xcda033ca5f0fe5 0x19c0108023028a 0xf1432789a1001a 0x14a40c38315004a) (w 0x36129881d054e 0x34294806b0595 0x19e0c3832108f6 0x1124035c1451059))) (q (q (w 0x19fc1db40898176 0x2fc06985030d7a 0x102c2e4825d048a 0x1114382881d004a) (w 0x188c5fb88648153 0x1ddc2fe80a90e2e 0x19c044865b0fe6 0xa9c2948bb70bc6)) (q (w 0x61c190847b001a 0x14a41858253103a 0x30cc082828a801b 0x2a638280678492) (w 0x9241aa84e1078d 0x35616280fc817f 0x552006c37f0019 0x111425889d903c6)))))) (q (q (q (q (q (w 0x416129881d0156 0x45615f830b045d 0x72c08282f106a9 0x416129881d062a) (w 0x412097c281176d 0x159c404814f8262 0x45440d812f1412 0x204c40188170042)) (q (w 0x15da08ac1511002 0x8bc097c48b003a 0xafc18583350f6e 0x341e58529022a) (w 0x255421080d6822b 0xf6400a835302e6 0xd94293852507a6 0x15741ee85470e7a))) (q (q (w 0x2a1c32d87c10372 0x16543334015888e 0xf4c57685bf070e 0x5440c880f0102) (w 0x196c24c87a30e8e 0x87c40988170876 0x206c19182371412 0x207440f830b045e)) (q (w 0x4541e5880104a6 0x560068529176e 0xf2c00a8b030f2d 0xb2a00ac529001a) (w 0x341e587970002 0x428741558a52 0x5f600a800d0796 0x17220f2c02508ed)))) (q (q (q (w 0x103a0f4c27104ca 0x9bc0f4816907d2 0x55400a85290002 0x204c0be882109ae) (w 0x202200ac00d0796 0x9400a830108ee 0x565db8529001a 0x4c412484d700e1)) (q (w 0xc0418788091042 0x7945db407185d2 0x166438a4155801a 0x116c66b8463054a) (w 0xc54581882109ae 0x206c0a88803102e 0x14a44008071045e 0x28240a78253103a))) (q (q (w 0xc8c11782371036 0x5445db8803102e 0x2074294880100e2 0xcc410414f84a6) (w 0x111422d87a313b2 0x1b441fd881b0cb6 0x1c40a7829b02aa 0x45440f80150042)) (q (w 0x20745db85291002 0xf2c409880304a6 0x9433c400d801a 0x34443ee40158b66) (w 0x310c59f84448067 0x1dac116868480e3 0x1b2c189830f09ee 0x310c1448705088a))))) (q (q (q (q (w 0x9416280d50fb6 0x9a44f5411584a6 0x53e185805f02ca 0x15ea0aac9b90aa2) (w 0xd746408acf0cd6 0x1c1414481af1886 0x5f601288fd0e1a 0x91458181470295)) (q (w 0x5f42c281451462 0xa9c42b80d904a6 0xa220a3c8151226 0x243462189730dfe) (w 0x51c39c81df000a 0x159c48982a702aa 0x215c06c821f04a6 0x1640a8a09047a))) (q (q (w 0x94c2ba81cd0229 0x1a5a08ac8b11412 0x414346869503c2 0x207418a81cb0492) (w 0x4bc19a410584a6 0x6dc054412f8f6e 0x3c0978105088a 0x207415382a31226)) (q (w 0x242c437881504a6 0x54504890f10ae 0x452054c00d1162 0x2a406a812f0276) (w 0x215c06c80051162 0x940a88a97047a 0x3440a8253103a 0x165db8495002a)))) (q (q (q (w 0x3642181dd1079 0x5605581950fb9 0x215c458889711f9 0x1a443ee40a98572) (w 0x41630f800481b3 0x2c8208ac48d1941 0x5040a7412f81ea 0xaf4067812f0016)) (q (w 0x20a3c8f3000a 0x13ec06182790fc2 0x254428980b902ca 0x46401b8097091e) (w 0x25e06780f112b6 0x413187e104f1 0x123c24681431736 0x17c08c816502de))) (q (q (w 0x4bc04b800b00c2 0x51c12982bd019e 0x1861858105000a 0x102c2fe82670b91) (w 0x11643e788550c26 0x1204bc2e90cb6 0xd2404840b996ce 0x342e484530816)) (q (w 0x246146818107c6 0x21842748083012d 0x25e42b88231096 0x137c2e4840b11f9) (w 0x22c4091845306aa 0x207404b8091106e 0x1afc14682e904a6 0xaf4186827504ce)))))))) (q (q (q (q (q (q (w 0xc9c03080b9000a 0x1b2a048c005057a 0x2446068197065a 0x321c00282bd00c2) (w 0x362030c005057a 0x6c40db86970d2a 0x82410581e303c2 0x12048c44513b2)) (q (w 0x1603083691a96 0x29aa030c02516e1 0x25e012881d0e7a 0xe00186b101d9) (w 0x29605283b10139 0x2e601281f10275 0x10ca06cc0cf1429 0xd644c540ed800a))) (q (q (w 0x5ba082c00501da 0x18c067812f04da 0x4144c5871112a2 0x4ec459412f800a) (w 0x2dec086812e828f 0xc404f8007004a 0x262c388895100c6 0x142198105000a)) (q (w 0x4be002898a821b 0x1409780310865 0x19a426383a8825f 0x22cc10f855d060e) (w 0x9c1ae844b014a 0x24dc49d812f0792 0x25441d7896b091e 0x4142448cb50f1a)))) (q (q (q (w 0x14086898b0866 0x2a242194027804a 0x231a052c025000a 0x1cd4183812f863a) (w 0xea20a5c55d0666 0x13cc0a581f10816 0x24dc4a884690792 0x32d43c68c49091e)) (q (w 0x262c21981050912 0x53e0128005021a 0x22cc24484190275 0x24ec1d78669029e) (w 0x9c0528007021a 0x14219810512a2 0x14b42d889e882ab 0x5543b585ff0b0e))) (q (q (w 0x13cc0a788b30172 0x9c05283e90cd2 0x25ac24789371276 0x122465a8951075e) (w 0x4344c58433020a 0x22141894027800a 0x9e13a8026814b 0xf240a5825b1165)) (q (w 0x1e34247893708d2 0x25ac4c58c49196a 0x13cc08681050912 0x1c4401384330612) (w 0x1f945ad40b9800a 0x190c0a580b91166 0x32fc18484f317b2 0x1c441e48007004e))))) (q (q (q (q (w 0x24dc49d846901ea 0x1e34624896b091e 0x10cc0828489196a 0x94002810d1316) (w 0x2e6067816e804f 0x24ec4a883b1004e 0x4342198711020a 0x1c444d58027800a)) (q (w 0x24450440f5800a 0x77c07e8519063a 0x17d4282817302e2 0x215c46382ef0492) (w 0x1c44012886f1216 0x416002898b0bda 0x22cc2b783571901 0x1a410f82110e7a))) (q (q (w 0xe404f80a71412 0x9c005805f196a 0x262c21980370e22 0xe1201cc27b000a) (w 0x87c1ca85c1068a 0x29e04f80a700d2 0x82c45981af1901 0x11144ec80050e7a)) (q (w 0x11941008258821b 0x213443488c90d1a 0x1720a7c0250456 0x4340348c5d1242) (w 0x262c388805f029e 0x1762228705000a 0x77c16a82e9031d 0xdcc02e8a090a32)))) (q (q (q (w 0x16a41e980a706fa 0x1e8c3a386a70072 0x4142808499088a 0x2c02f85ed0492) (w 0x10cc01b8711004e 0xe60028c491316 0xe440e80f70f01 0xdc27a895109e2)) (q (w 0x15344c58433150a 0x9c005814301ea 0x328201cc0050e22 0x3c40658a8512a2) (w 0x3d427a803900bb 0x144c587110866 0x4fc46b84f28073 0x143888025081a))) (q (q (w 0x2fac27b84ca81eb 0xe407a800b0286 0x143888027004a 0x41606787cc8073) (w 0x5a202ec4f500b9 0x1034064805d04ce 0x9c1c9800b0196 0x144c587110866)) (q (w 0x143888039135a 0x17641054039804e 0x11143a389d9072a 0x2d2c1aa405d8932) (w 0xd5418c80d48193 0xec446e8418821b 0x134a09fc341075a 0x4ea0a7c7cb018a)))))) (q (q (q (q (q (w 0x10cc2478937016e 0x4fc0628418816f 0x9c0308360827f 0x94233406186e6) (w 0xbbc00280b682ab 0x1e340a58146816f 0x123c49b846917d6 0x4fc5ef80050866)) (q (w 0x24ec38883c902aa 0xebc244898b196a 0x4fe002843312a2 0x24ac18f821f0025) (w 0x12c0b382a105d2 0x3dc078810b103a 0x1c4401c813f021e 0x123c49b80611892))) (q (q (w 0x10cc4a883b11276 0x100c22e413f800a 0x941fe4147804a 0x10ac3d5810c8297) (w 0x94232845d01a6 0x32d40a3c0d1028e 0x17c219814b103a 0x556002898b0e22)) (q (w 0xc7c20a821f0425 0x59c174892b00ae 0x33c32d871f0096 0x1c4402f84330f1a) (w 0xa8414481af1316 0x1c1440e80d3126e 0x34743be417d888a 0x153c0e8409b8136)))) (q (q (q (w 0x59c1d78057042e 0x27401b810707ce 0x17c21980870136 0xdba04dc98b0e22) (w 0xc1c0548597084a 0x1c5c4d785090456 0x12442c885710ba 0x2fac177809b1412)) (q (w 0x1db40be862102b6 0x12643bb87a30d4a 0x2f641e4843b0cb6 0x10cc0a581031892) (w 0x17b4013800b02aa 0x18bc1f4846501a6 0x1409f845d083e 0x27601c8061004a))) (q (q (w 0x272054c0570e59 0x9c005805f028e 0x20742f6898b0e22 0x10cc030813f0296) (w 0x3c4232409d800a 0x94030813f013a 0x59a030c0050866 0x2641a183ad094a)) (q (w 0x3c401287cb1942 0xa401540998196 0xd141b086b90d52 0x115462483c9004e) (w 0x1234030884d0072 0x24ec0b782e902ce 0x10cc06589510762 0x31423380050e22))))) (q (q (q (w 0x254449d83b102ce 0x9407880cb0132 0x144c587110866 0xba4067804a8057) (w 0x943f284a70d52 0x213401c84550e22 0x14219848f091a 0xf742a788b28133)) (q (w 0x24ac02b8013043e 0x10cc02589570222 0x4e4c5871100be 0x1a940f9880b0d25) (w 0x1cfc18381db04fe 0x1cd440e84990bea 0x24dc459806d0aba 0x26400982e90cfa))) (q (q (w 0x231c2f683c9004a 0x213401c84551192 0x31240308cb5119a 0x9c015800b0076) (w 0x24ec24684691316 0x25441d7848f126e 0x1362009c0050866 0x199c0148a0903da)) (q (w 0xebc009834506c2 0xf24246896b12a2 0x1844268c490866 0x14013802b0016) (w 0x27 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,121510666362994),(1,212935963733464875089856118790),(2,1761473),(6,9298276037809067155484),(7,16711630971),(9,8006855318472089878650),(10,460550571094658569225608839190),(12,67103500542410331765948531),(13,12618608874393092939858),(14,16711999602),(15,14966702233),(16,14630740083),(17,999901382394732659),(18,1827031),(19,1761415),(20,58032940707387591113433119),(21,7933054829727558295674),(22,102265050898490),(23,9150449820415587745852),(25,4501437925389962002454),(26,16980517085),(28,120410953171066),(30,258938448263633569249675328956752809397218535773716486),(33,11585104750433446281227),(36,86441553765684210439544854),(37,66498963705999737037684882),(38,7084400990952213946459),(39,990903528989032587),(40,14020088512500851777563),(44,549486988798509078),(45,8486506676690668044441),(46,2941296056848471346223556885528590),(48,968388831333007425),(51,11437499272096353927193),(53,986394433816862834),(54,74962256289212361784475745),(55,69521425977625283500105928),(56,569507428697505321870330028054),(57,12986944727089064566861),(65,4612231017210728374301),(68,9298028294197614624798),(69,931042135182645058132087799873),(72,2474701577487046065139055778324494),(75,64986477968621082736189454),(77,2776769484847458084122668606267635164708388978),(80,2332724718724998253256490438705158),(82,119859653853307),(83,500951143757960956654757307846507830575183),(84,1040442575000002674),(85,302092128379910232181995421718),(87,465561775529117575924051373723523234783266),(88,10470162529),(89,2028471242300489109506482273075206),(91,571993890308222732316793331767),(92,990895282651865228),(93,138550948356126),(94,36876702119275416791998520),(95,58335172319906239241994262),(99,31435871780642546117820438),(100,8043483040905179914295),(102,139101174358161),(106,67101175784197460494573590),(107,549489738181656602),(108,8080597228530393358476),(109,616563963221529386191005606041),(111,9187564034978500509849),(114,15168151666),(118,1761432),(122,120410952851580),(124,1540279456911474758),(125,549505681972723768),(126,549701598286116507853133373462),(127,797233351043711040),(130,8117274542246364061835),(132,1288046537603203086),(134,549692832024172619618578546710),(138,7933005259342915731601),(139,22655416497914388932282650057513544347199706980407),(141,119859250684024),(146,981886983817388059),(147,16711688368),(151,105559559184433),(155,465523393786755840861655188370248951742470),(156,52177026525944089354936520763112906802),(157,15503908978),(164,6899911046515599401106),(165,972895730301067417),(166,1080969475430596747),(167,626462949805711906612805001361),(169,20272816271526470849737711989179990022),(171,14757935726111123374104),(172,8855473083357954695207),(174,139102583791803),(181,16624574865262352122691598),(188,12765696388745191309338),(189,64987621918987124745617555),(193,12618036865563303231567),(194,1085497268139327664),(201,12953444508),(204,97318524354584),(206,102816081780766),(208,67103463626397585247453299),(213,1499288),(214,1819509227992186914),(217,4169428075403597389838),(221,8854986656110929461270),(223,75263860347625535506669593),(224,10847144907794660253702),(225,8338914712451731021991),(228,36876480542149558088843286),(229,168799163937384778608992708832252615974940),(231,1080969470195408960),(233,7018540703685537177176872808136730),(235,1504253408134668358),(243,1342104577746755594),(257,144),(258,67133519155190026994457133300167573543),(259,139103053766771),(268,51513386157986591166732587204241252374),(269,76473708761153982560592014),(274,297135834935421602510680637464),(280,4237577169922139385851620960443733525167308834),(281,864793391291850816),(282,277328794306819489315275685904),(287,72543223887199209354543244),(288,562165912425303196434723922727003249827874),(289,594272276695220028381219471499),(294,1378164162030886930),(295,139104932872306),(296,10201079832),(297,1581239),(299,412439344547089440561368749610893110755334),(302,519971693201983486224962609174),(303,1612415116274950179),(304,2072765),(313,9664471118),(315,277328795487568756363026300944),(320,12953444497),(321,127008559784000),(323,767611684168065468537604784168),(328,1135033562417815654),(330,1067421837338091579),(335,25570050170),(340,14351922699557398528015),(341,1135009370880303128),(342,124259512213643),(344,139102986444914),(346,1035946121862733938),(347,103366958025213128301256783),(348,1585320401323098192),(355,36876702119267169246715969),(356,4501523521824589799509),(357,139102986150002),(358,119859250683934),(363,76170370100738250951483416),(364,309521583996843517607344930850),(365,13208332681419567013961),(366,1540279456911376406),(367,1540278906820018198),(368,1121528813870358728),(370,136903694426226),(374,1540279456911474710),(379,614090803521047506708350033967),(380,1135039062660833455),(382,4243188036150804275226),(385,1085490119501537425),(387,549501283926147120),(395,61662153483267616862765194),(399,549474892694093872),(400,136349643374689),(407,4501469454986473979918),(408,12765696388194831515674),(409,309521886523464344141573062735),(411,990895284665163930),(412,4501469472580807770126),(413,1805998431794724936),(424,12886147096),(426,517946946456313882),(429,517249969361716922252418954640481151582236),(431,102262836715550),(436,1278096),(437,139102919336093),(440,75264635322555715774980240),(442,9187519002829107961998),(443,131957033328807),(445,136903225057464),(447,136902150914145),(449,124258371461295),(454,1486237360156401674),(455,76170517985505743893790870),(462,981890284366291008),(463,999920078253432971),(474,58032940856013526850461760),(475,15436284006),(477,846823530906563873359207784503),(480,1504246261309063238),(481,1504245711217672206),(482,563016481593032760),(483,549469944556175382),(491,11437499272096353927190),(495,247617025176164644919093821456),(497,102265051160634),(498,981863890114265119),(502,2842746),(503,616564568016507608981965299865),(511,12470512453668838203410),(512,139104396001498),(513,118211795902578),(515,136353804386393),(516,127005875363990),(520,120410684416114),(521,569519521498016848592064020595),(522,11806425149670160793647),(523,963886882650996851),(524,981901281160478835),(527,995415378645115026),(531,1004405533053411494),(532,959382729375531144),(536,6241787934),(537,1573016),(544,549505682778030136),(545,309521886523477860438751641665),(546,3539066),(547,3440762),(548,138553095839774),(550,9150666051479267565703),(552,66498963696991988027130002),(553,3407994),(554,8043645209524696244251),(555,100617059246218),(556,563012631691485213),(561,4612231017211466883163),(569,37783175023969513712836634),(572,1342132616232787978),(575,1080990361923018823),(577,297135835857889432578000748568),(579,247723820377620494),(584,136903761952921),(586,1278104),(587,777464128104497187087668625439),(588,3506298),(592,74962256293716513583915122),(597,1134990677236408344),(598,3473530),(599,1012735900393213761052850970642),(600,4501523500381562552346),(601,28723535963),(603,2547834),(604,7018560560293046684669151216394259),(605,136128068501605072126751667825461470355474),(606,8191345281055344517277),(607,16174817432),(610,8597218688323234226386),(612,103367400792108542871592982),(614,257522661221303457866307723295),(618,97863179329587),(625,139104396050640),(626,851243555451494426),(627,10469777473),(629,247617025508246573941046968348),(630,13577312604387119996975),(631,990903531337842827),(633,2064508),(636,549496336056860710),(639,6774572422831445352318307389734982),(640,27716902971),(642,562985691509047338),(643,767579347320991777959719657503),(644,563013731606028348),(645,100949106403997718168330257),(646,20106906160968600222581326019588997126),(648,981902379463958558),(651,886437612163876186140134916160),(653,1914087023150120998),(661,13245271208861257801798),(663,826987471372606326464984768542),(664,23757471843),(665,15504007282),(666,15436898419),(672,4243215057748501389391),(680,842259452316958854),(682,64473683330876377718920003313610309666),(689,27717746803),(691,16711688379),(694,36876037883342183842832395),(696,11437373171306787553299),(697,16712114290),(700,13577312602189237706800),(703,9335052420824926757018),(705,1818799),(708,102814874550386),(717,114852565098897936226943021),(718,16980549746),(719,134155586912370),(724,131954281152609),(732,76473561187231632339738800),(733,1657386792527921232),(734,1657386792527921200),(735,1657386792527724592),(736,1657386792259289136),(737,100953866267447237009530894),(738,1932160244524965910),(739,108208011521560239841525790),(740,134154512908402),(741,14967062642),(743,1099002567986659442),(744,842273747042017394),(745,139104933027954),(746,1666451723256750181),(747,2515318405289232470214283121492002),(750,36876702128274369038180377),(752,139104664330354),(755,126456722931809),(756,11585406525693340565546),(758,12886425658),(759,4501550553319300980824),(760,563016481593196636),(761,1693419988130136120),(762,549472143847866394),(763,1693419987324829752),(764,1693419988130267224),(765,1693419988130267192),(768,14942407690241203429452),(771,4427745561524495286344),(772,1612345298024603689),(773,1787947744971800582),(774,14020088513050138345532),(775,136905641074802),(776,14020088513050675347516),(777,14020088513050675216444),(778,1139547610761887858),(780,7626493056676983223126425174900808),(787,563009333223759931),(788,1393962652810147839881704293339227322866655266),(789,4501401918585793077279),(790,15503868018),(791,67103426741923787801411699),(792,1823976541990764550),(793,1841990940500246534),(794,1824012830304206920),(795,1769969634775760968),(799,100615582826610),(803,28724166778),(807,16912449561),(808,1121515064739643422),(811,1751918947952836614),(812,63140865403076392988656523148029206600),(813,3383418),(814,9335020892325443477618),(815,931043344219167655751412547668),(817,2535600816101810032318700593831970),(818,9187460449436949430387),(819,129757875880050),(821,69823657419017042332819571),(824,1769933346462318598),(825,309521584144435491191459741730),(829,1116998272918429726),(832,1957934),(833,15089702383366206349318),(836,62476251402708055010567876863376818210),(837,15053106169082507141192),(839,14942074387581001416719),(841,247605841542286926641138581510),(843,1747451633954258978),(844,282280554242609088729612304402),(845,4575283473772280610860),(846,8782530964222715566986650928168974),(847,139103389048946),(848,3449143),(849,31435871654542306642878486),(850,3514655),(851,3547451),(852,58035302350015978734583834),(854,16443203738),(855,108202698242195238399959087),(857,6789108968389319221384),(859,1139543212044009646),(860,127003996086386),(861,119859250683982),(864,3547423),(867,7626953570371634206016490975977494),(868,62480652945560966867165760774480781391),(869,138550948356192),(870,4243161007954963513358),(872,102264782725178),(873,1139547609419415666),(875,3285287),(877,1346631267118284834),(878,3689556004516911185930),(880,549465545972727846),(884,166029410197518),(886,34155991687194967395319822),(888,1974494),(889,100949475365906288218857546),(890,113643491624268673533354039),(893,3383607),(898,3547447),(899,1071986468854382766),(902,28991971419),(903,3416379),(904,1573020),(905,16175030487),(907,138553095594014),(909,1010262439420710375717817466898),(910,129755929460851),(913,999920078253867213),(916,3285347),(917,8523413698179507732623),(918,127007150391410),(921,614090803521092526210875400239),(922,4501550551669362327608),(923,2908499),(926,4501469454986541129742),(927,549472143847800858),(928,73752592536779443454320793),(930,36573843430029008950460454),(931,3514703),(934,2028466291749516060052333485178886),(935,71939425195311280774815859),(936,132504104444049),(937,102262836715616),(939,12550750362),(941,118207768879242),(942,569519521498012310903213572211),(943,3514711),(944,67103463626397587461988467),(947,15503081502),(950,3514715),(951,549487538889867286),(952,8191340768109532520602),(953,13577366650333038387277),(956,12618009843414642122777),(960,824245053740466312),(962,74961887318285597900062817),(965,1071986468854644940),(966,16107700336),(967,4501469473131100495894),(968,126456723374182),(972,122105677195625108930363426),(974,13577366650333038239821),(976,117659959230487),(980,106113408417816),(983,1121508467938631816),(984,259997633756860199761533485080),(985,3416435),(986,3449203),(989,10551893420373029634070),(990,33798608175557174692179405292448488310237485654050),(991,126455515504777),(993,31131869222130632009891854),(994,26297162157915291007500302),(998,8117274542246028517515),(1000,14020088512500852293692),(1001,8486502173637977514081),(1002,101167351931027),(1006,549456198714441742),(1015,139104395796656),(1021,11142090152090762821673),(1023,986406526431354994),(1029,10551893411576601034759),(1038,1490998),(1042,833234658661392472),(1043,65591900248760962237186188),(1071,6288076871688347216290288232751126),(1074,131947905556510),(1075,1121528813870252208),(1078,93698613726890970654892070),(1083,12987016787981905887309),(1086,121510599155912),(1088,139104395690160),(1089,113643491678320666228826199),(1092,1080983769819603056),(1095,4501550542872531099728),(1099,12765561280206010277919),(1101,8781686107067412504746),(1104,102816686727334),(1113,15436611686),(1116,96768768483467),(1135,1697887849535553558),(1148,124256559382603),(1149,132506319544525),(1154,27918860410),(1171,11142342363015744405542),(1172,846853145309220564801958363154),(1173,981886983751221391),(1174,1139531114798792861),(1178,12322934001327489499206),(1179,16644571256),(1180,196819561537571),(1185,1117019159009239136),(1187,139104395944141),(1188,3449209),(1190,837722313356206107),(1192,119311441690777),(1194,13872496542763753201752),(1195,990897483755503756),(1200,1292558934397468686),(1201,3481959),(1202,1103485820943999067),(1209,11142297321521979711530),(1210,828762948495417479),(1211,12322888959833724805134),(1217,100949106358957323512569887),(1220,11437526296992653131814),(1221,1573008),(1222,12617969311018801094687),(1224,1040432681274704047),(1228,1121523864993988761),(1233,3514721),(1234,3481935),(1235,93693927983656080322551830),(1236,13577348635934797389872),(1238,120407060603014),(1239,111225344855148633803726895),(1248,3481903),(1252,3449175),(1254,3383639),(1260,3547439),(1261,1040432131183337622),(1263,999917329071677587),(1264,3416445),(1266,1116998272918749241),(1274,3383631),(1281,2941271),(1284,1425454),(1289,13208413754460270542886),(1290,8080597228530393317516),(1292,13872496542762679066649),(1293,9150670558927857172656),(1294,1035930179346415643),(1295,126449676247070),(1297,3481969),(1300,3383667),(1301,8486484158686758821927),(1302,132504104665233),(1304,12550873242),(1307,16174817437),(1308,2028466290842674116885172300431366),(1309,1135043453391888414),(1315,13208332681418425950255),(1320,13651694121256531943474),(1321,12987070831177098764368),(1322,139104597450972),(1326,67103316034431699526033555),(1329,16980476124),(1338,127243907148985244444270679),(1340,1612416766616289350),(1341,16174817455),(1347,3449191),(1351,130853293105227),(1352,111225640025577860217970735),(1353,16712007896),(1355,1581232),(1356,9298240007917235052746),(1370,16980517084),(1372,4501514514075512143951),(1375,563003285842837578),(1398,12322934001327489499150),(1401,16174817425),(1403,13577312604388730871887),(1407,100615582834826),(1411,1139540462862344349),(1414,1035947773545898086),(1417,12282282134),(1429,136902151110809),(1431,12953551001),(1434,8486502191785355919560),(1442,1117010367815032890),(1446,111228259463236327041671215),(1447,136905372786904),(1452,100949475365906288218857486),(1454,1135009368933523471),(1458,13208413754460270772294),(1460,129757540073547),(1461,11142698173774585741350),(1463,138548935098399),(1464,1892574),(1475,27381350499),(1477,1139531114798768285),(1480,1035945574924869696),(1485,139103053611165),(1492,118757524684936),(1499,1245328),(1505,16711688349),(1514,986384536198848651),(1516,14631305306),(1521,999920078253801619),(1525,16913006716),(1534,1135039063466459306),(1537,9002839832431151603742),(1542,16980123832),(1544,9335052420824927109274),(1550,8486502191235264069766),(1552,102816082509963),(1553,1040432681274695830),(1555,7969822188495894134931),(1557,1035928531287326854),(1561,11437499272096421175334),(1569,1035927976296177703),(1572,1572942),(1573,7564011833272860573841),(1579,119856968769626),(1582,105557411618831),(1587,8191340768108727459987),(1604,2028466291749516073564784185065478),(1607,8523413698176957669511),(1609,96217066512527),(1616,7969898747490334834833),(1625,139104597450940),(1626,132505379938449),(1629,1135026959375114270),(1639,124258371362986),(1641,1040432681274720431),(1643,563016481593065532),(1647,11437499272096421175318),(1650,1035927975088218151),(1652,101167352037523),(1655,139104932995265),(1661,999917878962176023),(1668,11437373169657520111647),(1672,6442835983),(1682,123617129618052973334986786),(1701,12953297049),(1703,1753174),(1715,27381252195),(1717,13872496542763753201720),(1734,33798608175557174692179405292596062262827094966306),(1737,1121528264047132851),(1745,108202661326189092844003375),(1767,91276150149420264703877134),(1770,8117490716677812420753),(1781,1139531662541144217),(1785,972878685119127702),(1786,1121516716289138841)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2569185 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c1436e81d50515 0x12c407e81f5088a 0x20743548249002a 0x106423080d301ee) (w 0xe422a88c9004a 0xebc3338005109a 0xdcc1b08343074a 0x1842f687110866)) (q (w 0x9c015800b0076 0x23e200ac013000a 0xcc4504853303da 0x12643ee876d18ba) (w 0x213401c845517b2 0x9c015800b00c2 0xfa423280d3000a 0x54012801308ba))) (q (q (w 0x24dc296851680af 0xe1c1df809b199e 0x31741988a0903da 0x111c3ee876d150e) (w 0x34c1f480570932 0x94000846508ba 0x213401c845517b2 0x3124030898b196a)) (q (w 0x52c013802b0016 0x142198013002a 0x9400980150c5e 0x1bc02540138072) (w 0xe438880250012 0x101452e4015800a 0x1aa417480150016 0x9c01283610296)))) (q (q (q (w 0xcfc426803908aa 0x10cc06884890682 0x28e200ac0050e22 0x34c1fc847d1016) (w 0x225c0bc82b9126e 0x134401a8b4f071e 0x1a940028bd9004a 0x3dc354402b9346)) (q (w 0x9444b83e908c2 0x1442685ed0866 0x2f6402582e9009a 0x213401c8455118e) (w 0x12ca026c0050e22 0x2f642f6804d0056 0x11544648869118e 0xfb4002884d0072))) (q (q (w 0x3124012801513be 0x344244841b0682 0x5600287110866 0x12c5f589650e81) (w 0x432e840313be 0x122406883e7002a 0x231c009833f0682 0x10cc3888bd900c2)) (q (w 0xf2401c8005004a 0x118c22188c68027 0x6cc16c40158bfe 0xae4638c5d0a4e) (w 0xa8440e80f71855 0x9c2d98a090056 0x309a015c0051166 0x1e2c1c8800b0eb6))))) (q (q (q (q (w 0x542ca802b0b16 0x15746b589390536 0x14d407680270bde 0x158c3e08bd90e22) (w 0x22cc2238a870072 0x5600289370bfe 0x118c30882ef118d 0xd84317402b8bfe)) (q (w 0x16ac3c5833d0682 0x9c01280150f1a 0x2fac01585950a6a 0x2f6449b85630f9e) (w 0x5600285ed0072 0x6142d5823b0e0d 0x17e42f7855b0f1a 0x14d4009801508d2))) (q (q (w 0xac2ca85ff1316 0x1f045f589370f9e 0xe45ec88b30ac6 0x117a00ac0050bda) (w 0x2c3ad8361029e 0x162c3c58391067a 0x262c3888027004a 0x2a44463404b800a)) (q (w 0x25a026c55d169a 0x12411580d31856 0x9c42b88c71a22 0x1a9401c8bd90bda) (w 0x28240028c490932 0x1ccc0e5884c8093 0x1243e983d3103a 0x16cc504804d0a76)))) (q (q (q (w 0x5442f68027004a 0xe42b187a30e22 0x157449c80150c9a 0x31242238a87126e) (w 0x1d8a024c0051166 0x17ec21284810c6e 0xc741e683d10e6a 0x26a42dd890b118e)) (q (w 0x124025859515ee 0x14d4081843b0aba 0x158c3e087a3126e 0x1400a8c491166) (w 0x143c6803901da 0x12e29a84008093 0x25445cd85a514c5 0x540258049091a))) (q (q (w 0x3b401c80050e22 0x12607882b4802b 0xccc39a812f1351 0x16942d18beb0f1a) (w 0x1e8c1c883b90b2a 0x11a44a889370cb6 0x144c5805f1166 0xd841bc8ba88097)) (q (w 0x4c012804b08ca 0x2c62480390002 0x1c4401380ed0092 0x16ea025c005002a) (w 0x168c4878943077a 0xee426b87dd0b2a 0xcc406b83430e2e 0x1db45ec83e90806)))))) (q (q (q (q (q (w 0x2fac32d87a30932 0x43c59a404d800a 0x27c01b8311009a 0x5bc02781211256) (w 0x12c06980cf02ce 0x262c624800b00be 0x1c440098027004a 0x12401c8001000a)) (q (w 0x266200ac0ed002a 0x35414d8665098a 0x1d7406980f7103a 0x1262478027004a) (w 0x277c60e8ca10825 0x9402480f10196 0x123c4c58711004e 0x3752024c0050866))) (q (q (w 0x277c2308343018a 0x12e01280f10196 0x5400280490bd9 0x24ac08240498072) (w 0x124172404d813e 0x540028433091e 0x12602f804c802b 0x464062826d02c9)) (q (w 0x32c078802508c2 0x11a414d8440809b 0x14b42c5404f926e 0x17e43e08a290bca) (w 0x15e23481850ab6 0x11a400280b70769 0x1e3411d805680c3 0x308c40e824900c2)))) (q (q (q (w 0x17fc62484d10b6a 0x15e002893717d6 0x31742fc80910f61 0xbbc3e0884d10d2) (w 0x196c10f853b03fa 0x28c1e285f119ae 0x13c02b8a09011a 0x11a424789370bfe)) (q (w 0xecc1d38001009a 0x17b45ec8beb00c6 0x9c0028b9b0686 0x2408180130072) (w 0x9400a89df01e2 0x169c11f404d89a2 0x276c015808d17d6 0xd54482881d13c2))) (q (q (w 0x1417480270b2a 0x1db40e98d10809f 0x18625986cd0e8e 0x28244ed83551039) (w 0x13c1dc838700c2 0x119c62483450d72 0xba42f68bd9126e 0x123c09080c50186)) (q (w 0x18c025816702de 0x1408a8343009a 0x3c400480130072 0x32c012801513be) (w 0x1438880051316 0xbe0178bea8013 0xaec31e83771625 0x12e40e80f70296))))) (q (q (q (q (w 0x17b401782e106aa 0x43358b9b09a2 0x1c4400a80250072 0xbbc5ec8131000a) (w 0x19ac5cd8beb0bda 0x5401280390002 0x24d2017c0050e22 0x1c74241838706ce)) (q (w 0x16542cb87470c06 0x12642848ab903be 0x335c12485050c4e 0xb842d4804b05de) (w 0x216442b8cd7126e 0x17b408182ef005e 0x2fac2688c4917b2 0xe4000866b1736))) (q (q (w 0x1c4400a80250876 0x33ec084402f800a 0x35c03e86a507d2 0x9449b850d0966) (w 0x232443488c7109a 0x152c2c8404b800a 0x16ec22e83870b2a 0x1db43d183e902f2)) (q (w 0x126432d80d703be 0x156c1f7881d0962 0xb842d481cf1526 0x213446384550096) (w 0x1344000866b005e 0xe45ec85ed004a 0xbe00a80051892 0x12e01282bb01b5)))) (q (q (q (w 0x115435482e90171 0x2c02f8039109a 0x262c38880270012 0x1062026c005005e) (w 0x34c0b7846101a2 0x941aa810d05d2 0x1240838460809f 0x4843e680d10832)) (q (w 0x12c40e804d009e 0x17c2f680130072 0x1c4401380090016 0x14012802f1316) (w 0x5c0014049802a 0x337c09881330346 0x924150804f1312 0x40c21d881d009a))) (q (q (w 0x2c02f803b0bda 0x262c38880270012 0x2f643868705005e 0x462001c0050072) (w 0x118420c80d108a2 0x1c4401c802501ee 0xee01780050012 0x140248003126d)) (q (w 0x48427240038076 0x12611d8a088077 0x540b384ef0151 0x9c004800b00be) (w 0xbc002898b0e22 0x1438880cf0006 0x5bc49588268007 0xbe4c5871112ae))))))) (q (q (q (q (q (q (w 0xa41e983cf0cb1 0x27841f8884d118e 0x241406b853b05de 0x48450485f119ae) (w 0x119c0b28057068a 0x9408781110226 0xd0c1d984d11316 0x17fc43e8c490912)) (q (w 0x1c442468b9b17d6 0x12e002848f126e 0x1eec286801700b9 0x2134463886908aa) (w 0x14ec35282ef068a 0x17c42598cd708ce 0x24ac50481650216 0x12c04f8069010e))) (q (q (w 0x2fac6248001083e 0x9401784d11736 0x123424480150026 0x24dc01c8bd90bda) (w 0x24005805f091e 0xc4c58711004e 0x1f445f54001800a 0x41438884d11736)) (q (w 0x262c388890513c2 0x14c495872d002f 0x123401c801500aa 0x24005848f126e) (w 0xba40028003004e 0xa7c015402f8002 0xee2015c0050b2a 0x262c388805f09de)))) (q (q (q (w 0x12c0af80168097 0xc445f5813b0056 0xba4017809f0222 0xd0c49b805f0002) (w 0x262c2f68bd90016 0x1224246848f0e22 0x9c00280090006 0x10cc00a80130072)) (q (w 0xb41194001800a 0x2a001c0230c92 0x29432280f50ffe 0x400187110bda) (w 0x60138005004a 0x26067830502c9 0x421987110282 0x4f40044013800a))) (q (q (w 0x401380130016 0x4e00287110866 0x32841a1825502f5 0x254409e80f10196) (w 0x4c02f80630016 0x1421987111316 0x1852000c001004e 0x7e430640058b4a)) (q (w 0x16ec2de81ad0a4a 0x18143b986730c6a 0x223c32985ba8027 0xa942fc801307b6) (w 0x3ec4f087a30f82 0x4e23884530cb6 0x15540f0827d05a9 0xc6434e82a90d2e))))) (q (q (q (q (w 0x564ec831d053a 0x5e305873b0719 0x1c24178859b0675 0x1a6a011c2af044a) (w 0x13dc158402783c2 0xb60ed87fa8057 0xd42017c0250a3d 0x94203881506fe)) (q (w 0x8dc15f81be8073 0x353c2198bb7152e 0xe601c8025080e 0x18ea025c52d14f1) (w 0x1352026ca310d5a 0x368c145804f848a 0xc8448940538372 0x574368875280ab))) (q (q (w 0x177432086490c9e 0x10cc129881d00aa 0x15e01280391a9e 0x13dc41b405d8b96) (w 0x12642e2825c80bf 0x184288843280c3 0x15c01c8321054e 0x6ac6a7881d01ba)) (q (w 0x222037c187004a 0x154153806106d6 0x15c01c88230866 0x6ac6a7881d01ba) (w 0x1bc0c88187004a 0x1ac365806080ab 0x17421984950056 0x353c06e80570072)))) (q (q (q (w 0x15448982a7004a 0xb6a02ac1ab103a 0x15e6448633170e 0x1a844e486c705d9) (w 0x1541a8405d9292 0xbc1b5849480df 0x2094516408780de 0x21c4108bb7103e)) (q (w 0x226037803900aa 0x22440d86290789 0x205c01c84ab0bfe 0x94c403881f1006) (w 0x2054043882100de 0x1894314408980aa 0x12fc40d801300c2 0x22424a806b0556))) (q (q (w 0xe401788150f42 0x204440f8803102e 0x1bc1298807004a 0x203c02a80871042) (w 0x150442a403980aa 0x156429885b10a2 0x10cc01c8bc30929 0x1be4a688fc8073)) (q (w 0x3bc1358c9306e1 0xdd46118cd31322 0x1f9a043c0390576 0x21941ea88670476) (w 0x1f72044c8510792 0x1b543388077025a 0x337c14582a50382 0x24622287050492)))))) (q (q (q (q (q (w 0x15e204bc1c70aa1 0x155c10f80ff0ab6 0x5146108097084e 0xd3c1fb80910bda) (w 0x3a4315898d068a 0x6344348283112a 0x7c0ff867708e2 0x262c388853f0072)) (q (w 0x12643af865b0f46 0x9428f8c491a9e 0x25e5ea84568123 0x9401c801f0a3e) (w 0x2fac283835a8133 0x11d4236892d028a 0x337c02e8245168a 0x20744f280e9078e))) (q (q (w 0x244463890b0132 0x111c38881511316 0x1114382865b0f9e 0x9428f849b1a9e) (w 0x25c01c4091926e 0x19c41748042812f 0xa1c27b86d50cda 0x38c07585fd1476)) (q (w 0x924619844103b2 0x207433d86f500ba 0x67423885ed012e 0x244422884d10ae) (w 0xe400f81ff126e 0x111c4c587110a7e 0x114c387865b0f82 0x147c6a784450e0a)))) (q (q (q (w 0x186c279405d804a 0x11bc291863b0046 0xe4081846908d6 0x21a431080251a9e) (w 0x55a048c29b1192 0x18ac1a781c10dae 0x337c14581d50122 0x7fc01c81030492)) (q (w 0x1c1432d87cf0a7e 0x353c0748621088a 0x17b2048c18d004a 0xe400f80911bea) (w 0x174012851f1892 0x1c444c58099103a 0x24c06c87ae8123 0xd5410e8121012a))) (q (q (w 0xc640ef8219035e 0x92466f81c90516 0x1a9401c801f0cee 0x3a422287050932) (w 0x22049c0251a9e 0x514026849100c6 0x24446380930bda 0x1c4401c8099103a)) (q (w 0x174012851f1316 0x874528872a8013 0xa6c0ef81af0c76 0x19dc66f81c90516) (w 0x111438284530f66 0x17aa026c249004a 0x10fc07184af1ace 0x14fc234804d087a))))) (q (q (q (q (w 0x114c3d984990e8e 0x24612480251a9e 0xd5402183970165 0xc64248834f068e) (w 0x337c026876f05da 0x1c3c24c875f0072 0x353c222870508a6 0x37ca026c249004a)) (q (w 0x25e01c80958582 0x18c0b7803b1429 0x34c04b8491019e 0x24415c84d1009a) (w 0x21c04485ed103a 0x21144268857033a 0x147c02e800910b2 0x1c4401c801f1892))) (q (q (w 0x9432d87771316 0x13cc5c585ec8013 0x2401086410c92 0x2601c801f0e22) (w 0x7ac21381c31135 0xe201dc23b0cee 0x3a41eb404d88ae 0x124416080de80bb)) (q (w 0xab422b40638072 0x14d401c801f0a3e 0x1c42043c0250012 0x192427985ed1716) (w 0xe400f80210c82 0x2fac33d83c48113 0x286c23885a10c56 0x8ec47d8063126e)))) (q (q (q (w 0x14d401c801f0cee 0x262c043881d0112 0x353c624834d0a3e 0x24600485e7004a) (w 0xb5418d81731099 0x17b204bc2490962 0x77c2df80970706 0x25dc2c585930b2a)) (q (w 0x16a437983d3070e 0x7c33b8c490122 0x20746a785350072 0x1d1c32d87a3010e) (w 0x94229870f0932 0x24600485e70112 0x24dc01d89e510bd 0xe400f88fb00c6))) (q (q (w 0x1e3c28f898b0a6a 0x207442b80e911c6 0x2444868089010e 0xee0128d4f0012) (w 0x231c04989e519bd 0x1c4404484450e0a 0x24442b80e91316 0x21c40e80251a9e)) (q (w 0xec5c582f880c7 0x2429a8039003e 0x17b4012851f0e22 0x1114382851f00c6) (w 0x80a004c0250112 0x7c004803b8502 0x157400940098072 0x16741888cb28027)))))))) (q (q (q (q (q (q (q (w 0x21e004858880c7 0x2c226823b191d 0x14cc31682ad0822 0xbc01c801f0012) (w 0x2400e83690113 0x5b447d80648123 0xab426084b50942 0x14cc316808901ca)) (q (w 0x33c017801f0012 0x2400e80910072 0x19627b82ca803b 0xbc00480898e22) (w 0x8ec45c804c8123 0xe4c12188b8809b 0xacc22b8975135a 0x1340178039003e))) (q (q (w 0xe400f87111316 0x24e074881c809b 0x16c50d85810b3d 0x17cc11d83e90bfa) (w 0x1f0442e867b0036 0x196c199862b0ebe 0x1914238834d0932 0x24dc40e8c491166)) (q (w 0x2433b898b0bda 0x946a78039003e 0x244279804d003a 0x1cfc0de868280b7) (w 0xffc10c82890eaa 0x1a94382821f08da 0xc7c0308059048e 0xd341e38499088a)))) (q (q (q (w 0x279436582ef0126 0x24344718913113a 0x231c43788b110ae 0x13404884f300b6) (w 0x126c01c801f0012 0x740128d4f005e 0x18e41818576804b 0x15cc16084930922)) (q (w 0x262c004803905ca 0x7401c801f004a 0x1c440a280868013 0x7a004c009005e) (w 0x7600480390326 0x740048d4b0071 0x14c431987888013 0x7e0048582803b))) (q (q (w 0x46401880c10201 0x243784025823e 0xe60048b70805f 0xd0c2dc842d1821) (w 0x244a388810fde 0x16e31886de809b 0x3f2030c01f1411 0x21e40e89e501d2)) (q (w 0x1a22048c0310851 0x14043e085ff0592 0x17b40438d4e8127 0x21e00480010e22) (w 0xe1c02c81770671 0x13dc2bf84cb07d2 0xd340908123106e 0x12c27140978012))))) (q (q (q (q (w 0x11400b404b8802 0x2664bb83c30732 0x26e29e853b0c21 0xf204ec5e114a9) (w 0xd3425c84c901ce 0x1d7c3a386a50a82 0x312401ec4990eda 0x24dc01c88b30006)) (q (w 0x353c0c6890b10de 0x28e5ec80090002 0xd342238a870095 0x27465a404b91c6) (w 0x46a780350096 0x2a3c306404b9316 0x11d43a6409d82f2 0x5d403e80770f1e))) (q (q (w 0x46a783310672 0x16423a84ba8153 0x136c054849d0306 0x1a943af84b909ba) (w 0x353c1a684990eda 0x16ac04e40b78002 0xbbc39f81df016e 0x21bc5ec804b17d6)) (q (w 0x1db432d87cf1216 0x12e0c688e30932 0xfac1c486010cbd 0x196c3e080d702f2) (w 0x1ee43c384990eda 0x12740c1409d8e52 0x2740eb80a90c02 0x1db43af87470f0e)))) (q (q (q (w 0x46a7834d0932 0x8c430082c6813b 0x27417780b70f3a 0x15745b285310f0e) (w 0x238c1a6804b121e 0x21bc5ec80011a9e 0x1e8c38f818d1216 0x111c543865b0f9e)) (q (w 0x194c18e89a88097 0x12a04ec9550e6a 0x29401c88b30146 0x63403789371162) (w 0x353c23a82c68097 0x15c4bb40a38002 0x1e3c1c5817501ce 0x2a1c24c874704be))) (q (q (w 0x46a783f5088e 0x13ac211809c80af 0x1e8c051879d0cc6 0x2762ae865b0f82) (w 0x46a780971891 0x11b41cc8276812f 0x1e3c4bb833908ea 0x1d1c0008d4f013a)) (q (w 0x25c5f58c490932 0x5fc0c4817102e6 0x21bc49b88b30936 0x86a04bc18d1216) (w 0x1eec0348a090476 0x2a034c6a50212 0x131c21481430062 0xe1c00c84cb17c6)))))) (q (q (q (q (q (w 0x1a406981750672 0x1c442198499010e 0x17c45880971316 0x634471804b02fe) (w 0x46a780391166 0x17c38882cb0012 0x1a60c6804b02fe 0x2842ed83cd0115)) (q (w 0x42440582df00ee 0x1f043d180011a9e 0x12643af86a50cb6 0x24400540878146) (w 0xe1c00c8be3098e 0x21c06981750672 0x262c3888433073e 0x5fc02f890b10de))) (q (q (w 0x2a1c5b2855d031a 0x353c459834d088e 0x14c200cc0090002 0xf34043c6010f0e) (w 0xfa426383870782 0x1d7c3a3878f05be 0x111c5438b650932 0x240008d4f069a)) (q (w 0xf3404386c88117 0x64045817512ee 0x1a44878b650a5a 0x1f046a788e3069a) (w 0x12643af87470cb6 0x22cc0008447150e 0x22c404b890b126e 0x6340bf805f0072)))) (q (q (q (w 0x28200ccbeb0096 0x202c16f807708ea 0x1a61a681090f1e 0x1a40ba8b690671) (w 0x335c30883a30b2a 0x46a785350bfe 0x1d7c352865b0f9e 0x1a60ef88b30932)) (q (w 0x1dc05a86330e35 0x1a94084880b05be 0x11c00b40878ebe 0x3844bb83390732) (w 0x1a4043817501ce 0x1d1c0008d4f069a 0x242c43788b30932 0xbbc39f85f5031a))) (q (q (w 0x24dc04b80191892 0x12c24d818d1162 0x272449440178072 0x1a0c04c87550e86) (w 0xd340b881730252 0xb2a00cc0011a9e 0x1b2c388817f00be 0x63402580170006)) (q (w 0x15c05440178012 0x11c401e80730306 0x196c3bb80011a9e 0x312424c876d0ebe) (w 0x21a44628455073a 0x231c01c88cb1192 0x1e02023c01711a2 0x20743c280318062))))) (q (q (q (q (w 0x232c3c7862b01a6 0x231c238898b0866 0x2e444608d4f11a2 0x29d2025c0090002) (w 0x11c43d187a70482 0x19140328bea80af 0x1c44453804b0006 0x2402380170072)) (q (w 0x11e0048722802f 0xd0a025cd4b0fc5 0x8dc101405f86c6 0x17a419140658656) (w 0x2ca034c21f0402 0xd1c1a7898d0736 0x12643af862b1572 0x1e241024045808a))) (q (q (w 0x4a434181e10c62 0x9241aa804305aa 0x111435384470f6a 0x10e0db81a30c92) (w 0x10c05581731b9d 0x111435389d900d2 0x92407483c70536 0x192422386a100ba)) (q (w 0x94c40e80011a9e 0x4c41f2806e8087 0x424167896080d3 0x6bc09c407382d6) (w 0x1a841e3828b0536 0x22e22286a7088e 0x172048c4f7160d 0x353c40e80430372)))) (q (q (q (w 0x1a4a021c2530002 0x2fa04bc2270446 0x6a400e409981d2 0x1ec380851b003b) (w 0x28ac3e1855d0516 0x27658688890236 0x6641b4830b062d 0x94c40e808b046e)) (q (w 0x48404c40a58b66 0x16cc156874f014a 0x61c0008d4f01d2 0x94c40e82490a6a) (w 0x12dc02140a58012 0x2bb2052c0a51412 0x248c4738471008a 0x2a648b8871123e))) (q (q (w 0xdc1bd8161014d 0x132c3b88469004a 0x2bb41c38045099e 0x239c3fa82c307a6) (w 0x245c48f83b7143a 0x1e8c0c5881d1a9e 0x424c87470cb6 0x5cc090803904a6)) (q (w 0x269c19740258012 0x9405440458372 0x12643a3881d1a9e 0x5cc01c82530002) (w 0x3a40b98487008a 0x1a84504881d1a9e 0x94c000801f088e 0x18242ae82ae804b))))))) (q (q (q (q (q (q (w 0x1a3c00e870b0a8a 0x21ac67282890ae2 0x94c18a81bb11ce 0x1eec2238a870d42) (w 0x1d403d84990d4a 0x94053c0e90fba 0x61c052801f1412 0x20740008d4f0072)) (q (w 0x5cc022402584a6 0xcc0008d4f01d2 0x111c350801f1412 0x3a401c8025121a) (w 0x94c40e80011a9e 0x22c11b8068804b 0x10c50485b30132 0x20746a780e90492))) (q (q (w 0x422386a1004a 0x352c62b404384a6 0x1160128131024a 0x4e00080131a9d) (w 0x11400f80a71411 0x46a780390086 0x1160c38253103a 0x740f086090d25)) (q (w 0x25c12382890dc2 0x1c4621807b00ea 0x1a84543801f1412 0x1bc22380430fba) (w 0x114485890d121e 0x353c0748039004a 0x96129881d0002 0x62c140804b06d1)))) (q (q (q (w 0x13dc6f54043830e 0x2741db8a1d0522 0xe40218a090f86 0x20740008d4f01d2) (w 0x484325864904a6 0xb44094812d02e6 0x2822021c02505a6 0x10c486801f0f86)) (q (w 0xe40b982d105a6 0x20740008d4f01d2 0x20ea00fc02504a6 0xe448082910056) (w 0x1aec01588308087 0x6e4039808116ba 0x353c07481810086 0x7c129881d0002))) (q (q (w 0x1924325803b1412 0x3444039402b804a 0xec504802b1886 0x20740748025003e) (w 0xe412980011a9e 0x1b4200fc0090de2 0x7c45883e31a96 0x21433886aa803f)) (q (w 0x1ada015c011004b 0x1ea4411403b94f6 0x218451d80831432 0x10e43185010f82) (w 0x8e411e852f1411 0x287c3bc88011656 0x1d7c02187131a9e 0x214442d84990e8e))))) (q (q (q (q (w 0x7c425885706be 0x49a01dc5350076 0x14c02c40438472 0x15b42b8801d01d6) (w 0x1c140dc834d1b46 0x1162238a87088a 0x133a025c0090995 0x2426340698012)) (q (w 0x1ce0048c6680e3 0x1b2041c0090ee1 0x242bf406d8012 0x22e0048760810b) (w 0x12f204bc0090341 0x2400140998012 0x2623f8a468007 0x116204eca130775))) (q (q (w 0x208c17988550192 0x29e2ca8b68814b 0x232054c1c51411 0x7fc615408d83fe) (w 0x2ce0ff86b68157 0x282205ac1ff0f7d 0x33450440b7829a 0x2fe2048a088173)) (q (w 0x2822021c0431411 0x46a7406580ca 0x30e0dc85c68183 0xd7c2238a8700c2) (w 0x31600f885b0002 0x1abc3a2852b0bad 0x24405880b90372 0x2bdc2e0859503f6)))) (q (q (q (w 0x214450f886500ae 0x11c442c88450c9a 0x218442e855d0182 0x215c062849b10b6) (w 0x2ec0094057803e 0x24642c884510c6 0x2a1c14d80c300c9 0x15c1668447017a)) (q (w 0x216c000885d0122 0x30400f885710c2 0xafc0324057805e 0x30cc14d8c0c8163) (w 0x7c42d81b91096 0xafc60184f88173 0x2e42e9824f0a5a 0x1c1442d80b10372))) (q (q (w 0x217402b800f088a 0x1a2c01140b1803e 0x15c42b0855f0c66 0x6e4357807f1866) (w 0x10440082c300ca 0x2d64379877914a6 0xc544288a1f10ca 0x188442d8859108a)) (q (w 0x1c1432d87cf0eee 0x111c54389c9088a 0x30442b84990e8e 0x2142020c86310ba) (w 0x1040308065808a 0x7c42d884b0162 0x10602b800f0182 0x212c06080650076)))))) (q (q (q (q (q (w 0x10c00f800f10b6 0x9ca01dc0570082 0x1b0c0cf808f0a16 0xa2c09a80eb0cae) (w 0xc54124847300ce 0x15c424c8747108a 0x1c1442d80430372 0x54442a800f088a)) (q (w 0x215c425803b014a 0x15c0208cef10c6 0x10c032801f0182 0x30402b800f0082) (w 0xee00f885b1096 0x23b4435801311dd 0x4e47188e511d2 0xd343bc809d103d))) (q (q (w 0x111c00989c9150e 0xb5c40740418182 0x212401c803a8087 0x30200fc01f04a6) (w 0x15e1af803b817a 0xae406082b7015d 0x1f1c4fa89cd1346 0x1962ae85f70f82)) (q (w 0x192c03284710181 0x15c42888650076 0x215c422884b10ba 0x5c33d885b10c2) (w 0x262a01dc27b003e 0x12c4090804d0092 0x2cc2c681df0802 0x5c425835f0a6a)))) (q (q (q (w 0xec2d085ab003e 0x215c03184e68093 0x5c01d8049109a 0xa542e6403b803e) (w 0x108408b83c90a4a 0x11c40c1855b0882 0x1d7c060821f0dea 0x196c24c831f0f82)) (q (w 0x24442e85ab10a2 0xec05d886305de 0x218442d884d0cf6 0x5c13d884b10ae) (w 0xf24447403b803e 0x156c52a84e309a2 0x11c422080fb0bfa 0x1362b880148093))) (q (q (w 0x15e17a8221063d 0x38c210873707fd 0xb7407c85f30a62 0x258c3af87c11b46) (w 0x18e38087030df6 0xb9424884fb0009 0x14f429b85e4800b 0x19e075865680cb)) (q (w 0x229c46580451181 0x24601d800f003e 0x21b2004c009123d 0x30400f88b30372) (w 0x79c056805a813b 0xfc00881a503ea 0x25cc61982850512 0x30ca008c1b90e7a))))) (q (q (q (q (w 0x21c412482eb0f7a 0x8ac20a8011116a 0x2966c682d480b7 0x23344608c5d16b1) (w 0x1d1c00f88cb118e 0x2c601d800f0932 0x4611580110829 0x22ac4d780a70de5)) (q (w 0x19c34b40b39162 0x15c40f080650516 0x4414e80b30492 0x25cc01f81a503be) (w 0xec00781b90e7a 0x292033c22b0a6a 0x92402d8319053a 0x19c45a8871122e))) (q (q (w 0x193401d800f0c42 0x134619405b8182 0x246445b815911d2 0x9ec058805b10e6) (w 0x276432d87a30e3e 0x1d1c22286a70e0a 0x18422387b50932 0x136060803b001e)) (q (w 0x2a1c00f8da31891 0x2e6a02dc0c1088e 0x165417286150926 0x239c0cd89af04a2) (w 0x7c02d890d0f22 0x244007865b0f46 0xec127852d0182 0x134127852d0012)))) (q (q (q (w 0x1842238a870182 0x29a004c03b001e 0x141455f862703be 0x4c442688570e2e) (w 0x3045ec83f308e6 0x1c2026c24917d6 0xe1c02c8a9907d2 0x2334426893501d2)) (q (w 0x16e24c8747118e 0x16c28281df17f9 0x3040268c49069a 0x17b41248beb0d02) (w 0xec007801f1166 0x52026c5350012 0x19462480b1108a 0x6e4124805d0ae2))) (q (q (w 0x7c45985ed013a 0x111435387050182 0x3c02684470f6a 0x8c1e340158076) (w 0x11bc2a48087036a 0x3a429681730a46 0x16c5ac8a53015e 0x231c46681cf109a)) (q (w 0x196c3e787771192 0x2a1c24c875f0e8e 0x10cc0818beb088e 0x126c0608c49069a) (w 0x189c2cb84fe8047 0x294c057852308de 0xd340c685a910ca 0x11c02f404d8182))))))))) (q (q (q (q (q (q (q (w 0x184c2cb84d109d6 0x126c2fe860f0c22 0x6f400c40478136 0x172412285f50516) (w 0x1641f4841d008e 0x243c42b80e90c56 0x8c177809b009a 0x1f3c3bb86210936)) (q (w 0x1d1c22287050cb6 0x5445f584990ebe 0x97c459834d0e22 0x3042238a871892) (w 0x3a403e81528033 0x231c466884d16b2 0x12643a380c11192 0xe2423786068047))) (q (q (w 0x14243798ab914a6 0x6342d48cbb10ca 0x1d1c32d87770182 0x1212023c2ef0932) (w 0x18cc2a187650abe 0x202c02783eb00ee 0x12e431580590fba 0x215c074806f092e)) (q (w 0x2f640118047121e 0x40c1a6825f0032 0x17b45f584331892 0x24310801f1166) (w 0x1a9c36080c1002a 0x12643b6875f088a 0xec0078447150e 0x11462440098d02)))) (q (q (q (w 0x5400f88b30bda 0x2401d800f0182 0x218a004c039005e 0x562388049078a) (w 0x5a421780cb082d 0x82a00cc4f7010a 0x3cc01840238b86 0x1b4018c009103a)) (q (w 0x215c21987111316 0x7c00b8009103a 0x207457f80be8077 0x207405480b70012) (w 0x11600f84330012 0x1b841648093004d 0x155c2a981af0a5a 0x1fc05080f9068a))) (q (q (w 0x156c2b4802300f2 0x8ac4d783070746 0x27044d2875f008a 0x1264051888f0f46) (w 0x1d9c0018501095a 0x2164422884b0b62 0x2194428801f109a 0x2184060885708e2)) (q (w 0x217401d801f002e 0x1a2001c01f002e 0x2f641f483930286 0x2c06984c900b2) (w 0x1c44004881d0156 0x12643af8c49069a 0x3c060801f1166 0x3bc05a86b28017))))) (q (q (q (q (w 0x1c44018800b19d2 0x207400f84330576 0x2e03080030012 0x213446381cf0051) (w 0x215a00bc01f1892 0x2f62011c9830de6 0x17d409084a900d2 0xfa43698beb05de)) (q (w 0x9143c7805908d2 0xaec14b829301a6 0xe1c060834d0866 0x16442ca89ae804f) (w 0x82c0ef852d1a22 0x31241a68b6b0a92 0xc611580c1003e 0xe1c01881af004d))) (q (q (w 0x18400580170046 0x288c4e089a512c6 0x17b4459834d095a 0x2074060801f1892) (w 0xe001800f0012 0xa004c01f1315 0x7c3c680090072 0x261628003805e)) (q (w 0xa005c2ff0005 0x7bc001400f860a 0x7e0a28002802f 0xa011c3090005) (w 0x24126402785ce 0xee51880028063 0xa022c0730005 0x22c00140478d3e)))) (q (q (q (w 0x13645080028093 0xa027c0090d31 0x159c001405982ba 0x1763ab800280b7) (w 0x11e202fc3370005 0x26400140098012 0x19e2e8800280cb 0xa034c1490005)) (q (w 0x1b6c004400380d6 0x1324624400983ee 0x191c3af80c101d2 0x8c00c8bd91166) (w 0x1ae21980010e22 0x249c02ec1df00b9 0x27043c6806b109a 0x1e62035c1b9095a))) (q (q (w 0xcbc370802d0d1e 0xb60dc84ad1382 0xb4036c1df004d 0x342414582450496) (w 0x232c43488c90372 0xb607484470d42 0x1b2037cc4300c1 0x1bc1458927048a)) (q (w 0x304074802d031a 0x1a8425689c1103a 0x1832016c061088e 0xfc00484ed0862) (w 0x249c1058319053a 0x21340dc80110456 0x211442c885b10c6 0x27843c6881d005a)))))) (q (q (q (q (q (w 0x196c3d1871f120a 0x111c35084ad1382 0x8c00c401180c2 0x6600087110866) (w 0x76c0f988c90469 0xb639e832f063a 0xb2037c0811891 0x87c195898b011e)) (q (w 0xb614d85b70e7a 0x1b82038c64117d5 0xc9a02ec05d0372 0x1cf201dc00b0076) (w 0x1be03088b300de 0x184037805d10b5 0xec038803b103a 0x69c62e802c80bb))) (q (q (w 0x1a84684828b063a 0x3a445981b9088e 0xec40e80c100c2 0x312c2488094805b) (w 0x5400780cf10c2 0x34c3d088570e22 0x111c3f386a10512 0x21340dc8229063a)) (q (w 0xec038802d10b6 0x2074060800100c2 0xd455a400f80ba 0x1c4008400f801e) (w 0x22ca008c00f0076 0x18200ac00100b2 0x164007881d00d6 0x3e00880150002)))) (q (q (q (w 0x84103805f0e21 0x441308059001e 0x177c0b5400f8002 0x5602982de8023) (w 0x64016c01f0e21 0x238c02887ba8033 0x2dbc00681811226 0x28dc5798368801b)) (q (w 0x6e400887c48077 0x31744658b910fba 0x16c006401181d2 0x126432d86a50f9e) (w 0x3040748b6f0c82 0x207400f800100b2 0x3601c800f00c2 0x20402d801311cd))) (q (q (w 0x16400680210fba 0x30440e80e90002 0xe4007812100c2 0xb40108032801b) (w 0x3a40008011031a 0x48403080c1103a 0x32008c039001e 0x132006c0110076)) (q (w 0x2d408e40118576 0x34c23482bb0022 0xf42648541126e 0x22cc624843317b2) (w 0x175424c875f04a6 0x30401084470f6a 0x58c04f40138002 0x1c0228037011a))))) (q (q (q (q (w 0x12c04b80490106 0xa419c83c9070e 0x10cc5f5801f0c82 0x3041a680010e22) (w 0x22cc03080190102 0x94c624898b0072 0x1ba40094007801a 0x1c010844513b2)) (q (w 0x94c01c8c490102 0x152003c061001a 0x48400f885505fa 0x9a006c0c10002) (w 0x443ea80691b26 0x218a007c00f0576 0x1c32080210032 0x3400787328023))) (q (q (w 0x215c008884d10ca 0x18400384330e22 0xc9a006c02f0072 0x21841e2829b0016) (w 0x215c02d886108e2 0x402c88630182 0x52003c007001a 0xbc42e400d869a)) (q (w 0x360068060801f 0xc22481870085 0xedc17b81b90082 0x30400380610072) (w 0x1d4402c8253103a 0x2edc02d8001080e 0x192001c433092a 0x1c002401189ea)))) (q (q (q (w 0x14cc02340058006 0x1c0444013800e 0x8646f85f68033 0x13c360812b0211) (w 0x14c42a280c70f26 0x9e1528d250f12 0x220c30c84211319 0xf6437389491392)) (q (w 0x88c376820b07b6 0x15740108007004e 0x3a423880610372 0x1514501898c804f) (w 0x1e24347853107ea 0xa940038d25035a 0x3a403081b90042 0x4dc24f88768053))) (q (q (w 0x1eb44e689a3131a 0x1e8c32d80e90f46 0xe8412b8972805b 0xb44d485c103ee) (w 0x1ec03a80290446 0x11c4074855d004e 0xd4337402780c2 0x9c5ec40298b42)) (q (w 0x231c00988b30032 0x193406088691192 0xa43c68005126e 0xf7a00cc7110046) (w 0x288c54885c10742 0x13341a5870108da 0x250c35182890042 0x242c00988b31886))))))) (q (q (q (q (q (w 0x640c682a10456 0x20744c5808f01d2 0x1e3400289370182 0x18438880230052) (w 0x25cc01f80248027 0x38c1a689d90416 0x843a287c901d6 0x11c40dc855d0dea)) (q (w 0x215c42d867b0456 0x4c422884d0ece 0x1449b80290f1a 0x1c38880610046) (w 0x30440e898b011e 0x27245438014800b 0x1d243a187050027 0x312462e8b9116b2))) (q (q (w 0x231c060800100c2 0xe406080e91166 0xbc3c64001903a 0x4a000c001002b) (w 0xd3410586e70d42 0x1840608c491a22 0x207406080e90456 0x22cc000818d1886)) (q (w 0x600a80610072 0xc00884910ca1 0x4600080070e22 0x368c03f80e30039) (w 0x360038061001a 0xa7418c80090c19 0xa24071802a8013 0x1cf401f800d0012)))) (q (q (q (w 0x6e4060822b124e 0x2a1c4e0800f00c2 0x12b44f086a11392 0x112438b8905088e) (w 0x20744c5808f0022 0x2164422800517d6 0x43b3885b109a 0x1b41064009800e)) (q (w 0x3612280610372 0x17f41f4852d0b9d 0x2a1c2f9801b1b46 0x1c03089491392) (w 0x18c437c8030801f 0x1e40064011800e 0x3ac00786e70022 0x26241448245015a))) (q (q (w 0x7c6248a1f00c6 0x213442287110936 0x1c3b3885b0372 0x11c433d8061103a) (w 0x215c0608009126e 0x15c027400d8002 0x15944c48289015a 0x112422380fb0d42)) (q (w 0x24dc33d8471001a 0x215c42d81b90012 0x211442c884d0ece 0x20740028beb0002) (w 0x6060800700c2 0x5c31f8aff0005 0x4001800700ce 0x2c59740018e22))))) (w 0x30002 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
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
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h16 h31 h55 h59 h79 h84 h90 h95 h97 h103 h112 h117 h123 h125 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2569185 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3919 u79 79),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1130,Z2091,Z2968⟩,⟨⟨Z320,Z4023,Z320,Z320⟩,Z1349,Z2245,(R u63 Z3268 63)⟩,⟨⟨(R Z564 u79 79),Z4127,(R Z564 u79 79),(R Z564 u79 79)⟩,Z1529,(R Z2378 u112 112),Z3577⟩,⟨(R u16 Z781 16),(R u98 Z1840 98),(R u117 Z2733 117),Z3764⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3939,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1184,(R u34 Z2125 34),Z3071⟩,⟨⟨Z402,Z4046,Z402,Z402⟩,Z1401,Z2283,Z3333⟩,⟨⟨Z618,Z4155,Z618,Z618⟩,Z1643,Z2446,Z3619⟩,⟨(R u16 Z803 16),(R u34 Z1917 34),(R u117 Z2781 117),Z3823⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3959,(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1231 u84 84) u86 86),(R Z2191 u59 59),(R u63 Z3125 63)⟩,⟨⟨(R u65 Z447 65),(R Z4067 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u90 Z1436 90),Z2315,Z3467⟩,⟨Z652,(R u98 Z1739 98),Z2597,Z3680⟩,⟨Z940,(R Z1979 u55 55),(R Z2884 u55 55),Z3858⟩⟩,⟨⟨⟨Z282,(R Z3979 u79 79),Z282,Z282⟩,Z1280,(R Z2219 u123 123),Z3203⟩,⟨⟨Z525,(R Z4104 u103 103),Z525,Z525⟩,(R (R Z1495 u95 95) u125 125),Z2341,Z3525⟩,⟨Z715,(R (R Z1795 u97 97) u103 103),Z2654,Z3724⟩,⟨Z1025,Z2037,Z2932,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3924,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1153 u31 31) u55 55),Z2100,(R Z2990 u26 26)⟩,⟨⟨Z332,Z4028,Z332,Z332⟩,(R (R Z1366 u31 31) u59 59),Z2253,(R u63 Z3272 63)⟩,⟨⟨Z594,Z4132,Z594,Z594⟩,Z1536,(R u63 Z2385 63),Z3585⟩,⟨(R u16 Z785 16),Z1854,(R u117 Z2745 117),Z3774⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3944,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1190,(R u98 Z2145 98),Z3091⟩,⟨⟨Z406,Z4051,Z406,Z406⟩,Z1412,Z2294,Z3341⟩,⟨⟨Z630,Z4163,Z630,Z630⟩,(R (R (R Z1656 u80 80) u95 95) u128 128),(R u16 Z2454 16),Z3635⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1937 98),(R (R Z2805 u86 86) u114 114),Z3829⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3964 u79 79),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1248,Z2197,(R u63 Z3137 63)⟩,⟨⟨Z455,Z4071,Z455,Z455⟩,Z1455,(R Z2325 u125 125),Z3488⟩,⟨Z664,Z1752,(R (R Z2620 u55 55) u59 59),Z3688⟩,⟨Z963,Z2011,(R Z2906 u128 128),Z3864⟩⟩,⟨⟨⟨Z300,Z3987,Z300,Z300⟩,(R u90 (R u82 Z1322 82) 90),Z2223,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z531,(R Z4110 u103 103),Z531,Z531⟩,Z1500,Z2345,Z3540⟩,⟨(R Z720 u80 80),(R u34 Z1802 34),Z2665,Z3735⟩,⟨Z1063,Z2064,(R Z2936 u59 59),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3929,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1161,Z2109,(R u90 Z2995 90)⟩,⟨⟨(R u16 Z361 16),Z4033,(R u16 Z361 16),(R u16 Z361 16)⟩,(R Z1388 u95 95),Z2265,Z3318⟩,⟨⟨Z606,(R Z4138 u112 112),Z606,Z606⟩,(R u90 Z1545 90),(R u63 Z2394 63),Z3595⟩,⟨(R u16 Z790 16),(R u117 Z1888 117),(R (R u117 Z2751 117) u125 125),Z3791⟩⟩,⟨⟨⟨Z172,(R Z3949 u103 103),Z172,Z172⟩,Z1200,(R u98 Z2154 98),(R Z3096 u59 59)⟩,⟨⟨(R u1 Z423 1),(R Z4056 u112 112),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u90 Z1421 90),Z2300,Z3427⟩,⟨⟨Z634,Z4167,Z634,Z634⟩,(R u34 (R u1 Z1666 1) 34),(R Z2513 u53 53),Z3644⟩,⟨Z922,(R u98 Z1944 98),(R u127 (R u117 Z2843 117) 127),Z3833⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z3969 u79 79) u103 103),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u90 Z1264 90),Z2203,Z3185⟩,⟨⟨Z498,Z4077,Z498,Z498⟩,Z1466,Z2329,Z3495⟩,⟨Z671,Z1765,Z2636,Z3703⟩,⟨(R (R Z967 u81 81) u84 84),Z2017,(R Z2910 u128 128),Z3874⟩⟩,⟨⟨⟨Z309,Z4005,Z309,Z309⟩,(R u90 (R u82 Z1329 82) 90),Z2229,(R Z3228 u125 125)⟩,⟨⟨Z542,Z4114,Z542,Z542⟩,Z1509,Z2362,Z3550⟩,⟨(R u16 Z725 16),Z1824,Z2681,Z3745⟩,⟨(R (R Z1070 u81 81) u86 86),Z2070,Z2948,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3934,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1179 u95 95),(R Z2115 u97 97),Z3003⟩,⟨⟨Z392,Z4039,Z392,Z392⟩,(R (R Z1393 u95 95) u123 123),(R Z2275 u112 112),Z3324⟩,⟨⟨(R Z614 u80 80),Z4145,(R Z614 u80 80),(R Z614 u80 80)⟩,(R u16 Z1618 16),(R u63 Z2401 63),Z3603⟩,⟨(R u16 Z795 16),(R u34 Z1906 34),Z2768,Z3810⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),Z3953,(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,Z1217,Z2166,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u65 Z437 65),Z4062,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1427,Z2306,Z3462⟩,⟨Z640,(R u34 Z1723 34),(R u34 (R u18 Z2557 18) 34),Z3661⟩,⟨Z935,Z1955,Z2871,Z3847⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3973 u79 79),(R u65 Z238 65),(R u65 Z238 65)⟩,(R u90 Z1271 90),Z2211,Z3198⟩,⟨⟨Z518,(R Z4085 u112 112),Z518,Z518⟩,(R Z1471 u31 31),Z2333,Z3505⟩,⟨Z704,Z1781,(R Z2646 u123 123),Z3718⟩,⟨(R u18 Z974 18),Z2025,Z2919,Z3882⟩⟩,⟨⟨⟨Z316,Z4018,Z316,Z316⟩,(R u90 Z1337 90),Z2235,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨Z554,Z4121,Z554,Z554⟩,(R Z1521 u26 26),Z2374,Z3560⟩,⟨(R Z750 u31 31),(R u98 Z1829 98),(R (R Z2697 u84 84) u114 114),Z3760⟩,⟨(R u18 Z1087 18),Z2083,(R Z2963 u125 125),Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3920,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1135,Z2093,Z2971⟩,⟨⟨Z321,Z4024,Z321,Z321⟩,Z1355,Z2247,(R u63 Z3269 63)⟩,⟨⟨Z565,Z4129,Z565,Z565⟩,Z1530,(R Z2379 u112 112),Z3578⟩,⟨(R u16 Z782 16),(R u98 Z1841 98),(R u117 Z2736 117),Z3765⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3940 u79 79),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1186,(R u34 Z2128 34),Z3085⟩,⟨⟨(R Z403 u80 80),Z4048,(R Z403 u80 80),(R Z403 u80 80)⟩,Z1402,Z2284,Z3335⟩,⟨⟨Z621,Z4156,Z621,Z621⟩,(R (R Z1653 u80 80) u95 95),(R u16 Z2448 16),Z3620⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1922 34),(R u117 Z2782 117),Z3826⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3960,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R Z1234 u84 84) u86 86),(R Z2193 u59 59),(R u63 Z3127 63)⟩,⟨⟨(R u65 Z449 65),Z4068,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1439,Z2317,Z3469⟩,⟨Z653,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2615 u55 55) u59 59),Z3683⟩,⟨Z960,(R Z1982 u55 55),Z2897,Z3860⟩⟩,⟨⟨⟨Z288,(R Z3980 u79 79),Z288,Z288⟩,(R Z1287 u81 81),(R Z2220 u123 123),Z3220⟩,⟨⟨Z528,(R (R Z4105 u103 103) u112 112),Z528,Z528⟩,(R (R Z1496 u95 95) u125 125),Z2342,Z3536⟩,⟨Z717,Z1799,Z2655,Z3726⟩,⟨Z1037,Z2053,(R Z2933 u59 59),Z3895⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3925,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R (R Z1154 u31 31) u55 55),Z2102,(R Z2991 u26 26)⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4030,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,(R (R Z1367 u31 31) u59 59),Z2257,(R u63 Z3273 63)⟩,⟨⟨Z595,(R Z4133 u112 112),Z595,Z595⟩,(R u90 Z1538 90),(R u63 Z2388 63),Z3586⟩,⟨(R u16 Z786 16),Z1867,(R (R u117 Z2747 117) u125 125),Z3784⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3945,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1191,(R u98 Z2148 98),(R Z3092 u59 59)⟩,⟨⟨(R u1 Z417 1),(R Z4053 u103 103),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1413,Z2296,Z3384⟩,⟨⟨Z631,Z4164,Z631,Z631⟩,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2456,Z3637⟩,⟨(R u18 Z896 18),(R u98 Z1938 98),(R u127 (R u117 Z2834 117) 127),Z3830⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3965 u79 79),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1251,Z2198,(R u63 Z3140 63)⟩,⟨⟨Z486,Z4073,Z486,Z486⟩,Z1457,(R Z2326 u125 125),Z3489⟩,⟨(R Z667 u79 79),Z1754,Z2623,Z3690⟩,⟨(R (R Z964 u81 81) u84 84),Z2013,(R Z2907 u128 128),Z3866⟩⟩,⟨⟨⟨Z306,(R Z3993 u103 103),Z306,Z306⟩,(R u90 (R u82 Z1323 82) 90),Z2224,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z532,(R Z4111 u103 103),Z532,Z532⟩,Z1502,Z2351,Z3542⟩,⟨(R Z721 u80 80),(R u34 Z1810 34),Z2670,Z3737⟩,⟨(R u117 Z1064 117),Z2065,(R Z2938 u59 59),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3930,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1176 u95 95),(R Z2111 u97 97),Z2997⟩,⟨⟨Z382,Z4034,Z382,Z382⟩,(R (R Z1389 u95 95) u123 123),Z2269,Z3319⟩,⟨⟨Z611,(R Z4139 u112 112),Z611,Z611⟩,(R Z1550 u86 86),(R u63 Z2396 63),Z3596⟩,⟨(R u16 Z791 16),(R u117 Z1898 117),(R (R u117 Z2752 117) u125 125),Z3792⟩⟩,⟨⟨⟨Z174,Z3950,Z174,Z174⟩,Z1203,(R u98 Z2157 98),Z3111⟩,⟨⟨(R u1 Z424 1),Z4057,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u90 Z1423 90),Z2302,Z3441⟩,⟨Z637,(R u34 (R u1 Z1668 1) 34),(R u117 Z2525 117),Z3649⟩,⟨Z924,(R u98 Z1948 98),(R u127 (R u117 Z2847 117) 127),Z3835⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3970 u79 79),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u90 Z1265 90),Z2205,Z3194⟩,⟨⟨Z512,Z4078,Z512,Z512⟩,Z1467,Z2330,Z3496⟩,⟨(R u16 Z674 16),Z1768,(R Z2641 u123 123),Z3704⟩,⟨(R u18 Z971 18),Z2019,(R Z2911 u128 128),Z3875⟩⟩,⟨⟨⟨Z310,Z4009,Z310,Z310⟩,(R u90 (R u82 Z1331 82) 90),Z2230,(R u63 Z3232 63)⟩,⟨⟨Z546,(R Z4115 u112 112),Z546,Z546⟩,Z1510,Z2363,Z3551⟩,⟨(R u16 Z726 16),(R u98 Z1826 98),Z2690,Z3749⟩,⟨(R u18 Z1077 18),Z2076,(R (R Z2959 u123 123) u125 125),(R Z3909 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3936,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z1180 u95 95),Z2117,(R u90 Z3004 90)⟩,⟨⟨Z398,Z4040,Z398,Z398⟩,Z1394,Z2276,Z3325⟩,⟨⟨Z615,Z4147,Z615,Z615⟩,(R u16 Z1620 16),(R u63 Z2402 63),Z3604⟩,⟨(R u16 Z796 16),(R u34 Z1910 34),Z2773,Z3813⟩⟩,⟨⟨⟨Z194,Z3955,Z194,Z194⟩,Z1218,Z2170,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u65 Z441 65),Z4063,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1430,Z2307,Z3463⟩,⟨Z643,(R u34 (R Z1729 u2 2) 34),(R u34 (R u18 Z2560 18) 34),Z3665⟩,⟨Z936,Z1959,(R Z2880 u55 55),Z3848⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z3975 u79 79),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1273,Z2214,Z3199⟩,⟨⟨Z519,Z4091,Z519,Z519⟩,(R Z1473 u31 31),Z2335,Z3517⟩,⟨Z705,Z1782,Z2647,Z3719⟩,⟨(R u18 Z981 18),Z2028,Z2920,Z3883⟩⟩,⟨⟨⟨Z317,Z4019,Z317,Z317⟩,Z1341,Z2239,(R u63 Z3265 63)⟩,⟨⟨Z558,Z4122,Z558,Z558⟩,(R Z1525 u26 26),Z2375,Z3572⟩,⟨(R u16 Z778 16),(R u98 Z1836 98),(R (R Z2699 u84 84) u114 114),Z3761⟩,⟨(R u18 Z1089 18),Z2086,(R (R Z2964 u123 123) u125 125),Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3922,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1141,Z2094,Z2977⟩,⟨⟨Z322,(R Z4025 u112 112),Z322,Z322⟩,(R (R Z1363 u31 31) u59 59),Z2249,(R u63 Z3270 63)⟩,⟨⟨(R u16 Z571 16),Z4130,(R u16 Z571 16),(R u16 Z571 16)⟩,(R u90 Z1532 90),(R Z2381 u112 112),Z3579⟩,⟨(R u16 Z783 16),Z1850,(R u117 Z2738 117),Z3771⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3941,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1187,(R u34 Z2131 34),Z3086⟩,⟨⟨(R Z404 u80 80),Z4049,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1403,Z2285,Z3337⟩,⟨⟨Z622,Z4157,Z622,Z622⟩,(R (R Z1654 u95 95) u128 128),(R u16 Z2450 16),Z3632⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1932 98),(R u117 Z2787 117),Z3827⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z3961 u79 79),(R u1 Z212 1),(R u1 Z212 1)⟩,Z1235,(R Z2195 u59 59),(R u63 Z3128 63)⟩,⟨⟨(R u65 Z450 65),Z4069,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1447,Z2320,Z3472⟩,⟨Z654,Z1746,(R (R Z2616 u55 55) u59 59),Z3684⟩,⟨Z961,(R Z1983 u55 55),Z2898,Z3861⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u86 86),Z3981,(R (R Z296 u66 66) u86 86),(R (R Z296 u66 66) u86 86)⟩,(R u90 (R u82 Z1316 82) 90),(R Z2221 u123 123),Z3221⟩,⟨⟨Z529,(R Z4106 u103 103),Z529,Z529⟩,(R (R Z1497 u95 95) u125 125),Z2343,Z3538⟩,⟨(R Z718 u80 80),(R u34 Z1800 34),Z2656,Z3732⟩,⟨(R Z1046 u53 53),Z2056,(R Z2934 u59 59),Z3896⟩⟩⟩,⟨⟨⟨⟨Z88,Z3926,Z88,Z88⟩,(R (R Z1155 u31 31) u55 55),Z2103,Z2992⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4031,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1369,Z2258,(R u63 Z3274 63)⟩,⟨⟨Z599,(R Z4135 u112 112),Z599,Z599⟩,(R u90 Z1539 90),(R u63 Z2390 63),Z3589⟩,⟨(R u16 Z787 16),(R Z1877 u53 53),(R (R u117 Z2748 117) u125 125),Z3787⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3946,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1192,(R u98 Z2151 98),(R Z3093 u59 59)⟩,⟨⟨(R u1 Z420 1),Z4054,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1415 u26 26),Z2297,Z3388⟩,⟨⟨Z632,Z4165,Z632,Z632⟩,(R (R Z1658 u80 80) u128 128),Z2488,Z3639⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),(R u98 Z1942 98),(R u127 Z2837 127),Z3831⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z3966 u79 79),(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1260 u26 26),Z2200,Z3177⟩,⟨⟨Z489,Z4075,Z489,Z489⟩,Z1464,(R Z2327 u125 125),Z3491⟩,⟨(R Z668 u79 79),Z1763,Z2624,Z3691⟩,⟨(R (R Z965 u81 81) u84 84),Z2014,Z2908,Z3868⟩⟩,⟨⟨⟨Z307,Z3997,Z307,Z307⟩,(R u90 (R u82 Z1325 82) 90),Z2226,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z534,(R Z4112 u103 103),Z534,Z534⟩,Z1503,Z2354,Z3543⟩,⟨Z722,(R u34 Z1811 34),Z2678,Z3739⟩,⟨(R u117 Z1065 117),Z2067,Z2946,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z3931 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,(R Z1177 u95 95),(R Z2112 u97 97),(R u90 Z2998 90)⟩,⟨⟨Z385,Z4035,Z385,Z385⟩,(R (R Z1390 u95 95) u123 123),(R Z2270 u112 112),Z3321⟩,⟨⟨(R Z612 u80 80),(R Z4140 u112 112),(R Z612 u80 80),(R Z612 u80 80)⟩,Z1606,(R u63 Z2398 63),Z3601⟩,⟨(R u16 Z792 16),(R (R Z1900 u97 97) u103 103),Z2753,Z3794⟩⟩,⟨⟨⟨Z176,Z3951,Z176,Z176⟩,Z1208,(R u98 Z2160 98),Z3117⟩,⟨⟨(R u1 Z426 1),Z4059,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u90 Z1424 90),Z2303,Z3445⟩,⟨Z638,(R u34 (R u1 Z1669 1) 34),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3651⟩,⟨Z926,(R u98 Z1949 98),(R u127 Z2850 127),Z3837⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3971 u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u90 Z1267 90),Z2207,Z3195⟩,⟨⟨Z515,(R Z4079 u103 103),Z515,Z515⟩,(R Z1469 u31 31),Z2331,Z3500⟩,⟨(R u16 Z675 16),Z1770,(R Z2642 u123 123),Z3706⟩,⟨(R u18 Z972 18),Z2020,Z2912,Z3880⟩⟩,⟨⟨⟨Z314,Z4015,Z314,Z314⟩,(R u90 (R u82 Z1332 82) 90),Z2231,(R u63 (R (R (R Z3247 u31 31) u55 55) u59 59) 63)⟩,⟨⟨Z547,Z4116,Z547,Z547⟩,Z1515,Z2364,Z3555⟩,⟨(R u16 Z729 16),(R u98 Z1827 98),(R (R Z2695 u84 84) u114 114),Z3756⟩,⟨(R u18 Z1081 18),Z2077,(R (R Z2960 u123 123) u125 125),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3937,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z1181 u95 95),(R u34 Z2119 34),(R u90 Z3007 90)⟩,⟨⟨(R Z400 u80 80),(R Z4041 u112 112),(R Z400 u80 80),(R Z400 u80 80)⟩,Z1399,Z2281,Z3327⟩,⟨⟨(R Z616 u80 80),Z4151,(R Z616 u80 80),(R Z616 u80 80)⟩,(R u16 Z1623 16),(R u127 Z2420 127),Z3613⟩,⟨(R u16 Z797 16),(R u34 Z1911 34),(R Z2776 u53 53),Z3816⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3957,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1228,Z2174,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨(R u65 Z443 65),Z4064,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u90 Z1432 90),Z2309,Z3464⟩,⟨Z650,(R u98 Z1735 98),(R u34 (R u18 Z2561 18) 34),Z3668⟩,⟨Z937,Z1962,(R Z2881 u55 55),Z3849⟩⟩,⟨⟨⟨Z244,(R Z3977 u79 79),Z244,Z244⟩,Z1274,(R Z2217 u123 123),Z3200⟩,⟨⟨Z522,Z4095,Z522,Z522⟩,Z1481,Z2337,Z3521⟩,⟨Z706,Z1792,Z2652,Z3721⟩,⟨(R u18 Z985 18),Z2031,Z2922,Z3884⟩⟩,⟨⟨⟨Z318,Z4020,Z318,Z318⟩,Z1343,Z2240,(R u63 Z3266 63)⟩,⟨⟨(R Z559 u79 79),(R Z4124 u112 112),(R Z559 u79 79),(R Z559 u79 79)⟩,(R Z1526 u26 26),(R Z2376 u112 112),Z3574⟩,⟨(R u16 Z779 16),(R u98 Z1837 98),(R u117 Z2730 117),Z3762⟩,⟨(R u18 Z1094 18),Z2088,Z2965,Z3917⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3923,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1151 u31 31) u55 55),Z2096,(R Z2989 u26 26)⟩,⟨⟨Z329,Z4026,Z329,Z329⟩,(R (R Z1364 u31 31) u59 59),Z2252,(R u63 Z3271 63)⟩,⟨⟨Z593,Z4131,Z593,Z593⟩,(R u90 Z1533 90),Z2382,Z3582⟩,⟨(R u16 Z784 16),Z1852,(R u117 Z2739 117),Z3773⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3943,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1189,(R u34 Z2134 34),Z3087⟩,⟨⟨(R Z405 u80 80),Z4050,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1404,Z2293,Z3339⟩,⟨⟨Z628,Z4162,Z628,Z628⟩,(R (R (R Z1655 u80 80) u95 95) u128 128),(R u16 Z2453 16),Z3633⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1936 98),Z2793,Z3828⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z3963 u79 79),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1247,(R Z2196 u59 59),(R u63 Z3136 63)⟩,⟨⟨(R u65 Z452 65),(R Z4070 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1453,(R Z2323 u125 125),Z3473⟩,⟨Z663,Z1751,(R (R Z2619 u55 55) u59 59),Z3686⟩,⟨Z962,(R Z1984 u55 55),Z2901,Z3863⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u86 86),Z3985,(R (R Z298 u66 66) u86 86),(R (R Z298 u66 66) u86 86)⟩,(R u90 (R u82 Z1319 82) 90),(R Z2222 u123 123),Z3223⟩,⟨⟨Z530,(R Z4108 u103 103),Z530,Z530⟩,(R (R Z1499 u95 95) u125 125),Z2344,Z3539⟩,⟨(R Z719 u80 80),(R u34 Z1801 34),Z2664,Z3733⟩,⟨(R Z1048 u53 53),(R (R Z2058 u103 103) u112 112),(R Z2935 u59 59),(R Z3897 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z3928 u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1156,Z2106,Z2994⟩,⟨⟨Z353,Z4032,Z353,Z353⟩,Z1381,Z2259,Z3317⟩,⟨⟨Z600,(R Z4137 u112 112),Z600,Z600⟩,Z1542,(R u63 Z2392 63),Z3591⟩,⟨(R u16 Z789 16),(R u117 Z1886 117),(R (R u117 Z2750 117) u125 125),Z3789⟩⟩,⟨⟨⟨Z139,Z3947,Z139,Z139⟩,Z1197,(R u98 Z2152 98),(R Z3094 u59 59)⟩,⟨⟨(R u1 Z421 1),Z4055,(R u1 Z421 1),(R u1 Z421 1)⟩,(R Z1420 u26 26),Z2299,Z3424⟩,⟨⟨Z633,Z4166,Z633,Z633⟩,(R u34 (R u1 Z1663 1) 34),(R Z2511 u53 53),Z3641⟩,⟨Z917,(R u98 Z1943 98),(R u127 Z2841 127),Z3832⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z3967 u79 79),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u90 Z1262 90),Z2201,Z3183⟩,⟨⟨(R u90 Z497 90),Z4076,(R u90 Z497 90),(R u90 Z497 90)⟩,Z1465,(R Z2328 u125 125),Z3493⟩,⟨(R Z670 u79 79),Z1764,Z2630,Z3697⟩,⟨(R (R Z966 u81 81) u84 84),Z2016,(R Z2909 u128 128),Z3873⟩⟩,⟨⟨⟨Z308,(R Z3999 u112 112),Z308,Z308⟩,(R u90 (R u82 Z1328 82) 90),Z2228,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z541,(R Z4113 u103 103),Z541,Z541⟩,Z1504,Z2361,Z3547⟩,⟨(R Z723 u80 80),(R u34 Z1813 34),Z2679,Z3741⟩,⟨(R u117 Z1069 117),Z2068,Z2947,(R Z3906 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3932,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1178,(R Z2114 u97 97),(R u90 Z3001 90)⟩,⟨⟨Z391,(R Z4038 u103 103),Z391,Z391⟩,(R (R Z1392 u95 95) u123 123),(R Z2271 u112 112),Z3323⟩,⟨⟨(R Z613 u80 80),Z4141,(R Z613 u80 80),(R Z613 u80 80)⟩,Z1617,(R u63 Z2399 63),Z3602⟩,⟨(R u16 Z793 16),Z1905,Z2767,Z3800⟩⟩,⟨⟨⟨Z185,(R Z3952 u112 112),Z185,Z185⟩,Z1216,(R u98 Z2163 98),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨(R u65 Z434 65),Z4061,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1426,Z2304,Z3460⟩,⟨Z639,(R u34 Z1719 34),(R u34 (R u18 Z2551 18) 34),Z3654⟩,⟨Z934,(R u98 Z1950 98),Z2859,Z3842⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z3972 u79 79) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u90 Z1268 90),Z2209,Z3196⟩,⟨⟨Z516,Z4083,Z516,Z516⟩,(R Z1470 u31 31),Z2332,Z3503⟩,⟨Z702,Z1780,(R Z2645 u123 123),Z3716⟩,⟨(R u18 Z973 18),Z2021,Z2917,Z3881⟩⟩,⟨⟨⟨Z315,Z4017,Z315,Z315⟩,(R u90 (R u82 Z1334 82) 90),Z2233,(R u127 Z3260 127)⟩,⟨⟨Z548,Z4120,Z548,Z548⟩,Z1516,Z2365,Z3559⟩,⟨Z735,(R u98 Z1828 98),(R (R Z2696 u84 84) u114 114),Z3758⟩,⟨(R u18 Z1083 18),Z2080,(R (R Z2961 u123 123) u125 125),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3938,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1182,(R u34 Z2122 34),(R Z3012 u114 114)⟩,⟨⟨(R Z401 u80 80),Z4044,(R Z401 u80 80),(R Z401 u80 80)⟩,Z1400,Z2282,Z3328⟩,⟨⟨(R Z617 u80 80),Z4154,(R Z617 u80 80),(R Z617 u80 80)⟩,(R Z1628 u31 31),(R (R (R Z2430 u79 79) u103 103) u112 112),Z3614⟩,⟨(R u16 Z798 16),(R u34 Z1916 34),(R Z2778 u53 53),Z3817⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3958,(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R Z1230 u84 84) u86 86),Z2179,(R Z3123 u128 128)⟩,⟨⟨(R u65 Z446 65),Z4065,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u90 Z1433 90),Z2313,Z3465⟩,⟨Z651,(R u98 Z1736 98),Z2594,Z3670⟩,⟨Z938,Z1971,(R Z2883 u55 55),Z3854⟩⟩,⟨⟨⟨Z275,(R Z3978 u79 79),Z275,Z275⟩,Z1277,Z2218,Z3201⟩,⟨⟨Z524,(R Z4103 u103 103),Z524,Z524⟩,Z1490,Z2339,Z3524⟩,⟨Z707,(R (R Z1794 u97 97) u103 103),Z2653,Z3722⟩,⟨Z1023,Z2033,Z2931,Z3885⟩⟩,⟨⟨⟨Z319,(R Z4022 u103 103),Z319,Z319⟩,Z1344,Z2242,(R u63 Z3267 63)⟩,⟨⟨(R Z560 u79 79),Z4125,(R Z560 u79 79),(R Z560 u79 79)⟩,(R u90 Z1527 90),(R Z2377 u112 112),Z3575⟩,⟨(R u16 Z780 16),(R u98 Z1839 98),(R u117 Z2732 117),Z3763⟩,⟨Z1129,Z2089,Z2966,Z3918⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
