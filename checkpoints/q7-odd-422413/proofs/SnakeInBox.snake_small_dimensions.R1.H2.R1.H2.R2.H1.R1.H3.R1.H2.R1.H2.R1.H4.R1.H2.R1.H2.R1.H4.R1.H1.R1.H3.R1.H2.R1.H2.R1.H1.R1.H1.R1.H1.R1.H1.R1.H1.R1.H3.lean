import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2076535 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1135012671898615964) (lf 3449251) (lf 9518817198302440800262)) (node (lf 50031738740763) (lf 66526963769431) (lf 16643981342) (lf 50031738740763)) (node (lf 15637749927) (lf 15839617194) (lf 12885639232) (lf 15637749927)) (node (lf 7852171285) (lf 139104597409980) (lf 7852171285) (lf 7852171285))) (node (node (lf 92919001391241) (lf 11953940565911115726914) (lf 9664380944) (lf 92919001391241)) (node (lf 35736342749213) (lf 53332555816989) (lf 15435874339) (lf 35736342749213)) (node (lf 8633913990596238000266) (lf 202317723697200) (lf 1876163) (lf 8633913990596238000266)) (node (lf 35737953558553) (lf 3490079) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 14161207443) (lf 7315496973) (lf 126454038577176) (lf 14161207443)) (node (lf 106113677861009) (lf 8929260084949279064226) (lf 15704899690) (lf 106113677861009)) (node (lf 1450033) (lf 139104933028053) (lf 16241279062) (lf 1450033)) (node (lf 1531963) (lf 3522881) (lf 1531963) (lf 1531963))) (node (node (lf 100065692762246) (lf 7852433429) (lf 138548935098396) (lf 100065692762246)) (node (lf 100617059377319) (lf 108807751456828358694338600) (lf 133053121708086) (lf 100617059377319)) (node (lf 106114751733905) (lf 8120901689) (lf 15435874405) (lf 106114751733905)) (node (lf 68723570860061) (lf 3490145) (lf 68723570860061) (lf 68723570860061)))) (node (node (node (lf 1597575) (lf 106115557171377) (lf 3416479) (lf 1597575)) (node (lf 102264984453258) (lf 66526963769369) (lf 12214255651) (lf 102264984453258)) (node (lf 1400875) (lf 68727060930637) (lf 126456722931776) (lf 1400875)) (node (lf 11437233557518980268054) (lf 3162371) (lf 11437233557518980268054) (lf 11437233557518980268054))) (node (node (lf 2885804043) (lf 1876169) (lf 10200793112) (lf 2885804043)) (node (lf 53328528793625) (lf 68725987057693) (lf 16912769148) (lf 53328528793625)) (node (lf 11879686315) (lf 64329148424243) (lf 16241942642) (lf 11879686315)) (node (lf 106115288719529) (lf 3309861) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 86321931657363) (lf 15906611405) (lf 10469228572) (lf 86321931657363)) (node (lf 417827) (lf 958565) (lf 16912859260) (lf 417827)) (node (lf 62126769446929) (lf 991335) (lf 827482) (lf 62126769446929)) (node (lf 1414162721943142426) (lf 3342661) (lf 1414162721943142426) (lf 1414162721943142426))) (node (node (lf 84628054252200188107210772) (lf 14295916693) (lf 12482723870) (lf 84628054252200188107210772)) (node (lf 127005875314855) (lf 136904835915945) (lf 13087752250) (lf 127005875314855)) (node (lf 63225878470707) (lf 136905574121656) (lf 16913309820) (lf 63225878470707)) (node (lf 106115557187741) (lf 3342697) (lf 106115557187741) (lf 106115557187741)))) (node (node (node (lf 1335443) (lf 106115221553312) (lf 3383707) (lf 1335443)) (node (lf 6936696433977169445004) (lf 119311240331416) (lf 12886237248) (lf 6936696433977169445004)) (node (lf 102815948431499) (lf 139104127639757) (lf 136352327729216) (lf 102815948431499)) (node (lf 100617327796375) (lf 3514795) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 95118293082253) (lf 1026937276964864194) (lf 102264782405656) (lf 95118293082253)) (node (lf 53328528777241) (lf 193520556802136) (lf 1425475) (lf 53328528777241)) (node (lf 15906250925) (lf 134156727763122) (lf 16913031292) (lf 15906250925)) (node (lf 136901614297257) (lf 3359035) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 17044108140563) (lf 1646737) (lf 105563585773596) (lf 17044108140563)) (node (lf 1466531) (lf 2007269) (lf 13087719478) (lf 1466531)) (node (lf 106114751783081) (lf 942167) (lf 16643981402) (lf 106114751783081)) (node (lf 103366643826842) (lf 3293529) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 7969714099905612644488) (lf 16443482325) (lf 704542) (lf 7969714099905612644488)) (node (lf 127005338427527) (lf 9150634525732254580904) (lf 15369453626) (lf 127005338427527)) (node (lf 133602945163411) (lf 2072701) (lf 136355683172466) (lf 133602945163411)) (node (lf 139100906021021) (lf 3539307) (lf 139100906021021) (lf 139100906021021)))) (node (node (node (lf 11208417415) (lf 811075) (lf 10939924496) (lf 11208417415)) (node (lf 1288047087694561294) (lf 1558296054712582170) (lf 737315) (lf 1288047087694561294)) (node (lf 129205167055019) (lf 9298226494919463764140) (lf 737347) (lf 129205167055019)) (node (lf 100617260679318) (lf 3375389) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 1812111379) (lf 1908937) (lf 10201251864) (lf 1812111379)) (node (lf 53330676293657) (lf 1859683) (lf 1425504) (lf 53330676293657)) (node (lf 96768768688294) (lf 112434528969722038816768052) (lf 1876054) (lf 96768768688294)) (node (lf 136902151184537) (lf 3375425) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 30238650327047) (lf 63228026200147) (lf 15369207836) (lf 30238650327047)) (node (lf 1876137) (lf 127558852821158) (lf 15369420854) (lf 1876137)) (node (lf 132504104607919) (lf 712759) (lf 15435874400) (lf 132504104607919)) (node (lf 35738222026805) (lf 3318163) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 32437673631771) (lf 5839151127) (lf 15435874334) (lf 32437673631771)) (node (lf 3288670217) (lf 1630361895557480490) (lf 138550948364346) (lf 3288670217)) (node (lf 7852171315) (lf 1711436585126035516) (lf 7852171315) (lf 7852171315)) (node (lf 139100905906333) (lf 3506545) (lf 139100905906333) (lf 139100905906333))))) (node (node (node (node (lf 1138823) (lf 1441187618913452064) (lf 3187075) (lf 1138823)) (node (lf 102814874558611) (lf 53332287348761) (lf 16912449566) (lf 102814874558611)) (node (lf 12416589993) (lf 15772434602) (lf 12885688384) (lf 12416589993)) (node (lf 1499191) (lf 139104597278908) (lf 1499191) (lf 1499191))) (node (node (lf 900812294115631238) (lf 1745091) (lf 9664462864) (lf 900812294115631238)) (node (lf 53328528793629) (lf 68725718605853) (lf 15436374118) (lf 53328528793629)) (node (lf 1417261) (lf 202317723664432) (lf 15435874371) (lf 1417261)) (node (lf 66524816023607) (lf 3522847) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 12013756563) (lf 1810637) (lf 133051108442136) (lf 12013756563)) (node (lf 88521156264080) (lf 8929278099347788546210) (lf 16107552880) (lf 88521156264080)) (node (lf 62126769446957) (lf 1135041812513980628) (lf 16643981398) (lf 62126769446957)) (node (lf 1414163272303001642) (lf 3547567) (lf 1414163272303001642) (lf 1414163272303001642))) (node (node (lf 1253401) (lf 14564368595) (lf 1335326) (lf 1253401)) (node (lf 96218610196615) (lf 136905372803303) (lf 136351656640566) (lf 96218610196615)) (node (lf 132504104607913) (lf 136905641238713) (lf 15436914790) (lf 132504104607913)) (node (lf 68723839311925) (lf 3514795) (lf 68723839311925) (lf 68723839311925)))) (node (node (node (lf 1204363) (lf 106115490054320) (lf 3473789) (lf 1204363)) (node (lf 1286173) (lf 103972048106303450790821912) (lf 12215148598) (lf 1286173)) (node (lf 102816082665643) (lf 139104396091627) (lf 128655746220096) (lf 102816082665643)) (node (lf 101717107957927) (lf 3187075) (lf 101717107957927) (lf 101717107957927))) (node (node (lf 5033287691) (lf 1745101) (lf 10939990040) (lf 5033287691)) (node (lf 35736342749201) (lf 139103053717661) (lf 12215238710) (lf 35736342749201)) (node (lf 12684992683) (lf 134706483716275) (lf 16643981379) (lf 12684992683)) (node (lf 106115288719513) (lf 3326245) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 116558434312338) (lf 1974477) (lf 11678220316) (lf 116558434312338)) (node (lf 811043) (lf 1876195) (lf 102266795671606) (lf 811043)) (node (lf 106114751783085) (lf 991319) (lf 1876058) (lf 106114751783085)) (node (lf 103916399648939) (lf 3162443) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 84628054252200188107210760) (lf 14832836821) (lf 12885426206) (lf 84628054252200188107210760)) (node (lf 127004935774343) (lf 136905372803241) (lf 12482953274) (lf 127004935774343)) (node (lf 92487031301390908245950482) (lf 136905573990584) (lf 133056342933606) (lf 92487031301390908245950482)) (node (lf 139101174472891) (lf 3359083) (lf 139101174472891) (lf 139101174472891)))) (node (node (node (lf 1597587) (lf 581699) (lf 83572547584016) (lf 1597587)) (node (lf 8117414157133615939724) (lf 50033349713947) (lf 1597603) (lf 8117414157133615939724)) (node (lf 129205167038635) (lf 139104127639725) (lf 138551351017536) (lf 129205167038635)) (node (lf 101167352135846) (lf 3547567) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 918828891648401546) (lf 1646665) (lf 105563317338136) (lf 918828891648401546)) (node (lf 53328528777233) (lf 1585320401323098144) (lf 1597614) (lf 53328528777233)) (node (lf 15906349229) (lf 133605831098546) (lf 737366) (lf 15906349229)) (node (lf 136901614297241) (lf 3391803) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 30238650343447) (lf 16174882961) (lf 10469687324) (lf 30238650343447)) (node (lf 1859747) (lf 1892455) (lf 12214517814) (lf 1859747)) (node (lf 97318524493969) (lf 942135) (lf 16912449626) (lf 97318524493969)) (node (lf 103366643761306) (lf 3359067) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 7969822190145161576584) (lf 14832803989) (lf 737310) (lf 7969822190145161576584)) (node (lf 127005875298439) (lf 9150666052578913616040) (lf 126456320278586) (lf 127005875298439)) (node (lf 133603213598867) (lf 1711436585663037532) (lf 138554706460786) (lf 133603213598867)) (node (lf 106115557073053) (lf 3285391) (lf 106115557073053) (lf 106115557073053)))) (node (node (node (lf 91269532549255) (lf 1728707) (lf 11678122000) (lf 91269532549255)) (node (lf 1318945) (lf 1558295504352788506) (lf 1335386) (lf 1318945)) (node (lf 129204361715851) (lf 9298240007367613317292) (lf 1597530) (lf 129204361715851)) (node (lf 1515577) (lf 3391773) (lf 1515577) (lf 1515577))) (node (node (lf 5570453523) (lf 15638143177) (lf 10201284632) (lf 5570453523)) (node (lf 53330676293649) (lf 106994141352965631956762658) (lf 1425509) (lf 53330676293649)) (node (lf 11812593834) (lf 139104933028083) (lf 15435874390) (lf 11812593834)) (node (lf 136901614182553) (lf 3408193) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 47832447049751) (lf 116562394103954) (lf 126454307012636) (lf 47832447049751)) (node (lf 1876141) (lf 15571148966) (lf 126456051843126) (lf 1876141)) (node (lf 132503030849681) (lf 2039929) (lf 16241279072) (lf 132503030849681)) (node (lf 35738222026797) (lf 3375457) (lf 35738222026797) (lf 35738222026797))) (node (node (lf 50029859676187) (lf 12617969311018801217558) (lf 15704342558) (lf 50029859676187)) (node (lf 7046832169) (lf 130307900334251) (lf 12885450816) (lf 7046832169)) (node (lf 7852204085) (lf 139104664527069) (lf 7852204085) (lf 7852204085)) (node (lf 864795044787617948) (lf 3277173) (lf 864795044787617948) (lf 864795044787617948))))) (node (node (node (node (lf 1204359) (lf 1441187618913386528) (lf 3375485) (lf 1204359)) (node (lf 102814874558603) (lf 48934106505241) (lf 1425443) (lf 102814874558603)) (node (lf 15637815465) (lf 1941613) (lf 12885729344) (lf 15637815465)) (node (lf 3825655831) (lf 139104060407996) (lf 3825655831) (lf 3825655831))) (node (node (lf 900812294652559497) (lf 1679561) (lf 15369109520) (lf 900812294652559497)) (node (lf 18144022437905) (lf 68725987057749) (lf 16241680498) (lf 18144022437905)) (node (lf 4094042157) (lf 132506990739632) (lf 15436636262) (lf 4094042157)) (node (lf 35737953542169) (lf 3178789) (lf 35737953542169) (lf 35737953542169))) (node (node (lf 14161240211) (lf 1941709) (lf 136349643374616) (lf 14161240211)) (node (lf 105563922071696) (lf 827491) (lf 16241770610) (lf 105563922071696)) (node (lf 35737416572945) (lf 1135043461982748884) (lf 16912449622) (lf 35737416572945)) (node (lf 1414163272303001626) (lf 3178821) (lf 1414163272303001626) (lf 1414163272303001626))) (node (node (lf 48929945346069) (lf 14832804051) (lf 1425438) (lf 48929945346069)) (node (lf 127005338443943) (lf 132506789404841) (lf 138550679928886) (lf 127005338443943)) (node (lf 8855301943827363070096) (lf 136905641107641) (lf 16242221170) (lf 8855301943827363070096)) (node (lf 68723839311901) (lf 3539297) (lf 68723839311901) (lf 68723839311901)))) (node (node (node (lf 1335435) (lf 106115490054304) (lf 3506557) (lf 1335435)) (node (lf 85837127663781805736280084) (lf 136903762026649) (lf 12483584058) (lf 85837127663781805736280084)) (node (lf 96218878664843) (lf 132507057873101) (lf 131954281152576) (lf 96218878664843)) (node (lf 101717107957911) (lf 3350935) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 5033517067) (lf 1876173) (lf 11678187544) (lf 5033517067)) (node (lf 53328528793617) (lf 139103053652125) (lf 12483674170) (lf 53328528793617)) (node (lf 15906218155) (lf 134156727894226) (lf 16644595832) (lf 15906218155)) (node (lf 136902151184567) (lf 3326259) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 116558702747794) (lf 1679505) (lf 100066027552796) (lf 116558702747794)) (node (lf 1368227) (lf 1908965) (lf 105565330604086) (lf 1368227)) (node (lf 97318524526737) (lf 991287) (lf 15435874394) (lf 97318524526737)) (node (lf 102816351084699) (lf 3342667) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 101715631349911) (lf 16443449557) (lf 548894) (lf 101715631349911)) (node (lf 100617059360903) (lf 136904835670185) (lf 12482986042) (lf 100617059360903)) (node (lf 102816619585683) (lf 1121530463204868280) (lf 136354877866086) (lf 102816619585683)) (node (lf 103916399599773) (lf 3441003) (lf 103916399599773) (lf 103916399599773)))) (node (node (node (lf 873787397950750854) (lf 614467) (lf 85771570872336) (lf 873787397950750854)) (node (lf 1288047087694594070) (lf 1558296054712647754) (lf 704547) (lf 1288047087694594070)) (node (lf 129204227498123) (lf 139104396091565) (lf 704579) (lf 129204227498123)) (node (lf 101167352135830) (lf 3375385) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 11879587985) (lf 7047159881) (lf 10201096216) (lf 11879587985)) (node (lf 53330676293661) (lf 193520556802080) (lf 1425494) (lf 53330676293661)) (node (lf 97318524510375) (lf 2007157) (lf 786518) (lf 97318524510375)) (node (lf 106115288604825) (lf 3506491) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 47830836387863) (lf 131955087179920) (lf 10469720092) (lf 47830836387863)) (node (lf 10773348927599370633250) (lf 128108608643239) (lf 12214550582) (lf 10773348927599370633250)) (node (lf 132503030849705) (lf 843863) (lf 827488) (lf 132503030849705)) (node (lf 102816283967642) (lf 3391835) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 7969822190145161560200) (lf 5973401683) (lf 786462) (lf 7969822190145161560200)) (node (lf 8486322021408760414342) (lf 1630362445917470794) (lf 133053390143546) (lf 8486322021408760414342)) (node (lf 837769598262853778) (lf 1711436585663037500) (lf 138555109113976) (lf 837769598262853778)) (node (lf 139101174472877) (lf 3375473) (lf 139101174472877) (lf 139101174472877)))) (node (node (node (lf 40134926082057) (lf 1859779) (lf 105562780467216) (lf 40134926082057)) (node (lf 18144022470681) (lf 1810525) (lf 786467) (lf 18144022470681)) (node (lf 129205167022219) (lf 1974385) (lf 786499) (lf 129205167022219)) (node (lf 35737953558581) (lf 3359007) (lf 35737953558581) (lf 35737953558581))) (node (node (lf 10403111059) (lf 12175256454401242972170) (lf 10201333784) (lf 10403111059)) (node (lf 106113677893785) (lf 133606435250403) (lf 1876142) (lf 106113677893785)) (node (lf 11812593830) (lf 136905641320661) (lf 15704342614) (lf 11812593830)) (node (lf 864792845495894168) (lf 3473729) (lf 864792845495894168) (lf 864792845495894168))) (node (node (lf 100615582834823) (lf 133055068520594) (lf 133051376877596) (lf 100615582834823)) (node (lf 125355869667490) (lf 15503999142) (lf 128655075131446) (lf 125355869667490)) (node (lf 106114751766673) (lf 8121032793) (lf 16643981408) (lf 106114751766673)) (node (lf 35738222026781) (lf 3408225) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 50031738724379) (lf 1777753) (lf 16107044894) (lf 50031738724379)) (node (lf 11879653543) (lf 15839617250) (lf 13087801408) (lf 11879653543)) (node (lf 4094074901) (lf 139104664527037) (lf 4094074901) (lf 4094074901)) (node (lf 1135012671898730668) (lf 3309941) (lf 1135012671898730668) (lf 1135012671898730668))))) (node (node (node (node (lf 1335431) (lf 1441187618644951072) (lf 3391869) (lf 1335431)) (node (lf 85772310036618) (lf 66526426882073) (lf 1425571) (lf 85772310036618)) (node (lf 15637881001) (lf 68727060930667) (lf 15369502784) (lf 15637881001)) (node (lf 3691405335) (lf 1139544861982818492) (lf 3691405335) (lf 3691405335))) (node (node (lf 1812062219) (lf 1745097) (lf 85772107743256) (lf 1812062219)) (node (lf 35736342749209) (lf 68725987057741) (lf 16644333688) (lf 35736342749209)) (node (lf 7315234829) (lf 1990771) (lf 15704342595) (lf 7315234829)) (node (lf 35737953443865) (lf 3260709) (lf 35737953443865) (lf 35737953443865))) (node (node (lf 14161436819) (lf 1679501) (lf 138548666662936) (lf 14161436819)) (node (lf 105563922038928) (lf 860261) (lf 16644423800) (lf 105563922038928)) (node (lf 62126769446953) (lf 991347) (lf 786522) (lf 62126769446953)) (node (lf 1414163272302936090) (lf 3293509) (lf 1414163272302936090) (lf 1414163272302936090))) (node (node (lf 48932092846103) (lf 16443416787) (lf 12214255646) (lf 48932092846103)) (node (lf 100616656707719) (lf 136904835915977) (lf 105565599039546) (lf 100616656707719)) (node (lf 1466419) (lf 136905574121688) (lf 16644874360) (lf 1466419)) (node (lf 106115557187757) (lf 3342691) (lf 106115557187757) (lf 106115557187757)))) (node (node (node (lf 1597579) (lf 106115489988768) (lf 3539325) (lf 1597579)) (node (lf 85837127663781805736280076) (lf 136903761928345) (lf 12885426211) (lf 85837127663781805736280076)) (node (lf 129204361732267) (lf 132507057873069) (lf 133053792796736) (lf 129204361732267)) (node (lf 101717107859607) (lf 3482023) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 11476885643) (lf 1876181) (lf 100065759117336) (lf 11476885643)) (node (lf 53330676293663) (lf 121510263619740) (lf 12886327360) (lf 53330676293663)) (node (lf 12685025453) (lf 134156727894194) (lf 16912449603) (lf 12685025453)) (node (lf 101717107875993) (lf 3359031) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 1237015) (lf 1974473) (lf 102265050841116) (lf 1237015)) (node (lf 1400995) (lf 1941733) (lf 12214362166) (lf 1400995)) (node (lf 132503030849709) (lf 942183) (lf 16241279066) (lf 132503030849709)) (node (lf 103366643826858) (lf 3424599) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 6789122479188201341064) (lf 14564368533) (lf 1597470) (lf 6789122479188201341064)) (node (lf 127005875364007) (lf 8855486620552901755048) (lf 12483035194) (lf 127005875364007)) (node (lf 133603213631667) (lf 136904768684216) (lf 138553901154406) (lf 133603213631667)) (node (lf 139100906021037) (lf 3506539) (lf 139100906021037) (lf 139100906021037)))) (node (node (node (lf 1006706695) (lf 680003) (lf 9663922192) (lf 1006706695)) (node (lf 1288047087694594062) (lf 1558296054712647706) (lf 1335382) (lf 1288047087694594062)) (node (lf 102816082649227) (lf 8855504637150434525356) (lf 1597526) (lf 102816082649227)) (node (lf 101167352037526) (lf 3522841) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 792721505079361672) (lf 1777865) (lf 13087473688) (lf 792721505079361672)) (node (lf 53328528744465) (lf 193520556769312) (lf 1425498) (lf 53328528744465)) (node (lf 96768768688294) (lf 68727597867123) (lf 827478) (lf 96768768688294)) (node (lf 136902151184553) (lf 3350935) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 30238650327059) (lf 1728595) (lf 10469769244) (lf 30238650327059)) (node (lf 1417385) (lf 15571149026) (lf 12214599734) (lf 1417385)) (node (lf 106114751783057) (lf 843831) (lf 1876064) (lf 106114751783057)) (node (lf 1548349) (lf 3490139) (lf 1548349) (lf 1548349))) (node (node (lf 1269787) (lf 5973401623) (lf 1875998) (lf 1269787)) (node (lf 3825606697) (lf 1630362445917470762) (lf 136351925076026) (lf 3825606697)) (node (lf 1089973376418857106) (lf 1711436585662906428) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 139101174472861) (lf 3457393) (lf 139101174472861) (lf 139101174472861)))) (node (node (node (lf 84122371432583) (lf 696393) (lf 13087408144) (lf 84122371432583)) (node (lf 18144022470673) (lf 68725987057755) (lf 1335392) (lf 18144022470673)) (node (lf 8633859947400709554314) (lf 202317723697256) (lf 1597536) (lf 8633859947400709554314)) (node (lf 35737953558569) (lf 3408159) (lf 35737953558569) (lf 35737953558569))) (node (node (lf 12013723795) (lf 6241755211) (lf 15369175064) (lf 12013723795)) (node (lf 106113677893777) (lf 8634112179769926238370) (lf 15436464230) (lf 106113677893777)) (node (lf 11745444006) (lf 139104664576213) (lf 16107044950) (lf 11745444006)) (node (lf 1116998273120665752) (lf 3506497) (lf 1116998273120665752) (lf 1116998273120665752))) (node (node (lf 83573018345606) (lf 7852433491) (lf 136349911810076) (lf 83573018345606)) (node (lf 1368103) (lf 1908841) (lf 131953610063926) (lf 1368103)) (node (lf 132504104607917) (lf 8121032761) (lf 16912449632) (lf 132504104607917)) (node (lf 68723839311931) (lf 3473761) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 32437673615371) (lf 48934106603545) (lf 16241279006) (lf 32437673615371)) (node (lf 12416524455) (lf 129758144512170) (lf 12885606464) (lf 12416524455)) (node (lf 7852236853) (lf 139104597410012) (lf 7852236853) (lf 7852236853)) (node (lf 1135011022429847708) (lf 3342709) (lf 1135011022429847708) (lf 1135011022429847708))))))
set_option maxRecDepth 65536 in
private def p2076535 : Prog := (q (q (q (q (q (q (q (q (q (w 0xee41cec4110739 0x15e604080948aef 0xb5a1e0c3930781 0x2bc15b457b857a) (w 0x15fe1ce83da8afb 0xf6c1d8c4110761 0x66407f81948b03 0x161608082f28b07)) (q (w 0x93612682510461 0x4fa128c3930745 0xaf417e43938232 0xd241a5853a85fb) (w 0x15b41aa85428747 0xd2c25a456d8746 0xd642714587898e 0xd3426945898696))) (q (q (w 0x16362c4858b8a86 0x2ae05780ab0845 0x163e06881730029 0x43c2c8c14f0275) (w 0x4ac09683808b27 0x165e17183248b2b 0xcc22ccc0ef05b1 0x10241ee459b8676)) (q (w 0x125c00a459d880e 0xf8c1f0459f8a2e 0x168e15a83bf0b43 0xf4a2d2c57f0569) (w 0x169e1ed83d38822 0xeca2d4c3910769 0xf5a1d9c39f0812 0x126c00a45a98b52)))) (q (q (q (w 0x20c042849b8a36 0x168c10245ab89da 0x12a429880148b5b 0x13f424880148b5f) (w 0x127c28f80148923 0x13a42468014893f 0x84409781fe891b 0x3bc09c44e9841a)) (q (w 0xebe20883ae89fb 0xdfa2d8c1670389 0xf3a2d9c2cf05a2 0xd2c2ba43cf8802) (w 0xd6426644018a8a 0xd6423845b589fe 0x122c00a45b788ce 0x52c107448b89a2))) (q (q (w 0x150a2dcc1f509a3 0x16ee27f84d30346 0x6622dec35909c9 0x102420345bf81de) (w 0xe861c883a08b83 0x15722e1c10101b9 0xad22e2c5350696 0x3721c8c39107c2)) (q (w 0xe0224bc539092e 0x3722e3c2cf05a2 0x13da254c5690952 0x12022e4c4eb0696) (w 0x12022e5c4710696 0xeaa2e6c467069a 0x4fa1c6c0d5071a 0x62c09f43ab822e))))) (q (q (q (q (w 0x174608585cf839e 0x73a2e9c33b06d5 0x17560f3820b0252 0xdac1b782d10b85) (w 0xb4419745c3819a 0x176608c81388baf 0x176e27f83510a1d 0xcba2eec1590415)) (q (w 0x10241ea45df8676 0x14fc171853a8bc3 0x179607782da8bc7 0x11822f3c0ef027d) (w 0xb722f4c1df03ba 0x12cc00a45eb843a 0x8e417845ed890e 0x54409e45ef864a))) (q (q (w 0xd3c2a045f181c2 0xb441b445f386aa 0xe3c1fb45f5859a 0x12d414084c6871f) (w 0x157c151854687ef 0x4cc18045f788ae 0x8ac12a45f98256 0x10441f54255844e)) (q (w 0x92c167831887d7 0x42c09d4319864a 0xe9420183888823 0x1322fdc0d50002) (w 0xe24000426f84de 0xcd41ba40018716 0x48609481208713 0xb02127c24f0461)))) (q (q (q (w 0x4ea160c0d30596 0x4ea1c5c12b025e 0x100c1e545fd81fa 0xf16110823d078a) (w 0x6fa1e5c30706f1 0xcd41b3440381ae 0x4141b745ff85be 0x10dc21580148c03)) (q (w 0x10de0b781d48857 0xafa301c26d06fd 0xf8c1fc42bf8596 0x1816138832c87f3) (w 0x181e1b3810706d5 0x182604a857f0565 0xcca305c0550129 0x10241cf460d82de))) (q (q (w 0x184607782dc8c1f 0x1e430583b3038d 0x184e099837e8767 0x181c1bf813301b9) (w 0x185e0f282028c2b 0x83217ac30705e9 0x183c1ea4619817a 0x183e2bf82b687ab)) (q (w 0xaca2fec5fd027d 0xf8230dc2970b4e 0x5bc19743e187f2 0x37418782f287f3) (w 0xaf4181461d867a 0xccc08e81748c3f 0x2c24382bd0c3e 0x18861ab84be823b)))))) (q (q (q (q (q (w 0x25208ec11d0956 0xb9416c460f8c1e 0x37418d80e905cb 0x187c1968115067e) (w 0x8ac25e8487057a 0x188e1aa84be822b 0x47408a8625896a 0xcb415e8620822b)) (q (w 0xd34263411d867a 0xf74158411d823a 0xa7c1b984070812 0x132425c83f7096e) (w 0xcc419a833d067e 0xc1408e84ab02e2 0x121c2598115002a 0x4760f8844a822b))) (q (q (w 0xb92158c3c90441 0x3ae06e831b01d6 0x3ac06b861d05ad 0x8ac15e832d067e) (w 0x12f424381150c4a 0xc6c096830281d7 0xb962bf8094822b 0xcfe1f283c10c2d)) (q (w 0x3ac122c2450461 0x10b2075c4bd0966 0x83c25743c98366 0x452203c09b015e) (w 0xdba08ac25b0456 0x131e17482d901fe 0x98c13286150705 0x15fe188833b0462)))) (q (q (q (w 0xd6414183c90955 0x3ac13382448793 0x452122c4bd0966 0xaf4122832f008e) (w 0x12cc075857f0c4a 0xb7208ac487097a 0x12f408a82d70b0a 0xd9a08ac625057a)) (q (w 0x99c2c3824585c6 0x454186823104c6 0x189407584b3097a 0x45619d837e81d7) (w 0xa62243c10105dd 0xf1c11042998102 0x1ec08e84ac8443 0xf8c1eb411d8102))) (q (q (w 0xf5e2c081c4878f 0x189219fc33f0565 0xb021f1c0eb05fa 0x34c15f42c1843a) (w 0x5de0688176857f 0xd0a12dc21b04b5 0x34c161434385a2 0x47e067811e8587)) (q (w 0x3d212ec21b04b9 0x3440ba40f5819a 0xd16168834482eb 0xbba18bc2cf062d) (w 0xb3417942ef859a 0xc6e167831a85e7 0x482178c2cd05e1 0x85411e4121819e))))) (q (q (q (q (w 0xb1e16382e0847b 0x5aa170c2c90671 0x32c15d40c98192 0x5ae1d280d48197) (w 0x35215dc3a701a9 0x10241cd40d58752 0xe5e1e183968673 0xf4215dc3f30575)) (q (w 0xf64110439b87b2 0xe961db83ac8443 0x52066c0cd0029 0x33c00a40d381a6) (w 0x3460688014819f 0x521d3c4630029 0x129400a43a98946 0xede2538014875b))) (q (q (w 0x37200ac4190029 0x3406e4007800e 0x4600880dc801b 0x32a06ec49301b9) (w 0xafa065c2c50432 0xb2c16142c5843a 0x34e10e80d28587 0xe9a06ec52101b9)) (q (w 0x14941d443a788de 0xeb629483ac8753 0x521dbc52d076d 0x2741d94015883e) (w 0x3400380d08767 0xf4613286048787 0xf6619782670665 0x83a1f9c33d0489)))) (q (q (q (w 0x11c12d440983e6 0x4400385ec8833 0x95c198441f801a 0x124e1ea829688c7) (w 0x181c1bf8313083d 0xa5a1a0c4bd0682 0x107a1bfc07b0546 0xab4118441f897a)) (q (w 0x9ac30142ab8556 0x128e1838372855b 0x12ba252c257052d 0x8e419244a783ee) (w 0x14960b0841e8a43 0xaca296c38d07d1 0xc6a2bfc3770b3a 0xc0c075812d044a))) (q (q (w 0x25218dc2bd05fa 0x2140e945818b4a 0xc26184831e8b0b 0x2522f6c16f0325) (w 0xe341ff44938926 0x66c19a83688c07 0xf042e0820306ee 0xb8c15a83e507ba)) (q (w 0x18560d6820a8c0b 0x8c216bc2e705ad 0x149230ec28f051a 0x6e430c821103e6) (w 0x18860dc82108c33 0x812313c1df0405 0x17fc18f462983be 0x17041ef838f06e6))))))) (q (q (q (q (q (q (w 0x6c41b745ff87ba 0x18b60fc841e8c57 0x18be0b78113039d 0x189611d857b0c49) (w 0xa841c1862d0895 0x87c163462d853a 0x6cc1b5421f85c2 0x18ce0b781d08c63)) (q (w 0xe02018c031006d 0x10641974635862a 0x79c1054419865a 0x18e608282ee8c6f) (w 0xd02186c30d0461 0xc4c1c0434184ca 0x18f61f083208c77 0x149219bc33706ed))) (q (q (w 0x89c157452582ba 0x50c0a3838c8c7f 0x129e253844a8c83 0x12fa075c0eb05f9) (w 0x87a18dc3550636 0x4941c683e907fe 0x5fc18f832101f6 0x8841fe82e081f7)) (q (w 0xde407d837282ff 0x12ec18d84c1060e 0x13242618327090a 0xf742e083df071e) (w 0x87e30182e081f7 0x12ba110c33d0659 0x92c127431b8c0a 0xd5425f83f30497)))) (q (q (q (w 0x8c2127c4bd0966 0xf7e1858237055a 0x12d20b9c17303a9 0xad21f4c4c506a2) (w 0x12d41ad835501f6 0x3ac25f40fb8b0e 0x3ae1aa824f0c4a 0x75415c810905f1)) (q (w 0x1dc149816f0c1a 0x9e42bc8095095a 0xfac1f2825104ae 0x95e1ac84ab07b6) (w 0x7440eb81e90635 0x20422584ad02de 0x95c30d837f00ee 0xd541ac84bf0956))) (q (q (w 0x132415983db07a6 0xfa407d80eb0982 0x12e425a8465096e 0x3ac13e824e81d7) (w 0x12e41f480fb096a 0x149420340eb8b0e 0x2bc25780ad0836 0x112c30c858681f7)) (q (w 0x28c216841b095e 0x26c05480ad015e 0x3ae23284b901d6 0xcb420c82630681) (w 0xd5419d84bf057a 0x3ac1f484b50b0e 0x20431984ac849f 0x186c2558077023a))))) (q (q (q (q (w 0x476159825706b2 0xfdc19d83c906d5 0x93c260811d04fa 0xfa425b8465096a) (w 0x3ea08ec4b901d6 0x47405780a3094e 0x3ae25c846501d6 0x12da07dc0f305b5)) (q (w 0x3ac25c84c9053e 0xba40d88368823b 0xcec255862d049f 0xfa425a858706b2) (w 0x188c25c80eb023a 0xc8a075c4b7096a 0x7ea08ec2b707c2 0x4c41c042578266))) (q (q (w 0xc6e13683428527 0x3321a0c63d056d 0xafa1e4c0190082 0xafe08c813d01e2) (w 0x75219fc2a9067d 0x168c31443e18232 0x5ec1bb43e9853e 0x80a0f1c1e30406)) (q (w 0x122a0d2c1d9034a 0xfde26c8011001a 0x186a1fec1590271 0x1c1fb44078542) (w 0x9b4131832c87ef 0x96a216c2bd0837 0x48409f444b84c6 0x39416c4121827a)))) (q (q (q (w 0xacc2d3829488cb 0xfde26c83f6852b 0x73a204c15d0811 0x1122242c1d30086) (w 0x4b409d448b8166 0x35c0a785ee894f 0x12ce01f80d0895b 0x65a25bc0ed0241)) (q (w 0x33409f44b981de 0x4b419244bb819e 0x13062fa8566897f 0x1062186c2370619) (w 0x132620d84c38676 0xf0c18981ef0701 0x181c1b38175059a 0xcb410d80470992))) (q (q (w 0x1072264c33b065e 0x1496281846b015a 0xbfa2c3c2a90565 0xd6429942ff861e) (w 0x1c1d6430f89aa 0x1a1d6c565001a 0xeb22d3c1510296 0xf0a2f7c1510296)) (q (w 0x1232301c1510296 0x1236278800d000e 0x1c06780cd0271 0x123230cc0dd001a) (w 0x4430c448d8022 0x188e076813e8c33 0x11dc003800d074d 0x1242312c4770022)))))) (q (q (q (q (q (w 0x45c003862d8022 0x18b231ec5070216 0x18b62838007001a 0x190e19783d90689) (w 0x19160ea812b03a1 0x4e2323c2bd05b9 0x482324c10301fe 0x12b2325c13f021e)) (q (w 0xa8423044ad862a 0x3b409e464d853e 0x194618583248c9f 0x154a329c0ff0279) (w 0x115632684550552 0x1ba326c33b0701 0xc5a037c07304de 0x38c09e40738492))) (q (q (w 0xcd423140e38c4a 0x115622a85f684df 0x11ea231c1b70421 0x1cc1c1447b860e) (w 0x38c06740738702 0x4ec237810b022e 0x17de00c813c81c7 0x12ca32ac12d0c49)) (q (w 0x195e0cb81930bee 0x9c41558243055d 0xb0408782fe8487 0x121a138c1710022) (w 0xb061b4836b0476 0x9b4113848706dd 0x64a17fc2c10686 0x40c3294135826a)))) (q (q (q (w 0xe041218384890f 0x194e1a884708487 0x15ea32cc0ef0279 0xba416c465b8476) (w 0xb7408086548cbb 0x15ee17e857b057a 0xc0a32ac29d0709 0xe1a2bdc2bd0af6)) (q (w 0xbca1c3c2ab03f2 0xa1c21e42398472 0xa0c2ae42818502 0x10e2140c281088a) (w 0x842143c5350512 0x150a179c1510352 0x82a140c281050e 0x5da143c14b03ea))) (q (q (w 0xfe0cb8193007e 0x4ea32fc1f30c49 0x6dc312411b8236 0x11fe2bd847e8cc3) (w 0xc641b4826d0619 0x40409e430d86de 0xd9a331c1050633 0xb4411782cd0522)) (q (w 0x7a410642298452 0x2ec23a46658372 0xa42055c0ab082e 0xb0a05dc2250456) (w 0x86c1e4422b843a 0x2ae05585248587 0xf0a1e4c0bd0cc9 0x36c25643c38022))))) (q (q (q (q (w 0x5fe164817e895b 0xe1a160c5f50581 0x3741e1438781b6 0xafe00482be8787) (w 0x123218bc12d062d 0xb3c192448d89e2 0xf4420c4525859a 0xb1e29682c68ccb)) (q (w 0x12ea296c65f0419 0x169c00684bb8022 0x169e0a5815101ba 0x1c0068011076d) (w 0x8ac16e43b78ace 0x199e08285e48cbf 0x21a334c10b0b21 0x149430c466b807a))) (q (q (w 0x4b40e7415982b2 0x19be2d3820e8cdb 0x4de09b818b039d 0x1c006801101a5) (w 0x52c31b46718596 0x19ce0a8820a8c6f 0x83a33ac16f039d 0x640ca4677817e)) (q (w 0xd0a33cc16f0bda 0xe2c0e7434382de 0xf601e81948cf7 0x4f233ec0f305b9) (w 0x3bc0c9467f81c2 0x65c07483c28d03 0x9bc1bb4683832a 0xf1c202826f852e)))) (q (q (q (w 0xda418d836e878f 0x1a160d886708637 0x10fc00680110855 0xe0a215c43f000e) (w 0x42c242443f8c26 0x4400380ce890b 0x1a1e0b1820a8c27 0x57c34385dd083d)) (q (w 0xff420f45dd8416 0x3400380cd019e 0xd6c260801107fb 0x1a1e2ee81f501ba) (w 0xda2344c33b06d1 0x58c2ee832506fa 0xff20b1c68705d6 0xb3c18a801101ba))) (q (q (w 0x73a1bec163036e 0x7ac1c043fd83d6 0x6dc0ac841e8bbb 0x42409c415982c6) (w 0xd8c31a40df81be 0x7d40af8163064a 0x10e20acc37d02b2 0x127a029c05b00a6)) (q (w 0x16e0068011000e 0x2ce05980b10825 0x14c217805509a5 0x294054842280a7) (w 0x58e006801482bf 0xea202dc55700b5 0x158c0068011000e 0xeb600883ac86fb)))))))) (q (q (q (q (q (q (q (w 0x107e0d080a70405 0xffa31ac1ad0325 0x5e406482e1074a 0xd4c1ac85408193) (w 0xb44166836682f3 0xe960ab820e86a7 0x83a1ffc18b0271 0xd2c299415d82ba)) (q (w 0x5340a984968d0f 0xa940bd817e8d17 0xf2c1ba8203054e 0x1740cb417b860e) (w 0xfa347c0f30d1b 0x8d415b4691864e 0xa941e24235863e 0xb6016829f054e))) (q (q (w 0x125a152c1170cf5 0x20c2cf42a7821e 0x5e415e853a863f 0xd7415b43c586ae) (w 0xefc1c785a10646 0xa7c15a435d877a 0xe461c883b48d27 0xa7c04081c7838e)) (q (w 0xda234ac0af03be 0x1a54299469785c6 0x197234ac4ff0212 0x14d232ec2bd01ca) (w 0x125a34ac4710d2a 0x53c24b46998cba 0x8d40bd469b82aa 0xf042d083f5080a)))) (q (q (q (w 0xbdc1f883ef07d6 0x1a54275417b860e 0x134c1e2830285ef 0x5e426943c58a7a) (w 0xfc6057853487df 0xfd626983570a75 0x92c2be827d07e5 0xb21f9c5170a72)) (q (w 0xf2c17a817b046a 0x14541f9853f060e 0xb605783270a6e 0xae41838389065d) (w 0x16841f9802d0a7e 0xefc1f585c1071e 0xd341dc83bb077a 0x14d405782030b1a))) (q (q (w 0xb623881df09a6 0xcf428b85390495 0xb5409f417b8d2e 0xbd2125c32f06d2) (w 0xf3418480cb047a 0x190401382c707ce 0x26404a82350286 0xe3c2d082050af2)) (q (w 0x10341e0825107d6 0xdd420784050816 0x14fc183824b066a 0x14d4057818502f6) (w 0xc9c0ef84950a6e 0x67c0d1819b05a6 0xfd401685bb033a 0xf1423884ff09a6))))) (q (q (q (q (w 0x13ac26982f702f2 0xccc1ec825a804f 0x32e0a0813a805b 0x50e09d8109038d) (w 0x5ee02980bd0cdd 0xf1a0cec29f0b49 0x61c0e283b50762 0x20414f819d0af2)) (q (w 0x17042f0826e830f 0x71e0f98496833b 0x61e26981870a69 0x5ee29c817b0af1) (w 0xe741ed86930a69 0x75c0f0845302f6 0x5ee2388533030e 0x8440f981b5092d))) (q (q (w 0x13aa0c3c0bd041e 0x7120bdc02702f6 0xe2c0ff42358722 0x5440a5849683ff) (w 0xfba0c3c187047b 0x61c21c417b82f6 0x92e05180a908a6 0x9c238817b0a6a)) (q (w 0x62406f81c2804f 0x107c1dc83af0762 0xee40c2820281bf 0xed41d883a10af2) (w 0x11c42998081038a 0x77c013816709a6 0x13fc1f884eb09fe 0xaa411a417b88e2)))) (q (q (q (w 0x16020c4c1e100f2 0x92c2998081053e 0x61e238818700a6 0x114a0e2c1570ced) (w 0x11c41258189030e 0x13ac013816702f6 0x7e424b40278a6a 0x1a241a6854282f7)) (q (w 0x15140bd81050206 0xad41828654830f 0xefc1c785a10642 0x92430e41f9877a) (w 0xcec1b5864d0706 0x7e4103819b0b76 0x5040c3869b0a7e 0x151426985170a72))) (q (q (w 0x16320c3c4ff004e 0x9be1c181f98676 0x14d215cc4a50661 0xc643444187830e) (w 0x5ec163c58d0376 0xb4e0c380270a8a 0x9c17ac26f0a89 0xc26326858c85ef)) (q (w 0x4ea15cc5e10571 0xdec16384970b2a 0x61c16982f70612 0x14ca0c3c0270a8a) (w 0xe2c0fd42c78542 0x99415741fb830e 0x9bc1c082490662 0x15140c381fb03f2)))))) (q (q (q (q (q (w 0x15e42994187804e 0x81c0fdc3b9073a 0x11c426981410342 0x75c0fd820284cb) (w 0xe7a0fdc4ff09d6 0x14cc04085790572 0x7ec0fc8383053a 0x14c013854509d6)) (q (w 0x134c27f84390342 0xb120c3c18708e2 0x1a6c29f41f98622 0x9be0c383ee83f7) (w 0x7e215cc315092d 0x1a2430e832d05d2 0x5d40dd8607008e 0xcec08a838302f6))) (q (q (w 0x145c29c83ef0b1a 0x11e013826f0a8a 0xcec08a82570705 0x151402383ef0b16) (w 0x61c2a04047804e 0x134c275816702d2 0x11c4029826482d3 0x68406f41758872)) (q (w 0x5d421c84d300a6 0x75c17a40df88e2 0x5a402384ff01be 0x134c0bc84eb004e) (w 0x14d40408234808f 0x37e14e84710a66 0xac0e485a90531 0x15c02c80010052)))) (q (q (q (w 0x60408095012e 0xa5c15982590515 0xe7c1ce85e107b6 0xe6c2e985410002) (w 0x67c147816b01aa 0x14540cd85bb0346 0x18c26984950a6e 0xa627f80810466)) (q (w 0x51c21082530a7d 0x1454000816b028a 0x81c2d284950a6e 0x14cc29a85a30052) (w 0x7740ec84530556 0x145c29c80df03b6 0xa7423884ff09a6 0xa604085808003))) (q (q (w 0x14c14e85330a6a 0x13ac0b480470002 0xfc423880270a8a 0xe0a000c4ff08e2) (w 0x121c15c402b8676 0x14ec1748688808f 0x125c0db835702f2 0x15142c684d303ea)) (q (w 0xfba02bc001004e 0x15142c680570056 0xa42994027804e 0x6e40298471053a) (w 0x92c11e80570416 0x42c684eb0a6a 0x625a802708e2 0x672013c2bd0991))))) (q (q (q (q (w 0x179a014c29f0102 0xd1c2a040538212 0x2042d8802880af 0xa61dc83bb0762) (w 0xa431481410285 0x77c299829f0102 0x14d405784eb0a8a 0x1660d884968053)) (q (w 0x11c2031c10f0601 0x14ca014c4b50052 0xefc2d085350d26 0x15140ef819b0406) (w 0x14c0e1409789d6 0x14ec077819302ce 0x8141dc83b1069e 0x1504275854503be))) (q (q (w 0x14ea029c0010052 0x14c0a085f30cb2 0x425a8029012e 0x14e16f85988053) (w 0x11c2014c02909fd 0x13fc0148097815e 0x19fc24b40298a6a 0x434d8659095a)) (q (w 0x10fa06ac0290a7e 0xefc2d082b5053a 0xe1c22981dd0406 0x11c192852106c6) (w 0x145c0cd80590d36 0x1602023c00109d6 0x1e40ca804f058e 0x5ec2cf845304e2)))) (q (q (q (w 0xbac32b824301da 0x1964328811b0a42 0x145c29c830b0d36 0x1e6023800109d6) (w 0xcb420d817104b5 0x17cc19d832f0ba6 0x432c853b058a 0x14fc023807903f6)) (q (w 0x13fc29a80d508e2 0xd8408e40478052 0x5041ae820706be 0x15b400085430cb2) (w 0x12d4023853509fe 0x18e189806280f3 0x18e206ac00100b2 0x37e2e986890476))) (q (q (w 0x50e29d831d0be6 0x4f409d80e1054d 0xcec160813c828b 0x40a18144828f) (w 0x18c34c414581aa 0x3540a280ef007e 0x19342f940638002 0xffa06ac131025e)) (q (w 0x17cc19d85df0b2a 0xb14000805901aa 0x14c19140d58a76 0x19341de822b071e) (w 0x504098812f040e 0x354077813d0002 0x14e000819b00b2 0x50c0a385f30a75))))))) (q (q (q (q (q (q (w 0xb7c08e40d5863a 0x5042e9868904fa 0x35407786590cbe 0x11c03c806300a6) (w 0x13fc29a8001096a 0x13fc29a80970052 0x11e070803e8053 0x125a029c30d0649)) (q (w 0xa40d481c702ba 0x5840e340638002 0xa4031820d0422 0xd2c1a8857080c7) (w 0x35608583c280f3 0x8020a1c1170b09 0x5160e881d50256 0xb920a3c13d01d5))) (q (q (w 0x5a630d82b304f2 0x5a413a82770925 0x5ae03d860882d3 0x136a0bac2e905b5) (w 0xa420bdc35906aa 0xdac1b4826b0476 0x67e0a6813a830f 0x54c33f41a18216)) (q (w 0x37400686128347 0x177c30386708373 0xc4c18041c38676 0x7bc02d41138226) (w 0x7260f7866c838f 0xeb20b5c2a102d5 0x3340c941d58aca 0x16ca0ecc007001a)))) (q (q (q (w 0x76e116822f055e 0x11720b4c08102d1 0xf0c0e141dd86a2 0x19e4069802c8387) (w 0x4440e941f982de 0x6e079801a8223 0xc7a0fdc01f00ba 0x7b40884201810a)) (q (w 0x1c00881628223 0xc002808882c7 0x7661e181d88113 0x150a106c34306d5) (w 0x189202bc07900ae 0x16f42a2407983da 0x5ee0bd83f4845b 0x17cc29d83510ad5))) (q (q (w 0x7760ee8452845f 0x6e2119c0a308a1 0x4401642358252 0x7d4338423d8786) (w 0x28c05684148487 0x94e0fa83b68497 0x76212bc3c30059 0x105a0ecc0dd0022)) (q (w 0x115a125c24b0916 0x79c0ae409f813e 0x2bc054843282bb 0x2bc05c842884b3) (w 0x44338825684cb 0x34003849a84af 0x1a2401f426b8022 0x109a137c0e905d2))))) (q (q (q (q (w 0x1122138c0a90146 0x9c613884290162 0xff2135c54b04d5 0xa2e2e383c30372) (w 0x10520b1c42502c5 0x2ce0598427016e 0xa3e30f812d05f9 0xa5e22382830a89)) (q (w 0x118a032c0650119 0x10a214cc161017e 0x104a05bc0ad016e 0x2de05b84170152) (w 0xa9e29983550a99 0x1542155c3550add 0xd2c22942af8d0e 0x9cc02542b988be))) (q (q (w 0xf0a025c0910126 0xbb414840918982 0x24e34485d30836 0x154a031c0bf00c5) (w 0x1022139c4f90102 0xd242b540bf817e 0x62422f42c7868e 0x1ca0c4c4f70aea)) (q (w 0x7d431d40738526 0xb0619d82c08527 0x6220b1c0ad02c5 0x158a169c45f0146) (w 0xd5422942e58692 0xa0c22942ed88b6 0x21408842f5884e 0x18e03180288223)))) (q (q (q (w 0xbfa137c1b104dd 0x149402942f78bea 0x5ae051816a80a7 0x6e217fc0b5067d) (w 0x1f4203412d825a 0xc2610d832c8603 0x342185c0e10bb1 0x4d40e7430d82da)) (q (w 0x108c04f8474826b 0x7cc268409f8496 0x27604e845683e7 0x1572125c2c50c85) (w 0xf0c19741898312 0xa4c1c08671059e 0xc460a882108527 0x4d2189c10b0371))) (q (q (w 0x5b430143158786 0xc6607781930cb2 0xc7612c826508d5 0x74c0e8816d019d) (w 0x8ce119846a863f 0x8cc05a80af0891 0x124405783a6816b 0xc860aa867e8467)) (q (w 0xcca191c0e10271 0xc4a196c043008a 0xc4e09e813f0206 0x11d2026c04d00e1) (w 0x2de05b843d02be 0x118a0afc47b08f9 0xc42197c1b70c02 0x28423a4333836a)))))) (q (q (q (q (q (w 0x28605a850308ae 0x18fa05ac15b0279 0xb942b3415b844a 0x74c06a81d085cb) (w 0xbc04180ce81ab 0x34a067c6750c66 0x3940ba41d38106 0x21604281d2867f)) (q (w 0x81a088c1110019 0x2bc24040cb8196 0x2bc23341d38aba 0x40c06f434389ae) (w 0x18cc017867481bf 0x6260c48480805f 0xc221a6c13b01d5 0xecc22d4309843a))) (q (q (w 0xd3e22084f308f2 0x3aa1aec1e506ed 0xd7e10281410cb2 0x8bc0778319007d) (w 0x6b407585290aca 0x15c0bc84e10a1e 0x138432c822e807f 0x45c0bb431982f2)) (q (w 0x138407785e70326 0x5de117800b02f2 0x188c19f81290785 0x8bc07781930966) (w 0x1384294856502ee 0x8ba0bbc31902f2 0x5e427081770972 0x6c432581d482ef)))) (q (q (q (w 0xc660bc84e102ee 0x13841b0c0ef045d 0x173a1b1c31902f2 0x7541b1810b03de) (w 0x5e427081770362 0x4342f3822e86c7 0x6c40ea836306eb 0xd8e0bc84e102ee)) (q (w 0x5dc0d8837503a9 0x7521bac17909c2 0x13840bb81b10716 0x1a4c2a7437b82f2) (w 0x5dc0d984430172 0xd8c2b9803f0ab6 0xefc2d0817909c2 0x50409b84f4870f))) (q (q (w 0x66c1c382070c4e 0x5dc0d984430172 0xfc2ad817909c2 0xfe1bd83630ae6) (w 0xfc08583610631 0x5dc0d881d506ea 0x11a01fc17909c2 0xfc02b40478206)) (q (w 0xc005805e807f 0xfe01f84c48017 0x14403480390129 0x1460d881948073) (w 0x3aa05cc14f01d5 0x5de175832502aa 0xa6a18cc2db0589 0x1c25d429b87aa))))) (q (q (q (q (w 0xd862c98325801a 0xd8e0a784bf0b21 0x3aa1bac1f10055 0x20c016437b8726) (w 0xe1e151819c8107 0x4f20cfc10f033d 0xf40fc43898b4e 0x9e404a403d82de)) (q (w 0xe3e0d4867283f3 0x18dc1c783150415 0x7160f481c4862b 0x11c422980a30a69) (w 0x2c429a406380c6 0x7a40da84530872 0x125c0b0820f0422 0x18e04d806302ba))) (q (q (w 0x18c27f80970a69 0x14d4056847080c7 0xaca031c0630842 0x7b424b4097853e) (w 0x5760d084968163 0x58629e835909b9 0x3f41b4832b05b1 0x7bc32641b58206)) (q (w 0x84618283070a8a 0xa842a2837508a5 0x16321bac29d053e 0xe460bd80eb067e) (w 0x8b415a827d0bfd 0x844098864d0682 0xa3c08581610276 0x3ac0318391092e)))) (q (q (q (w 0x5ec2c684d302f2 0x75c2d642118002 0x84629a80630422 0x3540e881b500a5) (w 0x66c0eb86890cd2 0xad2029c207040a 0x1dc04a41b580c6 0x9441038053030a)) (q (w 0x178c0da83e50782 0x145c00082110a7e 0x16340bd853900c6 0x3ac269835702f2) (w 0x14ca029c53508e2 0x163429a805306ea 0x14e26981790002 0x5e6085814b0275))) (q (q (w 0x6160bc833f092d 0x42c6817b01d6 0x125a029c05309fe 0x57421041b58cd2) (w 0x13fc0da853f0292 0x42c6817b030a 0x6075839100a6 0x14e09d80fd0725)) (q (w 0x17ea078c0f1027d 0x3e400b812502fa 0x1ac103803900d2 0x140a00bc2030132) (w 0x79c09b403984b2 0x1a631b814b0216 0x832029c11900a5 0xc6c17782270476))))))))) (q (q (q (q (q (q (q (q (w 0x53c1e1409982de 0x17ac2f983a881f3 0x5b4068816f0322 0x12c0ad838481a3) (w 0x8940198317018e 0xda418d826d0522 0x68c082815506de 0x8d40e581cd0216)) (q (w 0xe4c32783890c46 0x1740c8816d02de 0x3460c685f501a2 0x10f423a80a70071) (w 0x3440754039863a 0x3461a8803e814f 0x64405383ab01d5 0x4fc0c58098814f))) (q (q (w 0x3ac08b85fd0bce 0x62c2fa83248133 0x45c190813f0b22 0xbac18d40fd801e) (w 0x3f407541178362 0x1a0c17b40998132 0xf0c0d88117032e 0x8a207ec0a702de)) (q (w 0x3aa08bc5f50366 0xe3c075411980d2 0x4640f585c70786 0x17bc1a38566824b) (w 0x5b40b780eb062a 0xd1c04841378416 0x544191409183aa 0x72c075816f0122)))) (q (q (q (w 0xeda048c119026e 0x2440d481d5068e 0x3f2048c11902de 0x2441ad81ad0982) (w 0x762048c119024a 0x3f62ea80eb01c2 0x24431a835b0982 0x3f40c94119835a)) (q (w 0xd1c0ea40fd8122 0x28c349412587f2 0x10342d084770a96 0x7a422c82a9066e) (w 0xb2c1fc81d503ae 0x17742b480d90baa 0x4de2b382d1059e 0x12f409b81350415))) (q (q (w 0x46404880fd0aae 0x36c092856681fb 0x6a408c82cb05a2 0x8240e7411981fa) (w 0x6a403486190372 0x24407e811901d6 0x246077838880d3 0x76207ec5c70746)) (q (w 0x17c40ed86190412 0x3f607e81f503ee 0x15e208cc14b094d 0x944240855100aa) (w 0x13dc092c2b307ca 0x11142dc809b00d2 0xa0407e8543053a 0x6ac0fa8119070a))))) (q (q (q (q (w 0x17c41294119850e 0x4d41c783b6826b 0xeda07ec0fd0232 0x49208cc2f303e6) (w 0x2f422285430502 0x154414f81190136 0x3f42ba806909ee 0x65402785808233)) (q (w 0xb4c06181670356 0x46422f807d053e 0x13dc07e85750aa2 0x30e240809b00d2) (w 0xec12f83290191 0x78414f83010afe 0x3040c482810077 0x117c0c1809b0186))) (q (q (w 0x3f42ba85510232 0x13a2060c06909ee 0x1a414080c38356 0x161c01d83d68193) (w 0x15d40f081830192 0x1a427b845f00fa 0xec05184808077 0x154408c845f0182)) (q (w 0x26c061403b81fa 0x2cc0ff83a480fb 0xdf203ec09b00fa 0x26c17981f30692) (w 0x1f40f986710c22 0x1f6075809b05e6 0x1894040860b092d 0xa2415983e504a2)))) (q (q (q (w 0x166417240b38856 0x2cc0d581d9059a 0x12342548671053e 0x3f401d807d0be2) (w 0x92a034c06901d6 0x4ec077818b021e 0xb1c0a580db0712 0xe2c1c4820b01de)) (q (w 0x52c06d80fd0076 0x1a607580690077 0x1f60a5838b0c29 0xd242ac403b8076) (w 0xec06d80910aba 0x17c402d403b80fa 0x45c0ec407d8076 0x9aa048c03b035a))) (q (q (w 0x1f401d80690be2 0xec2f880908077 0x7e41bf403b81d6 0x1a61e9839d00f6) (w 0xde4034857b02bd 0x3441dc83bb0b82 0x181423a407d8546 0x11ac23c81e500fa)) (q (w 0xd541dc80690902 0x16da03ec2a30696 0xd7c244409186be 0xb2417083fb0576) (w 0x78c1bc812704c2 0x1014047808d06ba 0x24403d80690732 0xa8c1a5835106b2)))))) (q (q (q (q (q (w 0x185c0f2820501ee 0x49c130821e8123 0x2341ae81e306f2 0x1a41cc8405011e) (w 0x128423c856100f6 0x185c10280f70122 0xd2c1aa835103ca 0x7403540918546)) (q (w 0x6cc13e843300aa 0x143434b82450336 0xaec17e850b060e 0xcd4170817f07f6) (w 0x9041308181060a 0x2341bc8377024e 0x123c28882a3011e 0x7603d850509f6))) (q (q (w 0xcd428584a30a19 0x8d419882bd0b2e 0x1141968051025a 0x18cc01780870cd6) (w 0x784273816f0cea 0xe64202801d03ae 0x11ac2848069072a 0x24428884cd0a0e)) (q (w 0xd6404582a300fa 0xd2c1aa835101a2 0x1a614f8168803b 0x95c31e81ed0ce9) (w 0x141c07785ed0362 0x1ee08580ea80d7 0x1f606881ed0cea 0x3ac2df82a50cd5)))) (q (q (q (w 0x5bc1b8807d028a 0xb14041407d81a2 0xbb40f6862f0c66 0x7403e80d102de) (w 0x1dc06a80ea80fb 0x35c14f85810107 0x11340f6846701b6 0xd6403e84d7003a)) (q (w 0x9e4041861a810f 0x135c14f808704ee 0x11340f680db01ae 0x1f600e835900fa) (w 0xd2c271833f02f5 0xd641fb80eb06b2 0x3bc18985ec8107 0x8f2043c2cb058a))) (q (q (w 0xb44020834500a2 0xfe4306802d07b2 0x3b4042408b82de 0xaf41c983e105da) (w 0x3ac068816f010e 0x21606883710116 0x20a043c0ff0371 0x7600e807d010a)) (q (w 0x95a03ec0e90ce1 0x20e03e84f102ea 0x3ac32c81290bcd 0xd5427983590996) (w 0x3441ac84cb0106 0xd54279834b09ee 0x18442654083803a 0x3ac1aa84f306b2))))) (q (q (q (q (w 0x156200ec01d0106 0x15bc1aa847900d2 0x1ca041c355054e 0x38407540738676) (w 0x65a045c197010b 0x3b4075408d814e 0x175a048c37b011f 0x10dc09580870ce2)) (q (w 0x66431980ff02de 0x64a053c16f032a 0x39c0d8808d811a 0x306086813e8167) (w 0xc92061c3530385 0x3a416c40c981ba 0xba416240d185d2 0x39e0f7867081bb))) (q (q (w 0x7ac14540f78706 0x11e41aa847081fb 0xd5404184f28233 0xa5c14f843a824b) (w 0x49e15b82b50506 0x276138809d0879 0x11aa05ec0bd03e5 0x11cc234848307d2)) (q (w 0x3060608120825b 0x3aa09ac1d30a21 0x45209bc09b03e6 0x105a08ac02b0266) (w 0x4b4235847d0292 0xc2c08185ec825b 0x31403740e181c2 0x113c0f284f880df)))) (q (q (q (w 0x55407c41338bd2 0xa401d800081f3 0x26c19980aa8053 0x114021859a828b) (w 0xbc08f86748087 0x5160a280b6823f 0x5260a681530c49 0x53e0dd81af0b99)) (q (w 0x187423c83490901 0xdc09e824701ca 0x11dc071804900ea 0x53c050802108de) (w 0x860a4809b0666 0xde04d820f0071 0x11d401c81e904e1 0x55c01c4037806e))) (q (q (w 0x79c3124037806e 0x2840ab8333041e 0xda024c09b006e 0x7c01840218042) (w 0x189424283a7003f 0x12403c81430292 0x8604d80370042 0x232018c33b0c0d)) (q (w 0x1794075403781d2 0x1e60d9868e8093 0x30e08a80310185 0x8c2071c1b30d19) (w 0x4720a1c42d0cb6 0x3ac14185f70282 0xb8c28682df0a06 0x144403c843301f6))))))) (q (q (q (q (q (q (w 0xec1aa85090696 0x10cc01280a50036 0x3ec17482e700f2 0xd2c28883550a12) (w 0x114200dc03b083a 0xa0c0b5812100d6 0x154281850101d6 0x11ac00d81fb0866)) (q (w 0x144428480f30c8e 0x13fc1a585db06aa 0xe200dc03b0922 0xc4c33c40258076) (w 0x98c038406b81da 0xf0c05c814680e3 0x23c08b80b30332 0x23418980ea80f3))) (q (q (w 0x1e608b80790032 0x4fc09e810b02c9 0x1e4075803b01da 0x1ac11540798166) (w 0x15b407d867d059a 0x1ae048807901d6 0x2d411c80fb0ad9 0x1ac07580ed0346)) (q (w 0x1a2c1aa837c80f3 0x68404686850cfa 0x2cc07580ed027a 0x1a035c06b00f2) (w 0xc035864b022e 0xd541a7407981da 0xca047c0290266 0x224047804b048e)))) (q (q (q (w 0x3ec34480c703fa 0x41408180470346 0x1400d803b00f2 0x424001806b0c96) (w 0x38c076813d027e 0x494014400581da 0x1600280ea8037 0x12da019c26900e1)) (q (w 0x29a023c0eb0006 0x183401680450082 0xaf4308404582de 0x1a0407c86588097) (w 0x3bc333813c80e3 0x4f4094862d00f3 0xec25780ef0bce 0x23e077808c8113))) (q (q (w 0x10f2048c647007d 0x2fc21540a584ca 0x171c04340a78532 0x5e409d813d03d6) (w 0x3f2043c1eb0416 0x3ac04381510296 0x1ce039803e810f 0xfa059c59b007d)) (q (w 0x22428440b582e6 0x2e627f85b506aa 0xe04098841101d5 0x10ca05fc67101ce) (w 0x2bc05c40a5814a 0x27a010c0ab0042 0x8431083c902ae 0x71405b40218136))))) (q (q (q (q (w 0x3ac010803904e2 0x2a4330852c8043 0x2dc09b8299014e 0xe4053c09b04e2) (w 0x55c0b18466818f 0xec31083330296 0x38e03183590136 0x2e403183590685)) (q (w 0x39e07580c701c6 0x46432c81490155 0x38c05c80af01ce 0x1962063c0c701d6) (w 0x53406440e38292 0x11400040e782a6 0xaf402b40ed8052 0xaf401f40f38ada))) (q (q (w 0x3ee2c7803e81f3 0xfa07ec32b007d 0xc9c12e41178676 0x4960b7803e823b) (w 0xfa094c33d007d 0xc9c2ed413182e2 0x5261f1803e8267 0xfa0a5c3d1007d)) (q (w 0x106401f414f87b2 0x56e20d803e82a3 0xfa0aec675007d 0x193401f415f8bda) (w 0x596344803e82c7 0xfa015c02b007d 0x67401f402d805a 0x9e013803e82cf)))) (q (q (q (w 0x15a0b6c65d007d 0xc9c1174057864e 0x5c619381dc82df 0xfa0b9c28f007d) (w 0xb0401f40938126 0x5f6149803e82eb 0xfa0bfc32d007d 0x33c01f402f805e)) (q (w 0x37e06f803e819f 0xfa0c0c257007d 0xc2401f41838986 0xf601e803e830b) (w 0xfa0c4c633007d 0xc9c18d418b8cca 0x65e1c3803e831b 0xfa0ccc221007d))) (q (q (w 0x10c01f4115822a 0x47e08f803e8087 0xfa018c031007d 0x12c01f40e181c2) (w 0x50e0a1803e8097 0xfa061c0c3007d 0x3b401f4045808a 0x3b613e836c807f)) (q (w 0x5360a9814d0019 0x113423380a309ad 0x119c05484d68147 0x7cc19983f68153) (w 0x26c0758343099a 0x2a421740a38146 0x43409d40a38146 0x3c119851e8153)))))) (q (q (q (q (q (w 0x2b400a40098012 0x9c423a400f893e 0x2b633180c8802b 0x3641be83550a71) (w 0xd6429c40c981b6 0xb2c064859909b2 0xa6a064c0eb059a 0x15b206cc5790102)) (q (w 0x36e020805f000a 0x17406984b30059 0x10410d811d01b6 0x474048804680bb) (w 0x17416e80d300d6 0x532023c2c30082 0x2a40dc405d8192 0x3ac0d1805d0276))) (q (q (w 0xd84060405d8192 0x1d40c783130302 0x17412a83210046 0x89c22580030436) (w 0x10408e825b04d2 0x324023800b01d6 0xbc41b1800c8007 0x89c12a832100e2)) (q (w 0xb14016405d8192 0x4f408d86590322 0x1b41b5805d006a 0x96c133844b0006) (w 0x2c0758041023a 0x3642774003808e 0x324126402d8a8e 0x10412a825a806b)))) (q (q (q (w 0x4fc0aa8234808f 0x32400c80eb0bee 0x1040018061008e 0x3ac07385f68033) (w 0xc02080610032 0x3c1d340038192 0x660648230801f 0x32008c0c90021)) (q (w 0x324003400d8192 0x10606483de800f 0x1a0a023c0c90c31 0x32406a405d8192) (w 0x1c6064811080db 0x8d203ac0c90301 0x3240a140918192 0x35606480e681a7))) (q (q (w 0x2056c0c90159 0x135a064c4d706b2 0x12629a83590092 0x640a582d5028d) (w 0x12417182e700e6 0xac0b182490a3e 0xae1ac85148033 0x9f414186310869)) (q (w 0x542024c02b099e 0xa7407b40d982b6 0x124001829500a2 0x85c10a81170166) (w 0x11428a81250a32 0xec27d846d015e 0xe28e802b099e 0x2bc001801d0a5d))))) (q (q (q (q (w 0x13ec28a851d08da 0x133c0e085190076 0xd2c29540038056 0x133a001c5150006) (w 0x3b2024c02b0c22 0x13c07e827b015a 0xfb425c8681079e 0x42408682f90d0a)) (q (w 0x86410a82130bce 0x133c1aa8523042e 0x149c02481210056 0x133c00180ef0096) (w 0x14541aa85230056 0x14541a5852b0962 0xc1a885148007 0x53c09880cc8007))) (q (q (w 0x6c40c6402b8446 0x15dc101404985d2 0x19fc075404b812a 0x198c0b24051820a) (w 0x93c07e8192815b 0xa9c0d880d101d2 0x6dc18840cd861e 0xe404d80eb01a3)) (q (w 0xdbc082814681b7 0x36c0dd80d70b86 0x26009800881af 0x3440758145006a) (w 0x36c06b828d01d6 0x6ec05640138136 0x6c022817a815b 0x4c056833f058a)))) (q (q (q (w 0x59400d40ad81d6 0x6ec009866300a6 0x14e07580ad02da 0x20e041801d0555) (w 0x24e04980dd02c9 0x24c07f810705b5 0x56c0c1409380a6 0x2b404982c4815b)) (q (w 0x19240a440938062 0x24c15682fb044e 0x522068c031015a 0xbec06881750272) (w 0x37c0568227055a 0x2ec049804101a6 0xc408b818500a6 0x24e11b82908083))) (q (q (w 0xc602980310082 0xd940c280d302f5 0x41c18c80530176 0x1061b280d901fe) (w 0xba41b481290125 0x106029804102f6 0x6c4098805f0115 0x17e020800500a6)) (q (w 0x6c402f80850325 0x1441b740418082 0x10ba028c0410362 0xd6426b405f86b2) (w 0x22e2ce8372810b 0x131a049c29f012e 0x144116409781f2 0x25c0bd40bb8062)))))))) (q (q (q (q (q (q (q (w 0xd6426f830702c2 0x181c19a82830126 0x24e000805f0002 0x5dc09383050115) (w 0x181c19a829f0126 0xc402080510002 0x33405d801300a6 0x4e0288001010a)) (q (w 0x7b403a40318b1a 0x9941af4041819e 0x14e1f283c10112 0xa402981df0039) (w 0x14e01d808904ca 0x47a03dc07b0d09 0xae420180cf057e 0x66c103814100f6))) (q (q (w 0xbc0ae8189007a 0x87401d81d703ca 0x191403e402f808a 0x59c0cd807702be) (w 0x494022802f0406 0xf941ee83c100a6 0xad40448265053e 0xbe14f808904ca)) (q (w 0x23201ec283056d 0x14e0d8862b0202 0x5a03dc0030561 0x80401440038006) (w 0x1f60588028802f 0x157a00ac09d0029 0x22601d8513015e 0x10402a816b08c1)))) (q (q (q (w 0x6cc0d88447052e 0x15142a985310802 0x20a045c55f00d6 0x154c2a2808b0d02) (w 0x120c07581250076 0x20c04484828107 0x9bc0d880368107 0x3400740378092)) (q (w 0x40c0484007800e 0x183a006c13d027e 0xd4421c400f8102 0xa5c14081170093) (w 0x10fc2154089887a 0x5a4214408b8c0e 0xa5c044808b053a 0x10c4140827d087a))) (q (q (w 0x5f403940918872 0x2940ac8243041e 0x22c0c586070136 0x25e05f818a8127) (w 0x10ec04986070122 0x10f414b808b0092 0x22613e82810112 0x292045c0990619)) (q (w 0xec00e4091814e 0x17c21c842900d2 0x22421e843b0872 0x22621e82810122) (w 0xa400085d1011d 0x24e08980288123 0x7bc048c09101d5 0xa0424b816f0052))))) (q (q (q (q (w 0x26614b80890506 0xe7419c80650129 0x7941af83b90776 0x191403b801705ea) (w 0x5bc32980050116 0x13fc28b80290502 0xa7c1b880010076 0x26404482830a66)) (q (w 0x14c0448283092e 0x9f414180010052 0x14d2032c0890502 0x16a032c06506a2) (w 0xe400a8137065e 0x26604d828104fa 0x19403180890506 0x27608b809680cb))) (q (q (w 0xa40298497022a 0x19c04a40af8002 0x65c1dd839f0406 0x1402082f503ca) (w 0x13fc28b806308e2 0x125c32280770076 0xa4000812500a6 0x9f414080af052e)) (q (w 0x19404482830a66 0xe340d3862680a7 0x694061807b0abe 0xb41dc829d047e) (w 0x20413a839d0926 0x127413e80550af2 0x151c13f82850aaa 0x16c091847509de)))) (q (q (q (w 0x14d401d85030026 0x14c140808900ca 0xb60298535010a 0x18e0e381c902c5) (w 0x7042a3801d0a69 0x16c031855f0076 0x194009802d024a 0x30a016c0530502)) (q (w 0xb40644063813a 0xd64051402d80a6 0x14c04c802c80cb 0x9441cb8002805b) (w 0x183c1f2807f0782 0x7c40674003807a 0x160c0df8194807b 0xf4229816b009e))) (q (q (w 0xe8c079802f0a8a 0xec016847100d6 0x14cc01f85170a86 0xfe02b8029024a) (w 0xb4157800f0b91 0x117a007c03f00aa 0x740b58083007a 0x70401d834b055e)) (q (w 0x3c0358045043a 0x15c01685cb00aa 0x163401285c5007e 0x10e41a58444801f) (w 0x75c025400f801e 0x1f4038831e804b 0x5ac0b88017006e 0x3c01680050a6a)))))) (q (q (q (q (q (w 0x145c014800102de 0xde1a8853306a2 0xf6000805900b9 0xa40f78091001d) (w 0xdc027803d007f 0x12e007816f06a2 0x5c0cd82ff08a5 0x14d40458645032a)) (q (w 0x4007802d000a 0x5e2a285170052 0xdc027803d0096 0x3c0b783510266) (w 0x140208452806f 0x14cc028853502d6 0xa4000800f005a 0xfc162403d8a2e))) (q (q (w 0x16402280170126 0x49401e804f032a 0x13fc000800f0052 0x5041a64017806e) (w 0xf62ca83c1040e 0x3e400c80810049 0xacc2a3855909de 0x62c0cd803d07ca)) (q (w 0x45c08a829d030e 0x183a012c00f005a 0x154016802f04e6 0x1a0400584b2807b) (w 0x146c00280eb0972 0x2c0cd80028017 0xf424c854909da 0x3c0b98055005a)))) (q (q (q (w 0xe741dc835e8007 0x13bc2af857903be 0x9400d80030a8e 0xd5402a80b900ea) (w 0x3c01b8051002e 0x2cc021844a8007 0xacc2a3400b80c6 0x2c0418455003a)) (q (w 0x1dc305839d07b6 0x1403a80410c8a 0x3c0288017005a 0x11410e81250382) (w 0x132a001c0370006 0x1a400e400582d2 0x6f40c381148017 0x2c116811700ea))) (q (q (w 0x4c1ac84d509ae 0x5c01b8003001e 0x5e14e81148007 0x4e407d812f039d) (w 0x194a012c10b0756 0x13f407540378006 0xf941e082070282 0xa740c382b30336)) (q (w 0x120c08b81150b2a 0x11d4007802d005e 0x4c03a85b708fe 0x11ac01b8473001e) (w 0xe400181190006 0xc3c1ac80048007 0x7d414e80190b6e 0x40438027022a))))) (q (q (q (q (w 0x5e425540058076 0xd6411680690996 0xc3c01d80010b6e 0xd440098075000a) (w 0x3c001803b0002 0xc01d8001010a 0x661a88000800b 0xc002803b02f5)) (q (w 0x4dc14c805a800b 0x3c0538015016e 0x124001c0050006 0x25c0b48430800b) (w 0x10e408b8115053a 0xc21d80a5087a 0x5600780050026 0x10e400a800b088d))) (q (q (w 0xc21d80a5087a 0x1400984290856 0x17a002c003001e 0xc21c80050076) (w 0x3bc04686908007 0x15c00180eb0366 0x43c09f40058032 0x3e0d9808e8017)) (q (w 0x5ba00ac10f0605 0x440034005800a 0x26c199809f017a 0x4ac02340078006) (w 0xccc0ab83a5069a 0xc075809b000e 0x11341508168800f 0xd6418784d70996)))) (q (q (q (w 0xb8c1b140118052 0xa41aa84f28033 0xb61aa8558804f 0x1403a800b0181) (w 0x3ac03c80eb01de 0x6a017c56d0017 0xa40b4829d022a 0xbc013801300ea)) (q (w 0xa401680050016 0x2e00582a70016 0x39423281050279 0x1407c801500ea) (w 0x6e2c48028802b 0xd6426540278016 0x6403a402f8052 0x139200cc0050026))) (q (q (w 0xd640348169002e 0x1d4042830f000a 0x9c01780130052 0xd2005c0050016) (w 0x4d200bc2c50056 0x9e00580290696 0x1d406080ef00c9 0x2c01480eb002a)) (q (w 0x5600280270026 0x67c054801701e9 0x35403a813d003e 0x240138013002a) (w 0x2c04d80a10156 0x26002800301d6 0x4bc039400b8b96 0x11fc0718659025a))))))) (q (q (q (q (w 0x6431285b7000a 0x4c004847501d6 0x2408c80050016 0x240638474802b) (w 0x6a004c0150016 0x1d2005c0090076 0x560028003017a 0x54003803b0021)) (q (w 0x24002800b0026 0x2401d85b701d6 0x3bc006815e800f 0x1c2c68009800a) (w 0x2fc056400b81d6 0x140098063022e 0x4607e867a801b 0x56085800506ce))) (q (q (w 0x32c0cd801106d1 0x9f415983e50782 0x87401282d5002a 0x42c07880b90142) (w 0x1154002801300ea 0x1c00580eb001a 0x13401981988023 0x56002800300c2)) (q (w 0x5e002817f0169 0x54037836501b1 0x5c03080c50046 0x1400980750216) (w 0x684003800301d6 0x42c078801105ae 0x1c075800f00ea 0x1400580130006)))) (q (q (q (w 0x16ac00e85ae8023 0x40e0802101e2 0x42c007800d00e2 0x3ac0f6848500da) (w 0x1c00880750006 0xe002800b0026 0x1140ae85f90589 0xb12005c10b000a)) (q (w 0x36002804501c2 0xc03a800b02f5 0x2e00280eb000e 0xc005800d0061) (w 0xe0758005000e 0x1c07580090109 0x14d401680030a6a 0x4c2c440038006))) (w 0x5e401d800100ea 0x1c001800501d6 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2076535 : (runProg 5 (evenMask 217) (s2076535,get4 s2076535 0) p2076535).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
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
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h31 h59 h71 h90 h95 h99 h101 h103 h119 h123 h125 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u104 := (R (R u103 (R (R (R Z2007 u71 71) u99 99) u101 101) 103) u119 119)
  have u111 := (R (R u103 (R (R (R Z2010 u71 71) u99 99) u101 101) 103) u119 119)
  have u40 := (R u104 Z2011 104)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u103 Z2416 103) 111) 127)
  have u109 := (R u127 (R u111 (R u103 Z2422 103) 111) 127)
  have u107 := (R u127 (R u111 (R u103 Z2425 103) 111) 127)
  have u79 := (R u127 (R u111 (R u103 Z2428 103) 111) 127)
  have good : Claims4 f s2076535 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1552 u90 90),Z3861,(R (R u1 Z18 1) u2 2)⟩,⟨Z634,Z2229,(R Z3979 u79 79),Z634⟩,⟨(R u82 Z1000 82),(R (R (R Z2750 u101 101) u119 119) u125 125),(R Z4069 u109 109),(R u82 Z1000 82)⟩,⟨(R u18 Z1308 18),(R (R Z3225 u125 125) u128 128),(R u18 Z1308 18),(R u18 Z1308 18)⟩⟩,⟨⟨Z184,(R u34 (R Z1729 u2 2) 34),(R Z3907 u107 107),Z184⟩,⟨Z780,Z2333,Z4005,Z780⟩,⟨Z1074,(R (R (R Z2883 u40 40) u55 55) u64 64),Z4090,Z1074⟩,⟨Z1400,Z3465,Z1400,Z1400⟩⟩,⟨⟨(R u65 Z447 65),(R u34 Z1924 34),Z3934,(R u65 Z447 65)⟩,⟨Z820,Z2538,(R Z4029 u23 23),Z820⟩,⟨Z1182,Z3003,(R Z4121 u107 107),Z1182⟩,⟨Z1447,Z3619,Z1447,Z1447⟩⟩,⟨⟨(R (R Z564 u79 79) u107 107),(R u34 Z2137 34),Z3960,(R (R Z564 u79 79) u107 107)⟩,⟨Z948,Z2671,Z4047,Z948⟩,⟨Z1225,(R u59 Z3081 59),Z4141,Z1225⟩,⟨Z1510,Z3762,Z1510,Z1510⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1643,Z3875,(R u65 Z27 65)⟩,⟨(R (R Z670 u79 79) u109 109),Z2242,Z3983,(R (R Z670 u79 79) u109 109)⟩,⟨Z1023,Z2767,Z4073,Z1023⟩,⟨(R Z1362 u31 31),Z3317,(R Z1362 u31 31),(R Z1362 u31 31)⟩⟩,⟨⟨(R u1 Z206 1),(R u98 Z1737 98),(R Z3919 u79 79),(R u1 Z206 1)⟩,⟨Z784,Z2345,Z4016,Z784⟩,⟨(R u82 Z1103 82),Z2922,Z4098,(R u82 Z1103 82)⟩,⟨Z1425,Z3495,Z1425,Z1425⟩⟩,⟨⟨Z486,(R u98 Z1948 98),(R Z3940 u79 79),Z486⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 (R u18 Z2561 18) 34),(R Z4033 u23 23),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1202,(R u63 (R u59 Z3023 59) 63),(R Z4125 u109 109),Z1202⟩,⟨(R (R Z1473 u31 31) u61 61),Z3641,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨Z588,(R u98 Z2152 98),(R Z3965 u79 79),Z588⟩,⟨Z952,Z2682,Z4052,Z952⟩,⟨Z1248,(R (R Z3119 u123 123) u128 128),Z4152,Z1248⟩,⟨Z1529,Z3800,Z1529,Z1529⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1657 u95 95) u128 128),Z3881,(R u65 Z31 65)⟩,⟨Z718,(R (R Z2271 u107 107) u112 112),Z3988,Z718⟩,⟨Z1057,Z2787,Z4077,Z1057⟩,⟨Z1381,Z3337,Z1381,Z1381⟩⟩,⟨⟨Z287,(R u98 (R Z1745 u66 66) 98),Z3924,Z287⟩,⟨Z790,(R (R (R Z2456 u40 40) u47 47) u64 64),(R Z4020 u23 23),Z790⟩,⟨(R u82 Z1115 82),(R (R Z2961 u123 123) u125 125),Z4102,(R u82 Z1115 82)⟩,⟨Z1429,Z3589,Z1429,Z1429⟩⟩,⟨⟨Z513,(R u104 (R u103 Z2044 103) 104),Z3946,Z513⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 (R u82 Z2587 82) 98),Z4037,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1213,(R u63 (R u59 Z3030 59) 63),(R Z4131 u109 109),Z1213⟩,⟨(R (R Z1496 u95 95) u125 125),Z3730,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z613,(R u98 Z2160 98),(R (R Z3970 u79 79) u107 107),Z613⟩,⟨Z962,Z2697,Z4058,Z962⟩,⟨Z1277,Z3177,Z4165,Z1277⟩,⟨Z1536,Z3809,Z1536,Z1536⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u34 (R u1 Z1669 1) 34),Z3899,(R u65 Z128 65)⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z2300 u47 47) u61 61),(R Z3997 u109 109),(R (R Z749 u31 31) u47 47)⟩,⟨Z1064,Z2804,(R Z4083 u109 109),Z1064⟩,⟨(R (R Z1393 u95 95) u123 123),Z3451,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z411 1),(R u104 (R u98 Z1837 98) 104),(R Z3929 u107 107),(R u1 Z411 1)⟩,⟨Z796,Z2488,(R (R Z4025 u23 23) u112 112),Z796⟩,⟨(R (R Z1177 u95 95) u119 119),Z2989,(R Z4117 u107 107),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1439,Z3614,Z1439,Z1439⟩⟩,⟨⟨Z529,Z2070,Z3954,Z529⟩,⟨(R u82 Z909 82),(R (R Z2642 u119 119) u123 123),Z4043,(R u82 Z909 82)⟩,⟨Z1217,(R u63 (R u59 Z3037 59) 63),(R Z4135 u112 112),Z1217⟩,⟨Z1501,Z3756,Z1501,Z1501⟩⟩,⟨⟨Z621,(R u59 Z2186 59),(R Z3975 u79 79),Z621⟩,⟨(R u18 Z982 18),(R (R Z2726 u55 55) u61 61),Z4064,(R u18 Z982 18)⟩,⟨(R u18 Z1297 18),(R (R Z3201 u61 61) u64 64),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z1546,Z3831,Z1546,Z1546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1629 u31 31) u64 64),Z3866,(R u65 Z24 65)⟩,⟨Z650,Z2230,(R Z3980 u79 79),Z650⟩,⟨(R u82 Z1007 82),(R (R (R Z2752 u101 101) u119 119) u125 125),(R Z4070 u112 112),(R u82 Z1007 82)⟩,⟨Z1341,(R (R Z3226 u125 125) u128 128),Z1341,Z1341⟩⟩,⟨⟨(R Z190 u66 66),(R u98 Z1732 98),(R Z3909 u112 112),(R Z190 u66 66)⟩,⟨Z781,Z2339,Z4006,Z781⟩,⟨Z1076,(R (R (R Z2884 u40 40) u55 55) u64 64),Z4091,Z1076⟩,⟨Z1401,Z3467,Z1401,Z1401⟩⟩,⟨⟨(R u65 Z449 65),(R u104 (R u98 Z1942 98) 104),Z3937,(R u65 Z449 65)⟩,⟨(R (R Z825 u79 79) u112 112),Z2539,(R Z4030 u23 23),(R (R Z825 u79 79) u112 112)⟩,⟨Z1197,(R Z3016 u90 90),(R Z4122 u107 107),Z1197⟩,⟨(R (R Z1469 u31 31) u61 61),Z3620,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨Z565,(R u98 Z2145 98),(R Z3962 u79 79),Z565⟩,⟨Z949,Z2678,Z4048,Z949⟩,⟨Z1226,Z3112,Z4142,Z1226⟩,⟨Z1513,Z3763,Z1513,Z1513⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1654 u95 95) u128 128),Z3877,(R u65 Z28 65)⟩,⟨Z671,Z2247,Z3984,Z671⟩,⟨Z1051,Z2781,Z4074,Z1051⟩,⟨Z1369,Z3318,Z1369,Z1369⟩⟩,⟨⟨(R u1 Z207 1),(R u98 Z1739 98),Z3921,(R u1 Z207 1)⟩,⟨Z785,Z2374,(R Z4017 u23 23),Z785⟩,⟨(R u82 Z1107 82),Z2947,Z4099,(R u82 Z1107 82)⟩,⟨Z1426,Z3496,Z1426,Z1426⟩⟩,⟨⟨(R (R Z509 u66 66) u90 90),(R u104 (R u103 Z2040 103) 104),(R Z3943 u23 23),(R (R Z509 u66 66) u90 90)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 (R u82 Z2577 82) 98),Z4034,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1210,(R u63 (R u59 Z3024 59) 63),(R Z4126 u109 109),Z1210⟩,⟨Z1478,Z3661,Z1478,Z1478⟩⟩,⟨⟨Z590,(R u98 Z2154 98),(R Z3966 u79 79),Z590⟩,⟨Z953,Z2691,(R Z4054 u107 107),Z953⟩,⟨Z1259,(R (R Z3120 u123 123) u128 128),Z4155,Z1259⟩,⟨Z1530,Z3801,Z1530,Z1530⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u34 (R u1 Z1663 1) 34),Z3895,(R u65 Z32 65)⟩,⟨Z721,Z2294,Z3992,Z721⟩,⟨Z1058,Z2788,Z4078,Z1058⟩,⟨(R (R Z1389 u95 95) u123 123),Z3339,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R Z296 u66 66),Z1799,Z3925,(R Z296 u66 66)⟩,⟨Z792,(R (R Z2458 u47 47) u64 64),(R Z4021 u23 23),Z792⟩,⟨(R u82 Z1120 82),(R (R Z2964 u123 123) u125 125),(R (R Z4114 u107 107) u109 109),(R u82 Z1120 82)⟩,⟨Z1430,Z3591,Z1430,Z1430⟩⟩,⟨⟨Z518,(R u104 Z2056 104),(R Z3950 u107 107),Z518⟩,⟨(R u82 (R u65 Z866 65) 82),Z2594,(R Z4039 u107 107),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1214,(R u63 (R u59 Z3031 59) 63),(R Z4132 u109 109),Z1214⟩,⟨(R (R Z1497 u95 95) u125 125),Z3733,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z616,(R u98 Z2161 98),(R (R Z3971 u79 79) u109 109),Z616⟩,⟨Z963,Z2699,Z4059,Z963⟩,⟨Z1280,(R (R Z3198 u61 61) u64 64),Z4166,Z1280⟩,⟨Z1540,Z3823,Z1540,Z1540⟩⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u99 99),(R u98 (R u65 Z1694 65) 98),(R Z3900 u23 23),(R (R Z139 u71 71) u99 99)⟩,⟨Z777,(R (R Z2302 u47 47) u61 61),(R Z3998 u109 109),Z777⟩,⟨Z1065,Z2805,(R Z4084 u109 109),Z1065⟩,⟨Z1394,Z3452,Z1394,Z1394⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1839 98),(R Z3930 u109 109),(R u1 Z426 1)⟩,⟨Z797,Z2512,(R Z4026 u23 23),Z797⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),Z2992,(R Z4118 u107 107),(R (R (R Z1179 u71 71) u95 95) u119 119)⟩,⟨Z1440,Z3615,Z1440,Z1440⟩⟩,⟨⟨Z531,(R (R Z2112 u107 107) u109 109),Z3955,Z531⟩,⟨(R u82 Z912 82),(R (R (R Z2645 u99 99) u119 119) u123 123),Z4044,(R u82 Z912 82)⟩,⟨Z1218,Z3071,(R Z4138 u112 112),Z1218⟩,⟨Z1502,Z3758,Z1502,Z1502⟩⟩,⟨⟨Z622,(R Z2192 u47 47),(R Z3976 u79 79),Z622⟩,⟨(R u18 Z983 18),Z2733,Z4065,(R u18 Z983 18)⟩,⟨(R u18 Z1303 18),Z3220,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R Z1547 u90 90),Z3847,(R Z1547 u90 90),(R Z1547 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1630 u31 31) u64 64),Z3873,(R u65 Z25 65)⟩,⟨Z652,Z2232,(R Z3981 u23 23),Z652⟩,⟨(R u82 Z1009 82),Z2753,Z4071,(R u82 Z1009 82)⟩,⟨(R u59 Z1351 59),(R (R Z3227 u125 125) u128 128),(R u59 Z1351 59),(R u59 Z1351 59)⟩⟩,⟨⟨(R Z193 u66 66),(R u98 Z1735 98),Z3911,(R Z193 u66 66)⟩,⟨Z782,Z2341,Z4012,Z782⟩,⟨(R u18 Z1087 18),(R (R Z2907 u119 119) u128 128),Z4092,(R u18 Z1087 18)⟩,⟨Z1406,Z3488,Z1406,Z1406⟩⟩,⟨⟨(R u65 Z450 65),(R u104 (R u98 Z1943 98) 104),Z3938,(R u65 Z450 65)⟩,⟨(R (R Z827 u79 79) u112 112),(R u34 (R u18 Z2551 18) 34),(R Z4031 u23 23),(R (R Z827 u79 79) u112 112)⟩,⟨Z1199,(R Z3017 u90 90),(R Z4123 u107 107),Z1199⟩,⟨(R (R Z1470 u31 31) u61 61),Z3632,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨Z569,(R u98 Z2148 98),(R (R Z3963 u23 23) u79 79),Z569⟩,⟨Z950,Z2680,Z4049,Z950⟩,⟨Z1234,Z3113,Z4148,Z1234⟩,⟨Z1516,Z3764,Z1516,Z1516⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1655 u95 95) u128 128),Z3878,(R u65 Z29 65)⟩,⟨Z694,Z2265,Z3986,Z694⟩,⟨Z1052,Z2782,Z4075,Z1052⟩,⟨Z1370,Z3328,Z1370,Z1370⟩⟩,⟨⟨(R u1 Z213 1),(R u98 Z1740 98),(R Z3922 u23 23),(R u1 Z213 1)⟩,⟨Z786,Z2375,(R Z4018 u23 23),Z786⟩,⟨(R u82 Z1109 82),(R (R Z2959 u123 123) u125 125),Z4100,(R u82 Z1109 82)⟩,⟨Z1427,Z3561,Z1427,Z1427⟩⟩,⟨⟨(R (R Z510 u66 66) u90 90),(R u104 (R u103 Z2041 103) 104),Z3944,(R (R Z510 u66 66) u90 90)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 (R u82 Z2583 82) 98),Z4035,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1211,(R u63 (R u59 Z3025 59) 63),(R Z4127 u109 109),Z1211⟩,⟨Z1490,Z3670,Z1490,Z1490⟩⟩,⟨⟨Z597,(R u98 Z2157 98),(R Z3967 u79 79),Z597⟩,⟨Z960,Z2693,(R Z4055 u109 109),Z960⟩,⟨Z1273,(R Z3121 u123 123),Z4156,Z1273⟩,⟨Z1534,Z3805,Z1534,Z1534⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u34 (R u1 Z1666 1) 34),Z3896,(R (R u65 Z34 65) u66 66)⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z2297 u47 47) u61 61),(R Z3995 u107 107),(R (R Z747 u31 31) u47 47)⟩,⟨Z1059,Z2794,(R Z4081 u107 107),Z1059⟩,⟨(R (R Z1390 u95 95) u123 123),Z3432,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u104 Z399 104),(R u34 Z1813 34),Z3926,(R u104 Z399 104)⟩,⟨Z793,(R (R (R Z2459 u40 40) u47 47) u64 64),(R (R Z4023 u23 23) u107 107),Z793⟩,⟨Z1156,Z2965,(R (R Z4115 u107 107) u112 112),Z1156⟩,⟨Z1437,Z3595,Z1437,Z1437⟩⟩,⟨⟨Z519,(R (R u104 Z2063 104) u112 112),(R Z3951 u109 109),Z519⟩,⟨(R u18 (R Z900 u2 2) 18),Z2624,(R Z4040 u109 109),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1215,(R u63 (R u59 Z3035 59) 63),(R Z4133 u112 112),Z1215⟩,⟨(R (R Z1499 u95 95) u125 125),Z3735,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z617,(R u59 Z2173 59),(R (R Z3972 u79 79) u112 112),Z617⟩,⟨Z967,(R (R Z2721 u55 55) u61 61),Z4062,Z967⟩,⟨(R Z1282 u90 90),(R (R Z3199 u61 61) u64 64),Z4167,(R Z1282 u90 90)⟩,⟨Z1541,Z3826,Z1541,Z1541⟩⟩⟩,⟨⟨⟨Z161,(R u98 (R u65 Z1695 65) 98),Z3903,Z161⟩,⟨Z778,Z2329,(R Z3999 u112 112),Z778⟩,⟨Z1069,Z2859,(R Z4085 u112 112),Z1069⟩,⟨Z1395,Z3460,Z1395,Z1395⟩⟩,⟨⟨(R u65 Z443 65),(R Z1874 u39 39),(R Z3931 u112 112),(R u65 Z443 65)⟩,⟨Z815,Z2525,(R Z4027 u23 23),Z815⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),Z2994,(R Z4119 u107 107),(R (R (R Z1180 u71 71) u95 95) u119 119)⟩,⟨(R Z1441 u90 90),Z3617,(R Z1441 u90 90),(R Z1441 u90 90)⟩⟩,⟨⟨Z546,(R (R Z2116 u107 107) u109 109),Z3958,Z546⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),(R (R (R Z2646 u99 99) u119 119) u123 123),Z4045,(R (R u82 (R Z916 u66 66) 82) u90 90)⟩,⟨Z1222,(R u59 Z3079 59),(R Z4139 u112 112),Z1222⟩,⟨Z1503,Z3759,Z1503,Z1503⟩⟩,⟨⟨Z628,Z2223,(R Z3977 u79 79),Z628⟩,⟨(R u82 Z997 82),(R (R (R Z2747 u101 101) u119 119) u125 125),Z4066,(R u82 Z997 82)⟩,⟨(R u18 Z1305 18),Z3221,(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨(R Z1548 u90 90),Z3848,(R Z1548 u90 90),(R Z1548 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1631 u31 31) u64 64),Z3874,(R u65 Z26 65)⟩,⟨(R (R Z666 u79 79) u109 109),Z2233,(R Z3982 u23 23),(R (R Z666 u79 79) u109 109)⟩,⟨(R u82 Z1011 82),Z2755,Z4072,(R u82 Z1011 82)⟩,⟨(R u59 Z1357 59),(R Z3229 u128 128),(R u59 Z1357 59),(R u59 Z1357 59)⟩⟩,⟨⟨(R u1 Z205 1),(R u98 Z1736 98),Z3918,(R u1 Z205 1)⟩,⟨Z783,Z2343,Z4014,Z783⟩,⟨(R u18 Z1095 18),Z2912,Z4093,(R u18 Z1095 18)⟩,⟨Z1411,Z3493,Z1411,Z1411⟩⟩,⟨⟨(R u65 Z452 65),(R u104 (R u98 Z1944 98) 104),Z3939,(R u65 Z452 65)⟩,⟨(R (R Z828 u79 79) u112 112),(R u34 (R u18 Z2557 18) 34),(R Z4032 u23 23),(R (R Z828 u79 79) u112 112)⟩,⟨Z1200,(R u63 (R u59 Z3019 59) 63),(R (R Z4124 u109 109) u112 112),Z1200⟩,⟨(R (R Z1471 u31 31) u61 61),Z3639,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨Z575,(R u98 Z2151 98),(R Z3964 u79 79),Z575⟩,⟨Z951,Z2681,Z4050,Z951⟩,⟨Z1235,(R (R Z3118 u123 123) u128 128),Z4150,Z1235⟩,⟨Z1528,Z3774,Z1528,Z1528⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1656 u95 95) u128 128),Z3879,(R u65 Z30 65)⟩,⟨Z695,Z2269,Z3987,Z695⟩,⟨Z1053,Z2783,Z4076,Z1053⟩,⟨Z1375,Z3335,Z1375,Z1375⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1742 98),Z3923,(R u65 Z237 65)⟩,⟨Z787,(R (R Z2377 u109 109) u112 112),(R Z4019 u23 23),Z787⟩,⟨(R u82 Z1113 82),(R (R Z2960 u123 123) u125 125),Z4101,(R u82 Z1113 82)⟩,⟨Z1428,Z3572,Z1428,Z1428⟩⟩,⟨⟨Z512,(R u104 (R u103 Z2043 103) 104),Z3945,Z512⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 (R u82 Z2586 82) 98),Z4036,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1212,(R u63 (R u59 Z3029 59) 63),(R Z4130 u109 109),Z1212⟩,⟨(R (R Z1495 u95 95) u125 125),Z3719,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z612,(R u98 Z2158 98),(R Z3968 u79 79),Z612⟩,⟨Z961,Z2696,(R Z4056 u112 112),Z961⟩,⟨Z1274,(R (R Z3122 u123 123) u128 128),Z4157,Z1274⟩,⟨Z1535,Z3808,Z1535,Z1535⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u34 (R u1 Z1668 1) 34),(R Z3897 u79 79),(R u1 Z89 1)⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z2299 u47 47) u61 61),(R Z3996 u107 107),(R (R Z748 u31 31) u47 47)⟩,⟨Z1063,Z2802,(R Z4082 u107 107),Z1063⟩,⟨(R (R Z1392 u95 95) u123 123),Z3439,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R Z400 u71 71),(R u104 (R u98 Z1836 98) 104),Z3927,(R Z400 u71 71)⟩,⟨Z795,(R (R (R Z2460 u40 40) u47 47) u64 64),(R (R Z4024 u23 23) u109 109),Z795⟩,⟨(R (R Z1176 u71 71) u95 95),Z2966,(R Z4116 u107 107),(R (R Z1176 u71 71) u95 95)⟩,⟨Z1438,Z3613,Z1438,Z1438⟩⟩,⟨⟨Z524,Z2064,(R Z3952 u112 112),Z524⟩,⟨(R u82 Z906 82),(R (R (R Z2641 u99 99) u119 119) u123 123),(R Z4041 u112 112),(R u82 Z906 82)⟩,⟨Z1216,(R u63 (R u59 Z3036 59) 63),(R Z4134 u112 112),Z1216⟩,⟨Z1500,Z3739,Z1500,Z1500⟩⟩,⟨⟨Z618,(R u59 Z2180 59),(R Z3974 u79 79),Z618⟩,⟨(R u18 Z981 18),(R (R Z2722 u55 55) u61 61),Z4063,(R u18 Z981 18)⟩,⟨(R Z1286 u90 90),(R (R Z3200 u61 61) u64 64),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z1542,Z3829,Z1542,Z1542⟩⟩⟩,⟨⟨⟨Z172,(R u34 Z1720 34),Z3905,Z172⟩,⟨Z779,Z2332,(R Z4000 u112 112),Z779⟩,⟨Z1072,(R (R (R Z2880 u40 40) u55 55) u64 64),(R Z4086 u112 112),Z1072⟩,⟨Z1399,Z3462,Z1399,Z1399⟩⟩,⟨⟨(R u65 Z446 65),(R u34 Z1910 34),Z3933,(R u65 Z446 65)⟩,⟨Z817,Z2537,(R Z4028 u23 23),Z817⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),Z2997,(R Z4120 u107 107),(R (R (R Z1181 u71 71) u95 95) u119 119)⟩,⟨(R Z1446 u90 90),Z3618,(R Z1446 u90 90),(R Z1446 u90 90)⟩⟩,⟨⟨(R (R Z560 u79 79) u107 107),(R u34 Z2125 34),Z3959,(R (R Z560 u79 79) u107 107)⟩,⟨Z917,Z2647,Z4046,Z917⟩,⟨Z1223,(R u59 Z3080 59),(R Z4140 u112 112),Z1223⟩,⟨Z1504,Z3761,Z1504,Z1504⟩⟩,⟨⟨Z632,Z2227,(R Z3978 u79 79),Z632⟩,⟨(R u82 Z998 82),(R (R Z2748 u119 119) u125 125),(R Z4068 u107 107),(R u82 Z998 82)⟩,⟨(R u18 Z1306 18),(R (R Z3224 u125 125) u128 128),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R Z1551 u90 90),Z3849,(R Z1551 u90 90),(R Z1551 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2076535 ok2076535)
