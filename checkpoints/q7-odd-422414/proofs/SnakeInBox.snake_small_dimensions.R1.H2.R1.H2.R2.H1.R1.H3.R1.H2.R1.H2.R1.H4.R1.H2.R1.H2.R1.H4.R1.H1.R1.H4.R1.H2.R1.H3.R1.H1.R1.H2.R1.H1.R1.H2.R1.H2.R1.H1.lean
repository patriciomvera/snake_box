import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 85772107743256) (lf 155655) (lf 155655)) (lf 10994736873683535806474) (lf 129207314784459) (lf 13577380161131920359472)) (node (node (lf 113811198713999) (lf 15435874339) (lf 113811198713999) (lf 113811198713999)) (lf 63225878437907) (lf 50033618231379) (lf 14020102025498824769596)) (node (node (lf 10330428900450345598984) (lf 119860592590926) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 136901614182553) (lf 14832853205) (lf 3211569)) (node (lf 35736342732825) (lf 11806208974138999439392) (lf 66528037642281) (lf 3178857))) (node (node (node (lf 4765048839) (lf 138548666662936) (lf 4765048839) (lf 4765048839)) (lf 7315267629) (lf 7315529805) (lf 134706483716307)) (node (node (lf 82209907429036952849072136) (lf 1425509) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 7852171315) (lf 6241820755) (lf 8658034801)) (node (node (lf 85232590831888008332066826) (lf 14630559834) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 103916399648923) (lf 9298154428528259072156) (lf 3522875)) (node (lf 319523) (lf 630857) (lf 59930564976683) (lf 3359091))) (node (node (node (lf 5033385995) (lf 136349911810076) (lf 5033385995) (lf 5033385995)) (lf 11879702671) (lf 12322848423588720590862) (lf 112434676543674628493180980)) (node (node (lf 12013707411) (lf 131953610063926) (lf 12013707411) (lf 12013707411)) (lf 31339772796951) (lf 1540282755446259734) (lf 3383707)) (node (node (lf 88521223397517) (lf 136354877866086) (lf 88521223397517) (lf 88521223397517)) (lf 35738221912093) (lf 106994141370980030466244642) (lf 3359055)) (node (lf 98967590600866) (lf 127007486173319) (lf 62129722712141) (lf 3187075))) (node (node (node (lf 918828891648401546) (lf 133051511095326) (lf 918828891648401546) (lf 918828891648401546)) (lf 106114751783057) (lf 114912858316945) (lf 2039929)) (node (node (lf 47830433718279) (lf 113262583201856) (lf 47830433718279) (lf 47830433718279)) (lf 66524816023607) (lf 12765570287955624935450) (lf 3490079)) (node (lf 10551960966121102983182) (lf 1581243) (lf 1612345848116068390) (lf 3391835)) (node (lf 3288670247) (lf 1908937) (lf 139104396091565) (lf 86871082516496)))) (node (node (node (node (lf 1335431) (lf 100065759117336) (lf 1335431) (lf 1335431)) (lf 129205167055019) (lf 120410416439435) (lf 132506990739632)) (node (node (lf 113810124955783) (lf 16241279011) (lf 113810124955783) (lf 113810124955783)) (lf 133602945179827) (lf 50033618214931) (lf 139104664527037)) (node (node (lf 17044376608787) (lf 131955220676686) (lf 17044376608787) (lf 17044376608787)) (lf 33539064487963) (lf 139103053766869) (lf 3359031)) (node (lf 10805829789) (lf 11806492703664302850080) (lf 136905372803303) (lf 3359083))) (node (node (node (lf 13355901063) (lf 100066027552796) (lf 13355901063) (lf 13355901063)) (lf 11611234445) (lf 15906480331) (lf 134156727894194)) (node (node (lf 7674566190327676371080) (lf 16241770610) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7852236853) (lf 14832804051) (lf 3187075)) (node (node (lf 120407060603027) (lf 133055537627226) (lf 120407060603027) (lf 120407060603027)) (lf 102816351084699) (lf 6376054863) (lf 3408193)) (node (lf 1368227) (lf 1745101) (lf 1630361895557480490) (lf 3539315))) (node (node (node (lf 11476770955) (lf 11678236702) (lf 11476770955) (lf 11476770955)) (lf 11745419407) (lf 936862535504150670) (lf 136905641320629)) (node (node (lf 14161436819) (lf 105565599039546) (lf 14161436819) (lf 14161436819)) (lf 1396146674501828630) (lf 16711852185) (lf 3211543)) (node (node (lf 8117414155484147122316) (lf 136355146301546) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 68723570745373) (lf 133056612294818) (lf 3244369)) (node (lf 10846928731713944436742) (lf 126457260597382) (lf 68727060930637) (lf 3416479))) (node (node (node (lf 43431850270731) (lf 1425571) (lf 43431850270731) (lf 43431850270731)) (lf 132503030833297) (lf 16174948559) (lf 1693423836756607032)) (node (node (lf 47832446984211) (lf 126456722931776) (lf 47832446984211) (lf 47832446984211)) (lf 66524816023605) (lf 120960977617098) (lf 3227941)) (node (lf 88521357615247) (lf 1532087) (lf 127558852821190) (lf 3342685)) (node (lf 3288670217) (lf 50033081294923) (lf 1135037413930401964) (lf 102264245534736)))) (node (node (node (node (lf 89070240874630) (lf 10201251864) (lf 89070240874630) (lf 89070240874630)) (lf 8633913991695816810658) (lf 1053955576194228362) (lf 1990771)) (node (node (lf 7600842271574581174410) (lf 16912769148) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 133602945163411) (lf 102158438002440724053245970) (lf 139104597278908)) (node (node (lf 50029725442067) (lf 14630469718) (lf 50029725442067) (lf 50029725442067)) (lf 1414163272303001642) (lf 139103053766813) (lf 3522871)) (node (lf 88521223381137) (lf 12953460897) (lf 136904835915945) (lf 3178861))) (node (node (node (lf 900812294652502150) (lf 113260167282716) (lf 900812294652502150) (lf 900812294652502150)) (lf 15906250925) (lf 15906611405) (lf 2007157)) (node (node (lf 1204243) (lf 105565330604086) (lf 1204243) (lf 1204243)) (lf 12148170901) (lf 1745045) (lf 3285391)) (node (node (lf 120407194820747) (lf 15704342629) (lf 120407194820747) (lf 120407194820747)) (lf 35738222026781) (lf 1810593) (lf 3522881)) (node (lf 368681) (lf 56630151028807) (lf 129758144512202) (lf 3342709))) (node (node (node (lf 13624270987) (lf 10603749406) (lf 13624270987) (lf 13624270987)) (lf 62126769446957) (lf 1712209) (lf 139104933028053)) (node (node (lf 86321931657363) (lf 12483076154) (lf 86321931657363) (lf 86321931657363)) (lf 12282388647) (lf 16711753881) (lf 3244315)) (node (node (lf 18144022454287) (lf 138554572243056) (lf 18144022454287) (lf 18144022454287)) (lf 139100906021045) (lf 958565) (lf 3342675)) (node (lf 127004935774343) (lf 7047094345) (lf 110016824881924623227781164) (lf 3383707))) (node (node (node (lf 43432789794823) (lf 12483584058) (lf 43432789794823) (lf 43432789794823)) (lf 7084346957107568115856) (lf 14027432081) (lf 136905574121656)) (node (node (lf 47832446984199) (lf 136352327729216) (lf 47832446984199) (lf 47832446984199)) (lf 66524279021593) (lf 120410617757850) (lf 3162407)) (node (lf 1318945) (lf 1499295) (lf 127008761233574) (lf 3260771)) (node (lf 15637749927) (lf 50033081278475) (lf 62129722695761) (lf 119856431841296)))) (node (node (node (node (lf 1543626759) (lf 128653061865496) (lf 1543626759) (lf 1543626759)) (lf 4094009387) (lf 6241755211) (lf 1666395641519816786)) (node (node (lf 26940249612303) (lf 1425475) (lf 26940249612303) (lf 26940249612303)) (lf 8929061900174174208146) (lf 133605361344659) (lf 25636634718)) (node (node (lf 50029859659795) (lf 16107044950) (lf 50029859659795) (lf 50029859659795)) (lf 12685107379) (lf 14832738461) (lf 3391803)) (node (lf 10805780625) (lf 581699) (lf 1117020816129196200) (lf 3375473))) (node (node (node (lf 1812062219) (lf 126454307012636) (lf 1812062219) (lf 1812062219)) (lf 97318524510375) (lf 44535523106831) (lf 68727329415221)) (node (node (lf 5570224147) (lf 119858981978166) (lf 5570224147) (lf 5570224147)) (lf 16443154581) (lf 47834326425623) (lf 3449251)) (node (node (lf 6862900449933387776138) (lf 16912449637) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 68723570860077) (lf 1859683) (lf 3293509)) (node (lf 1482915) (lf 56630151012359) (lf 1062978719843958954) (lf 3424633))) (node (node (node (lf 86321394720907) (lf 10604027934) (lf 86321394720907) (lf 86321394720907)) (lf 11216124826914660876304) (lf 62127843434513) (lf 1135043461982863540)) (node (node (lf 47830433718291) (lf 133053390143546) (lf 47830433718291) (lf 47830433718291)) (lf 31339772813337) (lf 51133398278171) (lf 3359007)) (node (lf 52228882915351) (lf 139101174472861) (lf 57731273252903) (lf 3473751)) (node (lf 6715398561535624495238) (lf 15638012103) (lf 139104127639757) (lf 3506559))) (node (node (node (lf 87420906365063) (lf 704547) (lf 87420906365063) (lf 87420906365063)) (lf 63225878454323) (lf 132505178546321) (lf 68727329235005)) (node (node (lf 819742003801809030) (lf 16241279043) (lf 819742003801809030) (lf 819742003801809030)) (lf 136901614297269) (lf 68725718605853) (lf 3162411)) (node (lf 18144022437905) (lf 35738222010417) (lf 62129454243881) (lf 3408231)) (node (lf 1400875) (lf 99740291179273090748661770) (lf 62129454063665) (lf 131951059927056))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 86871619387416) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129204361732267) (lf 120410282221707) (lf 132507057856721)) (node (node (lf 113810124955787) (lf 15704342563) (lf 113810124955787) (lf 113810124955787)) (lf 92484965266054652776169490) (lf 63227757764691) (lf 14020102025498287898684)) (node (node (lf 10268876937) (lf 13825253454) (lf 10268876937) (lf 10268876937)) (lf 7084382990303170461848) (lf 14832853197) (lf 3162419)) (node (lf 35736342732817) (lf 11806492703664571351088) (lf 108807456308923179341512744) (lf 3211625))) (node (node (node (lf 13355786375) (lf 86871887822876) (lf 13355786375) (lf 13355786375)) (lf 7315365933) (lf 7315628109) (lf 134706483716275)) (node (node (lf 97317584773263) (lf 15436464230) (lf 97317584773263) (lf 97317584773263)) (lf 4094107701) (lf 7852433491) (lf 8658034753)) (node (node (lf 85232590957988797898440714) (lf 126458467762266) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 12550824107) (lf 6376087639) (lf 3277117)) (node (lf 352291) (lf 11953940565911115726914) (lf 1630362445917470794) (lf 3391859))) (node (node (node (lf 5033517067) (lf 138548935098396) (lf 5033517067) (lf 5033517067)) (lf 11745452199) (lf 12322848423038629232654) (lf 112434676557187076642734132)) (node (node (lf 14161191059) (lf 133053121708086) (lf 14161191059) (lf 14161191059)) (lf 30239992635415) (lf 12617996332616565440534) (lf 3211535)) (node (node (lf 103914654638235) (lf 138553901154406) (lf 103914654638235) (lf 103914654638235)) (lf 68723839311917) (lf 133606435250403) (lf 3440975)) (node (lf 1368103) (lf 126457663258823) (lf 62129722712109) (lf 3219847))) (node (node (node (lf 918828892453707914) (lf 136350046027806) (lf 918828892453707914) (lf 918828892453707914)) (lf 132504104607919) (lf 14027448521) (lf 66528306077753)) (node (node (lf 47832447000599) (lf 12885606464) (lf 47832447000599) (lf 47832447000599)) (lf 66524279136297) (lf 12765570287405265141786) (lf 3522847)) (node (lf 10551960966121102950414) (lf 1581239) (lf 1612345298024710182) (lf 3440987)) (node (lf 3825541159) (lf 1646729) (lf 132507057627309) (lf 9663963152)))) (node (node (node (node (lf 1204363) (lf 102264782405656) (lf 1204363) (lf 1204363)) (lf 129204361715851) (lf 129206509461643) (lf 132506990543024)) (node (node (lf 113811198697607) (lf 16643981347) (lf 113811198697607) (lf 113811198697607)) (lf 133603213615283) (lf 63227757748243) (lf 139104127525053)) (node (node (lf 32437673631771) (lf 133054732320846) (lf 32437673631771) (lf 32437673631771)) (lf 33539064422427) (lf 121510733455517) (lf 3408183)) (node (lf 10805829785) (lf 12953559217) (lf 132506789404873) (lf 3391851))) (node (node (node (lf 13356032135) (lf 102265050841116) (lf 13356032135) (lf 13356032135)) (lf 15906218155) (lf 13758980237) (lf 134156727763122)) (node (node (lf 7674638247921714299016) (lf 16644423800) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 7852171285) (lf 16443416787) (lf 3195139)) (node (node (lf 120407060603019) (lf 136354072559706) (lf 120407060603019) (lf 120407060603019)) (lf 1548349) (lf 6376054815) (lf 3440961)) (node (lf 1400995) (lf 14228750536) (lf 130307900334283) (lf 3178869))) (node (node (node (lf 13624254603) (lf 100066161770526) (lf 13624254603) (lf 13624254603)) (lf 792729753094504590) (lf 114363102478478) (lf 139104664576213)) (node (node (lf 7748434236364146507923) (lf 113262180548666) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1396146674501730326) (lf 2040009) (lf 3375385)) (node (node (lf 8117414157133615890572) (lf 138554169589866) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 95509714816837451367415836) (lf 827491) (lf 3162451)) (node (lf 10847144904496058220550) (lf 1646665) (lf 68727060930605) (lf 3441021))) (node (node (node (lf 17043571204103) (lf 12214255651) (lf 17043571204103) (lf 17043571204103)) (lf 132504104607913) (lf 14027448465) (lf 1693423836756508728)) (node (node (lf 30238650327047) (lf 128655746220096) (lf 30238650327047) (lf 30238650327047)) (lf 35737953443865) (lf 990912328639266970) (lf 3260709)) (node (lf 10805829787) (lf 1532079) (lf 127558852821158) (lf 3318163)) (node (lf 7046832169) (lf 58829174317131) (lf 1135039063399170220) (lf 105562780467216)))) (node (node (node (node (lf 1105927) (lf 119856968712216) (lf 1105927) (lf 1105927)) (lf 8633913990596238000266) (lf 1053962173263995018) (lf 64329148555347)) (node (node (lf 7600842271574581174406) (lf 12215238710) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 133603213598867) (lf 133605361361107) (lf 139104060407996)) (node (node (lf 32437539397643) (lf 827478) (lf 32437539397643) (lf 32437539397643)) (lf 1414163272303001626) (lf 16980353237) (lf 3178809)) (node (lf 10805813401) (lf 106115557171361) (lf 136905372803273) (lf 3244397))) (node (node (node (lf 900812294652559497) (lf 10469687324) (lf 900812294652559497) (lf 900812294652559497)) (lf 12684992653) (lf 15906480269) (lf 68727597867123)) (node (node (lf 1812111379) (lf 12214362166) (lf 1812111379) (lf 1812111379)) (lf 16443154611) (lf 16443482325) (lf 3293443)) (node (node (lf 120409073901723) (lf 16107044965) (lf 120409073901723) (lf 120409073901723)) (lf 68723839311931) (lf 14832771233) (lf 3547567)) (node (lf 10773348927599370633250) (lf 56630687899719) (lf 129758144512170) (lf 3252619))) (node (node (node (lf 11476885643) (lf 113260301500446) (lf 11476885643) (lf 11476885643)) (lf 35737416572945) (lf 62127843434573) (lf 139104933028021)) (node (node (lf 954862087250813074) (lf 126456320278586) (lf 954862087250813074) (lf 954862087250813074)) (lf 12282388631) (lf 136353670561944) (lf 3277083)) (node (node (lf 18144022421519) (lf 136355683172466) (lf 18144022421519) (lf 18144022421519)) (lf 139100906021021) (lf 1892455) (lf 3359063)) (node (lf 127005875364007) (lf 7047028745) (lf 139104396091627) (lf 3408255))) (node (node (node (lf 9961593089371192508422) (lf 12885426211) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 1466419) (lf 132505178579089) (lf 2072701)) (node (node (lf 84023517546404981246148614) (lf 138551351017536) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 94298575369917379513745432) (lf 1810525) (lf 3211559)) (node (lf 18144022470681) (lf 1433759) (lf 1908841) (lf 3309923)) (node (lf 12416589993) (lf 58829174300683) (lf 62129722695729) (lf 9664503824)))) (node (node (node (node (lf 2617368583) (lf 131951596797976) (lf 2617368583) (lf 2617368583)) (lf 7315234859) (lf 7315497035) (lf 1666395641519816754)) (node (node (lf 44532435656719) (lf 13825851470) (lf 44532435656719) (lf 44532435656719)) (lf 8929061901273685835922) (lf 119860996235410) (lf 8658067577)) (node (node (lf 32437673615371) (lf 16241279062) (lf 32437673615371) (lf 32437673615371)) (lf 12685107371) (lf 16980353181) (lf 3440955)) (node (lf 12953329817) (lf 614467) (lf 1117024664621220008) (lf 3457393))) (node (node (node (lf 2885804043) (lf 128653330300956) (lf 2885804043) (lf 2885804043)) (lf 11879702699) (lf 43435743043599) (lf 68727597867093)) (node (node (lf 3422773267) (lf 12214640694) (lf 3422773267) (lf 3422773267)) (lf 9002857885867424759956) (lf 1540282755446358086) (lf 3482023)) (node (node (lf 1286173) (lf 128658296356966) (lf 1286173) (lf 1286173)) (lf 68723570860061) (lf 63229100089443) (lf 3342661)) (node (lf 1417385) (lf 127007486189767) (lf 129207784521898) (lf 3449251))) (node (node (node (lf 95118293082253) (lf 126454441230366) (lf 95118293082253) (lf 95118293082253)) (lf 132503030849709) (lf 12396576851988690042896) (lf 1117027414004367540)) (node (node (lf 17044108140551) (lf 136351925076026) (lf 17044108140551) (lf 17044108140551)) (lf 66524279136309) (lf 50033349713947) (lf 3408159)) (node (lf 10551681742394114621454) (lf 139100905971869) (lf 56631493189671) (lf 3490135)) (node (lf 8486322024707362447522) (lf 13490512009) (lf 139104127639725) (lf 3539327))) (node (node (node (lf 96216999387271) (lf 1335382) (lf 96216999387271) (lf 96216999387271)) (lf 32439284424723) (lf 16174948497) (lf 68726792364093)) (node (node (lf 1253401) (lf 16643981379) (lf 1253401) (lf 1253401)) (lf 136901614297257) (lf 68725718556701) (lf 3244331)) (node (lf 35736342749209) (lf 35738222010401) (lf 66527500755017) (lf 3424615)) (node (lf 58827831877675) (lf 99740291233316286277107722) (lf 13577380161132188991568) (lf 133050571571216))))) (node (node (node (node (node (lf 1138823) (lf 10200834072) (lf 1138823) (lf 1138823)) (lf 129205167038635) (lf 129206375243915) (lf 132507057856689)) (node (node (lf 113811198697611) (lf 16107044899) (lf 113811198697611) (lf 113811198697611)) (lf 92487031301390908245950482) (lf 63228026200147) (lf 14020088509751603462204)) (node (node (lf 6789122479188201341064) (lf 126457662455886) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1531963) (lf 16980353243) (lf 3277107)) (node (lf 35736342700049) (lf 11806492703664571351072) (lf 108807751456828358694338600) (lf 3260777))) (node (node (node (lf 11208351879) (lf 10469269532) (lf 11208351879) (lf 11208351879)) (lf 11879686315) (lf 14027432139) (lf 134706483585203)) (node (node (lf 97317584773261) (lf 15704899690) (lf 97317584773261) (lf 97317584773261)) (lf 7852204085) (lf 7852499029) (lf 8657969217)) (node (node (lf 87421711769739) (lf 128657491050586) (lf 87421711769739) (lf 87421711769739)) (lf 12550824091) (lf 6376087631) (lf 3350935)) (node (lf 417827) (lf 1679561) (lf 1630362445917470762) (lf 3424627))) (node (node (node (lf 9597722763) (lf 10603487262) (lf 9597722763) (lf 9597722763)) (lf 96218744414351) (lf 114912858300615) (lf 139104933028083)) (node (node (lf 12013756563) (lf 136351656640566) (lf 12013756563) (lf 12013756563)) (lf 11437233557518980268054) (lf 2040021) (lf 3244303)) (node (node (lf 8117288054694580748428) (lf 131957099724906) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 68723839311901) (lf 128658297348258) (lf 3457359)) (node (lf 56628540153895) (lf 113263121064070) (lf 68726792478797) (lf 3375485))) (node (node (node (lf 1171471) (lf 138549069316126) (lf 1171471) (lf 1171471)) (lf 132503030849681) (lf 132505178595529) (lf 1693423836756607080)) (node (node (lf 30238650327059) (lf 119859653066816) (lf 30238650327059) (lf 30238650327059)) (lf 66524279136281) (lf 121510733439179) (lf 3178789)) (node (lf 10551960965571011592206) (lf 1581231) (lf 128108608643271) (lf 3490139)) (node (lf 7046766631) (lf 15638012041) (lf 139104127393965) (lf 11678122000)))) (node (node (node (node (lf 1335435) (lf 105563317338136) (lf 1335435) (lf 1335435)) (lf 129205167022219) (lf 129207314768011) (lf 132506722107568)) (node (node (lf 113811198828687) (lf 16644333688) (lf 113811198828687) (lf 113811198828687)) (lf 133602810945683) (lf 63228026183699) (lf 139104597410012)) (node (node (lf 50029859676187) (lf 136353267253326) (lf 50029859676187) (lf 50029859676187)) (lf 32439015923739) (lf 139103053766861) (lf 3424567)) (node (lf 10805829777) (lf 12953559201) (lf 132506789404841) (lf 3457387))) (node (node (node (lf 7305658333200028598407) (lf 105563585773596) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12685025453) (lf 14832771277) (lf 1099011914909499570)) (node (node (lf 7674638256168252850316) (lf 16912859260) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12416622771) (lf 1810645) (lf 3227907)) (node (node (lf 120409073885339) (lf 138553095848026) (lf 120409073885339) (lf 120409073885339)) (lf 35738222026805) (lf 6375989279) (lf 3473729)) (node (lf 1466531) (lf 1630279) (lf 130307900137643) (lf 3277173))) (node (node (node (lf 10403045515) (lf 102265185058846) (lf 10403045515) (lf 10403045515)) (lf 1450033) (lf 114363102445710) (lf 139104664576181)) (node (node (lf 15944596496403) (lf 12482953274) (lf 15944596496403) (lf 15944596496403)) (lf 1396146124410372118) (lf 1646745) (lf 3490073)) (node (node (lf 1302559) (lf 133057014022256) (lf 1302559) (lf 1302559)) (lf 106115557187741) (lf 860261) (lf 3277139)) (node (lf 127005338443943) (lf 5436416071) (lf 110016382146554406048989228) (lf 3539325))) (node (node (node (lf 43432789811215) (lf 12215148598) (lf 43432789811215) (lf 43432789811215)) (lf 132503030800529) (lf 132505178595473) (lf 16712114409)) (node (node (lf 47830836371463) (lf 131954281152576) (lf 47830836371463) (lf 47830836371463)) (lf 66524816023593) (lf 120960977617050) (lf 3309861)) (node (lf 10805829775) (lf 1532063) (lf 1044962122311188646) (lf 3514795)) (node (lf 7046897705) (lf 58829979623499) (lf 1974385) (lf 113259361976336)))) (node (node (node (node (lf 1006706695) (lf 10201374744) (lf 1006706695) (lf 1006706695)) (lf 1417261) (lf 1679437) (lf 64329148555315)) (node (node (lf 1187857) (lf 12483674170) (lf 1187857) (lf 1187857)) (lf 6863008549520194945170) (lf 120410819158163) (lf 1139544861982818492)) (node (node (lf 50031738724379) (lf 15435874390) (lf 50031738724379) (lf 50031738724379)) (lf 1414163272302936090) (lf 14832803997) (lf 3211577)) (node (lf 10805813393) (lf 106115557105825) (lf 136905372803241) (lf 3342701))) (node (node (node (lf 1138699) (lf 119857237147676) (lf 1138699) (lf 1138699)) (lf 15906349229) (lf 8707854109071898132620) (lf 66528306159669)) (node (node (lf 1812127763) (lf 113261912113206) (lf 1812127763) (lf 1812127763)) (lf 12685090997) (lf 52232641470535) (lf 3326211)) (node (node (lf 120409073868947) (lf 16241279077) (lf 120409073868947) (lf 120409073868947)) (lf 33539064504349) (lf 1712289) (lf 3178821)) (node (lf 1384611) (lf 56630687948871) (lf 1062978719843958954) (lf 3375481))) (node (node (node (lf 13624369291) (lf 10603905054) (lf 13624369291) (lf 13624369291)) (lf 62126769446953) (lf 62127843434569) (lf 139104664330421)) (node (node (lf 1237015) (lf 128655343566906) (lf 1237015) (lf 1237015)) (lf 1515577) (lf 1794139) (lf 3391773)) (node (node (lf 52229017165847) (lf 138554706460786) (lf 52229017165847) (lf 52229017165847)) (lf 139101174472885) (lf 57731273482311) (lf 3408215)) (node (lf 127005338427527) (lf 14027399367) (lf 132507057873101) (lf 3441023))) (node (node (node (lf 87420906365067) (lf 12886237248) (lf 87420906365067) (lf 87420906365067)) (lf 32439284441139) (lf 16174948553) (lf 68727329366109)) (node (node (lf 819742003801809042) (lf 704579) (lf 819742003801809042) (lf 819742003801809042)) (lf 94300641405253634983526424) (lf 68725718605909) (lf 3309863)) (node (lf 18144022470673) (lf 864793395251757214) (lf 66528037642343) (lf 3342691)) (node (lf 11879653513) (lf 58829979607051) (lf 70926084186193) (lf 126453501706256)))) (node (node (node (node (lf 4764852231) (lf 133051108442136) (lf 4764852231) (lf 4764852231)) (lf 4094042157) (lf 5167996941) (lf 1666395641519685682)) (node (node (lf 44533509398543) (lf 1425494) (lf 44533509398543) (lf 44533509398543)) (lf 3825639475) (lf 133055135768722) (lf 8658067569)) (node (node (lf 50029859659787) (lf 16643981398) (lf 50029859659787) (lf 50029859659787)) (lf 12685107355) (lf 139103053717661) (lf 3473723)) (node (lf 12953329809) (lf 680003) (lf 1925227) (lf 3482023))) (node (node (node (lf 5033287691) (lf 131951865233436) (lf 5033287691) (lf 5033287691)) (lf 97318524510351) (lf 12322848423588720623686) (lf 68727597867061)) (node (node (lf 5570256915) (lf 126456051843126) (lf 5570256915) (lf 5570256915)) (lf 1499191) (lf 12617996332616565440534) (lf 3514795)) (node (node (lf 85837127663781805736280084) (lf 131956831289446) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 35738221977629) (lf 106993846205060452603936802) (lf 3162443)) (node (lf 1482921) (lf 113812943986823) (lf 1941613) (lf 3473785))) (node (node (node (lf 112710479126669) (lf 128653464518686) (lf 112710479126669) (lf 112710479126669)) (lf 97318524493969) (lf 14027448525) (lf 1135041812513849524)) (node (node (lf 30238650343447) (lf 138550948364346) (lf 30238650343447) (lf 30238650343447)) (lf 35737953558569) (lf 12765570287955625001034) (lf 3440927)) (node (lf 86441664234464075638292494) (lf 139100905906333) (lf 1612345848116297798) (lf 3539287)) (node (lf 8486322021408760414342) (lf 1712329) (lf 130307900154029) (lf 83572547584016))) (node (node (node (lf 113809185431687) (lf 14630469667) (lf 113809185431687) (lf 113809185431687)) (lf 63225878470707) (lf 8855378520966094717072) (lf 14020102025498824900700)) (node (node (lf 84626873552489231146975240) (lf 16912449603) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 136902151184565) (lf 68725718491165) (lf 3309867)) (node (lf 35736342749201) (lf 35738221944865) (lf 66527500754985) (lf 3457383)) (node (lf 58827831861259) (lf 120410416455883) (lf 13577380161132188991536) (lf 136349106503696))))) (node (node (node (node (node (lf 1204359) (lf 11678187544) (lf 1204359) (lf 1204359)) (lf 129204227498123) (lf 129207314800843) (lf 132506990739664)) (node (node (lf 96217938911367) (lf 16107462768) (lf 96217938911367) (lf 96217938911367)) (lf 92487031319405306755432466) (lf 63228026216531) (lf 139104664527069)) (node (node (lf 1269787) (lf 128656685744206) (lf 1269787) (lf 1269787)) (lf 33539064487979) (lf 14832853149) (lf 3309875)) (node (lf 88521357631633) (lf 11806492703664571285536) (lf 108807751488355205353373736) (lf 3342697))) (node (node (node (lf 13355835527) (lf 11678220316) (lf 13355835527) (lf 13355835527)) (lf 12684992683) (lf 14832738507) (lf 134156727894226)) (node (node (lf 6493974569610265067656) (lf 16107552880) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4094074901) (lf 1745107) (lf 3162371)) (node (node (lf 120407194837147) (lf 131956025983066) (lf 120407194837147) (lf 120407194837147)) (lf 12550758555) (lf 6376087583) (lf 3375425)) (node (lf 811043) (lf 1745097) (lf 1630362445917274154) (lf 3506547))) (node (node (node (lf 10403029131) (lf 10940039198) (lf 10403029131) (lf 10403029131)) (lf 11745452175) (lf 114363102478534) (lf 136905641320661)) (node (node (lf 14161240211) (lf 138550679928886) (lf 14161240211) (lf 14161240211)) (lf 1396146674501828646) (lf 1745049) (lf 3375377)) (node (node (lf 8117414157133615939732) (lf 133056611369066) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 68723570810909) (lf 133056343859362) (lf 3490127)) (node (lf 56628540137479) (lf 1035941177416278150) (lf 68726792478765) (lf 3391869))) (node (node (node (lf 17043571204107) (lf 1425443) (lf 17043571204107) (lf 17043571204107)) (lf 132504104607917) (lf 114912858284177) (lf 13872528070710125199416)) (node (node (lf 47830836371475) (lf 12885729344) (lf 47830836371475) (lf 47830836371475)) (lf 35737953542169) (lf 120410684874907) (lf 3195173)) (node (lf 88521357615255) (lf 1581215) (lf 128108608413863) (lf 3244381)) (node (lf 3825606697) (lf 1663051) (lf 1080994218401956012) (lf 100065222246416)))) (node (node (node (node (lf 1335443) (lf 113259898847256) (lf 1335443) (lf 1335443)) (lf 6862972516324592599178) (lf 981897982156300426) (lf 1085497268139327664)) (node (node (lf 6420178585566483398790) (lf 16912449571) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 133603213631667) (lf 102157552558725185994768402) (lf 139104597409980)) (node (node (lf 32437539397651) (lf 138552290541646) (lf 32437539397651) (lf 32437539397651)) (lf 11584825526706189451290) (lf 121510733389981) (lf 3506487)) (node (lf 12953329823) (lf 12953526449) (lf 136904835915977) (lf 3539307))) (node (node (node (lf 92918464454791) (lf 10469531676) (lf 92918464454791) (lf 92918464454791)) (lf 11879686285) (lf 15906513101) (lf 133605831098546)) (node (node (lf 7674638256168252833928) (lf 102266795671606) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12685058227) (lf 2007253) (lf 3260675)) (node (node (lf 120407194820755) (lf 15435874405) (lf 120407194820755) (lf 120407194820755)) (lf 35738222026797) (lf 1810641) (lf 3506497)) (node (lf 1859747) (lf 47834058006599) (lf 129207851638955) (lf 3309941))) (node (node (node (lf 11476787339) (lf 105563719991326) (lf 11476787339) (lf 11476787339)) (lf 35737416605713) (lf 113813011087502) (lf 134706483601589)) (node (node (lf 46731190542357) (lf 119859250413626) (lf 46731190542357) (lf 46731190542357)) (lf 12416639155) (lf 2039961) (lf 3522841)) (node (node (lf 18144022454295) (lf 136355548954736) (lf 18144022454295) (lf 18144022454295)) (lf 139101174472891) (lf 893029) (lf 3293523)) (node (lf 127005875314855) (lf 7047028807) (lf 110016824868412175078228012) (lf 3359103))) (node (node (node (lf 43432789794827) (lf 12482723875) (lf 43432789794827) (lf 43432789794827)) (lf 132504104607889) (lf 16174948557) (lf 136905641238713)) (node (node (lf 47832447049751) (lf 133053792796736) (lf 47832447049751) (lf 47832447049751)) (lf 66524816023577) (lf 120960977551514) (lf 3326245)) (node (lf 720663361889681550) (lf 1499311) (lf 127558852591782) (lf 3162467)) (node (lf 11879653543) (lf 58829979639883) (lf 70926084186217) (lf 9664380944)))) (node (node (node (node (lf 1543577607) (lf 126454038577176) (lf 1543577607) (lf 1543577607)) (lf 3288703019) (lf 5436448843) (lf 64329148424243)) (node (node (lf 26939175854089) (lf 12886327360) (lf 26939175854089) (lf 26939175854089)) (lf 8929061901273753084066) (lf 133604958691475) (lf 1056863)) (node (node (lf 32437673615379) (lf 15704342614) (lf 32437673615379) (lf 32437673615379)) (lf 1414162721943142426) (lf 16980353229) (lf 3359035)) (node (lf 12953329821) (lf 869298094524989600) (lf 1080992019110232232) (lf 3285391))) (node (node (node (lf 1006739467) (lf 10469810204) (lf 1006739467) (lf 1006739467)) (lf 15906218125) (lf 1695823) (lf 68727329415253)) (node (node (lf 3422740499) (lf 12214517814) (lf 3422740499) (lf 3422740499)) (lf 16443220149) (lf 52232641470487) (lf 3350935)) (node (node (lf 120409073868939) (lf 16643981413) (lf 120409073868939) (lf 120409073868939)) (lf 68723570860085) (lf 14765654176) (lf 3227973)) (node (lf 1417379) (lf 47834057990151) (lf 129758144315562) (lf 3408249))) (node (node (node (lf 13624500363) (lf 119857371365406) (lf 13624500363) (lf 13624500363)) (lf 62126769446929) (lf 44535523123217) (lf 1135043461982863572)) (node (node (lf 17044108140563) (lf 131953878499386) (lf 17044108140563) (lf 17044108140563)) (lf 35737953558581) (lf 51133398278219) (lf 3490077)) (node (node (lf 17044242358287) (lf 138555109113976) (lf 17044242358287) (lf 17044242358287)) (lf 139101174472877) (lf 57731273482279) (lf 3424599)) (node (lf 127005875298439) (lf 1646791) (lf 132507057873069) (lf 3473791))) (node (node (node (lf 113809185431691) (lf 13825064995) (lf 113809185431691) (lf 113809185431691)) (lf 63225610018867) (lf 14027399313) (lf 68727329366077)) (node (node (lf 819738705199775878) (lf 16107044931) (lf 819738705199775878) (lf 819738705199775878)) (lf 94300641436780481642561560) (lf 68725718605901) (lf 3326247)) (node (lf 35736342749213) (lf 1581121) (lf 62129454243913) (lf 3359079)) (node (lf 15637815465) (lf 99739700883462732043010058) (lf 62129722499121) (lf 128652524994576)))) (node (node (node (node (lf 2617434119) (lf 136349643374616) (lf 2617434119) (lf 2617434119)) (lf 3288702989) (lf 6241787981) (lf 1666395090623021106)) (node (node (lf 44533509529617) (lf 14631157850) (lf 44533509529617) (lf 44533509529617)) (lf 4094074931) (lf 1744981) (lf 8658067521)) (node (node (lf 50031738740763) (lf 16912449622) (lf 50031738740763) (lf 50031738740763)) (lf 103916399648939) (lf 139103053652125) (lf 3506491)) (node (lf 7084274890716363292816) (lf 811075) (lf 59930565173291) (lf 3539313))) (node (node (node (lf 2885902347) (lf 133051376877596) (lf 2885902347) (lf 2885902347)) (lf 11879702695) (lf 12322848423588720623630) (lf 112434528969722038816768052)) (node (node (lf 5570453523) (lf 128655075131446) (lf 5570453523) (lf 5570453523)) (lf 31339772796967) (lf 1540282755446358038) (lf 3547567)) (node (node (lf 85837127663781805736280076) (lf 133056342933606) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 68723839311925) (lf 106994141352965631956762658) (lf 3342667)) (node (lf 1482925) (lf 127007083520135) (lf 68727060930667) (lf 3539321))) (node (node (node (lf 774704907479523466) (lf 131951999451166) (lf 774704907479523466) (lf 774704907479523466)) (lf 132503030849705) (lf 132505178595533) (lf 1135043461982617780)) (node (node (lf 47830836387863) (lf 12885450816) (lf 47830836387863) (lf 47830836387863)) (lf 35737953558553) (lf 12765570287955625000986) (lf 3473695)) (node (lf 10551960966121102983190) (lf 7084401006900703232156) (lf 1612345848116297766) (lf 3359067)) (node (lf 1384489) (lf 15638077641) (lf 139104396091597) (lf 85771570872336))) (node (node (node (lf 113810124972175) (lf 14631067738) (lf 113810124972175) (lf 113810124972175)) (lf 63225610002451) (lf 1728595) (lf 14020102025498824900668)) (node (node (lf 10330428900450345598996) (lf 13825130574) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 136902151184553) (lf 12839352759550854397980) (lf 3326251)) (node (lf 18143888220177) (lf 35737953509409) (lf 66528037642313) (lf 3506535)) (node (lf 10994520700901422022666) (lf 129206509478091) (lf 13577380161132188794928) (lf 138548129792016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f944acc257112d 0x6840d3855e92b7 0x257e1ee83aa92bb 0x258622783d50895) (w 0x1b623bbc7d10eed 0x259639389638fa2 0x1f44393496782be 0x25ae4b2838692d3)) (q (w 0x1cc24b6c11f02bd 0x1af439747318d7e 0x1ee2397c6e10712 0x25be39587b98f76) (w 0x19924b8c5430ad1 0x47c46949738aea 0x1f3c34c49759246 0x1f443da49778d82))) (q (q (w 0x25ee3e887ce92f3 0x15744bec7770f69 0x1c5a4bfc57512e6 0x1dac37647178fa2) (w 0x26061d181b30e72 0x158c4c1c6bb0ef9 0x25ee4bd87b4930b 0x26264b989878d32)) (q (w 0x13a24bcc9790e11 0x7c42cd498b880e 0x257e212895e931b 0x119c1d5498f889a) (w 0x1afc371446788c2 0x1e4a4c9c1611323 0x6cc2e786e90f66 0x26563ec86988b9f)))) (q (q (q (w 0x1b8c34c86bf0fb5 0x2666198883c932f 0x266e1c283311069 0x267642482091099) (w 0x113a4cfc11f02c1 0xa4c008498f931e 0x11ac2264293835a 0x1c0e3e087029343)) (q (w 0x268e0d982850dca 0xe0a4d2c2e1058d 0xcdc33f49a78666 0xeaa4d4c69b0c7a) (w 0xf1e1ea83c708be 0x1a3a4d5c2ad0529 0x1c9a4d6c2270456 0x141447949af8e2e))) (q (q (w 0x174c30349b191ca 0x14dc253895e9367 0x1cda4dac4ef09da 0xe8c3b389b78f66) (w 0x1914315476789fe 0x26ee2e985b09373 0x26f61c3896502c5 0xd36479834d11b9)) (q (w 0xd341ac83531191 0xd9c1b28848869b 0x270643d8010937f 0x1d124e1c6c10f89) (w 0x271e3eb89c58f3a 0x1c323a3c76d0e8d 0x270c36c46b98d72 0x1f1c3e487288db3))))) (q (q (q (q (w 0x215a4e4c3870e1b 0x4ac00849cb8a46 0x1f443af49cd8252 0x274635e871e939f) (w 0x1b6c38cc7c90e31 0x27464e8876493a7 0x1f1243fc87f0021 0x21d400849d5939e)) (q (w 0x21c6438801090eb 0x275e28184630755 0x14da4ecc7d50d31 0x131c1d5851708ba) (w 0x144c1d549db899a 0xff427749dd8a2e 0x24024f0c50d13bf 0x11741d549e393b6))) (q (q (w 0x247a4f3c8e113cb 0x23fa4f4c8650a56 0x238a4f5c8530a56 0x21524f6c84f0a56) (w 0x27ae4f5852d0a52 0x19a2384c7d10e11 0x1c2439349ef92de 0x1c3a4f9c2cb13e3)) (q (w 0x257c27449f58d7a 0x1d5a4fbc5050a6e 0x27ee36e89f98f76 0x1f443a949fd8982) (w 0x1b72500c7b513ff 0x10bc3464a038d72 0x21b64368010940b 0x2472503c9f90e85)))) (q (q (q (w 0x282647188b705c2 0x216a505c50d0755 0x1f243e34a0d8ac6 0x1af635e86e0941f) (w 0x1b9a370c9690ea5 0x28460d987150f86 0x284e45a89db118d 0x1c120aec9fd02b9)) (q (w 0x1ac637582870d62 0xe8a43dc87b0381 0x22440e04a158e6a 0x6cc35b86ee9123) (w 0xc4c38c870a8d6f 0x191431446ef859a 0x28662a185b2942f 0x1d823a0c7d10e81))) (q (q (w 0x28763aa8a1b8f92 0x56a50fc69b10c9 0x1a6c4784a219406 0x1a8c4314a238d3e) (w 0x16244a84a25909e 0x1a8c48e4a279286 0x1a8435288f09453 0x28b64e286de9457)) (q (w 0x162448a4a2f8882 0x177c3054a319232 0x7342c6856e9467 0x28de4c18758946b) (w 0x227251cc6a3112d 0x23a51dc8490a56 0x23e226844700a2 0x14dc22384270755)))))) (q (q (q (q (q (w 0x28fe4fe8162947b 0x28f2520c849113a 0x1eec3a14a3d88ba 0x272e4e588548e87) (w 0x272c29585271221 0x290e20484e89397 0x291649f84871245 0x291e19983311085)) (q (w 0x1a641c389690f9d 0x20e2524c34512d3 0x2362525c8d30662 0x22b2526c83f0662) (w 0x2472527c827068a 0x58a528c8630a56 0x284417a472f8e5e 0x21a400842f5926e))) (q (q (w 0x295629d885c94a7 0xf1c3064a5790c2 0x7bc0f8860c878f 0x18241ef859894b3) (w 0x42c41c4a5b8c16 0x1f6252ec8d310b6 0x265c0b14a5f8eda 0xf741f0860c94c3)) (q (w 0x299635d879a94c7 0x299e11382350b6d 0x1ed43c4c7d10f11 0x29ae1e0844c94d3) (w 0x1c6c3d2c7bb0f49 0x113c212841294db 0x1f443d04a6f889a 0x29ce0f9827094e3)))) (q (q (q (w 0x1f1253ac70d0709 0x29e62d18a778f12 0x29ee3d187c90e15 0x19aa4e1c9c30f41) (w 0x283c3db4a7d8f6a 0x2a064d7831294ff 0x1f043534a83870a 0x6cc00186e5150b)) (q (w 0x2a263198862950f 0xb223d1c7c90f45 0x19a2545c61b14f6 0x1a5c3d086c10f6a) (w 0xb244bc86688f43 0x1a5c3d0861d096e 0x1e865448864896f 0x1a9e35486a70005))) (q (q (w 0x1872354c3d50791 0x1aa422549798c66 0xb8440f46a9889e 0x26bc18a4a8985be) (w 0x76e0d481da951b 0x2a3e44982e1112d 0xeaa548c13309d9 0x1afc3904a9388ca)) (q (w 0x151e0d785468d7f 0x16ea54ac7170f89 0x19fa54bc05300aa 0x101c2274a998b7a) (w 0x13c02885ba9537 0x2a7e31984b6953b 0x19aa53ec57514f9 0x174c2d94aa18aea))))) (q (q (q (q (w 0x1aee35d872c9547 0x2a0a552c6310d19 0x1e6a541c6970662 0x17fc1c486bb8d76) (w 0x18c41958690954f 0x2aae2e9868c9553 0x213a556c27d1505 0x14245054aaf85c2)) (q (w 0x196a558c4e91417 0x27c41644ab3895e 0xb2255bc385156b 0x288617280dd1442) (w 0x2a9630c85bd1549 0x13b255cc6310d21 0x1e743c64abb826a 0x1a4c15b868c8f1b))) (q (q (w 0x2afe13e8312957b 0x1e2a560c5bd0d19 0x124c274478b8f92 0x2b1635f83109587) (w 0x1a4a563c58b0c0d 0x1f043a54ac98966 0x1f0439e474b8e6a 0x2b2e319890e8e7b)) (q (w 0x294a4ebc50113ad 0x13c2566c089011a 0x256c4534acf880e 0x2b4e34b8aa095a3) (w 0x1a0a56ac1c30595 0x27fc3cc4ad78b7e 0x2b6e17288f095b3 0x27b456ec373112d)))) (q (q (q (w 0x2b7e25383aa93db 0x279a570c7bb0ef5 0x112a4f3c8e108c6 0x140c1d54ae3809a) (w 0x2b9e28084e895cb 0x20b2574c50309d1 0x12b41d54aeb8676 0x2bbe21683dd15db)) (q (w 0x213a578c08d0895 0x109c2764af395ba 0x182c0fb859895eb 0x12bc1d54af78c0e) (w 0x2bee0c4853695f3 0xeaa57ec4cb0755 0x21c44b4aff87ae 0x2c06157835e810f))) (q (q (w 0x22c2572c50115c9 0x2bc444b4b0386e2 0x14ec4754b05909e 0x2a942d14b0791d2) (w 0xab61568302954b 0x29e634b8a790d05 0x2792584c78d0b4d 0x4bc5294b0b88c6)) (q (w 0x2c3e2348446961b 0x2c4636087c50d05 0x1b0636087990bfd 0xe8c0018a850e69) (w 0x9d413d8a86950b 0x6d60da80109627 0xeaa58ac5251135 0xea42694b1788ea))))))) (q (q (q (q (q (q (w 0x14a444e4b19874a 0x9343074b1b9136 0x2c7e1ee8536963b 0x13a2590c4af0d19) (w 0x1afc1894b23894e 0x2274291889e964b 0x224c16f8806964f 0x2cae1eb83c49653)) (q (w 0x124c27684b30c4d 0x2cbe2038446965b 0x228c1da889b1616 0x1a42598c3ad0a86) (w 0x27c41c44b338a0a 0x22ac5478b358592 0x6ca59bc893112e 0x27ec25f46b18d62))) (q (q (w 0x8d42d585e69673 0x1a4434686270852 0x2bd657a84f09677 0x2cf629580df02bd) (w 0x58259fc7c90db5 0xccc0be831313a6 0x67423885369683 0x1a644bd86689687)) (q (w 0x1f4a5a3c633168b 0x1a6426e8b499436 0xfa41f88a849697 0x2d3e2a18626969b) (w 0x10425a8c2350d19 0x2d4e27684e900aa 0x2d561648a0302c5 0x2d5e34f83450709)))) (q (q (q (w 0x2d6635189ef0709 0x1a625adc4310bd1 0xc3430f4b5d8d4a 0x2c443af430d8b52) (w 0x2d862df85a296bf 0xf6e01183db0061 0x1d825b1c5890c19 0x13844b68b3f967e)) (q (w 0x26dc3a44b65823e 0x2a1222dc45b0746 0x7223a4c4890902 0x26de2b1855d0af2) (w 0x1e745b3c7d70d31 0x26dc5b5c77d16d3 0xc359876b0dea 0xfc41da852d01da))) (q (q (w 0x15dc3a484c301ce 0x158c2ae84410036 0x1e743ab877b0e8a 0x14b43ea87d70f76) (w 0x26de1f483f1076a 0x2db626684c70755 0x19ac12685730c19 0x2bf25b7c2ef0712)) (q (w 0x11bc58b4afd898a 0xfbc08684e0962f 0x181c1188b5a96e3 0x10bc2da4b5b8c1a) (w 0x16d61ee895f0756 0x23a5b9c10b02bd 0x2b8a5bac44d004a 0x17642d84ae380aa))))) (q (q (q (q (w 0x1d6a5bcc3ff16ef 0xb224fac2c913ea 0x2df60af8b7b9406 0x1a6c45385d31159) (w 0x27ec0b14b7f8d42 0x27f40af4b81897e 0x15aa5c1c0ef13fb 0x5244134b858b1a)) (q (w 0x19f433f84f90656 0x1a6452f875a970f 0x25b25c4c4c114bf 0x1f4c34c4b8b932e) (w 0x2e3e1a98826971b 0x1f4e3e387c90fa5 0x2e4e33e8b918d32 0x19fa39dc73b0745))) (q (q (w 0x2e5e3e88b958f8a 0x7042f581d11709 0x2e16015856a83a3 0x15725ccc99702bd) (w 0x229c2ba8b6b96d6 0x15744be866a9737 0x25f645188a70aea 0x225a386c70d0d05)) (q (w 0x66c4ed4b9d937e 0x2e6e5cd88a2973f 0x225c5d0c3331129 0x21244df836d1747) (w 0x2e9e1b08894974b 0x17ec3cdcb690f35 0x2c3c453857516d3 0x111c22884c51156)))) (q (q (q (w 0x228c2de8b270792 0x2eae3b6875a9753 0x2c425d6c0ef1711 0x225c44a87cf0666) (w 0x21244df836d0d32 0x1a643e986829623 0x83610682928fa7 0x13641998b250fb5)) (q (w 0x12ec44a86991622 0x1db4456875b06da 0x2a3c4be89950ba6 0x2eb442489bf112e) (w 0x189c315853904e6 0x14942de8893095e 0xa4e451889b076a 0x225c3e78333172d))) (q (q (w 0xda41b188950d32 0x16f4318864b115a 0x136644f889b0a4a 0x1f6c08f83331649) (w 0xd8c34c8849112e 0x2e5e456897d86e2 0xa3c44a8b9b0ba6 0x189c315853904e6)) (q (w 0xed4292829309b2 0x226c44e84c51156 0x1366451889f1752 0x2ea614a800b041d) (w 0xc5c5d7c6bf0fb5 0x2a543414bb18d32 0x4dc44a833b0626 0x41c13980c50022)))))) (q (q (q (q (q (w 0x18ac43489cd104e 0x13cc28484b3115a 0x16f426c84f109d2 0x13664c488a6826f) (w 0x189a4e6c36d1091 0x2ece2d58a95895e 0x1ccc3884137826e 0x1a6416487db0e23)) (q (w 0x2ede07182e5176b 0x225a5dcc33b104d 0x11442fd4bbb96de 0x2efe4be8894977b) (w 0x18ac1398bc1851e 0x2f0e44f8b27095e 0x2f162258027088d 0x1a6456886c10f9d))) (q (q (w 0x17ac0df829506c2 0x1144234846b114e 0x1c2de8869178a 0x2f1e26288aa8d83) (w 0x12bc31586c10526 0x2c9c33983a91786 0xa4e09b889f113a 0x1b061b483631745)) (q (w 0x21243ed811f1649 0x225414a83710d32 0x1a441958319055e 0x1c139886913ba) (w 0x2c9c09b864b0c56 0x2ecc44f8293115a 0xa4e19d8312826f 0x4de5d98ae7026d)))) (q (q (q (w 0x83a573c4691789 0x5c429b43298652 0x4dc2a18a94964b 0x2dfc57e88aa826f) (w 0x212209bc3a9026e 0x2f141e44ba380fe 0x8341074bb3888e 0x1f645ae4bc3809e)) (q (w 0x63c3ad88970eda 0x2eb407188490982 0xed45e087d99126 0x14dc267889d100e) (w 0x149445188a70d3a 0x2d0c3f24b5d84e6 0x17ec3358459151e 0x1f3c3e887990f6a))) (q (q (w 0x22ac5e085750d32 0x229c34e827316ba 0x226c29288ad1146 0x1754218842f1766) (w 0x4dc1d584290bb2 0x37c4b647cf8b7a 0x1ccc44a88490dc6 0x1f643ed836906e2)) (q (w 0x5c41da88070d32 0x149429b889d099e 0x1b8c4c488aa8dc7 0x14943e7862b0c62) (w 0x10c42148bb31136 0x228c453869d085e 0xeac2ec88ad0baa 0x37c5c447cf826e))))) (q (q (q (q (w 0xca23ecc4cf100e 0x13a444f432980a6 0xeac21884290f9e 0x62c42447cf826e) (w 0x73c1068ba896bb 0x16442b4856b0056 0x16ec15981c10cbe 0x1f3c2a186270c5e)) (q (w 0xeac21485d90bba 0x12ea09bc869026e 0x2b7a3e7c5fb15b2 0x3bc0af4ad98baa) (w 0x2f0659e88489753 0xed45e4ca5f0975 0x2ecc44d8b1b1797 0x176421788ad0d3a))) (q (q (w 0x11fc4538afd0852 0x2f364518137113a 0x2f345e7c5d515f9 0x2f460cc8806979b) (w 0xe8c3b787c10e69 0x157422a863b0a82 0x1ed43bf85fb12e6 0x1d6c3e8876d0f32)) (q (w 0xed42ba84bb0ea6 0x22745d9889b1636 0x10a42ec842f115a 0x22844338899082a) (w 0x11fc2de859d0c22 0x22ac4538b7f026e 0x4dc56f88a3179a 0x157239ac13715b2)))) (q (q (q (w 0x17740e047538aea 0x1d6e25586490756 0x1774005820f0b75 0x2f361d5849b0852) (w 0x2f4e2c881cf0ad5 0x13ba5eac5d915bd 0x10c42ee85bb0652 0x150c24983ab0852)) (q (w 0x3bc0328a408653 0x21241d681710896 0x15a44498537078a 0x10c4217800706da) (w 0x2f342c88bd30852 0x12ac3ad83ab0936 0x135439a854310d2 0x1d6e09b889d0a46))) (q (q (w 0x18a406484a70935 0x150c26a875b179b 0x83a3adc1370e6a 0x16ec2778053064e) (w 0xeac21484310bba 0x21a43ad889f0926 0x1d6e39a8543026e 0xf1239bc7370745)) (q (w 0x15a45ebc56b0056 0x15c25edc57317b3 0x26342b84bdd8782 0x18c45c3498d8ad2) (w 0x32406188ad0c52 0x17642188433018e 0x4dc2de83ab0936 0x2e1e26a87350a86)))))))) (q (q (q (q (q (q (q (w 0x1f1c3e487550975 0x4dc23f8b870f8f 0x1354593889d075a 0x1d6c39a8543131a) (w 0x2e125c3c137094e 0x14c0de80110b36 0x18a42dd84ef0cbe 0xca421485d90862)) (q (w 0x227c24984990756 0x21a43ad898d170e 0x2b6439a8543026e 0x2f3c4534329826e) (w 0x22ac5ea88ad0d3a 0x4de09b832916fe 0x2a3c172819b100d 0x47c5d243299126))) (q (q (w 0x1a3239ac311062e 0x22b44ee875b8c8a 0xffc5d94ad98d3a 0x2e161d58b0b16ff) (w 0x2c425c3ca4f112d 0x14e42ae85f10fb2 0x1b8c27984270b62 0x1eec3bd83b508a2)) (q (w 0x2b6445186990faa 0x22522f8c137114e 0xb0c424873506da 0x71c3a484c301de) (w 0x7e42ae85630aee 0xfc42d885b70a72 0x1d142f8843d07ce 0x1e7439087570ef6)))) (q (q (q (w 0x1f543eb87330f76 0x219c44c86990fb6 0x224c1d584151142 0x2e1444d83b51636) (w 0x4dc4538ad9113a 0x100457446e39146 0x1b8c39ac89f0e43 0x145c3ad46e38756)) (q (w 0xeac3718757915a 0x6543f246e3826e 0x1eee22884590a6e 0x18bc21e8539136d) (w 0x25f43ce82730e8a 0x1a6442488950fae 0x22641b883690be2 0xaf41d588a110ce))) (q (q (w 0x226c1da8b1b0dc6 0x229c56c889d170a 0xeac39a88a3026e 0x17c609b83ab0eae) (w 0x1304371c0df100d 0x47c2704757899e 0x1ce639c83a28fab 0x19aa4bec5270d31)) (q (w 0x25ee172897d12f6 0x189c31782b30cbd 0x26de4c3866a92fb 0x2e1444d83b516d5) (w 0x22ac2ba86a10a46 0x25f429c88a3114e 0x1cd444e85f10ce6 0x11410747358756))))) (q (q (q (q (w 0x299c21a844b0636 0x1161ff845d0b6e 0x2ba617781810709 0x14945b5c9870cc9) (w 0x1a4c31880451136 0x4dc43489dd0d1a 0x22ac2ba86a10756 0x22b445188a70be2)) (q (w 0x100455840458e6a 0x1aee35d83868be3 0x22b42f88045113d 0x18aa022c3ab0e6a) (w 0x8940e08bc30c92 0x2f14303860b0b2a 0xffc22f85b70896 0x1014112820e8be3))) (q (q (w 0x18bc2d885b30646 0x225c3ab89be8e6b 0x1f5c3ac86990d3e 0x14e42ae877d0f3a) (w 0x15cc44e83b50e6a 0x149423786070c16 0x4dc43485f11136 0x17c602283ab1146)) (q (w 0x17c439ac46f15ed 0x17c602283ab026e 0x299c30385950381 0x1a3c213842d055e) (w 0x1d5e322875b0c56 0x22b43ab8b1715ed 0xeac09b88690be2 0x2e3c44a45f1808a)))) (q (q (q (w 0x182a3abc11f021a 0x14c216820f044a 0x21a457a84e9064e 0xe8a3bec4010b6e) (w 0x1df444f43a38e96 0x4dc1d580450be2 0x17c61b48892808b 0x2bf23a5c76d0ec9)) (q (w 0x22523b2c0450752 0x2ebc34c477d939a 0x2e3e2b9855c939b 0x228a5d7c0ef0591) (w 0x12bc02244d989b2 0x224c1b48bbe9787 0x131c4038bbf976e 0x9cc4c5889f179f))) (q (q (w 0x1a34456889d0c56 0x22ac5e18137095a 0x22aa5eac0450eca 0x1d1421e4bcf979e) (w 0x1f5c57b879d08a2 0x13a41f386991736 0x226c1da8bcf113e 0x1a34456889d17aa)) (q (w 0x22ac0228137095a 0x189c29c88a30eca 0x1d165e1862b04e6 0x1df608681150ef9) (w 0x83c1b881bf0529 0xc8c02980c50272 0x101c28585b709e2 0x1424346479d9316)))))) (q (q (q (q (q (w 0x2f3e0c08a828faf 0x1d1458d879d164d 0x4dc4348bc30c56 0x15c2074745808a) (w 0xc4a3cec5b30b62 0x1d0c3bd4bc3939a 0x1dee280898a8e87 0x144c3464bd5964e)) (q (w 0x22b45f0c64b17bf 0x3bc4494be38d36 0x2f9e1f385b097cb 0x1d944558be30e89) (w 0x137a022c137008a 0x14da3a2c6991692 0x27743464765895a 0x2f8e1da843c9693))) (q (q (w 0x2fa618f8227041d 0x2f625f5cb41112d 0x1a4c4be8bed8cda 0x2a541d5842707fe) (w 0x16c402b8be90c4e 0x11450c85430c5e 0x181a022c869026e 0x1b453048698b12)) (q (w 0x271e4e3869897df 0x2d625f8ca010975 0x6743f24bf385de 0x584527806d112e) (w 0x1f243e286db0d02 0x137c3af87610fa2 0x22b44138525021a 0x1b40b0475f82e2)))) (q (q (q (w 0x1b451781608ec3 0x2b6435088aa8fa3 0x15160d78544945f 0x76214cc1ad0531) (w 0x6bc2a441d98352 0x83e0d5820e8a93 0x84a108c1ab0421 0x6a40ee42138356)) (q (w 0xa6e0d6829a83bb 0xa5214bc1ad052d 0x6b44d54295835a 0x2b461bb8ad09357) (w 0x2fa2566c0831599 0x68c1004ad9835a 0x25ce35089728403 0x19022c1c54d0b05))) (q (q (w 0xe6c1fd46418aa2 0xfe61cd83f887f7 0x16121fbc39b07ed 0x15342c345858a9a) (w 0x190e2a886428b0f 0xa1a31fc5510c7d 0x6941424287834a 0xa0e0d28282850b)) (q (w 0x17420e4c1a10391 0x153c2e645d18a9e 0x123e1ce848e8b9b 0x7fa248c39d0921) (w 0x6840e541ff8346 0x14fe0d3853e8397 0x150229ec1a70a79 0x149c4b64541834e))))) (q (q (q (q (w 0x25fe350897e92db 0xbd24d1c1a51345 0xe6c5a642f59116 0x1d261ce8748969b) (w 0x28f23e8c52d0fa1 0x1a7c5244a3d874a 0x290651d8a409493 0xa0e8c00903a1)) (q (w 0x1ad400146b38d66 0x1aae35580028d6b 0xa356c6ad0005 0x1b940d940038d5e) (w 0x1b9637381b28d5f 0x6ca373c6e90365 0x1bb40d946e98dd6 0x1a663ed86988367))) (q (q (w 0x1b3236ac7c90da9 0x1db436b46cd8eda 0x1b3e39986ce8daf 0x1bc2375c7c10edd) (w 0x1f0437c46ed8f82 0x1aae3e186aa8de3 0x1ab2372c7c30dc9 0x1ecc37346ad8f66)) (q (w 0x1be63d987368dcf 0x1e12399c7970ee1 0x1e5c00147378f2e 0x1ba63cb86e88007) (w 0x1aca3a7c76b0e9d 0x1dac39c46b38ed6 0x1bde39286f68e73 0x1ad237fc7250dfd)))) (q (q (q (w 0x6a400846b58e4a 0x6e60dc80108353 0x420d7c1af0021 0x6b400841ab8356) (w 0x6de0db8010835b 0x42392c8470021 0x2234008476b910e 0x2600481c08023)) (q (w 0x702006c00d0381 0xe7c29f400f801e 0x14f61cf853c8383 0x70229fc39f0a81) (w 0x152c29e41c18a96 0x14fe2a5853e8a7b 0x2ea22a0c69f134d 0x149c5b2476d8a56))) (q (q (w 0x1dc62958bac8edf 0x1123c2ca370ab9 0x11fc5e4479795be 0xaec00747b3808a) (w 0x225c1c5838f04ce 0x229c5a488ad0d3e 0x182c0fb866d145e 0x229c2378af70c0e)) (q (w 0x226c1da87b3145e 0x126c5c280c30192 0x11409b8b27113a 0xaee3cb83a91146) (w 0x111a1c5c77d0e89 0x1a7c44b438f875a 0x110a3d9c8ad0722 0x271427184c302ae))))))) (q (q (q (q (q (q (w 0x27645b38a1b13f2 0x2fc44b947c1971a 0x1f940368ba48f87 0x114423883150882) (w 0x2d9c21a8719138a 0x22541078229171a 0x7e40298107064e 0x10042db850309de)) (q (w 0x182c133820e8453 0x229c44b832708de 0x22b41148a2f0d3e 0x226c02986211692) (w 0x16c42db8b311636 0x100444e8b8509de 0x11409b82bb0a06 0x126a114c7970752))) (q (q (w 0x1df44c942bb8192 0x212441387bf00da 0x62c0c986650fca 0x2f6426985730332) (w 0x22ac0b8889b0a4a 0xaec314863117da 0xffc21283a90a6e 0x2b7c200889f084e)) (q (w 0x4dc2a185b1008a 0xe4451c43278452 0x229c5f6860b1156 0xc9c15d8a2f0c52) (w 0x10941ff84270a6e 0x11456f83a90802 0x8a409b85430b62 0xc9e1f78be28453)))) (q (q (q (w 0x16f42df8b491159 0x8a445285750bf6 0x1e5e38c83128c43 0x18323e4c3271135) (w 0x17a411881bb0b32 0xa4e08a82928fb7 0x211e11485450c4d 0x199a443c3ab095e)) (q (w 0x17f433f888d86f2 0x25dc5328a0f0f6a 0x1a424c9cb67171a 0x22b444b89a7871a) (w 0x221a51bc69b0d46 0x6b2443c3ab094e 0x2cf251cc00d0012 0x6244038849023e))) (q (q (w 0x229a598c1710326 0x1886228846f0c42 0x226a5b2c42f0a6d 0x1941f383ef0892) (w 0x2ea608f816109c6 0x18a25d6c3310709 0x8a42a28be38576 0x211e42388870752)) (q (w 0x62c1d68ba91091 0x5c444e84d30976 0x2fa61778b569753 0x14dc228845d0f91) (w 0xa4c41385191662 0x2e344e286bd0e32 0x182a3e4cb67132a 0x177c5a44bed8862))))) (q (q (q (q (w 0x2fd645688a717e3 0x19925f1cbe30c4d 0x1a043e58bf78f72 0x209c453833b0aea) (w 0x13cc28c842d16b6 0x2c5426c4bf9915a 0xe2258ac46f08ba 0x2c9c26c4bfb85de)) (q (w 0x2ffe2ef8af697fb 0x15144be8b1517fa 0x18c411488870752 0x2ff644f88471156) (w 0x6cc1fa85c70b45 0x156c1d987390e92 0x12040f182d9038e 0x12fc5da82cd0982))) (q (q (w 0x1c44147889301c6 0x1a6444a878b1756 0x201c3e48b8d132a 0x9cc267889d164e) (w 0x219c44c88a10c5e 0x221c20a88a30a8a 0x22b411488a5113e 0xb664238bfd0c8a)) (q (w 0x14642adcbb90d01 0x25dc39347c989e6 0x21245ab85271773 0xdb41b48897151e) (w 0x277445688ab06c2 0x2ff45fc889497fb 0x209c32f81bd0b32 0x227c1d4851913ba)))) (q (q (q (w 0x228c45586310452 0x1e6e3cd85fe8b33 0x21225fcc30b0b4d 0xd841b6889702ee) (w 0x166628c8599104e 0x21243348527130d 0x14dc1b4836d0652 0x18c44558b150b32)) (q (w 0x1666443889f108e 0x1f243e28b2712ed 0x2ea23e4c9dd115a 0x265450d86bd1756) (w 0x14dc593847f171a 0x2c542cc88950f92 0x227c44383a91156 0xb643188229114a))) (q (q (w 0xdc44494599908e 0x38c4c3c8490f93 0x2ff625f80df1753 0x300640389951756) (w 0x1664267889d164e 0x1cd216cc2d908fe 0x1a8445688a70bbe 0x166644388ab0d36)) (q (w 0xc5427085a10d09 0x1a1638c8a1b141e 0x229c237866d16b5 0x1b6a601c8ad0d3a) (w 0x2cf427c833b0d0a 0x21244038827023e 0x5c40c7819b032e 0x22546018537113a)))))) (q (q (q (q (q (w 0x229c44b846f06c2 0x1914456869d0d3e 0x221c11488a50b32 0x1c1a601c6970c62) (w 0x300c16c4c058d66 0x201a16cc89f108e 0x63c0c5889717e6 0xcac19081430272)) (q (w 0x314455897d0d26 0x5c431386310c5e 0x211e19983128643 0x4cc0c78895112e) (w 0x1c6435e8b3d1092 0x2c6c4038b8d132a 0x191426788ad113a 0x109429b81710642))) (q (q (w 0x9cc20183fd0852 0x189c31784e9020e 0x140c1d4854515ea 0x2fce20184ee8643) (w 0x140c212832509dd 0x3bc4fa84be9807 0xca4269818b1092 0xa3c4498c030a6e)) (q (w 0x221c28183a904e6 0x22ac16c889d08fe 0x226c1da87c29807 0x228c237845d114e) (w 0x19a450084be8f87 0x224c19480ef1403 0x134c0c5884906d2 0x18a431887c30a6e)))) (q (q (q (w 0x140c1d485451806 0x221c190889d08fe 0x1f0e45582d90452 0x28ec58d813313bd) (w 0xb6444385030f86 0x300e08583128f87 0x21244138c078662 0x66c0c58193112e)) (q (w 0x1884139853709a6 0x140c1d485450c52 0x1c644bb87991156 0x221c3e18895171a) (w 0x188645182d90452 0x226c3e1c3fd1765 0x12ec26c83b508de 0x26545d586210c62))) (q (q (w 0xc84451889d08fe 0x8a4455888705b2 0x14dc0c584d28c43 0x28ec58d845d1813) (w 0x221c28183a90c42 0x2f2c44d462185b2 0x2b342244bcb88ba 0x37c44d884907fa)) (q (w 0x12ec25f83ad076a 0x2f2e5e58a5f0893 0x2f2c58d845d0f85 0x227431084cf100e) (w 0x228c190847f0932 0xc8644382d90452 0x28bc45345998b32 0x22310c42f08de))))) (q (q (q (q (w 0x225c307826704d6 0x6b4517869f114e 0x19b42018429115a 0x13a406286490c8a) (w 0x2f2e57a86270c5e 0x1b427783fd1135 0x302e59e8163020e 0x2d0c0c787e51092)) (q (w 0x38c16482df112e 0x226a606c1710a06 0x6541fe87e500da 0x2dcc083882709de) (w 0x140c06f8b3d02c6 0x1a7c5fa4c0f82e2 0x21240c788970d4a 0x224c1478895181e))) (q (q (w 0x1a5c3148273181a 0x2fd628186210a6e 0x1f9442480df1815 0x1a7c44b8b43031e) (w 0x1c445fa8645115a 0x1264224875d1322 0x22744038bcb08fe 0x188429b8171099e)) (q (w 0x228c19086970b32 0xb6428182290a8a 0x1e5c36d42d9910e 0x112650384428643) (w 0x166631484ab0c5d 0x191c456869b1155 0x28b40b047978c96 0x138a516c443110f)))) (q (q (q (w 0x1df42704bcb943a 0x2fd61f789950e96 0x104a605c3631125 0x3036226844700a2) (w 0x22542de8bdf172d 0x224c3c6828f0b46 0x201c4558bb716ce 0x9cc2638afd113a)) (q (w 0x12bc1f785390c56 0x229421b8b53113e 0x2e5e11483ab095a 0x181c30682310bd1) (w 0xe144b28b30976f 0xe3444b835f05de 0x179c234853702e2 0xc6411a82af112a))) (q (q (w 0x22b45ef86910656 0x227440388ab177e 0xeac25684c715fa 0x9cc5cb889b0452) (w 0x1e345b34bbf8c56 0x303e45288a716c2 0x4e43f2819717d5 0x5ac032807d1092)) (q (w 0x303c2348537089a 0x4e25f5c895020e 0xa5429b83710286 0x1a4459d82af08d2) (w 0x6b41e08beb115a 0x290c1f38325018a 0x2efc44f84e909da 0xeac256862b04e6))))))))) (q (q (q (q (q (q (q (q (w 0x2e5c44d85390452 0x2a541d584af05b2 0x8d42f34a958756 0x2f7c5cbc6911677) (w 0xeac2538a94977f 0x2f7e0b584ec952b 0x2f3a5f5c493164d 0x225c4138895151e)) (q (w 0xdb41b88273020e 0x18ac2768367024e 0x2c9c51d88071156 0x2fac2638afd095e) (w 0x2a561d584ad152a 0x1144235895b0bfd 0x2fae1a186b6979f 0x30464ad8a4f070d))) (q (q (w 0x45434189d509c1 0x2a12609c33b09f2 0x1a0a60ac3b7075e 0x13e408a8b3d0db2) (w 0x209c42488070676 0x5c40cb818f0336 0x1aee19986ba982f 0x30662c0857f1301)) (q (w 0x263260dc4f916e1 0x168c60ec3ad0a72 0x1e643a08789087a 0x1144238895b0bfe) (w 0x13e45af8b70983f 0x2d7e3398827149e 0x256c1778459154d 0x64c0ca88070fca)))) (q (q (q (w 0xe22553c171112e 0x14e45ed4b719772 0x308629c862e97b7 0x11c4611c1950a6d) (w 0x2d7c44b4c258a32 0x22541b683611092 0x2d7e1f7813b1826 0x133c3988b290705)) (q (w 0x14dc2ff8c1f0f3e 0xdc40c4889712b6 0x1b442489bf174a 0x30943f289c7087e) (w 0x2d7c41385190f76 0x16fc54a82d907de 0x1eee11488a5114e 0x5dc34186d902c1))) (q (q (w 0xd8c44a88970676 0x2c443b8889306d2 0x2e8236cc4f90efa 0x224c4de89c786d2) (w 0x2124403877101be 0x6240c98959112e 0x14dc3f28171032e 0x1b644138519184a)) (q (w 0x111c44e8065075a 0x1a0a36cc45d0896 0xd843e28897068a 0x304c2708895139e) (w 0x2dc24acc4f90efa 0xccc4b54b299652 0x2ca41b488951662 0x64c4ad8897113a))))) (q (q (q (q (w 0x25644138c25032e 0xf9c213853702e2 0x1eec44d845d0db2 0x229445385bf152a) (w 0x5d45cc46d98452 0x182c413826f0fca 0x3bc08f84310a32 0x66c44988950a6e)) (q (w 0x1eee237836306c2 0x1c1c34282a10509 0x225435983330626 0x39c07684db09ae) (w 0x224c26084bb06d2 0x26543b887191756 0x18444338899171a 0x1464413428587ea))) (q (q (w 0x11bc0b881770a6e 0x111c1d682848543 0x22741f383ef1136 0x25bc33542859092) (w 0x181c12685730712 0x64c41346858c16 0x16f421889590a6e 0x39c0fd89a28e0f)) (q (w 0x1c5c0af83150626 0xccc1c3872712c6 0xba41b48895023e 0x9341768a8f05c2) (w 0xa14383860b0d0a 0x21243dd88970542 0x227423786111142 0x19ac4b78540850b)))) (q (q (q (w 0x2d6c3058573049a 0x225454785370862 0xdb41b8818b112e 0x22ac269828506ce) (w 0x19cc1d48229114a 0x25b2142ca9508de 0xda444a833312d6 0xa8640380df1652)) (q (w 0x2124383c3711651 0x5c41c888970542 0x18345ad824d0a6e 0x22741428589099e) (w 0x11bc16c86730452 0xe443054285952a 0xa1614286d88543 0x34007800914a5))) (q (q (w 0x1eee23f862a8db3 0x3540b7495984e6 0x1d2427184bf020e 0x7403483af1092) (w 0x10fc21e806500da 0xfbc50d87471756 0x1f9444d8b8d132a 0x1144238845d0a6a)) (q (w 0x229420a88671142 0xd041768a8680d3 0x6403380e7067a 0x5840af83870712) (w 0x26544bb86bd0e4e 0xda41af4b3195a2 0x182c194864d045a 0x177c3428b490d26)))))) (q (q (q (q (q (w 0x225c3f2810d1662 0x66c0cc8849104e 0x14dc0b8818b0326 0x228445584d300d2) (w 0x8a41d488671132 0x22b444e8a950a2e 0x1d5c5cc4069850a 0x1c1a5afc17101be)) (q (w 0x2d7c424818d12b6 0x5c4403838d112e 0x10bc4538537099e 0x19143ad86910bbe) (w 0x22b428b889d00d2 0x10fa034ca95050a 0x1d5c0368285910e 0x221e1728b448e0f))) (q (q (w 0x1c1e0bf8707137d 0xa1603684590509 0x2cf25afc1fb1301 0x201c4138ba1821a) (w 0x2e960b8819b032e 0x229445385bf0fa5 0xa160bc82848fa7 0x268a5adc58916b5)) (q (w 0xb0405b829d0b02 0x1ed425f8b450cca 0x304e4ca8bab12ee 0x2f964df836317c9) (w 0x307e4ca8bab097e 0x5dc03680ef0e5d 0x21244138893151e 0x225c099812d06d2)))) (q (q (q (w 0xcac6098312984f 0x22b45a486930c62 0x1e642ff85bf0b86 0x22545c689770e32) (w 0x228460f895b184e 0x140c11488a50c22 0x1f9454a8069113e 0x16fc3cd4c13820e)) (q (w 0x11fc609889c8f37 0x13a427788a71136 0x1094217846f08ba 0x227c281845108e2) (w 0x304e4558a9500d2 0x14dc1d4819b09a5 0x2b444b44c278a06 0x13a423f84be9853))) (q (q (w 0x1a14393842913fe 0x224c54780ef16ae 0x39c4d14a8f912e 0x2dcc0fd825305d2) (w 0xc54189838716ae 0x1a6438c87271322 0x22540858b8d12ee 0x30a454782bd06d2)) (q (w 0x184445088ad149e 0x209c4248897114a 0x10a43494a8f8fca 0x30a4083832b09de) (w 0x9c2598c5031662 0x182c349858d045a 0x2cc4615c5df0c0e 0x212441387e5151e))))) (q (q (q (q (w 0x134c0c581930332 0x219c44c88a1113a 0x22ac1d482d90452 0x225c281853702e2) (w 0x1a444f8c13184e 0x181c4534a8f952a 0xccc09688949663 0x304e5ab8385104e)) (q (w 0x209c613c1271091 0x304c616c18102f6 0x11fc60f4c2f85de 0x307e281842509d2) (w 0x1b444d83fd0895 0x201c06f8a6100ca 0x5c40c7819b1092 0x2d0c3f28c1f0a6e))) (q (q (w 0x309c5274c1f8a06 0x41c0c28387167a 0x309c2678806984f 0x17fc3cf87311322) (w 0x13bc4538ad10b7e 0x11c4212846f0fca 0x22b428188a508a2 0x6245278c288f3f)) (q (w 0x13b2613c171031a 0x2cf425f810708fe 0x2eac613884901be 0x30c60b889950d7a) (w 0x19fc0fd84a51301 0xebc19983150d06 0xda4223889b112a 0x304c1d682e705d6)))) (q (q (q (w 0x283c4fc8727097a 0x1b6c36e89630e32 0x226445080df167a 0x13bc23f810710ce) (w 0x30c429b42eb89d2 0xbac59444bd8a06 0x10a4277816b1092 0x1834303824d0b7a)) (q (w 0x133c40384bd0b12 0x225c3cf853702e2 0x22b42818415183e 0x164400642eb914a) (w 0xe4c0c786710272 0xe4e0a18355069e 0x30a225ec9971679 0x41c25e8849031a))) (q (q (w 0x201c1c9889702e2 0x14dc1958499099e 0x179434884e909de 0x19142ef8429085e) (w 0x2a3c44e82eb0eb6 0x8a4034889f0a06 0x2c6a034ca9505b2 0x126456642eb88ba)) (q (w 0x2c6c1fe844b09d2 0x2c9c28182eb1476 0x2882034ca9500d2 0x201c036817504e6) (w 0x209c44d87e50c56 0x129c26388930eae 0xd644df846908f6 0x225c45383630d22))))))) (q (q (q (q (q (q (w 0x1a6c35186a1115a 0x28dc29b42eb8f2e 0x1e5c26288ab05d6 0xbae03483ab095a) (w 0x14da1c9c69b178d 0x124c51b8b5308d2 0x131445582eb113e 0x12b41c988ad177e)) (q (w 0x1a411483ab0f2e 0x1a6c5ad88aa85d7 0x277451788ad114e 0x188416c82290862) (w 0xa82114c06905d6 0x22b444b88a70bbe 0xa8634d86a30d42 0x22b444b8645134d))) (q (q (w 0xa84455869d0d4a 0xbac31082290a6e 0x177c3d9439380d2 0x229c2c486070c1a) (w 0x14dc15088ab0726 0x1a4175862105b2 0x12345a640698452 0xa865c886808453)) (q (w 0x137a175c7310709 0x1df426f439393aa 0x1d5e2de879c8c43 0x1f1430c867d0a72) (w 0x137c3b189cf0f4a 0x1e5e0718a008efb 0x137a3cfcbb90709 0x201c0868b3d167e)))) (q (q (q (w 0x5c40c7819b1092 0x269e2de860a8f67 0xcec08a83930d01 0x275622c87e48727) (w 0x14400283c90899 0x137a510c4131403 0x28be34082930c2e 0xe2251bc6170d01)) (q (w 0xbbc06f84bf0dc2 0x256c44b88071092 0x6540cb81930312 0x10ec25d46e182e2) (w 0x26545d586bd02c2 0x2a3e5c68a1b09c6 0x2df254ac4ab0d21 0x225406e8acd84fa))) (q (q (w 0xd8440388930652 0x5c40cd89bf06c6 0xd144e486809653 0x17aa4e4c63309f2) (w 0x2f1e2dd8b7d8456 0x2fa44034c138b62 0x256c3e681990e62 0x13e41a289c90d02)) (q (w 0x27260b88633112e 0x2fa60c78ba51091 0x121c5d280df1671 0x66c403818f1092) (w 0x2e9601281a89673 0xb944fac27d13e9 0x2f944498895097e 0x2d1a60fc36306c2))))) (q (q (q (q (w 0x138a618c89705de 0x2d34353843f0072 0x226c06c80e10d5e 0x12fc12882550afe) (w 0x18d41c185fb179e 0x1e6450d87471756 0x2e344ca8b450e4e 0x219c44c88a112ee)) (q (w 0x225c1778451090e 0x1c9c4ff8bfc81b3 0xcac2de80d8979f 0x30c445686910d1a) (w 0x2bb424f8537183e 0x131c40384af114e 0x22a41d5889d090e 0x1e5a06cc8ab00d2))) (q (q (w 0x2f3c1c2449f85ca 0x22b417786910656 0x5c459c89c9112e 0x229c24386e1104e) (w 0x12bc44e880701b2 0x22ac57683ab098e 0x2e0206cc0691152 0x19923cbc0df02f2)) (q (w 0x201a5e7c61917b6 0x227424384c7183e 0x2f6e03488a90756 0x127c5ac89c71125) (w 0x1e7a4e3c2ef0c66 0x271c45686910656 0x11ec3f2818517fb 0x2f6c44b82ef0a6e)))) (q (q (q (w 0x12bc44e8807090e 0x22ac57683ab098e 0x36606c80691152 0x2a3a5edc5d30f39) (w 0x64c4248827021a 0x12fa547c1710316 0x2aa43344c1f81be 0x27fc39887b5070a)) (q (w 0x1b40b14c318eba 0x168c3c687589867 0xfbc1da853b0976 0xbbc5fe4c35890e) (w 0x121c59c889717fb 0x131c257889d100e 0x2bb41d580d902e2 0x36603488a91156))) (q (q (w 0x14ec4b98a6916c1 0x4cc2774a698c66 0xed4036815c986f 0x30e65dc8c2e82bb) (w 0x139c5718bc514a5 0xb2430b866894a7 0x1e5a194c8930652 0x201c4248c3b80da)) (q (w 0x302a61ec19b031e 0x2a1a443c633110e 0x9e410b803b003a 0x10fc21e85810502) (w 0x17ec2ff8313062a 0x26543cc86bf0e8e 0x16f444a89770d32 0x2ccc346832b069e)))))) (q (q (q (q (q (w 0x22644508887115a 0x1e7a61fc8a710ce 0x22b4599832b185a 0x14da616c2ef1872) (w 0x30b444b8c3f08a2 0x41c27483e71136 0x5e459e4c3989da 0x31041b388489883)) (q (w 0x264429b846b0fca 0x30e46168699112e 0x30fa61cc4ed020e 0x30b444b819d13aa) (w 0x41c27483e71136 0x275661c88a709da 0x225c4c8818f1781 0x30e40b88c2d0d32))) (q (q (w 0x22525e0c4ed020e 0xb24424827d0266 0x1efc4c887111882 0x224c17280e30cd2) (w 0x41c23d87e506c6 0x30e459485369873 0x27bc6174b29820e 0x18cc594889705de)) (q (w 0x13b45a98aab115a 0xd8c19484be93df 0x1b7435c89f90f72 0x63c42480df167a) (w 0x30b444b432982e2 0x27bc23485370652 0x13b440381071782 0x129c26384af113a)))) (q (q (q (w 0x2bb41d580d9113e 0x36603488a91156 0x1f22194c9c9104d 0xd9c44b82ef155a) (w 0x14dc23587e502fe 0x28ec45580691152 0x2b042d149c99636 0x1c9c3198789115a)) (q (w 0x2a0c1c28b590c2a 0x63c44b82ef0662 0x22a445589c902e2 0x209c1f38a3b00d2) (w 0x4cc09388a5112a 0x13b45ea8807020e 0x2c9c51d8b1b09d2 0x36425384c7095e))) (q (q (w 0x1d8206ccaed0756 0x209c099c8490216 0x6740cb818f0fca 0x4cc27f49c982e2) (w 0x1c043b4818b04b2 0x171437286b7100e 0x88417782e90b7e 0xe14340867f03ce)) (q (w 0x272444b8333070e 0x1a6439387c51322 0x5c443388a112ee 0x13e41c941338c66) (w 0x172c2e489808727 0x2ab60988b0c8b8b 0x1eca560c4871139 0x2c360cb882709f2))))) (q (q (q (q (w 0x1944594cb970d19 0x2f5608384ec972f 0x30b61f3810709dd 0xeaa617c6510d19) (w 0x13a261cc0d9098a 0x101c6094c3f87ce 0x13e408a8a2e9827 0x43427c84de945f)) (q (w 0x256c5fd88069887 0x5c40cb8193112e 0x311615b869297f7 0x64c3f28c3b100d) (w 0x13e43af4c3b832a 0x1d7e41386730c66 0x2fea623c2b70cb5 0x13cc1c54bfb832a))) (q (q (w 0x31265608519104e 0x2c5444e8487179d 0x30e44ec87b90f4a 0x18cc29b80691152) (w 0x1a44548c391892 0x181c2b98b6a962b 0x22aa5b5c6330baa 0x311c3494b15962a)) (q (w 0x145c5b24bcf8d1a 0x1a41d48bcf1872 0x2c544568c390a2e 0x109c2d84b15913e) (w 0xe8e1d1849096cb 0x160a5a5c3ef1695 0x147c1d5458383da 0x1940b7451f8a3a)))) (q (q (q (w 0x11fc26e4c47820e 0x2c862568b209893 0x16fc33e4c4b979e 0x17363c985cc989b) (w 0x181a3c9c58b0ad1 0x1822627c3d907aa 0x1832628c60b07be 0xf843034c5384de)) (q (w 0x315e2a1897c98ab 0xedc26080190885 0x316e2a185b098b3 0x199433582a50c81) (w 0x317632686288c83 0x13ba62fc3ad0ad1 0x19a2630c12b081a 0x225a2c1c6650b06))) (q (q (w 0x14e42b44c0b9816 0x10042d84c638c32 0x10642d14c658baa 0x1adc3c34c678846) (w 0x1a1e343860698d3 0x11662b83a70089 0x17aa626c6331899 0x16ec09b822b074a)) (q (w 0x15aa09bc54318b6 0x1e72635c57107b2 0x31b62a18c5b084e 0x31be1ee83e11365) (w 0xe22638c361112d 0x31c24e4c738e4e 0x10043908c7589de 0x201a63bc3a90a06)))))))) (q (q (q (q (q (q (q (w 0x201a4f7c4cd13de 0x3644f789d516da 0x275621b88ab113a 0x141c413833b0541) (w 0xa86455863309e6 0x225c0ce8c3d0fc9 0x5c42668807138e 0x31c44e88ab136a)) (q (w 0x27544e3c47f093a 0x3641d386570542 0xa8645688a918ee 0x30e4455846f16d5) (w 0x229c3708b1493ab 0x121c455843713aa 0x2122370c89d113e 0x14da5b5c1891876))) (q (q (w 0x2c7c3704c3b962e 0x227c2438b6b115a 0x18cc1c98827113a 0x227444f8487115a) (w 0x127c3e446e19156 0x133408f88071092 0x227c24386330efa 0x1b84279851915da)) (q (w 0x227c2438393104e 0x18cc44e84370542 0xa8645588ad1152 0xed42b98c631145) (w 0x120c25d8665075a 0x22741d48c3b0266 0x1e944fc88ab0c66 0x4ce26a89d90f72)))) (q (q (q (w 0x3645a983a7138d 0x229445484370266 0xea424e84e881b3 0x26d461c84250252) (w 0x225c0cb8b1f0a6e 0x19fc19d8333104e 0x18cc06c88a70b7e 0x2e3450788ab1152)) (q (w 0x141c2ad40d9914a 0x22a431980d909e6 0x3665c68a0f1156 0x138c13e811f130d) (w 0x227c24383ef0c3a 0x2e343d28a1b01b2 0x227415088a513b2 0x22ac45688a90c66))) (q (q (w 0x4ce1f08bb681b3 0x2eea06cc0d91129 0x1cc44c887b91392 0x1334403869913b2) (w 0x22ac61d8b1702e2 0x2b42150c069074e 0xe141c382ef17a2 0x5c44e488970666)) (q (w 0xbb42a043939156 0xe4c58f455b84aa 0xa8434c87311322 0x16f462a42a180d2) (w 0xcec5c68a0f0d06 0x1b8603483a7162e 0xe9c58b83a50265 0x209c27986e08efb))))) (q (q (q (q (w 0x22b406c82a10a0e 0x1bc10046e1912a 0x2f940858165062a 0xed45cd47c9937e) (w 0x1f2444b49879146 0x1cec2e286ff0ab6 0x172c2e4863d0c76 0x1afc50786830d02)) (q (w 0x1a645c687311322 0x1b8445387d30b3a 0x13cc28388270676 0x219c44c88a10542) (w 0x225444e88ad1156 0xa8606c80690796 0x225c2e4c33312d1 0x181c12685bd182e))) (q (q (w 0x30ec0b883e114c6 0x1b8603483a7162e 0x162c37fc3d712e1 0x16f458847c980d2) (w 0x1304403860701be 0x27644fc84cd07c2 0x13cc3e488a3076a 0x225444e88ad0dc2)) (q (w 0xe9c58b82a1113e 0x1a2370c0d900d2 0x1b8406c877d8efa 0x1141f38c488dc3) (w 0x78435b4045826e 0x17ac4d485fd042a 0x15843ba879d0b7a 0xed42ba85390a7e)))) (q (q (q (w 0x167402288a3130e 0x22ac21b88671142 0x184444a889d115a 0x227c06c8069074a) (w 0x286c4ec8ae10542 0x2d9c5328b8d141e 0x138209bc6e1114e 0x1f4c1f785bf17f2)) (q (w 0x22544568137114a 0x1e2c50d82a1113e 0x4de37088a7171a 0x856207800b0935) (w 0xe4c09b84f3163d 0x1b8434c87311322 0x22b444a80d900d2 0x4de4ea88a881b3))) (q (q (w 0x19fc150c5bd0c1d 0x225c5248379049a 0x64c0cd8573104e 0x5c42698665168a) (w 0xea445586331876 0x27643dc8c3908de 0x2d2a1c9cb8d141e 0x13cc281889f090e)) (q (w 0x30e409b88a50726 0x27ba09bc8a9113a 0x22744558437138e 0xe4e1d383a51152) (w 0x1b8617282ef1815 0x283c3408a4f18e1 0xe4c2798507171a 0x195c45588a90c66)))))) (q (q (q (q (q (w 0x3644568137074e 0x201c24f85f08727 0xe4c44f8487099a 0x22ac4548633113a) (w 0x4de45680d9026e 0xe4e3f280df1865 0x121c4558b6b0ebd 0x38c5c445f1913a)) (q (w 0xed425d475f876a 0x201c3af88a2938f 0x1a444e84cd0f92 0x4dc06c83691126) (w 0x1f2606f8a608ebf 0x1d7c3be49c980da 0x66c5c34137826e 0x1d7e29b84d30326))) (q (q (w 0x13a427781350939 0x16fc33f875f084a 0x18cc2818c77114a 0xea445588ad1152) (w 0x2d74269475f9872 0x1d7c44f8b150be2 0x22b421b8c390752 0x229c5c68a0f01b2)) (q (w 0x225a2f8c8a9026e 0x1a045278807110e 0x2c7c2798507099a 0x2f023afc8ad0c66) (w 0x13644038c6308fe 0x1e9426683d707c2 0x201a3bec63313b2 0x293c44b819b110e)))) (q (q (q (w 0x1df427985070d02 0x18cc5c68a0f0ebe 0x22a444e875f915a 0x2ce45b5832893ab) (w 0xca644e84871156 0x313433e87571149 0x14e41948b1f09e6 0x275444f84870c32)) (q (w 0x17c41d283a70cae 0x27643d2889d086e 0x4dc4538b8d141e 0x22ac45688a90c66) (w 0x209c4ad8a488653 0x5c444b81930332 0x209c33b8aa68be3 0xbbc5a28b57070a))) (q (q (w 0x1a6439888ab112e 0x27243f2475782e2 0x1d5c0c7819d1092 0x5c444e84cd100e) (w 0x256e60888968eaf 0x229c4568757163d 0x1d5e1948069026e 0x27264138a4f15d1)) (q (w 0x22ac266880718e2 0x1a434c873101b2 0x27563ab85070652 0x209c44b818312b5) (w 0x1bac0e0495b8fca 0xd0c1f786af181e 0x17140228683114a 0x160431e863b1146))))) (q (q (q (q (w 0xbbc3358b450aea 0x226445084cd100e 0x1ee445688ab10ce 0x2e345078a1b13b2) (w 0x1a41e58611114e 0x4dc06c8361112e 0x227c194875709e6 0x9541c1404593aa)) (q (w 0x18f431d85c505da 0x2eda06cc6830d02 0x187209bc3a50b16 0x1d5e276832988fe) (w 0x2e9a4eac3e709dd 0xea45e749ef8676 0x2c7c29b8c39085e 0x188650d8620954f))) (q (q (w 0x227c44e84870715 0x13cc28d8505104e 0xe2e4548045154e 0x10a4553cc7509d1) (w 0xea40228bcf15d3 0x134c2438a8e9623 0x2a3e61c83a9113a 0x227a58ac5df179d)) (q (w 0x22a461c8b11151e 0x10442774a8f8716 0x2d4c24e800b018e 0x18c41958b328823) (w 0x1cc41778b45070a 0xe4c4244b118d32 0x2c4444b818f033a 0x11445589950d7a)))) (q (q (q (w 0x1334403839382e2 0x2d7644e8a8f0716 0x2ff417786311689 0x121c0b884cd100e) (w 0x227c4558b39112e 0xe2c454889d16ba 0xe2e1c58531151e 0x1b8e26686e3097d)) (q (w 0x31bc547cbf51149 0x227c28d882709e6 0xe2c0348b1f0a0a 0x1bdc0e44b5d808a) (w 0x1dd417882e501c2 0x14fc33585610982 0x228c4c38575076a 0x1844455859d12e2))) (q (q (w 0x1ee457089f90716 0x201c54788a713b2 0x13341eb83e1113a 0x227c28d882709e6) (w 0xe2c0348b1f0a0a 0xe1237bcb5d008a 0xbbc4c3cb451552 0x1cc444f8be9112e)) (q (w 0x265434c83930d7a 0x11437b81711156 0x1a42668807113a 0x11637b85310716) (w 0xeaa1c5c4c90755 0x2df21c9c50f0a16 0x13262d885bb0862 0x142e37386fb0401))))))) (q (q (q (q (w 0x296421285e90c11 0x76427781bb03de 0x15ac1b8802b155a 0x762287c5890ad2) (w 0x177c34646f78056 0x11fc1f38aa4951f 0x15a2552c4ed09de 0x130a37bc56b0dee)) (q (w 0x16c2554c48b01ce 0x163c2b44aad8baa 0x15a41eb8bd896bb 0xe2e268838a96d7) (w 0x134623f8bd50ed9 0xc525bec5d50c0d 0x299c3494b878216 0xccc1c24a678bb6))) (q (q (w 0x2e6e09484ec9713 0x2dda5d3c333070d 0x1bc40ff4b778802 0x1e9430c46f18d5e) (w 0x1b43974bbb93b2 0xed429d8b8e9783 0x143c12688a30c1e 0x209c44b8c271492)) (q (w 0x27645708189031e 0x14dc0b888ad114a 0x11fc57a450f808a 0x37c0af84bf020e) (w 0x5c42878b8f9092 0x2a9c4af84290a6e 0x133c4038503098a 0x26545d586bd0a92)))) (q (q (w 0x227444f8afd18ee 0x15a2287c8a9008a 0x2c741c34bd18ae6 0x6340c788971852) (w 0x19b41958b8f02e2 0x14dc346869302e2 0x143c553895f0852 0x265439386bd1756)) (w 0x140c44e880712ee 0x227c57e84c5099e 0x50f808a 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,98967590600839),(6,98967590600843),(7,98967590600851),(8,1116972981198831736),(34,1116988373690204239),(52,16309092526),(67,864778549227216960),(71,62871780463815627174445190),(108,34714232180086052712446159812967899255549509206050),(153,9298244509316631068873),(155,9298244509318174605513),(174,2089320948200559011472310827925521),(212,91819019944070),(213,94018043199622),(214,98416089710726),(215,124804368777350),(217,14905419600110310195234),(218,92918531571846),(219,95117554827398),(220,99515601338502),(224,194621209362531),(228,1324087979945549830),(229,1324114368224616454),(232,623993417178057513059625566343),(236,819750800968704134),(237,1035927981531660455),(238,1035927981128999046),(255,1342104577746755594),(256,1342130966025822218),(262,8966176068551625236614),(263,837765199746654346),(264,1053944579064430763),(265,1053944578930204810),(266,8043735295270669877451),(276,19109680905699008494701080303833989126),(321,11289668611578937106450),(322,279802861550175732975517507601),(323,11289920815357093109778),(329,11585118278274758623261),(330,837769598330101906),(331,1089973376620331187),(332,1089973376486105234),(333,1089973376620322962),(336,1085495067505197165),(342,7084382990303103352984),(349,119860996235443),(364,133606099452078),(373,15975456864322930016288),(378,614054529363309102598229131288),(390,7505387856700126030729720984199195),(400,1292566082363998234),(403,826976288808761382545797021775),(404,1666447868389384242),(422,851266649557827642),(453,16711778457),(455,114363102478407),(457,121510733349021),(465,2312442308819152052944432278290450),(483,72846340956976084891861126),(493,109412682498185),(507,12175256455500821782538),(508,12175328513094859710474),(509,12175328519691929477130),(520,73148646153823889913397452),(548,12654889816365401161742),(557,247613398288011824690650169360),(563,116562259992721),(583,12470404365078758055954),(584,12470512451469814947858),(591,316949224343168704206558650393),(603,299616552599009877521965965362),(606,38689094607384752834166809),(612,9298240006267967611082),(616,708168201471382084932696539167),(620,72544035462848368903880798),(645,262473513392650549699564290058),(647,8929007828385638596687),(655,139103053611165),(670,194620672491619),(671,194621209395299),(672,11806479192865622130736),(674,15705358563),(675,16242229475),(676,16242262243),(685,96718677800186443045756969),(705,931039717589282765553613455432),(706,13282196222757367775272),(707,13282196226605859799080),(716,133605831123122),(730,1058470171474796714),(738,20771479616325677961960456857401491490),(740,38690238337060664039047200),(742,14610325769466728251436),(743,2515288693821595256373964144181282),(744,13429788193594314162220),(760,58034859533603512345567326),(784,126036936585151691002363933),(799,13724918087124272185396),(800,931043344366755122988932989012),(801,13724936103172250435636),(834,596758433233332617562978451488),(835,9335156015712461103312),(844,28992077918),(851,14351864145614343323654),(852,1035941727305842822),(853,14499438098204019736582),(854,14647012050793696149510),(855,14315123789751604543522),(856,2312442300355490579888528234397714),(857,14942159955973048975366),(858,15089733908562725388294),(859,15089887040847405711394),(860,3449143),(861,111528129788918102520889376),(862,3514655),(863,3547451),(864,100616991907901),(870,3514649),(871,3547417),(874,3416349),(875,3514653),(876,98967724851368),(880,95665632256025),(881,103370573951846443725242399),(882,14499591230488700059682),(883,14647165183078376472610),(884,14794739135668052885538),(885,3187043),(886,3186983),(887,18136064257745605194104854),(888,247605539200120032794440384522),(891,8560329705972183711912),(892,14647165200672710262850),(895,1094503917638443209),(897,3186995),(899,2821306997007927564347968374575765019139710993),(900,3383607),(902,11843386224800560807996),(904,3547447),(907,3383611),(908,3416379),(912,129207314825421),(914,711649014735487006),(919,2596381181641910286021285139103758),(920,3547457),(921,3285347),(922,9150670557827942686920),(923,3285353),(924,14942313105852063088706),(925,15052993570294320398402),(926,3187019),(928,3383631),(929,2941263),(930,4722789871818260496410),(931,3514703),(932,2028466291749516060052333485178886),(933,3514715),(935,3318099),(937,13208413754460270772294),(939,111833755868118619438080050),(941,1139547611231781084),(943,343045172178497994473755547814354460852311),(944,86441664446133808216096785),(946,14295892128),(947,247616118703174372530829410332),(949,1080944184179867760),(950,10551929453568162258970),(951,27808651491856696322809878),(952,576508585757302815),(955,3383655),(957,1058466323251216591),(958,2721017621851192353685157478369379436739674199),(962,1544791853705740358),(964,3383659),(965,3416427),(966,3481963),(969,1085494518957547718),(971,28412966863724824620048398),(973,38690238422652149052342320),(974,8707921672962785788108),(975,4722789856972772933664),(976,9298275992726473170974),(977,3416435),(978,3449203),(985,3914935905301176345913365407350813),(988,3449209),(989,134156727500883),(992,2596381189501071964797173506818079),(993,8486488676587890385096),(995,1715923140913807430),(996,38689094607384752834158606),(999,2596428236361126785955893902704710),(1000,24181431293125797785845777),(1001,594281947437473454887313047612),(1002,104575551798932479471476767),(1003,1139544861982810325),(1004,75262052314460752238395423),(1005,5111781311226231937892173995409608),(1059,11585118263981107462170),(1076,1121528814205984976),(1078,819735405792378934),(1080,837749804301860922),(1082,864771402066083904),(1085,98967590600790),(1087,981864992377716826),(1091,477897448160239521831399964697),(1094,930969599633468175431185702961),(1096,1135006073687965820),(1196,134156726722611),(1197,792357794553612533984647970929),(1198,196819561537571),(1199,14228791499),(1200,113813011112078),(1201,3383583),(1202,2629919),(1203,11843233051280771596310),(1204,4722789856972772868128),(1205,10589007594799740878880),(1206,10551947470165694996502),(1207,3088705),(1208,1094503917638443206),(1209,1693419988130340967),(1210,8486484160886587252763),(1211,27717009502),(1212,13651153631026661179442),(1213,38690090808158364018925593),(1214,9298276039463033012434),(1215,4464634545523806453830),(1216,2028448957264014187371642338213922),(1217,3481959),(1218,1914086473058533414),(1219,6490997537324055928356929943306272),(1220,4722911482203815600222),(1221,1058466873409683663),(1222,9150666051479267770566),(1223,116562125701262),(1224,3547423),(1225,2596457950851521356267744597360705),(1226,28723642462),(1227,19261292638),(1228,8855139778499468304443),(1229,6490910862178492698276088439570464),(1230,1058439931279917086),(1231,86441664500191847218667534),(1232,113812742217870),(1233,282280554095039643588122443794),(1234,11437526296992653131814),(1235,132505111232621),(1236,14020088512500382261301),(1237,837771247731761298),(1238,139104596893867),(1239,2629947),(1240,995401079087382592),(1241,1139543212648366288),(1242,120960977207450),(1243,576527279736995896),(1244,1139547611231568050),(1245,1139543212648317130),(1246,2596381181642057859973874815516686),(1247,1581086),(1248,80273610948694),(1249,3121523),(1250,3481935),(1251,12618036868861838114895),(1252,792357793889448667143104634905),(1253,14631026783),(1254,21140340830),(1255,3383643),(1256,2842939),(1257,2580767),(1258,120960977158219),(1259,121510733422799),(1260,28186771550),(1261,139102113759385),(1262,16980353224),(1263,990912328437964954),(1264,1139531116141191322),(1265,9335034373986998501454),(1266,116562259992776),(1267,954878032853188672),(1268,138549069316191),(1269,13825720415),(1270,12885680192),(1271,869290393983229981),(1272,2629943),(1273,1445686270402805782),(1274,12654984380961251581974),(1275,1139531116476776608),(1276,3449175),(1277,2810143),(1278,28412966809682179250143254),(1279,3383639),(1280,8486439136441965019275),(1281,2547999),(1282,1139544860908986573),(1283,2810191),(1284,1116998272918667321),(1285,139103053766856),(1286,108207347069405839422177310),(1287,3416445),(1288,11548112178695171801122),(1289,6715335502891617730614),(1290,14315123807345938333762),(1291,1139547611231699122),(1292,1094504467595583658),(1293,3416411),(1294,2842967),(1295,1134993976173994014),(1296,579425459663903088503338655944),(1297,136352327803005),(1298,1116998271308406814),(1299,9298280537558256320614),(1300,136348099592257),(1301,136352327802993),(1302,232756606401022273084432007182),(1303,517286693199637728055689100903967571271709),(1304,1121524407836917846),(1305,1139543210836205744),(1306,1085494517078286505),(1307,940873120095320660024565923891),(1308,810746350761476242),(1309,11678236767),(1310,954876934214959264),(1311,28412966809682179250110478),(1312,6420178544877103136782),(1313,990912328639307915),(1314,8929260079443331440723),(1315,1134992872366907451),(1316,4612109392529710120989),(1317,8486340029205837258813),(1318,8929061886975671803965),(1319,1135002774078496829),(1320,136350046027871),(1321,66196474086762586370695314),(1322,8633787858466026315806),(1323,8929278060856559296542),(1324,132505111175335),(1325,9150670557827942449320),(1326,8486340030308973068315),(1327,23019389022),(1328,4722789838828884639758),(1329,16174882992),(1330,3481969),(1331,1139539913106604205),(1332,37783396492999086157127754),(1333,1040445877024571527),(1334,3039547),(1335,8634058125027579117706),(1336,3383667),(1337,7084382987553988771984),(1338,14056995480657136648224),(1339,3121515),(1340,309517654766519300482801418300),(1341,3039543),(1342,15200693644017011580984),(1343,3121529),(1344,1445688469694595098),(1345,235228254685759019721720832026),(1346,2028448957264014187361744988487686),(1347,2028404384168011861222355525255174),(1348,1116976274834137143),(1349,35063091961344752762634262),(1350,1445688469694529562),(1351,1139544862318362829),(1352,990912328639144095),(1353,1085484072456282316),(1354,1139531666299707580),(1355,129207784136843),(1356,14020592919508079771708),(1357,1058466322848465038),(1358,129207784038539),(1359,309521584070567438007627341874),(1360,13872528070709923864632),(1361,1139543212648317098),(1362,7505387898412236316570225952514146),(1363,1089992070801293514),(1364,103367400751573946060759059),(1365,1139544862318485724),(1366,1085496717980836042),(1367,7084261359569871495198),(1368,1139531116342493384),(1369,136355885498548),(1370,1445686270402904086),(1371,316932297315487608762469187606),(1372,139102986403957),(1373,990912328639144083),(1374,139104060407989),(1375,11585073225236054728730),(1376,95665229881427),(1377,1094495670428672202),(1378,1950091627960090666),(1379,1085497268072218825),(1380,1139545411738575036),(1381,9298086821201158496334),(1382,2332709854981049872613224501952534),(1383,1058466323049865370),(1384,1080959577744744497),(1385,13872496541113814605880),(1386,1396207697464320022),(1387,114852675792884724251983932),(1388,851278747542053002),(1389,9150449786876590481433),(1390,12886204480),(1391,14161641672),(1392,3449191),(1393,114363102093451),(1394,14832853192),(1395,132505044336775),(1396,8929291605748087423181),(1397,7084252354570109820987),(1398,14832730312),(1399,1810641),(1400,936862535503962271),(1401,12885426206),(1402,120410617782426),(1403,9150670557827942711496),(1404,16443343048),(1405,120960239001757),(1406,2040012),(1407,14228750535),(1408,7084401006900636123292),(1409,105563787100214),(1410,7674777890849598996510),(1411,8634112159971199967296),(1412,1914089222441615402),(1413,14228791503),(1414,477897449377724615851212726354),(1415,132505044336838),(1416,626463853289937790152237907993),(1417,16616688732438838669006218255830958086),(1418,76473708765689470978261197),(1419,16174973137),(1420,16644677784),(1421,13825851487),(1423,14765596832),(1424,16980476117),(1425,120960977641674),(1426,14765654049),(1427,14631157855),(1428,9335151511563212128460),(1429,13826056326),(1430,1094498968963555482),(1431,1058466322915647686),(1432,1062977069368328304),(1433,139104597270716),(1434,316932297167909149824252117014),(1435,5030513005693244687056001271332886),(1436,58337090988486276837761111),(1437,1080994218401956029),(1438,10551929440923711389721),(1439,2842911),(1440,2535533952831065964220534805897230),(1441,120960037953681),(1442,576527280542302264),(1443,4722929499351238295608),(1444,139104597409992),(1445,38689574254288856049926223),(1446,2028466290842674116885172300431366),(1447,1099011915513651410),(1448,1139544860908822701),(1449,8634067138824709456076),(1450,232749654376493142173167042574),(1451,11806479192865420607517),(1452,4464634519132641361952),(1453,76171514199766513923891408),(1454,1121523315976511686),(1455,145657470096019569166547312004427082432546),(1456,13356005721448725102666),(1457,1121528813870252208),(1458,1062978719844114637),(1459,28455207006),(1460,4722875449008146071632),(1461,127558852821198),(1462,1671321),(1463,7626978365443625776623449991807001),(1464,4722789856972504432672),(1465,86441664356061815668711446),(1466,62871780463815627778539664),(1467,1139539913509396685),(1468,1139539913509298381),(1469,1292563883072307222),(1470,1085496718383513805),(1471,8671005656920886976712),(1472,28412966863725374778556430),(1473,28412966809694823701012506),(1474,1058472370498035912),(1475,11584825526705652490269),(1476,96718788498638895130804256),(1477,38689094625413994817773590),(1478,27918336094),(1480,25569525854),(1481,4722929496601989464156),(1482,15200693646216236204092),(1483,76473745650166570851934412),(1484,4722789838828884672534),(1485,990912328638898323),(1486,11677466654),(1487,139102114029721),(1488,86441553801698162977775641),(1489,932340790109265950),(1490,91819019985034),(1491,96718788498638895130738720),(1492,783674165931745303),(1493,3514711),(1494,96718788228419618752167965),(1495,11437373169657520209951),(1496,4722789853673566847002),(1497,1035942277397692616),(1498,4722789852024635015190),(1499,9298244509318241714380),(1500,21542994014),(1501,4722888963654916227154),(1502,13577744960948678787176),(1503,76473561182725833756418252),(1504,21269554674675570541391111796107165713),(1505,4722789854223926706202),(1506,114363102478471),(1507,76171182140359338062610634),(1508,576512435189071942),(1509,12654889822963007832090),(1510,1099011914909565139),(1511,9335169527061367455956),(1512,127008761233513),(1513,1121523315976364201),(1514,120960977616923),(1515,8560329705973794537671),(1516,1044962122311254216),(1517,76473450479738995181469900),(1518,1040455772629418119),(1519,990912328638931103),(1520,139104530301141),(1521,1099011914909565140),(1522,106114549735447),(1523,129758144512075),(1524,10552406900558262919255),(1525,1012672734756945604285477224482),(1526,1085489020191482032),(1527,38689094571355955815170065),(1528,1139544862318239944),(1529,990912328303329419),(1531,1896085819988279400),(1533,96720485761273845160812657),(1535,76473708761179823231574216),(1536,6420151555169337401426),(1537,11584825526706189361181),(1538,11326598117525976858630),(1539,11584848044704326213661),(1540,9150575969040151937183),(1542,8634058125577939419334),(1545,76171182131347190535807180),(1546,16617114724944771795730637837180223498),(1548,20106865608529699711243525526577840162),(1549,856692290065372727563801321501),(1550,9150666051477522112583),(1551,12617996332616565121049),(1552,133604757094499),(1553,120960238985361),(1554,13758603409),(1557,5132046386646391757549858316468368),(1558,120960976511003),(1559,1139547610761887957),(1560,849303339625005413585421533216),(1562,284758853980834212433132970063),(1563,990912328102273183),(1564,112163609231488),(1565,132505916833952),(1566,477897449377585000413869498385),(1567,120960977616971),(1568,10551929440373620023313),(1569,104576695506072249255059485),(1570,1139545411738632373),(1571,720663361620238351),(1573,1139547061408858332),(1575,132506990485703),(1576,132506990485680),(1577,1085495067505336465),(1579,76171477315286115515269330),(1580,103375480425478231448698887),(1581,1094504467595583690),(1582,1139544311555596466),(1583,127558852821063),(1584,1058466873409249419),(1586,1085496717980950733),(1587,1630361895557636173),(1588,13318999609771288756258),(1589,127008761258150),(1590,73450951463264434129682638),(1591,139104396075209),(1593,15200693613226860347424),(1595,133056679338189)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b6258ec35d0d25 0xea461c4b8f8ca6 0x1aec3004bf5874e 0x8a624282288d77) (w 0x30024e3c487138d 0x2fe644e8487099e 0x143e28788a9008a 0x271a5becb1716f9)) (q (w 0x29d43404a5f94be 0x2ff624c862e94eb 0x4da600ca0b0eb5 0xc9414a4c0b87ba) (w 0x304606e815e981f 0x305e218842909d1 0x309e29c8c3f16c1 0x1572614c42d0755))) (q (q (w 0x17843474c339306 0xeac2ef875a987f 0x31362498a0b1893 0x143c62ac4cb00d1) (w 0xf9c1c74045808a 0x143e19d8a2e871f 0x273c25d838f09b9 0x129c553438f93fe)) (q (w 0xf5c5d94a2f9316 0x129c4c54c63888e 0x31d6577868c98e3 0xeaa63cc3fd154d) (w 0x8ac1074c7b87fe 0x31fe29d855c98fb 0x96612c86e50e01 0xfe650a873d07f1)))) (q (q (q (w 0x1c0625984ab1315 0x31e239ecb970755 0x30bc1d54b978752 0xe4c2774c2f9416) (w 0xeac2ec8bce9903 0x13e027844a9907 0x31c2642c40b0b76 0xeec2234c71895a)) (q (w 0x32265058aaa990f 0x294a556c3ff1559 0x262c2778a53818e 0x18cc3404c8b880e) (w 0xd5c1aa86d8991b 0x94412a86b6991f 0x15f40e2855e9923 0x325607781629927))) (q (q (w 0x268a64bcc8f0d21 0x125c1d54c99853a 0x32761d6855c9937 0x1ebe39c87af0c7d) (w 0x2f22576c42715d9 0xf844c64bc9875a 0x126409a84f0993f 0x328e21486069943)) (q (w 0xeb416a8ad50add 0x2a4e22f8a9295ab 0xeac2328593176d 0x2dfe1d28b7e994b) (w 0xeaa653c54517c5 0x174c6378ca99642 0x32b6077896c9957 0x2eda3edc4290fb5))))) (q (q (q (q (w 0x1f6c57b4ca39946 0x32be318862a8fb7 0x1572658c5d318a1 0xf042274cb387a2) (w 0x32de0fe85a8996b 0x15a25cdc4991735 0x2eac3d34c9f993e 0x2c561d48b149973)) (q (w 0xeaa5aec3bb16b9 0x10bc59d4cbb885e 0x13a265ec6910d1a 0x294e1fe89e114a6) (w 0x12fa65fc3bd0899 0x2b042714cc1890e 0x2f22560c44b07ce 0x12ea5e4c44d090e))) (q (q (w 0x1f244244cc3890e 0x1a0a663c89d198b 0xbc444985c50d82 0x18f431d866b12f6) (w 0x13643da87c50aea 0x22a44b889771146 0x225c62988a7110e 0x1fc4248cc702f6)) (q (w 0x227c606844d00ca 0xf841eb88ab100e 0x2db427985070796 0x309429b8c3915fa) (w 0x2c2c43388991142 0x22b4022889b17ea 0x18cc5ac42f1832a 0x11341eb84d289b3)))) (q (q (q (w 0x11444d8bf51616 0x1b043ec889c8d83 0x2fd4585844d075a 0x2e02360c0451136) (w 0x22723ecc0df090e 0x201c36080650f92 0x37c1d68a408d83 0x2bf41fe889d088e)) (q (w 0x1b0442447c99092 0x14dc0b881890326 0x11444d8bf51616 0x18cc243849e90cf) (w 0x22864bb8a7c910f 0x26fa4bdc8ab114e 0x11fc1c74a7d829a 0xe2432f87270c5a))) (q (q (w 0x2cdc44b81bd04e6 0x16ac1268a7d04e2 0x25ec303860d0bae 0x221c45489711146) (w 0xdc444980e305ca 0x227c27982f1198e 0x201c45583e1115a 0x303457e889d16da)) (q (w 0x111c22680650a0e 0x219c28c8c3907ae 0x11444d8bf51616 0x6140bc8b9c8c5b) (w 0x1f945b688070c5a 0xbc6433851905e2 0x18b626e8a1d0985 0x121c66186210ea9)))))) (q (q (q (q (q (w 0x148451e83ad113a 0x226c5fa8b0b0a6e 0x22b444f84f9008a 0x2e8a310c2f1104e) (w 0x133c5688bc90d82 0x9342de88ab0c16 0x1a041c386830c66 0x225c39387c5149e)) (q (w 0x227424387b3071e 0x11444d8bf51616 0x209c456889f09f2 0xe3e310817105e2) (w 0x2bf445586570ebd 0x18445fa85031872 0x256a310c38f113a 0x1f24398818d031e))) (q (q (w 0x201c22580650d32 0x2c2c57e84cf07fa 0xbc4022889b17ea 0x17c2360c171114e) (w 0x2fd41d284d30336 0x1df461c45f1914e 0x1b0445586570be2 0x2fd458586210a6e)) (q (w 0x227430880451136 0x2eda2f8c8ad071e 0x30e41f083d7165e 0x9c2310cbf51616) (w 0x178c05181ef031e 0x181c306856b0f92 0x5c42678589100e 0x112c03285030a6e)))) (q (q (q (w 0x140c63c465787fa 0x2fd42f886210d83 0xe3c30880451136 0x1940b68cc6871f) (w 0xf5c0b88807089a 0x2c2c2908537099a 0xbc4022889b17ea 0xe3c4548069074a)) (q (w 0x212406f81628be3 0x1f4a3afc171031e 0x1d7c29b84f313de 0x1cc44c889c9112e) (w 0x111c03284070d32 0x22ac44e8807089a 0x132c26683d70c42 0x11444d8bf51616))) (q (q (w 0xe941788827115a 0x17c41c788a900d2 0xe3e2a2897c85e3 0x17c657e8503154d) (w 0x18863ec816d1091 0x18823bec9dd1905 0x1334403853702e2 0xf5c2268065113a)) (q (w 0x11444d8bf51616 0x12fc3718ba88c43 0x13cc26e876313f2 0x111c24383e70c42) (w 0x13341eb889d100e 0x226c5fa8b0b0efa 0x22a45fc82f1008a 0x2fd45858ac08c43))))) (q (q (q (q (w 0x3022371c0451136 0x2fd458582f113ba 0x1b8a3d9c0451136 0x2124086816100ca) (w 0x5c45fd88270f66 0x2fd458589dd0a6e 0x229c17880451136 0x1d2c34c89910e62)) (q (w 0x1b8e5fc88ab132a 0x1b8c1d283d71819 0x226c5fa8b0b0c42 0x1886454889f008a) (w 0xcac6478969112d 0x9340fb866d0d2a 0x14dc305860702e2 0x132c57e89dd0bbe))) (q (q (w 0x226c1788bf51616 0x277458a46e3808a 0x1ece37182f11872 0xe941eb8c6f1819) (w 0x2c2c31087b30f93 0xbc4022889b17ea 0x132c37088aa8c43 0x26dc03484cd100e)) (q (w 0x30344b888a30aea 0x11444d8bf51616 0xf5c1f088a7074a 0x188403484cb1156) (w 0x1ece3b788948dc3 0x188403487c90dc1 0x11444d8bf51616 0x196c599462185e2)))) (q (q (q (w 0x2f3c2f381bf046a 0x322c63c850515fa 0x2c2c17886210a0a 0x1b86022889b17ea) (w 0x201c44e81711989 0xf5c226806516da 0x141429b8a531872 0x2fd458582f10c42)) (q (w 0x225a3e9c0451136 0x201c3e9818f1622 0x1b8c52988ab16da 0x141429b81710dc2) (w 0x2fd458582f10c42 0x225a370c0451136 0x1a6458889910ebe 0x2274455853702e2))) (q (q (w 0x1a426688070996 0x2c2c31085050dc2 0xbc4022889b17ea 0x1a41eb844d00ca) (w 0x226c5fa8b0b0dc2 0x19b464b4045808a 0x194c34842f18b2a 0x178413586d9191e)) (q (w 0x188617886070c1a 0xeac64784310d1d 0x12b41f085950cda 0x1b40bc87d88dc3) (w 0x133c44e8807137e 0x164c2c482d91152 0x9bc3f2869b1156 0x1a74453869f112e))))))) (q (q (q (q (q (q (w 0x30d445246e3808a 0x229c57e85d5113a 0x16f434d88ab0d3a 0xb6445486e30c16) (w 0x226c2c485931146 0x1a6c455869d114e 0xe4429b42d9808a 0x1a6c4558afd0862)) (q (w 0x181c306869f112e 0x1a74453889f05b2 0x2c5a16cc045115a 0x1a6c45586e3898a) (w 0x22b434e88a705b2 0x43414242d9808a 0x201c42488270fca 0x66c0c78197033a))) (q (q (w 0x1d7e02286a5112e 0x14dc3e9c4cb13b9 0x14c42ec868c90cf 0x17a443cafd0cda) (w 0x10d453385b70092 0x229457e85310bb2 0x6743af83e707de 0x226c44f8867032e)) (q (w 0x225c35088ab05b2 0x1a323afc0450d4a 0x1b43ec495b8cda 0xd6441389bf02fe) (w 0x201c45487e50d26 0x1a42178b43113a 0xf7457e84cf15de 0x3745aa497b9136)))) (q (q (q (w 0x225c4bd875e9393 0x229c35086a51156 0x1d7e16c8045113e 0xed44e3853b0f09) (w 0x162444388a3114a 0x227445486070ae6 0x132c57e80690bbe 0x221e44d889f10ce)) (q (w 0x14dc4bdcb391139 0xf8403489dd1152 0x11445586a3112e 0x28f6326869093df) (w 0x225c29b8b391152 0x1eca533c0450d46 0x5fc1b089bf17ca 0x299c279851b104e))) (q (q (w 0x323c36c889d100e 0x9ac3f283ef16da 0x314c45285df0bc2 0x27bc4d986070c1a) (w 0x11445586a3112e 0xb6444d889f110e 0xfbc38347b38ebe 0x32ac1ac88a5104e)) (q (w 0x201c35188970d22 0x2bf425784c71156 0x11bc228889b008a 0x11ec3f28b170a26) (w 0x227c16c875f0f66 0x1c1e35f831485b3 0x1d7e1d584310c0d 0x121c34f8b0d112d))))) (q (q (q (q (w 0x132c03488a9113a 0x1ece022869b1156 0x221e218886918c5 0x2bf43d98537084e) (w 0x11a434d88ab113e 0xb64022869d114e 0x27e460f47b3915a 0x2fa40c786dd1092)) (q (w 0x177c4ad86069367 0x225c35288a712b7 0x22a429b84871366 0x277422e889d100e) (w 0x132c57e84cf00d2 0x1ecc16c889f008a 0x1a44bd88a89367 0x229c2348537113e))) (q (q (w 0x1a8c44b82d90d42 0x277402289b31156 0x1a8445384690f92 0xb6402289b31156) (w 0x129c5a942d98f66 0x1ece2ef85d30756 0xed445185890ad1 0x1b406f8a41075a)) (q (w 0x1f940b8818f1092 0x31dc4038c3b0a92 0x1a42818b43113a 0x132c57e84cf098a) (w 0x1a7c45388ab112e 0xa1244fc69d0d36 0x1f9445388950216 0x18841a78849104e)))) (q (q (q (w 0x201c0c78197033a 0x1a945984285899e 0x1a343368285112e 0x2a9c1f384290d26) (w 0x132c57e84c500d2 0x227c45685050a6e 0xa1602282d91136 0x141403487b31895)) (q (w 0x227423f8c3c8c43 0x18841d28c6f16a6 0x225c453819d0fca 0xa1445586a30d42) (w 0x227c45685050a6e 0xa1616c80451136 0x2bf42628425154d 0x188435088a68f67))) (q (q (w 0xf7403487b31156 0x227c4568505050a 0xa1616c80451136 0x31dc3e185490cad) (w 0x229c2658afd00d2 0x1a463c46218d3a 0x132c57e84c50a0a 0xb640228621115a)) (q (w 0x117457e4621850a 0x188614286210caf 0x1c2c683c9011d 0xe541a781390c1a) (w 0x2ccc52184ed191e 0x63c1d584af094e 0x294c29b819d032e 0x298a1a7c50508d2)))))) (q (q (q (q (q (w 0x11a429b834f0722 0x22b444b88a70a0a 0x22ac34d86a30d42 0xb6402282850c42) (w 0xa1637082f0808b 0x18216cc4af0cb9 0x45426f42f18856 0xe562a1898c869f)) (q (w 0x23021e4c2ef1189 0xcec341462184ae 0x15fc2c085c48cbb 0x45c08d86b48dc3) (w 0xba419f83848f67 0xe1415286808fcb 0x2a345d34827867e 0x14541d548958666))) (q (q (w 0xb9c1c2489b8a32 0x11cc519489f865a 0x3c006886c88e7 0x22ae11f856e9147) (w 0x18aa4bdc4471169 0x904305498d818a 0x228e00488a29367 0x27be25784a70c4d)) (q (w 0x27ba519c3731125 0x10bc2db4a418a86 0x299e519884a94a7 0x13a253ec407145d) (w 0x1a42546c4ef018e 0xd9c4254ac186b6 0x28fa588c8b1161b 0x2df457e4a3f81be)))) (q (q (q (w 0x7342b54b31898a 0x2ce619984d8966f 0x271a046c08d0899 0x271a224c3b50892) (w 0x12ea5c0c4871796 0x14da50ec4e3143a 0x7d41ed4b9d88d6 0x1a4a5d1c0a9015a)) (q (w 0x7725d4c22d0462 0x150c5e341dd83e2 0xf841d54bc798b6 0x29045e5cb6b1793) (w 0x19243144be98a86 0x8b43054bf58516 0x51c119806097f3 0xeec1d54bfb828a))) (q (q (w 0x307e50584ec9813 0x1f6a61ec1c30ae1 0x9f45454c538266 0x31e6117805e9517) (w 0x296a641c27d0c35 0x2ada645c1bb04b6 0xcc455bc69705be 0x2cd616f8b34991f)) (q (w 0x30a264bc9f30711 0x30a627884ef0952 0x18bc31382b30529 0x331e2e3867e998b) (w 0xcc416f89f30709 0x1a5c59a49f38d2e 0x15c40f881d8966b 0x6044f941d98ad2))))) (q (q (q (q (w 0xcc40c1838693e7 0x16ec63e85b09993 0x332e1f0856e98fb 0x113c22583d51851) (w 0x333629d86189853 0xf9c667c5bd0b6d 0x334e3d1861c99a3 0x2a1a66ac27d058d)) (q (w 0x2ada1cfc39f0a96 0x9c2b84cd78666 0x7e46674cd9804a 0x336e22885fe999f) (w 0x3de002800b01ed 0x19fa54fc27d153d 0xf642264a7f94fe 0x307a66ec465176e))) (q (q (w 0x14261d38509152a 0xc4254ac5890ad5 0x29aa66fc275066e 0x2bb429b40898112) (w 0x338e1dd8cca99c3 0x2772672c65710cd 0x195c29b4ce78776 0x33ae13e8c8e99d3)) (q (w 0x2c9e4e58373164d 0x33608880cd0279 0x2f8a088c5930c0d 0xc642dd869109ca) (w 0x191431386290646 0x26ac5e4867099db 0x189c0648ced1793 0xa52676c6450c52)))) (q (q (q (w 0x109c15785b9063e 0xc7e2ec868d0d1e 0x32418f89ef19d9 0xc7e32286290c4e) (w 0x6ec0f9860d0bd5 0x257c1f086710606 0x16cc2dd838b0756 0x2f241918bf506c2)) (q (w 0x18a431380c9063e 0x10a42dd430393de 0x1b45a045b98b66 0x235c42f88ed12a2) (w 0x21925e4c9090ff2 0x116412b87d10d76 0x12f43ee46bb8d4a 0x1a9435d87e10fde))) (q (q (w 0x243c12b8894897b 0x1a944f584bd0fda 0x1aee22c87d0897b 0x1f4646587e9109a) (w 0x12f4479869d1761 0x41c0b88bc90fa2 0x27ac27780ab0a6e 0x15c41d682bb07b6)) (q (w 0x2f1466c81d506e6 0x7e413981ab041e 0xc8c14a81bf037a 0xf140ec43db8192) (w 0x12f6002820b190a 0x26ac1ed81930209 0x8ec01180290562 0x15c415d84ef0272)))))))) (q (q (q (q (q (q (q (w 0x83c1b981ab03aa 0x3241918295037e 0x165c25e820f06ca 0x10bc21484330baa) (w 0x6fc0de83a50862 0x3242dc8323052a 0x10045f140298ae6 0x26ac33880290b62)) (q (w 0xc7c18185b90646 0x27bc31486270192 0x41622c86008053 0x20c2181c0ef097d) (w 0xc8e46588530216 0x235c42f810b1079 0x12f62eb85b287b7 0x17ea2cbc6a512a1))) (q (q (w 0xed422147d18d3a 0x2f8a44ac909127a 0x16c427785eb0752 0x2f2602b80530992) (w 0x2b161998ac50d31 0x7fc676c6b30df9 0x34004887099df 0x343924871801e)) (q (w 0x199a678c00f0012 0x3c43a4a7f94fe 0x17a2679c009001a 0x17a6304860d085e) (w 0x15c267acc6b0789 0xed44714cf78a86 0x2b2432d4cf991d2 0x2b262f08c8a8cb7)))) (q (q (q (w 0x33ee10185db0b65 0x183232cc65b0cb1 0x174c304465b962e 0x1adc3ba81c099fb) (w 0x34061f7843c99ff 0x22f2681c6450d1d 0xfa43a44d058a76 0x10c42f343e987e2)) (q (w 0x1eee31887ba9a0f 0x2c7c1d283a70a41 0x1a3c68386908a43 0x11c423b83aa9a0f) (w 0x11de1158cf088e3 0x342612f825b19e1 0x17f2685c2030979 0x281c21e4d0d8aea))) (q (q (w 0x31145554a078976 0x27743494c458ba6 0x34462c486089a1f 0x21225fcc5e117f1) (w 0xd844274d099a12 0x34562e9868e9a27 0x164c3368bf115f9 0x345e2ef8afc97e3)) (q (w 0x34665f88aef0c0e 0x182268dc2ff0ce1 0x34265f88d091a2e 0x194c34882b50ce1) (w 0xad65f88d191a12 0x13b25f8c3ef09c1 0x1d0c2ae4d09825a 0x346610188488e87))))) (q (q (q (q (w 0x2da634e85bf16d1 0x21225e6c5ab1799 0xf8437f4d1d86de 0xa540058c7c8dff) (w 0x83467881cf039a 0x150c313862f0c92 0x18945e48724839f 0x7344244bc98192)) (q (w 0x18a43248d1f99e2 0x150c2dc81cf1792 0xffc62d85d90bba 0x18a2690ca410756) (w 0x15aa5e4c6271792 0x17645e4866d1a42 0xeac55683ff18b6 0xeec1e085431482))) (q (q (w 0x1c941ff8c9a9793 0x2f24115820718b6 0x1c925e4c3bb0782 0x16e420583ab092e) (w 0xf042a18bc90b76 0x16442b54bc98776 0x17740e78cf11937 0xeac2dc83ff18b6)) (q (w 0x2f2431386470c92 0x73e1dd83c10a86 0x208c27c87c70cf9 0x31c42b89cb0292) (w 0x177623f88550932 0x17723e3cc850e49 0x2f8c318865f056e 0x25f43e384990186)))) (q (q (q (w 0x10cc21785d910ca 0x316c35085bd0862 0xea455683ff10be 0x2122061c8630a86) (w 0x29041d545dd8416 0xf041dd81cf0186 0x73467a40c3875a 0x30c2a18cf1041e)) (q (w 0xf641e241cf80ae 0x73c0dd82030dee 0x150c003828d0522 0x8b467841cf8186) (w 0x80e2c686930c16 0x1f1e0dd836f041d 0x193414a82030b36 0x109415d897d17c6))) (q (q (w 0x16b4636840f0752 0x73c39283bf17b2 0x80e2a180c300ae 0x1f1c15dcd1919e1) (w 0x124c313864f052a 0xefc10184010756 0x15c2a181cf0e4a 0x73c182899c839f)) (q (w 0xf14003849a839f 0x1f1e1d584010407 0xefc3ce84990e49 0x18bc2cc87c7074a) (w 0x150c2d68057039e 0x103439241cf8186 0x85610a8bc98932 0x25f415985db1a3d)))))) (q (q (q (q (q (w 0x31ac10a86270c5e 0x16cc06183a7077e 0x32162a181cf0b72 0x166a68cc0070789) (w 0x7445ec81bb097a 0x193c3258d190e4a 0x30c20684930c4e 0x16e464283ab0b66)) (q (w 0xf1268cc543039e 0x321468c840f000a 0x30c2a181cf0b72 0x80c2ec897c839f) (w 0x30c52085430756 0x742207c1cf18b6 0x124c313864f0c96 0x11643e741d18752))) (q (q (w 0x7dc23f80ab0fc2 0x217c2cd897d0d42 0x3194219842f0bb2 0x336401181d10756) (w 0x27ac5ec83c50ae6 0x30c42983ad10aa 0x316c11585bd10c6 0x103c2a181cf0b76)) (q (w 0x164423b402387ae 0x1f1c5ec85b918b6 0x30c2a183d70756 0x73e01186490c8e) (w 0xac0e6820d041d 0x150c67885910ad6 0x347414a41d18046 0x74410283c5000e)))) (q (q (q (w 0x191c06183ab0b72 0x150c31780230c92 0xa20e7c1cf07ae 0x150c0e8c6290512) (w 0x31f452087c6840b 0x18a4064829506de 0xa21e2c5430c4e 0xefc10283c5051e)) (q (w 0x189c31480c90e4a 0x8c0618543039e 0x176c4d68a18839f 0x18a41448bd319e2) (w 0x8162a18645063e 0x16ec2068bcd0c4d 0x150c0e782070b66 0x31ac0e98848877f))) (q (q (w 0x16e41df86470756 0xa245e98cf1040e 0xefe2a18023039e 0xa5410685b915fd) (w 0x142a186470c92 0xefc01181cf0016 0x8c2a183bf0052 0x16ec2dc82148047)) (q (w 0x18bc0e780050186 0x17742a180230b32 0x162c1d54023839e 0xe945e340c38baa) (w 0x73e32680c30b36 0xa2431485990c92 0x81c62d81d919e2 0x7c400280570416))))) (q (q (q (q (w 0x8c4b885430ae2 0x3240ea8724840f 0x2fd43138629041e 0x754107420d8c92) (w 0x18a4064828b0e4a 0x193c0e742158c4e 0x16b4678820d042a 0x150c2b881f10456)) (q (w 0x73e103802312e2 0xefe0e98369041d 0x13cc4118193028d 0xf1627184dd022a) (w 0x200c1e28bf70ec5 0x215c42a89cb093e 0x26743928bc9018e 0xefc425884903aa))) (q (q (w 0x25f4432847f0d36 0x193c15b82b90c9a 0x83410a88630c62 0x15cc2a18571037e) (w 0xf9c103802312e2 0x7c415d81cf18b6 0x8c4b885430ae2 0x116405587e0839f)) (q (w 0x1e642fe85fb049a 0x215c429852512ee 0x2f2454e840b0096 0x189c42481d50e4a) (w 0x1a841ef83e50c9a 0x218c42f859b19e2 0x15cc10285d30bb6 0x8c4b8857103e2)))) (q (q (q (w 0x73c2d985bd0b76 0xdac14a42058a86 0x81e42481bf03a6 0x166c1d3865f0c52) (w 0x8c4b8857103e2 0x8142dc85eb037e 0x8362a181cf0b66 0x163c1d582070b31)) (q (w 0x15c44b885eb041a 0x73c2dc85b30046 0x30a102c2050a86 0x8c4b882051482) (w 0x8162a181cf0b66 0x30c678828d0b31 0x25c42b881f1097a 0x150c0e785b30046))) (q (q (w 0x191c1ca4207840a 0x163c1d5420d874e 0x33c42ed820d12fa 0x7c4064828d0c4e) (w 0x16cc01189710ae2 0x8142a181cf0b72 0x176c32f4205840e 0x19342f5420d99e2)) (q (w 0xeac2c7820d037e 0x81c10286290b32 0x7c40e785b30b72 0x150c01189710ae2) (w 0x73e203844a8047 0x81623580810895 0x81e29d898516cd 0xacc31280c90531))))))) (q (q (q (q (q (q (w 0xe9c1d4847c841b 0xa664e1867e842b 0xea428985e70d29 0xaee21980608573) (w 0x21821dfc3a516d9 0x32e430f43c58046 0x33721f2c4871982 0x5cc608440f874a)) (q (w 0x12f6576888688ef 0x26d22c7c04b00c5 0x109452945dd8a0e 0xeaa312c53716da) (w 0xd9444946558caa 0x1a442178af88ec7 0x1f1e1ee8aef1a1e 0x2c2c5908c711675))) (q (q (w 0x339429b8b1908d2 0xbc23e7c50513b6 0xd8c3b142f18096 0x221e1b28be49093) (w 0x2e9a3ebc64b0fad 0x149c3ea49858d3e 0x26760078a388fab 0x3232232c4650221)) (q (w 0x1a7456b49ad8d36 0xc0e29583029387 0xc9a51cc5231981 0x149c62143278a4a) (w 0x1d86296876094a7 0x267a56bc5251835 0x14944e3499f8a4e 0x2aa62958aa8938f)))) (q (q (q (w 0x1f2259dc1731741 0x1a6c3f247c987ba 0x2e862958c948fcb 0xe8a1cfc1a7073d) (w 0x15443d743a3873a 0xe6e1cd83f88f5f 0x33ba1fcc52514bd 0x6046754a5f8346)) (q (w 0x2f260c08c8e974f 0x2d1a4c4c6a11311 0x14a462c4b478d36 0x1f0e1d287c2979b) (w 0x29d23cbc52b0f2d 0x153c2e24a758d3e 0x2e062928b808b8b 0x18b250ec5231439))) (q (q (w 0x1534370462d8a46 0x209e34f88268dc3 0x28fa3ecc5270fb1 0x14a45034a3f8a56) (w 0x576294815c940f 0x1f022f8c4c50be1 0x1a6c4c947c18a5a 0x1a1635186849327)) (q (w 0x2dba5e9c6a31861 0x140494b6f8d46 0x1c07c40918122 0x148c661409381ea) (w 0x3e62928b4a81eb 0x1722224c5290891 0x1a7c56245c98d3e 0x2d2e2948c34958b))))) (q (q (q (q (w 0x1ca5f2c33112d1 0x18a2362c6ad0d8a 0x4e25fac5990cbe 0x196a5fbc005000e) (w 0x101c1024c1184ca 0x25c42a18bd69837 0x30c629d855e97af 0x77261ac4071851)) (q (w 0x14fa0eec02b0ace 0xed44a145678eea 0x15c3544c43921e 0xeb41f38a1c98b3) (w 0x31ac2cd4c718896 0x1c541794c858ad6 0x15d44ab47158dca 0x15c1074c8d9286))) (q (q (w 0x722647c5b30b62 0x31a42c24c958de6 0x16cc2dc85ea8b0b 0x24fc2ba895298d3) (w 0x3400780109973 0x33d42b84cc18012 0x1420586a89987 0x33761f784e299b3)) (q (w 0x33ae48d8633123d 0x18a677c3ef0b51 0x20405540638866 0x178432c8c3e8867) (w 0x33d61a481b28cb3 0x24006800f035d 0x1fec22c890a9a33 0x347e10c86f09a3b)))) (q (q (q (w 0x2bf2391c6e90e45 0x18cc4624d2187fa 0x349629a8c629a47 0x32d2693c5750ccd) (w 0x1e8c30d4cb58116 0x34ae3728c949a53 0x34b634d8b911359 0x1f1426f87bb0d01)) (q (w 0x1eee4ca89770e96 0x214a4d3c9a70cfd 0x8c42e4d2f876a 0x1992698c8610047) (w 0x34d634d8d338dc2 0x186a69bc27d0591 0xbf468c42998532 0x346268dc6711a36))) (q (q (w 0xa6217cc2f905f6 0xa6634f833304fa 0x201a17dc52b1021 0x201e17d880306e6) (w 0x1a4264bc697192d 0x240d54b5196a2 0x1a243044d39801e 0x1f1c30646898ce2)) (q (w 0x34f613585951a77 0x34ea69fc5df1a1d 0x19c2142c365050a 0x20d2302c68f0c0a) (w 0x5844cf8d3b8216 0x181630282849a83 0x18126a1c5890ded 0x99c69e8365171e)))))) (q (q (q (q (q (w 0xd9436c4285850a 0xa141aa83570c0b 0x2e3e32286708db3 0x1a2269dc11f1a75) (w 0xa1436c826b0b2a 0xbf42f0860484d7 0x1812142c26b05fe 0xbf613582ff05fa)) (q (w 0x9ac304866f187d 0xa1417e835704ce 0x3bc06e881084d7 0x51c0238060850b) (w 0x47c41140618296 0x43441542fd822a 0x202406f88b685ff 0x11b43064357850a))) (q (q (w 0x19be2968a2c8c0b 0x2d9a344cb0b15c5 0x3bc16546d98d3a 0x30fe0858476945b) (w 0x34f616f817b0709 0xc44189803f0401 0x78c15281b29a8b 0x1a7c3864d478aa2)) (q (w 0x1a8c4a7470d8a82 0x14645b64d498d4a 0x205c0bd885a9a97 0x2dc61708b709a9b) (w 0x134a147c28f0c55 0xed42204d4f895e 0x22dc1ab8acc9aa3 0x2bfe57f8b0e959b)))) (q (q (q (w 0x1ec25f5c33f17d5 0x354e152863f1922 0x33fa6aac40d0b75 0x2f7267fc6330c7a) (w 0x6c40e54bdd83aa 0x9f466a801f1a8a 0x355e38b87091a6e 0x1ada6acc01f0395)) (q (w 0x30626adc2e305b6 0x26a42fe81fb0c76 0x29942d28c670cfe 0x1ca43968789141e) (w 0xccc2a0870d0e4e 0x198c33f470d8b7e 0x19dc2fe46638bfa 0x126455d49a98cce))) (q (q (w 0x357603e8a6a9833 0x2a326afc78d0b49 0x6fc5fa4d61880e 0x22c04289c09ac7) (w 0x359e2038bc49acb 0x35a603b84090895 0x27326b5c11b0d4d 0x9342e449cd8d3e)) (q (w 0x26d42d6817114b6 0x2444283810709de 0xccc4e68315023e 0x1a7c4504d6d83f2) (w 0x35c62c486709adf 0x272c4b084931709 0x141c2774d7393d6 0x282467586689aeb))))) (q (q (q (q (w 0x238c34f8673123a 0x28245ac4d77899e 0x73464d4d79923a 0x173637385cc9937) (w 0x20ca373cbb91a79 0x47c08589111aea 0x1a6435f8315020e 0x16bc2a182471ae6)) (q (w 0xccc34f86290c56 0x245c0fc885511c6 0x27345c388328b5f 0x24546b789191ada) (w 0x247448b81f90666 0x2c5c061860a939b 0x90c11d856b190a 0x273648b89cd0a86))) (q (q (w 0x2e1e5858247039d 0x28244e689eb1396 0x238c0de86490c9e 0x197a4e6c91710aa) (w 0x20425dcc673095e 0x35d669e8d6d899e 0x2ee46bdc9770e4e 0x238c199869f116e)) (q (w 0x272c3808b869773 0x27345dc470193d6 0x245c42a85af0e02 0x1c6c3dc8d768b5f) (w 0x1c5c3938d3d1022 0x1a7c48d827d0622 0x16bc45b88e30666 0x17a22d7c1f910aa)))) (q (q (q (w 0x24645188d110456 0x357c36c47018aa6 0x159422649cd8b7e 0x2e1e234860d0acb) (w 0x1fbc5dcc47b0c15 0xe142d2817d0b7a 0x25dc5b387270f1a 0x35f629c81f90476)) (q (w 0x2462383c7070d31 0xccc34f89cd1afa 0x27026bec53903f2 0x2c2c2258a6b00ae) (w 0x272c24c8493048e 0x35c45044d7f93d6 0x27346be891905aa 0x7e442a88e31afe))) (q (q (w 0x36062ce85450a72 0x18aa6c1c23b0e01 0x23342d786291b02 0x29d40bb88329b03) (w 0x126c27784f30a0e 0x84c005805700a6 0x16643178bf5037e 0x29d646683330ce6)) (q (w 0x16fc2d28a770cfd 0x8ec1238b871232 0x14e42a28d7d13d6 0xccc34f8a0914ea) (w 0x18c42ce81f911c6 0x233442a85af1b02 0x1f1411d89a694eb 0x269e199869f12ee))))))))) (q (q (q (q (q (q (q (q (w 0x272c53bc7c31949 0x19cc58b89a713d6 0x2f1412386a8934f 0x169c4f583e71616) (w 0x19fc3e2878912ee 0x1a7c4d389190b7e 0x91e2ce81f90666 0x25dc2d28d7f1841)) (q (w 0x16fc33f87c50f12 0x29d432382471b06 0x238c199869f0ce6 0x23342d7859d03f2) (w 0x1a62123cd810c62 0x282469b838502aa 0x246c47183330d3e 0x275c3054155916e))) (q (q (w 0x11fc27489190476 0x272c1f385bd0b7e 0x16a42d2861f13d6 0x1c743c6853b158a) (w 0xccc188871b0f4a 0x8e42b549a783f2 0x1c0648a8a310e02 0x2a340c980530271)) (q (w 0x272c1f38ce909de 0x2b142d384f313d6 0x1c743c685bf1386 0xccc18887170f8a) (w 0x1c02029c8cd03f2 0x14c2ce8673134e 0x1c9c69e881102aa 0x1c6c38b86bf0d72)))) (q (q (q (w 0x246c2a4827d0622 0x7e42d7859d048e 0x238c199869f116e 0x1132029c855119a) (w 0x5564d98af7189e 0x11a45d983a715fd 0x18341268540848f 0x25c43e683d50e62)) (q (w 0x18c41d580c30cfe 0x16f42ea86290b32 0xccc34f8a190a86 0x5542d582468187) (w 0xeaa123c46916fe 0xefc41984a90a32 0x20440b881770c4a 0x25dc3938d3d070a))) (q (q (w 0xccc42a824713d6 0x30c314862b0d3e 0x19fc4e58b908953 0x5542dd85bd080e) (w 0xccc34f8469048e 0x5c4279862482ab 0x34f41c286811022 0x27ac4bb87270f8a)) (q (w 0x1a7c199885502aa 0x30e06184a90c62 0x27020aacd6318d1 0x35946b942478116) (w 0x27ac4e584070932 0x16f453f8caf0953 0x27ac4e584070b6e 0x150c48a85751ade))))) (q (q (q (q (w 0x2824061891902aa 0x1a7c33988b7123a 0x35ea061c8e30666 0xccc42a862b0952) (w 0xb7c6b641558d3e 0x16be2658b848953 0x191c2d789eb1af5 0x2154199869f02aa)) (q (w 0x27ac4bb4155922e 0xeac33f8b5d0f8a 0xa42dc85990c62 0x55450c85430b7a) (w 0xccc34f88b70186 0x3352014c91711c6 0x1bf46ab40c38e22 0x39401f86b30dea))) (q (q (w 0x34dc1888313003e 0x9f43848717058e 0x155c06187cc82ab 0x33ac53f867f0532) (w 0x1a7c339891d1412 0x22dc48d88e30666 0x34dc0ac83128187 0x27ac20389ca82b3)) (q (w 0x16f457e80c28533 0x24542a385b90b66 0x34f46bb88108187 0x5542d7c7270f6a) (w 0xccc34f887911ea 0x22dc48d885511c6 0x12a62548a0882ab 0x238c061855302aa)))) (q (q (q (w 0xa601488b7122e 0x11a430389b30ac9 0x11a467082048187 0x5c40be87ef1816) (w 0x263c204824682ab 0x1f0c1d583d718c6 0x166424c8b0b048f 0x15144f589cb0c5e)) (q (w 0x30945b645658b3a 0x5dc3f788330c4b 0xe14323c81102fa 0x1c064bb87271a7a) (w 0x2154199869f0aca 0x159647188b70952 0x1c06199869f0e01 0x13bc38dc6891381))) (q (q (w 0xeac28183fd15ce 0x30a4d3c4930932 0x18ac31786311532 0xe143948a0f134e) (w 0x1a7c3398c0b02aa 0x357420489c08187 0x2c2c12b87ef040a 0x14e424984990e1a)) (q (w 0x244c47a86290c56 0x19a20aac69f10f2 0x18c433f87cb0f72 0x24642df869f02aa) (w 0x556199859d0186 0x13cc2778bc50e35 0x283c5b089c307ce 0x2c2c39387290f12)))))) (q (q (q (q (q (w 0x14e424984991aea 0x1c3634f86290c56 0x19fc3e687311ae9 0x55448e870d0c62) (w 0x272c06189190b7e 0xccc34f870113d6 0x12a445b859d10aa 0xa447188b70aca)) (q (w 0x1c9c0a783848053 0x30e4bb8bc3176a 0x9f4384871702b1 0xccc34f80c30b5e) (w 0x246c13e885511c6 0x14c01484a9116e 0xa646688e3116e 0x2f0a029c17b0c8d))) (q (q (w 0x215448889cb023e 0x41612b810482ab 0x56631785990935 0x126e34185a109c1) (w 0x1f0a014c3730051 0xea436044a988ba 0xa61b280288acb 0xd5c16f8ab51a79)) (q (w 0x2fa22d7c8b71022 0x2a1a323c54318ca 0x39416e82d7049e 0x1c9c0af8385070e) (w 0x1c5c03580670d7a 0x1a7c1898b410e3e 0x177448846c18666 0x1fbc3608107023e)))) (q (q (q (w 0x21e448988f50c4a 0x1c062678a088d83 0xc4c38b8727070a 0x1c6e419870d8216) (w 0x42c41981930b5d 0xe1c39387170626 0x1a7c0148273049a 0x233442a88e30666)) (q (w 0x3ac35345af82e2 0x1f360fc824a8f97 0x286603289a78386 0x1c5c0b182c50622) (w 0xb1639389630e12 0xd5c16f8d3d19ae 0xccc34f88b71022 0x28c40c9871a9463))) (q (q (w 0xa413981710b5e 0x215447183330d3e 0x177441945af919a 0x41c08f810b1222) (w 0xe1c39387170626 0x1a7c0148273049a 0x2db253ac8cd0666 0x14dc4f58a7f88ba)) (q (w 0x1c6c42a85070d82 0xa413988b702aa 0x215447183330d3e 0x238c02985af119a) (w 0x29d451846c190aa 0x16bc360881102f6 0x238c0148273119a 0xa61b2837310aa))))) (q (q (q (q (w 0x16be1ad835d10f5 0x282a360c58d19f9 0xc245da471b98a2 0x168c48b4a319732) (w 0x16f429c83e70b56 0x47c27789108b57 0x10bc5b64a75820e 0x1a340c985371533)) (q (w 0x272c0c987ce95ff 0xe14393897713d6 0x2bfc322891d0d46 0x151257fc32b11c6) (w 0x16441c58b418bb2 0x282450b8b8f0eb6 0x146c2d78aff05aa 0x276c4f58b4495ff))) (q (q (w 0x247450486a30326 0x238c34886310c8a 0xa448f8aff0a36 0x16bc51e887a95ff) (w 0x27045858cbe947b 0x278420484930756 0x14fa5c3c4ef09da 0x1d4c18a85fd0b3e)) (q (w 0x1dcc48a832f0aea 0x1acc1d683c10d5e 0x19c035802d0d4e 0x41c095815b1382) (w 0x25dc5cd89eb170e 0xb24488827504f6 0x1c5c3bb8a6512da 0x1c9c39689630e12)))) (q (q (q (w 0x1fbc352891d0712 0x9740fa8919171e 0x77c12f81f703e6 0x90428d8ba9147a) (w 0x244c47a824d047e 0x184442a891f10f2 0x1a32095c8b705be 0x27aa0efc6290b56)) (q (w 0x13bc0af81430f9e 0x21544b6891114ea 0x1914334891c84bb 0x1ee412e81df0c62) (w 0x1c9c39589630f12 0x204416f83571a7a 0x9761958855116e 0x24642cfcd170eb5))) (q (q (w 0x16ae35186a5123a 0x28c4373425d84ba 0x22dc40882df06ae 0x338c124898e8dcf) (w 0x2e6c12384d307ae 0x1b9c4f589cb1616 0x1914325891d0d46 0x215448f825d0d22)) (q (w 0x2bfc28d88cd0052 0x91e014891f11c6 0x97631886451af1 0x124c27786890271) (w 0x25dc4f589cb0932 0xe14393878903be 0x233441983311412 0x247c123862b11c6))))))) (q (q (q (q (q (q (w 0x133c48e86a30052 0xa448f825d11c6 0x91c41988e30662 0x13344ee41df919a) (w 0xa448f81df04bb 0x1a263e3853683bf 0x1cc04a819f0f9e 0x9ec01d86ab0d86)) (q (w 0x2f2464b801b062a 0x56c4f589cb0a5a 0x1c9c4b1871708ee 0xcc443c88f50702) (w 0x20cc40882df0216 0xc52039c8e310aa 0x56c4f98065134e 0xcc44b1871708ee))) (q (q (w 0x16ac69e46c38216 0x1cc12686c30e4e 0x215441988110662 0x33c1d1407391c6) (w 0x4f4066834f083a 0x1b6c36a8a1b027e 0x24444e5896d0ede 0x13cc4ee85050796)) (q (w 0x77c408835700e6 0x91c41983310216 0x22dc46689130c22 0x21544718029123e) (w 0x336251864280e7 0x1a9a067c6ed0d5d 0x2ec407280eb0076 0x4f608f896d133e)))) (q (q (q (w 0x2dc40efc4cf1239 0x77e35181de8747 0x64c4ed89eb0746 0x934471891f116e) (w 0x27ac0c989da8747 0x29d4214838a883b 0x238c0618bc31412 0x77c45b891b04fa)) (q (w 0x1d5a2d5c8e30d1a 0x2e345e187a3020e 0x16ac31881df02aa 0x246c13e885511c6) (w 0x247c20e88cd116e 0x70c16341558052 0x1940fc82dd0496 0x4f44cf8bb10d5e))) (q (q (w 0x1c444ca86bd023e 0xb7466a413d8d32 0xec125839f0386 0x39407581f900ca) (w 0x41c5cc8bb102c2 0x11fc09e891109da 0x1af4388861b0c3a 0x2e344ca86990f46)) (q (w 0x9f443c891311ea 0x1a4431881df1236 0x554195832f065a 0x22dc466841d0746) (w 0x21544718029123e 0x1c3442a413d80e6 0xcc445b891b04fa 0x20cc0ef83a391c6))))) (q (q (q (q (w 0x233403988e3027a 0x247c20e8698827b 0x93447183870e62 0x16ac60188328b57) (w 0x238c1c387270e2e 0x1a422d5c24d10aa 0x21ec361c2af0566 0x1a9448c825b04be)) (q (w 0x9cc471891f0b56 0x233450480c28b57 0x30e13988e3116e 0xe2c31385911681) (w 0xa5418080c9171e 0x1d6c348835b0b5e 0x10740aa80c30c8a 0xa409e8855123e))) (q (q (w 0x269450c830e8187 0x258c384871702c2 0x28241c28a830e4e 0x42c47188b7123a) (w 0x1a4411a8b0082ab 0xe8c0aa86450eb6 0x215448f80c31066 0xa409e85ab04e6)) (q (w 0x30e47181df119a 0x52434a81910575 0x3040df82b3028e 0xa6c14b800b018a) (w 0x77e11b82ba82ab 0x3040a381490322 0x834662800b018a 0x55434886930c46)))) (q (q (q (w 0x30c19583311066 0xa448f88cd027a 0x1cc48d40c391c6 0x22dc466827304fa) (w 0x93455a838080e7 0x204416f885506ae 0xb1469e413d916e 0x22dc1ab8ab705be)) (q (w 0x167c48e41559022 0xe7c15580fc852f 0x1fbc129809700d6 0x11fc0ca861d0c3e) (w 0x85c276891b136a 0x41c08b811b1222 0x25b41888381052e 0x1c643d1872702be))) (q (q (w 0x1c2c38486cd0d7a 0xb245aa89190e1e 0x4f40aa86a30d4a 0xd5c55b82df123e) (w 0x25e40888b710aa 0x3f60858321187d 0xd5c55b80971066 0x25e45b881110aa)) (q (w 0x2ccc27686310651 0x41c08f87a31222 0x246c69b8acd0e16 0x247c126812b166a) (w 0xb7c42a83570126 0x20cc19588b71022 0x4ae47180970662 0x51c0a4819503bd)))))) (q (q (q (q (q (w 0x331400580c50182 0x1a443498623041a 0x20cc195891f048e 0x30c47180970662) (w 0x306466802900e6 0x92a09ecbd51599 0x1940fc891503aa 0x56c18b89c10a76)) (q (w 0x101c0838129122e 0x27ac27684e90812 0x4f442a896d1222 0x18c430d861d08fe) (w 0x1e8c4b689110d22 0x1c3c38586bd0e32 0x4ac060891b1a6e 0x25c19583311066))) (q (q (w 0x30c408835705be 0xa448f88b7119a 0x25e039885511c6 0xe02060c10b1501) (w 0x30e471824d0e02 0x39407580370d4d 0xde0858b7302c2 0x1aba095c5051395)) (q (w 0x1af409f821f006e 0xb5c189871f0dae 0x23d41c3838505ba 0x238c45b88791226) (w 0x196a01bc10b09e6 0x24644ee85130b26 0xdc35186a5123a 0x146c41980c10186)))) (q (q (q (w 0xde095885511c6 0xdc198851b1065 0xcc407e403791c6 0xdc408851b1066) (w 0x233403980970256 0x238c014891f116e 0x238c42a805310aa 0xde2628c3a8053)) (q (w 0x11c2039c4b10295 0xd7a04bc537098e 0x191434840c1988a 0xa61b980288187) (w 0x3f63938717157d 0x1d82095c6a11a4d 0xd94014413d932e 0x158c1e785868053))) (q (q (w 0x10c41d5413f8abe 0x5563058a630297 0x1abc0adc1171ad5 0x83607287ca83bf) (w 0x14dc10fc51915f9 0xa5e375853c848f 0x187a014c0291139 0x14f4066c61b019a)) (q (w 0x1abc35b86eb0f62 0xaae2a1831e8537 0x1a4215dc0c90529 0x174c30542c58c96) (w 0xc5e23d85368603 0x11ec611431f831a 0xca61ab88548643 0x5521c0c19d1739))))) (q (q (q (q (w 0x2a646254155895a 0x18321cfc5050a6e 0xdbc01443a388d2 0x994305441d913a) (w 0x164e29d861e8b0f 0x2b1a2cfcc65185d 0x106c2e845ab88f2 0x162c23c860c8b5f)) (q (w 0x18763c3813e88f3 0x2ff2311c5071845 0x223468642918522 0x2ae2366c6a30aea) (w 0x66404b46d58a36 0x21541b9889c812f 0x1b9e17088288daf 0x1812380cc05050d))) (q (q (w 0x1b44091470d8b1a 0xe7426141238d5a 0x2ec38046ad8732 0x94c1c446d1834a) (w 0x1db2387c2dd0e03 0xd2a396c0ef16f6 0xb5c357434b8e46 0x1bc03881228e47)) (q (w 0x8d41168d108eaf 0x22f42c488c08edf 0x1f2e2438a528f8f 0x20223e7c5910add) (w 0x20321e4ca890792 0x200a3f7ca8915b6 0x34e243cc35701c6 0x19145f1487b801a)))) (q (q (q (w 0x22764fd8a38911b 0x244e134826d1339 0x265e3fe82e10fcd 0x2f0a3c8c6a70f21) (w 0x153433249a784e6 0xb843cf49f38aa2 0x22e23cfc8631096 0x2a12488c91101de)) (q (w 0xacc4ce4a098232 0x286608f88ae8567 0xade34682b706bd 0x3ca518c58d0c19) (w 0xf443d740f38d92 0x1c36136870c8d93 0x158a3d7c27d1785 0xec3594a3d876a))) (q (q (w 0x1b9e373884094a7 0x29d645a82e11219 0x2a0645182e11981 0xd761ae835b10e1) (w 0x2a0e13e84870c3d 0x221449988f71301 0xd361a6882c9303 0x2a1217bca1105ed)) (q (w 0x177c4344a118906 0x28e40a784de9513 0xfd42714a99890e 0x89443d43f5823a) (w 0x56255bc1f7156b 0x236a55cc99d001e 0x2b3646988d71a4e 0x219256dc99d02b1)))))))) (q (q (q (q (q (q (q (w 0x33ca57fc8dd133e 0x346456d4b0186b6 0x2443f4adb801e 0x24f2006c00f001a) (w 0x47c46d400f876a 0x174c647487f9256 0x28e44fd896c966b 0x2bfe57f892c9683)) (q (w 0x2d5646e811f1259 0x25325bdc4290c15 0x2e1e4a78951168e 0x2e46415810d119d) (w 0x20d21cbc24d072d 0x2a925d4cb7312da 0x16fc5c94aa58a76 0x2f560d585ba9793))) (q (q (w 0x351a031c23700c5 0xaf443c42378342 0xd761a9835c90f3 0x34025fec5291aa1) (w 0x1a940824c058a4a 0xfd629383f4820b 0x2efa293c6a11a19 0x15342c24bbf8a26)) (q (w 0x16160df86588a9b 0x347a32cc1a30de1 0x69c67f46f18346 0x17362a785cc9843) (w 0x2c4a5c1c52b1705 0x14b409e4b13834a 0x14b62918a98827b 0x2fc206cc6a501b1)))) (q (q (q (w 0x192c5df45258a4a 0x2efe2a88c209533 0x2dc21f2c52307c9 0x1a743cd45238d46) (w 0x2dc6115887a8f37 0x282c3488b150ca9 0x3086697885a97e3 0x134a64bc0df16e5)) (q (w 0x4544214ca58eca 0x233c27c882a995f 0x26dc5a38c8c99af 0x1ce28a8072991b) (w 0x338642f81731079 0x33fe29b895f154d 0x30ea680c17316e5 0x11645fe4d0d898e))) (q (q (w 0x1ab635688f49a2f 0x32e268fc5050a6d 0x20f2646c9b7191a 0x325e40d885f192e) (w 0x243c621806d147d 0x247c43287ff1042 0x2e1e6468b869973 0x323648c8c9711ad)) (q (w 0x112a64bcce11035 0x26b211ec5b7047a 0x25641a74ce199ae 0x256638b89cf0626) (w 0x1aea4e7c33b1805 0x307c69d46bb8216 0x34ec42b4c03820e 0x6ac6344d2785fa))))) (q (q (q (q (w 0x1de03b8cd898d3 0x11266cc20b1aa9 0x14442764d2f86de 0x239466e88e09a73) (w 0x645294cdd91d6 0x14444204a538366 0x13e02b804e9a8f 0x1c022c9c4870b25)) (q (w 0x2ffc1d5470185da 0x2a8c11385849aa3 0x2a8c5fa4b35966a 0x6bc0d581b9035a) (w 0xea422f8d508357 0x35560fe831497eb 0x261a2ebc5d71915 0x23aa4c3c9770e4e))) (q (q (w 0x1a2c38d4aa5954a 0x23a455288ee8d17 0x2a9667c88e08e37 0x1a526abc2171345) (w 0xdcc0224d6386b6 0x314063862e9acb 0x35ae1fe84ea818f 0x35a2508c48b1421)) (q (w 0x2143544d6988da 0xdc451d4d6d8812 0x124c5854d6f86de 0x2d441af86909ae7) (w 0x217429589169aeb 0x2c2c65f83aa922f 0x35de0458a3a997f 0x203a6bcc3fd1789)))) (q (q (q (w 0x293c26c4d7b82f6 0x2f12527c8a9115a 0x17645a44d7d9616 0x29a442f4d7f874a) (w 0x246a6c0c85b10c2 0x14ac3924d8394d2 0x14ac42d47259382 0x14ac42f4915922a)) (q (w 0x29c466649c19232 0x25cc4bf87b5096a 0x14ac4308a570f42 0x2ef225ac91714a2) (w 0xf9c3de8c6314ca 0x16fc34b8a6912e6 0x2acc59947bd8aea 0x141462581bf046a))) (q (q (w 0x25fc53e85e692ff 0x179e2b285051896 0x314a534c3a915d1 0x1f0c57e8d250532) (w 0x4ca538c9cb08d2 0x14dc6318ae50532 0x4ce4e584690f86 0x328a53ec149033d)) (q (w 0x318c20387db07c2 0x82610482709567 0x13ba098c13117e5 0x13a2571c40915c6) (w 0x2132206cb53081a 0x27b2466c8cd0a56 0x66c4f64ae986c2 0x2a7c17282e11006)))))) (q (q (q (q (q (w 0x2a7e6b7852b1096 0x35bc425852b116d 0x2fce2958860977b 0x29c4629cd7714d5) (w 0x12d46c14a718e4a 0x29c44e08c53122a 0x159457e8a510e4a 0x290c29b891713d2)) (q (w 0x29c627483e713d6 0x23342958a9f10c1 0x29c254fcd6f0052 0x27a429b8a9f1576) (w 0x27ac2b28afd14a2 0xf5c09b8c9e94e3 0x27042958d82826f 0x4dc48a8ab31b02))) (q (q (w 0x129c55384d307ce 0x2bf45288b6d14e2 0x15244f489eb0aca 0xa645174137922e) (w 0xd445fb4a2f93d6 0x16340048bf106b6 0xf04012856d0b16 0x18c4545400994d6)) (q (w 0x1fbc599886114ae 0x65c0a1852b10f2 0x35bc5fb8029119a 0x12bc65f4a71977a) (w 0xc740cf8b3300fa 0x245453883611a12 0x25fc2a48b6d0012 0x28bc09b85e70a6e)))) (q (q (q (w 0x13b44f5856515fa 0x1c641958abe8013 0xb24318870b0d22 0x200c13e82e5096e) (w 0x2334295887910c2 0x243928abb0052 0x2ef46b784ed020e 0x4dc5718a5116da)) (q (w 0x27ac2b28afd145e 0x28c120808e8013 0x1c1eb8a63089a 0x24253849d09a6) (w 0x28bc09b85e70a6e 0x27ac2b28b6d15fa 0x33ac3198bf28013 0x1ef448d408f93d2))) (q (q (w 0x111464f8915096a 0x11a44e084a709d2 0x27a44f580091616 0x245c2a48a51011e) (w 0x27ac0048657145e 0x2afc536861e826f 0x2a5c430853904fa 0xa446681390a56)) (q (w 0xc740838bbd1ade 0x11fc348832b0286 0x179a18eca8d09de 0x4dc4f5800908d2) (w 0xa6418e898a896b 0x12d4674873d0ca2 0x118c22e8b0b026e 0x272c4f5800908d2))))) (q (q (q (q (w 0x1a141c889ec8013 0x200a09bc1710c16 0xb844f6819b05f6 0x168a17dcbbd05ca) (w 0x19ac29c87b50f12 0x328c1d5857313de 0x1a5c2748c1707ce 0x35e4392431d8b7a)) (q (w 0xc7424984990756 0xbec48b8c0b026e 0x244f58ae30a6e 0x67460c8374863b) (w 0x9240128b750e4a 0x134c1eb8ce3131e 0x244f58ae31ade 0x1c4443c82c8896b))) (q (q (w 0x9cc192878f0052 0x12bc29c862b0b46 0xff45b684b513de 0x35bc27684e907ce) (w 0xbec5de89eb0012 0x35e45b644b794a2 0x124c24c84b50e4a 0xc744e085bf096e)) (q (w 0x245c4f5800915c6 0xc7629b89e914a2 0xd944668b8913d9 0x1efc3988a3b06d6) (w 0x245455989c115a6 0x14dc0b882fb063a 0x27a452889eb0d2e 0x2a345e28724863b)))) (q (q (q (w 0x1822b2c9eb15c6 0x4e414a81bf055e 0x35bc31580c5064a 0x12bc4da8a430012) (w 0x2c2c29a84930962 0x2418e846b08ba 0x16f425b406193d6 0x2425a81370926)) (q (w 0x4de528853705f6 0x263c17dc2411475 0x27bc1d583d714c6 0xff45b681370a8a) (w 0x245c4f580090aca 0x18bc0638c0e826f 0x1c9218ecd6f09da 0x151418e84991aee))) (q (q (w 0x2db4204898f096a 0xeac1eb8b290c9a 0x14dc2b283fd1532 0x184004813713d6) (w 0xc7643c8328826f 0x11a422e8a991615 0x1844f581370653 0x34842b240618012)) (q (w 0x27ac32b806113d6 0x35cc2b2406180c2 0x1844f582991316 0x2702004c9cb0012) (w 0x70c2df8ce30266 0x1c4450782cb0cfa 0x245c33487bf0f6e 0x201c18e8b2f05ca))))))) (q (q (q (w 0x1a5c2988b6d07ae 0x27a45de84f31ade 0xeac4f589d70a0a 0x18600485010a06) (w 0x141c419852b1045 0x23c03041338012 0x2942030c0090a0a 0x24281806115fa)) (q (w 0xb945b6880680c3 0x23e5de80090a06 0xf5c5978c0b1565 0x25f42728b0e826f) (w 0x302c5db854507b2 0xa6628085030a0a 0xeec1ec82fb078d 0x101c59781cf1afa))) (q (q (w 0xeac4f589d70532 0x18400485010a06 0xd1457488cc85f7 0x25f429c8a790676) (w 0xeec22383e709ca 0xeac4f589d709e6 0x18409985010a06 0x27a417d89c10b7e)) (q (w 0x28ea1e3c0090a0a 0x27ac1de87251ada 0x2428085030756 0x139424c8447077b) (w 0x245c1e3854512fa 0x244eb85050a02 0x1e3c06113d6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,14765244511),(6,981883686357368922),(7,8855473044873370263623),(8,1116972981198831736),(17,1094501713648107550),(20,12483739734),(27,136905372696736),(34,1425502),(39,114363102224523),(41,47283362340895),(48,133055605096543),(49,130302598029450),(52,16309092526),(57,959370085461631116),(59,1058472370161983627),(67,864778549227216960),(68,1040445877024710791),(70,936862535235526815),(71,986375187933683769),(72,927837191354318991),(73,100066162573463),(75,14765203601),(96,5132046387855317505098096957554844),(97,1139547611231649980),(99,133605830647955),(102,921139219441970303187357696050),(103,10884029392041627942946),(108,4237577169922119083631047376055497164277121058),(121,118477903405421912725274630),(122,1540294300586926150),(123,100065759912075),(124,4722848418613416312911),(126,11843327642267988451354),(130,13577312602188029632529),(136,1121528814205796553),(145,1825580289944514897476308764278790),(149,13872496542763753201720),(152,990912328303370379),(153,120407127220252),(155,76171477306270118623961289),(158,4722722284834474115089),(159,891425031574052344718489354278),(165,130306960687304),(170,132505983910064),(172,1094498968896159890),(173,117570471193471488694116358),(174,255041945144094650692129701905),(212,91819019944070),(213,74962367019223544285446278),(214,98416089710726),(215,124804368777350),(217,14905419600110310195234),(218,92918531571846),(219,95117554827398),(220,99515601338502),(224,194621209362531),(228,1324087979945549830),(229,1324114368224616454),(231,1058466322915647630),(232,9187577560622870315189),(236,8523413684433464967302),(237,1035927981531660455),(238,128106460790951),(239,16616688732437931716369072554770653190),(255,1342104577746755594),(256,1342130966025822218),(257,8043735295270669844679),(258,113813010899089),(259,38689869460746878073749542),(260,581889853803349746673868144784),(262,117570471175457090184601610),(263,837765199746654346),(264,1053944579064430763),(265,1053944578930204810),(266,1080981022584717456),(271,16711917725),(276,2332724719933924086383570313297926),(283,1819518574713471015),(286,71335294263840300300902575),(291,136903157612701),(300,277328793864097631546246447120),(302,16980353177),(309,139104932995265),(321,11289668611578937106450),(322,83566574952471),(323,11289920815357093109778),(327,1099011913835569335),(328,1094498968963309715),(329,11585118278274758623261),(330,837769598330101906),(331,213862125977699),(332,5030639293411121663376351271968969),(333,4125806661722910743014263376384913609589063714),(336,1085495067505197165),(341,9335174031210683621558),(342,7084382990303103352984),(345,134702188298408),(346,1139547611096924190),(347,626468994619191869697254850716),(348,76473561182725833286451372),(349,950361788171845811),(354,1139544311153205436),(364,138554908754100),(373,15975456864322930016288),(376,111611974123661),(378,614054529363309102598229131288),(379,2434136759790973803798492227059736),(380,1121521114201645228),(381,1117025213437165663),(382,711654509138894875),(383,6862891406993494630427),(384,1139543212648169648),(385,1540278906819895327),(390,7505387856700126030729720984199195),(395,132505916407953),(398,819742003801022487),(399,132505916399761),(400,132505916383377),(401,7600896314770914394139),(403,100949254004974105169363023),(404,1139544312092696783),(421,2515266397298923014271456770277404),(422,7084400972808057208860),(423,104575551798932480008347677),(427,100065758928919),(430,1139514620849135674),(448,120960172171409),(453,16711778457),(455,76171477315285565692346578),(457,121510733349021),(458,74962367014719950362837190),(459,869298094524858417),(461,262473514573395310948597170186),(463,9335169527060226113689),(465,132506722099376),(478,8486488671636799242335),(479,1646745),(482,1058472916629209118),(483,1117021365146468447),(484,1116992773347090489),(493,8855274911783164182555),(498,4243192539750297124886),(500,2028466291749516073564784185065478),(506,12765628834200420605963),(507,12175256455500821782538),(508,4722884453457749270607),(509,12175328519691929477130),(518,8117553796213143863435),(519,9298244509316563935374),(520,73148646153823889913397452),(526,1523798),(537,62871780364736984255660168),(548,34760417753075173089165326),(557,247613398288011824690650169360),(562,1121528814205788361),(563,116562259992721),(568,14228791441),(569,1139543210634641553),(571,86441664338046867269173273),(572,1085494517279621265),(583,12470404365078758055954),(584,12470512451469814947858),(589,517286689427102108695301729244003095109658),(591,316949224343168704206558650393),(596,126458535731405),(606,75264524597064074880721096),(612,9298240006267967611082),(616,708168201471382084932696539167),(620,37783396492972694723559456),(644,1139531116543705242),(645,262473513392650549699564290058),(647,63145348290971402350547985950191345693),(655,139103053611165),(656,1135026966354985116),(657,4464535439940503601184),(658,12765628834750780792858),(659,13577348635934797389872),(662,856757874586225719177164103711),(670,194620672491619),(671,194621209395299),(672,11806479192865622130736),(674,15705358563),(675,16242229475),(676,16242262243),(678,297137347494716228791800496162),(685,96718677800186443045756969),(691,224308023345251),(705,931039717589282765553613455432),(706,9335169527061702738093),(707,1085497266528444561),(711,918845935957803149),(713,111829881547431942942285874),(715,1135039056150757441),(716,133605831123122),(719,626472924403067052012930293960),(725,1085497268072161425),(727,13429788193594314154028),(730,1058470171474796714),(732,129207784546474),(738,2535581007851665260734022372622370),(740,4612109392530448449568),(742,277331515939561726010775109666),(743,2515288693821595256373964144181282),(744,13429788193594314162220),(747,9150670557278186627245),(750,120407261946010),(755,9335169527061635883215),(756,9298244509318241452204),(760,136905439797450),(770,1085495067438088337),(782,1010267275345448851108805279782),(784,8855256846250518388753),(785,120410483171473),(786,10537345169),(790,27808651550416138681237526),(799,13724918087124272185396),(800,931043344366755122988932989012),(801,13724936103172250435636),(803,8966203116541158580430),(810,1139545409590984885),(811,16711819471),(812,30225285546889652440727562),(813,132506722140336),(814,114852675792881974466011165),(817,63145794043468081231188187460934246448),(823,23879015370781403396653070),(834,72846488431799445993488416),(835,9335156015712461103312),(836,139102986404000),(837,9335137990317962666160),(844,28992077918),(851,14351864145614343323654),(852,1035941727305842822),(853,14499438098204019736582),(854,188022797131798),(855,14315123789751604543522),(856,2312442300355490579888528234397714),(857,14942159955973048975366),(858,15089733908562725388294),(859,15089887040847405711394),(860,3449143),(861,279798327746243231345021263889),(862,3514655),(863,3547451),(864,9335137998015349260457),(865,139102986346675),(866,193138594659002634868287946758),(868,2434178864865653283477311055216692),(870,7627097171416228316220263823319101),(871,3547417),(872,282270278373146871828672757766),(874,139100838666357),(875,704542),(876,233104854622302),(880,2535600816102142132265419658395682),(881,16712081617),(882,14499591230488700059682),(883,9150404801458388541468),(884,14794739135668052885538),(885,3187043),(886,3186983),(887,18136064257745605194104854),(888,30225396254380090508771338),(891,8560329705972183711912),(892,14647165200672710262850),(895,133606435250377),(896,96718788480624495413166097),(897,3186995),(899,4722789854223926640666),(900,3383607),(902,1085494517682217105),(903,96718788228417418722279441),(904,3547447),(906,2028399433919380983149711151349784),(907,3383611),(908,3416379),(909,503678055741847056802576998222240935002176),(912,129207314825421),(913,960671696029278924051612762146),(914,711649014735487071),(918,26296202859679909463449626),(919,2596381181641910286021285139103758),(920,3547457),(921,3285347),(922,9150670557827942686920),(923,3285353),(924,14942313105852063088706),(925,15052993570294320398402),(926,76473745650166570851860680),(928,3383631),(929,1508763056686776390),(930,4722789871818260496410),(931,3514703),(932,2028466291749516060052333485178886),(933,3514715),(935,3318099),(937,13208413754460270772294),(939,14955417426364607916704153666395979791),(941,1139547611231781084),(943,8892375600151817486536),(944,10551893412126692425745),(945,12953501750),(946,14295892128),(947,247616118703174372530829410332),(949,1080944184179867760),(950,10551929453568162258970),(951,1121528813870096557),(952,576508585757302815),(955,3383655),(957,1058466323251216591),(958,9335169527061300281544),(962,1544791853705740358),(964,3383659),(965,3416427),(966,3481963),(968,13466420430076284846086),(969,1085494518957547718),(971,3210102781039014453262),(973,4612194984015461744688),(974,8707921672962785788108),(975,5030488239637206808193806773780510),(976,9298275992726473170974),(977,3416435),(978,3449203),(983,38689869402176441069002778),(985,123615100291544634567647238),(988,3449209),(989,4929066279031579845472555744329754),(992,316940156329556390618482655263),(993,1035948324778795213),(995,9187527987483609186358),(996,1139543211507310793),(997,104576695600647841765384221),(998,792729752825872427),(999,1121523314097201318),(1000,13577366650333306880080),(1001,16980582621),(1002,12765561280205473407007),(1003,1139544312226996437),(1004,34759975013172765759053838),(1005,623996742093032377856596467912),(1010,11806479223652350337056),(1015,1116998270905163831),(1027,10201325592),(1043,114859759342597481028821024),(1059,11585118263981107462170),(1060,1581110),(1075,139104932724896),(1076,1121528814205984976),(1078,819735405792378934),(1080,837768498281513018),(1082,864771402066083904),(1084,711652309847171095),(1085,98967590625448),(1087,9150566947541339070491),(1091,12952723479),(1094,9335174031210079535316),(1096,1135006073687965820),(1098,6774919088359350094984720541106190),(1101,14832697501),(1102,1292596321081548822),(1103,96718788228419618550841369),(1104,4722911480553876996152),(1105,819754099772031030),(1109,1044962120431968431),(1126,102265185361978),(1160,981884780364947479),(1161,1085466478256726161),(1162,126454441230431),(1196,68626344792006845190309010120823250970),(1197,9335174030110165172429),(1198,196819561537571),(1199,14228791499),(1200,113813011112078),(1201,3383583),(1202,2629919),(1203,11843233051280771596310),(1204,4722789856972772868128),(1205,10589007594799740878880),(1206,10551947470165694996502),(1207,3088705),(1208,1094503917638443206),(1209,1693419988130340967),(1210,8486484160886587252763),(1211,27717009502),(1212,13651153631026661179442),(1213,7674755370651767914550),(1214,9298276039463033012434),(1215,1139547061408719021),(1216,594245071879327059109264850984),(1217,3481959),(1218,11806479192865622065184),(1219,626464155521392693809531781152),(1220,544999334170386526),(1221,1058466873409683663),(1222,1099011913835307155),(1223,116562125701262),(1224,3547423),(1225,309521584107542002496432750657),(1226,28723642462),(1227,9150404794861318774800),(1228,8855139778499468304443),(1229,6490910862178492698276088439570464),(1230,98968060395688),(1231,10551947470165694996494),(1232,113812742217870),(1233,282280554095039643588122443794),(1234,11437526296992653131814),(1235,6604510890821396422682),(1236,62481180045575623294736281731837919280),(1237,837771247731761298),(1238,14020088512500852293692),(1239,2629947),(1240,995401079087382592),(1241,1085497266528444559),(1242,120960977207450),(1243,576527279736995896),(1244,1139547611231568050),(1245,1139543212648317130),(1246,2596381181642057859973874815516686),(1247,1581086),(1248,131951999451231),(1249,14020088508102268911676),(1250,3481935),(1251,12618090917005437362255),(1252,232749654376493142173167067150),(1253,14631026783),(1254,4612194984015730294826),(1255,11585118260681968443421),(1256,2842939),(1257,2580767),(1258,120960977158219),(1259,121510733422799),(1260,28186771550),(1261,139102113759385),(1262,16980353224),(1263,990912328437964954),(1264,1139531116141191322),(1265,9335034373986998501454),(1266,116562259992776),(1267,954878032853188672),(1268,138549069316191),(1269,13825720415),(1270,12885680192),(1271,16309305557),(1272,2629943),(1273,206716776947813),(1274,12654984380961251581974),(1275,1139531116476776608),(1276,3449175),(1277,2810143),(1278,28412966809682179250143254),(1279,3383639),(1280,8486439136441965019275),(1281,2547999),(1282,1139544860908986573),(1283,3210102807980673679430),(1284,136128068440738034159215693611858126782470),(1285,139103053766856),(1286,108207347069405839422177310),(1287,3416445),(1288,19109680895795185690677187267669344262),(1289,6715335502891617730614),(1290,14315123807345938333762),(1291,1139547611231699122),(1292,6863008500583537827867),(1293,3416411),(1294,3357699279667662995482),(1295,1134993976173994014),(1296,579425459663903088503338655944),(1297,136352327803005),(1298,1116998271308406814),(1299,9298280537558256320614),(1300,136348099592257),(1301,136352327802993),(1302,11437373169657520111647),(1304,1085494517749383337),(1305,12215115830),(1306,1085494517078286505),(1307,940873120095320660024565923891),(1308,1540294300586926102),(1310,13208332681419566997542),(1311,3210048738393644539918),(1312,133606435250389),(1313,990912328639307915),(1314,8929260079443331440723),(1315,1134992872366907451),(1316,4612109392529710120989),(1317,8486340029205837258813),(1318,8929061886975671803965),(1319,623994926232087909331838107680),(1320,136350046027871),(1321,16616688715104353277841031299877453839),(1322,8633787858466026315806),(1323,8929278060856559296542),(1324,132505111175335),(1325,9150670557827942449320),(1326,8486340030308973068315),(1327,19949416044135956002979846),(1328,4722789838828884639758),(1329,16174882992),(1330,3481969),(1331,12214255646),(1332,1090001416717295821),(1333,1040445877024571527),(1335,8634058125027579117706),(1337,7084382987553988771984),(1338,9150512902143969075257),(1339,5111783787106199810167835981381839),(1341,3039543),(1342,36557664572243207490983329423959392396),(1343,14027448473),(1344,74960116241692341310070841),(1345,111829881506892948957519927),(1346,2028448957264014187361744988487686),(1347,2028404384168011861222355525255174),(1348,9335174030110903369933),(1350,120960977551507),(1351,1139544862318362829),(1352,990912328639144095),(1353,132505379938511),(1354,1121528813870399654),(1356,9335147007963584700620),(1357,1058466322848465038),(1358,129207784038539),(1360,13872528070709923864632),(1361,1139543212648317098),(1362,1035941176878358592),(1363,1089992070801293514),(1364,12618090908207934595091),(1365,1139544862318485724),(1366,1085496717980852429),(1367,7084261359569871495198),(1368,1139531116342493384),(1370,98967926169768),(1371,128105185681579),(1372,8966135553197476249768),(1373,990912328639144083),(1374,139104060407989),(1375,11585073225236054728730),(1376,1139544860908757149),(1377,1094495670428672202),(1378,4612109392530448465962),(1379,1085497268072218825),(1380,9335169526511208620205),(1381,9298086821201158496334),(1382,7626800101776549144912080545464376),(1383,1058466323049865370),(1384,1080959577744744497),(1386,93700311349817185785012246),(1387,104576695564619044209549341),(1388,851278747542053002),(1389,1094494568299462824),(1390,12886204480),(1391,14161641672),(1392,3449191),(1393,990912328505090187),(1394,14832853192),(1395,132505044336775),(1397,7084252354570109820987),(1398,14832722120),(1399,1810641),(1400,936862535503962271),(1401,12885426206),(1402,120410617782426),(1403,9150670557827942711496),(1404,16443343048),(1405,120960239001757),(1406,2040012),(1407,708177872841491411418101317646),(1408,76471642491624498616574016),(1409,105563787100214),(1410,7674777890849598996510),(1411,8634112159971199967296),(1412,1914089222441615402),(1413,14228791503),(1414,106115086336030),(1415,132505044336838),(1416,100059853537310),(1417,2028404386284037923462673126735878),(1418,9335169527061703000269),(1419,16174973137),(1420,16644677784),(1421,13825851487),(1422,1139540462862180509),(1423,14765596832),(1424,16980476117),(1425,120960977641674),(1426,14765654049),(1427,1785951),(1428,9335151511563212128460),(1429,13826056326),(1430,1094498968963555482),(1431,1058466322915647686),(1432,136905372819688),(1433,139104597270716),(1434,626472622208528154501192302766),(1435,1044962122311000233),(1436,37783396492972694656450592),(1437,10551947485558790660121),(1438,10551929440923711389721),(1439,2842911),(1440,34759975013187609233186838),(1441,120960037953681),(1442,576527280542302264),(1443,563016481593081912),(1444,139104597409992),(1445,34760602292582301121044559),(1446,2028466290842674116885172300431366),(1447,1099011915513651410),(1448,139104597278893),(1449,8634067138824709456076),(1450,9298140900131283918875),(1451,11806479192865420607517),(1452,4464634519132641361952),(1453,76171514199766513923891408),(1454,1121523315976560841),(1455,145657470096019569166547312004427082432546),(1456,13356005721448725102666),(1457,1121528813870252208),(1458,1062978719844114637),(1459,28455207006),(1460,4612194984016132948048),(1461,127558852821198),(1462,1671321),(1463,931027632500442595833430671385),(1464,130304208887976),(1465,86441664356061815668711446),(1467,1139539913509396685),(1468,1139539913509298381),(1469,1085481873164558512),(1470,1085496718383546573),(1471,1058472370229600461),(1472,34760417753075173089165338),(1473,3210048751038095417370),(1474,1058472370498035912),(1475,5111781311528574055189794104524856),(1476,96718788498638895130804256),(1477,38689094625413994817773590),(1478,27918336094),(1479,1139547611231748280),(1480,8043618171433854951451),(1481,4722929496601989464156),(1482,15200693646216236204092),(1483,1089992070801252557),(1484,4722789838828884672534),(1485,1094495670428213395),(1486,120960171901073),(1487,139102114029721),(1488,10551929453568162258958),(1489,62871485144761566481203340),(1490,91819019985034),(1491,284754923422195782868470538262),(1492,708167594684214036332414230550),(1493,3514711),(1494,96718788228419618752167965),(1495,11437373169657520209951),(1496,4722789853673566847002),(1497,1035942277397692616),(1498,4722789852024635015190),(1500,132506990280849),(1501,4722888963654916227154),(1503,37783396502000237560561704),(1504,21269554674675570541391111796107165713),(1505,4722789854223926706202),(1507,76171292834334579537576138),(1508,38690238436166247341867100),(1509,1040455772965290188),(1510,12619077196526933065735),(1511,9335169527061367455956),(1512,127008761233513),(1513,103674724075314191601696800),(1514,8670987639219748421766),(1515,8966176093294126809288),(1516,1044962122311254216),(1517,76473450479738995181469900),(1518,1040455772629491847),(1519,990912328638931103),(1520,139104530301141),(1521,1099011914909565140),(1522,38689094508320405579890717),(1523,129758144512075),(1524,1094503917571129548),(1525,123617277192009961460531234),(1526,1085489020191482032),(1527,38689094571355955815170065),(1530,76473708761179823164465352),(1531,837756402579759239),(1532,1139543210836074669),(1533,544755278406032920444406988938),(1534,12322888959833724805134),(1535,76473708761179823231574216),(1536,9335174031210750632136),(1537,76472306623941944652587035),(1538,12322906976431257542726),(1539,11584848044704326213661),(1540,1040448076048335047),(1541,1135039612953878729),(1542,8634058125577939419334),(1544,1085495067773624465),(1545,76171182131347190535807180),(1546,16617114724944771795730637837180223498),(1547,130306826453197),(1549,1058466322848276625),(1550,9150666051477522112583),(1551,1139531116342476954),(1552,8486430102296889712670),(1553,120960238985361),(1554,13758603409),(1555,896337203100432245440337813611),(1556,986402131404865678),(1557,5132046386646391757549858316468368),(1558,120960976511003),(1559,9335174027361318961352),(1560,13208386729564038815782),(1561,1914087023150121030),(1562,1058466322848104590),(1563,990912328102273183),(1564,112163609231488),(1565,132505916833952),(1566,127008761233447),(1567,86441664356074460052430873),(1568,10551929440373620023313),(1569,9298194954321929101383),(1570,1139543212648267957),(1571,720663361620238351),(1572,76473745663681218024734920),(1573,1139547061408858332),(1574,76473745663681217957617864),(1575,132506990485703),(1576,132506990485680),(1578,16712097966),(1579,76171477315286115515269330),(1580,8486434613047034208390),(1581,1094504467595583690),(1582,1139544311555596466),(1583,127558852821063),(1584,1058466873409249419),(1585,126457797533898),(1586,1085496717980950733),(1587,1630361895557636173),(1588,623994324019996159026714984582),(1589,127008761258150),(1590,73450951463264434129682638),(1591,139104396075209),(1592,515045625596326953934933082138),(1593,15200693613226860347424),(1594,139104597410001),(1595,133056679338189),(1596,797222905616375946),(1597,1058462474557808840),(1598,8670987639222433071242),(1599,13208386729564038815814),(1600,986399382491603098),(1601,13651113095330338922551),(1602,9150666051479267508390),(1603,1040445877025063113),(1604,9335151512113035043016),(1605,9150670557827942441133),(1606,5801363414084115209633526560047136),(1607,8707921672960638042284),(1608,123616834470152191827386402),(1609,13208413748962376736809),(1610,1765440743427858438),(1611,8855148809893817745441),(1612,282280554205729115229634494482),(1613,1121523315976298665),(1614,1612398074985767010),(1615,1117024664487215302),(1616,1094495119531794579),(1617,9298244509318241714379),(1618,1117007070220255384),(1619,9003105611338009493716),(1620,139104060276936),(1621,139104396075212),(1622,86441553801713007995387935),(1623,9297861642867312123931),(1624,1139543212648112304),(1625,13208332681419164295238),(1626,1040445326933483655),(1627,13355924648406880313355),(1628,623991300635229710408712421408),(1629,130306356682952),(1630,9335151511563212128465),(1632,1116991675178483832),(1633,1040455772562309254),(1634,8966135548799832473746),(1635,114852675792886373519163437),(1636,96718788228419618215272465),(1637,127007083511974),(1639,129206173147179),(1640,129204025663563),(1641,1878064824006098994),(1642,11437499272096421175334),(1643,8043618171438351753274),(1644,1058470171944280203),(1645,13577744960948678787120),(1646,7018293144695921616952871096942618),(1647,11585118260682304167978),(1648,7707855447465569746147547103592506),(1649,127007486189734),(1650,139104932716704),(1651,1139537714150498503),(1654,11031450212346624032774),(1655,13355924648408021327914),(1656,810742502202261534),(1657,864790096045736000),(1658,1000293334364073782189368819741),(1659,1094503917571063974),(1660,1035933472713662528),(1661,1139539913509036205),(1662,1139543212648366256),(1663,1089992070801293472),(1664,86441664356061265778647062),(1665,1139547611231781052),(1666,8486321992267675230262),(1667,9335151511563211866284),(1668,990912328639144093),(1669,1085496717980590253),(1670,132505916407961),(1671,139104060244156),(1672,1121528814205984944),(1673,102814940921886),(1674,1139544862318485692),(1675,100949475365900790123339790),(1676,124806650757288),(1677,9187577554575019221164),(1678,8929151952371149840465),(1679,139102919458976),(1680,136903896195275),(1681,9150404784419448447030),(1682,126457730384033),(1683,981871590654828571),(1684,1878064824006230066),(1685,247604330274300416515931127814),(1686,4612231017210527318076),(1687,1499230),(1688,1040418382992457758),(1689,511805950032624824711865959433723600863266),(1690,62476251402708055010567875212901515298),(1691,11437499272096421175318),(1692,1139531116342124698),(1693,981870484633411611),(1694,96718788228420168440864793),(1695,1139543210634838204),(1696,708167594684214036332414230542),(1697,75264524642109965081100456),(1698,94911671576630870917136428),(1699,9335169515515353694236),(1700,136355549028417),(1701,14832345241),(1702,8486213926217247629345),(1703,136355885154456),(1704,76473708761179823500034248),(1705,19940793260981850140194676532354359330),(1706,11585037196439035527179),(1707,2312442299146564760276648040136722),(1708,1324114368224616471),(1709,123617129618052973334986786),(1710,1040445877024596103),(1711,1914089222441812010),(1712,1058466873409659027),(1713,9335151509363249029277),(1714,1302622),(1715,1058466322915647623),(1716,1085487920612253835),(1717,8117553796213210980506),(1719,1499231),(1720,1121530463808970936),(1722,76473561092630749182853276),(1725,7600743148397011410975),(1726,116562125734023),(1727,139104597401805)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xef432e8ca11199 0x14144f484f30d2e 0x4ce03081330012 0x1c9424c898d09e1) (w 0x4cc2de85b7009e 0x283c3da86670c62 0x1d4c2ba87790eee 0x2f1c29c83ad122a)) (q (w 0x101c6098b2f1afa 0x1a5c17d89c1078e 0x275c28085030a0a 0x23c03089eb0012) (w 0x242818afd14a2 0x10a427740099396 0x11c02f406182d6 0x17e1b688dc808f))) (q (q (w 0x2d4a047c36713d9 0x2c6a099c3a90926 0x6143ef42fb86e6 0xdcc00443bd8302) (w 0x12d61de8a4e878f 0x2c9a25bc1b718d1 0x62c26984a717be 0x2c9c57280090a6e)) (q (w 0x151404481ae8a57 0x12de0d784b68acb 0x194641985291061 0x242a17dc2fb0011) (w 0x270a335c91b0a52 0x5b44c7467d868a 0xbec29583a707ae 0x2340ec470b8012)))) (q (q (q (w 0x246b783bb0112 0x2292044c2fb0a56 0x14e445388ad16c2 0x1c9c3c4850507ce) (w 0x141c40383bd0712 0x1264276829915a2 0x111c2048565025e 0x1fc0468b2f0112)) (q (w 0xbec29583bb089a 0x27b434b8d6f0792 0x2260048b2706ce 0x22604484cd0a55) (w 0xe9c61d8505026d 0x1c2c17d8b270a56 0x2cbc272838e826f 0x14ac1d383d718c6))) (q (q (w 0x226593808905f6 0x22214cc70b0a6d 0x22659382990a0a 0x263c046807f0969) (w 0x14ac1d3800907ae 0x2c9c283808905f6 0x2e9c1b688da8533 0x23144a9884101c6)) (q (w 0x35bc1e48299123a 0x2c9c28380890012 0x14dc004808f100e 0x179c593408f8e16) (w 0x226044813705f6 0x14ac04484cd011d 0x22dc29488b48113 0x14a4408408f9ade))))) (q (q (q (q (w 0xf1c62a4137901e 0x16245b542998112 0x38c5d388ca871f 0x23c6b780290a52) (w 0x194409b866b06da 0x63c4f6818b0312 0x822047c2990012 0x16cc30381f7044a)) (q (w 0x348455341378c16 0x22429884c5011e 0x14da047cb270532 0x23c26581f795ca) (w 0x30e2044cb270112 0x2b94099408f86e6 0x8961e08a9a8413 0x23a14cc42f0b61))) (q (q (w 0x118c22e80090d2e 0x20aa004c08905f6 0x22c2044c80b0302 0x1a6c4a8408f8fde) (w 0x32bc49642fb8d42 0xf1e004879e877b 0x117634d869d129d 0x118e0be81770fbd)) (q (w 0x12d6004811f09bd 0x95c06e82df1781 0x654464880b0fd2 0x240b881970326) (w 0x14a619989c289bf 0x14ae42b81771069 0x20b44068173109d 0x19460bd88008bcf)))) (q (q (q (w 0x169c292830b1385 0x25dc3c6874b0f8a 0x16fc34e86d9132a 0x269c3dd466b8012) (w 0x246b246978012 0x34f406e89668e17 0xd9402247258012 0x242e447778012)) (q (w 0x1e260048d2e8b93 0x2bda216c42d17d9 0xfbc335479f8862 0xcec08a86968cd7) (w 0xb8c0e282ca8d2f 0x1a7434f88ec8f6f 0x1ef60cb82468f77 0x112328c1770ca1))) (q (q (w 0xfbc5b040458012 0x214c0be87ec8fdf 0x1a8c486480791c2 0x1a8c472481191c2) (w 0x352447648a59256 0x2ed445848a79456 0x11e2456c009011e 0xba435748b784ca)) (q (w 0x245617e8312919b 0xe2248bc99911d9 0x4544ac49678792 0x1a8c47949598012) (w 0x208a4c6ca2312ae 0x179c32888030302 0x210c0bb88f28bcf 0x24b434f88e49333)))))) (q (q (q (q (q (w 0x146460583aa934f 0x9b443849c18a2a 0xdac02249cb84d2 0x7360e687ce93d3) (w 0x165e3dd859711e5 0x1d823ddc53918f9 0x95c39747cf82fa 0x224a397c00900da)) (q (w 0x60c3f049eb86d6 0x243a249ed9046 0x118e23189ec8e8b 0x93403281c30495) (w 0x1c441c481630596 0x27b600487311322 0x58a0afc00902bd 0x2425d41638012))) (q (q (w 0x58600481608977 0x13820b2c00902c9 0x2426e44e18012 0x130600484c089bb) (w 0x12fa261c0090985 0x2427144bf8012 0x10fe004843e89c7 0x10f2220c0090881)) (q (w 0x24221443d8012 0x26f600489bc8887 0x2922511c00914c1 0x245a34a2b8012) (w 0x28ee0048b72945f 0x25da524c0091769 0x245a249778012 0x264e0048992949f)))) (q (q (q (w 0x276234cc0090d31 0x245c649d98012 0x2656004899494a3 0x127a530c00916cd) (w 0x245d8449f8012 0x29c60048b9894db 0x2252287c0090a1d 0x2456248958012)) (q (w 0xd3e004834e94f3 0x81a545c00916d1 0x245dd42078012 0x2a6e0048be4952f) (w 0x11da4c4c0091311 0x245c944778012 0x2ace0048d40953f 0x2f0a562c0091a59))) (q (q (w 0x2461f4ad38012 0x148e004852295d3 0x273236cc0090db1 0x2424d49cd8012) (w 0x1e6e004879a8937 0x1c1a4b4c00912d1 0x245f747078012 0x272600489c89637)) (q (w 0x2e1a3d7c0090f5d 0x244504b278012 0x2d160048bc89143 0x32325a3c0091751) (w 0x246804b678012 0x26de00489b696d3 0x3372356c0090d59 0x244fe4b738012))))) (q (q (q (q (w 0x2dd60048b8a93fb 0x2882004c009130d 0x11a43058bb30852 0x2e1e4ad8afc930f) (w 0x13825c5c2631151 0x2ecc59d83e7167e 0x2bf25c6c10d1236 0x21825c9c469097a)) (q (w 0x1944778a3f031e 0x111c225869f075a 0x11a42ef842912aa 0x13e45c64b9982e2) (w 0x65c4aa8861107e 0x1f0c494826b031e 0x133c40e8b9910d2 0x2e4c57e85371236))) (q (q (w 0x256c4aa426b88d2 0x2bf413588ef0d3e 0x9ae26584691726 0x2e1a3e1c0df13f9) (w 0x15224fec4cb13ba 0x24fc2c485691662 0x1b451f815d075a 0x9ac485819d0ff6)) (q (w 0x21840cd881d01be 0x255434f88ef031e 0x63c430810b13fa 0x27f44aa869f11de) (w 0x9ac1b088d884d7 0x27f44aa869f11de 0x552135c91b02e2 0x1a7c47785371716)))) (q (q (q (w 0x9ae13589fd12aa 0x23bc13587bd107d 0x1b8c4fe89550d3e 0x24fe1b288a884d7) (w 0x7cc15649fd91de 0x35c43068d1b05f2 0x178c2ea85450b12 0x346412d8068855b)) (q (w 0x2eac2604b8b8996 0x1574071877f171b 0x2a9440688b111d2 0x2e661b98cb89727) (w 0x1a7c41087ff030a 0xa402282651726 0x133c5c5828b0512 0x2e2e29c84cb1892))) (q (q (w 0x101421a80490b6d 0x244049802d035e 0xa2414681db06ce 0x98c1338033133a) (w 0x2e141e18b8b04de 0x181c2a285730b2a 0x2bf4156860b10d2 0x132c3158627162e)) (q (w 0xc744254049899e 0x98c034409386ae 0x238a137c4cb04cf 0x12ea156c91f0d3e) (w 0x310c4a1831d8f0a 0x2a9418e88e8880b 0x9bc15684050d3e 0x2e142ea85730c16))))))) (q (q (q (q (q (q (w 0x14e426585451662 0x213a137cafd162e 0x41c0b8816b167a 0xfbc4d384ef1876) (w 0x1d644c8878d0b46 0x22c407184bf0eba 0xc7640688eb11c2 0x5c40b58b3d10c9)) (q (w 0x269c2778c3b020e 0x26443c685a307de 0x38c25f875d0eb2 0x252c41088c7121e) (w 0x29ca18ec31d0d3e 0x112c61d80a30482 0x346c17c82ad063a 0x16f42f184290c1a))) (q (q (w 0x21a42c48d710a86 0x14e458b8afd04de 0x11fc2658c49099e 0xf040d4426f8092) (w 0x15ac2b4846915c6 0x318a17cc589071e 0x76a18ec4691a42 0xdd20edc23f05a2)) (q (w 0x2674138828b031a 0xdb40cf428b8722 0xa54069814905a3 0x34e0df822d04d2) (w 0xac4132837314f9 0x34c4ce828b055e 0xcc01640d38722 0xdbc16989130122)))) (q (q (q (w 0x76c069828906e2 0x100c3058595035a 0x10a42158ca309ce 0xf0c0648c49099e) (w 0x2bf429b84cb063a 0x8bc0a080468123 0x11e3058435014a 0x213a069c2cf1355)) (q (w 0x219434f8141937e 0x12fc3ae899102be 0x267414480290126 0x178c06986710b2a) (w 0x41c192816b008e 0x5c4632809109de 0x3124267853715fa 0x32417c847f0996))) (q (q (w 0x9bc5f180490c52 0x1a7c4104047962e 0x1a7c4744049901a 0x62441640919286) (w 0x1a612f806881a7 0x33ca0a4c69f1122 0x178c0a4806904ce 0x2c5c57e865b0c0e)) (q (w 0x19242658c490996 0x2ae2023c0470cda 0x112034cbe30c92 0x1d0c221414984b6) (w 0x1a7c47041ad876a 0x1a7c42741db921e 0x1314023426790ca 0x37c0ae404784d6))))) (q (q (q (q (w 0x5fc1b98267021a 0x20b402282650fd6 0x55404882ad134e 0x133c0248c6303b6) (w 0x21a42658aed1136 0x2460238afd0862 0x11434f82651731 0x24434f88430302)) (q (w 0x10c4434815518c6 0x2bb457e889b0092 0x14bc02384cb099e 0x27ec2614091808e) (w 0x9a62658ae482bb 0x1ddc048c0470122 0xd3a023c0470fa6 0x25b417f426f93a2))) (q (q (w 0xd8c014428982be 0xac603681628517 0x26f2167c37310c1 0x22a2169c06d04ae) (w 0x2a2217cc86106e6 0x25940b042ff88de 0x22a2192c10b1992 0x5821c7c8c306de)) (q (w 0x2f454243918216 0x8c45b143c38942 0x2cc0af423190d2 0x1302059c0d701fe) (w 0x264434c45e3875a 0x1a223c2c1650e87 0x1f1406c46898a36 0xccc34c89770e62)))) (q (q (q (w 0x5dc17c48918d3e 0x24fc4778625107e 0x247e5078a509227 0x1740a28103015d) (w 0x1fec0be82f8815f 0x40e49f88ef1226 0x40c40e817b059d 0x40e454893f11de)) (q (w 0x2032167c3e30061 0x11643f542f982f2 0x244e03687ea87c7 0x34a49fc63311e5) (w 0x11a411840d389f2 0x26f624387449357 0x11253ec15d02c9 0x9f43964a8584be))) (q (q (w 0x47c086834c9573 0x2e2e228843c869b 0x138a5c9c2b510c5 0x16245984b3f967e) (w 0x37c44e8b3c9733 0x2276267882102f6 0x2cc45d3c54916d5 0x133c65c8ba98b12)) (q (w 0xeb40328a3e9763 0x32725dacb0f0896 0x1943ac898f1306 0x289c3ec8a390a76) (w 0x252c65189a70ae6 0x2ec45da83ff1a42 0x5c40c4886501be 0x18442f68247184a)))))) (q (q (q (q (q (w 0x12415684c50122 0x263457e846f099e 0x43444e4a278b2e 0x2445da8d21134e) (w 0x165c57e846f055a 0x12451388430302 0x2276479898d099e 0x99c51383bd00bd)) (q (w 0x17e4c68d21113a 0x28741d6808d0089 0x34844d3848700be 0x11bc156809107ce) (w 0x99c2cb898d15fa 0x6f416c405f913a 0x2d8c53982710ce2 0x2ecc57885891356))) (q (q (w 0x1844298831f00be 0x2bf423784cb0122 0x22741338597131a 0x17c25e8c3a80bf) (w 0x2bf423784c50996 0x252a02fc597131a 0x15cc202853b0b62 0x181c24389430a8e)) (q (w 0x2b9421889a710d2 0xab426580910c22 0x165c4c68afd08de 0xdcc0cf408d80be) (w 0x8bc052827105b3 0x181c30584350b2a 0x2bf42378537099e 0x269a052c597131a)))) (q (q (q (w 0x17544a58b4b0be2 0x18444a180a50b7a 0x76c51382ad0122 0x263457e808d00be) (w 0x2443088ba90b2e 0x23602f898d0b2e 0xec052c7910ba1 0x2f342d185a90436)) (q (w 0x1de43a38bab0f16 0x15740d6848b0efe 0x14ec3038573080a 0x10542f680911296) (w 0xf9c0ed88fd111e 0x10a44348c431286 0x165c57e846f011a 0x6b602f898d055a))) (q (q (w 0x99c46e831f026d 0x269c5c0810d077a 0x250c2a381ad18ee 0xf9c2148aed10d2) (w 0x210c02f81db011a 0x132c0488611144e 0x263457e846f055a 0x244c133405f8b2e)) (q (w 0x14dc4168189032a 0x112426e84f309f2 0x1d5450d848708de 0x13145c281db138e) (w 0x2cc42c488e90996 0x31dc4d3805f0d3e 0x2bf42cb80910c22 0x14da046c98d055a))))) (q (q (q (q (w 0x34e34f84f301a6 0x16242a38be70119 0x2443088b310baa 0x2362cb898d15fa) (w 0x2d8c2b581ef04e1 0x349457885891356 0x6341f383ef11c2 0x28e40718b02826f)) (q (w 0x17c34f84cf0092 0x26342cb8091055a 0x30ec5ad8bb2835b 0xf9c1f7813711c2) (w 0x6b43aa8a1b09ba 0x11bc26284cb01a6 0x17c34f88eb15fa 0x121c308808d0a92))) (q (q (w 0x26342cb8091055a 0x162463f88e881a7 0x113465183ad0ae6 0xac403288e10896) (w 0x30940b887eb0fb2 0x260c59d882d048e 0x28e43ae87591322 0x244069826701be)) (q (w 0x11bc2678049055a 0x23ac2cb898d15fa 0x23602f869f011a 0x34e23783fd1769) (w 0x1b444b85870fd5 0x1a7c4348aa5147e 0x5c406981db00be 0x11bc2658ae50a6e)))) (q (q (q (w 0x133c024808d134e 0x165c4c68afd055a 0x34e61287ea8093 0x2443088a690091) (w 0x132c04689a715ca 0x1262cb898d15fa 0x1a7c0248add04cd 0x12c031404980be)) (q (w 0x10ca025c44b0156 0x1a8c464405f84ca 0x1a8c4a9408d91b6 0x21462c409191de) (w 0x161088213000a 0x2ae4a686a511dd 0x2dfa09bcce71819 0x119454983ab10d2))) (q (q (w 0x76e5788044835b 0x112108c27d11ad 0x132c45341d383a6 0x252435188ea845f) (w 0x33043518cf284cf 0x298c1208044855b 0xf5c1d3822f131e 0x50c0b4819e8483)) (q (w 0x11a429b8b6d089a 0x307c50584af0d22 0x9041fe83ab094e 0x5ac0cf44058092) (w 0x1a4429b8b6d0286 0x10142228049095e 0x282c1d584a7183e 0x5ae1fe80490482)))))))) (q (q (q (q (q (q (q (w 0xff40b58afd114d 0xd7c361862882d7 0x67c61b81310aca 0x30c6bf81430bca) (w 0xeac29b8c010c8a 0x13bc5468b0b154e 0x229c2678505098a 0x4c60b580490482)) (q (w 0x2a342538c4d0939 0x1241208a0b1562 0xab2202c13102d6 0x6d60db81b50372) (w 0x14145738ae3151a 0x5ac098840508d2 0x1a8c40641318092 0x107451f816b903e))) (q (q (w 0x12bc0cf869106a6 0x30ac51283ab16da 0x5c403280850106 0x90402489dd0a6e) (w 0x5b4431408388d2 0x194263881f147e 0x182a0dbc6a302e2 0x177c21a819318f2)) (q (w 0x6e64ee83ab09a6 0x6de35181b71239 0x203451f816d109d 0x6e426381b711c6) (w 0x2c3c1d68bb30106 0x14dc0b8844b00ca 0x11a4120804913ba 0x5b604280448107)))) (q (q (q (w 0x13145d982ff0755 0x27ec25f41b788d2 0x1240db80828373 0x28fc58240838482) (w 0x111c22583ad00ca 0x133c35288e3101a 0x1244f2886702e2 0x20c12088a7098a)) (q (w 0x28fc0ed885e836f 0x111c22583ad00ca 0x6dc48c881b02e2 0x131426789e510ce) (w 0x9040248083114e 0x2fd42348a208107 0x131445341b7914e 0x1241ff8cab0756))) (q (q (w 0x168a0edc0830482 0x1e341d6855d0bde 0x1943ac8a6f1306 0x213c06f87d9097e) (w 0x2ac243853b06e6 0x280421481710eb6 0x195c57e8537101a 0xf9c02488ed099e)) (q (w 0x23a409888e511c6 0x114120808315da 0x358a202c1db11d6 0x181c679819f0cda) (w 0x177c12d825f06e6 0x133c57e8537130e 0x2bb4098804908d2 0x76c02282410106))))) (q (q (q (q (w 0x1240ed81b7080a 0x6de04181310482 0x11a40ed8bf51441 0x4c41208049114e) (w 0x2bb44ad44058106 0x101457e80490482 0xd4c34744338106 0x25b430c88d70c62)) (q (w 0x1d743aa89910f46 0x217c0cf80df1472 0x121c29d804506e6 0x24f440d89450156) (w 0x1d6c2198919124e 0x2bf4433842902e2 0x9040248aed03b6 0x6dc35280830262))) (q (q (w 0x13144f28405099e 0x20b20dbc4050482 0x28940c488410d46 0xb42202c115023e) (w 0x12434882d186a6 0x121c2028a1c86a7 0x10ce1a9841d011a 0x18ac36187890529)) (q (w 0xeb42198091094e 0x11a43b28051089a 0xea4209800b114e 0x131c0ed8131114a) (w 0x124262808307ce 0x1a4418c84af095a 0xeb421980910c56 0x144234844d0eca)))) (q (q (q (w 0x76c20988a7114a 0x12b425384c5098e 0x4c402483a9095e 0x122219c08307ce) (w 0xab221ac8a71856 0x163421a825b157a 0x2bb4214860b0c0e 0x229c269846916da)) (q (w 0x6dc04182410092 0x1a9446444358866 0x1a94416444591ae 0x45450e4449907a) (w 0x1a944934465890e 0x1a9442744bd91ca 0x47c57d856590be 0x121c2328a1d0892))) (q (q (w 0x10cc12089e488cb 0x107423284448867 0x19b42b483ad05a2 0x1a3434985490156) (w 0xbfc21484bd0eb6 0x2bb429b81db15fa 0x6dc21a84cf0866 0x904098808307ce)) (q (w 0x1a9440640838092 0x278425e41319036 0x6de0248107021a 0x76e47186a51231) (w 0x12f43ad87d90155 0x263c1fe842900ca 0x76c3e183ad088e 0x11242b28131036e)))))) (q (q (q (q (q (w 0x1242628afd05fe 0x6640ca818d02e2 0x32a2120c0830a6e 0x28c4c742d1958e) (w 0xeac23c83d70147 0x18c02f80448867 0x1f0c0b5405f9ad2 0x300c02f8c0d075a)) (q (w 0x1a441a8841d011a 0x10cc1d384af094e 0x32ac16885e1055a 0x289438682cf1632) (w 0x1246ae8241114e 0x6640ca818d02e2 0xb3a031c0830a6e 0xd7c5fb805f037a))) (q (q (w 0x20c0cc8195031a 0x12bc3488b210bc2 0x34945008413183e 0xea465580630a6e) (w 0x229c02484a7074e 0xbc136804a80bf 0xd440da82ad00fa 0x1784209805f1576)) (q (w 0x2c845008cab0d22 0xe9c1d484af094e 0x1246928083032a 0x12e0318537114e) (w 0x134c1eb80a314c5 0x14dc0cc88a70096 0x121c055404b8106 0x12a421484bd0eb6)))) (q (q (q (w 0x27e425f80491a4a 0x6dc0b88b3d0dba 0x13141d581950892 0x66409880df0996) (w 0x76c041818d0aca 0x14dc031804b170e 0x11ac041404b8092 0x18e132804480bf)) (q (w 0x20c02f804b02aa 0x20e51488e280fb 0x145c03e822f0755 0x17c024804b0a26) (w 0x7f40fd80a48097 0x15bc11f804480bf 0x28e57e826680fb 0x2960258afd1021))) (q (q (w 0x25020b5c26b0121 0x6d647486a315fa 0x14bc0248b211875 0x18445d341b78a6a) (w 0x2c5fd42418096 0x1b0c14a80c506be 0x18ac348836f06d6 0x178423d82410122)) (q (w 0x129c25884af0c06 0x1b8c29785351876 0x11bc0db80490ba6 0x14d44f78c3a8123) (w 0x174c04885450a5e 0x20a062c049036e 0x6d4062816b1696 0x129c5a988a50122))))) (q (q (q (q (w 0x29405186e31876 0x1240db85bd0ba6 0x14d4237852f0096 0x10141894091808a) (w 0x1e3c18c86bf011a 0x1d944f785390b46 0x2d4c45283ef0122 0x16f405180a50096)) (q (w 0x12b4348832b17c2 0x32ac257862b04e6 0x129c26280490752 0x203407188b0818b) (w 0x207c07188c4836f 0xd4a120c1b70d46 0x6d42c6860d04da 0x17841a88b4b055a))) (q (q (w 0x23462586910b7a 0x1d5450d84e3080a 0x2443b284c7095e 0x121c05180a507de) (w 0x229404180c502d6 0xea42538cab16a6 0x1314024804b095a 0xeb40e98570811b)) (q (w 0x28e407a81b50482 0x5ac2a4808d138e 0x20c5a988a5018a 0x131426380a51956) (w 0x1241d484ad094e 0x86c18a408d8096 0xf2404740a38446 0x2962828410811f)))) (q (q (q (w 0x286c62584f309b9 0x2d2c24387550b7a 0x29445283ef138e 0x204402481b50106) (w 0x2c52041c2670096 0x15245e540a58a2e 0x1240528cab0106 0x20e0b5808d0096)) (q (w 0x145c4ad40c595fa 0x20c0488049018a 0x1242a98d508107 0x20c3088047011a) (w 0x23a2062c3e10122 0xab20b5c9410d46 0x3140b5858d17f2 0x2af430880470122))) (q (q (w 0x181c02480830d26 0xd6c16c40c58122 0x97c156864d0d22 0xf840228c1114c6) (w 0x17842ef8b6d0756 0x11c024808d018a 0x24429b80830c22 0xf8403e8a62818b)) (q (w 0x12406289dd07ae 0x15143438be280fb 0x141463783e100fa 0x23404180c513ba) (w 0x111203ec0490122 0x2644049836b12da 0x5c43c7836f0aca 0x14e443385a306e6))))))) (q (q (q (q (q (q (w 0x1d6c44685bd085e 0x13141d58517099e 0x12403e822f114e 0xd74348408389aa) (w 0x76c59d896d0892 0xeac28b84cf0262 0x1f411788a7098a 0xdcc2b2408d8092)) (q (w 0x1f40b8808d0123 0x2345028536811b 0x12c64d8b6b0cda 0x229c26283ab0a2e) (w 0x236024807d045e 0x2a94062c6a51279 0x76c0258a07064e 0x297a0b5c3ef00fa))) (q (q (w 0xc3410d801b0176 0x158c01c83e50b52 0x225429d83b51696 0x260c4e288f7127a) (w 0x138c3d187590f1a 0x121c25f87551436 0x2d2c47441b587de 0x5ac0da86a50bea)) (q (w 0x1d644c889c5011a 0x152402584bf0eba 0x20c05584870b3a 0x20e03e81db07de) (w 0x242046c0c511d1 0x4c40ed808301be 0x20e03e88a7099e 0x634048c4710a6d)))) (q (q (q (w 0x20e0418044818b 0x41c25f89fb02bd 0x10a460b84ef08fe 0x2362b4808c82d7) (w 0x2cac3d186190a76 0x127425f80070eaa 0x1524055804b08fe 0x19b4318859d0eb6)) (q (w 0x37c0bd816b0d1a 0x1c2c2b284cf0262 0x145c04184bd03b6 0x12411784c50756) (w 0x2320dac07d114e 0x41c3e183ad076a 0x152433681b515ea 0x5ec0b5875b0d1a))) (q (q (w 0x76c385856501be 0xeac28b84cf0262 0x167411788a7098a 0x12403e8083097a) (w 0x6d62b48aa4811b 0x4c402587c3075a 0x16742a4808d099e 0x1a343368cff02e2)) (q (w 0x145c04184bd14d2 0x12411784c50756 0x74e03e88a703b6 0x271401683ad0879) (w 0xcc377871d0386 0x22c40dd827d157e 0xd7c43a8459036e 0x4bc3f58371088a))))) (q (q (q (q (w 0x3140b381691522 0x2ac47681db099e 0x2af4553840307ce 0x2bd40a181070656) (w 0x145c534869319fe 0x8bc45384c50756 0x1592016c04900fa 0x2bd4083802d03a6)) (q (w 0x131411783ab011a 0x1f44538083097a 0x1e8c2b4871a805b 0x12fc3ac87550f1a) (w 0x133c09881db01be 0x29a4346866d0a92 0x8bc26283ab0a2e 0xce03e88a70092))) (q (q (w 0x1fac22c81b5140d 0x2cac0198565018a 0x11fc273849d000e 0xf9c346866d005a) (w 0x12c2a48aa714d2 0x13141d5851703b6 0x12f42ce822f114e 0x23447680490106)) (q (w 0x184433402d80fa 0xeac28b875b085e 0x1f411788a7098a 0x37c0b540338092) (w 0x219c0b880330aca 0x12f4016875b085e 0x133c09881db0106 0x229c26283ab0a2e)))) (q (q (q (w 0xb6024807d045e 0x12c47086a51211 0xdac6128b668067 0x1d7402287f91322) (w 0x5ec3ec8a3900da 0x1592025c14d01be 0x31dc25e804b0e16 0x25142ec875b0156)) (q (w 0x133c09881db0d4a 0x229c26283ab0a2e 0xcc0168049045e 0x34c224404b80fa) (w 0x1d744c88b3b1882 0x159406f834d1472 0x2ac63b88e50e16 0x23ac2ec875b0d26))) (q (q (w 0x145c019802d0096 0x13140ed81310756 0x1f4453822f099e 0x22c2016c0490ce6) (w 0x52462840338f12 0x12e2e9859e8093 0x31ca030c5e11639 0x121c261407d92ee)) (q (w 0x2d1c14488ce8107 0x2ae2e98d0e811b 0x34e2d884250f39 0x4c630d87a513b1) (w 0x15a20a1c17b0e49 0x15720b3cbd907aa 0x29d447041698766 0x6d606f84be82d7)))))) (q (q (q (q (q (w 0x1a5a0e9c2570bfd 0x5ec59e41db89f2 0x8be5d584c28437 0x110a120c1771061) (w 0x99e3a381650972 0x2822135ccd314a1 0x13dc27a84e307ea 0x3e41db83af1436)) (q (w 0x3e61f787c114a2 0x9b62a8854b152d 0xa560d181a70b51 0x1f04136839901f1) (w 0x29443c58295090e 0x10ec26140f987de 0x4f2136c4e302ca 0x11b4305429582ea))) (q (q (w 0xb3e1758698855b 0xa2a029c0530dad 0x14e02988e306c2 0x3432145cb0914c1) (w 0xa2168c3bf1136 0x1e34530402993d2 0x1a744bb8b9485b3 0xff460442eb8b7e)) (q (w 0xc66233844b089a 0x1ac212ec25d012d 0xb1c165829f016e 0x9443988711070a) (w 0xd3603e869904aa 0xeaa1a8c29f0d61 0x6745a18133163e 0x194c683419d8702)))) (q (q (q (w 0x16f436641bf837e 0x162c32d43538c62 0xb421aec9dd0a26 0xafc09f42d18326) (w 0xe063a3899486e3 0xa2a1ccc07f0899 0x287c431428b87de 0xf961f784e287ab)) (q (w 0x22e445a88bf090e 0x100e48f868287eb 0x1016016899b11c9 0x2a1a219c75311d1) (w 0xc5401d801903f6 0x265435e8a7102c2 0x22f221aca510e32 0x10ee46286a11542))) (q (q (w 0x2dba193c381064d 0x1cea222c7270f6a 0x25a2224c45508a6 0xddc0c18331005a) (w 0x11960aa853688a7 0xed4233cb8d1329 0x8741538a8688f3 0x2cc07f81e9002a)) (q (w 0x3fe0b181010712 0x2a7a0f4c3330805 0x94c46642a78c66 0x100e1c38385049e) (w 0x112c22683d715d9 0x12a60bb8bac893b 0x294207fc0ff0709 0x5dc51544b1805a))))) (q (q (q (q (w 0x137629588e4897b 0x14dc23580810939 0xb642d4449d88d6 0x20ec0bb88ea85b3) (w 0x130448888568a27 0xb84464452f81ea 0x1f4427456391b6 0x12740224565805a)) (q (w 0x233c26e8404893b 0x23c40bb8840880b 0x249c08f88d68ad3 0x6ec2f08a5a8ae3) (w 0x165613e8a6c8b0f 0x26522cbc9d3139d 0x27d4260459f8d3a 0x27c45c445a981c6))) (q (q (w 0x16b410945d19a6e 0x1796125804f0456 0x13b44aa84f30a51 0x73c23f89471a72) (w 0x42c49484c3107e 0x1db465680ef020e 0xdbc1b988c310c2 0x14a622683ad0206)) (q (w 0x20722f7c4011901 0x25dc3938d3d099e 0xdbc47788c30666 0x1c2c43088a906ca) (w 0x6b62ea81ac8be3 0x7a433f84a50c7d 0x17d64bb87c50666 0x89e34982270b65)))) (q (q (q (w 0x2934199851b12a9 0xb4081896911b2 0x5740af460386ee 0x113c083847f075a) (w 0x14a2306c4ef09d2 0x2eac4a9873d07ba 0x148c4aa87c51322 0x17244bb8699132a)) (q (w 0x230c077860d080e 0x1c2c430810306de 0x2e5c2f68377005a 0x183630188d9008a) (w 0xdbc46180ef1445 0x40c30680651152 0xddc016870b10c2 0x11446118d1c8c1b))) (q (q (w 0x293434985bd0bfe 0x25a44aa87990656 0x236408185c912ee 0x18343018377005a) (w 0x1db41c746039236 0x47c34c89911236 0x218408186031252 0xddc01688d90e16)) (q (w 0x246c2358528871f 0x189440e45298102 0x834524460385be 0xe1419683090d5e) (w 0x42c08d883f0c06 0x40c444893511f2 0x25dc393870b10c2 0x6ca301c377005a))))))))) (q (q (q (q (q (q (q (q (w 0x1acc189860d865a 0x394075806f1626 0x1afc4c88a7102c2 0x18a61bb802d0d32) (w 0x2eac294890b0c06 0x1a644ca87c51322 0x222449a88f912ee 0xb438588610206)) (q (w 0x1fec1b788c306ee 0x95412b82511152 0x17921c7c8d9071e 0xab4225844d03ba) (w 0xdbc13280810c0a 0x253402281dd88da 0x77c0b042ad871e 0x3ac16b82dd065e))) (q (q (w 0x288c03e89691322 0x11b61bb802d0d32 0x40c51180ef1235 0xddc016870b10c2) (w 0xc4c19686ae8a53 0x1c8a2f2c157041a 0x17945388a4902b6 0xb434c86bf1626)) (q (w 0xcbc4b445e586ee 0x1c9c38785e5049e 0x1ac1bb802d12ee 0x24d447c852900ce) (w 0x1c2c43081031112 0x2364022836f1186 0x16ea156c2ad0ff6 0x254a105c40b0416)))) (q (q (q (w 0x2c82294c2e10be2 0x21a45e745f18ba6 0x17c41d58425084e 0x2a8c2a385d30b6e) (w 0x32c42c588aa8b6f 0x151c2db85d3189e 0x12c06945b79546 0x32c42e98d110a8e)) (q (w 0x3224494404b8602 0xc54333811f0c62 0x1c9c39587170f72 0x12c4a982e1070a) (w 0x33f42b980ab0656 0x16dc0fc823b1962 0xb438588610206 0x12e1b788c306ee))) (q (q (w 0x40c39385291711 0x25544bb8377005a 0xb41b788c30096 0x12e022894d06ee) (w 0x169c08389d51251 0x85c11083150516 0x1e2c34c86bf043a 0x1c42f2428b94a2)) (q (w 0x11b419782dd00de 0x25dc39383870712 0x2552180c377005a 0x79c3fd8b8908e6) (w 0x25dc39386290ec2 0xddc01686991322 0x1c2c4308301049a 0x23e449a88890206))))) (q (q (q (q (w 0x13bc2128b7a88db 0x11b4083811f1252 0xddc016842d0516 0x1c2c4308301049a) (w 0x23e449a88890206 0x24a4656891a8517 0x264425684a716a6 0x230c1bb802d0d32)) (q (w 0x10b6081870b10c2 0x10b4236ca630755 0x230c180824d0516 0x12c4a388a906de) (w 0xe3c4a682ad1216 0x40c444893511f2 0x27f446c870b10c2 0x40e37e82008097))) (q (q (w 0x336a145c0dd16e9 0x64c29b42ad84ae 0x5ec4e4438f8a36 0x13343be442d85be) (w 0x5745d04473898e 0x25ac3b0452981de 0x2bbc0aa45b784ae 0x1a940be82d282ab)) (q (w 0x17c612d899c85a7 0x23fa098c53b0261 0x242c48389050b26 0x309457e46039202) (w 0x20e1da80828c53 0x12fa215c42b0b1d 0x11322c7c479148a 0x34a425845358a6a)))) (q (q (q (w 0x18fe430885b14ae 0x2374421839110c9 0x1a1e3a1899e8ce3 0x1102347c6e30461) (w 0xf9c5b0469788b2 0x65423582468d63 0xf341e785fa8daf 0x1bbe07184c0879b)) (q (w 0x1c3622784250899 0x28ea38dc9f913b1 0x1f244ee45978b2e 0x1c762348d1f0a6e) (w 0x214a391c47f0975 0x164c47247259af6 0x23ac47488e311de 0x23a409888ee8e57))) (q (q (w 0x2e5a098c02d11d6 0x75463547438a1a 0x1c8e1da87228eab 0x1123bcc4af19fd) (w 0x124c315477d8116 0x30b4221477f8c96 0x1e4623f8b528f1f 0x20b442781750fd5)) (q (w 0xea45be47c188c6 0x1fee32286268f87 0x2a62408c7770059 0x143458a481d8752) (w 0x222634f8b88907f 0x29a2446c51b15f5 0x290c20648958862 0x12760cc849c881b)))))) (q (q (q (q (q (w 0x1cba380c6a30e01 0x68c28546a58d4a 0xc960bb83248a17 0x17422d4c2e50b51) (w 0x133c23945d18d3e 0x1cbe34e8b4488e7 0x2ba1e1c39d0785 0xe7450840af8322)) (q (w 0xe7601688ac8323 0x26a202fc1a300bd 0xbec593489d8d42 0x26351800885f7) (w 0x1fe235807f0895 0x1a8e1bb802d070d 0x1a92450c6a11141 0x1a6c15346a582fa))) (q (q (w 0x7a634f81e8854f 0x2e8217dc66105f5 0x340a34dc1230072 0x212a452c6910862) (w 0x32ec22548a7955e 0xce466348ab92c2 0x129c6558b52915b 0x230e68f8c3b08de)) (q (w 0x2672466c48712f1 0x163459b48d98d86 0x182c55b860691df 0x181e2dc85d501a6) (w 0x23de40980dd1171 0x23e640582ef11b5 0x232a47ec2e5149d 0x242e4298901023e)))) (q (q (q (w 0x5821f2c11f07c9 0x10fa489cab31722 0x229c431491b82a2 0x158e2b188ae923b) (w 0x230447682e1129d 0x24d617e87069253 0x1d6a4a3c60717b5 0x222211ac0c3046a)) (q (w 0xa2c407495385c2 0x214c48088b51196 0x217c12b87e092ab 0x1a1a4b5c84f12b7) (w 0x23843f588c900da 0x25a24c3c02d11ca 0x261c427498d84ae 0x20ac1a288dc9337))) (q (q (w 0x193456049a7948e 0x17c612f85f09353 0x33d24d5c3b50975 0x275c56149c78546) (w 0x272659784071616 0x16ee2d88b710b75 0x2422027c469009d 0x33ec022400f801e)) (q (w 0x12b4577875e93cb 0x1d7e3858092895b 0x12fc45e80e3102d 0x11fc25f49f59356) (w 0x74632481d093f7 0x2b7c31545bb8b76 0xeaa4fec64d0d86 0x27f44ce8d190b32))))) (q (q (q (q (w 0x27f65688968933b 0x1a0c41382210d5d 0xe1e1c3838503ce 0xfc413c2170a15) (w 0x2452500c3130622 0x1a4a502c8230662 0x4b42ee4a078bbe 0x7de26681f6825b)) (q (w 0x282628d8b1f15f1 0xf52508c95b12d1 0x283c2584047808e 0x2194279885f0cfa) (w 0x213c44d882313ba 0x9345dc846287ab 0x1a0c1c183850b7a 0x12c44bb8a0f0e4e))) (q (q (w 0x18c46b8467d805a 0x283c16a891d0d02 0xd141ea84b10cfa 0x219427983770d3e) (w 0x1e2444d882313ba 0x286c24d40238046 0x25dc52889350f8a 0x8c0a043d585fa)) (q (w 0xd3c4e88abe8047 0x121c426833b05fa 0x506411885513d2 0x5021a7c9e91099) (w 0x226c572885709e6 0x1e2401188611096 0x344a011c9dd10ca 0x214a0a0c84d068a)))) (q (q (q (w 0x2bb442a83f918c6 0x216c572885715de 0x26fc01688610046 0x14e46198a608cfb) (w 0x2e142d885731842 0x10c42138ca70f86 0x11c42d8ae50752 0x215433e861113ba)) (q (w 0x502213cafd0046 0x247c34041418676 0x13cc21386310282 0x11c44d882310ca) (w 0x109e33e861113ba 0xcec49a8ccf0cb9 0xf9c022836b109a 0x1144193843d10ba))) (q (q (w 0x50434143279046 0x208c57b85bd0283 0x29844e28c21064e 0x214c42a89770f8a) (w 0x19f43088047084e 0x2774432802310b6 0x13cc44d8ae510ae 0x1d940a58af6864f)) (q (w 0x109c011832708d2 0x219427981408297 0x1844023889b1046 0x109c57b85bd0cfa) (w 0x11e29989dd0046 0x27a4426833b12b1 0x215c27980470f8a 0x226c411886515ca))))))) (q (q (q (q (q (q (w 0x11e0a5867d13ba 0x12cc1d58b170f3d 0x8e0118427008e 0x217c34e81db069d) (w 0x2194411867d0046 0x2b944ee889b10ae 0x11e1b788c08047 0x110a0a0c37310bd)) (q (w 0x10fa0a5ca61138a 0x16fc3e8432787de 0x43417e882a869f 0x238217ecd3b119e) (w 0x99a213c8310662 0x1d843f342678d7a 0x265407786bd116a 0x34f440f44b394e2))) (q (q (w 0x2392299c02d11e2 0x16da2d8c81305be 0x5f43f345b782fa 0x5f43f8467d9162) (w 0x286445c469d91ca 0x1f0e12f86c08f3f 0x1f460168a11109d 0x21861d683951549)) (q (w 0xfbc530878d0b45 0x247e01688e511d6 0x20f24acc3b70981 0x74a4dfc85f02ee) (w 0x164c49e41d388b2 0x24644a68927128a 0x20a41b1882c929b 0x23824e8c2e505de)))) (q (q (q (w 0x274440047258e4a 0x105c21085a293a3 0x7b40f1855e9423 0x89e2ed82269433) (w 0x31a0d6c3a90359 0x147416240c78a86 0x14766328606858b 0x176e46a853b11a5)) (q (w 0x32aa303cd05117d 0x1d1c2214a1d907e 0xb467c814a943f 0xfa438d84c28297) (w 0xe045fe844308ae 0x2a941b788b101de 0x1ec04587eb11c2 0xb403288e3008a))) (q (q (w 0x23a4009887311ce 0x213c012802719ee 0x52a03dc8e5010e 0x194278845787ce) (w 0x1c6e38d89aa9443 0x141c5fb4a25805a 0xf9c45884e906d2 0x2884083866f1706)) (q (w 0x23a40328a2508fe 0x238455288e3109e 0x33dc043807b0efa 0xe423bec025004e) (w 0x179a510c6991322 0x28962838ae5099a 0x26444e2878f02c9 0x1d66260875d0eb2))))) (q (q (q (q (w 0x2db4390847f0e35 0x28943ac80df101a 0xb44e488e1154a 0x33dc47488e3109e) (w 0x9c043807b0efa 0x21d2012c065004a 0x52a013c04d0252 0xf9c56788e100ca)) (q (w 0x9e012802709e2 0x126443a850718c1 0x9e2a98025004e 0xfec4e2841717f9) (w 0x42c1c8866f0dbe 0x3b435a873f144a 0x237c0858a7d01ce 0x20b442784d510e6))) (q (q (w 0x21e2668ae480f7 0xda44588a250a51 0x2384552807b1192 0x13c4277847f02da) (w 0x1674032803500a2 0x9c2a98add109e 0x13c422b88e0806b 0xd443a8499159e)) (q (w 0xd62a9802500ca 0x146464802d1441 0x1442f3872116d9 0x4d4416884f00ca) (w 0xd402688750932 0x9e56e8025004e 0x70c16687110d31 0x22c4661827301de)))) (q (q (q (w 0x31c1488acf0c5e 0x150c54e88750932 0x94016802711d2 0x964718add109e) (w 0x23b2013c0810089 0x2d945ed40359312 0x5f442f404d8ba6 0x212a028c8ed0ff2)) (q (w 0xb4417c407b8cfa 0xb443ee414b8fd6 0x52e0a5817b02fa 0x1940838c3511c9) (w 0x3bc5d0815f12da 0x290437f83aa82db 0x5b60b688c885f3 0x124c5fb83931315))) (q (q (w 0x138a1c9c3a7186a 0x1ffa1d3c487023e 0xfee3f887fd119a 0x217220bc69d10ad) (w 0x115e42d88570b26 0x13c640f817b10c5 0x206a294c6451149 0x19be42f85710436)) (q (w 0x138233ecbab097d 0x1274418469d9236 0x118e411865108c6 0x2fac39d863b149d) (w 0x15fc4bb87270706 0x18ee4bb87990bfa 0x1b7e1c185f30cfd 0x14f454b84831065)))))) (q (q (q (q (q (w 0x172c37086b70eea 0x20dc56282a70546 0x1cbc350882f104a 0x19a433281ed0c66) (w 0xa8e31989890d42 0x1a8415189770f69 0xda441442a39082 0x95c2e485231056)) (q (w 0x6640cd87df105a 0xab43ef42a782e2 0x13cc33d80970a6e 0xa9c35089770f32) (w 0x20d427a86e0855b 0x28bc3328c7705d2 0xbac33f883b16da 0x18444178825055a))) (q (q (w 0x1a844bb87c50f6a 0xab642086330546 0x20ec27a8c771069 0x20bc41285bf0dc2) (w 0x17fc19583968cf7 0xb5416d867b0cfe 0x2db42288a2f0cca 0x1e6427986110a6e)) (q (w 0x1a844bb87c50f6a 0xd8c4148633054e 0x210415182ad105a 0xa8c4e88a2e8547) (w 0x29fc29b42a39082 0x22ec4598434854f 0xa740d180b70582 0x1c1c5698a7104a6)))) (q (q (q (w 0x1a7c19985c9059e 0x49403a816e855b 0x496385886280eb 0x5be3fb825711d5) (w 0x2a5a03ac18700e9 0x2d343b986370a7a 0x61e1f883ef0d66 0x68c0d38cef1105)) (q (w 0xb6e3d885f485ab 0x169453c8c910c2a 0x1b643c685bf19be 0xccc17586990d7e) (w 0xb6e64882da872f 0x2224569814f0591 0x1c4439882d704ea 0x13fa2fac3330d32))) (q (q (w 0x9f455f89cf023e 0x1afc64882db0ed2 0x7a420f83330d32 0x1b242fe467b8bea) (w 0x169453c83970c2a 0x1b643c68a6519be 0xbac25286990d7e 0x16fc0f4841f0666)) (q (w 0x18541e88b5e8c2b 0x1e6c2fe82dd083e 0x1cc436c8a650a82 0xccc17584a50d32) (w 0x107220fc5bf03d2 0x184e5d586130976 0x1acc22080190981 0x135c05e83f7091e))))) (q (q (q (q (w 0xf3c309861f16c2 0x24dc47d888b0e76 0x1e344ca8bab0e8e 0x117452887a30db2) (w 0xccc17584a50bda 0x236c0fe85bf03d2 0x153205ec7510e7e 0x2f41d08c670a76)) (q (w 0x7a436c878d0bf2 0x11742df82db1922 0x9440d988db0bda 0x2f649b82551116) (w 0x2a2c33d837310c5 0x11413e8abf017a 0x222c20f839705b6 0x1a6435f893711f6))) (q (q (w 0xbac25285ed08ba 0x25242df81e90666 0x17d409240bd91b6 0x236c2f6845d017a) (w 0x57c035815a817b 0x16c15c41e982c6 0x30942388a0900e6 0x77a02dc51b0a6e)) (q (w 0xdac0254073913e 0xefc5728d0c8097 0x9a6134803683bf 0x46453880b909c5) (w 0x104a15cc9950e96 0x10842e7405980b2 0x29c418482c8872f 0xe8634c871101ba)))) (q (q (q (w 0xb2a025c04b1151 0x274c1c842cb85ca 0x2dc67643bf939e 0xc5418980a30402) (w 0xfde3458aaa8403 0x2aa210c19b054d 0x39c13644419962 0xa94167426d8912)) (q (w 0x11766488beb05d6 0x29222a6c32b0881 0xb453882cf0612 0xbbc004402d86ee) (w 0x17d61d28bfe8b9f 0xd8e1b1836f112d 0xc322fcc1790561 0x1a6c0af461387ce))) (q (q (w 0x19ee31982ea8c2b 0x67a34dc6311311 0x3012131c26315e2 0x5f42e443818702) (w 0x14ec3f7469f84ae 0x181613286048d43 0xeb4364ccf70095 0x1d607b80748dc3)) (q (w 0x2e8a07bc5290095 0x1186230870d00ba 0x14a63f3806d1169 0x1bfe3fe806d1219) (w 0x91a09bc505026d 0x230a28ac515162e 0x34fa386c5050e3a 0x1414276471b874a)))))))) (q (q (q (q (q (q (q (w 0x1d66234844a8e7f 0x12a317c62f0095 0xd6434442098412 0xcd413c83128efb) (w 0x1e3e636804a866b 0x12a419c0ef0051 0x1b468b48979372 0x1be46598380914b)) (q (w 0x7fc52f86fb0772 0x276457083ef05b2 0xb4414241ff9022 0x23ac33d88ec8773) (w 0x256c2b246f991e6 0x1bee48e8565909e 0x25a209bc517026d 0x235c4768917137e))) (q (q (w 0xbac47548a99022 0x230e31587210c62 0x230c23f83030065 0x27e4182841d16da) (w 0x42c569827313b2 0x974479833b109e 0x23b441685e70f82 0x76c47243059022)) (q (w 0x1f0412e88f3060a 0xc16408882d0bce 0x19742708cd111d5 0x77c47284f907aa) (w 0x1f1450d81f9060a 0x5c44bb8a510e0e 0x23cc19d884f0216 0x20b42f387c104ba)))) (q (q (q (w 0x1f1451b43059022 0x20444bb8ad30e8a 0x5c40ef88e509f2 0x23cc19d884f0216) (w 0x20b42f387c104ba 0x1be463b8b6c8cbb 0x143c26e84cf11e2 0x29443e287191436)) (q (w 0xcec025865d12ee 0x179c3e0825d11e6 0xc161828811105a 0x1a7232ec4cf0bcd) (w 0x904470469d87de 0x18041bf89b68483 0x8c04b445588aa 0x179c461c4cd0f82))) (q (q (w 0x1e642bf8454919b 0x18ea22ac81112ee 0x227452785810cee 0x27643dc837d06f6) (w 0x18ee40889770f32 0xba417685c50cc5 0x293a2e2c8110706 0x17141bf8c910c7a)) (q (w 0x18ec06c84f50e76 0x1c9c3cc87c508aa 0x20bc41b846312ee 0x20440bb89bf104a) (w 0x21843b888b088ab 0x23ac1478b4f170a 0x23b434089c30c62 0xf43a444639022))))) (q (q (q (q (w 0x1dc43c283cd003a 0x19dc14788b101de 0x11fc47388730c62 0x34cc54f428f9022) (w 0x13842318347051e 0x1ee43cc87c51436 0x25dc528847f0902 0x13e4464874513b2)) (q (w 0x237c18288ed021a 0x137422a882d10e6 0x11c44cc841503ee 0x23342b4825d16da) (w 0x5c426384cd00a6 0x204432e85e70f82 0x10c4031860a821b 0x11ec2f3809716da))) (q (q (w 0x23a2086c7c1021a 0x21320fbc7f502fa 0xa3e42788650a82 0x23b2182c3051191) (w 0x8842e644318cde 0x1f840bd87dc88ab 0x6140be880288c7 0x2e843cf446388c6)) (q (w 0x20444ca86bd0966 0x121c3198a968967 0x47c42345c59022 0x1d24037843e8c77) (w 0x19761db83af07d2 0x198e08e83f109c5 0x23b2136c11904d9 0x1d4c46944338866)))) (q (q (q (w 0x193c5a7466f91ae 0xb5c500464f98ae 0x74233bc1e704fa 0xa3402541d18a86) (w 0x1926324804a851b 0x12a326c64d0095 0x18ac02546278c4e 0x150e2a1804a8c57)) (q (w 0xe222a4c6110a91 0x20441c143899022 0x1916322804a8707 0x19a2325c64b0095) (w 0x204433246699022 0x199e40886668ccb 0x12a249c4930095 0x12640254497892e))) (q (q (w 0x17fe40885fe8933 0x1a0a2fdc8110bf5 0x20442fe46839022 0x19fe408867e8bfb) (w 0xe12340c8110d01 0x204430043859022 0x1d264088a228c03 0x12a2a3c6110a8d)) (q (w 0x25f402547e1965a 0x211e4088a48905f 0x12a3adc75b0095 0x20443b8489d97c2) (w 0x207640e804a8ee3 0x2f3a466cc570095 0x25c402548df8c22 0x23ee408897691c7)))))) (q (q (q (q (q (w 0x160a48dc811149d 0x204434c45839022 0x256e40889d88d33 0x26524b8c81114a1) (w 0x204453049779022 0x1906408864092fb 0x29b224fc811093d 0x166402549959022)) (q (w 0x1f5e3eb804a8b33 0x143a4dcc81114e1 0x316c025450f9022 0x10463088410938b) (w 0x12a4e4c611154d 0x184463b49d997c6 0xfe640883f89443 0x12a511c6111895))) (q (q (w 0x27bc0254395872a 0x2896520804a93df 0x12a44fc811113d 0x2f1c0254a279736) (w 0x28de5f4804a9453 0x2a5a103c811040d 0x285c0254a419022 0x290e4088a9a942f)) (q (w 0x1612522cbd70095 0x317402545858c22 0x29265c7804a948f 0x12a526ccc50095) (w 0x20445694a4f9802 0x295e4088d3c94a3 0x126a1cfc611073d 0x20444b4449b9022)))) (q (q (q (w 0x30e061804a92d3 0x12a0acc1590095 0x204409e42ab8556 0xf1e40883c6827b) (w 0x1c1a4f9c81113e5 0x204438747079022 0x296e4088b1a8e1f 0x1eba52fc8111599)) (q (w 0x184417d47af9022 0x29865a7804a85f7 0x12a4dbc811136d 0x184459a42918522) (w 0x29a64088b7494c7 0x20fa44ac6111129 0x6ac025483f8c22 0x25fe308897e8357))) (q (q (w 0x259a0a1c8110285 0x4cc02549679022 0x27b640889ec8267 0x76a3a2c8110e89) (w 0x137a0edc04b1022 0x184405244df9022 0x26f640889bc814b 0x1f2536cadb0095)) (q (w 0x1a4025407d9022 0x1fee3fd804a80d3 0x12a2537cc490095 0x67402544a99022) (w 0xc964088324833b 0x10d22cac8110b29 0x204414a44359022 0xd36408834c852b))))) (q (q (q (q (w 0x2eb2145c8110515 0x204407f4a719022 0x100e408840281ff 0x3e223cc81108f1) (w 0x204416c40f99022 0x29ce3088b9685b3 0x163e40886110b1d 0x119a3c2c8110f09)) (q (w 0x184439544679022 0x180e30886028e57 0xf32098c6110261 0x18443a143cd9022) (w 0x1de630887788e87 0x18fa239c61108e5 0x2044135463f8c22 0x1dfe3bf804a84d7))) (q (q (w 0x22b22dbc8110b6d 0x18444a648ad9022 0x8d611a804a929b 0x27f24d4c9a90095) (w 0x20444c649fd9022 0xb3e40882ce931b 0xf520e9c81103a5 0x204447e43d59022)) (q (w 0x1a1e408868691fb 0x12a4aac81112a9 0x2184025499d933a 0xe1e408838690c3) (w 0x12a49ac8111269 0xb1402545bb8b76 0x31e063804a858b 0x12a17cc2f90095)))) (q (q (q (w 0x204420f4025804a 0x1b7e40886de883f 0x61a039c81100e5 0xca402541879022) (w 0xb6e40882da8653 0x28721c9c3930095 0x20441d046118c22 0xae640882b88743)) (q (w 0xe0222ec81108b9 0x191c02543819022 0x436086804a8c8f 0x12a327c64f0095) (w 0x265c3f5404b83a2 0x21e043809683a3 0xcbc18782170d45 0xb7416b82c10d5e))) (q (q (w 0x235a187c6bf0e62 0x14ec6774811922e 0x23a447288e1122f 0x29d616f82ce943b) (w 0x13e419d849b0629 0x9bc149449b822a 0x1c9c3848d3684df 0x29f61e4807c8527)) (q (w 0x1a4c34885df0ca9 0x25f429d8d5e8cab 0x235410388d294ff 0x2a5e2ba8c30950f) (w 0x2a66458827d0261 0x246a54dc27d108d 0x23a54ec62b0c62 0xd9c4584a9f86ce))))))) (q (q (q (q (w 0x2a9e1b6884a9543 0x22c2555c5bd0cfd 0x5fc0c087e71686 0x1a4c3b782b682ff) (w 0x1d8c45842b78bbe 0x2ac659189c8955f 0x10465a984a70821 0x22ba559c32b12d1)) (q (w 0x14344e44ab793d2 0x1f9a286c3a90802 0x74c4bd49c984ba 0x23042de842f0852) (w 0x27743f380a51446 0x133c2668b6d04ba 0x3d41d688fb0f32 0x22e401489771756))) (q (q (w 0x95c0aa88c092f7 0x23144b385cf049a 0x55640488fb0e4e 0x2eac51c897b0ebd) (w 0x1d7e45c802912ee 0xfd24b3c3670125 0x4544b38b9f08e6 0x1d7c4588361115e)) (q (w 0x25dc5d5874b1472 0x45601488291172 0xfd61b3819b0125 0x173c44a8b6d1011) (w 0x45428288c51446 0x21a431086a28ebf 0x6344fa832b0fce 0x225404988b50d26)))) (q (q (q (w 0x1d7c57e84cf1a42 0x26d40b883f51162 0x2ac425384e712be 0x23ec39381150a0a) (w 0xfd601489771756 0x21b42b781d513f9 0xcac33688b1056e 0x2a440c6812f13ea)) (q (w 0x1a4c3468171031e 0x22544fb8093116a 0x2bf426284cf1a42 0x1541d689771756) (w 0xa425c83f509da 0x15608a85051562 0x202441481810ebd 0x1414511889516da))) (q (q (w 0x24c55082b7822a 0xfd6511889516da 0x15608a850500aa 0xfd608a850507e9) (w 0x1f9c458809d0d45 0x63c21e84430656 0x22d43498171031a 0x348444a89f70126)) (q (w 0xfd457e84c5099e 0x2eac02a84bb08fe 0x23ec4bb87270e8e 0x141455883e70052) (w 0x55822a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14794586003383372562438),(2,8634112168222302503083),(4,9335043359739870642208),(6,981883686357368922),(7,8855473096552094556231),(8,1116972981198831736),(17,121509457936414),(18,8670956108524597166144),(19,13892722831),(20,1491030),(22,19647221536770239666315286),(25,12885426230),(26,8855301913037278863424),(27,136905372696736),(34,174),(35,131953140301878),(36,132506990485677),(37,1121525515335147634),(38,76473450479738995382894798),(39,132505044082827),(40,8855301933380123099169),(41,704545),(42,9334872242198839476247),(44,70730204146717879035895949),(45,76473413581726353521352849),(47,20605305834445075151186452002658992134),(48,1139543211641249949),(49,16174686353),(52,75263971181233261386203250),(57,29231147873723330936595397665455919958160799113222),(58,6715331001492893212811),(59,1058472370161983627),(61,7084369466307731963937),(62,35737886392352),(63,113813010768017),(65,103367400792108542871592982),(67,14698094737),(68,6862891440529069260833),(70,86446239720617418101612566),(71,1116998272919207993),(72,120960507445393),(73,100066162573335),(75,14765203601),(81,1414190210337841178),(82,1139547061341495411),(85,1139543212648104124),(87,544756488992145071750031548561),(89,86448526531346436739768339),(94,614088988508747883508341940279),(96,5132046387855317505098096957554844),(97,1139547609687883890),(98,120960507437201),(99,1058472916428152946),(102,921139219441970303187357696050),(103,10884029392041627942946),(105,8707921672962785812686),(108,4237577169922119083631047376055497164277121058),(121,118477903405421912725274630),(122,1540294300586926150),(123,1139547608681250930),(124,37783175096029308653264927),(126,11843327642267988451354),(127,29233222134314315883381309761762851770956257607690),(129,1819512526527094794),(130,13577312602188029632529),(134,864778000343646241),(136,1121528814205796553),(138,9335034386081827938358),(145,1825580289944514897476308764278790),(146,16643981342),(149,13872496542763753201720),(150,120409073909917),(152,70730646814484620961644594),(153,8634067138824910782578),(155,9335106470618263584975),(158,355801964828901393),(159,891425031574052344718489354278),(160,131953140301854),(161,2398346975798534291481),(164,16174686381),(165,8892195420977785741343),(170,626472619994517951819177787409),(172,1017933374499733618),(173,117570471193471488694116358),(174,1292580927314640918),(175,1288047087694594070),(176,1288047087694594062),(177,1288047087694561294),(178,1288046537603203086),(179,1044962122311278798),(180,13208337187768711700553),(181,9150512907648506642489),(182,47524667728132812164930309793295630367),(183,8633940996796946661425),(191,66498484063559646735212569),(195,11419263973348417458889450578661860031988794277894),(200,2332724718724998253256490438705158),(206,8634067138823568105586),(212,91819019944070),(213,74962293205176722878677106),(214,1121528814138679501),(215,124804368777350),(217,14905419600110310195234),(218,1540278906819698713),(219,7084369463005371957271),(220,157785757728790),(223,9335174029561348718773),(224,194621209362531),(228,1324087979945549830),(229,1324114368224616454),(230,1121523314097250473),(231,1058466322915647630),(232,9150449851753615007760),(233,13577312604387052888081),(236,8523413684433464967302),(237,563012631691485213),(238,1085481322133446801),(239,132505849299097),(244,7890565457472423925014783756255249),(251,8486367044206531452959),(255,9774940824157369249809953751065190916739494461450),(256,427412765734240123797093719597010387025926),(257,8043735295270669844679),(258,113813010899089),(259,517972787932479526),(260,8634062631926278717554),(261,1058470171138973835),(262,117570471175457090184601610),(263,837765199746654346),(264,8855274888140710928435),(265,1053944578930204810),(266,1080981022584717456),(269,10551929459065653248025),(271,16711917725),(274,8671010166567827783815),(275,1139539913509404845),(276,2332724719933924086383570313297926),(279,1932092074401251350),(280,1121528813870252205),(282,1139547609687761010),(283,1819518574713471015),(286,71335294263840300300902575),(288,7600923335263932129311),(291,136903157612701),(300,277328793864097631546246447120),(302,16979796113),(305,40047212626786383767648961849900335248),(307,1062178850905948235338357096462),(308,136905372688544),(309,63779392602162),(310,856757880895007686586643243027),(311,37782326473739374294351901),(321,11289668611578937106450),(322,83566574952471),(323,11289920815357093109778),(324,86445058993852977741291542),(325,3357573164031870754841),(326,99517816004722),(327,792357794553666578273781809182),(328,1017933924591100018),(329,11843327641718031310870),(330,355801414938869777),(331,213862125977699),(332,1058470171273437386),(333,4125806661722910743014263376384913609589063714),(336,1085495067505197165),(337,9150287690829002579996),(339,120960171901081),(341,9335174026812368273522),(342,3691708065215589379378009461702673),(344,10551893412126692392977),(345,134702188298408),(346,1139547611096924190),(347,76473708495426757044215862),(348,409868250168680467),(349,950361788171845811),(354,1139527816330846322),(357,11437526291493953937430),(359,35738154893344),(360,16174522521),(361,34155069282443883503075345),(362,1630431714076123171),(364,58830449360938),(365,170161124192880507379636556270046649131042),(373,563013732679901244),(376,111611974123661),(378,614054529363309102598229131288),(379,2434136759790973803798492227059736),(380,129208120082546),(381,9298240003512141242424),(382,8043618172539943247899),(383,1139547611097522381),(384,16616952421097869300463539164922773535),(385,1540278906819895327),(386,7084387480707046834209),(390,7505387856700126030729720984199195),(391,589433529093262897542433812401564720250903),(395,132505916407953),(396,8523382166934332252302),(398,1121528813803233487),(399,132505916399761),(400,132505916383377),(401,7600896314770914394139),(402,19647221500728248306376718),(403,12322906976431257542670),(404,1139539362612633714),(410,11585073224685896048666),(421,2515266397298923014271456770277404),(422,18943791099827918869356493720864964640),(423,13577366650333239771216),(424,2312442301262406305528384630046738),(425,7627097208897392872371151748735037),(427,100065758928919),(430,1139543212379840688),(433,1499200),(440,59822521210098784730594229708680224808),(448,481935193277063238),(449,1441187618913452080),(450,1441187618913452064),(451,64475265903537215234865257122017591328),(452,1441187618644951072),(453,16711778457),(455,139102180843673),(456,10551803340134145040398),(457,4766908538978287230469930816168050),(458,74962256311735308865028210),(459,2515288693821595278891962281033762),(460,936862535235395729),(461,262473514573395310948597170186),(462,74960485185570012660121622),(463,9335169514411882913907),(464,18438295717155610491609113),(465,132506722099376),(467,104576326557677776622018591),(476,1085453825550311447),(478,9298140883638609731611),(479,37781108803955435071840270),(481,2028471242300489109506482273075206),(482,1058472916629209118),(483,74960116142554318387806238),(484,1116992773347090489),(486,1657386792527667271),(490,391236205133313091577095618619),(493,8855274911783164182555),(497,7084198304778652606528),(498,104576031409769848825667615),(500,2028466291749516073564784185065478),(507,76473561187229983072297136),(508,517970588104056911),(509,7505115550092362133623752429551632),(513,7870367244415686452791706793541649),(514,792347518684199853932508037176),(518,990912328639283339),(519,9298244509316563935374),(520,8634067138824441004147),(523,8043645194136902647841),(526,1523798),(527,1393959929221801902705929776795895486736629794),(528,120960172171417),(531,7600923335263932358715),(533,111611974221965),(534,2398324455051618361358),(536,5801363423756776280258862247706711),(537,886437612163876186140134916160),(538,1193225992035504769351963476334033625973735442),(541,113648177664763679797084214),(542,1504246261309063238),(543,1504246261309063182),(544,1139543212648005808),(545,1504245711217672206),(546,124528251687765580307496985),(548,123314603015258981840576578),(553,292766414593564689),(554,277331515939561726011110653986),(555,7505070978810781734718419558088734),(557,247613398288011824690650169360),(558,67959316865511071794822338479277752352),(560,62569475050789542951002254),(561,711652313672458273),(562,132505111232672),(563,5839044630),(566,132505379897520),(568,14228791441),(569,139103992750195),(571,10551785325185745502233),(572,56630687948822),(583,12470404365078758055954),(584,12470512451469814947858),(585,120410819158130),(587,117112149532786),(588,120410684416114),(589,940939013525403961419945697309),(590,13892788369),(591,4464634531228745654297),(596,11806208973589243486237),(598,132506722214088),(600,3408064),(601,4422075381114015604583023365054478),(602,12765561280206010277919),(603,9298240006262598221958),(605,188022327492678),(606,562985690770694173),(607,188022327492630),(608,188022327394326),(609,1540278906820018198),(612,9298240006267967611082),(616,708168201471382084932696539167),(620,37783396492972694723559456),(622,8043645194137707954209),(623,460562359671187540424050270239),(624,1558296054712582170),(625,1558295504352788506),(632,9150296712871999447073),(644,1139531116543705242),(645,32040223802813787805122570),(646,1139539913039519859),(647,940939013525403965817992208413),(649,8633941003393546067999),(650,1121528813198770333),(654,8892389113699075989684),(655,139103053611165),(656,1135026966354985116),(657,544971292731113504),(658,12765628834750780792858),(659,13577348635934797389872),(660,7600878292668978028559),(661,8043492070646436339745),(662,856757874586225719177164103711),(663,103371201177208933120139334),(665,792356585627693820366824071199),(666,113812742348942),(670,194620672491619),(671,194621209395299),(672,11806479192865622130736),(673,129208120270962),(674,15705358563),(675,15436898419),(676,15705333875),(678,1139543212647907389),(685,96718677800186443045756969),(689,9150449853955188408377),(690,72542633438249964670287902),(691,224308023345251),(692,9150449837458353037343),(696,8855419042361449373723),(705,113652309244507547402813512),(706,9335169526508390031475),(707,9335169526511208628397),(711,103371644061172647355605014),(713,111829881547431942942285874),(714,517946396431958042),(715,37781108803955435071840278),(716,124259109585010),(719,28723617905),(724,36574249186331140179812377),(725,1085497268072161425),(727,13429788193594314154028),(728,8043645190834743615543),(730,1058470171474796714),(731,34155069282443883503108113),(732,129207784546474),(733,9187537018878160076914),(738,4612231017210795745367),(740,562985691509030944),(742,277331515939561726010775109666),(743,9335043359739870445593),(744,309519768837001462063827255318),(747,9150670557278186627245),(749,8634112156672665083962),(750,120407261946010),(753,188029843726358),(754,9135121246392914320891094153031535434934031302662),(755,864778000343957537),(756,9298244509318241452204),(759,8670956115675248304282),(760,1085466478256726191),(762,9335169526511208890573),(764,10551893411576533925905),(765,1657386792527921232),(766,1657386792527921200),(767,1657386792527724592),(768,1657386792259289136),(769,916146359718113031114648567858),(770,1085495067438080145),(771,8634112154473641828406),(774,1000285777286429109445917474850),(776,9335169526511544524915),(777,7505387883296789250697935456788507),(778,26125345419253054536899987026500122338348176130054),(782,1010267275345448851108805279782),(785,120410483171473),(786,10537345169),(787,134155586912370),(788,16711393425),(789,134154512908402),(790,27808651550416138681237526),(791,124258908258418),(797,94905288935630121780789279),(799,579425458704447166655320440862),(800,113652751979878864227467348),(801,13724936103172250435636),(802,139104933027954),(803,8892389116448727482482),(804,136905640812658),(805,139104664330354),(806,139104664068210),(807,76171477279255118063509618),(808,702645109115854879),(810,9335137989766931775669),(811,16711819471),(812,30225285546889652440727562),(813,132506722140336),(814,454633859402235799222780029745633821999135),(817,12765556771658379026443),(818,206716307144808),(819,1693419988130267192),(820,206716307144760),(821,37783101309053563839307835),(823,886437612163849164542370693178),(824,708177871660773688811612012558),(827,52174531574135881825911143057186021425),(829,4612231017211802509372),(830,235851083300886),(831,1711436585663037500),(832,1711436585662906428),(833,1711436585126035516),(834,72846488431799445993488416),(835,409860003831472142),(836,139100838690973),(837,9335137990317962666160),(839,136905372786861),(843,12322933991431280402446),(844,432),(845,134698295500903),(846,7018540699151880886181826398527519),(847,4612194960923368349713),(848,896306371617738378730550288463),(849,1441187618913386528),(850,34155069282441684479819793),(851,14351864145614343323654),(852,1035941727305842822),(853,14499438098204019736582),(854,22951780374),(855,14315123789751604543522),(856,13356357008817132494946),(857,14942159955973048975366),(858,15089733908562725388294),(859,15089887040847405711394),(860,3449143),(861,279798327746243231345021263889),(862,3514655),(863,3547451),(864,9335137998015349260457),(865,139102986346675),(866,193138594659002634868287946758),(868,1058472919313989746),(870,7627097171416228316220263823319101),(871,3547417),(872,282270278373146871828672757766),(874,139100838666357),(875,136903090479249),(876,28455182449),(879,7708107968795989421022639869624376),(880,1058472917166080071),(881,16712081617),(882,14499591230488700059682),(883,9150404801458388541468),(884,14794739135668052885538),(885,3187043),(886,3186983),(887,1540278906014588953),(888,30225396254380090508771338),(891,8560329705972183711912),(892,623994323982949520452337795132),(893,614090802119094960408179769374),(895,9150512881256066441231),(896,11806461178465904492561),(897,3186995),(899,32989308600346),(900,3383607),(901,159),(902,139104395944096),(903,11806208971389213605905),(904,3547447),(906,2028399433919380983149711151349784),(907,3383611),(908,3416379),(909,139104395829436),(910,139104395845792),(912,129207314825421),(913,1540347077950365775),(914,7600923336368410181665),(917,916146359718113023418067058738),(918,26296202859679909463449626),(919,563013732679901276),(920,3547457),(921,3285347),(922,9150670557827942686920),(923,3285353),(924,14942313105852063088706),(925,15052993570294320398402),(926,76473745650166570851860680),(927,139102919475354),(928,3383631),(929,1139531116141191283),(930,50583642456090),(931,3514703),(932,17594266599438),(933,3514715),(935,3318099),(937,13208413754460270772294),(938,1040455772226838663),(939,14955417426364607916704153666395979791),(940,132505044336782),(941,1139547610761887858),(944,10551893412126692425745),(945,12953501750),(946,14295892128),(947,247616118703174372530829410332),(949,1080944184179867760),(950,10551929453568162258970),(951,1121528813870096557),(952,47833453879327),(955,193),(956,1103502869682978931),(957,1058466323251216591),(958,139101174235293),(959,1139531116543623282),(962,17044175241230),(964,183),(965,3416427),(966,3481963),(967,71335294367430789385797746),(968,8634067138824441004115),(969,1085494518957547718),(971,3210102781039014453262),(973,563012083009585200),(974,8707921672962785788108),(975,8043618185727237677083),(976,9298275992726473170974),(977,3416435),(978,3449203),(983,517946946456313882),(985,123615100291544634567647238),(987,11437526317883373985814),(988,3449209),(989,8670879544034477555811),(990,136903157883037),(992,864778000343892001),(993,9335137998015349252265),(995,9187527987483609186358),(996,1139543211507310793),(997,104576695600647841765384221),(998,792729752825872427),(999,10551893430268634284049),(1000,72542633438249964938723358),(1001,16980582621),(1002,12765561280205473407007),(1003,1139540462795399282),(1004,34759975013172765759053838),(1005,623996742093032377856596467912),(1008,1017933926604423282),(1010,11806479223652350337056),(1015,109412398870107956041179215),(1021,1139547610090717298),(1027,7600923336367873310753),(1032,8855301948774091194429),(1038,1139542662825287794),(1043,32040223802816536584192010),(1047,9298276030116244635762),(1049,100059249369111),(1055,9335169526510470668403),(1059,30790016974870),(1060,1581110),(1072,5030631863956464109414188489171008),(1075,139104932724896),(1076,1121528814205984976),(1078,819735405792378934),(1080,837768498281513018),(1082,864771402066083904),(1084,711652309847171095),(1085,98967590625448),(1087,9150566947541339070491),(1091,12952723479),(1092,11806479192865622130720),(1094,139102180860061),(1096,20771641885506027784754795814830170146),(1098,130306826412147),(1099,1139547609016713330),(1101,14832697501),(1102,139104060350578),(1103,11806208973589042167833),(1104,66528037625912),(1105,819754099772031030),(1106,100949475365900790123454481),(1107,7084369466306188484638),(1108,72542633564358457529598000),(1109,1067469673812541582),(1110,14020088509751536082989),(1115,1085494517279613073),(1121,7084261378817767251998),(1126,76171477279255118197964914),(1132,1139531664017686696),(1135,9335169523761758765171),(1137,1058473471284658290),(1143,1085494518957334697),(1147,8043600154838469697559),(1148,9150422813657874776121),(1149,413),(1150,66528238559257),(1157,8043708259925788049435),(1160,981884780364947479),(1161,86446239720617418101612558),(1162,94906506713487256108621874),(1163,109412029908202684592807978),(1165,8121122872),(1166,9150449851754554531870),(1167,70730204092622452745166912),(1172,9150666030035837517881),(1178,5829873738865894187050),(1183,9298023770806375309376),(1187,76473450479738995181469876),(1190,916148173254470455440685531186),(1193,96718677800160054364004384),(1194,539804123671144490682269941792),(1196,1540278906618298375),(1197,420),(1198,196819561537571),(1200,113813011112078),(1201,3383583),(1202,2629919),(1204,35738154827808),(1205,8855301933380122583070),(1206,10551947470165694996502),(1207,3088705),(1208,416),(1209,1693419988130340967),(1210,8486484160886587252763),(1211,428),(1212,13651153631026661179442),(1214,424),(1215,1139547059864838259),(1216,594245071879327059109264850984),(1217,3481959),(1218,11806479192865622065184),(1219,539804123892523426262806691871),(1220,66528239034471),(1221,1058466873409683663),(1222,508942496047562769),(1223,116562125701262),(1224,3547423),(1225,37783396497502685851615297),(1226,32438948806682),(1227,9150404794861318774800),(1228,9298023790048297885727),(1229,539804123892523433964757057568),(1230,76472675576862014193336434),(1231,10551947470165694996494),(1232,113812742217870),(1233,282280554095039643588122443794),(1234,11437526296992653131814),(1235,1135009371148263485),(1236,1139531664151781490),(1237,1540287703248683087),(1238,14020088512500852293692),(1239,2629947),(1240,995401079087382592),(1241,1085497266528444559),(1242,120960977207450),(1243,8121024568),(1244,17594266632214),(1245,1139543212648317130),(1246,517964540790104090),(1247,8855148809891133005857),(1248,9298244509318174711965),(1249,14020088508102268911676),(1250,1062978720179503218),(1251,1000293334364073784938147889181),(1252,1139510771550961680),(1253,8892168412026620747834),(1254,563012083009732650),(1255,11585118260681968443421),(1256,702645112874147868),(1257,2580767),(1258,120960977158219),(1259,121510733422799),(1260,1099002568523808882),(1261,139102113759385),(1262,16980353224),(1263,990912328437964954),(1264,1139531116141191322),(1265,9335034373986998501454),(1266,139103993348269),(1267,954878032853188672),(1268,187),(1269,12550848566),(1270,8782716688776668839248514517295126),(1271,15168348274),(1272,2629943),(1273,25233924197),(1274,103371643899063401735405647),(1275,1139531116476776608),(1276,3449175),(1277,188030649032726),(1279,3383639),(1280,6368939089060312379133258705018920),(1281,2547999),(1282,777474102996887604790609461278),(1283,1139543211641512124),(1284,1139545409590657181),(1285,139103053766856),(1286,108207347069405839422177310),(1287,3416445),(1288,1630361895557537869),(1289,6715335502891617730614),(1290,14315123807345938333762),(1291,1139547610090455154),(1292,1612345298024603689),(1293,3416411),(1294,7342801794834034060705374474338346),(1295,1932087675817869326),(1296,129207314784371),(1297,1139547061006073971),(1298,129208120156274),(1299,990912325082046578),(1300,76171182131349938308202610),(1301,562985690770702365),(1302,11437373169657520111647),(1303,68727597850680),(1304,1085494517749383337),(1305,12215115830),(1306,1085494517078286505),(1307,1058472919851171954),(1308,1540294300586926102),(1309,10551803340134145040406),(1310,13208332681419566997542),(1311,3210048738393644539918),(1312,63779392733266),(1313,292766414593589277),(1314,8671014676764458287218),(1315,1139534962686836850),(1316,1139547610493157490),(1317,8486340029205837258813),(1318,8338874179505261527154),(1319,9335174027361318928498),(1320,32989308665882),(1321,16616688715104353277841031299877453839),(1322,8633787858466026315806),(1323,11806208974138932191257),(1324,132505111175335),(1325,355801964828868625),(1326,8486340030308973068315),(1327,931005871798895159290219675704),(1328,1099007517198532722),(1329,626472622171607639805522198643),(1330,3481969),(1331,12214255646),(1332,409860003831472150),(1333,1040445877024571527),(1334,981883686357368946),(1335,76473745654662473360932978),(1336,11806208973589243494429),(1337,990912328437964915),(1338,292766964819165209),(1339,5111783787106199810167835981381839),(1340,562985691509047338),(1341,3039543),(1342,9150404799259365212192),(1343,517973337956999210),(1344,74960116241692341310070841),(1345,111829881506892948957519927),(1346,16174686377),(1347,70730646787462470421659686),(1348,9335174030110903369933),(1349,563012083009781840),(1350,120960977551507),(1351,1139544862318362829),(1352,990912328639144095),(1353,132505379938511),(1354,1121528813870399654),(1355,108203325485551235583762470),(1356,579425458704555253046377447483),(1357,517946396499173398),(1358,945853786403782712),(1359,1116992773817565241),(1360,100066228961334),(1361,1139543212648317098),(1362,1035941176878358592),(1363,102816551452702),(1364,12618090908207934595091),(1365,1711498158918238268),(1366,1085496717980852429),(1367,12214337590),(1368,120960977551475),(1369,103908211294240),(1370,98967926169768),(1371,12214288438),(1372,284752505349182113926925770778),(1374,139104060407989),(1375,11585073225236054728730),(1378,563016481593065532),(1380,9335169526511208620205),(1381,9298086821201158496334),(1383,1058466323049865370),(1386,93700311349817185785012246),(1387,104576695564619044209549341),(1388,851278747542053002),(1390,12886204480),(1392,3449191),(1394,14832853192),(1396,10551803352778528759833),(1397,7084252354570109820987),(1399,1810641),(1401,12885426206),(1406,2040012),(1407,708177872841491411418101317646),(1408,76471642491624498616574016),(1411,8634112159971199967296),(1413,14228791503),(1414,106115086336030),(1415,132505044336838),(1416,100059853537310),(1419,16174973137),(1423,14765596832),(1425,120960977641674),(1426,14765654049),(1428,9335151511563212128460),(1433,139104597270716),(1435,1044962122311000233),(1436,37783396492972694656450592),(1438,10551929440923711389721),(1439,1292583126337929242),(1440,34759975013187609233186838),(1444,139104597409992),(1446,2028466290842674116885172300431366),(1448,139104597278893),(1449,8634067138824709456076),(1450,9298140900131283918875),(1451,11806479192865420607517),(1452,4464634519132641361952),(1453,76171514199766513923891408),(1454,1121523315976560841),(1456,13356005721448725102666),(1457,1121528813870252208),(1460,10551803339584254976022),(1461,127558852821198),(1462,1671321),(1465,856725237389638869256136818714),(1467,1139539913509396685),(1468,1139539913509298381),(1473,3210048751038095417370),(1477,1504317179809054790),(1481,1139543207480066078),(1484,136905372819687),(1486,120960171901073),(1488,10551929453568162258958),(1490,91819019985034),(1493,3514711),(1495,11437373169657520209951),(1497,1035942277397692616),(1500,132506990280849),(1503,37783396502000237560561704),(1512,127008761233513),(1513,103674724075314191601696800),(1514,8670987639219748421766),(1518,1040455772629491847),(1525,123617277192009961460531234),(1532,1139543210836074669),(1534,12322888959833724805134),(1539,11584848044704326213661),(1541,1135039612953878729),(1542,8634058125577939419334),(1545,76171182131347190535807180),(1546,16617114724944771795730637837180223498),(1547,130306826453197),(1549,1058466322848276625),(1550,9150666051477522112583),(1551,1139531116342476954),(1552,8486430102296889712670),(1554,13758603409),(1555,896337203100432245440337813611),(1556,986402131404865678),(1559,9335174027361318961352),(1560,13208386729564038815782),(1562,1058466322848104590),(1565,132505916833952),(1566,127008761233447),(1568,10551929440373620023313),(1569,9298194954321929101383),(1570,1139543212648267957),(1571,720663361620238351),(1575,132506990485703),(1583,127558852821063),(1584,1058466873409249419),(1585,126457797533898),(1586,1085496717980950733),(1587,1630361895557636173),(1589,127008761258150),(1591,139104396075209),(1592,515045625596326953934933082138),(1594,139104597410001),(1597,1058462474557808840),(1598,8670987639222433071242),(1601,13651113095330338922551),(1602,9150666051479267508390),(1603,1040445877025063113),(1605,9150670557827942441133),(1607,8707921672960638042284),(1608,123616834470152191827386402),(1609,13208413748962376736809),(1610,1765440743427858438),(1611,8855148809893817745441),(1612,282280554205729115229634494482),(1613,1121523315976298665),(1615,1117024664487215302),(1617,9298244509318241714379),(1618,1117007070220255384),(1621,139104396075212),(1622,86441553801713007995387935),(1624,1139543212648112304),(1626,1040445326933483655),(1627,13355924648406880313355),(1630,9335151511563212128465),(1632,1116991675178483832),(1637,127007083511974),(1642,11437499272096421175334),(1643,8043618171438351753274),(1644,1058470171944280203),(1648,7707855447465569746147547103592506),(1649,127007486189734),(1650,139104932716704),(1656,810742502202261534),(1657,864790096045736000),(1668,990912328639144093),(1669,1085496717980590253),(1672,1121528814205984944),(1674,1139544862318485692),(1676,124806650757288),(1679,139102919458976),(1680,136903896195275),(1681,9150404784419448447030),(1683,981871590654828571),(1685,247604330274300416515931127814),(1688,1040418382992457758),(1690,62476251402708055010567875212901515298),(1691,11437499272096421175318),(1692,1139531116342124698),(1693,981870484633411611),(1697,75264524642109965081100456),(1698,94911671576630870917136428),(1699,9335169515515353694236),(1701,14832345241),(1702,8486213926217247629345),(1703,136355885154456),(1705,19940793260981850140194676532354359330),(1706,11585037196439035527179),(1707,2312442299146564760276648040136722),(1708,1324114368224616471),(1709,123617129618052973334986786),(1710,1040445877024596103),(1712,1058466873409659027),(1715,1058466322915647623),(1717,8117553796213210980506),(1720,1121530463808970936),(1722,76473561092630749182853276),(1727,139104597401805)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x934451802f014d 0x8542ff835500f2 0x2ccc59488c10ef6 0x1de438689f708a2) (w 0x4bc0c7886d1a3e 0x13b42068b691096 0x12fc1b0847f115e 0x1e6435e8bab1162)) (q (w 0x202447d8977056e 0x10ac2de889516da 0xa4414897f1446 0x15408a85051562) (w 0x119c62f88bc805f 0x1a342a484790cda 0x348444a850d116a 0x2ac402a802f15fa))) (q (q (w 0xbe01481150a0a 0x2304521889f1921 0x63c43488af1162 0x212c45e873b1522) (w 0x14dc4dc8479075e 0x29cc2128107116a 0x22ec55884ed112a 0x23ec39388b310d6)) (q (w 0x12fc241847f08ce 0x133c404817f082a 0x28e445c8afd0a06 0x20a401489771756) (w 0x181c0e4813e80ab 0x2d8c3768783117a 0x230435786e508de 0x95c129824f05ce)))) (q (q (q (w 0x22c45158b57049a 0x3140bf87e706ce 0x21ac45d85031442 0x2b8447d87271052) (w 0x22ba03cc66112b6 0x22e428780a786da 0x202404980e100f2 0x15457e84c5099e)) (q (w 0x1d2c47d87c51052 0x231c34c86bf12ee 0x230202ac029005e 0x13cc27d8c3b1a6a) (w 0xd1417489ad0cfe 0x131c0c583671162 0x20a4459886b153e 0x348c47d87b50f8a))) (q (q (w 0x231c02a88c5145e 0x11bc3074079805e 0x9342f985bd1182 0x15cc1a284bd0cfe) (w 0x22fc33d88c0822b 0x13e445c8a2103be 0xd2438a417f935a 0x22c40cd817f068e)) (q (w 0x24c06f8b6d022a 0x21ac45d80791096 0x19940f687c51052 0xa469188fb0f6a) (w 0x231c02a88c5145e 0x1ddc047418f805e 0x231c02a88c5145e 0x66c0bf42b7805e))))) (q (q (q (q (w 0x45439c88b1138e 0x212c15b8b6d082a 0x12fc1e7848300f2 0x19940f6818f08ce) (w 0x1544628d23145e 0x25dc3da87c51756 0xa401788c711f6 0x22cc43588bb1052)) (q (w 0x56c0378164805f 0xedc2418a150322 0x1af423384bf079e 0x1a5a02ac9771756) (w 0x309446087e70a52 0x1d1c425852f03be 0x1e645a81931756 0x1c5438988ad052d))) (q (q (w 0x25e4520827905e6 0x15403c84b9076a 0x10841b088b5115e 0x22cc43588bb06ee) (w 0x1e943e289771096 0x1ed433281ed12b6 0x3ec517863311f6 0xbc266889b0052)) (q (w 0x14f202acb6d082a 0x1bac353815b1aaa 0x1abc2e5858280f3 0xccc33f80790f02) (w 0x160c1a1867a80f3 0x1ccc39b86e90a7a 0x155403c82830e0a 0x12e41e789791482)))) (q (q (q (w 0x1f14459886b1176 0x1a6435f895b0f4a 0x23ec3da866503da 0x3b451782e90c66) (w 0xccc175407981ce 0x342445f88c1115e 0x12ec510847f05a2 0x2b1208ac0290a5e)) (q (w 0x120c39d876717d6 0xf3c03c8a39097e 0x105402a88b1022a 0x13345b680291136) (w 0x4ec459886b1176 0x25dc5d5884b005e 0x23ec3da866503da 0x23a02aca2f0c66))) (q (q (w 0x198451780551092 0x41c6b588b480ab 0x18a43f38c410bf2 0x28e425f88b908fe) (w 0x20244bb86bd1756 0x133c01483570a32 0xbc02a88c515fa 0xd6459940559096)) (q (w 0x86c0b888b10ef2 0x22e427681071372 0x2eac0da8a3908fe 0xa41ab89770d7a) (w 0x231c404851b1096 0x22e203cc02f00aa 0x14a42288747064e 0x25dc509839f117e)))))) (q (q (q (q (q (w 0x11cc12e82a7071e 0x146c03c84cf0326 0xbc4258055118e 0x62409385dc805f) (w 0x1e64fc895a80ab 0x1c2c01741159472 0x6040b98b10805f 0x202428d81279052)) (q (w 0x5fe0c189c882e7 0x22c458681751391 0x22f20b9c17302fe 0x146c414417f9142) (w 0x49c404417382e6 0x29840bf412784ba 0x23c253881d1182 0xc7c504802f118a))) (q (q (w 0xd9c6128629018a 0x49c12e817302e2 0x5ec3be88b0818b 0x202409380c51096) (w 0x1ea062c17104ba 0x31651980c51092 0x2124458817714cd 0x5ce31281279052)) (q (w 0x1ea02ec05d16d9 0x1ee3b181731466 0x2024458817b14cd 0x5fe1b3817380f6) (w 0x22e434e84f70cb9 0x22f453088bf033a 0x24c0da84790982 0x2eac3a5817f1096)))) (q (q (q (w 0x21ac45d89770e8e 0x1ec40480c5118e 0x129c2578451005e 0xa423588b508e2) (w 0x29a0b9cb2502e6 0x212c06288c70a82 0x29e03d880902f6 0x36434182a11181)) (q (w 0x23c053824d06fa 0x22cc43588bb1162 0x231403d80c5118e 0x23ec39387c51092) (w 0x2bbc1e583e10996 0x49c0b984f31136 0x212c0c28aa0814f 0x1ec40487e702f2))) (q (q (w 0x23c07f407b814e 0x11408e83651162 0x22ec07d80df167a 0x29e03d88b310d6) (w 0x221c04740c5954e 0x1ed445e843b08f2 0x30743f740d991f6 0x82445c40fb8702)) (q (w 0x36417c88bf01f6 0xbc46386d90f1a 0x10ea06cc8b51182 0x22c4047838512de) (w 0x20741958359144a 0x11ac46080d9058a 0x11441ee847b08e2 0xa43128c2500f6))))) (q (q (q (q (w 0x138206cc02f0c52 0x3845a68443188e 0x212c240848901aa 0x29c4fa83b508f2) (w 0x1c9c404886b1176 0x1d1c35e88fb0d96 0x22f44bb874b1756 0x3860498748814f)) (q (w 0x263c1cc80651096 0x1ec17c80a7116a 0x24c53440fb8052 0x2302093c07b1096) (w 0x22d4053866b1816 0x49c03a841300fe 0x231c07d88bf0052 0xf5c28388b90a36))) (q (q (w 0x14dc2798ca50796 0x309401780d90eca 0x1d60ca86250c52 0x1c9c01480c51011) (w 0x25dc35e88fb0d96 0x36429b85071172 0x22bc0ca86250c52 0x2c7c6a7407580ea)) (q (w 0x29e0938ab680ff 0x1ec458808f1111 0x23ec3938367018b 0x5541ac88b081b3) (w 0x22340178b0b058a 0xdb445780d9118e 0x1d43f3807b014e 0x1fe03f8690814f)))) (q (q (q (w 0x22c206cc19706b2 0x231403d80d90b9e 0x29c45c85071012 0x3ee08389b881b3) (w 0x15442580930bba 0x23ec39380c5032e 0x1ec45780d9118e 0x6d2062c0a71172)) (q (w 0x4b40c4884b00f2 0x141c0628d0908fe 0x202401480a71172 0x31619982ce814f) (w 0x14a4343836b115d 0x224c03d83731096 0x1ec51f884a81b3 0x1b453341278052))) (q (q (w 0x29c06c88b8825b 0x1c8417c40d980ea 0x1e5c1da847f117a 0x212c0178029024e) (w 0x1e5c1d28790824f 0x49c099802909a6 0xbc28388b51012 0x1f9c06c80551096)) (q (w 0x1f9c09680a700ea 0x15605388b500ea 0x41c08f89df1171 0x28cc34f884a81b3) (w 0x49e46080750fce 0x30a096c6570f79 0x49c463851b1566 0x1ec09688b104ae))))))) (q (q (q (q (q (q (w 0x1d43f3802f115e 0x24c16941279182 0x146c061838f0656 0x55628389d48187) (w 0x47c3a088b9087e 0x26142db8727020e 0x28cc425807b0666 0x2bf20b9c25708b2)) (q (w 0x146c3ad80c3085e 0x28cc4258173118e 0x2abc03a87e7005e 0x28cc42580750a52) (w 0x22bc4608127116a 0x1ec16880e08187 0x212c03a85290186 0x6b445f40e19466))) (q (q (w 0x29bc06c88c7055a 0x132c57e84c50a62 0x4b423488b1048e 0x1d43f380c301c2) (w 0xbc519884b00f6 0x352c15340c3915e 0x29e05380d98326 0x41c2ee40e18186)) (q (w 0x22d403d813d0966 0x38403a85290fce 0x15203aca331096 0x15606180750326) (w 0x30e4f580758052 0x12650585e10091 0x2fe2070cac90089 0x124093c693162e)))) (q (q (q (w 0x1822096c5e10fae 0x19b45a841738cda 0x1a4c11686090092 0x288a024c5e10092) (w 0x161411685e10d16 0x432024c12d0092 0x96c6a1417f8e16 0x1e4a0c1c1bb1a22)) (q (w 0x33544264185989e 0xcc4167418f945a 0x1e1c1b880cc8323 0xb7437486b70f5a) (w 0x31d4305419d85ae 0x11412d8c8b02e6 0x11d405541738bc2 0x60c434876f0a92))) (q (q (w 0x8b41ae40ab8bc2 0xaf40b980ab0b0a 0xaf40b980ab1446 0x1f4c11a40ab8bc2) (w 0x5cc1ae80e082e7 0x227409381490156 0xb1a055c0ab0bc2 0x332a070c2c91ab2)) (q (w 0x6e40b1412787ae 0x20a435d87e68293 0x5ce03d80c3010e 0x174c3eb81850755) (w 0x293a0c1c54318ca 0x3020c2c5d318de 0x1a4c0c181850b0e 0x273a060c5d30a0a))))) (q (q (q (q (w 0x12a406088c71932 0x93c12987190e4e 0xc9436d8963049a 0x1f9c29488b10ec2) (w 0x22ec0ef80870336 0x534049843700f6 0x20a4085802901ce 0x2302060c8af0186)) (q (w 0x24c45780c102e6 0x8042fd40c1829a 0xcec1c8806f0872 0x264406188290216) (w 0x25c434c8a650e32 0x22cc43588c70db2 0xe520b9c8af00f6 0x23040b982ab099a))) (q (q (w 0x3b40a680930b3a 0xed445e88e30ae6 0x5ce06083ad0052 0xacc0038d0b03b1) (w 0x124c2cc8a61149a 0x5cc632858b0756 0x150c36488e303e2 0x3041d683b5117a)) (q (w 0x129452040078052 0xf440b440c18906 0x5ce319849e82d3 0xe0a0c1c2e10709) (w 0x23c20d6c6990e62 0x2bac47941b98df2 0x19e413541ed934e 0x9f424387af137a)))) (q (q (q (w 0x270c507897083e3 0x8b62df8a7e8403 0x12fa12dc4510bf5 0x47c59f429780f2) (w 0x8bc4bb42a192da 0x7b44d388c8845f 0xade1f3844e83db 0xa8649682a111b9)) (q (w 0x2322163c2e10059 0x2ab428e42d3859e 0xb2e07182ca85e7 0xb3c4b484a51aa5) (w 0x28ea18fc2eb0402 0x5dc07784a912ca 0x12fc23f8896864b 0x25dc4238bab04e6))) (q (q (w 0x15bc42d432781c6 0x70c1d685590ae6 0xb9416586ef136e 0x2eac34c87111006) (w 0x25ac35142cb92ee 0xb2c42a4347909e 0x23d407786ac8597 0xd561b988508693)) (q (w 0xccc44486771309 0x60c126854c86af 0xbe21acc2e10712 0x25f21b0c543155a) (w 0xd241aa43679306 0xd264ad89f91132 0x22641a4836f1165 0xd561b086468693)))))) (q (q (q (q (q (w 0x75636481d50089 0x90c1b0c5b905f1 0x7542a181d90d92 0x102c52241d58f12) (w 0x32142cd802b0352 0xae2a185eb0376 0xbe20d4c54306c1 0x2c2c06941d98bb2)) (q (w 0x1e741d2820281a7 0x150c0ea81d9113a 0xd861dd8c7a8487 0x58c37f8b59130d) (w 0x1c9c333853286db 0xdb436e89630f72 0x23c2b983c5050a 0xdcc03a838f032a))) (q (q (w 0x5c41af836f166e 0xcac18d838d15b2 0x14dc31786310566 0x1a4c3ad8227157a) (w 0x1e743c782431afe 0x271402b80d306c2 0x7542a181d9113a 0x19b452240578352)) (q (w 0x150c1018627119a 0xe9403ac05703aa 0x7542a183610f3a 0x34e2a189ef138a) (w 0x83a03aca2500e9 0x1bdc0ac83690016 0x27640f782390566 0x31ac1ec8a290cb6)))) (q (q (q (w 0x15c0ea8543074a 0x6a4069822b0b5a 0x914022400b944a 0x16b400580751156) (w 0x56651281a901a6 0x6f60de85910cbd 0x15ac0de80691909 0x1d4556815913b2)) (q (w 0x8ac512800b0756 0x150c0d4805701a6 0x1bc08e81608017 0x167458382d880af) (w 0x57c4b2838480d3 0x203c10d88fe80eb 0x24143e787f481a7 0x95c0be807c82b3))) (q (q (w 0x101c14c8d668353 0x2a3409c41bd9826 0x5e4427413989de 0x756231880d0fd6) (w 0x7661d687710051 0xbe20c0c18114e1 0x80e2a181ef96ee 0x23044a7895311ad)) (q (w 0x1992107c95111da 0x134622421b8af6 0x193c3268a60809b 0x69c51e8880844f) (w 0x1344a3422b8342 0x8e61a48c14809b 0x57e1648a0302bd 0x2302121c26111d9))))) (q (q (q (q (w 0x204416742458f12 0x20440a1426191da 0x50e42f836511da 0x85c0f38a530721) (w 0x98445486bd04f2 0x25dc4dc8a510e0e 0x235c42f8933110a 0x23b44df8811107a)) (q (w 0x21c3fc42998692 0x20f442f8c9702ea 0x9841608a5082eb 0x230440888d71372) (w 0x41c3bb804506de 0x4a40ba885f026a 0x141c0ba4129825e 0x18ac3188680825f))) (q (q (w 0x165c36d8273141e 0x254419d80ef1476 0x141c39f883d02ea 0x13b442f88d709e6) (w 0x1c2c48c84990252 0x4d64f487891182 0x165a130c73f12a1 0x1aca159c83d02ea)) (q (w 0x2ebc1668237038e 0x217a11bc34901de 0x235c28382b38566 0x230442f80ef09da) (w 0xdcc13089190f12 0x3240948273008a 0x9861ed82988193 0x4be42f812f0e91)))) (q (q (q (w 0x14214cc56d1279 0x5e40a4431b8842 0x30a20a4c9191036 0xf7c14c435f89ca) (w 0xb34226853b0386 0x1e8c35c83ad0c3e 0x3bc4b8895b045e 0xdcc42f891908fe)) (q (w 0x4a461a8549128a 0xff41d58047026a 0xdac46b4299892a 0xdbc460836184fa) (w 0x13bc09a80650532 0xda6094806506be 0x4a41af829909dd 0xa641b081348533))) (q (q (w 0xc6c0a44047808e 0xda423f812f0e92 0x3bc02380810ff2 0xdcc42f836f1182) (w 0x25c2023c0451232 0x1b5c028412f8e32 0x1ae4166801b0e92 0xb5c357815b12b6)) (q (w 0x24cc442892905ba 0x235c476885f057a 0x7ec13e8a9b0692 0xc4446b8acf128a) (w 0x9f406a812f0626 0x23b4199870b026a 0x4a40238d3912a2 0x5ec2e840d591ae)))))))) (q (q (q (q (q (q (q (w 0x206c097c2df01ba 0x23b406a80cb01a2 0x1c2c42f88d7026a 0x11c69c89510192) (w 0x11e02283650252 0x1c2c023836504c1 0x91402281350162 0x2512023c04506d6)) (q (w 0xbc427740b18a76 0x51c0a2823300ba 0x17606881930a0e 0x26d4603819b11d9) (w 0x254436d85050e32 0x20f40ba82b31476 0x235c094805d10be 0x1b4216405d93d2))) (q (q (w 0x65c0ca88ed0ff2 0x230413e89090bba 0xf6c0a180448193 0x3bc02e881b0192) (w 0x4a43c488c104fa 0x4d44f488d7008e 0x11e385891910be 0x26aa02ec29314e1)) (q (w 0x2eac21e80c989ae 0x24f400789770e8e 0xb7c0c0400f9212 0x246407781148197) (w 0x1c2c42f8047124e 0x264436780fe808f 0x1f643ae80670e62 0xa068c3491472)))) (q (q (q (w 0xd2435940038692 0x3fe1a486b481ab 0x1cea094c3491429 0xd2435341358692) (w 0x5161a486aa8287 0x34d20a3c3490f65 0xd2410641498692 0x56e1a4815a82eb)) (q (w 0x1b42091c3490245 0xd243ab41818692 0x66e1a48890832f 0x10d202fc34900bd) (w 0xd242f2420d8692 0x9161a483008467 0x1122149c34908b5 0xd2436242998692))) (q (q (w 0xbc61a4841e8567 0x61a039c34900e5 0xd240f441878692 0xc061a4861483d3) (w 0x7720ffc34903fd 0x53417e41dd86d6 0xc6e28a803685fb 0x1f02068c17901a1)) (q (w 0x12742f3414b8296 0x42c38341798f82 0x23243d788b08693 0x265a1b0c96906bf) (w 0x1cc44b4838504ae 0x2c8c58543658d32 0x214225896115ca 0x5743b640858812))))) (q (q (q (q (w 0x254c4a4415d81de 0x252c45f88eb11aa 0x216042804486d3 0x6bc0428d6117a9) (w 0x252a1b5ca8d010a 0xdb64478939041a 0x19f21b3c3671861 0x23f442389770c2e)) (q (w 0xb22172c2e501c6 0xdc617086690c2e 0x1d24233806f0471 0x120c4478939082a) (w 0x2bf414b890f0916 0x8e6267882102f6 0x231a0efc18b03bd 0x22943f543738f12))) (q (q (w 0xdde47488ed109e 0x20c1da8aa9032d 0xe061f98cb686fb 0xcb435781750281) (w 0x506442893311ae 0xc4e188803f0625 0x1440bd86251035 0xe0e476885f137e)) (q (w 0xe3652882c11371 0x67207ec0fd0d45 0x14ec19789830f4a 0x25a44be895b00fa) (w 0x24cc4a285230b92 0x1cb420e4395910a 0x235c1cfc27d0733 0xec28543af8ae2)))) (q (q (q (w 0xf460338174879f 0x28e19c80a30d05 0x40405980150245 0x50c35740158072) (w 0x359c203836a8167 0x90e13282428203 0x1ea1ebc5431499 0x287c4bb43d98f12)) (q (w 0x84446043db876a 0xf762ab861a8423 0xf7e55f89af0305 0xd6e1ad851f0ca9) (w 0x190c17382a90709 0x239408f88c88553 0x3ce0a280f287c3 0xcb419781e104b1))) (q (q (w 0xfce0c18523134a 0xa8e42182a31079 0xfd62f380870f81 0x2a405681f50061) (w 0x2a64cc88648063 0x2132056cd270f5d 0x255a0fac82b02ee 0x11c3b54409817a)) (q (w 0x1ebc1bd8a9a808f 0x34c40be87f686f7 0x10361b1835e8817 0x23c2209c1dd0089) (w 0x1b7c333441589e2 0x7440be891c883f 0x40e06a810283a3 0x81a0a3c071028d)))))) (q (q (q (q (q (w 0xb62210c01b003a 0xb3201fc03f0082 0x734022442584fa 0xf844de88e4839b) (w 0x10b61998a748857 0x563b680151741 0x5a221ac1c30dc1 0x5a61f480ff0ace)) (q (w 0x1ae44fc8371097d 0xfc0b043718f72 0xc9e16f832687d3 0x72c21dc0d50de9) (w 0x9f424388ce887b 0x19da221c61b0c32 0x113e69b844986f2 0x514037811b0f09))) (q (q (w 0xb3417181cb0de6 0x1a64388827d1a6e 0x119e6228cf088b7 0x1092237c5890c09) (w 0x113c122442581de 0x3bc5a0447581de 0x12563188a408907 0x25c43d182111299)) (q (w 0x1fc434f88ce8423 0xd5a24fc857125a 0x25c438c88fb0e4e 0x231c65688dc86af) (w 0x3e445c44a7925a 0x1f2c41444af917e 0x20a2259c0c31172 0xb8419244bb8186)))) (q (q (q (w 0xc9645c88351256 0xf1a25ec333063d 0x12f446044bf8666 0x22ec43588af117e) (w 0x1c45a44c79162 0x33c070400781de 0x12fe25f8864819f 0x135e29f80ff0ee9)) (q (w 0x50a272c9f3126d 0x22fc09483ef0572 0x25dc35e80571176 0xa1451c841c8253) (w 0x1fa2278c2d109cf 0xa243b08285012e 0x9341ae84f105fa 0x1af41b788af0a46))) (q (q (w 0x11446d89771756 0x13de47c8a2e89e3 0x7b467044fb91b6 0x13c446e84fb05a2) (w 0x232446d84b1141e 0x13ee12e828489e3 0x2ee2281c8c50dfe 0xd642e9852904ca)) (q (w 0xfcc16888368a17 0xbc13e8285180e 0x10dc2f6850b05aa 0xfce022836f00da) (w 0xfcc45884fb1335 0x1c44022836f0a06 0x1a6439387190f16 0x23ec53486870962))))) (q (q (q (q (w 0xfce2788437029a 0x23144ab8333157d 0x22ec413450b91e2 0x24d4167827903ce) (w 0x7b448a8361015a 0x30a286c4b10e32 0xbbc07943b98772 0xa042ce88c7095e)) (q (w 0x143405682cf034a 0x29a41dc81ed122a 0x1a1c038806f023e 0x3ce0a684b10e32) (w 0x11ec0f6819308c9 0x266c1af8243050a 0xdbc28580f31162 0x29a42588719008a))) (q (q (w 0x534278811f07e6 0x14b2079c4370bda 0x14dc50d8bab09e6 0x52c23d84b112ee) (w 0x534079817100a6 0x1a44325846c81e7 0x934195835d0e36 0xdbc45785230306)) (q (w 0x211c038818086bb 0x22bc14287491372 0x20ac16888f906de 0xd7446e8ad70fca) (w 0x1a6439884b11436 0x23244bb86bd00ae 0x2c02288d511b6 0xf24254435d81e6)))) (q (q (q (w 0xd7e294882904ba 0x22c21dcccad0839 0xfce1dc80c306be 0x129c0778ad70975) (w 0x1284001874d0922 0xfbc1f285250572 0x1141b783f306d2 0x47c534868700e2)) (q (w 0x1cc416a805706ba 0x1a6450d878b0d7a 0x2c21b84b112ee 0x146c4e0435d81e6) (w 0x52c086847b0a6e 0x3cc005835d02e2 0xb4447b40f3829a 0xb44409435d880a))) (q (q (w 0x53426e817b07e7 0xd7401644af91ca 0x1141b788b905c2 0x24ac25786990e62) (w 0x53407988cf11ca 0x1fa44b182b081e7 0x294655435d8e4e 0x1376077841c8977)) (q (w 0x8ca278c25d0fd1 0x3ac19781e103fa 0xf7c291859519aa 0x22d40b58a690d0e) (w 0x232c485890d120e 0x534470890310ee 0x30320fec6990e22 0x11a401781d9014a))))))) (q (q (q (q (q (q (w 0x3cc3c484bb03fa 0x22d44a9890e814b 0x7f647088cb121a 0x236c2b18a2f11b9) (w 0x129c18184b28a1b 0x1af45d5841d090e 0x1e2425889771436 0x31c422640a5814a)) (q (w 0x1c04197860c8967 0x100e0a180d50806 0x142c38f86bd0771 0x34621dcc11f118a) (w 0xb2285c0611352 0x22d40b5851589ba 0x3cc46588e10f12 0x1844d488708a33))) (q (q (w 0x1ac14f81808a3b 0x1d244dc884700ce 0x1f2428f406b859e 0x163412f83a28a3f) (w 0x147628f851d0a5b 0x4dc0cf8a0716d9 0x2c234871d0656 0x3bc28e82fd00ea)) (q (w 0xdd4457856303ba 0x534464841d0f12 0x291a28ec519014a 0x2f7453681ab051a) (w 0x150c3e18d0b0416 0x5341ba8137051b 0x4de05285190f12 0x303422685df1365)))) (q (q (q (w 0x14ce12f8a308a63 0x20a4305824d08a5 0x2db45c185df0fce 0x147408f871d033e) (w 0x14c41d6841d03ba 0x5343c48375051a 0x29b2229c0a50a32 0x14cc229835b00c2)) (q (w 0xa3409b85310776 0x14643c4814d06ea 0x18628c8469014a 0x11a429883ad1705) (w 0x107414680611162 0x147408f878906ea 0x186052814d0a32 0xccc3c4816b059d))) (q (q (w 0x3cc47088cb121e 0x10a4342413780c2 0xa362348b0f181a 0x1d617e81ed00e9) (w 0x202c22289ff0ddd 0xa341d6807505a2 0x158c077800b08d2 0x29446488db115e)) (q (w 0x1e2420e813700c2 0x1b24124844c86b7 0x29b42f88a308493 0xeac24b8599044e) (w 0x2ab468582490776 0x150c5ee820b0356 0x89c4778a6c8493 0x6ac1248a93092e))))) (q (q (q (q (w 0x150c685820b17ba 0x1d416888208357 0x258c17080ef088a 0x82e4ab84a7118e) (w 0x30c41484f907a9 0x29a2113c333117e 0x534105822701de 0xea41d68c0c8417)) (q (w 0xb4440684d30dde 0x283c4fc849b105a 0x1b6c36e87191436 0x22c447988eb195a) (w 0x10740308c0b0416 0x4dc0d5835b0f12 0x11409b8469014a 0xb44222881280c3))) (q (q (w 0xc945d7870908d2 0xb840798901083a 0x22e413e88e51256 0x29603088cf0f12) (w 0x147c4d4852d0019 0x2ac1ba841d064a 0x233c0798901029a 0x1843c488b911ca)) (q (w 0x178c146400d814a 0x27fc20e89110016 0x3449689530e4e 0x1e2445c82e1014a) (w 0x240446788e51256 0x902006c0f300c2 0x1860a6872505a2 0x5340a580f30826)))) (q (q (q (w 0x5d4357400d801a 0xcbc196803b04aa 0x2654122868714d2 0x23144a7827d14a2) (w 0x29608f89371116 0x1a22079c2550465 0x136c0c34137832a 0x41421f801707a6)) (q (w 0x95c22c80a10562 0x46447d879900da 0x28612e84e6802f 0x6a45d587e90a1a) (w 0x22bc2b188d712ee 0x230449483ae820b 0x3ca08cc00d0f12 0x1f8c3f98523065e))) (q (q (w 0xba0c3c52906ca 0x148a0d5c25d050a 0x231c447893901e6 0xba079c32f0666) (w 0x61c0d580f30f5e 0x1a1c534806f00e2 0x47c0528119027a 0x2960068789020a)) (q (w 0x29445a816b073d 0x343c48105023e 0x23dc12e87f0814b 0x254c69b81a9125a) (w 0x1c443c488b905c2 0x24ac49386990e62 0x29600680a5119e 0x26444cf83d112d9)))))) (q (q (q (q (q (w 0x9f4357829b0f52 0x3cc16e839881e7 0x95c07e832f065a 0x3ce13e811f0aa6) (w 0x290c42080d914f9 0x57a07ec8db04ae 0x1ff412e808f050a 0xee408f827d01fa)) (q (w 0x2e7207ec8db118a 0x18b417e84f3032a 0x107424380ef02ba 0x81422683e7075a) (w 0x6a43f4846b0102 0x4644578563008a 0xba082c0a50f12 0xba07ec0fd05c2))) (q (q (w 0x47c07e841d1572 0x1e240528119020a 0x4160d4892681fb 0x65449689e31025) (w 0xeb419285d10b52 0x2044d0841d1222 0xb8402281050fe2 0x3f4467892b1172)) (q (w 0x3405284370f12 0x3f60a68382814b 0x3d2082c0ef06f5 0x14f43b980d5076e) (w 0x3e42e2826d0cc6 0x23744c88bab0e96 0x202c12e869912ee 0x21bc46588db0fd2)))) (q (q (q (w 0x189440940f5890e 0x47c1bd4119882e 0x3bc0bd817d01ea 0xb8454d40f580a6) (w 0x3bc07a88cf1256 0x14c2a9878900f6 0x3640ea40f5814a 0x1fa424e880a82bb)) (q (w 0x34dc53d83fa82bf 0x5c40ea81d113b6 0x6ae03d827d00a6 0x6ac23580810965) (w 0x3bc0af811f008a 0x534243878900f6 0x2940bd817d00a6 0x127440941ab81ea))) (q (q (w 0x5ec07a81ab082e 0x22c2052c14d014a 0x2394534878909ba 0x137453440f59192) (w 0x82e05283628357 0x1ec077811500a5 0x239407a80530416 0x137446040a5814a)) (q (w 0x235c493878914d2 0x4dc3f8420b801a 0x384075843a844f 0x95415c8351108e) (w 0x148c0c183ef04a2 0x236c457856311aa 0x15c388873111a2 0x1e2c16a86991322))))) (q (q (q (q (w 0x140c4ab42418962 0xda205ec8c5017a 0x231a124c8bf09f6 0x1fbc077805506be) (w 0x1dd43a881c10922 0x149415c84a101fe 0x61c12483ef07ca 0x29a409e8071017a)) (q (w 0xb54120811f0d0e 0x1a644c8873100ae 0x12c43c589770e96 0x24b4195822680ab) (w 0x254c0c181a9080a 0x233c49588b905c2 0x1e2434c8731029a 0x9743f640bd8416))) (q (q (w 0x5ac4aa81fd0352 0x1a6439880bd00aa 0x534105800b0f12 0x2a02ac0a50aa6) (w 0xd445d740bd814a 0x8141f382b9083a 0x1c4412882550fd2 0x148c16781a9008a)) (q (w 0x22bc2b188d70d32 0x34468886f11b6 0x1563c48055014a 0x8320c3c1ab1189) (w 0x20a4534833101ce 0x22ec43580c3117e 0x47c17082e905da 0x30c0c888288417)))) (q (q (q (w 0x61c20e820b0356 0x1563c480bd00aa 0x22e417089110059 0x1e2402a88cf1256) (w 0x1894405405581ea 0x18943fe41878fd2 0x61c0864191882a 0x1540a6817b02fa)) (q (w 0x189440c420b814a 0x5ec0a6810d0816 0x11fc1398a9c844f 0x74437f83e5108e) (w 0x25dc3a5814d100e 0x1ec077811f0f0a 0x146c048424180a6 0x11fc54e4249903a))) (q (q (w 0x25dc3a5890f07ca 0x1c1c12687cc851b 0x1cc414683330a82 0x114032811f0d32) (w 0x211c51682730386 0x904124840905c2 0x47c3c280fd044e 0x53408681710416)) (q (w 0x14c03d80ef014a 0x1e2405e86990e22 0x43408c800d00aa 0x1540bd80a5029a) (w 0x89e28d8b9c8417 0xc2120c14d02b9 0x127423083bb00b2 0x8140408d5d089a))))))))) (q (q (q (q (q (q (q (q (w 0x4340b8824108d6 0x15410580bd029a 0x1fba018c045014a 0x9243ba88f30382) (w 0x1c403787eb01fe 0x2dcc1f7826700da 0x1e2c136800b11d6 0x12c44c88bab0e96)) (q (w 0x154c470869912ee 0x2940a6810d02e2 0x23b41f088e510e6 0x1540298031001a) (w 0x2643cd88f280b3 0x7543f589db0136 0x1bbc406409982e2 0x2644d0849d075a))) (q (q (w 0x1ec077878500ca 0x23ac4bb8bab06c6 0xf844768059017a 0x3402a80530062) (w 0x12ac60f400d829a 0x110465883ab07ee 0x148c4634031907e 0x5d40f440558b92)) (q (w 0x272c360887080b3 0x1242d58a0b188a 0x1f0c66040998ba6 0xa6c19682ce8137) (w 0x95435f87a30892 0x91434c84b104a2 0x222c462894f04fa 0xd5c4ab40a5926e)))) (q (q (q (w 0x33a05ec937118a 0x82e197832d04aa 0x95403780710465 0x906122874904a2) (w 0x24dc44588c5129e 0x9b607785d084cf 0x112139c0ef06e1 0xa6e1b5828d996a)) (q (w 0x14140f68ac511b9 0xefa16ac4f30a0e 0x22dc42089570dfe 0xc9657285070a0a) (w 0x231c421810b07bd 0x1ca450789ad11ba 0x7b432d824d0d46 0x140428385050b16))) (q (q (w 0x26a1adc4f315ca 0x2102024c049188a 0x4bc2cb881f05a2 0x114192804912ae) (w 0x236c46280ef04fa 0x7b426c4049883a 0x1b74268409b91ba 0xb44405827302e6)) (q (w 0xd72097c8dd0136 0x3bc09783590132 0x107446588af0ac6 0x343c4804906b6) (w 0x1b9c13688428133 0xf7c017412f9052 0x5ce0f6812f0216 0xbc04782850059))))) (q (q (q (q (w 0x264308817305a2 0x1e24006841d0092 0x29433980bc8093 0xf2204cc90d11b6) (w 0xcc41b282cf012e 0x1f7a052c8291182 0x9fc0cb40bd84ba 0x1d24423813b02e7)) (q (w 0xb54004809b1372 0x232c457856301de 0xb1a04dc4d510de 0x26c017819781de) (w 0x1242a98099083a 0x126006859d0f12 0x321401581bb191d 0x10040eb86c918d6))) (q (q (w 0x150c1488c7d096e 0x31c1eb402b86de 0x2662a187e10926 0x11c4167862303d9) (w 0x235c2b186a50fd2 0x26e204dc00d1196 0xb3a063c8290216 0x99c0f680c705c2)) (q (w 0x31c16380c2818f 0xd54101809b04ce 0x1e2420e80070132 0x130a04dc00d0092) (w 0x1c244ff8a2d086a 0x22d40b581fd0e4e 0x80c466847f0136 0x1e2420e80070132)))) (q (q (q (w 0x321a024c00d0092 0xa6c04dcae513ae 0x3402480c7880e 0x26c40f689ac8093) (w 0x135427985070a0a 0x203412e87ea8377 0x45c038845a83af 0x107407789b90e92)) (q (w 0x21cc2a983631162 0x7f647088f11192 0x1241b142678092 0x33643aa887484db) (w 0x1264117804510c2 0x107410188cd08fe 0x22c404c835509ba 0x34133854304da))) (q (q (w 0xa3443a42038092 0x101c042809b151a 0x12600680490406 0xae2a181ef0055) (w 0x5c40a683170295 0x80e04b880a83df 0x25a0a4c2790291 0x2a6c3f440978a0e)) (q (w 0x80a133c07b03a2 0x1ec077826702f6 0xfd4283878900a6 0x534024817d001a) (w 0x25c0478a9a8407 0x1ec07782670406 0xfd40be80530f12 0x25e0068049029a)))))) (q (q (q (q (q (w 0x1ae41d68c3d1459 0x150c0e8895b045e 0x11fc029800700f6 0x31840f7802b07ae) (w 0x1241fa8507144e 0x24404b800d029a 0x31840b8802b0132 0x1241fa850703de)) (q (w 0x26604b800d029a 0x262c08084931615 0xfd428380970132 0x25e024800d029a) (w 0x1e4181409986c6 0x2db41ce410188fe 0x26403d80ef04fa 0x288404b80531192))) (q (q (w 0x327a04cc00d0092 0xf5c23f822f075a 0x3184029802b000e 0x264513854303de) (w 0x12404b83050a0e 0x21d4112800d029a 0x318404c8025144e 0x12404b83050a0e)) (q (w 0x301a015c00d029a 0x236c462884104fa 0x25e10581828093 0x2d4c20e847f0605) (w 0x7ec1884099907e 0xcc41c684a883a3 0x80e47d87270216 0x330400883c11469)))) (q (q (q (w 0x14444d48375144e 0x58a008c085025a 0x25640e5416381d6 0x94412a86af0dda) (w 0x82e4bb8bab035a 0x1a442f0864d1501 0x2a3c1d542258d26 0x2364540877f0c9a)) (q (w 0x282c299822517f2 0x1d240a389b8844b 0x3ac07280fe828f 0x32f468f40ff828e) (w 0x9b6282870d0ef2 0x7bc146cc0b15c9 0xa6e1948d1e8523 0xac00685050519))) (q (q (w 0x3441f8410851b 0x14a2146c28d0056 0x1b9c1c880870406 0xb3c35e85630792) (w 0xb1e3c4800d12ee 0x232a146c28d03da 0x1d244dc886f02e6 0x5ce09d8a9b108e)) (q (w 0xb4416ac08f050a 0x3426a828d005e 0x158c004428d8f12 0x1a6435f8049062f) (w 0xc9600685050f12 0x9041aac4fb0fbd 0x2940e98825106e 0x16f419284270662))))) (q (q (q (q (w 0xb1c19588110d26 0x1e2414688fb0f32 0xb52052c00d0a0a 0x9b4052802f0326) (w 0xac3c4800d09aa 0x60c33d88c6814b 0x5ca163c1ed0092 0xbc20482e109ba)) (q (w 0x2941078369058e 0x23ec34c87270d7e 0xac00684d5051a 0xd7c1c840a58f12) (w 0x8fc09341739052 0x3302146c46d0756 0x2af4349868517f2 0xa341d285df044a))) (q (q (w 0x14140998b170a66 0x80c2948390844b 0x158c1e486e70332 0x82461d81ed059e) (w 0x25dc35e8c0b15ca 0xac0a68375044a 0xb1e00680a50f12 0x82416382d109a5)) (q (w 0x1e241ba82251816 0x53400680a50056 0x141418b88da844b 0xb2163c789001a) (w 0x1b9c41e81a906aa 0x23ec39381730406 0x9120b9c9770d7a 0x24dc445836506f2)))) (q (q (q (w 0xf2449482e104ba 0x5cc061851502d6 0x5ae1128789058e 0x3840e58001050d) (w 0x95435786ed0e06 0x60c1a687e50686 0x22bc2b188dd0a46 0x154c468886f11b6)) (q (w 0x83c4ad86b9014a 0x1e2411288fb0e4e 0x2dc106400182d6 0x22ec43580a5853a) (w 0x42c1018c071476 0xb3c4b486e703ce 0x1afc4bb86bd03da 0x65c20e41738d32))) (q (q (w 0x40b980c30812 0x23ec393820f06d2 0x1e24015822502d6 0x5ae142839c8003) (w 0x23cc4e7882d05a2 0x340dd827d0132 0x1f1445888f11192 0x1afc4bb8bab11f6)) (q (w 0x2663c4802b0d32 0x177c2998abd19e5 0x4b4099828d162e 0x6643f5412d8a0a) (w 0x42c5748761101a 0xa1452d87ea841f 0x83c41682d1032a 0x302c1048ae51876))))))) (q (q (q (q (q (q (w 0x53404c8375025a 0x22c447088c9001a 0x43c489770d7a 0x5ac45840998056) (w 0x83c0c9882c825b 0x7f600081fc82d7 0x42c574829503ad 0x8260ca824883af)) (q (w 0x1fac0368ba10839 0x23240eb882d0412 0x1db420e41d79162 0x2324416810b0413) (w 0x13bc0e086b0841f 0x26e40a381070eea 0x23cc107850709ba 0x26447681fd03ae))) (q (q (w 0x25dc25886bd0f16 0x232447588e11162 0x342a9800110e6 0x1b9a000c7890056) (w 0x80c01683c901b2 0x1074163802f01de 0x2db204cc7890002 0x21409c819f07fa)) (q (w 0x29345e989fa83af 0x4420e808f050a 0x29c1688a270a16 0xca40ee853303ae) (w 0xac00685050536 0x534000809906ea 0x20418c40118f12 0x338c5d28534814f)))) (q (q (q (w 0x36451384d30776 0x4440e80a703ae 0x141404c829b06ea 0x2143c4802b029a) (w 0x52008c00d0002 0x1efc36e880b0d9e 0x19a413980ef05a2 0x18cc20e81ed068a)) (q (w 0x236c2b188dd09b2 0x4401784d510de 0xe1200ac789001a 0x23c14282c913e2) (w 0xeb40858b828133 0xff420e8447025e 0x11a40f6809916da 0x44017801504fa))) (q (q (w 0x2663c48001001a 0x1c244ab84451041 0x23c14282c90ba2 0x5413e809905a2) (w 0x440008469005e 0x5cc45f40158f12 0xac00888af0186 0x1e24286408f8f12)) (q (w 0xb8420440998022 0x26401680a79252 0x5420e808f01de 0x5601580110f12) (w 0x27bc0d7808b14d5 0x75c0c98a2709a6 0xdd457281dd0a6e 0x22e04284691816))))) (q (q (q (q (w 0xaca04cc1ed059d 0x6c097c0390176 0x1d244dc806b108e 0x234443788d7069a) (w 0x29c01680ef086e 0x22c047841d01de 0x340a68011002a 0x4600087890056)) (q (w 0x1af406c8a3b1059 0x10744bb812d01de 0x22c4464827d0002 0x14d200ac7890022) (w 0xa6c3a481d900ca 0x23e458841d01de 0x21d45b0853917b9 0x30a42838a2707ce))) (q (q (w 0x1af40328107041e 0x1d244dc80450f1a 0x22c47686d912ee 0x1074077808f11e6) (w 0x4447588b1002a 0x340a68001010a 0x202a000c7890056 0x99c54d8011810e)) (q (w 0x5c4136807b014e 0x3bc0a6817d02f6 0xa443c4807b00a6 0xac000817104da) (w 0xc2c3c24015801a 0x10640e585a70036 0x109435784ff0dda 0x1ae417184a10ed2)))) (q (q (q (w 0x1cbc135878d1ab6 0xcdc19c895b108e 0x4ec31986d90b7e 0x23cc47681b904fa) (w 0x232447888eb060a 0xa4400a887311ce 0x13542a9814d04da 0x3bc0b8802b001a)) (q (w 0x1e24000807b00a6 0x207408089f6802b 0x4600887e88117 0x1ffc3f983330415) (w 0x244029880700a2 0x694516801104ea 0x4cc4ad88470d72 0x5ec0be80ef0aa6))) (q (q (w 0x141c0f7808b014e 0x1ec00a814d021a 0x34000817100a6 0x752008c02b0f12) (w 0x23e0b880d9173a 0x53408685070022 0x460068001002a 0xeb423f8c27193d)) (q (w 0x1e345d587710606 0x23cc47686d912ee 0x7bc045801111d6 0x1ec00a810d0a0e) (w 0x1e24000817100a6 0x60a6800d0056 0x17a006c3310691 0x6416c85a30572)))))) (q (q (q (q (q (w 0x1f542118a690d0e 0x1f3402240118b46 0x42c6a384ee802b 0x11fc309405f820e) (w 0x22e3c488c480f7 0x47c0ad89210d5d 0x148c17080968123 0x24bc44088bd04fa)) (q (w 0x1ae447d8727127a 0xdbc462409792b6 0x56c357410186ae 0x4ce3198988825b) (w 0x6be0fd85c70b49 0xc1c2d285af05b1 0x1adc3ca87b1019a 0x256c3d2832d065e))) (q (q (w 0x47c39f892a8373 0xa0413c820d020e 0x24dc520861b08fe 0x7664ad87a51116) (w 0x7760fd82210b49 0x7ac0f7c1e106cd 0x14ec167807d0372 0x12416883c883d7)) (q (w 0x1afc3c581eb0f12 0x12ec4a486990962 0x250444589370bda 0x1264ab88db0002) (w 0x1ff420e80df03d1 0xe3c3578195103e 0x17f422885790a6e 0x146c34985bd0bfe)))) (q (q (q (w 0xcb419783791082 0x222c49b832b0662 0x112404541fd91b6 0x236c49b81fd12d2) (w 0x25dc35e88fb0f32 0x22e2ce86990d7e 0x97428d819500fd 0x29c419587fd1082)) (q (w 0x236c04582cf0352 0x35203fc8fb0e4e 0x58416c8019007a 0xa0418483071372) (w 0x1adc0d987b1019a 0x25dc35e832d065e 0x24aa045c95b0f4a 0xc3425a83e700be))) (q (q (w 0xa0430b84a5041a 0x1ec440f80cd0552 0xa943fe8c9104ba 0x22c4b481d904ae) (w 0x255c44589371432 0x25dc3a588fb0e4e 0x14ec4ad87a515c2 0x1f412a808a80bf)) (q (w 0x252429d805f059e 0x253c258878b00fe 0x250446d89570092 0x12600089371116) (w 0x17e41c82d1102d 0x1cc06a806702c1 0x9640f480db01ae 0x26da039c1b30d5e))))) (q (q (q (q (w 0xbbc03e80730afa 0xcb419782d11042 0x24e446e85ed03da 0x1af447d8727111e) (w 0xec413407f92ee 0xb444218671001a 0xba417782ed1042 0x1af403f82cf12d2)) (q (w 0x24e446e814d12ee 0x35e1428d368117 0x167425d808b1285 0x2db2045c0490002) (w 0xb440368913107e 0x11a42fa8b6c80db 0x1fa403688cb01b7 0x7664bb86bd04ba))) (q (q (w 0x27b4191804f0425 0xa1423b825914b6 0xcf41b788af1926 0x1a642f6814d1056) (w 0x256c57089770d7a 0x874405886f11a2 0x211a027c8f900fa 0x324c142834b053e)) (q (w 0x13c09d836f115e 0x23444ad8ae11592 0x8742ed88d310de 0x1140ec88f900fa) (w 0xb3c3c48562809f 0x40458049009e 0x4ee1b78808809f 0x1f7c03680db1061)))) (q (q (q (w 0x4ec036c2d104ba 0x11400089770d7a 0x36e19882e105de 0x2004039857d03dd) (w 0x20ec41c8825106e 0x7661b780c28277 0x1c9c2f680d70276 0x1ae44bb86bd11f6)) (q (w 0x1af4036807d12b6 0xcbc06d804512ee 0x22c0248331065a 0x1b9a036c04f0002) (w 0x22ec0d940db86de 0x6414080d506de 0x301c0d182170076 0x36c0068a3b0722))) (q (q (w 0x1a6435f89770d7a 0x1c9c0c18969008a 0xb3c17682e911f6 0x4ee0ec804481b7) (w 0x13c036818301b6 0x13e02488fb0e4e 0xdb2036c47f0e7d 0x210c0858c070502)) (q (w 0xbbc176882105a2 0x1afc03f82cf05d2 0x13c46e89430d32 0x13e02480010116) (w 0x149c3008223072d 0x15d417482ed06f2 0x23ec3cc88a100ff 0x13c46b886f11a2)))))))) (q (q (q (q (q (w 0x167400088d30092 0x23e412b84f08117 0x34aa06dc2cf12d2 0xbb41bc85270b86) (w 0x23ec3cc82e105d2 0x76606d886f11a2 0x1bcc46780a10391 0x18d43f486e51666)) (q (w 0x6a412882550c62 0x840ec807d14be 0x23542ed8a970cde 0x235c06d832b0116) (w 0x124468886f11a6 0x2eac47d87b5009e 0x44ad8ae112ee 0x201403f88168117))) (q (q (w 0x11cc177881b102a 0x146c2e740a18b3a 0x20a20e4c839102e 0x15f403941d98f12) (w 0x199c44289331036 0x146c34886310256 0x1c9c06b81c903b2 0x25dc35e88fb0f6a)) (q (w 0xcc4195895b0d72 0x4ae03e832f065a 0x72640881a90179 0x4ac0e4851b0011) (w 0x23ec3cc83310142 0x341e783908143 0x96a095c9770d7a 0x65451185370b7a)))) (q (q (q (w 0x1f7409589d10a36 0x205c2ba825704a2 0x23ec3cc881b102a 0x76617682ef05d2) (w 0x2f641e82570179 0xec00c82810205 0xe4460381a3042e 0x25dc35e800d1476)) (q (w 0x7620f4c6990d7e 0x284167896908e6 0x402780490b3a 0x1a6c34a40a18116) (w 0x2744293851b0b7a 0x32520ecc81b102e 0x1b943a981ef8042 0x20dc29d8a9703fb))) (q (q (w 0x2044525883b104a 0xbb4170895b15c2 0x36408f81588417 0x26f20acc92304ba) (w 0x15c449380d9001e 0x3c2ba8600801f 0x9b4228841d02b2 0x7641058193071e)) (q (w 0x23ec3cc82ef06f2 0xcc419589770d7a 0x15720ecc32f065a 0x2a5c29d86e503de) (w 0x209441b857504aa 0x7be4088a4b1076 0x1ca02dc19500b5 0x206c02d87f904a6))))) (q (q (q (q (w 0x1fd2105c8851266 0x82c0d488a100b6 0x23ec39380d703de 0x2b8435c89770d7a) (w 0xcb4198832b12b6 0x16e0ec807d065e 0x564450800f0839 0x64c1c7826d08a2)) (q (w 0xcc40ec805b0392 0x7f2007c9770d7a 0x205c29d8a9703ba 0x206440d8815100a) (w 0x70c54b892e80b7 0x1141258261041a 0x68c0fc80650502 0x341c88c0703d2))) (q (q (w 0x1af40a680bd0216 0x1afc4ad8ae112ee 0xb3c17682e90d32 0x16c09d8969049a) (w 0x60c17482ef05da 0x28400782cf12d2 0x1c9c02780490116 0x1e2c4ad8ae111f6)) (q (w 0xbea007c0010962 0x250c47d879900fe 0x16744a8888f1272 0x16c0c1837280b7) (w 0x447d87270092 0x34aa02dc04f001e 0x223c49c82e105da 0x2374197832d0042)))) (w 0xff 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1117019714067316767),(1,1805962143481282566),(2,8634112168222302503083),(3,4766908536861892264854642502131735),(4,9335043359739870642208),(5,129208120197234),(6,292766414190927901),(7,5132063706018660254682204954951711),(8,492786358927632714470458225365623534518303),(10,96768164479019),(11,16774169215397944863062376462620882819485213667861741105799185),(17,121509457936414),(18,8670956108524597166144),(19,13892722831),(20,1491030),(21,9150643533478849101855),(22,19647221536770239666315286),(23,12214755382),(24,626472622171607635956560248947),(25,12885426230),(26,8855301913037278863424),(27,136905372696736),(31,58830448975883),(34,174),(35,8855058725804159402039),(36,5030513006900325796270197740666911),(37,1121525515335147634),(38,9335137998015014060238),(39,5030634326839851907238620110782495),(40,8855301933380123099169),(41,704545),(42,76169041795535761282826272),(43,10551947481160811274251),(44,7890565455356656166736593024065546),(45,5030619471559380482675321321291807),(46,284745856257174233466464870422),(47,1085493960878817304),(48,8892258490609593229343),(49,16174686353),(52,69520318695538267999698986),(53,2312355644552888195229675807752209),(54,139102919016531),(57,239478553851040278873812141849638152972599504138395673),(58,41875103907943641952497364479131246614),(59,1058472370161983627),(60,343),(61,7505387885717887552917912582316059),(62,35737886392352),(63,5111627771295999948207623690985511),(65,103367400792108542871592982),(66,14698537099),(67,14698094737),(68,6862891440529069260833),(70,86446239720617418101612566),(71,8117499743118789156897),(72,4421711386238358975924283461820422),(73,100066162573335),(75,4868347812305061599175295669592096),(76,76169411023201239434723360),(77,1040453024655990986),(81,114859537981668596111482906),(82,1193225991038563485151610531389329626622017559),(83,41875712499088503712552542970529128503),(84,9298023791149957742625),(85,139104395567159),(86,65892287042749350055206967),(87,544756488992145071750031548561),(88,8855491060922825105507),(89,247603725516224686323537100806),(96,517967839459205205),(97,12215099446),(98,562985691509096480),(99,129208120205519),(100,103366958025214777568649291),(101,11806208973589176360985),(102,921139219441970303187357696050),(103,51509653890049997393332488773183012898),(104,156546505979493699787812038967310193704977),(105,86445796845594383002886170),(106,1823976541990764550),(108,13892821145),(109,626472620141916264023789617184),(112,93702598165047054264844328),(121,11601224276475768768470177866736542921750614166983051638464529),(122,8043645209524696252447),(123,1139547608681250930),(124,37783175096029308653264927),(125,85214298890262),(126,1080969471201648671),(127,1012658830597341971164761939978),(128,41209617600534312941504290731330068512),(129,32038157726939636452900870),(130,284752505570556553610389610522),(134,864778000343646241),(136,1121528814205796553),(138,63228026216470),(140,65893541430376653316694040),(145,222846737750257574251306500102),(146,16643981342),(147,15503794342),(148,2609434928912873720838703623447606579534487558),(149,17614299346060539164616153832834195485),(150,2028387053007461865898507810070534),(151,23575935203518019092471814),(152,70730646814484620961644594),(153,563016481593237607),(154,1837523629186318408),(155,139100838666385),(156,66499000662538279307149450),(157,1286198),(158,355801964828901393),(159,891425031574052344718489354278),(160,326701980344701923074022205257883479891978),(161,1751918947952836614),(162,1769933346462318598),(163,123615579906890551083130902),(164,511805451490984387251182630103880235900962),(165,8892195421527541555231),(170,120407060594763),(173,14351832620417824284678),(174,7637816824516165369889),(175,932347381339586576),(176,1288047087694594062),(177,10551785325735635435527),(178,1288046537603203086),(179,1044962122311278798),(180,2194618929131117547133707317349356692469336431889643290630),(181,47523795470617580554399034822264881183),(182,47524667728132812164930309793295630367),(183,8633940996796946661425),(185,343045835818858516170757163707748814422047),(186,14351814606019314769930),(188,932350686586437665),(191,105563586183201),(192,34456525915544701768908806),(193,11806461178467179749408),(194,9335174030111171895410),(195,837755846246203408),(199,767579045237236939775961128998),(200,74960485077486374140256272),(203,36573216069577773060194335),(205,2535600816101810032318700593831970),(206,276899572657911084732245871725231149004965029429477410),(212,508942495779119121),(213,6862598655425328185375),(214,35738154893360),(215,13356005718149585920045),(217,14905419600110310195234),(218,1540278906819698713),(219,7084369463005371957271),(220,33067857354168633469377840186987115144480955891746),(221,940901231088961414861178167360),(222,76171182131347190535807111),(223,9335174029561348718773),(224,194621209362531),(229,1324114368224616454),(230,136904701427881),(231,1058466322915647630),(232,11585037196439035723821),(233,13577312604387052888081),(234,864778000075456545),(235,4462672393109570042368217339625616),(237,563012631691485213),(238,13355924648405873598509),(239,132505849290905),(244,284758247968199719800367472669),(245,33067857354168633469377841093755266830647962124320),(246,1135012671697158205),(248,37783175023969513712836634),(250,6862900449927347257377),(251,8486367044206531452959),(255,1193230081073897613502191620003070664092303370),(256,563012083009683516),(257,2398342472198974070813),(258,113813010899089),(259,517972787932479526),(260,10552375309931271938074),(262,145657469609199642671983077534381105168402),(263,708159737773470411592571289631),(264,594281949503914148650256588912),(266,1080981022584717456),(269,1693419988130259017),(271,16711917725),(275,1139524515916914833),(276,2332724719933924086383570313297926),(277,1612415116274950179),(278,4612203994514123972650),(279,47834259308566),(280,1121528813870252205),(281,1115125743146102711470055765401584230054576134),(282,1139547609687761010),(283,421969577030705656456758333513648002187274),(284,5111783776524040086857079819853846),(286,71335294263840300300902575),(288,18777373877036475300431007980816949270),(289,797233351043711040),(290,2028436574538595664740951072702495),(291,136903157612701),(300,277328793864097631546246447120),(302,16979796113),(305,40047212626786383767648961849900335248),(308,136905372688544),(310,1139539363283337331),(311,37782326473739374294351901),(321,11289668611578937106450),(322,83566574952471),(324,86445058993852977741291542),(325,3357573164031870754841),(327,792357794553666578273781809182),(329,30226244908204568443682832),(331,5839142934),(332,15053052125886106181711),(336,5111707018196975146580953457221654),(337,9298276037809067155484),(339,120960171901081),(341,9335174026812368273522),(342,3691708065215589379378009461702673),(344,10551893412126692392977),(345,23575307942155871548686342),(346,1139547611096924190),(347,113812742193227),(349,950361788171845811),(354,1139527816330846322),(357,711652312128872478),(359,35738154893344),(360,16174522521),(361,7084387426824400338976),(365,170161124192880507379636556270046649131042),(370,544998782669348889),(373,563013732679901244),(376,170161124172583240076370522944585802842146),(377,1085496717980836020),(378,614054529363309102598229131288),(379,2434136759790973803798492227059736),(380,129208120082546),(381,9298240003512141242424),(382,981886983817388059),(383,1139547611097522381),(384,3189129079498501617188107814150684140422447110),(385,1540278906819895327),(386,7084387480707046834209),(391,589433529093262897542433812401564720250903),(393,1414163272303001611),(397,136905372205213),(398,1121528813803233487),(399,20771621605576233774097302412956287008),(400,132505916383377),(403,76473745082632193295441945),(410,11585073224685896048666),(419,792354167776081625900378226718),(422,18943791099827918869356493720864964640),(423,13577366650333239771216),(424,2312442301262406305528384630046738),(425,7627097208897392872371151748735037),(427,309519770349819128640803627040),(428,792358098593123057195991621664),(431,435603471524715599211280391606161260142607),(432,475425196851330895593882255386),(437,8670960626971927199878),(443,6774919088358833793343727323439168),(445,34759015656392787813941270),(446,3813583975953095399874167421898407295639011343),(448,13355924648407215857675),(449,1080969474289303585),(450,1441187618913452064),(451,64475265903537215234865257122017591328),(452,1441187618644951072),(453,16711778457),(454,18136064266755552825303066),(457,4766908538978287230469930816168050),(458,39881586242154793436902133908132724768),(461,262473514573395310948597170186),(464,18438295717155610491609113),(465,132506722099376),(467,104576326557677776622018591),(478,9298140883638609731611),(481,2028471242300489109506482273075206),(482,1058472916629209118),(483,74960116142554318387806238),(486,1657386792527667271),(492,442401),(493,463918595677175822),(494,111829918476949987696984103),(495,299616248522722925113529073690),(496,8043645209524696244251),(497,7084198304778652606528),(500,86442144147048117584379915),(505,1085487367500546072),(506,986393882114883617),(508,517970588104056911),(513,435581536260639390488881671462789463490566),(518,7084387457061372788762),(519,9298244509316563935374),(521,16174932113),(522,9150449838560012861473),(523,8043645194136902647841),(526,1523798),(527,63145956778113885530151118148204986424),(528,517972787932028935),(530,93695994163116321102151711),(533,539799892430474062016878739487),(534,4611978784842451255321),(536,5801363423756776280258862247706711),(537,886437612163876186140134916160),(542,30829084315358019092299782),(543,1504246261309063182),(544,1139543212648005808),(545,916141522391061676920597569591),(548,6368961373795884011951493940174897),(551,52178486666293329288804682820804288534),(554,277331515939561726011110653986),(555,7505070978810781734718419558088734),(558,67959316865511071794822338479277752352),(561,711652313672458273),(562,132505111232672),(563,626470506329994801637519245342),(566,132505379897520),(567,9187564043225038971025),(568,14228791441),(570,28685426404672245099366482017543588042626079916063),(572,56630687948822),(577,34759975013187610776698911),(583,12470404365078758055954),(585,120410819158130),(586,134697892724818),(590,13892788369),(591,623987673119901099172679073857),(595,5801393134317497750423480742182943),(598,132506722214088),(599,8892312533805926981663),(600,3408064),(606,20771621605576233774097302412889178144),(607,623996739915974212867479306270),(608,188022327394326),(609,1540278906820018198),(611,39881586432819927529369380045145423904),(612,9298240006267967611082),(619,34458297014635613919461382),(622,102258272624663),(623,460562359671187540424050270239),(624,1558296054712582170),(625,1558295504352788506),(626,25234964581),(635,614074480144533911495885987898),(644,1139531116543705242),(647,940939013525403965817992208413),(649,8633941003393546067999),(656,1135026966354985116),(657,544971292731113504),(658,12765628834750780792858),(659,13577348635934797389872),(661,8043492070646436339745),(663,103371201177208933120139334),(671,194621209395299),(673,129208120270962),(674,15705358563),(675,15436898419),(676,15705333875),(685,96718677800186443045756969),(689,9150449853955188408377),(690,72542633438249964670287902),(692,9150449837458353037343),(696,8855419042361449373723),(711,103371644061172647355605014),(713,111829881547431942942285874),(714,517946396431958042),(715,37781108803955435071840278),(719,28723617905),(728,8043645190834743615543),(730,1058470171474796714),(732,129207784546474),(733,9187537018878160076914),(740,562985691509030944),(742,277331515939561726010775109666),(743,9335043359739870445593),(744,309519768837001462063827255318),(747,9150670557278186627245),(749,8634112156672665083962),(755,864778000343957537),(756,9298244509318241452204),(759,8670956115675248304282),(765,1657386792527921232),(766,1657386792527921200),(768,1657386792259289136),(769,916146359718113031114648567858),(782,1010267275345448851108805279782),(785,120410483171473),(786,10537345169),(788,16711393425),(797,94905288935630121780789279),(799,579425458704447166655320440862),(800,113652751979878864227467348),(802,139104933027954),(804,136905640812658),(808,702645109115854879),(811,16711819471),(812,30225285546889652440727562),(819,1693419988130267192),(831,1711436585663037500),(839,136905372786861),(844,432),(847,4612194960923368349713),(848,896306371617738378730550288463),(852,1035941727305842822),(855,14315123789751604543522),(859,15089887040847405711394),(860,3449143),(862,3514655),(863,3547451),(865,139102986346675),(870,7627097171416228316220263823319101),(874,139100838666357),(875,136903090479249),(876,28455182449),(881,16712081617),(882,14499591230488700059682),(883,9150404801458388541468),(884,14794739135668052885538),(888,30225396254380090508771338),(893,614090802119094960408179769374),(899,32989308600346),(900,3383607),(901,159),(902,139104395944096),(903,11806208971389213605905),(904,3547447),(907,3383611),(908,3416379),(909,139104395829436),(913,1540347077950365775),(914,7600923336368410181665),(917,916146359718113023418067058738),(921,3285347),(922,9150670557827942686920),(926,76473745650166570851860680),(927,139102919475354),(929,1139531116141191283),(930,50583642456090),(931,3514703),(932,17594266599438),(933,3514715),(935,3318099),(937,13208413754460270772294),(940,132505044336782),(941,1139547610761887858),(944,10551893412126692425745),(950,10551929453568162258970),(952,47833453879327),(955,193),(964,183),(965,3416427),(966,3481963),(975,8043618185727237677083),(976,9298275992726473170974),(977,3416435),(978,3449203),(983,517946946456313882),(987,11437526317883373985814),(989,8670879544034477555811),(992,864778000343892001),(993,9335137998015349252265),(995,9187527987483609186358),(1000,72542633438249964938723358),(1001,16980582621),(1002,12765561280205473407007),(1005,623996742093032377856596467912),(1008,1017933926604423282),(1010,11806479223652350337056),(1021,1139547610090717298),(1027,7600923336367873310753),(1038,1139542662825287794),(1047,9298276030116244635762),(1049,100059249369111),(1059,30790016974870),(1075,139104932724896),(1084,711652309847171095),(1085,98967590625448),(1087,9150566947541339070491),(1092,11806479192865622130720),(1099,1139547609016713330),(1101,14832697501),(1103,11806208973589042167833),(1104,66528037625912),(1107,7084369466306188484638),(1115,1085494517279613073),(1121,7084261378817767251998),(1135,9335169523761758765171),(1148,9150422813657874776121),(1149,413),(1157,8043708259925788049435),(1163,109412029908202684592807978),(1165,8121122872),(1166,9150449851754554531870),(1167,70730204092622452745166912),(1183,9298023770806375309376),(1193,96718677800160054364004384),(1197,420),(1198,196819561537571),(1204,35738154827808),(1208,416),(1209,1693419988130340967),(1210,8486484160886587252763),(1211,428),(1212,13651153631026661179442),(1216,594245071879327059109264850984),(1217,3481959),(1220,66528239034471),(1222,508942496047562769),(1224,3547423),(1225,37783396497502685851615297),(1229,539804123892523433964757057568),(1230,76472675576862014193336434),(1232,113812742217870),(1233,282280554095039643588122443794),(1234,11437526296992653131814),(1236,1139531664151781490),(1237,1540287703248683087),(1240,995401079087382592),(1242,120960977207450),(1243,8121024568),(1244,17594266632214),(1245,1139543212648317130),(1246,517964540790104090),(1249,14020088508102268911676),(1254,563012083009732650),(1255,11585118260681968443421),(1257,2580767),(1261,139102113759385),(1262,16980353224),(1264,1139531116141191322),(1266,139103993348269),(1267,954878032853188672),(1268,187),(1270,8782716688776668839248514517295126),(1271,15168348274),(1277,188030649032726),(1280,6368939089060312379133258705018920),(1282,777474102996887604790609461278),(1286,108207347069405839422177310),(1287,3416445),(1288,1630361895557537869),(1289,6715335502891617730614),(1291,1139547610090455154),(1292,1612345298024603689),(1294,7342801794834034060705374474338346),(1296,129207314784371),(1302,11437373169657520111647),(1303,68727597850680),(1307,1058472919851171954),(1312,63779392733266),(1313,292766414593589277),(1316,1139547610493157490),(1320,32989308665882),(1322,8633787858466026315806),(1323,11806208974138932191257),(1324,132505111175335),(1326,8486340030308973068315),(1327,931005871798895159290219675704),(1329,626472622171607639805522198643),(1330,3481969),(1331,12214255646),(1332,409860003831472150),(1336,11806208973589243494429),(1338,292766964819165209),(1339,5111783787106199810167835981381839),(1340,562985691509047338),(1343,517973337956999210),(1345,111829881506892948957519927),(1346,16174686377),(1347,70730646787462470421659686),(1348,9335174030110903369933),(1349,563012083009781840),(1353,132505379938511),(1354,1121528813870399654),(1355,108203325485551235583762470),(1356,579425458704555253046377447483),(1361,1139543212648317098),(1362,1035941176878358592),(1364,12618090908207934595091),(1365,1711498158918238268),(1369,103908211294240),(1370,98967926169768),(1374,139104060407989),(1378,563016481593065532),(1381,9298086821201158496334),(1386,93700311349817185785012246),(1390,12886204480),(1392,3449191),(1401,12885426206),(1406,2040012),(1407,708177872841491411418101317646),(1408,76471642491624498616574016),(1411,8634112159971199967296),(1423,14765596832),(1428,9335151511563212128460),(1433,139104597270716),(1436,37783396492972694656450592),(1438,10551929440923711389721),(1444,139104597409992),(1448,139104597278893),(1450,9298140900131283918875),(1453,76171514199766513923891408),(1454,1121523315976560841),(1456,13356005721448725102666),(1457,1121528813870252208),(1461,127558852821198),(1462,1671321),(1465,856725237389638869256136818714),(1468,1139539913509298381),(1477,1504317179809054790),(1481,1139543207480066078),(1484,136905372819687),(1488,10551929453568162258958),(1493,3514711),(1495,11437373169657520209951),(1497,1035942277397692616),(1503,37783396502000237560561704),(1512,127008761233513),(1525,123617277192009961460531234),(1534,12322888959833724805134),(1547,130306826453197),(1549,1058466322848276625),(1552,8486430102296889712670),(1554,13758603409),(1559,9335174027361318961352),(1562,1058466322848104590),(1565,132505916833952),(1569,9298194954321929101383),(1585,126457797533898),(1586,1085496717980950733),(1587,1630361895557636173),(1591,139104396075209),(1601,13651113095330338922551),(1608,123616834470152191827386402),(1609,13208413748962376736809),(1613,1121523315976298665),(1617,9298244509318241714379),(1618,1117007070220255384),(1621,139104396075212),(1622,86441553801713007995387935),(1624,1139543212648112304),(1642,11437499272096421175334),(1643,8043618171438351753274),(1650,139104932716704),(1657,864790096045736000),(1674,1139544862318485692),(1676,124806650757288),(1685,247604330274300416515931127814),(1691,11437499272096421175318),(1692,1139531116342124698),(1693,981870484633411611),(1698,94911671576630870917136428),(1702,8486213926217247629345),(1707,2312442299146564760276648040136722),(1720,1121530463808970936),(1722,76473561092630749182853276),(1727,139104597401805)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22e50885c10bf5 0x1d4c54b807f05f5 0x2b844a1894b0a76 0x34aa03fc95112b6) (w 0x60c17482ed04a2 0x8403f82cf12d2 0x252c29d8a970ea6 0x24e4447895100b6)) (q (w 0x1c9c570800f1286 0x12400088fb12b6 0x85c039400f809e 0x25dc35e811f062a) (w 0x79c19986990d7e 0x1c9c44f88890b92 0x93c039404991f6 0x24ac28383210ffa))) (q (q (w 0xb4440f889f0092 0x22240f381e91082 0x24dc44588db0b92 0x1af447d87270bda) (w 0x13dc007404992ee 0xbb427e8454809f 0xb3c4b48ac50cfe 0x13c16881ed1056)) (q (w 0x1f142f6867310de 0x167402487e50c66 0x13e00788fb0e4e 0x18242e6857312b9) (w 0x16f4110842300be 0x9340f381e905de 0x17244448ac50cfe 0x18cc3f2804f0666)))) (q (q (q (w 0x1c9c3e28ae10092 0x3c00088fb12b6 0x1ca024c59d0bda 0xbd2027c1e705ce) (w 0x210415e810b066a 0x13c40f82d102e6 0x1c9c35f878b03ba 0x12c416781e70d7a)) (q (w 0x25dc47d853b0d32 0x236c4a483330b92 0x449b888b1282 0x1242f6800f0ce6) (w 0x19fc2e386e8809f 0xb4414181ed0e0a 0x19cc47c82e105da 0x2fc517886f11a2))) (q (q (w 0x1f143d287e50c36 0x23ec4ad8a410e4e 0x16e31988d50bb6 0x107410d80c10269) (w 0x201440b853b0d6e 0x1ce47d87b51032 0x5ca03fc8830b99 0x1cc03f82d10f12)) (q (w 0x19fc2a784230442 0x1f140f382e905de 0x23ec2e482cf158a 0xccc31985ed0ce6) (w 0x4024804f00b6 0x16740804049801e 0x13e46d8045126e 0x4d42bb83cd0ab9))))) (q (q (q (q (w 0xbac22e8c670c6e 0x25242df853b0402 0x260c3c681e7009e 0x1b642e482cf14ca) (w 0x250446d894f0666 0x235a027c9371116 0x16e31988d31312 0x19cc0f4813b0545)) (q (w 0x13c19982cf05c2 0x12844c040738b92 0x24f429d8a410436 0x108c11080730b7e) (w 0x1f140f382e90cfe 0x17241678ac50f6a 0x16c199863311f6 0x3c0008049009e))) (q (q (w 0x2a8c11d8440801f 0x20b412f8b008093 0x41c1f0810b0062 0x7e4024832b0e0e) (w 0x151c5318aa30bae 0xc6000800f1192 0xf82024c7891531 0x1a4a027c10709de)) (q (w 0x1414027405b9362 0x9e4106404f87c2 0x1ce4dc8a51016e 0xf84027807b0e7d) (w 0x144446f407b820e 0xf840858509105a 0x238203fc8c9020e 0x18c43ac8b33123e)))) (q (q (q (w 0xc1c0b0813100ca 0x168c53f83e70616 0x1e2c4bb86bd11d2 0xcac4758b070962) (w 0x16e02d88f28143 0xf9c2d087591439 0x19402d84d50022 0x2842de807f02c2)) (q (w 0x1af42f688c90656 0x12c43c589770e96 0xc44758001160e 0x2322008c00f11e6) (w 0x1e2c4ad87a500f6 0x44206807b8962 0x40188b0711d6 0x22c2008c00f11e6))) (q (q (w 0x1fac12e836f050a 0x26e40b0809d008a 0x2382018c9770d7a 0x20b4203862307c6) (w 0xc41f0810b009e 0x232429385fb08a2 0x23a447888ed0aea 0x400888fb0f32)) (q (w 0x237a018c00f11e6 0x1cfc282868d0956 0xe6a027c10707c2 0x121401e841b0452) (w 0x27743a287d50796 0x21cc02d869309e6 0x25dc3a588f311ce 0x7e42d9403d8b7a)))))) (q (q (q (q (q (w 0x6401e832b0e0e 0x16f402789b902c2 0x23242a3859d0062 0x3c4bb86bd11e6) (w 0xadc03440318002 0x93400a403d80ca 0x4a200ac52714fe 0x974250836f050a)) (q (w 0x2dcc1d88525008a 0x1d2c43988e11336 0x534258878b0116 0x157c01088fb0f32) (w 0x256c57088e90aea 0x23ac03d89b912ee 0x1072010c8e5160e 0x8401e85a1074e))) (q (q (w 0x541d6874b11ca 0x1af403d816100ca 0x15d42af81c312ee 0x1e64583895b15c2) (w 0x23ac46488e911f6 0x1cc50c86668043 0x16c346832b0c62 0x16f401084d50a0a)) (q (w 0x1ec0b08065002a 0x23ac219855f0386 0x1af45708031160e 0x256c2ba87990f6a) (w 0x4447688fb12ee 0x2324473887311e6 0x400788e911e2 0x20340da841c8023)))) (q (q (q (w 0x20b4276819308fe 0xf8408581bb136a 0x1f1447888c9020e 0x564bb8bab11f6) (w 0xb444068b3d0839 0x2324472850f105a 0x1afc3a588fb0f8a 0x864bb86bd0d32)) (q (w 0xc8430581ed1555 0x1143f5847b04ca 0xc633988e10ec2 0x6ec0188469039d) (w 0x540b080650042 0x1f1447880110c66 0x3c4bb86bd11f6 0x1d8404387ea802b))) (q (q (w 0x23a400a80348043 0x3c47880110c66 0x4431980490002 0x400788c911e2) (w 0xb4447c8008801f 0x1a42004c51b11b6 0x36c195869306a6 0x1ed428d80090ae2)) (q (w 0x236c46988fb0f32 0x465aa82fd0002 0x269200ac7890f3d 0xc240758091038a) (w 0x60c016821d065a 0x47c43e852305c2 0x256c35c88fb0e4e 0x47c4958923002a))))) (q (q (q (q (w 0x11c458f8ca4802b 0xc628d825d032a 0x4600080150021 0x26ac12e81d71195) (w 0x11fc20e85cf1016 0x2439f85050e1a 0x2eac46988db029a 0x2cca004c00112ee)) (q (w 0x36c195869306a6 0x1ed400488d70a0a 0x237446988fb0f32 0x2312004c00111b6) (w 0x2eac022836f0606 0x34e423f841d12ee 0x42c08389571082 0xb6077802c802b))) (q (q (w 0x30a01ac6e71052 0x10743c48035032e 0x41c00480150216 0x55c23c40098022) (w 0x13341d5401187b6 0x824457401587fa 0x25dc35e804506de 0x944119403d8012)) (q (w 0x126122806f04aa 0x6a40338175061d 0x26e2027c9b90d32 0x1e24462805b89ba) (w 0x9743fa40698012 0x19c201406f902e 0x1db4061835e80f7 0x58447d8727083a)))) (q (q (q (w 0xf43c489770d7a 0x13c037407f8012 0x24bc44088bd01ba 0x25dc35e81611372) (w 0x1ec0cc87e6809f 0x39c50988bb10d6 0x6420e80930eda 0x26e439386bd02c2)) (q (w 0x10dc3c488fb12ee 0xf4004814d00fe 0x129c20e403d80d2 0xf426e88c680d3) (w 0x2600487891372 0xf6462838d059d 0xccc495811f0f12 0x602037c00911b6))) (q (q (w 0x28b45d7811d038e 0x233c45785630eda 0x1ee007800111a6 0x294438380e71aad) (w 0xbb43cf88bb1372 0xccc02a888912a6 0x1ae43f2878900f6 0x25dc4ad87270d7a)) (q (w 0x3c037841d11f6 0x1d6202ac0090ce6 0x1be234840f0fb6 0x48c2798345070d) (w 0x2d407684ef0286 0x4423c83e70082 0x23ec3e2872709aa 0x153c33f407b820e))))))) (q (q (q (q (q (q (w 0x2bc5b6407f8aa2 0x124c34f87ed08e2 0x141c16884ed1212 0xd42045c831101e) (w 0x1ae41a180bb0f6e 0x3bc4ad82cf108e 0x23440078009083a 0x446988db10de)) (q (w 0x16c3c48563115e 0x29a02dc789115e 0x1944868c3500de 0x23140778ba108f2) (w 0x25dc35e86731282 0x16c19982cf083a 0x15400080090f12 0x1544a980c280ab))) (q (q (w 0x1c9c083810b006a 0x1e2402d841d11f6 0x2dc6ab40358012 0x294438389b905d2) (w 0x1fc01a803d071a 0x23ec16781e70f8a 0x1e2402d83330b92 0x30d2004c00f0012)) (q (w 0x2e8401ac10700ca 0x5ac142403d8eda 0xdbc12188b108ca 0x25dc23d80450d7a) (w 0x534470899b14d2 0x1562f688e51192 0x1aa202dc00901e9 0x1be01284070726)))) (q (q (q (w 0x107455280df045d 0xb44276880d08fe 0x41c085882d0a0e 0x21c14240919192) (w 0x1d841b787eb1162 0x238404889b9008a 0x42048c9770d7a 0x141c277841d07ce)) (q (w 0x2324083810b105a 0x73c03789e6813b 0x20b2012c025086e 0x41c08584ed0a0e) (w 0x440aa882c80df 0x203401081070216 0x238420e847901be 0x25dc35e88e91192))) (q (q (w 0x13bc00a880c8023 0x11fc2498507036a 0x41c085806f105a 0x543b68032802b) (w 0x1af45d58011083a 0x24464805b12ee 0x242a004c001001e 0x14c0a6814f0b1e)) (q (w 0x2432007c9771756 0x14c4a0892b07f2 0x563128d4c8023 0x5340bb81f71072) (w 0x16e00080090043 0x249c12e81331259 0x28625784171026 0x5ec029805b07f2))))) (q (q (q (q (w 0x4004814d0022 0x15d40a48992815f 0x2b2c487897909ea 0x97424389bd1212) (w 0x2404482887700c2 0x2bc39288071196 0x1ed4029800f0022 0x5344ad87a511f6)) (q (w 0x57a007c0010012 0x2d52008c17b02fa 0x204c493825d0266 0x4408f84af082e) (w 0x5340bd897510fe 0x4600780090002 0x5342b480d90829 0x5340478650815f))) (q (q (w 0x26f42798171054e 0x2bc01080a100a6 0x5ec000800f0022 0x142007c009029a) (w 0x54c23c4011893a 0x324010c05307b6 0x1d14240864080a3 0x1ccc3d688fb0f6a)) (q (w 0x14c4bb8bab00a2 0x861f7802080a3 0x12e4226806502c9 0x2043dd4065875a) (w 0xdfc45040818ea6 0x202050c4510c02 0x206223844b075a 0x228433a837f0a4d)))) (q (q (q (w 0x18f420f40af92e6 0x540fb40b585d2 0x3c0868001002b 0x64205bc009029a) (w 0x534007810d02fa 0x136c26140bb8012 0x242a05ec3b507b6 0x54408f80bd02be)) (q (w 0x5ec0be8053029e 0x25dc5d580b7029a 0x5a45fe40bd8012 0x11e41f8815301da) (w 0x25dc3a3822b0042 0x14c244895b15c2 0x2fc6318060817f 0x1d1427084e507ce))) (q (q (w 0x52c23d832109e6 0x23ec3da814d021a 0x2372030c9770e96 0x3063f4880b04ba) (w 0x5c428d80a10a6d 0x14429f40a18aea 0x243c62187530042 0x14c1c185750142)) (q (w 0x23ec3cc814d021a 0x3f2010c95b15c2 0x3c05b80bd00c2 0x1d12028c0010012) (w 0x25dc3a584e1017e 0x201c31280d2817f 0x53408680bf0193 0x2dc05e89770d7a)))))) (q (q (q (q (q (w 0x2bc0008009001e 0x8447d87b50f32 0x14400780bd00c2 0x400480b70176) (w 0x153c366807e817f 0x14405f80d38aa2 0x1f143da87990042 0x2ec05e806111f6)) (q (w 0x4004800f016e 0x1ffc24e88208043 0x5ec0be83830142 0x23ec3cc814d021a) (w 0x2dc05d80bd00c2 0x840008009001e 0x14c008843080a3 0xecc3b889a28023))) (q (q (w 0x18ec0cd80a3016a 0x12240c383330ab6 0x1f143da87270e8a 0x257434c86bf11f6) (w 0x2bc4ad8ae10aea 0x1e640bd817d00a6 0x4406988fb0f6a 0x2f4030802100a2)) (q (w 0x534007810d0176 0x1f143da8799016e 0x244bb86bd11f6 0x4340bd81190002) (w 0x3e004814d001e 0xfd2008c9fb09d9 0x53c0084015802a 0x462838053020e)))) (q (q (q (w 0xf6c1f3872309d1 0x14c1da84c102a6 0x32428389771756 0x2eac35e805b0022) (w 0x240a683f512ee 0xfd4283808f001e 0x3e0078009029a 0x2a94029877107b1)) (q (w 0x46004800f0002 0x14c21584f3011d 0x3c008814d060a 0x57418240218012) (w 0x3c0048011029a 0x14e44f7882e80a3 0x138c23f80650866 0x11ac03b808107ce))) (q (q (w 0x14c0b88051044e 0x1af4008814d060a 0x256c57089770e96 0x23c4010806111da) (w 0x2447288e907c2 0x17f2028c00f0002 0x23cc1a785bf013e 0x5c40ea87eb13b6)) (q (w 0x12041f6829280b7 0x226c3a284e10796 0x23c4bb874b09e6 0x25411388f3069e) (w 0x15d402888eb00b6 0x1e64010806111da 0x5c447283e111f6 0xc1447888e700a6))))) (q (q (q (q (w 0x3c474814d0012 0x8600884370002 0x440108507011d 0x3c0a68009060a) (w 0x296411f82708013 0xbe2007c23116c6 0x12b44ce401185e6 0x2a2400781f3024e)) (q (w 0x1624524823116c6 0xb7412a8388801f 0x14603881628043 0x67202dc5d30eb5) (w 0x18629d81eb03ba 0x19649883571295 0x1a32030c0610729 0x18c423f8b29182e))) (q (q (w 0x223a038c61b0c3e 0x68c0d38883139a 0xb5c10b812c80ef 0x222453c87af05ba) (w 0x24cc4a882450666 0x14447d8727110a 0x20613e89770d7a 0x2560f181a10879)) (q (w 0xb3204fc6290fd1 0x9f469b8117012a 0x28601c801b012b 0x9ba051c11b0129) (w 0xb9440540af89f2 0x14dc58f847c816f 0x2f606c88348177 0x40a05fc401146d)))) (q (q (q (w 0x3940d1803b0432 0x6600c87af0b2a 0x1072064c1a709ad 0x11e420e4007800e) (w 0x233c04188ca81a7 0x1e603c808391a6 0x35e50b82bb0ff5 0x18cc66a83dd0ccd)) (q (w 0x21409c40db84fa 0x1e8464140df880e 0x396426885b14aa 0xcec42b80ad03b5) (w 0x1cd465540e79046 0x148401140eb98de 0x8e18d803704d2 0x26e203809b01bd))) (q (q (w 0x107405bc0b711b5 0x3b6102804481bf 0x11207acc1b0089 0x27b402240fd847a) (w 0x40e64d80448203 0x11208cc8b70089 0x11bc022411d84c6 0x49e0a080448247)) (q (w 0x150a022c7c30089 0x217a094c5391506 0x4e648e81339142 0x4cc1ac88fb0e4d) (w 0xaf448e884f10b6 0x24427884d097e 0x3aa099c2bd0eee 0x216c450885f0ba6)))))))) (q (q (q (q (q (q (q (w 0x4ee450885a81d7 0x43423d82d108c5 0x1c4412680db08ca 0x1a640d687a30f6a) (w 0xccc0b884b111f6 0x219409d885f01b7 0x2474427885b01d6 0x244268133057a)) (q (w 0x297a075c70b0eee 0x492099c8dd0c66 0x3ae07587770012 0x4ba0a0c77702d9) (w 0x1db45d08baf038e 0x213446988d70352 0x68434c87111322 0x21bc46888d7069a))) (q (q (w 0x1ddc0a0884e825f 0x15442a5861a8283 0x3ac5bc8afc8293 0x11fc037414f8a8e) (w 0x3bc3b6822f07c2 0x1ddc46486991322 0xa4552806f95e6 0x5460a782bd0eee)) (q (w 0x1e4117810700d9 0x1a644c880ef0eda 0x1b646988cb076a 0x1b40a9c70b1099) (w 0x53e15e8029029e 0x34dc2b2825d10f1 0xb634c8711005a 0x1db400d81a10259)))) (q (q (q (w 0x200a00dcba1084a 0xcbc00d8155899e 0xb7c16b844912d2 0x1afc3888991005a) (w 0x1e9413e81490d32 0xb601682dd12b6 0x544014814f0e16 0x3ac2ce82bd0eee)) (q (w 0x75461285e6829f 0x1c2c0a8c4cf15fa 0x3ac3bb814f02af 0x19146bf8afc829f) (w 0xa20a7c0eb029e 0x56613e82bd175e 0x264415e81410051 0x13241b541418d32))) (q (q (w 0xdda0aec407037a 0x50447080290c52 0xaf442789cf105a 0x167c3a388c904fa) (w 0x1afc0a788f311da 0x50607587770d32 0x7541bb80d911c1 0x50402983050c52)) (q (w 0x23cc2cf87470e16 0x3ac0a7877711da 0x202c16f81a88283 0x57e36b80d90fd2) (w 0x233c01480ef0512 0x5042a382bd02ba 0x3ac46b859f0d7a 0x1fa20b0c14f11ba))))) (q (q (q (q (w 0x25a440582570332 0x1ddc26f81ed14ea 0x26d4279838682c7 0x41c0848143068a) (w 0x1db403c803906fa 0x58c01480ef1742 0x1f140b088cb00a2 0x23ec35e8bab0e4e)) (q (w 0x237446b884d0b3e 0xaf443788d111a6 0x26e2084c141029e 0x219457f8b550032) (w 0x26443d2814906ae 0x6613e869912b6 0x151c0a7859d02ba 0x9020a1c1090282))) (q (q (w 0x223c4a8890f09ba 0x1e940a4835710ca 0x42413e814312b6 0x1c2c0a0814f0b3a) (w 0x7d40be809e8213 0x2d540824143909a 0x23a082c05310ca 0x58e0bc8161843e)) (q (w 0x42407581658eee 0x5ae5108afc82d3 0x18a412382150b69 0x29e405681f902db) (w 0x5a40b581050666 0x151c0a7814304fa 0x4240b8814101d6 0x195c12341098e16)))) (q (q (q (w 0x50c46441418312 0xf401441698eee 0x1a644c882bd10ca 0xe3401a8748807b) (w 0x53c0348864806b 0x1a634c8991057a 0x17cc482801d0ac1 0x1a7c16d82410566)) (q (w 0x1fc2e4895b15c2 0x46c3a482d70f8a 0x23ec3938889071a 0x32430e401d8666) (w 0x24f44848051028e 0x26441c6811b003a 0xafc0d2895b15c2 0xb5c500827b0582))) (q (q (w 0x17240f386990d7e 0x1f1403f87271112 0x202a00ec33311f6 0x25a416f81ed01b2) (w 0x3d43f482570352 0x235c3bb88c9029e 0x1c23c80288193 0x42415e80c91196)) (q (w 0xaf441940c991a6 0x3d40af808c81eb 0x3ac07ac6991322 0x51e46b87771192) (w 0x137404682b1013d 0x213406481471196 0x27e07586991322 0xb5c01a82c11401)))))) (q (q (q (q (q (w 0x1724444807f03ce 0x1ddc012803d0666 0x1c9c084814f0b3a 0x1a6435f88fb0f8a) (w 0x2744704025813e 0x243a01ac77711d2 0x223c49c89510482 0x1c4dc8035003a)) (q (w 0x19842ce82bd004a 0x27c084814f01d6 0xd1c0438802800f 0x213c4328333085a) (w 0x1c9c0a78777000e 0x2392003c09f11f6 0x204a012c7770356 0xe3408f8d3b01b2))) (q (q (w 0x1a4199842d1112 0xd601288fb0e4e 0x2bfc48780510091 0x74447893912a2) (w 0x19842ce8025006a 0x1a644c88109029e 0x76003809f01d6 0x10b41a386251005)) (q (w 0x213c43280e70666 0x1c9c04f8007003a 0x1c2c0a7877711f6 0x760778478800f) (w 0x1c38581610219 0xd63bb80eb0212 0x43201ec4cf0111 0x238438583770c52)))) (q (q (q (w 0x1c02981090eee 0xd407589770e8e 0x18a42678462806b 0xd43858777021a) (w 0x1e07580070212 0x117c1ff80fd0c15 0x274c31d40358baa 0xd457e4049995a)) (q (w 0x1a600380eb006b 0x2ad419586531a29 0x7e46588311150a 0x31942e98aa3185e) (w 0xf9c5c58110813b 0x31942e989bb185e 0x243c1ab88e0813f 0x9f44ad87a50292))) (q (q (w 0xb7c07185d08193 0xe2c1d285ee81c7 0x26e44078831020e 0x214c26e842d0406) (w 0x1c0c28069121e 0x744a140fd81d6 0xe8452b401d90ca 0x1c9c432882105be)) (q (w 0xc369410991f6 0xc4c07480f10242 0x1a6435f884714a2 0x27604e804c8007) (w 0x2a9415e806f0051 0x132037c77700d2 0x29d4405409f813e 0xc043f48345010e))))) (q (q (q (q (w 0x3bc0288aa90562 0x25dc5d586991322 0x29d2088c4d510de 0x624405812183da) (w 0x9a4088884d0316 0x54a0a3c8dd0eee 0x27c0a3808301de 0x234c4658029076a)) (q (w 0x151c0348007057a 0x25dc5d5874700de 0x1c4423a408381d6 0x9f40a486990d7e) (w 0x208204fc95b0f4a 0x1ddc0c581890242 0x7b41de87ae8243 0x219409082690636))) (q (q (w 0x3244478029013e 0x9f40a4809d06ae 0x256c35f87a50106 0x3ac2ce87770d32) (w 0xaf4003854700d2 0x3bc2cb406f80de 0x16e3e9805a8107 0xbf43f481950635)) (q (w 0x3bc3b682b100f6 0xaf4385884d0052 0x232446988d110de 0x1a644c888cb0eee) (w 0x1bc02d88dd00d2 0x15203dc0eb000e 0x1563bb884f0122 0x17a048cc6515f9)))) (q (q (q (w 0x283202fc20308f2 0x24429c805f1842 0xb5c50082bf0582 0x1724444807f03ce) (w 0x3f400e842d0666 0x1f14393805b0b3a 0x2b8434c86bf11f6 0xaf403d802912b6)) (q (w 0x1a4037870b00aa 0x219200ec0eb000e 0x17c4804091894e 0x27634c8991195a) (w 0x27407382d11005 0x79c16b8a010582 0xccc2e4888900fe 0x15400e8091085a))) (q (q (w 0x1f144c886bf0052 0x167447d86990e4e 0x1ec02d82bd00d2 0x3ac03780070e16) (w 0x23243858142803b 0x15600e80eb0eee 0x1540f6870b0159 0x1a42a38269009a)) (q (w 0x3ac003801d02e2 0x740b8831b0eee 0x5fa026c00701d6 0x740b8804d0636) (w 0x1e3bb80eb000e 0x208a00ec25700f9 0xcac1988865026e 0x21641e3856506ae))))))) (q (q (q (q (q (q (w 0x218c453884d109e 0x1ddc015859d057a 0x33a026c70b000e 0xcbc19681e10342) (w 0x1c44167807d19aa 0x256c3d281490d32 0xcbc189405584fa 0x72c37981450dca)) (q (w 0x3a42c08635031e 0x246c38c871101e2 0x12c434c8847136e 0x154c02dc27d0eee) (w 0x218c453804d00a6 0x213c426885f057a 0x1c0158859108a 0x16c029404d8eee))) (q (q (w 0x1ddc42782bd114e 0x16e4268859108a 0x2192026c70b0099 0x11423340699672) (w 0x218c03480ab0a36 0x3840d88d44808b 0x7c06a86f50dfa 0x43c3848717134a)) (q (w 0x1741ef87270226 0x114411833114e2 0x211443185530b3a 0x464652401f84fa) (w 0x1160b8846308f6 0x7c02282d11185 0x218c453884d109e 0x1ddc003802b057a)))) (q (q (q (w 0xf1200fc70b009a 0x1c3bb802b0e16 0x16445b5401f803e 0x256c3d284428057) (w 0x2af4081887a809b 0x2bf42ec85170b72 0x176457e405d93ca 0x5ac00f4069957a)) (q (w 0x34643e9806880df 0x1ee57e801e80d3 0x2eac0e683ad0a5d 0x18c401484430f4e) (w 0x1ec28b85d90d1a 0x1c02e853900de 0x1a4385801f057a 0x1a6003801f00ba))) (q (q (w 0x2d44318804d0051 0x1bc034807b0a2e 0x1c15e805d0a72 0x121c150404d803e) (w 0x176432892d01de 0x1a616f84cf1015 0x1ee3bb88c9003e 0x3643f480d11015)) (q (w 0x3bc03d80750c52 0x1ddc46488d110de 0xa406388cf009a 0x54c15e8007003e) (w 0x2394241884e80eb 0x1c06380290eee 0x3b43ff407b857a 0x219402e80f307ce))))) (q (q (q (q (w 0x223c49c8951125a 0xa402686610b3a 0xaf4003801f018e 0x204a02ec07500f6) (w 0x1260248083017a 0x121c06c80af1045 0x38c02488571006 0x31c014807b00ba)) (q (w 0x1d413e82bd000e 0x50401e40498e16 0xf63bb88c902d2 0x7c024870b02c9) (w 0x12600f80071732 0xa407780a30ed9 0x1a644c8871100a2 0x1ddc46488e1109e))) (q (q (w 0x1240038553057a 0x5e00b813c80bb 0x335c0468175070d 0x5c3f4862903da) (w 0x1f144c8874700ae 0x1a644bb87270d8e 0x233c465884d11f6 0x21bc46888d711ba)) (q (w 0x7c00385530eee 0x6402e8049009a 0x1bc02e804d0b3a 0x1c00f8b990e16) (w 0x23941f081f0802f 0x663bb88f3109e 0x5b40948629082d 0x1e9419981f9015a)))) (q (q (q (w 0x1c4ad810514f2 0x6413e877702e2 0x14c00f816902d6 0x1c2c0268049002e) (w 0x5e003801f1732 0x57401580bf0b75 0x7c2a182ab0016 0x6600b82bd000e)) (q (w 0x150c00c804b0021 0x1e003801f002e 0x8cc29d81af0199 0x46c04a82d70f56) (w 0x2e843b68baf02b6 0x1a64388899101de 0x9f40a489710f16 0xdea008c95b0f4a))) (q (q (w 0x78c11b82f70236 0x3bc2128baf0342 0x52402986990e22 0x5e4ad87a504fa) (w 0xccc178837f0005 0x5c427885f108a 0x1e2c31981af0c72 0x52430d8a8312e2)) (q (w 0x1e9429d861f0916 0xe029827d12b6 0x2ca00bc0971281 0x71c05c8251065a) (w 0x34dc03e82cf0342 0x52434c871119aa 0x844ad87a504fa 0x24f200cc8fb0e4e)))))) (q (q (q (q (q (w 0x1e2c570888500c2 0x1e9413e814912e2 0x1254594401f92b6 0x141439f89e108fe) (w 0xaf43b680288057 0x41c0a986991322 0xae00385db0056 0xaf4426806d0051)) (q (w 0x1fa416f801c8093 0x1240c5818d1016 0x2324003826d0056 0x1bc200ec8d70eee) (w 0x94432c402b867e 0xac169896905ae 0x23741168b610086 0x232446b8021003a))) (q (q (w 0x234446985db11aa 0x1e2c47d87270eee 0xa200ec00712e2 0x1ddc42e8009005a) (w 0xb63858007057a 0x24f402780d914b9 0x15442d82df102e 0xaf4385802d0a76)) (q (w 0x1260038777160e 0x20ec0b786250509 0x241c10182450482 0x64c40b404b90ba) (w 0x216c0278a5d05be 0xaf4025853b00aa 0x256c3d2827d0292 0x1c3bb8b07034e)))) (q (q (q (w 0x13e058893c809b 0x15e40c80cb1075 0x14ec02a82df102d 0x1340c5818900ae) (w 0x1c45838049009e 0x1c9c3bb826d0a0a 0x1c4ad87a511f6 0x3ea024c01d04fa)) (q (w 0x36428384eb050a 0x187c1f3882d08fe 0x23ac5838b61139e 0x1ddc47988ed15e6) (w 0x256c3d286990d7e 0x9f400389710f16 0x20e2026c049003a 0xb7c101881701b2))) (q (q (w 0xa202bc05510b6 0x18e4401805d8036 0xaf4084842d035e 0x1e2c34c87111322) (w 0x1e9430d814912e2 0x172030c27d12b6 0x25a43e882d704a2 0x36404381ed059e)) (q (w 0x1c444c882bd0eee 0x1e9413e81490d32 0x23ec393802112b6 0x1ddc00487a080bb) (w 0x8402e806080df 0x17629d88fb0e4e 0x79c009812d0f5d 0xccc44481af0c72))))) (q (q (q (q (w 0x254442f8395008e 0x14ec30d805d110a 0x1e2c47d872700ae 0x1e9413e814912e2) (w 0x134032808512b6 0x1c2c00e80070092 0xa642bb8a8a8027 0x18dc1f580ff026a)) (q (w 0x2c1c54c8b610702 0x23b4470884f11d6 0xaf443988e911e6 0x9f40a489710f16) (w 0x902023c95b0f4a 0x14ec42d89051066 0x52415e81a7009e 0x1364ad87a504fa))) (q (q (w 0x26445d084210021 0xccc1a340118d32 0x133c030405d90ca 0x13447d87270042) (w 0x2422030c04700ca 0x1bc030885f0102 0x11c032804d0c36 0x1c4ad87a50eee)) (q (w 0x4c024801d04fa 0x164c01440138e16 0x232407a8008803b 0x4c0a988d70eee) (w 0x17dc5598694808f 0xec292843f09e6 0x123431881ff007e 0x1d1c30f861b0946)))) (q (q (q (w 0x256c3d289770e96 0x17042e185bd122e 0x25c43c583ef0b46 0x10fc25082988093) (w 0xfc01d852509c6 0x12413b86590d6e 0x245c1f785a30b86 0x1d2c3a380471196)) (q (w 0x21bc4b8878b12ee 0x23542ed88d311a2 0x235c0108013119e 0x232400388fb0e4e) (w 0x26343f4403b8eee 0x10c46580ed0056 0x8b45b086a107ce 0x233c010803b11ba))) (q (q (w 0x176c46a88c911ae 0x1c9c3bb88d111a6 0x1c4b8878b11f6 0x74475403b8026) (w 0x1ddc01fc8e911ca 0x1c4ad87a5057a 0xec13e802d0087 0x654113402d8026)) (q (w 0x2437d8857140a 0xa2023c2bd0eee 0x1c9c15e80210022 0x215c00f866111f6) (w 0x11c330801d10fa 0x1c2c0218057005a 0x1a6435f82bd0ce6 0x4c003895b0f4a))))))))) (q (q (q (q (q (q (q (w 0xfa008c03b04fa 0x20d2016c95b0f4a 0x249c24f82030dae 0x186c037801d10ae) (w 0x256c3d280570a76 0x4c13e802d00ca 0x1c0088777057a 0x1caa008c70b0076)) (q (w 0x764ad87a504fa 0xb6441804b1289 0x1ddc004813910c5 0x8ac120403f857a) (w 0xa4301845701de 0x9f40a48ae1057a 0x5a021c95b0f4a 0x7a01fc2bd007e))) (q (q (w 0xb401f86610086 0x256c3d2827d0292 0xec008801d0ce6 0xb63bb80070026) (w 0x24ec49283f90051 0xfe00382bd120e 0x1eb406682e11141 0x1c9c01081490dd2)) (q (w 0x256c3d2853b11f6 0x11e197832d04fa 0x68c43e891710ed 0x1c9c0c181248093) (w 0x124023804b91f6 0x25c43c582bd002e 0x6426785b0802f 0xa430185930702)))) (q (q (q (w 0x1e9415e853b0c3e 0x9f44b8878b12b6 0xb7c26788168033 0xfc00b801900aa) (w 0xec008801d0ce6 0x5343bb80070026 0x49c69b4017805a 0x324c17081830702)) (q (w 0x242400f804f03ba 0x5c49e8945072a 0x1c9c3bb8673003a 0x2b8434c871111f6) (w 0x1c4b8878b12b6 0x5e008803b0026 0x238447286a111d5 0x10c47488f311da))) (q (q (w 0x25c43c580130022 0xec00380170eee 0xaf400982110e16 0x276c05b4011800e) (w 0x4e0298171007a 0x1c2c22b81510011 0x14c3bb801304fa 0x256c3d2817104da)) (q (w 0xb0c5434013800e 0x1e446583b50b26 0x1c46988d5119e 0x243858456802f) (w 0x256c3d280530eee 0x55c00cc27d000e 0x1ddc1368013002e 0x5c4003895b0f4a))))) (q (q (q (q (w 0x4ca009c01100a6 0x763bb88db0ac6 0x1fa426786290111 0x7401e88cb03a6) (w 0x232446b88dd0b7e 0x1e6415e877711aa 0x4400388fb0f6a 0x24072401d8026)) (q (w 0x1c3bb8163003f 0x71c059402d8e16 0x81c2ae848b03ca 0x6bc1c0861f0c72) (w 0x23ac5838a99154a 0x21cc47488f311c2 0x25c43c58ae1057a 0x256c3d2827d0292))) (q (q (w 0x2438580e48077 0x1c009895b0f4a 0x18a43fb403d8eee 0xfe42e851302fa) (w 0x5ec07780030471 0xf0a021c05302ee 0x270c1f581c70aee 0x2d84103855d0f5e)) (q (w 0x219461083810666 0x14ec30f804310a6 0x1e2c57088fb0f8a 0x9f40a4805312e2) (w 0x10e1c1895b0f4a 0xfc021801510b5 0x14c01d838300ee 0x1e94016803d0e16)))) (q (q (q (w 0x44009801d12b6 0x248a00ac777000e 0x5dc0bd80f90006 0xec0828457007e) (w 0x180c00c877700a6 0x1e94009802d04fa 0x4400a801d12b6 0x2bca001c70b000e)) (q (w 0x2843b640118002 0x4e21280ef1742 0x154c15e802915e6 0x1c444c888c90006) (w 0x4200ac7770d32 0x1ddc00a81570eee 0x40a940118006 0x1cf200ac0030eee))) (q (q (w 0x277408a88cf0e86 0x2ca00cc54916ba 0x1f413f827704a2 0xac406082df175e) (w 0xe400c88cb00a2 0xc0778ba10eda 0x1a6438889910ce6 0x235c01088d110de)) (q (w 0xa400388fb0e4e 0x4400a8153057a 0x4385891c802b 0x154c02a82bd0eee) (w 0xa400981548033 0x1a643888991057a 0x5402a801905be 0x1c2c00185530022)))))) (q (q (q (q (q (w 0x402d88628023 0x1ddc0a880018706 0x1c2c00880030aa6 0x1ddc03488c88023) (w 0x26436b87e8802b 0x2446480150352 0x2a2a00ec8d70eee 0xe621c83ad17a2)) (q (w 0x18a401c811105f9 0x7446581d30fd2 0x240148ba10eda 0x235c46e884d0b7e) (w 0xaf43bb88d51192 0x1e6400880030a92 0x1c34c899111f6 0x213c0098028803b))) (q (q (w 0xc2a982bd0eee 0x7434c87111322 0x189404380ac8073 0x219402e88030666) (w 0x15416f80290026 0xaf43bb801d0072 0x1c9c00880030aa6 0x1a64388899111f6)) (q (w 0x5a4004401d8e16 0x2a2a01cc777109a 0x91c22881670ae6 0x213c182800902c2) (w 0x1ddc47988ed11d6 0x1ddc000403d82e2 0x600e80030aa6 0x2a40be86290ffd)))) (q (q (q (w 0x11c40ea404390ca 0x13cc29b84cf098a 0xe0c02183331386 0xe401e8001007e) (w 0x4400185490eee 0x23ec3e2801d02e2 0x54a000c70b000e 0x6fa001c7770012)) (q (w 0xaf450b80d7055e 0x202a008c001000e 0xc2678029064e 0x1ddc4648001057a) (w 0x10dc00a812e803b 0x1ddc46480030052 0x232a00ac2bd0002 0xa4077801508f2))) (q (q (w 0x5642682bd11a6 0x16943b680410055 0x154c0e0802916c2 0x1af42df884d002a) (w 0xaf44b8878b12ee 0x198418f8beb0eea 0x234446a80010006 0x23ec393802110de)) (q (w 0x235c3bb88c9000e 0x1fa200ac01d11ba 0x504465862903a6 0x198418f81ed002a) (w 0x447d87990006 0x1ddc46488d110de 0x235c00e88dd0b7e 0xe200ac00711aa))))) (q (q (q (q (w 0x2bca00ac0150e16 0x83a00ec7770012 0x863bb86991322 0xa2015c4cf0039) (w 0x41c28384ed13f6 0xa1414589b911ca 0x5415e884f0042 0x1ddc40689771756)) (q (w 0x863bb802b15ba 0xf1c01883311045 0x2074004870b0df6 0x1c00a80210002) (w 0x1dc2015c777057a 0x1f4468c81cd075a 0x151438581951352 0xa5a01ec32b046a))) (q (q (w 0x35d4361889708fe 0x3dc2178867007a 0xa404989dd1692 0x1c2c26584cf15fa) (w 0x1ddc01580110c8a 0x460008007057a 0x29c38580c510c9 0x5415e87770012)) (q (w 0xae00380110042 0x201425e403d899e 0x10b403f88191036 0x1f1401e81090666) (w 0x44015866111f6 0x1c00080150042 0x1ddc0ab40118e16 0x2d22015c0110043)))) (q (q (q (w 0x14dc05d8631085e 0xc448d808f163e 0x43448e88630a36 0x440e801102e2) (w 0xac00482bd000e 0x26da015c70b0eee 0x2efc63381350afe 0x9441758c91094a)) (q (w 0xccc05a89c30aa6 0x219409d828f0ab6 0x217c42e884510b2 0x2448e8863109e) (w 0x283c3c58015057a 0x1ed439387770962 0x75200ac00711f6 0x43400a8629099e))) (q (q (w 0xac00880010eee 0x1b5441140018e16 0x6419583310c7e 0x1ddc00480070096) (w 0x46001827d003a 0xb2c35f82d11409 0x5c438688570d32 0x1ddc00488630022)) (q (w 0xc13e8001003a 0xb1423640038e16 0xcc4126871b1046 0x24741e3807d0656) (w 0x743bb8009109a 0x1c2c00082bd0006 0x43416882ca8023 0x24001870b10c6))))))) (q (q (q (q (q (q (w 0xe00887770002 0x35c15780f715f9 0x1c2c15a4011942e 0x6e40e8819c802b) (w 0x2b8434c86bf0a76 0x9f40a489710f16 0x6616e895b0f4a 0x1b407780050201)) (q (w 0xa434c80ab000e 0xaf400087771192 0x160018001002a 0xb444b483411055) (w 0x674060880b049e 0x176c469800505be 0x1ddc43788d11192 0x19cc00085ed000e))) (q (q (w 0x256c3d28ae10cc2 0x13745c940058006 0x34dc33080010e16 0x1400186990e22) (w 0x29fc11183108057 0x28643d686e903f6 0x23a458382a5019a 0x1afc43988eb0262)) (q (w 0x1e940a48ae10d32 0x113c4b4403192b6 0x6c0d08019065e 0x264421280ef0026) (w 0x52434c86bf0e22 0xb5c4ad87a504fa 0xaf4014801505ba 0xac01880010bda)))) (q (q (q (w 0xc330800504fa 0x443bb80070ce6 0xc00382bd0a8a 0x1417f8afc800b) (w 0xa002c0030002 0x4c2001c0050042 0xfa2002c8f1127e 0x4e34c899100ce)) (q (w 0x3540ba827f108d 0x1abc3c3813f038e 0xcfc1a18beb0366 0x2b8447d8727070a) (w 0x45c247401592b6 0x374145874f1372 0x286417b801b0366 0x18e40d7861f02b2))) (q (q (w 0x2c1c479884f0c6e 0x21cc475813111d2 0x2b8434c87111322 0x52433089710f16) (w 0x6e4ad87a504fa 0x6644780191285 0x222402a888f03d5 0x25c43c588fb0e4e)) (q (w 0x256c3d2827d0292 0xaf401d80288043 0xb456e801a8057 0x232413e80050056) (w 0xc4ad87a50eee 0x4c00a4005800e 0xc6c0ca87e90e1e 0x42f6838503da))))) (q (q (q (q (w 0x234443788fb0e4e 0xc46e800711aa 0x1a43bb80090cc2 0x1c00285db11a6) (w 0x1c2c3bb884d0012 0xc3bb801e8027 0x1640aa4015800e 0x68c10b86af04b2)) (q (w 0xccc53c85c90626 0xb5c16f82dd0032 0x17b400a86610042 0x434c86bf1322) (w 0x9f40a4800500ca 0xc4ad87a50026 0x37a009c70b000e 0xe400b826903be))) (q (q (w 0xb402981710002 0xc4ad87a50026 0x18a4134852a802f 0x10c011814b0c76) (w 0x1afc0008777002a 0xc4ad87a50d32 0x9f40098171000a 0x1fa2002c70b002e)) (q (w 0xb440ca828500d6 0x41c281ed0636 0xc47d8727000a 0x1a43bb80091192) (w 0x54c3bb88c90012 0x1ddc00484be8027 0x2eca00ac003057a 0xe9422f860b0852)))) (q (q (q (w 0xc7401240178716 0x1ddc00480010026 0x238426e80d28033 0x1ddc474884f0032) (w 0x42416888428033 0xc7400b88128037 0x22c02f8028802f 0x1400082bd09ba)) (q (w 0x1724126842d0406 0x2224199838d020e 0x7e00988fb0e4e 0x5c00f83f31069) (w 0x22241c6824d023e 0x6c199842d0b92 0x23ec39380010406 0x4c00c80150006))) (q (q (w 0x21942168154802f 0xc00c8015002e 0x29da009c70b0026 0xc6c00440179526) (w 0x1ddc385810d109e 0x4c0b880050002 0x219406d885a8033 0x1ddc004891d10c6)) (q (w 0x640008003057a 0x43418d80130072 0x4c0b880050eee 0x18c23240058002) (w 0x1c2c002401388f6 0x2400a884c800b 0x5600e870b0eee 0x4c02282d10f81)))))) (q (q (q (q (q (w 0x5c40008777000a 0x4e385801d002a 0xb3426781b70051 0x152413e8a950386) (w 0x2b542604015857a 0xa432481b71ae2 0x17a45428cf3099e 0x162415e80150d1e)) (q (w 0x1a6438880050026 0x1ddc46489771756 0x5600380030002 0xb7c40585c91041) (w 0x17a4126807d099e 0x162400380030d1e 0x5400080050026 0xdc3718b5a802b))) (q (q (w 0x1c009801502e2 0x600080050006 0xe00087891095 0x231a002c001005d) (w 0x41ec4007898e 0x95414e812a8027 0x25a452882cf042e 0x560858331001a)) (q (w 0x22bc3bb88b10b3a 0x30c41488c11176 0x1e240008a670002 0x157200cc00107b2) (w 0xf9c1d685a30be6 0x1f9c07680271342 0x290c570878b04ae 0x22f429d895b12e2)))) (q (q (q (w 0x1a00dc0c31052 0x151400486610022 0x22bc46088bf0036 0x400c87771162) (w 0xf643c4800114ce 0xbc00540198002 0x400c80c30136 0x954039400b8e16)) (q (w 0x22bc3bb88b106c2 0x6600088bb10d6 0x133c21480ed033d 0x33944ee875b0e7a) (w 0x198400c80070996 0x230442580090216 0x22c406188290662 0x2c45f88af0eee))) (q (q (w 0xf643c4870b0002 0xd400440078002 0x400387771096 0x1f8400b400b8e16) (w 0x231c15681070f3e 0x104c3f380050022 0x1ddc45880070012 0x42a288bf115e)) (q (w 0x460008a670016 0x328c61d84cf0239 0x13141d1800f16b6 0x1f1c09184690186) (w 0x17b43bb884b0012 0x154c0058001000e 0x1e2438580050022 0x292002c00107b2))))) (q (q (w 0x26e452882cf04aa 0x5408583311486 0x2304061884b1052 0x22c4457886b1176) (w 0x1c2c3c480010eee 0x1ddc01940078026 0x1d8412c40098002 0x264410b81e7053a)) (q (w 0x34167896914a2 0x20a408583310d32 0x22bc43588bb116a 0x1c2f680050002) (w 0x1e2400480010186 0x27a438580130006 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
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
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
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
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h23 h55 h59 h61 h95 h97 h107 h108 h112 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3918,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1046 u23 23),Z1886,(R Z2884 u55 55)⟩,⟨⟨Z336,Z4005,Z336,Z336⟩,Z1254,Z2065,(R Z3200 u61 61)⟩,⟨⟨(R Z590 u44 44),Z4104,(R Z590 u44 44),(R Z590 u44 44)⟩,Z1440,(R u112 Z2356 112),Z3546⟩,⟨Z789,(R Z1627 u31 31),Z2665,Z3793⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3939,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1089 18),(R u34 Z1917 34),Z2946⟩,⟨⟨Z378,(R Z4026 u23 23),Z378,Z378⟩,(R u18 Z1297 18),(R u34 Z2122 34),(R u63 Z3269 63)⟩,⟨⟨Z640,Z4125,Z640,Z640⟩,Z1479,Z2380,Z3596⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1719 34),Z2710,Z3833⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3959,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u95 Z1163 95),(R Z1983 u55 55),Z2990⟩,⟨⟨(R u65 Z440 65),Z4046,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1344,(R (R Z2195 u44 44) u59 59),Z3341⟩,⟨⟨Z699,Z4156,Z699,Z699⟩,Z1514,Z2513,Z3680⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1791,Z2756,Z3866⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3978,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1216,Z2041,Z3071⟩,⟨⟨Z521,Z4067,Z521,Z521⟩,Z1401,(R Z2300 u61 61),Z3465⟩,⟨(R Z748 u31 31),(R u127 (R u95 Z1583 95) 127),(R (R Z2619 u55 55) u59 59),Z3735⟩,⟨(R u18 Z971 18),(R u108 (R u98 Z1839 98) 108),Z2794,Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3923,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1064,Z1893,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z344,Z4011,Z344,Z344⟩,Z1265,Z2077,Z3221⟩,⟨⟨Z619,Z4110,Z619,Z619⟩,Z1453,Z2361,Z3572⟩,⟨(R u112 Z807 112),(R Z1631 u31 31),Z2678,Z3801⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3944,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1108 82),(R u98 Z1937 98),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z401,(R Z4031 u23 23),Z401,Z401⟩,(R u18 Z1306 18),(R u98 Z2148 98),Z3318⟩,⟨⟨Z651,Z4130,Z651,Z651⟩,Z1490,(R u63 Z2399 63),Z3615⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1739 98),(R (R Z2726 u55 55) u61 61),Z3841⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z3963 u23 23),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u95 Z1172 95),(R Z2006 u111 111),Z2995⟩,⟨⟨(R u65 Z452 65),Z4050,(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1364 u31 31) u59 59),(R u108 Z2265 108),Z3424⟩,⟨⟨Z722,Z4160,Z722,Z722⟩,Z1520,(R (R Z2539 u97 97) u114 114),Z3691⟩,⟨(R Z938 u23 23),(R (R Z1796 u97 97) u107 107),Z2767,Z3875⟩⟩,⟨⟨⟨Z304,(R Z3982 u23 23),Z304,Z304⟩,Z1224,(R u112 Z2045 112),(R (R Z3094 u44 44) u59 59)⟩,⟨⟨Z528,Z4073,Z528,Z528⟩,Z1407,(R (R Z2323 u111 111) u125 125),Z3491⟩,⟨Z752,(R u127 (R u95 Z1592 95) 127),(R (R Z2641 u119 119) u123 123),Z3749⟩,⟨(R u18 Z982 18),Z1854,(R Z2804 u114 114),Z3902⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z3929 u107 107),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1071,(R Z1901 u97 97),Z2912⟩,⟨⟨Z350,Z4016,Z350,Z350⟩,Z1277,Z2088,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z625,(R Z4114 u107 107),Z625,Z625⟩,(R (R Z1469 u31 31) u61 61),Z2365,Z3579⟩,⟨Z814,(R u95 Z1640 95),Z2682,Z3810⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3949,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1115 82),(R u98 Z1948 98),Z2965⟩,⟨⟨Z406,Z4035,Z406,Z406⟩,(R u82 Z1322 82),(R u108 (R u98 Z2158 98) 108),Z3324⟩,⟨⟨Z659,Z4143,Z659,Z659⟩,Z1503,(R u112 (R u108 Z2474 108) 112),Z3619⟩,⟨(R u18 Z890 18),Z1752,(R (R Z2747 u119 119) u125 125),Z3849⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3967,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1197,Z2011,Z3003⟩,⟨⟨Z486,Z4057,Z486,Z486⟩,(R u95 Z1378 95),(R u108 Z2269 108),Z3445⟩,⟨⟨Z726,Z4164,Z726,Z726⟩,Z1533,(R u34 (R u18 Z2561 18) 34),Z3706⟩,⟨Z953,(R u34 Z1811 34),Z2779,Z3881⟩⟩,⟨⟨⟨Z318,Z3986,Z318,Z318⟩,Z1229,(R u112 Z2052 112),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z532,Z4077,Z532,Z532⟩,Z1414,(R (R Z2328 u111 111) u125 125),Z3498⟩,⟨Z777,(R u127 (R u95 Z1598 95) 127),(R (R Z2646 u119 119) u123 123),Z3771⟩,⟨(R u82 Z1000 82),Z1867,Z2871,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3935,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1081 18),(R u34 Z1910 34),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z361,(R Z4020 u23 23),Z361,Z361⟩,Z1286,Z2109,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨⟨Z631,(R Z4120 u107 107),Z631,Z631⟩,(R u95 Z1474 95),(R u112 Z2370 112),Z3591⟩,⟨(R u112 Z821 112),(R u34 (R u1 Z1663 1) 34),(R Z2697 u114 114),Z3826⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3955,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1156,Z1965,Z2972⟩,⟨⟨(R u1 Z421 1),Z4040,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1334 82),Z2185,Z3333⟩,⟨⟨Z665,Z4151,Z665,Z665⟩,Z1509,Z2488,Z3639⟩,⟨(R u82 Z903 82),Z1765,(R Z2751 u125 125),Z3860⟩⟩,⟨⟨⟨Z275,Z3973,Z275,Z275⟩,(R Z1205 u23 23),Z2021,(R Z3013 u114 114)⟩,⟨⟨Z516,Z4062,Z516,Z516⟩,Z1397,Z2283,Z3460⟩,⟨Z737,Z1542,Z2604,Z3721⟩,⟨Z964,(R u98 Z1828 98),Z2787,Z3885⟩⟩,⟨⟨⟨Z331,(R Z3995 u107 107),Z331,Z331⟩,Z1242,Z2056,Z3196⟩,⟨⟨(R Z563 u107 107),Z4097,(R Z563 u107 107),(R Z563 u107 107)⟩,Z1424,Z2339,Z3517⟩,⟨Z782,Z1617,Z2654,Z3786⟩,⟨Z1023,Z1875,Z2878,Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3919,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1053,Z1887,Z2897⟩,⟨⟨Z341,Z4007,Z341,Z341⟩,Z1256,Z2067,(R Z3201 u61 61)⟩,⟨⟨(R u108 Z606 108),Z4106,(R u108 Z606 108),(R u108 Z606 108)⟩,Z1441,(R u112 Z2357 112),Z3553⟩,⟨Z791,(R Z1628 u31 31),Z2670,Z3794⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3940,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u18 Z1094 18),(R u34 Z1922 34),Z2947⟩,⟨⟨Z387,(R Z4028 u23 23),Z387,Z387⟩,(R u18 Z1299 18),(R u34 Z2125 34),(R u63 Z3271 63)⟩,⟨⟨Z643,Z4127,Z643,Z643⟩,(R u95 Z1484 95),(R u63 Z2394 63),Z3602⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R Z1729 u2 2) 34),(R (R Z2721 u55 55) u61 61),Z3835⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3960,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u95 Z1166 95),(R Z1984 u55 55),Z2991⟩,⟨⟨(R u65 Z441 65),Z4047,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1355,(R Z2196 u59 59),Z3384⟩,⟨⟨Z700,Z4157,Z700,Z700⟩,Z1515,Z2525,Z3683⟩,⟨Z917,(R (R Z1793 u97 97) u107 107),Z2757,Z3868⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3979,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1217,(R u112 Z2042 112),Z3086⟩,⟨⟨Z522,(R Z4068 u107 107),Z522,Z522⟩,Z1403,(R Z2302 u61 61),Z3467⟩,⟨(R Z749 u31 31),(R u127 (R u95 Z1586 95) 127),(R (R Z2620 u55 55) u59 59),Z3737⟩,⟨(R u18 Z972 18),(R u108 (R u98 Z1840 98) 108),Z2795,Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3924,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1065,Z1894,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨Z345,Z4013,Z345,Z345⟩,Z1268,Z2080,Z3223⟩,⟨⟨Z621,Z4111,Z621,Z621⟩,Z1455,Z2362,Z3574⟩,⟨(R u112 Z810 112),(R u95 Z1634 95),Z2679,Z3803⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3945,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1109 82),(R u98 Z1938 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z402,(R Z4032 u23 23),Z402,Z402⟩,(R u18 Z1308 18),(R u98 Z2151 98),Z3319⟩,⟨⟨Z653,Z4131,Z653,Z653⟩,Z1500,(R u63 Z2401 63),Z3616⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2732,Z3842⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3964,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1178 u119 119),(R (R Z2008 u111 111) u119 119),Z2997⟩,⟨⟨Z455,Z4053,Z455,Z455⟩,(R (R Z1366 u31 31) u59 59),(R u112 (R u108 Z2266 108) 112),Z3432⟩,⟨⟨Z723,Z4161,Z723,Z723⟩,Z1525,(R u34 (R u18 Z2551 18) 34),Z3697⟩,⟨(R Z940 u23 23),Z1799,Z2768,Z3876⟩⟩,⟨⟨⟨Z305,Z3983,Z305,Z305⟩,Z1226,(R u112 Z2046 112),(R (R Z3096 u44 44) u59 59)⟩,⟨⟨Z529,Z4074,Z529,Z529⟩,Z1411,(R Z2324 u111 111),Z3493⟩,⟨(R u95 Z753 95),(R u127 (R u95 Z1594 95) 127),(R (R Z2642 u119 119) u123 123),Z3756⟩,⟨(R u18 Z983 18),Z1855,(R Z2805 u114 114),Z3903⟩⟩⟩,⟨⟨⟨⟨Z88,Z3930,Z88,Z88⟩,Z1074,(R Z1903 u97 97),Z2920⟩,⟨⟨Z351,(R Z4017 u23 23),Z351,Z351⟩,Z1280,Z2096,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z626,(R Z4116 u107 107),Z626,Z626⟩,(R (R Z1470 u31 31) u61 61),(R u112 Z2367 112),Z3581⟩,⟨(R u112 Z816 112),Z1644,Z2690,Z3813⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z3950 u107 107),(R Z193 u66 66),(R Z193 u66 66)⟩,(R u82 Z1119 82),(R u98 Z1950 98),Z2966⟩,⟨⟨(R u1 Z411 1),Z4036,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u82 Z1323 82),(R u98 Z2160 98),Z3325⟩,⟨⟨Z660,Z4145,Z660,Z660⟩,Z1504,(R u112 Z2476 112),Z3620⟩,⟨(R u18 (R Z900 u2 2) 18),Z1754,(R (R Z2748 u119 119) u125 125),Z3854⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3969,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1199,Z2014,Z3004⟩,⟨⟨(R Z509 u66 66),Z4059,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u95 Z1379 95),(R u108 (R Z2273 u107 107) 108),Z3446⟩,⟨⟨Z729,Z4165,Z729,Z729⟩,Z1536,Z2594,Z3716⟩,⟨Z961,(R u34 Z1815 34),Z2781,Z3882⟩⟩,⟨⟨⟨(R Z323 u23 23),Z3987,(R Z323 u23 23),(R Z323 u23 23)⟩,Z1235,Z2053,Z3177⟩,⟨⟨Z536,Z4078,Z536,Z536⟩,Z1415,Z2329,Z3500⟩,⟨Z778,(R u127 (R u95 Z1599 95) 127),Z2647,Z3773⟩,⟨(R u82 Z1007 82),Z1868,Z2872,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3936,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1083 18),(R u34 Z1911 34),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z362,(R Z4022 u23 23),Z362,Z362⟩,Z1287,(R (R Z2112 u97 97) u107 107),(R u63 Z3265 63)⟩,⟨⟨Z632,(R Z4121 u107 107),Z632,Z632⟩,(R u95 Z1475 95),(R u112 Z2371 112),Z3593⟩,⟨(R u112 Z822 112),(R u34 (R u1 Z1666 1) 34),(R Z2699 u114 114),Z3829⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3956,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u95 Z1157 95),Z1971,Z2977⟩,⟨⟨(R u1 Z423 1),Z4042,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1337,(R (R Z2191 u44 44) u59 59),Z3335⟩,⟨⟨Z671,Z4153,Z671,Z671⟩,Z1510,Z2499,Z3641⟩,⟨(R u82 Z906 82),Z1778,(R (R Z2752 u119 119) u125 125),Z3861⟩⟩,⟨⟨⟨Z287,Z3975,Z287,Z287⟩,Z1212,(R Z2033 u48 48),(R Z3015 u114 114)⟩,⟨⟨Z517,Z4063,Z517,Z517⟩,Z1398,Z2294,Z3462⟩,⟨(R Z745 u31 31),Z1545,Z2610,Z3722⟩,⟨Z965,(R u98 Z1829 98),Z2788,Z3886⟩⟩,⟨⟨⟨Z332,(R Z3996 u107 107),Z332,Z332⟩,Z1247,(R u112 Z2057 112),Z3197⟩,⟨⟨Z565,Z4099,Z565,Z565⟩,Z1429,Z2348,Z3521⟩,⟨Z783,Z1618,Z2655,Z3787⟩,⟨Z1032,Z1877,(R Z2880 u55 55),Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3920,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1058,Z1888,Z2898⟩,⟨⟨Z342,Z4009,Z342,Z342⟩,Z1259,Z2070,(R Z3202 u61 61)⟩,⟨⟨Z612,Z4108,Z612,Z612⟩,Z1447,(R u112 Z2358 112),Z3559⟩,⟨Z794,(R Z1629 u31 31),Z2671,Z3797⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3941,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1103 82),(R u98 Z1932 98),Z2948⟩,⟨⟨Z393,(R Z4029 u23 23),Z393,Z393⟩,(R u18 Z1303 18),(R u34 Z2134 34),(R u63 Z3273 63)⟩,⟨⟨Z646,Z4128,Z646,Z646⟩,(R u95 Z1485 95),(R u63 Z2396 63),Z3613⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1735 98),(R (R Z2722 u55 55) u61 61),Z3837⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3961,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1167,Z1985,Z2992⟩,⟨⟨(R u65 Z449 65),Z4048,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1362 u31 31),(R u112 (R u108 Z2261 108) 112),Z3385⟩,⟨⟨Z719,Z4158,Z719,Z719⟩,Z1516,(R (R Z2537 u97 97) u114 114),Z3684⟩,⟨Z926,(R (R Z1794 u97 97) u107 107),Z2761,Z3873⟩⟩,⟨⟨⟨Z300,Z3980,Z300,Z300⟩,Z1218,Z2043,(R (R Z3092 u44 44) u59 59)⟩,⟨⟨Z524,Z4069,Z524,Z524⟩,Z1404,Z2307,Z3488⟩,⟨(R Z750 u31 31),(R u127 (R u95 Z1588 95) 127),Z2623,Z3739⟩,⟨(R u18 Z974 18),(R u98 Z1841 98),Z2799,(R Z3900 u23 23)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3925,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1069,Z1898,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨Z346,Z4014,Z346,Z346⟩,Z1271,Z2083,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z622,Z4112,Z622,Z622⟩,Z1464,Z2363,Z3575⟩,⟨(R u112 Z812 112),(R u95 Z1635 95),Z2680,Z3806⟩⟩,⟨⟨⟨Z139,Z3946,Z139,Z139⟩,(R u82 Z1113 82),(R u98 Z1942 98),(R Z2963 u125 125)⟩,⟨⟨Z403,(R Z4033 u23 23),Z403,Z403⟩,(R u82 Z1316 82),(R u108 (R u98 Z2154 98) 108),Z3321⟩,⟨⟨Z654,Z4132,Z654,Z654⟩,Z1501,(R u63 Z2402 63),Z3617⟩,⟨(R u82 (R u65 Z864 65) 82),Z1746,Z2736,Z3847⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3965,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1182,(R (R Z2009 u111 111) u119 119),Z2998⟩,⟨⟨Z460,(R Z4054 u107 107),Z460,Z460⟩,(R (R Z1367 u31 31) u59 59),(R u112 (R u108 Z2267 108) 112),Z3437⟩,⟨⟨Z724,Z4162,Z724,Z724⟩,Z1529,(R u34 (R u18 Z2557 18) 34),Z3703⟩,⟨Z950,(R u34 Z1800 34),Z2776,Z3879⟩⟩,⟨⟨⟨Z309,Z3984,Z309,Z309⟩,Z1227,Z2047,(R u108 Z3111 108)⟩,⟨⟨Z530,Z4075,Z530,Z530⟩,Z1412,(R (R Z2325 u111 111) u125 125),Z3495⟩,⟨(R u95 Z758 95),(R u127 (R u95 Z1595 95) 127),(R Z2643 u119 119),Z3763⟩,⟨(R u18 Z985 18),Z1860,Z2859,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3932,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1076,Z1905,Z2921⟩,⟨⟨Z353,(R Z4018 u23 23),Z353,Z353⟩,Z1282,Z2097,(R Z3229 u128 128)⟩,⟨⟨Z628,(R Z4118 u107 107),Z628,Z628⟩,(R (R Z1471 u31 31) u61 61),(R u112 Z2368 112),Z3582⟩,⟨(R u112 Z818 112),Z1646,Z2691,Z3817⟩⟩,⟨⟨⟨Z194,Z3951,Z194,Z194⟩,(R u82 Z1120 82),Z1955,Z2969⟩,⟨⟨(R u1 Z417 1),Z4038,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1325 82),Z2181,Z3327⟩,⟨⟨Z663,Z4147,Z663,Z663⟩,Z1506,(R u112 (R u108 Z2479 108) 112),Z3632⟩,⟨(R u82 Z901 82),Z1763,(R Z2749 u119 119),Z3858⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z3970 u107 107),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1200,Z2017,Z3010⟩,⟨⟨Z512,Z4060,Z512,Z512⟩,Z1394,Z2276,Z3452⟩,⟨⟨Z731,Z4166,Z731,Z731⟩,Z1539,Z2597,Z3718⟩,⟨Z962,(R u98 Z1826 98),Z2782,Z3883⟩⟩,⟨⟨⟨Z328,Z3988,Z328,Z328⟩,Z1236,(R u112 Z2054 112),Z3194⟩,⟨⟨(R Z561 u107 107),(R Z4081 u107 107),(R Z561 u107 107),(R Z561 u107 107)⟩,Z1418,Z2335,Z3505⟩,⟨Z779,(R u95 Z1600 95),Z2652,Z3774⟩,⟨(R u82 Z1008 82),Z1872,Z2873,Z3912⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3937,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1087 18),(R u34 Z1912 34),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z363,(R (R Z4023 u23 23) u107 107),Z363,Z363⟩,(R u18 Z1290 18),(R (R Z2114 u97 97) u107 107),(R u63 Z3266 63)⟩,⟨⟨Z633,(R Z4122 u107 107),Z633,Z633⟩,(R u95 Z1476 95),Z2374,Z3594⟩,⟨(R u112 Z823 112),(R u34 (R u1 Z1668 1) 34),Z2700,Z3830⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3957,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1158,(R Z1979 u55 55),Z2978⟩,⟨⟨(R u1 Z424 1),Z4044,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1341,(R Z2192 u44 44),Z3337⟩,⟨⟨Z694,Z4154,Z694,Z694⟩,Z1512,Z2511,Z3661⟩,⟨(R u82 Z907 82),Z1779,Z2753,Z3862⟩⟩,⟨⟨⟨Z288,Z3976,Z288,Z288⟩,Z1214,(R u112 Z2039 112),(R Z3016 u114 114)⟩,⟨⟨Z518,Z4064,Z518,Z518⟩,Z1399,(R Z2297 u61 61),Z3463⟩,⟨Z746,Z1546,(R (R Z2615 u55 55) u59 59),Z3724⟩,⟨Z967,(R u108 (R u98 Z1836 98) 108),Z2789,Z3895⟩⟩,⟨⟨⟨Z333,Z3997,Z333,Z333⟩,Z1248,Z2060,(R Z3198 u61 61)⟩,⟨⟨Z586,Z4101,Z586,Z586⟩,Z1433,Z2349,Z3524⟩,⟨Z785,Z1620,Z2656,Z3789⟩,⟨Z1043,Z1880,(R Z2881 u55 55),Z3916⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z3922 u23 23),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1059,Z1892,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z343,Z4010,Z343,Z343⟩,Z1260,Z2076,Z3220⟩,⟨⟨Z618,Z4109,Z618,Z618⟩,Z1452,(R u112 Z2359 112),Z3560⟩,⟨Z805,(R Z1630 u31 31),Z2673,Z3800⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3943 u23 23),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1107 82),(R u98 Z1936 98),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z400,(R Z4030 u23 23),Z400,Z400⟩,(R u18 Z1305 18),(R u108 (R u98 Z2145 98) 108),Z3317⟩,⟨⟨Z648,Z4129,Z648,Z648⟩,(R u95 Z1487 95),(R u63 Z2398 63),Z3614⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1736 98),(R (R Z2724 u55 55) u61 61),Z3840⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3962,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u95 Z1169 95),(R (R Z2005 u111 111) u119 119),Z2994⟩,⟨⟨(R u65 Z450 65),Z4049,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1363 u31 31) u59 59),(R u112 (R u108 Z2262 108) 112),Z3392⟩,⟨⟨Z720,Z4159,Z720,Z720⟩,Z1519,(R (R Z2538 u97 97) u114 114),Z3686⟩,⟨Z937,(R Z1795 u97 97),Z2762,Z3874⟩⟩,⟨⟨⟨Z302,(R Z3981 u23 23),Z302,Z302⟩,Z1223,Z2044,(R Z3093 u59 59)⟩,⟨⟨Z525,Z4071,Z525,Z525⟩,Z1406,Z2320,Z3489⟩,⟨Z751,(R u127 (R u95 Z1589 95) 127),Z2630,Z3745⟩,⟨(R u18 Z981 18),Z1852,(R Z2802 u114 114),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3928,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1070,(R Z1900 u97 97),(R Z2911 u128 128)⟩,⟨⟨Z347,Z4015,Z347,Z347⟩,Z1274,Z2086,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z624,Z4113,Z624,Z624⟩,(R Z1468 u31 31),Z2364,Z3578⟩,⟨(R u112 Z813 112),(R u95 Z1637 95),Z2681,Z3809⟩⟩,⟨⟨⟨Z173,Z3947,Z173,Z173⟩,(R u82 Z1114 82),(R u98 Z1943 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z405,Z4034,Z405,Z405⟩,(R u82 Z1319 82),(R u108 (R u98 Z2157 98) 108),Z3323⟩,⟨⟨Z657,Z4141,Z657,Z657⟩,Z1502,(R u112 (R u108 Z2472 108) 112),Z3618⟩,⟨(R u82 (R u65 Z866 65) 82),Z1751,Z2745,Z3848⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3966,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1196,(R (R Z2010 u111 111) u119 119),Z3001⟩,⟨⟨Z472,Z4055,Z472,Z472⟩,(R u95 Z1368 95),(R u112 (R u108 Z2268 108) 112),Z3439⟩,⟨⟨Z725,Z4163,Z725,Z725⟩,Z1530,(R u34 (R u18 Z2560 18) 34),Z3704⟩,⟨Z952,(R u34 Z1802 34),Z2778,Z3880⟩⟩,⟨⟨⟨Z315,Z3985,Z315,Z315⟩,Z1228,(R u112 Z2051 112),Z3112⟩,⟨⟨Z531,Z4076,Z531,Z531⟩,Z1413,(R (R Z2326 u111 111) u125 125),Z3496⟩,⟨(R Z772 u111 111),(R u127 (R u95 Z1597 95) 127),(R (R Z2645 u119 119) u123 123),Z3765⟩,⟨(R u82 Z997 82),Z1866,Z2870,(R Z3907 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3934,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u18 Z1077 18),(R u34 Z1906 34),Z2922⟩,⟨⟨Z359,(R Z4019 u23 23),Z359,Z359⟩,Z1283,Z2100,(R u63 Z3235 63)⟩,⟨⟨Z630,(R Z4119 u107 107),Z630,Z630⟩,(R (R Z1473 u31 31) u61 61),(R u112 Z2369 112),Z3589⟩,⟨(R u112 Z819 112),(R Z1658 u128 128),(R Z2696 u114 114),Z3823⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3953,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1121 82),Z1958,Z2971⟩,⟨⟨(R u1 Z420 1),(R Z4039 u107 107),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1332 82),Z2183,Z3328⟩,⟨⟨Z664,Z4149,Z664,Z664⟩,Z1507,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3635⟩,⟨(R u82 Z902 82),Z1764,(R (R Z2750 u119 119) u125 125),Z3859⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3971,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1202,Z2018,(R Z3012 u114 114)⟩,⟨⟨Z513,Z4061,Z513,Z513⟩,Z1395,Z2281,Z3456⟩,⟨⟨Z735,Z4167,Z735,Z735⟩,Z1541,Z2598,Z3719⟩,⟨Z963,(R u108 (R u98 Z1827 98) 108),Z2783,Z3884⟩⟩,⟨⟨⟨Z330,Z3993,Z330,Z330⟩,Z1239,(R u112 Z2055 112),Z3195⟩,⟨⟨(R Z562 u107 107),Z4095,(R Z562 u107 107),(R Z562 u107 107)⟩,Z1420,Z2337,Z3506⟩,⟨Z780,Z1606,Z2653,Z3784⟩,⟨(R u82 Z1009 82),Z1874,Z2875,Z3913⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3938,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u18 Z1088 18),(R u34 Z1916 34),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z373,(R Z4024 u23 23),Z373,Z373⟩,(R u18 Z1293 18),Z2117,(R u63 Z3268 63)⟩,⟨⟨Z634,(R Z4123 u107 107),Z634,Z634⟩,Z1478,Z2375,Z3595⟩,⟨Z824,(R u34 (R u1 Z1669 1) 34),Z2707,Z3832⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3958,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u95 Z1160 95),(R Z1982 u55 55),Z2989⟩,⟨⟨(R u1 Z426 1),Z4045,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1343,(R (R Z2193 u44 44) u59 59),Z3339⟩,⟨⟨Z695,Z4155,Z695,Z695⟩,Z1513,Z2512,Z3670⟩,⟨(R u82 Z910 82),Z1782,Z2755,Z3864⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3977,(R Z294 u66 66),(R Z294 u66 66)⟩,Z1215,Z2040,(R Z3017 u114 114)⟩,⟨⟨Z519,Z4065,Z519,Z519⟩,Z1400,(R Z2299 u61 61),Z3464⟩,⟨(R Z747 u31 31),Z1547,(R (R Z2616 u55 55) u59 59),Z3733⟩,⟨Z970,(R u98 Z1837 98),Z2793,Z3896⟩⟩,⟨⟨⟨Z335,Z3998,Z335,Z335⟩,Z1251,Z2064,(R Z3199 u61 61)⟩,⟨⟨(R Z588 u44 44),(R Z4103 u107 107),(R Z588 u44 44),(R Z588 u44 44)⟩,Z1438,(R Z2351 u48 48),Z3525⟩,⟨Z788,Z1623,Z2664,Z3791⟩,⟨(R Z1044 u23 23),Z1881,(R Z2883 u55 55),Z3917⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
